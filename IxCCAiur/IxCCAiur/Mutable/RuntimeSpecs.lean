import IxCCAiur.Mutable.Lower
import IxCCAiur.Mutable.HeapModel

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Size-Class Perceus/FBIP & Dynamic `MutSlice` Array Runtime Bridge & Big-Step Specs (`IxCCAiur.Mutable.RuntimeSpecs`)

Bridges the 3-size-class physical intrusive free-list RAM (`HeapModel.PhysState`) to concrete
Mutable Aiur values and RAM (`MutSourceValue F` / `MutRam F`) under interleaved `CellS`/`CellM`/`CellL`
and `MutSlice<Val>` allocations:
- RAM address `0` stores the root 3-bucket free-list tuple `fl : &mut (OptCellS, OptCellM, OptCellL)` (`flPtr`).
- Every physical cell `a < st.cells.length` has a fixed size class `cellClass a : SizeClass` and lives at
  `cellAddr a` (`0 < cellAddr a < ram.length`), with `cellAddr` injective on `[0, st.cells.length)` and
  `cellAddr a = 0` for `a ≥ st.cells.length`.
- Every live array cell (always in `.small`, `ObjBodyS::Arr`) owns a backing `MutSlice<Val>`
  `[base, base + cap)` disjoint from `0`, all cell header addresses, and all other live array cells'
  backing slices.

Main components:
1. **Size-Class Bridge & Concrete Representation Relations:** `toRepClass`, `toHeapClass`, `flPtr`,
   `cellPtrOf`, `cellPtr`, `encOptCellOf`, `encOptCell`, `encFreeLists`, `OptAddrLive`, `OptAddrLiveOf`,
   `CellAddrExtends`, `EncVal`, `EncBody`, `EncCell`, `CellOwnsSlice`, `SliceDisjoint`, `RamRel`,
   `BodyFreshForRam`, `RamHeadersOnly`, `RamPreservesOutsideHeaders`, and canonical constructor predicates,
   together with typing/well-formedness, monotonicity, and RAM update lemmas.
2. **Runtime World Predicate (`RuntimeEnv`) & `ListPins`:**
   Bundles constructor-table invariants, `PrimSpec.HasPrims`, `p_gcd`, `p_pow`, and exact lookups for all
   34 size-class runtime helpers, plus bidirectional `ListPins` bridges to `IxCC.Fir.listCtors`.
3. **SmallCast, List/Array Indexing, Big-Step Inversion, Trap Impossibility, `selectArm`, & Strong Induction:**
   `EvalExprWith` covering all 5 slice operations and `evalFn_strong_ind`.
4. **Pure Recursive Extra Primitives:** `p_gcd_sound` and `p_pow_sound`.
5. **Core Size-Class Perceus Helpers (`rt_free_push_s/m/l`, `rt_alloc_cell_s/m/l`, `rt_rc_inc`,
   `rt_rc_dec_s/m/l`, `rt_rc_dec`, `rt_drop_slot`, `rt_ensure_unique_s/m/l`, `rt_ensure_unique`) +
   6 Loop Helpers + All 12 `ArrOp` Entry Specs.**
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCCAiur.Mutable.HeapModel hiding SizeClass sizeClassOfCtor

/-! ## 0. Size-Class Conversion Bridge (`Rep.SizeClass` ↔ `HeapModel.SizeClass`) -/

/-- Map a `HeapModel.SizeClass` to the corresponding `Rep.lean` `SizeClass`. -/
def toRepClass : HeapModel.SizeClass → SizeClass
  | .small => .small
  | .medium => .medium
  | .large => .large

/-- Map a `Rep.lean` `SizeClass` to the corresponding `HeapModel.SizeClass`. -/
def toHeapClass : SizeClass → HeapModel.SizeClass
  | .small => .small
  | .medium => .medium
  | .large => .large

@[simp] theorem toRepClass_toHeapClass (sc : SizeClass) : toRepClass (toHeapClass sc) = sc := by
  cases sc <;> rfl

@[simp] theorem toHeapClass_toRepClass (sc : HeapModel.SizeClass) :
    toHeapClass (toRepClass sc) = sc := by
  cases sc <;> rfl

theorem toHeapClass_inj {a b : SizeClass} (h : toHeapClass a = toHeapClass b) : a = b := by
  cases a <;> cases b <;> simp [toHeapClass] at h ⊢

theorem toRepClass_inj {a b : HeapModel.SizeClass} (h : toRepClass a = toRepClass b) : a = b := by
  cases a <;> cases b <;> simp [toRepClass] at h ⊢

theorem toHeapClass_sizeClassOfCtor (ctor : IxCC.Fir.CtorInfo) :
    toHeapClass (sizeClassOfCtor ctor) = HeapModel.sizeClassOfCtor ctor := by
  unfold sizeClassOfCtor HeapModel.sizeClassOfCtor
  by_cases h1 : ctor.key = .arr ∨ ctor.arity ≤ 2
  · have hb : (ctor.key == .arr || decide (ctor.arity ≤ 2)) = true := by
      rcases h1 with hk | ha
      · simp [hk]
      · simp [ha]
    simp [h1, hb, toHeapClass]
  · have hne : ctor.key ≠ .arr := fun h => h1 (Or.inl h)
    have hgt : ¬ ctor.arity ≤ 2 := fun h => h1 (Or.inr h)
    have hb : (ctor.key == .arr || decide (ctor.arity ≤ 2)) = false := by
      simp [hne, hgt]
    by_cases h2 : ctor.arity ≤ 5 <;> simp [h1, hb, h2, toHeapClass]

theorem toRepClass_sizeClassOfCtor (ctor : IxCC.Fir.CtorInfo) :
    toRepClass (HeapModel.sizeClassOfCtor ctor) = sizeClassOfCtor ctor := by
  rw [← toHeapClass_sizeClassOfCtor, toRepClass_toHeapClass]

theorem toHeapClass_sizeClassOfArity {ctor : IxCC.Fir.CtorInfo} (h : ctor.key ≠ .arr) :
    toHeapClass (sizeClassOfArity ctor.arity) = HeapModel.sizeClassOfCtor ctor := by
  rw [← sizeClassOfCtor_of_ne_arr h, toHeapClass_sizeClassOfCtor]

@[simp] theorem sizeClassOfBody_arr_ctor (len : Nat) (fs : List PhysVal) :
    HeapModel.sizeClassOfBody { ctor := IxCC.Fir.arrInfo len, fields := fs } = .small := by
  simp [HeapModel.sizeClassOfBody, HeapModel.sizeClassOfCtor, IxCC.Fir.arrInfo]

theorem sizeClassOfBody_physResetShell (ctor : IxCC.Fir.CtorInfo) :
    HeapModel.sizeClassOfBody (physResetShell ctor) = HeapModel.sizeClassOfCtor ctor := rfl

theorem cellTyOf_inj {a b : SizeClass} (h : cellTyOf a = cellTyOf b) : a = b := by
  cases a <;> cases b <;> simp [cellTyOf, cellSTy, cellMTy, cellLTy,
    cellSEnumName, cellMEnumName, cellLEnumName] at h ⊢

theorem mutCellTyOf_inj {a b : SizeClass} (h : mutCellTyOf a = mutCellTyOf b) : a = b := by
  cases a <;> cases b <;> simp [mutCellTyOf, mutCellSTy, mutCellMTy, mutCellLTy,
    cellSTy, cellMTy, cellLTy, cellSEnumName, cellMEnumName, cellLEnumName] at h ⊢

/-! ## 1. Concrete Value, Slice, & RAM Encoding -/

/-- RAM pointer to the root 3-bucket free-list tuple (`fl : &mut FreeLists`) at address `0`. -/
def flPtr {F : Type} : MutSourceValue F := .mutPtr freeListsTy 0

/-- RAM pointer to physical heap cell `a` of size class `sc` (`p : &mut Cell<sc>`)
at address `cellAddr a`. -/
def cellPtrOf {F : Type} (sc : SizeClass) (cellAddr : Nat → Nat) (a : Nat) : MutSourceValue F :=
  .mutPtr (cellTyOf sc) (cellAddr a)

/-- RAM pointer to physical heap cell `a` using its size class `cellClass a`. -/
def cellPtr {F : Type} (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (a : Nat) :
    MutSourceValue F :=
  cellPtrOf (cellClass a) cellAddr a

/-- Concrete per-size-class `OptCellS/M/L` encoding of an optional physical cell address
(stored inside `FreeLists` and `Cell<sc>::Free`). -/
def encOptCellOf {F : Type} (sc : SizeClass) (cellAddr : Nat → Nat) :
    Option Nat → MutSourceValue F
  | none => .construct (optCellEnumNameOf sc) "None" []
  | some a => .construct (optCellEnumNameOf sc) "Some" [cellPtrOf sc cellAddr a]

/-- Concrete unified `OptCell` encoding of an optional reset-slot cell address
(`None`, `SomeS`, `SomeM`, `SomeL`). -/
def encOptCell {F : Type} (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) :
    Option Nat → MutSourceValue F
  | none => .construct optCellEnumName "None" []
  | some a =>
      .construct optCellEnumName (optSomeCtorOf (cellClass a))
        [cellPtrOf (cellClass a) cellAddr a]

/-- Concrete 3-bucket `FreeLists` tuple `(OptCellS, OptCellM, OptCellL)` encoding
`st`'s three size-class free-list heads at RAM address `0`. -/
def encFreeLists {F : Type} (cellAddr : Nat → Nat) (st : PhysState) : MutSourceValue F :=
  .tuple [
    encOptCellOf .small cellAddr st.flS,
    encOptCellOf .medium cellAddr st.flM,
    encOptCellOf .large cellAddr st.flL
  ]

/-- An optional physical cell address points to a live cell slot (`0 < cellAddr a`). -/
def OptAddrLive (cellAddr : Nat → Nat) (o : Option Nat) : Prop :=
  ∀ a, o = some a → 0 < cellAddr a

/-- An optional physical cell address points to a live cell slot of size class `sc`
(`0 < cellAddr a ∧ cellClass a = sc`). -/
def OptAddrLiveOf (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (sc : SizeClass) (o : Option Nat) : Prop :=
  ∀ a, o = some a → 0 < cellAddr a ∧ cellClass a = sc

theorem OptAddrLiveOf.toLive {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {sc : SizeClass} {o : Option Nat} (h : OptAddrLiveOf cellAddr cellClass sc o) :
    OptAddrLive cellAddr o :=
  fun a ha => (h a ha).1

/-- Monotone extension of the cell-address and size-class maps: every previously allocated cell
keeps both its exact RAM address and its size class. -/
def CellAddrExtends (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass) : Prop :=
  ∀ a, 0 < cellAddr a → cellAddr' a = cellAddr a ∧ cellClass' a = cellClass a

theorem CellAddrExtends.refl (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) :
    CellAddrExtends cellAddr cellClass cellAddr cellClass :=
  fun _ _ => ⟨rfl, rfl⟩

theorem CellAddrExtends.trans {c₁ c₂ c₃ : Nat → Nat} {k₁ k₂ k₃ : Nat → SizeClass}
    (h₁₂ : CellAddrExtends c₁ k₁ c₂ k₂) (h₂₃ : CellAddrExtends c₂ k₂ c₃ k₃) :
    CellAddrExtends c₁ k₁ c₃ k₃ := by
  intro a ha
  obtain ⟨ha12, hk12⟩ := h₁₂ a ha
  obtain ⟨ha23, hk23⟩ := h₂₃ a (by omega)
  exact ⟨ha23.trans ha12, hk23.trans hk12⟩

theorem OptAddrLive.mono {c₁ c₂ : Nat → Nat} {k₁ k₂ : Nat → SizeClass} {o : Option Nat}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (hl : OptAddrLive c₁ o) : OptAddrLive c₂ o := by
  intro a ha
  have hpos := hl a ha
  rw [(hext a hpos).1]
  exact hpos

theorem OptAddrLiveOf.mono {c₁ c₂ : Nat → Nat} {k₁ k₂ : Nat → SizeClass}
    {sc : SizeClass} {o : Option Nat}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (hl : OptAddrLiveOf c₁ k₁ sc o) :
    OptAddrLiveOf c₂ k₂ sc o := by
  intro a ha
  obtain ⟨hpos, hcl⟩ := hl a ha
  obtain ⟨haEq, hkEq⟩ := hext a hpos
  exact ⟨by omega, hkEq.trans hcl⟩

theorem encOptCellOf_eq_of_extends {F : Type} {c₁ c₂ : Nat → Nat} {k₁ k₂ : Nat → SizeClass}
    {sc : SizeClass} {o : Option Nat}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (hl : OptAddrLive c₁ o) :
    (encOptCellOf sc c₂ o : MutSourceValue F) = encOptCellOf sc c₁ o := by
  cases o with
  | none => rfl
  | some a =>
    simp only [encOptCellOf, cellPtrOf]
    rw [(hext a (hl a rfl)).1]

theorem encOptCell_eq_of_extends {F : Type} {c₁ c₂ : Nat → Nat} {k₁ k₂ : Nat → SizeClass}
    {o : Option Nat}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (hl : OptAddrLive c₁ o) :
    (encOptCell c₂ k₂ o : MutSourceValue F) = encOptCell c₁ k₁ o := by
  cases o with
  | none => rfl
  | some a =>
    obtain ⟨haEq, hkEq⟩ := hext a (hl a rfl)
    simp only [encOptCell, cellPtrOf, haEq, hkEq]

theorem encFreeLists_eq_of_extends {F : Type} {c₁ c₂ : Nat → Nat} {k₁ k₂ : Nat → SizeClass}
    {st : PhysState}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂)
    (hfl : ∀ sc : SizeClass, OptAddrLiveOf c₁ k₁ sc (st.flOf (toHeapClass sc))) :
    (encFreeLists c₂ st : MutSourceValue F) = encFreeLists c₁ st := by
  have hS : OptAddrLive c₁ st.flS := (hfl .small).toLive
  have hM : OptAddrLive c₁ st.flM := (hfl .medium).toLive
  have hL : OptAddrLive c₁ st.flL := (hfl .large).toLive
  simp only [encFreeLists]
  rw [encOptCellOf_eq_of_extends hext hS,
      encOptCellOf_eq_of_extends hext hM,
      encOptCellOf_eq_of_extends hext hL]

/-- Concrete encoding relation between `HeapModel.PhysVal` and Mutable Aiur `Val` values. -/
inductive EncVal {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) :
    PhysVal → MutSourceValue F → Prop where
  | nat {n : Nat} {lo hi : F} (hU64 : PrimSpec.U64Val lo hi n) :
      EncVal ctors cellAddr cellClass (.imm (.lit (.nat n)))
        (.construct valEnumName "N" [.field lo, .field hi])
  | erased :
      EncVal ctors cellAddr cellClass (.imm .erased) (.construct valEnumName "E" [])
  | ctor0 {c : IxCC.Fir.CtorInfo} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
      (hNeArr : c.key ≠ .arr)
      (hEntry : ctorEntry? ctors c.key = some (idx, entry))
      (hArity : entry.arity = 0)
      (hFieldless : c.fieldless = true) :
      EncVal ctors cellAddr cellClass (.imm (.ctor0 c))
        (.construct valEnumName "C0" [.field (idx : F)])
  | arr0 :
      EncVal ctors cellAddr cellClass (.imm (.ctor0 (IxCC.Fir.arrInfo 0)))
        (.construct valEnumName "Arr0" [])
  | ptr {a : Nat} (hLive : 0 < cellAddr a) :
      EncVal ctors cellAddr cellClass (.ptr a)
        (.construct valEnumName (valPtrCtorOf (cellClass a))
          [cellPtrOf (cellClass a) cellAddr a])

theorem EncVal.nat_of_lt {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {n : Nat} (hn : n < natLimit) :
    EncVal ctors cellAddr cellClass (.imm (.lit (.nat n)))
      (.construct valEnumName "N"
        [.field ((n % 2 ^ 32 : Nat) : F), .field ((n / 2 ^ 32 : Nat) : F)]) :=
  .nat (PrimSpec.U64Val.of_lt_natLimit hn)

theorem EncVal.mono {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {c₁ c₂ : Nat → Nat} {k₁ k₂ : Nat → SizeClass} {pv : PhysVal} {mv : MutSourceValue F}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (h : EncVal ctors c₁ k₁ pv mv) :
    EncVal ctors c₂ k₂ pv mv := by
  cases h with
  | nat hU => exact .nat hU
  | erased => exact .erased
  | ctor0 hNe hE hA hFl => exact .ctor0 hNe hE hA hFl
  | arr0 => exact .arr0
  | @ptr a hLive =>
    obtain ⟨haEq, hkEq⟩ := hext a hLive
    have hLive' : 0 < c₂ a := by omega
    simpa [cellPtrOf, haEq, hkEq] using EncVal.ptr (F := F) (ctors := ctors) (cellClass := k₂) hLive'

/-- Concrete encoding relation between `HeapModel.PhysBody` and arity-bucketed `ObjBodyS/M/L`
values (reset shell `Shell`, arity-bucketed constructor `A<k>(idx, fields...)`, or dynamic array
`ObjBodyS::Arr(len, data)` in `.small`). -/
inductive EncBody {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (ram : MutRam F) :
    SizeClass → PhysBody → MutSourceValue F → Prop where
  | shell {pb : PhysBody} {sc : SizeClass}
      (hNeArr : pb.ctor.key ≠ .arr)
      (hClass : sizeClassOfCtor pb.ctor = sc)
      (hErased : ∀ u ∈ pb.fields, u = .imm .erased) :
      EncBody ctors cellAddr cellClass ram sc pb
        (.construct (objBodyEnumNameOf sc) "Shell" [])
  | ctor {pb : PhysBody} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
      {fieldVals : List (MutSourceValue F)} {sc : SizeClass}
      (hNeArr : pb.ctor.key ≠ .arr)
      (hEntry : ctorEntry? ctors pb.ctor.key = some (idx, entry))
      (hArityPos : entry.arity > 0)
      (hCtorArity : pb.ctor.arity = entry.arity)
      (hClass : sizeClassOfArity entry.arity = sc)
      (hFieldsLen : pb.fields.length = entry.arity)
      (hFields : List.Forall₂ (EncVal ctors cellAddr cellClass) pb.fields fieldVals) :
      EncBody ctors cellAddr cellClass ram sc pb
        (.construct (objBodyEnumNameOf sc) (arityCtorName entry.arity)
          (.field (idx : F) :: fieldVals))
  | arr {pb : PhysBody} {len base cap : Nat}
      (hCtor : pb.ctor = IxCC.Fir.arrInfo len)
      (hLenPos : 1 ≤ len)
      (hLenLeCap : len ≤ cap)
      (hCapLt : cap < rcLimit)
      (hFieldsLen : pb.fields.length = len)
      (hBasePos : 0 < base)
      (hBaseEnd : base + cap ≤ ram.length)
      (hElems : ∀ j (hj : j < len),
        ∃ v, ram[base + j]? = some v ∧
          EncVal ctors cellAddr cellClass (pb.fields[j]'(by omega)) v)
      (hSlots : ∀ j < cap,
        ∃ v, ram[base + j]? = some v ∧
          v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) :
      EncBody ctors cellAddr cellClass ram .small pb
        (.construct objBodySEnumName "Arr" [.field (len : F), .mutSlice valTy base cap])

/-- Concrete encoding relation between `HeapModel.PhysCell` and `CellS/M/L` values. -/
inductive EncCell {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (ram : MutRam F) :
    SizeClass → PhysCell → MutSourceValue F → Prop where
  | live {sc : SizeClass} {rc : Nat} {pb : PhysBody} {mv : MutSourceValue F}
      (hRcPos : 1 ≤ rc)
      (hRcLt : rc < rcLimit)
      (hBody : EncBody ctors cellAddr cellClass ram sc pb mv) :
      EncCell ctors cellAddr cellClass ram sc (.live rc pb)
        (.construct (cellEnumNameOf sc) "Live" [.field (rc : F), mv])
  | free {sc : SizeClass} {next : Option Nat}
      (hNext : OptAddrLiveOf cellAddr cellClass sc next) :
      EncCell ctors cellAddr cellClass ram sc (.free (toHeapClass sc) next)
        (.construct (cellEnumNameOf sc) "Free" [encOptCellOf sc cellAddr next])

theorem encBody_sizeClass {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (h : EncBody ctors cellAddr cellClass ram sc pb mv) :
    HeapModel.sizeClassOfBody pb = toHeapClass sc := by
  cases h with
  | shell _ hClass _ =>
    rw [← hClass, toHeapClass_sizeClassOfCtor]; rfl
  | ctor hNeArr _ _ hCtorArity hClass _ _ =>
    rw [← hClass, ← hCtorArity, toHeapClass_sizeClassOfArity hNeArr]; rfl
  | arr hCtor _ _ _ _ _ _ _ _ =>
    simp [HeapModel.sizeClassOfBody, HeapModel.sizeClassOfCtor, hCtor,
      IxCC.Fir.arrInfo, toHeapClass]

theorem encCell_sizeClass {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pc : PhysCell} {cv : MutSourceValue F}
    (h : EncCell ctors cellAddr cellClass ram sc pc cv) :
    pc.sizeClass = toHeapClass sc := by
  cases h with
  | live _ _ hBody => exact encBody_sizeClass hBody
  | free _ => rfl

/-- Inversion lemma for `EncBody` on an `ObjBodyS::Arr(lenF, mutSlice valTy base cap)` value. -/
theorem encBody_arr_inv {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pb : PhysBody} {lenF : F} {base cap : Nat}
    (h : EncBody ctors cellAddr cellClass ram sc pb
      (.construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy base cap])) :
    sc = .small ∧
    ∃ len : Nat,
      lenF = (len : F) ∧
      pb.ctor = IxCC.Fir.arrInfo len ∧
      1 ≤ len ∧ len ≤ cap ∧ cap < rcLimit ∧
      pb.fields.length = len ∧
      0 < base ∧ base + cap ≤ ram.length ∧
      (∀ j (hj : j < pb.fields.length),
        ∃ v, ram[base + j]? = some v ∧
          EncVal ctors cellAddr cellClass (pb.fields[j]'hj) v) ∧
      (∀ j < cap,
        ∃ v, ram[base + j]? = some v ∧
          v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) := by
  generalize hmv : (MutValue.construct objBodySEnumName "Arr"
    [.field lenF, .mutSlice valTy base cap] : MutSourceValue F) = mv at h
  cases h with
  | shell _ _ _ =>
    simp only [MutValue.construct.injEq] at hmv
    exact absurd hmv.2.1 (by decide)
  | ctor _ _ _ _ _ _ _ =>
    simp only [MutValue.construct.injEq] at hmv
    exact absurd hmv.2.1.symm (arityCtorName_ne_arr _)
  | arr hCtor hLenPos hLenLeCap hCapLt hFieldsLen hBasePos hBaseEnd hElems hSlots =>
    simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.field.injEq,
      MutValue.mutSlice.injEq] at hmv
    obtain ⟨_, _, rfl, ⟨_, rfl, rfl⟩, _⟩ := hmv
    exact ⟨rfl, _, rfl, hCtor, hLenPos, hLenLeCap, hCapLt, hFieldsLen, hBasePos, hBaseEnd,
      fun j hj => hElems j (by omega), hSlots⟩

/-- Inversion lemma for `EncCell` on a
`CellS::Live(rcF, ObjBodyS::Arr(lenF, mutSlice valTy base cap))` value. -/
theorem encCell_live_arr_inv {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pc : PhysCell} {rcF lenF : F} {base cap : Nat}
    (h : EncCell ctors cellAddr cellClass ram sc pc
      (.construct cellSEnumName "Live"
        [.field rcF, .construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy base cap]])) :
    sc = .small ∧
    ∃ (rc len : Nat) (pb : PhysBody),
      pc = .live rc pb ∧
      rcF = (rc : F) ∧ 1 ≤ rc ∧ rc < rcLimit ∧
      lenF = (len : F) ∧
      pb.ctor = IxCC.Fir.arrInfo len ∧
      1 ≤ len ∧ len ≤ cap ∧ cap < rcLimit ∧
      pb.fields.length = len ∧
      0 < base ∧ base + cap ≤ ram.length ∧
      (∀ j (hj : j < pb.fields.length),
        ∃ v, ram[base + j]? = some v ∧
          EncVal ctors cellAddr cellClass (pb.fields[j]'hj) v) ∧
      (∀ j < cap,
        ∃ v, ram[base + j]? = some v ∧
          v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) := by
  generalize hcv : (MutValue.construct cellSEnumName "Live"
    [.field rcF, .construct objBodySEnumName "Arr"
      [.field lenF, .mutSlice valTy base cap]] : MutSourceValue F) = cv at h
  cases h with
  | free _ => simp [MutValue.construct.injEq] at hcv
  | @live rc pb mvBody hRcPos hRcLt hBody =>
    simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.field.injEq] at hcv
    obtain ⟨hEn, _, rfl, rfl, _⟩ := hcv
    have hsc : sc = .small := cellEnumNameOf_inj hEn.symm
    subst hsc
    obtain ⟨_, len, rfl, hCtor, hLP, hLC, hCL, hFL, hBP, hBE, hEl, hSl⟩ := encBody_arr_inv hBody
    exact ⟨rfl, rc, len, pb, rfl, rfl, hRcPos, hRcLt, rfl, hCtor, hLP, hLC, hCL, hFL, hBP, hBE, hEl, hSl⟩

/-- Cell `a` in `(st, cellAddr, ram)` is a live `.small` array cell owning backing slice
`[base, base + cap)`. -/
def CellOwnsSlice {F : Type} (st : PhysState) (cellAddr : Nat → Nat) (ram : MutRam F)
    (a base cap : Nat) : Prop :=
  ∃ (rc : Nat) (pb : PhysBody) (rcF lenF : F),
    a < st.cells.length ∧
    st.cells[a]? = some (PhysCell.live rc pb) ∧
    pb.ctor.key = .arr ∧
    ram[cellAddr a]? = some (.construct cellSEnumName "Live"
      [.field rcF, .construct objBodySEnumName "Arr"
        [.field lenF, .mutSlice valTy base cap]])

/-- A slice `[base, base + cap)` in `ram` is disjoint from address `0`, every physical cell header
`cellAddr a'`, and every live array cell's backing slice in `(st, cellAddr, ram)`. -/
def SliceDisjoint {F : Type} (st : PhysState) (cellAddr : Nat → Nat) (ram : MutRam F)
    (base cap : Nat) : Prop :=
  0 < base ∧ base + cap ≤ ram.length ∧
  (∀ a' < st.cells.length, ¬ (base ≤ cellAddr a' ∧ cellAddr a' < base + cap)) ∧
  (∀ a' b' c', CellOwnsSlice st cellAddr ram a' b' c' →
    base + cap ≤ b' ∨ b' + c' ≤ base)

/-- Concrete 3-bucket size-class RAM invariant:
- RAM cell `0` holds `encFreeLists cellAddr st` (`(OptCellS, OptCellM, OptCellL)`).
- Every physical cell `a < st.cells.length` has size class `cellClass a` and sits at an injective
  positive address `cellAddr a < ram.length` encoding `st.cells[a]` at type `cellTyOf (cellClass a)`;
  addresses `a ≥ st.cells.length` map to `0` (so any cell read/write on an out-of-range cell fails
  closed with a type mismatch against `freeListsTy`).
- Every live array cell's backing slice `[base, base + cap)` is disjoint from all cell headers and
  all other live array cells' backing slices. -/
structure RamRel {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (st : PhysState) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (ram : MutRam F) : Prop where
  ramPos : 0 < ram.length
  flAt0 : ram[0]? = some (encFreeLists cellAddr st)
  flLive : ∀ sc : SizeClass, OptAddrLiveOf cellAddr cellClass sc (st.flOf (toHeapClass sc))
  addrPos : ∀ a < st.cells.length, 0 < cellAddr a ∧ cellAddr a < ram.length
  addrOut : ∀ a, st.cells.length ≤ a → cellAddr a = 0
  addrInj : ∀ a₁ a₂, a₁ < st.cells.length → a₂ < st.cells.length →
    cellAddr a₁ = cellAddr a₂ → a₁ = a₂
  cellEnc : ∀ a (ha : a < st.cells.length),
    ∃ mv, ram[cellAddr a]? = some mv ∧
      EncCell ctors cellAddr cellClass ram (cellClass a) (st.cells[a]'ha) mv
  sliceNoCell : ∀ a base cap, CellOwnsSlice st cellAddr ram a base cap →
    ∀ a' < st.cells.length, ¬ (base ≤ cellAddr a' ∧ cellAddr a' < base + cap)
  sliceDisj : ∀ a₁ b₁ c₁ a₂ b₂ c₂,
    CellOwnsSlice st cellAddr ram a₁ b₁ c₁ →
    CellOwnsSlice st cellAddr ram a₂ b₂ c₂ →
    a₁ ≠ a₂ → b₁ + c₁ ≤ b₂ ∨ b₂ + c₂ ≤ b₁

/-- `mv` encodes `pb` at size class `sc`, and if `pb` is an array body, its backing slice is fresh
(`SliceDisjoint`) with respect to `(st, cellAddr, ram)`. -/
def BodyFreshForRam {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (st : PhysState) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (ram : MutRam F)
    (sc : SizeClass) (pb : PhysBody) (mv : MutSourceValue F) : Prop :=
  EncBody ctors cellAddr cellClass ram sc pb mv ∧
  ∀ lenF base cap,
    mv = .construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy base cap] →
    SliceDisjoint st cellAddr ram base cap

/-- `ram'` has the same length as `ram` and agrees with `ram` outside `{0} ∪ {cellAddr b | b < n}`. -/
def RamHeadersOnly {F : Type} (n : Nat) (cellAddr : Nat → Nat) (ram ram' : MutRam F) : Prop :=
  ram'.length = ram.length ∧
  ∀ addr, addr ≠ 0 → (∀ b < n, addr ≠ cellAddr b) → ram'[addr]? = ram[addr]?

/-- `ram'` is at least as long as `ram` and agrees with `ram` at every address `< ram.length`
outside `{0} ∪ {cellAddr b | b < n}`. -/
def RamPreservesOutsideHeaders {F : Type} (n : Nat) (cellAddr : Nat → Nat)
    (ram ram' : MutRam F) : Prop :=
  ram.length ≤ ram'.length ∧
  ∀ addr < ram.length, addr ≠ 0 → (∀ b < n, addr ≠ cellAddr b) → ram'[addr]? = ram[addr]?

/-- Canonical constructor metadata: every non-array `CtorInfo` agrees with `CtorInfo.ofKey ctors`. -/
def PhysVal.canonicalCtor (ctors : List IxCC.Lam.CtorInfo) : PhysVal → Prop
  | .imm (.ctor0 c) => c.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey ctors c.key = some c
  | _ => True

/-- Canonical constructor metadata across all live cells of `st`. -/
def PhysState.canonicalCtors (ctors : List IxCC.Lam.CtorInfo) (st : PhysState) : Prop :=
  ∀ (a rc : Nat) (pb : PhysBody), st.cells[a]? = some (PhysCell.live rc pb) →
    (pb.ctor.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey ctors pb.ctor.key = some pb.ctor) ∧
    (∀ u ∈ pb.fields, PhysVal.canonicalCtor ctors u)

/-! ### Value Type, Well-Formedness, & Monotonicity Lemmas -/

@[simp] theorem flPtr_type {F : Type} : (flPtr : MutSourceValue F).type = mutFreeListsTy := by
  simp [flPtr, MutValue.type, mutFreeListsTy]

@[simp] theorem cellPtrOf_type {F : Type} (sc : SizeClass) (cellAddr : Nat → Nat) (a : Nat) :
    (cellPtrOf sc cellAddr a : MutSourceValue F).type = mutCellTyOf sc := by
  cases sc <;> simp [cellPtrOf, MutValue.type, mutCellTyOf, mutCellSTy, mutCellMTy, mutCellLTy,
    cellTyOf]

@[simp] theorem cellPtr_type {F : Type} (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (a : Nat) :
    (cellPtr cellAddr cellClass a : MutSourceValue F).type = mutCellTyOf (cellClass a) :=
  cellPtrOf_type (cellClass a) cellAddr a

@[simp] theorem encOptCellOf_type {F : Type} (sc : SizeClass) (cellAddr : Nat → Nat)
    (o : Option Nat) :
    (encOptCellOf sc cellAddr o : MutSourceValue F).type = optCellTyOf sc := by
  cases o <;> cases sc <;> simp [encOptCellOf, MutValue.type, optCellTyOf, optCellEnumNameOf,
    optCellSTy, optCellMTy, optCellLTy]

@[simp] theorem encOptCell_type {F : Type} (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (o : Option Nat) :
    (encOptCell cellAddr cellClass o : MutSourceValue F).type = optCellTy := by
  cases o <;> simp [encOptCell, MutValue.type, optCellTy]

@[simp] theorem encFreeLists_type {F : Type} (cellAddr : Nat → Nat) (st : PhysState) :
    (encFreeLists cellAddr st : MutSourceValue F).type = freeListsTy := by
  simp [encFreeLists, MutValue.type, freeListsTy, optCellTyOf]

theorem encVal_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F}
    (h : EncVal ctors cellAddr cellClass pv mv) :
    mv.type = valTy := by
  cases h <;> simp [MutValue.type, valTy]

theorem encBody_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (h : EncBody ctors cellAddr cellClass ram sc pb mv) :
    mv.type = objBodyTyOf sc := by
  cases h with
  | shell _ _ _ =>
    cases sc <;> simp [MutValue.type, objBodyTyOf, objBodyEnumNameOf,
      objBodySTy, objBodyMTy, objBodyLTy]
  | ctor _ _ _ _ _ _ _ =>
    cases sc <;> simp [MutValue.type, objBodyTyOf, objBodyEnumNameOf,
      objBodySTy, objBodyMTy, objBodyLTy]
  | arr _ _ _ _ _ _ _ _ _ =>
    simp [MutValue.type, objBodyTyOf, objBodySTy]

theorem encCell_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pc : PhysCell} {cv : MutSourceValue F}
    (h : EncCell ctors cellAddr cellClass ram sc pc cv) :
    cv.type = cellTyOf sc := by
  cases h <;> cases sc <;> simp [MutValue.type, cellTyOf, cellEnumNameOf,
    cellSTy, cellMTy, cellLTy]

theorem encOptCellOf_wellFormed {F : Type} (ctors : List IxCC.Lam.CtorInfo)
    (sc : SizeClass) (cellAddr : Nat → Nat) (o : Option Nat) :
    (encOptCellOf sc cellAddr o : MutSourceValue F).wellFormed (repEnums ctors) = true := by
  cases o with
  | none =>
    rw [encOptCellOf, MutValue.wellFormed_construct]
    exact ⟨{ name := "None", fields := [] }, repEnums_findConstructor_optCellOf_none ctors sc,
      rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | some a =>
    rw [encOptCellOf, MutValue.wellFormed_construct]
    refine ⟨{ name := "Some", fields := [mutCellTyOf sc] },
      repEnums_findConstructor_optCellOf_some ctors sc, ?_, ?_⟩
    · simp [cellPtrOf_type]
    · intro v hv; simp only [List.mem_singleton] at hv; subst hv
      simp [cellPtrOf]

theorem encOptCell_wellFormed {F : Type} (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (o : Option Nat) :
    (encOptCell cellAddr cellClass o : MutSourceValue F).wellFormed (repEnums ctors) = true := by
  cases o with
  | none =>
    rw [encOptCell, MutValue.wellFormed_construct]
    exact ⟨{ name := "None", fields := [] }, repEnums_findConstructor_optCell_none ctors,
      rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | some a =>
    rw [encOptCell, MutValue.wellFormed_construct]
    refine ⟨{ name := optSomeCtorOf (cellClass a), fields := [mutCellTyOf (cellClass a)] },
      repEnums_findConstructor_optCell_someOf ctors (cellClass a), ?_, ?_⟩
    · simp [cellPtrOf_type]
    · intro v hv; simp only [List.mem_singleton] at hv; subst hv
      simp [cellPtrOf]

theorem encFreeLists_wellFormed {F : Type} (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Nat) (st : PhysState) :
    (encFreeLists cellAddr st : MutSourceValue F).wellFormed (repEnums ctors) = true := by
  simp [encFreeLists, MutValue.wellFormed, encOptCellOf_wellFormed]

theorem encVal_wellFormed {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F}
    (h : EncVal ctors cellAddr cellClass pv mv) :
    mv.wellFormed (repEnums ctors) = true := by
  cases h with
  | nat _ =>
    simp [MutValue.wellFormed, repEnums_findConstructor_val_N, MutValue.type]
  | erased =>
    simp [MutValue.wellFormed, repEnums_findConstructor_val_E]
  | ctor0 _ _ _ _ =>
    simp [MutValue.wellFormed, repEnums_findConstructor_val_C0, MutValue.type]
  | arr0 =>
    simp [MutValue.wellFormed, repEnums_findConstructor_val_Arr0]
  | @ptr a _ =>
    rw [MutValue.wellFormed_construct]
    refine ⟨{ name := valPtrCtorOf (cellClass a), fields := [mutCellTyOf (cellClass a)] },
      repEnums_findConstructor_val_ptrOf ctors (cellClass a), ?_, ?_⟩
    · simp [cellPtrOf_type]
    · intro v hv; simp only [List.mem_singleton] at hv; subst hv
      simp [cellPtrOf]

private theorem encVal_list_types_wf {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pvs : List PhysVal} {mvs : List (MutSourceValue F)}
    (h : List.Forall₂ (EncVal ctors cellAddr cellClass) pvs mvs) :
    mvs.map MutValue.type = List.replicate pvs.length valTy ∧
      ∀ v ∈ mvs, v.wellFormed (repEnums ctors) = true := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    refine ⟨by simp [encVal_type hv, ih.1, List.replicate_succ], ?_⟩
    intro v hmem
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact encVal_wellFormed hv
    · exact ih.2 v hrest

theorem encBody_wellFormed {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (h : EncBody ctors cellAddr cellClass ram sc pb mv) :
    mv.wellFormed (repEnums ctors) = true := by
  cases h with
  | shell _ _ _ =>
    rw [MutValue.wellFormed_construct]
    exact ⟨{ name := "Shell", fields := [] }, repEnums_findConstructor_bodyOf_shell ctors sc,
      rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | @ctor pb idx entry fieldVals sc _ hEntry hArityPos _ hClass hFieldsLen hFields =>
    obtain ⟨hget, _⟩ := ctorEntry?_sound hEntry
    obtain ⟨htys, hwf⟩ := encVal_list_types_wf hFields
    subst hClass
    rw [MutValue.wellFormed_construct]
    refine ⟨{ name := arityCtorName entry.arity, fields := .field :: List.replicate entry.arity valTy },
      repEnums_findConstructor_bodyOf_getElem? hget hArityPos, ?_, ?_⟩
    · simp [MutValue.type, htys, hFieldsLen]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hrest
      · simp
      · exact hwf v hrest
  | arr _ _ _ _ _ _ _ _ _ =>
    simp [MutValue.wellFormed, repEnums_findConstructor_bodyS_arr, MutValue.type, mutValSliceTy]

theorem encCell_wellFormed {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pc : PhysCell} {cv : MutSourceValue F}
    (h : EncCell ctors cellAddr cellClass ram sc pc cv) :
    cv.wellFormed (repEnums ctors) = true := by
  cases h with
  | @live rc pb mvBody _ _ hBody =>
    rw [MutValue.wellFormed_construct]
    refine ⟨{ name := "Live", fields := [.field, objBodyTyOf sc] },
      repEnums_findConstructor_cellOf_live ctors sc, ?_, ?_⟩
    · simp [MutValue.type, encBody_type hBody]
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp
      · exact encBody_wellFormed hBody
  | @free next _ =>
    rw [MutValue.wellFormed_construct]
    refine ⟨{ name := "Free", fields := [optCellTyOf sc] },
      repEnums_findConstructor_cellOf_free ctors sc, ?_, ?_⟩
    · simp [encOptCellOf_type]
    · intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact encOptCellOf_wellFormed ctors sc cellAddr next

theorem encBody_physResetShell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {ctor : IxCC.Fir.CtorInfo} {sc : SizeClass}
    (hNeArr : ctor.key ≠ .arr)
    (hClass : sizeClassOfCtor ctor = sc) :
    EncBody ctors cellAddr cellClass ram sc (physResetShell ctor)
      (.construct (objBodyEnumNameOf sc) "Shell" []) :=
  .shell hNeArr hClass (fun _ hu => List.eq_of_mem_replicate hu)

theorem BodyFreshForRam.of_nonArr {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (hNeArr : pb.ctor.key ≠ .arr)
    (hBody : EncBody ctors cellAddr cellClass ram sc pb mv) :
    BodyFreshForRam ctors st cellAddr cellClass ram sc pb mv :=
  ⟨hBody, fun _ _ _ hEq => by
    subst hEq
    obtain ⟨_, _, _, hCtor, _⟩ := encBody_arr_inv hBody
    exact absurd (by simp [hCtor, IxCC.Fir.arrInfo]) hNeArr⟩

theorem BodyFreshForRam.of_shell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pb : PhysBody}
    (hNeArr : pb.ctor.key ≠ .arr)
    (hClass : sizeClassOfCtor pb.ctor = sc)
    (hErased : ∀ u ∈ pb.fields, u = .imm .erased) :
    BodyFreshForRam ctors st cellAddr cellClass ram sc pb
      (.construct (objBodyEnumNameOf sc) "Shell" []) :=
  BodyFreshForRam.of_nonArr hNeArr (.shell hNeArr hClass hErased)

theorem BodyFreshForRam.of_ctor {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {pb : PhysBody} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    {fieldVals : List (MutSourceValue F)}
    (hNeArr : pb.ctor.key ≠ .arr)
    (hEntry : ctorEntry? ctors pb.ctor.key = some (idx, entry))
    (hArityPos : entry.arity > 0)
    (hCtorArity : pb.ctor.arity = entry.arity)
    (hClass : sizeClassOfArity entry.arity = sc)
    (hFieldsLen : pb.fields.length = entry.arity)
    (hFields : List.Forall₂ (EncVal ctors cellAddr cellClass) pb.fields fieldVals) :
    BodyFreshForRam ctors st cellAddr cellClass ram sc pb
      (.construct (objBodyEnumNameOf sc) (arityCtorName entry.arity)
        (.field (idx : F) :: fieldVals)) :=
  BodyFreshForRam.of_nonArr hNeArr
    (.ctor hNeArr hEntry hArityPos hCtorArity hClass hFieldsLen hFields)

theorem BodyFreshForRam.of_arr {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {pb : PhysBody} {len base cap : Nat}
    (hBody : EncBody ctors cellAddr cellClass ram .small pb
      (.construct objBodySEnumName "Arr" [.field (len : F), .mutSlice valTy base cap]))
    (hDisj : SliceDisjoint st cellAddr ram base cap) :
    BodyFreshForRam ctors st cellAddr cellClass ram .small pb
      (.construct objBodySEnumName "Arr" [.field (len : F), .mutSlice valTy base cap]) := by
  refine ⟨hBody, ?_⟩
  intro lenF base' cap' hEq
  simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hEq
  obtain ⟨_, _, _, ⟨_, rfl, rfl⟩, _⟩ := hEq
  exact hDisj

theorem encBody_mono {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {c₁ c₂ : Nat → Nat} {k₁ k₂ : Nat → SizeClass} {ram₁ ram₂ : MutRam F}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂)
    (hBody : EncBody ctors c₁ k₁ ram₁ sc pb mv)
    (hSlice : ∀ lenF base cap,
      mv = .construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy base cap] →
      base + cap ≤ ram₂.length ∧ ∀ j < cap, ram₂[base + j]? = ram₁[base + j]?) :
    EncBody ctors c₂ k₂ ram₂ sc pb mv := by
  cases hBody with
  | shell hNeArr hClass hErased =>
    exact .shell hNeArr hClass hErased
  | ctor hNeArr hEntry hArityPos hCtorArity hClass hFieldsLen hFields =>
    refine .ctor hNeArr hEntry hArityPos hCtorArity hClass hFieldsLen ?_
    exact hFields.imp (fun _ _ hv => hv.mono hext)
  | @arr pb len base cap hCtor hLenPos hLenLeCap hCapLt hFieldsLen hBasePos _ hElems hSlots =>
    obtain ⟨hEnd₂, hAgree⟩ := hSlice (len : F) base cap rfl
    refine .arr hCtor hLenPos hLenLeCap hCapLt hFieldsLen hBasePos hEnd₂ ?_ ?_
    · intro j hj
      obtain ⟨v, hv, henc⟩ := hElems j hj
      exact ⟨v, (hAgree j (by omega)).trans hv, henc.mono hext⟩
    · intro j hj
      obtain ⟨v, hv, hty, hwf⟩ := hSlots j hj
      exact ⟨v, (hAgree j hj).trans hv, hty, hwf⟩

theorem encCell_mono {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {c₁ c₂ : Nat → Nat} {k₁ k₂ : Nat → SizeClass} {ram₁ ram₂ : MutRam F}
    {sc : SizeClass} {pc : PhysCell} {cv : MutSourceValue F}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂)
    (hCell : EncCell ctors c₁ k₁ ram₁ sc pc cv)
    (hSlice : ∀ rcF lenF base cap,
      cv = .construct cellSEnumName "Live"
        [.field rcF, .construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy base cap]] →
      base + cap ≤ ram₂.length ∧ ∀ j < cap, ram₂[base + j]? = ram₁[base + j]?) :
    EncCell ctors c₂ k₂ ram₂ sc pc cv := by
  cases hCell with
  | @live rc pb mvBody hRcPos hRcLt hBody =>
    refine .live hRcPos hRcLt (encBody_mono hext hBody ?_)
    intro lenF base cap hEq
    subst hEq
    obtain ⟨rfl, _⟩ := encBody_arr_inv hBody
    exact hSlice (rc : F) lenF base cap rfl
  | @free next hNext =>
    rw [← encOptCellOf_eq_of_extends hext hNext.toLive]
    exact .free (hNext.mono hext)

theorem ctorEntry?_idx_lt {ctors : List IxCC.Lam.CtorInfo} {k : IxCC.Key.CtorKey}
    {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (h : ctorEntry? ctors k = some (idx, entry)) :
    idx < ctors.length :=
  (List.getElem?_eq_some_iff.mp (ctorEntry?_sound h).1).1

/-! ### `RamRel`, `RamHeadersOnly`, & Slice Structural Lemmas -/

theorem RamHeadersOnly.refl {F : Type} (n : Nat) (cellAddr : Nat → Nat) (ram : MutRam F) :
    RamHeadersOnly n cellAddr ram ram :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem RamHeadersOnly.trans {F : Type} {n : Nat} {cellAddr : Nat → Nat}
    {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RamHeadersOnly n cellAddr r₁ r₂) (h₂₃ : RamHeadersOnly n cellAddr r₂ r₃) :
    RamHeadersOnly n cellAddr r₁ r₃ :=
  ⟨h₂₃.1.trans h₁₂.1, fun addr h0 hb => (h₂₃.2 addr h0 hb).trans (h₁₂.2 addr h0 hb)⟩

theorem RamHeadersOnly.set_zero {F : Type} (n : Nat) (cellAddr : Nat → Nat)
    (ram : MutRam F) (v : MutSourceValue F) :
    RamHeadersOnly n cellAddr ram (ram.set 0 v) := by
  refine ⟨List.length_set, fun addr h0 _ => ?_⟩
  rw [List.getElem?_set_ne (by omega)]

theorem RamHeadersOnly.set_cell {F : Type} {n a : Nat} (cellAddr : Nat → Nat)
    (ram : MutRam F) (v : MutSourceValue F) (ha : a < n) :
    RamHeadersOnly n cellAddr ram (ram.set (cellAddr a) v) := by
  refine ⟨List.length_set, fun addr _ hb => ?_⟩
  have hne : cellAddr a ≠ addr := (hb a ha).symm
  rw [List.getElem?_set_ne hne]

theorem RamHeadersOnly.toPreserves {F : Type} {n : Nat} {cellAddr : Nat → Nat}
    {ram ram' : MutRam F} (h : RamHeadersOnly n cellAddr ram ram') :
    RamPreservesOutsideHeaders n cellAddr ram ram' :=
  ⟨by rw [h.1], fun addr _ h0 hb => h.2 addr h0 hb⟩

theorem RamHeadersOnly.slice_eq {F : Type} {n : Nat} {cellAddr : Nat → Nat}
    {ram ram' : MutRam F} {base cap : Nat}
    (h : RamHeadersOnly n cellAddr ram ram')
    (hBasePos : 0 < base)
    (hNoCell : ∀ b < n, ¬ (base ≤ cellAddr b ∧ cellAddr b < base + cap)) :
    ∀ j < cap, ram'[base + j]? = ram[base + j]? := by
  intro j hj
  apply h.2 (base + j) (by omega)
  intro b hb hEq
  exact hNoCell b hb ⟨by omega, by omega⟩

theorem RamPreservesOutsideHeaders.slice_eq {F : Type} {n : Nat} {cellAddr : Nat → Nat}
    {ram ram' : MutRam F} {base cap : Nat}
    (h : RamPreservesOutsideHeaders n cellAddr ram ram')
    (hBasePos : 0 < base)
    (hBaseEnd : base + cap ≤ ram.length)
    (hNoCell : ∀ b < n, ¬ (base ≤ cellAddr b ∧ cellAddr b < base + cap)) :
    ∀ j < cap, ram'[base + j]? = ram[base + j]? := by
  intro j hj
  apply h.2 (base + j) (by omega) (by omega)
  intro b hb hEq
  exact hNoCell b hb ⟨by omega, by omega⟩

theorem ramRel_empty {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo) :
    RamRel ctors PhysState.empty (fun _ => 0) (fun _ => .small)
      [encFreeLists (F := F) (fun _ => 0) PhysState.empty] where
  ramPos := by simp
  flAt0 := rfl
  flLive := fun sc a h => by simp [PhysState.flOf_empty] at h
  addrPos := fun _ ha => by simp [PhysState.empty] at ha
  addrOut := fun _ _ => rfl
  addrInj := fun _ _ ha => by simp [PhysState.empty] at ha
  cellEnc := fun _ ha => by simp [PhysState.empty] at ha
  sliceNoCell := fun _ _ _ hc => by rcases hc with ⟨_, _, _, _, ha, _⟩; simp [PhysState.empty] at ha
  sliceDisj := fun _ _ _ _ _ _ hc => by rcases hc with ⟨_, _, _, _, ha, _⟩; simp [PhysState.empty] at ha

theorem ramRel_get_fl {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    (h : RamRel ctors st cellAddr cellClass ram) :
    ram[0]? = some (encFreeLists cellAddr st) :=
  h.flAt0

theorem ramRel_addr_lt_of_pos {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    (h : RamRel ctors st cellAddr cellClass ram) {a : Nat} (hpos : 0 < cellAddr a) :
    a < st.cells.length := by
  by_contra hge
  have h0 := h.addrOut a (by omega)
  omega

theorem ramRel_addr_lt_of_cell_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {a : Nat} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hget : ram[cellAddr a]? = some cv) (hty : cv.type = cellTyOf sc) :
    a < st.cells.length ∧ cellClass a = sc := by
  have ha : a < st.cells.length := by
    by_contra hge
    have h0 := h.addrOut a (by omega)
    rw [h0, h.flAt0, Option.some.injEq] at hget
    subst hget
    rw [encFreeLists_type] at hty
    cases sc <;> simp [freeListsTy, cellTyOf, cellSTy, cellMTy, cellLTy] at hty
  obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha
  rw [hget, Option.some.injEq] at hmv
  subst hmv
  have hty' : cellTyOf (cellClass a) = cellTyOf sc := (encCell_type henc).symm.trans hty
  exact ⟨ha, cellTyOf_inj hty'⟩

theorem ramRel_get_cell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {a : Nat} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hget : ram[cellAddr a]? = some cv) (hty : cv.type = cellTyOf sc) :
    ∃ pc, st.cells[a]? = some pc ∧ a < st.cells.length ∧ cellClass a = sc ∧
      pc.sizeClass = toHeapClass sc ∧ EncCell ctors cellAddr cellClass ram sc pc cv := by
  obtain ⟨ha, hcl⟩ := ramRel_addr_lt_of_cell_type h hget hty
  obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha
  rw [hget, Option.some.injEq] at hmv
  subst hmv
  rw [hcl] at henc
  exact ⟨st.cells[a]'ha, List.getElem?_eq_getElem ha, ha, hcl, encCell_sizeClass henc, henc⟩

theorem ramRel_get_cell_of_st {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {a : Nat} {pc : PhysCell}
    (h : RamRel ctors st cellAddr cellClass ram) (hget : st.cells[a]? = some pc) :
    ∃ cv, ram[cellAddr a]? = some cv ∧ 0 < cellAddr a ∧
      pc.sizeClass = toHeapClass (cellClass a) ∧
      EncCell ctors cellAddr cellClass ram (cellClass a) pc cv := by
  have ha : a < st.cells.length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha
  have hpc : st.cells[a]'ha = pc := by
    rw [List.getElem?_eq_getElem ha, Option.some.injEq] at hget
    exact hget
  rw [hpc] at henc
  exact ⟨mv, hmv, (h.addrPos a ha).1, encCell_sizeClass henc, henc⟩

theorem ramRel_cellOwnsSlice_bounds {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {a base cap : Nat}
    (h : RamRel ctors st cellAddr cellClass ram) (ho : CellOwnsSlice st cellAddr ram a base cap) :
    0 < base ∧ base + cap ≤ ram.length ∧ cap < rcLimit := by
  rcases ho with ⟨rc, pb, rcF, lenF, _, hstCell, _, hramCell⟩
  obtain ⟨cv, hcv, _, _, henc⟩ := ramRel_get_cell_of_st h hstCell
  rw [hramCell, Option.some.injEq] at hcv
  subst hcv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCapLt, _, hBasePos, hBaseEnd, _, _⟩ :=
    encCell_live_arr_inv henc
  exact ⟨hBasePos, hBaseEnd, hCapLt⟩

theorem ramRel_cellOwnsSlice_of_arr {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {a : Nat} {rcF lenF : F} {base cap : Nat}
    (h : RamRel ctors st cellAddr cellClass ram)
    (ha : a < st.cells.length)
    (hramCell : ram[cellAddr a]? = some (.construct cellSEnumName "Live"
      [.field rcF, .construct objBodySEnumName "Arr"
        [.field lenF, .mutSlice valTy base cap]])) :
    CellOwnsSlice st cellAddr ram a base cap := by
  obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha
  rw [hramCell, Option.some.injEq] at hmv
  subst hmv
  obtain ⟨_, rc, len, pb, hpc, _, _, _, _, hCtor, _, _, _, _, _, _, _, _⟩ :=
    encCell_live_arr_inv henc
  exact ⟨rc, pb, rcF, lenF, ha, by rw [List.getElem?_eq_getElem ha, hpc],
    by simp [hCtor, IxCC.Fir.arrInfo], hramCell⟩

theorem ramRel_set_fl {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    (h : RamRel ctors st cellAddr cellClass ram) (sc : SizeClass)
    {next : Option Nat} (hnext : OptAddrLiveOf cellAddr cellClass sc next) :
    RamRel ctors (st.setFl (toHeapClass sc) next) cellAddr cellClass
      (ram.set 0 (encFreeLists cellAddr (st.setFl (toHeapClass sc) next))) := by
  let st' := st.setFl (toHeapClass sc) next
  let ram' := ram.set 0 (encFreeLists cellAddr st')
  have hho : RamHeadersOnly st.cells.length cellAddr ram ram' :=
    RamHeadersOnly.set_zero _ _ _ _
  have hcellGet : ∀ a < st.cells.length, ram'[cellAddr a]? = ram[cellAddr a]? := by
    intro a ha
    have hpos := (h.addrPos a ha).1
    exact List.getElem?_set_ne (by omega)
  have hcellsEq : st'.cells = st.cells := PhysState.cells_setFl st (toHeapClass sc) next
  have howns : ∀ a b c,
      CellOwnsSlice st' cellAddr ram' a b c ↔ CellOwnsSlice st cellAddr ram a b c := by
    intro a b c
    constructor <;> rintro ⟨rc, pb, rcF, lenF, ha, hc, hka, hrg⟩
    · rw [hcellsEq] at ha hc
      rw [hcellGet a ha] at hrg
      exact ⟨rc, pb, rcF, lenF, ha, hc, hka, hrg⟩
    · exact ⟨rc, pb, rcF, lenF, by rw [hcellsEq]; exact ha, by rw [hcellsEq]; exact hc, hka,
        (hcellGet a ha).trans hrg⟩
  refine
    { ramPos := by simpa [ram'] using h.ramPos
      flAt0 := by simp [List.getElem?_set_self h.ramPos]
      flLive := fun sc' => by
        by_cases hsc : sc' = sc
        · subst hsc
          simpa [st', PhysState.flOf_setFl_self] using hnext
        · have hne : toHeapClass sc ≠ toHeapClass sc' := fun heq => hsc (toHeapClass_inj heq).symm
          rw [show st'.flOf (toHeapClass sc') = st.flOf (toHeapClass sc') from
            PhysState.flOf_setFl_ne st hne next]
          exact h.flLive sc'
      addrPos := fun a ha => by
        rw [hcellsEq] at ha
        simpa [ram'] using h.addrPos a ha
      addrOut := fun a ha => by
        rw [hcellsEq] at ha
        exact h.addrOut a ha
      addrInj := fun a₁ a₂ h₁ h₂ => by
        rw [hcellsEq] at h₁ h₂
        exact h.addrInj a₁ a₂ h₁ h₂
      cellEnc := ?_
      sliceNoCell := fun a b c ho => by
        rw [hcellsEq]
        exact h.sliceNoCell a b c ((howns a b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  intro a ha
  have ha' : a < st.cells.length := by rwa [hcellsEq] at ha
  obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha'
  refine ⟨mv, (hcellGet a ha').trans hmv, ?_⟩
  have hgetEq : st'.cells[a]'ha = st.cells[a]'ha' := by simp [st']
  rw [hgetEq]
  refine encCell_mono (.refl _ _) henc ?_
  intro rcF lenF base cap hEq
  subst hEq
  have ho := ramRel_cellOwnsSlice_of_arr h ha' hmv
  obtain ⟨hBasePos, hBaseEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
  exact ⟨by simpa [ram'] using hBaseEnd, hho.slice_eq hBasePos (h.sliceNoCell a base cap ho)⟩

/-- Update a cell header `ram[cellAddr a]` at size class `cellClass a` with a cell whose slice
(if live array) is disjoint from all cell headers and all other live array cells' slices. -/
theorem ramRel_set_cell_gen {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {a : Nat} {pc : PhysCell} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (ha : a < st.cells.length)
    (hpc : EncCell ctors cellAddr cellClass ram (cellClass a) pc cv)
    (hSliceNew : ∀ rcF lenF base cap,
      cv = .construct cellSEnumName "Live"
        [.field rcF, .construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy base cap]] →
      (∀ a' < st.cells.length, ¬ (base ≤ cellAddr a' ∧ cellAddr a' < base + cap)) ∧
      (∀ a' b' c', CellOwnsSlice st cellAddr ram a' b' c' → a' ≠ a →
        base + cap ≤ b' ∨ b' + c' ≤ base)) :
    RamRel ctors { st with cells := st.cells.set a pc } cellAddr cellClass
      (ram.set (cellAddr a) cv) := by
  have hposA : 0 < cellAddr a ∧ cellAddr a < ram.length := h.addrPos a ha
  have hho : RamHeadersOnly st.cells.length cellAddr ram (ram.set (cellAddr a) cv) :=
    RamHeadersOnly.set_cell cellAddr ram cv ha
  have howns_ne : ∀ a' b c, a' ≠ a →
      (CellOwnsSlice { st with cells := st.cells.set a pc } cellAddr (ram.set (cellAddr a) cv) a' b c →
       CellOwnsSlice st cellAddr ram a' b c) := by
    intro a' b c hne ⟨rc, pb, rcF, lenF, ha', hst', hka, hrg'⟩
    simp only [List.length_set] at ha'
    rw [List.getElem?_set_ne hne.symm] at hst'
    have haddrNe : cellAddr a ≠ cellAddr a' := fun heq => hne.symm (h.addrInj a a' ha ha' heq)
    rw [List.getElem?_set_ne haddrNe] at hrg'
    exact ⟨rc, pb, rcF, lenF, ha', hst', hka, hrg'⟩
  have howns_eq : ∀ b c,
      CellOwnsSlice { st with cells := st.cells.set a pc } cellAddr (ram.set (cellAddr a) cv) a b c →
      ∃ rcF lenF, cv = .construct cellSEnumName "Live"
        [.field rcF, .construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy b c]] := by
    intro b c ⟨_, _, rcF, lenF, _, _, _, hrg⟩
    rw [List.getElem?_set_self hposA.2, Option.some.injEq] at hrg
    exact ⟨rcF, lenF, hrg⟩
  refine
    { ramPos := by simpa using h.ramPos
      flAt0 := by rw [List.getElem?_set_ne (by omega)]; exact h.flAt0
      flLive := fun sc => by
        have hflEq : ({ st with cells := st.cells.set a pc } : PhysState).flOf (toHeapClass sc) =
            st.flOf (toHeapClass sc) := by cases sc <;> rfl
        rw [hflEq]; exact h.flLive sc
      addrPos := by simpa using h.addrPos
      addrOut := by simpa using h.addrOut
      addrInj := by simpa using h.addrInj
      cellEnc := ?_
      sliceNoCell := ?_
      sliceDisj := ?_ }
  · intro i hi
    have hi' : i < st.cells.length := by simpa using hi
    by_cases hia : i = a
    · subst hia
      refine ⟨cv, List.getElem?_set_self hposA.2, ?_⟩
      simp only [List.getElem_set_self]
      refine encCell_mono (.refl _ _) hpc ?_
      intro rcF lenF base cap hEq
      have hNoCell := (hSliceNew rcF lenF base cap hEq).1
      rw [hEq] at hpc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hBasePos, hBaseEnd, _, _⟩ :=
        encCell_live_arr_inv hpc
      exact ⟨by simpa using hBaseEnd, hho.slice_eq hBasePos hNoCell⟩
    · have haddrNe : cellAddr a ≠ cellAddr i := fun heq => hia (h.addrInj a i ha hi' heq).symm
      obtain ⟨mv, hmv, henc⟩ := h.cellEnc i hi'
      refine ⟨mv, by rw [List.getElem?_set_ne haddrNe]; exact hmv, ?_⟩
      simp only [List.getElem_set_ne (Ne.symm hia)]
      refine encCell_mono (.refl _ _) henc ?_
      intro rcF lenF base cap hEq
      subst hEq
      have ho := ramRel_cellOwnsSlice_of_arr h hi' hmv
      obtain ⟨hBasePos, hBaseEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
      exact ⟨by simpa using hBaseEnd, hho.slice_eq hBasePos (h.sliceNoCell i base cap ho)⟩
  · intro i base cap ho a' ha'
    simp only [List.length_set] at ha'
    by_cases hia : i = a
    · subst hia
      obtain ⟨rcF, lenF, hEq⟩ := howns_eq base cap ho
      exact (hSliceNew rcF lenF base cap hEq).1 a' ha'
    · exact h.sliceNoCell i base cap (howns_ne i base cap hia ho) a' ha'
  · intro a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne
    by_cases h1 : a₁ = a
    · subst h1
      obtain ⟨rcF, lenF, hEq⟩ := howns_eq b₁ c₁ ho₁
      exact (hSliceNew rcF lenF b₁ c₁ hEq).2 a₂ b₂ c₂ (howns_ne a₂ b₂ c₂ hne.symm ho₂) hne.symm
    · by_cases h2 : a₂ = a
      · subst h2
        obtain ⟨rcF, lenF, hEq⟩ := howns_eq b₂ c₂ ho₂
        exact ((hSliceNew rcF lenF b₂ c₂ hEq).2 a₁ b₁ c₁ (howns_ne a₁ b₁ c₁ h1 ho₁) h1).symm
      · exact h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂
          (howns_ne a₁ b₁ c₁ h1 ho₁) (howns_ne a₂ b₂ c₂ h2 ho₂) hne

/-- Update cell `a` with a `.free` cell or non-array `.live` constructor/shell cell. -/
theorem ramRel_set_cell_nonArr {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {a : Nat} {pc : PhysCell} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram) (ha : a < st.cells.length)
    (hpc : EncCell ctors cellAddr cellClass ram (cellClass a) pc cv)
    (hNonArr : ∀ rcF lenF base cap,
      cv ≠ .construct cellSEnumName "Live"
        [.field rcF, .construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy base cap]]) :
    RamRel ctors { st with cells := st.cells.set a pc } cellAddr cellClass
      (ram.set (cellAddr a) cv) :=
  ramRel_set_cell_gen h ha hpc (fun rcF lenF base cap hEq => absurd hEq (hNonArr rcF lenF base cap))

/-- Update cell `a` (of size class `sc = cellClass a`) with a fresh body (`BodyFreshForRam` —
shell, constructor, OR fresh disjoint array). -/
theorem ramRel_set_cell_fresh {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {a rc : Nat} {pb : PhysBody} {mv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram) (ha : a < st.cells.length)
    (hClass : cellClass a = sc)
    (hRcPos : 1 ≤ rc) (hRcLt : rc < rcLimit)
    (hfresh : BodyFreshForRam ctors st cellAddr cellClass ram sc pb mv) :
    RamRel ctors { st with cells := st.cells.set a (.live rc pb) } cellAddr cellClass
      (ram.set (cellAddr a) (.construct (cellEnumNameOf sc) "Live" [.field (rc : F), mv])) := by
  have hce : EncCell ctors cellAddr cellClass ram (cellClass a) (.live rc pb)
      (.construct (cellEnumNameOf sc) "Live" [.field (rc : F), mv]) := by
    rw [hClass]; exact .live hRcPos hRcLt hfresh.1
  refine ramRel_set_cell_gen h ha hce ?_
  intro rcF lenF base cap hEq
  simp only [MutValue.construct.injEq, List.cons.injEq] at hEq
  obtain ⟨_, _, _, hBodyEq, _⟩ := hEq
  have hdisj := hfresh.2 lenF base cap hBodyEq
  exact ⟨hdisj.2.2.1, fun a' b' c' ho _ => hdisj.2.2.2 a' b' c' ho⟩

/-- Update an existing live cell `a` in place keeping its exact same `mvBody` (used by `rt_rc_inc`,
`rt_rc_dec_<sc>` for `rc > 1`, and `rt_ensure_unique_<sc>`). -/
theorem ramRel_set_cell_same_body {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {a rc₀ rc₁ : Nat} {pb : PhysBody} {mvBody : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram) (ha : a < st.cells.length)
    (hClass : cellClass a = sc)
    (hramCell : ram[cellAddr a]? = some (.construct (cellEnumNameOf sc) "Live"
      [.field (rc₀ : F), mvBody]))
    (hRcPos : 1 ≤ rc₁) (hRcLt : rc₁ < rcLimit)
    (hBody : EncBody ctors cellAddr cellClass ram sc pb mvBody) :
    RamRel ctors { st with cells := st.cells.set a (.live rc₁ pb) } cellAddr cellClass
      (ram.set (cellAddr a) (.construct (cellEnumNameOf sc) "Live" [.field (rc₁ : F), mvBody])) := by
  have hce : EncCell ctors cellAddr cellClass ram (cellClass a) (.live rc₁ pb)
      (.construct (cellEnumNameOf sc) "Live" [.field (rc₁ : F), mvBody]) := by
    rw [hClass]; exact .live hRcPos hRcLt hBody
  refine ramRel_set_cell_gen h ha hce ?_
  intro rcF lenF base cap hEq
  simp only [MutValue.construct.injEq, List.cons.injEq] at hEq
  obtain ⟨hEn, _, _, hBodyEq, _⟩ := hEq
  have hsc : sc = .small := cellEnumNameOf_inj hEn
  subst hsc
  rw [hBodyEq] at hramCell
  have ho := ramRel_cellOwnsSlice_of_arr h ha hramCell
  exact ⟨h.sliceNoCell a base cap ho,
    fun a' b' c' ho' hne => h.sliceDisj a base cap a' b' c' ho ho' hne.symm⟩

/-- Append a new live cell of size class `sc` with a fresh body (`BodyFreshForRam`) at
`ram.length`, extending `cellAddr` and `cellClass` monotonically. -/
theorem ramRel_append_cell_fresh {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {rc : Nat} {pb : PhysBody} {mv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hRcPos : 1 ≤ rc) (hRcLt : rc < rcLimit)
    (hfresh : BodyFreshForRam ctors st cellAddr cellClass ram sc pb mv) :
    let cellAddr' := Function.update cellAddr st.cells.length ram.length
    let cellClass' := Function.update cellClass st.cells.length sc
    let cv : MutSourceValue F := .construct (cellEnumNameOf sc) "Live" [.field (rc : F), mv]
    CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
    0 < cellAddr' st.cells.length ∧
    cellClass' st.cells.length = sc ∧
    RamPreservesOutsideHeaders st.cells.length cellAddr ram (ram ++ [cv]) ∧
    RamRel ctors { st with cells := st.cells ++ [.live rc pb] } cellAddr' cellClass'
      (ram ++ [cv]) := by
  dsimp only
  set cellAddr' := Function.update cellAddr st.cells.length ram.length
  set cellClass' := Function.update cellClass st.cells.length sc
  set cv : MutSourceValue F := .construct (cellEnumNameOf sc) "Live" [.field (rc : F), mv]
  have hext : CellAddrExtends cellAddr cellClass cellAddr' cellClass' := by
    intro a ha
    have hlt : a < st.cells.length := ramRel_addr_lt_of_pos h ha
    exact ⟨Function.update_of_ne (Nat.ne_of_lt hlt) _ _,
      Function.update_of_ne (Nat.ne_of_lt hlt) _ _⟩
  have hnewPos : 0 < cellAddr' st.cells.length := by
    simp [cellAddr', h.ramPos]
  have hnewClass : cellClass' st.cells.length = sc := by
    simp [cellClass']
  have hpres : RamPreservesOutsideHeaders st.cells.length cellAddr ram (ram ++ [cv]) :=
    ⟨by simp, fun addr hlt _ _ => List.getElem?_append_left hlt⟩
  have howns_old : ∀ i b c, i < st.cells.length →
      CellOwnsSlice { st with cells := st.cells ++ [.live rc pb] } cellAddr' (ram ++ [cv]) i b c →
      CellOwnsSlice st cellAddr ram i b c := by
    intro i b c hi ⟨rc', pb', rcF, lenF, _, hst', hka, hrg'⟩
    rw [List.getElem?_append_left hi] at hst'
    have hca : cellAddr' i = cellAddr i := Function.update_of_ne (Nat.ne_of_lt hi) _ _
    rw [hca, List.getElem?_append_left (h.addrPos i hi).2] at hrg'
    exact ⟨rc', pb', rcF, lenF, hi, hst', hka, hrg'⟩
  have howns_new : ∀ b c,
      CellOwnsSlice { st with cells := st.cells ++ [.live rc pb] } cellAddr' (ram ++ [cv])
        st.cells.length b c →
      ∃ lenF, mv = .construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy b c] := by
    intro b c ⟨_, _, _, lenF, _, _, _, hrg⟩
    simp only [cellAddr', Function.update_self, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, cv, MutValue.construct.injEq,
      List.cons.injEq] at hrg
    exact ⟨lenF, hrg.2.2.2.1⟩
  refine ⟨hext, hnewPos, hnewClass, hpres, ?_⟩
  refine
    { ramPos := by simp
      flAt0 := by
        change (ram ++ [cv])[0]? = some (encFreeLists cellAddr' st)
        rw [List.getElem?_append_left h.ramPos, encFreeLists_eq_of_extends hext h.flLive]
        exact h.flAt0
      flLive := fun sc' => by
        have hflEq : ({ st with cells := st.cells ++ [.live rc pb] } : PhysState).flOf
            (toHeapClass sc') = st.flOf (toHeapClass sc') := by cases sc' <;> rfl
        rw [hflEq]
        exact (h.flLive sc').mono hext
      addrPos := ?_
      addrOut := ?_
      addrInj := ?_
      cellEnc := ?_
      sliceNoCell := ?_
      sliceDisj := ?_ }
  · intro a ha
    simp only [List.length_append, List.length_singleton] at ha
    by_cases hlt : a < st.cells.length
    · rw [show cellAddr' a = cellAddr a from Function.update_of_ne (Nat.ne_of_lt hlt) _ _]
      have hp := h.addrPos a hlt
      exact ⟨hp.1, by simp; omega⟩
    · have heq : a = st.cells.length := by omega
      subst heq
      simp [cellAddr', h.ramPos]
  · intro a ha
    simp only [List.length_append, List.length_singleton] at ha
    rw [show cellAddr' a = cellAddr a from Function.update_of_ne (by omega) _ _]
    exact h.addrOut a (by omega)
  · intro a₁ a₂ h₁ h₂ hEq
    simp only [List.length_append, List.length_singleton] at h₁ h₂
    by_cases hl1 : a₁ < st.cells.length <;> by_cases hl2 : a₂ < st.cells.length
    · rw [show cellAddr' a₁ = cellAddr a₁ from Function.update_of_ne (Nat.ne_of_lt hl1) _ _,
          show cellAddr' a₂ = cellAddr a₂ from Function.update_of_ne (Nat.ne_of_lt hl2) _ _] at hEq
      exact h.addrInj a₁ a₂ hl1 hl2 hEq
    · have he2 : a₂ = st.cells.length := by omega
      subst he2
      rw [show cellAddr' a₁ = cellAddr a₁ from Function.update_of_ne (Nat.ne_of_lt hl1) _ _,
          show cellAddr' st.cells.length = ram.length from Function.update_self ..] at hEq
      have := (h.addrPos a₁ hl1).2; omega
    · have he1 : a₁ = st.cells.length := by omega
      subst he1
      rw [show cellAddr' st.cells.length = ram.length from Function.update_self ..,
          show cellAddr' a₂ = cellAddr a₂ from Function.update_of_ne (Nat.ne_of_lt hl2) _ _] at hEq
      have := (h.addrPos a₂ hl2).2; omega
    · omega
  · intro a ha
    simp only [List.length_append, List.length_singleton] at ha
    by_cases hlt : a < st.cells.length
    · have hca : cellAddr' a = cellAddr a := Function.update_of_ne (Nat.ne_of_lt hlt) _ _
      have hcc : cellClass' a = cellClass a := Function.update_of_ne (Nat.ne_of_lt hlt) _ _
      obtain ⟨mv', hmv', henc⟩ := h.cellEnc a hlt
      refine ⟨mv', by rw [hca, List.getElem?_append_left (h.addrPos a hlt).2]; exact hmv', ?_⟩
      simp only [List.getElem_append_left hlt, hcc]
      refine encCell_mono hext henc ?_
      intro rcF lenF base cap hEq
      subst hEq
      have ho := ramRel_cellOwnsSlice_of_arr h hlt hmv'
      obtain ⟨_, hBaseEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
      exact ⟨by simp; omega, fun j hj => List.getElem?_append_left (by omega)⟩
    · have heq : a = st.cells.length := by omega
      subst heq
      refine ⟨cv, ?_, ?_⟩
      · simp [cellAddr']
      · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero, hnewClass]
        refine .live hRcPos hRcLt (encBody_mono hext hfresh.1 ?_)
        intro lenF base cap hEq
        have hdisj := hfresh.2 lenF base cap hEq
        exact ⟨by simp; have := hdisj.2.1; omega,
          fun j hj => List.getElem?_append_left (by have := hdisj.2.1; omega)⟩
  · intro i base cap ho a' ha'
    simp only [List.length_append, List.length_singleton] at ha'
    have hiLen : i < st.cells.length + 1 := by
      rcases ho with ⟨_, _, _, _, hi, _⟩; simpa using hi
    by_cases hilt : i < st.cells.length
    · have hoOld := howns_old i base cap hilt ho
      obtain ⟨_, hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h hoOld
      by_cases ha'lt : a' < st.cells.length
      · rw [show cellAddr' a' = cellAddr a' from Function.update_of_ne (Nat.ne_of_lt ha'lt) _ _]
        exact h.sliceNoCell i base cap hoOld a' ha'lt
      · have ha'eq : a' = st.cells.length := by omega
        subst ha'eq
        rw [show cellAddr' st.cells.length = ram.length from Function.update_self ..]
        omega
    · have hieq : i = st.cells.length := by omega
      subst hieq
      obtain ⟨lenF, hmvEq⟩ := howns_new base cap ho
      have hdisj := hfresh.2 lenF base cap hmvEq
      by_cases ha'lt : a' < st.cells.length
      · rw [show cellAddr' a' = cellAddr a' from Function.update_of_ne (Nat.ne_of_lt ha'lt) _ _]
        exact hdisj.2.2.1 a' ha'lt
      · have ha'eq : a' = st.cells.length := by omega
        subst ha'eq
        rw [show cellAddr' st.cells.length = ram.length from Function.update_self ..]
        have := hdisj.2.1; omega
  · intro a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne
    have h1Len : a₁ < st.cells.length + 1 := by rcases ho₁ with ⟨_, _, _, _, h1, _⟩; simpa using h1
    have h2Len : a₂ < st.cells.length + 1 := by rcases ho₂ with ⟨_, _, _, _, h2, _⟩; simpa using h2
    by_cases hl1 : a₁ < st.cells.length <;> by_cases hl2 : a₂ < st.cells.length
    · exact h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂
        (howns_old a₁ b₁ c₁ hl1 ho₁) (howns_old a₂ b₂ c₂ hl2 ho₂) hne
    · have he2 : a₂ = st.cells.length := by omega
      subst he2
      obtain ⟨lenF, hmvEq⟩ := howns_new b₂ c₂ ho₂
      exact ((hfresh.2 lenF b₂ c₂ hmvEq).2.2.2 a₁ b₁ c₁ (howns_old a₁ b₁ c₁ hl1 ho₁)).symm
    · have he1 : a₁ = st.cells.length := by omega
      subst he1
      obtain ⟨lenF, hmvEq⟩ := howns_new b₁ c₁ ho₁
      exact (hfresh.2 lenF b₁ c₁ hmvEq).2.2.2 a₂ b₂ c₂ (howns_old a₂ b₂ c₂ hl2 ho₂)
    · omega

/-- Appending a freshly allocated slice `List.replicate cap initVal` to `ram` preserves `RamRel`
and yields `SliceDisjoint` for the new slice `[ram.length, ram.length + cap)`. -/
theorem ramRel_allocSlice {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    (h : RamRel ctors st cellAddr cellClass ram) (initVal : MutSourceValue F) (cap : Nat) :
    RamRel ctors st cellAddr cellClass (ram ++ List.replicate cap initVal) ∧
    SliceDisjoint st cellAddr (ram ++ List.replicate cap initVal) ram.length cap := by
  have hcellGet : ∀ a < st.cells.length,
      (ram ++ List.replicate cap initVal)[cellAddr a]? = ram[cellAddr a]? :=
    fun a ha => List.getElem?_append_left (h.addrPos a ha).2
  have howns : ∀ a b c,
      CellOwnsSlice st cellAddr (ram ++ List.replicate cap initVal) a b c ↔
      CellOwnsSlice st cellAddr ram a b c := by
    intro a b c
    constructor <;> rintro ⟨rc, pb, rcF, lenF, ha, hc, hka, hrg⟩
    · rw [hcellGet a ha] at hrg
      exact ⟨rc, pb, rcF, lenF, ha, hc, hka, hrg⟩
    · exact ⟨rc, pb, rcF, lenF, ha, hc, hka, (hcellGet a ha).trans hrg⟩
  have hram' : RamRel ctors st cellAddr cellClass (ram ++ List.replicate cap initVal) :=
    { ramPos := by simp; have := h.ramPos; omega
      flAt0 := by rw [List.getElem?_append_left h.ramPos]; exact h.flAt0
      flLive := h.flLive
      addrPos := fun a ha => ⟨(h.addrPos a ha).1, by simp; have := (h.addrPos a ha).2; omega⟩
      addrOut := h.addrOut
      addrInj := h.addrInj
      cellEnc := fun a ha => by
        obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha
        refine ⟨mv, (hcellGet a ha).trans hmv, encCell_mono (.refl _ _) henc ?_⟩
        intro rcF lenF base c' hEq
        subst hEq
        have ho := ramRel_cellOwnsSlice_of_arr h ha hmv
        obtain ⟨_, hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
        exact ⟨by simp; omega, fun j hj => List.getElem?_append_left (by omega)⟩
      sliceNoCell := fun a b c ho => h.sliceNoCell a b c ((howns a b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  refine ⟨hram', h.ramPos, by simp, ?_, ?_⟩
  · intro a' ha'
    have := (h.addrPos a' ha').2
    omega
  · intro a' b' c' ho'
    have hoOld := (howns a' b' c').mp ho'
    obtain ⟨_, hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h hoOld
    exact Or.inr hEnd

/-- Writing into a fresh (`SliceDisjoint`) slice preserves `RamRel` and `SliceDisjoint`. -/
theorem ramRel_write_fresh_slice {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {base cap idx : Nat} {val : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hdisj : SliceDisjoint st cellAddr ram base cap)
    (hidx : idx < cap) :
    RamRel ctors st cellAddr cellClass (ram.set (base + idx) val) ∧
    SliceDisjoint st cellAddr (ram.set (base + idx) val) base cap := by
  have hcellGet : ∀ a < st.cells.length,
      (ram.set (base + idx) val)[cellAddr a]? = ram[cellAddr a]? := by
    intro a ha
    have hno := hdisj.2.2.1 a ha
    have hne : base + idx ≠ cellAddr a := fun heq => hno ⟨by omega, by omega⟩
    rw [List.getElem?_set_ne hne]
  have howns : ∀ a b c,
      CellOwnsSlice st cellAddr (ram.set (base + idx) val) a b c ↔
      CellOwnsSlice st cellAddr ram a b c := by
    intro a b c
    constructor <;> rintro ⟨rc, pb, rcF, lenF, ha, hc, hka, hrg⟩
    · rw [hcellGet a ha] at hrg
      exact ⟨rc, pb, rcF, lenF, ha, hc, hka, hrg⟩
    · exact ⟨rc, pb, rcF, lenF, ha, hc, hka, (hcellGet a ha).trans hrg⟩
  have hram' : RamRel ctors st cellAddr cellClass (ram.set (base + idx) val) :=
    { ramPos := by simpa using h.ramPos
      flAt0 := by rw [List.getElem?_set_ne (by have := hdisj.1; omega)]; exact h.flAt0
      flLive := h.flLive
      addrPos := by simpa using h.addrPos
      addrOut := h.addrOut
      addrInj := h.addrInj
      cellEnc := fun a ha => by
        obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha
        refine ⟨mv, (hcellGet a ha).trans hmv, encCell_mono (.refl _ _) henc ?_⟩
        intro rcF lenF b' c' hEq
        subst hEq
        have ho := ramRel_cellOwnsSlice_of_arr h ha hmv
        obtain ⟨_, hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
        have hdisjPair := hdisj.2.2.2 a b' c' ho
        refine ⟨by simpa using hEnd, fun j hj => ?_⟩
        have hne : base + idx ≠ b' + j := by omega
        rw [List.getElem?_set_ne hne]
      sliceNoCell := fun a b c ho => h.sliceNoCell a b c ((howns a b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  refine ⟨hram', hdisj.1, by simpa using hdisj.2.1, hdisj.2.2.1, ?_⟩
  intro a' b' c' ho'
  exact hdisj.2.2.2 a' b' c' ((howns a' b' c').mp ho')

/-- In-place reuse of cell `a` (of size class `sc = cellClass a`) with a fresh body
(`BodyFreshForRam`). -/
theorem ramRel_reuseInPlace {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {a : Nat} {pb : PhysBody} {mv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram) (ha : a < st.cells.length)
    (hClass : cellClass a = sc)
    (hfresh : BodyFreshForRam ctors st cellAddr cellClass ram sc pb mv) :
    RamRel ctors (st.reuseInPlace a pb) cellAddr cellClass
      (ram.set (cellAddr a) (.construct (cellEnumNameOf sc) "Live" [.field ((1 : Nat) : F), mv])) :=
  ramRel_set_cell_fresh h ha hClass (Nat.le_refl 1) (by unfold rcLimit; omega) hfresh

theorem sliceDisjoint_of_sub_live {F : Type} {st st' : PhysState}
    {cellAddr : Nat → Nat} {ram ram' : MutRam F} {base cap : Nat}
    (hdisj : SliceDisjoint st cellAddr ram base cap)
    (hlen : st'.cells.length = st.cells.length)
    (hramLen : ram.length ≤ ram'.length)
    (hsub : ∀ a' b' c', CellOwnsSlice st' cellAddr ram' a' b' c' →
      CellOwnsSlice st cellAddr ram a' b' c') :
    SliceDisjoint st' cellAddr ram' base cap :=
  ⟨hdisj.1, le_trans hdisj.2.1 hramLen,
    fun a' ha' => hdisj.2.2.1 a' (by omega),
    fun a' b' c' ho' => hdisj.2.2.2 a' b' c' (hsub a' b' c' ho')⟩

/-! ## 2. `RuntimeEnv` World Predicate & `ListPins` -/

/-- World predicate bundling constructor-table invariants, `PrimSpec.HasPrims`, pure recursive
extra primitives (`p_gcd`, `p_pow`), and exact function lookups for all 34 size-class Perceus +
array runtime helpers. -/
structure RuntimeEnv {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (listInfo : Option (Nat × Nat)) (prog : MutProgram F) : Prop where
  ctorsNodup : (ctors.map (·.key)).Nodup
  ctorsSmall : ctors.length < rcLimit
  hasPrims : PrimSpec.HasPrims prog
  hasGcd : prog.findFunction? "p_gcd" = some (fn_gcd.map Nat.cast)
  hasPow : prog.findFunction? "p_pow" = some (fn_pow.map Nat.cast)
  hasFreePushS : prog.findFunction? rtFreePushSName = some (fn_free_push_s.map Nat.cast)
  hasFreePushM : prog.findFunction? rtFreePushMName = some (fn_free_push_m.map Nat.cast)
  hasFreePushL : prog.findFunction? rtFreePushLName = some (fn_free_push_l.map Nat.cast)
  hasAllocCellS : prog.findFunction? rtAllocCellSName = some (fn_alloc_cell_s.map Nat.cast)
  hasAllocCellM : prog.findFunction? rtAllocCellMName = some (fn_alloc_cell_m.map Nat.cast)
  hasAllocCellL : prog.findFunction? rtAllocCellLName = some (fn_alloc_cell_l.map Nat.cast)
  hasRcInc : prog.findFunction? rtRcIncName = some (fn_rc_inc.map Nat.cast)
  hasRcDecS : prog.findFunction? rtRcDecSName = some (fn_rc_dec_s.map Nat.cast)
  hasRcDecM : prog.findFunction? rtRcDecMName = some (fn_rc_dec_m.map Nat.cast)
  hasRcDecL : prog.findFunction? rtRcDecLName = some ((fn_rc_dec_l ctors).map Nat.cast)
  hasRcDec : prog.findFunction? rtRcDecName = some (fn_rc_dec.map Nat.cast)
  hasDropSlot : prog.findFunction? rtDropSlotName = some (fn_drop_slot.map Nat.cast)
  hasEnsureUniqueS : prog.findFunction? rtEnsureUniqueSName = some (fn_ensure_unique_s.map Nat.cast)
  hasEnsureUniqueM : prog.findFunction? rtEnsureUniqueMName = some (fn_ensure_unique_m.map Nat.cast)
  hasEnsureUniqueL : prog.findFunction? rtEnsureUniqueLName = some ((fn_ensure_unique_l ctors).map Nat.cast)
  hasEnsureUnique : prog.findFunction? rtEnsureUniqueName = some (fn_ensure_unique.map Nat.cast)
  hasArrDecRange : prog.findFunction? rtArrDecRangeName = some (fn_arr_dec_range.map Nat.cast)
  hasArrCopyMove : prog.findFunction? rtArrCopyMoveName = some (fn_arr_copy_move.map Nat.cast)
  hasArrCopyInc : prog.findFunction? rtArrCopyIncName = some (fn_arr_copy_inc.map Nat.cast)
  hasListLen : prog.findFunction? rtListLenName = some ((fn_list_len listInfo).map Nat.cast)
  hasListFillInc : prog.findFunction? rtListFillIncName = some ((fn_list_fill_inc listInfo).map Nat.cast)
  hasArrToListLoop : prog.findFunction? rtArrToListLoopName = some ((fn_arr_to_list_loop listInfo).map Nat.cast)
  hasArrEmpty : prog.findFunction? rtArrEmptyName = some (fn_arr_empty.map Nat.cast)
  hasArrReplicate : prog.findFunction? rtArrReplicateName = some (fn_arr_replicate.map Nat.cast)
  hasArrSize : prog.findFunction? rtArrSizeName = some (fn_arr_size.map Nat.cast)
  hasArrGet : prog.findFunction? rtArrGetName = some (fn_arr_get.map Nat.cast)
  hasArrSet : prog.findFunction? rtArrSetName = some (fn_arr_set.map Nat.cast)
  hasArrPush : prog.findFunction? rtArrPushName = some (fn_arr_push.map Nat.cast)
  hasArrPop : prog.findFunction? rtArrPopName = some (fn_arr_pop.map Nat.cast)
  hasArrAppend : prog.findFunction? rtArrAppendName = some (fn_arr_append.map Nat.cast)
  hasArrExtract : prog.findFunction? rtArrExtractName = some (fn_arr_extract.map Nat.cast)
  hasArrCopySlice : prog.findFunction? rtArrCopySliceName = some (fn_arr_copy_slice.map Nat.cast)
  hasArrOfList : prog.findFunction? rtArrOfListName = some ((fn_arr_of_list listInfo).map Nat.cast)
  hasArrToList : prog.findFunction? rtArrToListName = some ((fn_arr_to_list listInfo).map Nat.cast)

theorem RuntimeEnv.hasFreePushOf {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass) :
    prog.findFunction? (rtFreePushNameOf sc) = some ((fn_free_push_of sc).map Nat.cast) := by
  cases sc
  · exact rt.hasFreePushS
  · exact rt.hasFreePushM
  · exact rt.hasFreePushL

theorem RuntimeEnv.hasAllocCellOf {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass) :
    prog.findFunction? (rtAllocCellNameOf sc) = some ((fn_alloc_cell_of sc).map Nat.cast) := by
  cases sc
  · exact rt.hasAllocCellS
  · exact rt.hasAllocCellM
  · exact rt.hasAllocCellL

theorem RuntimeEnv.hasRcDecOf {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass) :
    prog.findFunction? (rtRcDecNameOf sc) = some ((fn_rc_dec_of sc ctors).map Nat.cast) := by
  cases sc
  · exact rt.hasRcDecS
  · exact rt.hasRcDecM
  · exact rt.hasRcDecL

/-- Any typechecked program lowered via `lowerOwnPlain` satisfies `RuntimeEnv`. -/
theorem RuntimeEnv.of_lowerOwnPlain {F : Type} [NatCast F] [DecidableEq F]
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hlow : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ()) :
    RuntimeEnv P.source.ctors (Cx.listIndices ⟨P.source⟩) (prog.toField F) where
  ctorsNodup := lowerOwnPlain_ctors_nodup hlow
  ctorsSmall := lowerOwnPlain_ctors_lt_rcLimit hlow
  hasPrims := lowerOwnPlain_hasPrims hlow htc
  hasGcd := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_prim_mem hlow fn_gcd (by simp [defaultPrimFns, extraPrimFunctions]))
  hasPow := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_prim_mem hlow fn_pow (by simp [defaultPrimFns, extraPrimFunctions]))
  hasFreePushS := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_free_push_s (by simp [runtimeFunctions]))
  hasFreePushM := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_free_push_m (by simp [runtimeFunctions]))
  hasFreePushL := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_free_push_l (by simp [runtimeFunctions]))
  hasAllocCellS := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_alloc_cell_s (by simp [runtimeFunctions]))
  hasAllocCellM := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_alloc_cell_m (by simp [runtimeFunctions]))
  hasAllocCellL := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_alloc_cell_l (by simp [runtimeFunctions]))
  hasRcInc := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_rc_inc (by simp [runtimeFunctions]))
  hasRcDecS := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_rc_dec_s (by simp [runtimeFunctions]))
  hasRcDecM := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_rc_dec_m (by simp [runtimeFunctions]))
  hasRcDecL := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow (fn_rc_dec_l P.source.ctors) (by simp [runtimeFunctions]))
  hasRcDec := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_rc_dec (by simp [runtimeFunctions]))
  hasDropSlot := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_drop_slot (by simp [runtimeFunctions]))
  hasEnsureUniqueS := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_ensure_unique_s (by simp [runtimeFunctions]))
  hasEnsureUniqueM := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_ensure_unique_m (by simp [runtimeFunctions]))
  hasEnsureUniqueL := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow (fn_ensure_unique_l P.source.ctors) (by simp [runtimeFunctions]))
  hasEnsureUnique := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_ensure_unique (by simp [runtimeFunctions]))
  hasArrDecRange := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_dec_range (by simp [runtimeFunctions]))
  hasArrCopyMove := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_copy_move (by simp [runtimeFunctions]))
  hasArrCopyInc := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_copy_inc (by simp [runtimeFunctions]))
  hasListLen := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow (fn_list_len (Cx.listIndices ⟨P.source⟩)) (by simp [runtimeFunctions]))
  hasListFillInc := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow (fn_list_fill_inc (Cx.listIndices ⟨P.source⟩)) (by simp [runtimeFunctions]))
  hasArrToListLoop := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow (fn_arr_to_list_loop (Cx.listIndices ⟨P.source⟩)) (by simp [runtimeFunctions]))
  hasArrEmpty := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_empty (by simp [runtimeFunctions]))
  hasArrReplicate := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_replicate (by simp [runtimeFunctions]))
  hasArrSize := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_size (by simp [runtimeFunctions]))
  hasArrGet := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_get (by simp [runtimeFunctions]))
  hasArrSet := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_set (by simp [runtimeFunctions]))
  hasArrPush := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_push (by simp [runtimeFunctions]))
  hasArrPop := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_pop (by simp [runtimeFunctions]))
  hasArrAppend := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_append (by simp [runtimeFunctions]))
  hasArrExtract := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_extract (by simp [runtimeFunctions]))
  hasArrCopySlice := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_arr_copy_slice (by simp [runtimeFunctions]))
  hasArrOfList := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow (fn_arr_of_list (Cx.listIndices ⟨P.source⟩)) (by simp [runtimeFunctions]))
  hasArrToList := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow (fn_arr_to_list (Cx.listIndices ⟨P.source⟩)) (by simp [runtimeFunctions]))

/-- Witness tying `(nilIdx, consIdx)` to the pinned `List.nil` and `List.cons`
`IxCC.Fir.CtorInfo` descriptors. -/
structure ListPins (ctors : List IxCC.Lam.CtorInfo) (nilIdx consIdx : Nat)
    (nilC consC : IxCC.Fir.CtorInfo) : Prop where
  hNilNeArr : nilC.key ≠ .arr
  hConsNeArr : consC.key ≠ .arr
  hNilEntry : ∃ eNil, ctorEntry? ctors nilC.key = some (nilIdx, eNil) ∧ eNil.arity = 0
  hConsEntry : ∃ eCons, ctorEntry? ctors consC.key = some (consIdx, eCons) ∧ eCons.arity = 2
  hNilCArity : nilC.arity = 0
  hNilCFieldless : nilC.fieldless = true
  hConsCArity : consC.arity = 2
  hNilOfKey : IxCC.Fir.CtorInfo.ofKey ctors nilC.key = some nilC
  hConsOfKey : IxCC.Fir.CtorInfo.ofKey ctors consC.key = some consC

private theorem find?_of_ctorEntryAux :
    ∀ (base : Nat) (l : List IxCC.Lam.CtorInfo) (k : IxCC.Key.CtorKey)
      (idx : Nat) (e : IxCC.Lam.CtorInfo),
      ctorEntryAux base l k = some (idx, e) →
      l.find? (·.key == k) = some e
  | _, [], _, _, _, h => by simp [ctorEntryAux] at h
  | base, x :: xs, k, idx, e, h => by
    unfold ctorEntryAux at h
    by_cases hk : x.key = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp [hk]
    · simp only [hk, beq_iff_eq, ↓reduceIte] at h
      simp only [List.find?_cons, beq_false_of_ne hk]
      exact find?_of_ctorEntryAux (base + 1) xs k idx e h

theorem find?_of_ctorEntry? {ctors : List IxCC.Lam.CtorInfo} {k : IxCC.Key.CtorKey}
    {idx : Nat} {e : IxCC.Lam.CtorInfo} (h : ctorEntry? ctors k = some (idx, e)) :
    ctors.find? (·.key == k) = some e :=
  find?_of_ctorEntryAux 0 ctors k idx e h

private theorem ctorEntry?_of_find? {ctors : List IxCC.Lam.CtorInfo} {k : IxCC.Key.CtorKey}
    {e : IxCC.Lam.CtorInfo} (hnd : (ctors.map (·.key)).Nodup)
    (hfind : ctors.find? (·.key == k) = some e) :
    ∃ idx, ctorEntry? ctors k = some (idx, e) := by
  have hmem : e ∈ ctors := List.mem_of_find?_eq_some hfind
  have hkey : e.key = k := beq_iff_eq.mp (by simpa using List.find?_some hfind)
  obtain ⟨idx, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hgetOpt : ctors[idx]? = some e := by rw [List.getElem?_eq_getElem hi, hget]
  exact ⟨idx, hkey ▸ ctorEntry?_complete hnd hgetOpt⟩

theorem ListPins.of_listCtors {F : IxCC.Fir.Program} {nilC consC : IxCC.Fir.CtorInfo}
    (hnd : (F.ctors.map (·.key)).Nodup)
    (hlc : IxCC.Fir.listCtors F.ctors F.known = some (nilC, consC)) :
    ∃ nilIdx consIdx,
      Cx.listIndices ⟨F⟩ = some (nilIdx, consIdx) ∧
      ListPins F.ctors nilIdx consIdx nilC consC := by
  obtain ⟨hNilAr, hConsAr, hNilNe, hConsNe, hNilOf, hConsOf⟩ := IxCC.Fir.listCtors_spec hlc
  unfold IxCC.Fir.listCtors at hlc
  cases hkN : F.known.listNil with
  | none => simp [hkN] at hlc
  | some nilK =>
    cases hkC : F.known.listCons with
    | none => simp [hkN, hkC] at hlc
    | some consK =>
      simp only [hkN, hkC] at hlc
      split at hlc
      · next hne =>
        cases hofN : IxCC.Fir.CtorInfo.ofKey F.ctors nilK with
        | none => simp [hofN] at hlc
        | some nc =>
          cases hofC : IxCC.Fir.CtorInfo.ofKey F.ctors consK with
          | none => simp [hofN, hofC] at hlc
          | some cc =>
            simp only [hofN, hofC] at hlc
            split at hlc
            · simp only [Option.some.injEq, Prod.mk.injEq] at hlc
              obtain ⟨rfl, rfl⟩ := hlc
              have hfindN : ∃ eN, F.ctors.find? (·.key == nilK) = some eN ∧ eN.arity = 0 ∧ nc.key = nilK := by
                unfold IxCC.Fir.CtorInfo.ofKey at hofN
                cases hf : F.ctors.find? (·.key == nilK) with
                | none => simp [hf] at hofN
                | some eN =>
                  simp only [hf, Option.map_some, Option.some.injEq] at hofN
                  have har0 : eN.arity = 0 := by
                    rw [← hofN] at hNilAr
                    simpa [IxCC.Fir.CtorInfo.arity] using hNilAr
                  exact ⟨eN, rfl, har0, by rw [← hofN]⟩
              have hfindC : ∃ eC, F.ctors.find? (·.key == consK) = some eC ∧ eC.arity = 2 ∧ cc.key = consK := by
                unfold IxCC.Fir.CtorInfo.ofKey at hofC
                cases hf : F.ctors.find? (·.key == consK) with
                | none => simp [hf] at hofC
                | some eC =>
                  simp only [hf, Option.map_some, Option.some.injEq] at hofC
                  have har2 : eC.arity = 2 := by
                    rw [← hofC] at hConsAr
                    simpa [IxCC.Fir.CtorInfo.arity] using hConsAr
                  exact ⟨eC, rfl, har2, by rw [← hofC]⟩
              obtain ⟨eN, hfN, heNar, hkeyN⟩ := hfindN
              obtain ⟨eC, hfC, heCar, hkeyC⟩ := hfindC
              obtain ⟨iN, hceN⟩ := ctorEntry?_of_find? hnd hfN
              obtain ⟨iC, hceC⟩ := ctorEntry?_of_find? hnd hfC
              have hneBool : (nilK == .arr || consK == .arr) = false := by
                simp only [Bool.and_eq_true, bne_iff_ne] at hne
                simp [beq_false_of_ne hne.1, beq_false_of_ne hne.2]
              have hInfo : Cx.listIndices ⟨F⟩ = some (iN, iC) := by
                unfold Cx.listIndices Cx.ctorEntry?
                simp only [hkN, hkC, hneBool, hceN, hceC, heNar, heCar, Bool.false_eq_true,
                  ↓reduceIte, beq_self_eq_true, Bool.and_self, bind, Option.bind]
              refine ⟨iN, iC, hInfo, ?_⟩
              exact
                { hNilNeArr := hNilNe
                  hConsNeArr := hConsNe
                  hNilEntry := ⟨eN, hkeyN ▸ hceN, heNar⟩
                  hConsEntry := ⟨eC, hkeyC ▸ hceC, heCar⟩
                  hNilCArity := hNilAr
                  hNilCFieldless := by simp [IxCC.Fir.CtorInfo.fieldless, hNilAr]
                  hConsCArity := hConsAr
                  hNilOfKey := hNilOf
                  hConsOfKey := hConsOf }
            · simp at hlc
      · simp at hlc

theorem ListPins.of_listIndices {F : IxCC.Fir.Program} {nilIdx consIdx : Nat}
    (hnd : (F.ctors.map (·.key)).Nodup)
    (hli : Cx.listIndices ⟨F⟩ = some (nilIdx, consIdx)) :
    ∃ nilC consC,
      IxCC.Fir.listCtors F.ctors F.known = some (nilC, consC) ∧
      ListPins F.ctors nilIdx consIdx nilC consC := by
  unfold Cx.listIndices at hli
  cases hkN : F.known.listNil with
  | none => simp [hkN] at hli
  | some nilK =>
    cases hkC : F.known.listCons with
    | none => simp [hkN, hkC] at hli
    | some consK =>
      simp only [hkN, hkC, bind, Option.bind] at hli
      by_cases hArr : (nilK == .arr || consK == .arr) = true
      · simp [hArr] at hli
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hArr)] at hli
        cases hceN : ctorEntry? F.ctors nilK with
        | none => simp [Cx.ctorEntry?, hceN] at hli
        | some pN =>
          cases hceC : ctorEntry? F.ctors consK with
          | none => simp [Cx.ctorEntry?, hceN, hceC] at hli
          | some pC =>
            simp only [Cx.ctorEntry?, hceN, hceC] at hli
            by_cases har : (pN.2.arity == 0 && pC.2.arity == 2) = true
            · simp only [har, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hli
              obtain ⟨rfl, rfl⟩ := hli
              simp only [Bool.and_eq_true, beq_iff_eq] at har
              have hfN := find?_of_ctorEntry? hceN
              have hfC := find?_of_ctorEntry? hceC
              let nilC : IxCC.Fir.CtorInfo :=
                { key := nilK, tag := pN.2.tag, nobj := pN.2.arity,
                  fieldKinds := List.replicate pN.2.arity .shared }
              let consC : IxCC.Fir.CtorInfo :=
                { key := consK, tag := pC.2.tag, nobj := pC.2.arity,
                  fieldKinds := List.replicate pC.2.arity .shared }
              have hneN : nilK ≠ .arr := fun heq => hArr (by simp [heq])
              have hneC : consK ≠ .arr := fun heq => hArr (by simp [heq])
              have hlc : IxCC.Fir.listCtors F.ctors F.known = some (nilC, consC) := by
                simp [IxCC.Fir.listCtors, hkN, hkC, hneN, hneC,
                  IxCC.Fir.CtorInfo.ofKey, hfN, hfC, nilC, consC,
                  IxCC.Fir.CtorInfo.arity, har.1, har.2]
              obtain ⟨iN, iC, hli', hpins⟩ := ListPins.of_listCtors hnd hlc
              have hArrF : (nilK == .arr || consK == .arr) = false := by
                cases h : (nilK == .arr || consK == .arr)
                · simp
                · exact absurd h hArr
              have hli0 : Cx.listIndices ⟨F⟩ = some (pN.1, pC.1) := by
                unfold Cx.listIndices Cx.ctorEntry?
                simp only [hkN, hkC, hArrF, hceN, hceC, har.1, har.2, Bool.false_eq_true,
                  ↓reduceIte, beq_self_eq_true, Bool.and_self, bind, Option.bind]
              rw [hli0, Option.some.injEq, Prod.mk.injEq] at hli'
              obtain ⟨rfl, rfl⟩ := hli'
              exact ⟨nilC, consC, hlc, hpins⟩
            · simp [har] at hli

/-! ## 3. SmallCast, Array In-Place RAM Updates, Pattern-Matching, `rcIncList`/`rcDecList`/`asList` Helpers -/

theorem rcLimit_lt_castBound : rcLimit < PrimSpec.castBound := by
  unfold rcLimit PrimSpec.castBound; omega

theorem limbLimit_lt_castBound : limbLimit < PrimSpec.castBound := by
  unfold limbLimit PrimSpec.castBound; omega

theorem sliceBound_lt_castBound : sliceBound < PrimSpec.castBound := by
  unfold sliceBound PrimSpec.castBound; omega

theorem smallCast_rc_inj {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {a b : Nat} (ha : a < rcLimit) (hb : b < rcLimit) (heq : (a : F) = (b : F)) :
    a = b :=
  sc.inj (lt_trans ha rcLimit_lt_castBound) (lt_trans hb rcLimit_lt_castBound) heq

theorem smallCast_rc_eq_zero {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {n : Nat} (hn : n < rcLimit) :
    ((0 : Nat) : F) = (n : F) ↔ n = 0 := by
  constructor
  · intro heq; exact (smallCast_rc_inj sc (by unfold rcLimit; omega) hn heq).symm
  · rintro rfl; rfl

theorem smallCast_rc_eq_one {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {n : Nat} (hn : n < rcLimit) :
    ((1 : Nat) : F) = (n : F) ↔ n = 1 := by
  constructor
  · intro heq; exact (smallCast_rc_inj sc (by unfold rcLimit; omega) hn heq).symm
  · rintro rfl; rfl

theorem smallCast_limb_inj {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {a b : Nat} (ha : a < limbLimit) (hb : b < limbLimit) (heq : (a : F) = (b : F)) :
    a = b :=
  sc.inj (lt_trans ha limbLimit_lt_castBound) (lt_trans hb limbLimit_lt_castBound) heq

theorem smallCast_slice_eq_rc {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {a b : Nat} (ha : a < sliceBound) (hb : b < rcLimit) (heq : (a : F) = (b : F)) :
    a = b :=
  sc.inj (lt_trans ha sliceBound_lt_castBound) (lt_trans hb rcLimit_lt_castBound) heq

theorem smallCast_nat_inj {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {a b : Nat} (ha : a < PrimSpec.castBound) (hb : b < PrimSpec.castBound)
    (heq : (a : F) = (b : F)) : a = b :=
  sc.inj ha hb heq

theorem smallCast_nat_eq_zero {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {n : Nat} (hn : n < PrimSpec.castBound) :
    ((0 : Nat) : F) = (n : F) ↔ n = 0 := by
  constructor
  · intro heq; exact (sc.inj (by unfold PrimSpec.castBound; omega) hn heq).symm
  · rintro rfl; rfl

theorem smallCast_nat_eq_one {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {n : Nat} (hn : n < PrimSpec.castBound) :
    ((1 : Nat) : F) = (n : F) ↔ n = 1 := by
  constructor
  · intro heq; exact (sc.inj (by unfold PrimSpec.castBound; omega) hn heq).symm
  · rintro rfl; rfl

/-- In-place slice element overwrite on unique live `.small` array cell `a`
(`rt_arr_set` for `rc = 1`). -/
theorem ramRel_arr_set_inPlace {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    (sc : PrimSpec.SmallCast F)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {a len base cap idx : Nat} {pb : PhysBody} {pvV : PhysVal} {mvV : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (ha : a < st.cells.length)
    (hClass : cellClass a = .small)
    (hLenLt : len < rcLimit)
    (hramCell : ram[cellAddr a]? = some (.construct cellSEnumName "Live"
      [.field ((1 : Nat) : F), .construct objBodySEnumName "Arr"
        [.field (len : F), .mutSlice valTy base cap]]))
    (hBody : EncBody ctors cellAddr cellClass ram .small pb
      (.construct objBodySEnumName "Arr" [.field (len : F), .mutSlice valTy base cap]))
    (hidx : idx < len)
    (hv : EncVal ctors cellAddr cellClass pvV mvV) :
    RamRel ctors (st.reuseInPlace a (physArrBody (pb.fields.set idx pvV))) cellAddr cellClass
      (ram.set (base + idx) mvV) := by
  have hoA := ramRel_cellOwnsSlice_of_arr h ha hramCell
  have hNoCell := h.sliceNoCell a base cap hoA
  obtain ⟨_, len', hlenEq, hCtor, hLenPos, hLenLeCap, hCapLt, hFieldsLen, hBasePos, hBaseEnd,
    hElems, hSlots⟩ := encBody_arr_inv hBody
  have hlenEqNat : len = len' := smallCast_rc_inj sc hLenLt (by omega) hlenEq
  subst hlenEqNat
  have hcellGet : ∀ i < st.cells.length,
      (ram.set (base + idx) mvV)[cellAddr i]? = ram[cellAddr i]? := by
    intro i hi
    have hne : base + idx ≠ cellAddr i := fun heq => hNoCell i hi ⟨by omega, by omega⟩
    rw [List.getElem?_set_ne hne]
  have howns : ∀ i b c,
      CellOwnsSlice (st.reuseInPlace a (physArrBody (pb.fields.set idx pvV))) cellAddr
        (ram.set (base + idx) mvV) i b c ↔
      CellOwnsSlice st cellAddr ram i b c := by
    intro i b c
    constructor
    · rintro ⟨rc', pb', rcF, lenF, hi, hst', hka, hrg'⟩
      simp only [PhysState.reuseInPlace, List.length_set] at hi
      rw [hcellGet i hi] at hrg'
      by_cases hia : i = a
      · subst hia
        rw [hramCell, Option.some.injEq, MutValue.construct.injEq, List.cons.injEq] at hrg'
        obtain ⟨_, _, _, hB⟩ := hrg'
        simp only [List.cons.injEq, MutValue.construct.injEq, MutValue.mutSlice.injEq] at hB
        obtain ⟨⟨_, _, _, ⟨_, rfl, rfl⟩, _⟩, _⟩ := hB
        exact hoA
      · simp only [PhysState.reuseInPlace, List.getElem?_set_ne (Ne.symm hia)] at hst'
        exact ⟨rc', pb', rcF, lenF, hi, hst', hka, hrg'⟩
    · rintro ⟨rc', pb', rcF, lenF, hi, hst', hka, hrg⟩
      by_cases hia : i = a
      · subst hia
        rw [hramCell, Option.some.injEq] at hrg
        refine ⟨1, physArrBody (pb.fields.set idx pvV), rcF, lenF,
          by simpa [PhysState.reuseInPlace] using hi,
          by simp [PhysState.reuseInPlace, List.getElem?_set_self ha],
          by simp [physArrBody, IxCC.Fir.arrInfo],
          (hcellGet i ha).trans (by rw [hramCell, hrg])⟩
      · exact ⟨rc', pb', rcF, lenF, by simpa [PhysState.reuseInPlace] using hi,
          by simp [PhysState.reuseInPlace, List.getElem?_set_ne (Ne.symm hia), hst'],
          hka, (hcellGet i hi).trans hrg⟩
  refine
    { ramPos := by simpa using h.ramPos
      flAt0 := by rw [List.getElem?_set_ne (by omega)]; exact h.flAt0
      flLive := fun sc' => by
        have hflEq : (st.reuseInPlace a (physArrBody (pb.fields.set idx pvV))).flOf
            (toHeapClass sc') = st.flOf (toHeapClass sc') := by cases sc' <;> rfl
        rw [hflEq]; exact h.flLive sc'
      addrPos := by simpa [PhysState.reuseInPlace] using h.addrPos
      addrOut := by simpa [PhysState.reuseInPlace] using h.addrOut
      addrInj := by simpa [PhysState.reuseInPlace] using h.addrInj
      cellEnc := ?_
      sliceNoCell := fun i b c ho => by
        simpa [PhysState.reuseInPlace] using h.sliceNoCell i b c ((howns i b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  intro i hi
  have hi' : i < st.cells.length := by simpa [PhysState.reuseInPlace] using hi
  by_cases hia : i = a
  · subst hia
    refine ⟨.construct cellSEnumName "Live"
      [.field ((1 : Nat) : F), .construct objBodySEnumName "Arr"
        [.field (len : F), .mutSlice valTy base cap]],
      (hcellGet i ha).trans hramCell, ?_⟩
    simp only [PhysState.reuseInPlace, List.getElem_set_self, hClass]
    refine .live (Nat.le_refl 1) (by unfold rcLimit; omega) ?_
    refine .arr (by simp [physArrBody, hFieldsLen]) hLenPos hLenLeCap hCapLt
      (by simp [physArrBody, hFieldsLen]) hBasePos (by simpa using hBaseEnd) ?_ ?_
    · intro j hj
      by_cases hji : j = idx
      · subst hji
        refine ⟨mvV, List.getElem?_set_self (by omega), ?_⟩
        simpa [physArrBody] using hv
      · obtain ⟨v, hvj, hencJ⟩ := hElems j (by omega)
        refine ⟨v, by rw [List.getElem?_set_ne (by omega)]; exact hvj, ?_⟩
        simpa [physArrBody, List.getElem_set_ne (Ne.symm hji)] using hencJ
    · intro j hj
      by_cases hji : j = idx
      · subst hji
        exact ⟨mvV, List.getElem?_set_self (by omega), encVal_type hv, encVal_wellFormed hv⟩
      · obtain ⟨v, hvj, hty, hwf⟩ := hSlots j hj
        exact ⟨v, by rw [List.getElem?_set_ne (by omega)]; exact hvj, hty, hwf⟩
  · obtain ⟨mv, hmv, henc⟩ := h.cellEnc i hi'
    refine ⟨mv, (hcellGet i hi').trans hmv, ?_⟩
    simp only [PhysState.reuseInPlace, List.getElem_set_ne (Ne.symm hia)]
    refine encCell_mono (.refl _ _) henc ?_
    intro rcF lenF b' c' hEq
    subst hEq
    have hoI := ramRel_cellOwnsSlice_of_arr h hi' hmv
    obtain ⟨_, hEnd', _⟩ := ramRel_cellOwnsSlice_bounds h hoI
    have hdisj := h.sliceDisj a base cap i b' c' hoA hoI (Ne.symm hia)
    refine ⟨by simpa using hEnd', fun j hj => ?_⟩
    rw [List.getElem?_set_ne (by omega)]

/-- In-place `push` (when `len < cap`) or `pop` (when `len ≥ 2`) on unique live `.small` array
cell `a`: updates one slot `base + slotIdx` inside `a`'s existing slice AND updates
`ram[cellAddr a]` to the new length `len'` (`1 ≤ len' ≤ cap`). -/
theorem ramRel_arr_inplace_same_slice {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {a len len' base cap slotIdx : Nat} {pb : PhysBody} {newFields : List PhysVal}
    {slotVal : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (ha : a < st.cells.length)
    (hClass : cellClass a = .small)
    (hramCell : ram[cellAddr a]? = some (.construct cellSEnumName "Live"
      [.field ((1 : Nat) : F), .construct objBodySEnumName "Arr"
        [.field (len : F), .mutSlice valTy base cap]]))
    (hBody : EncBody ctors cellAddr cellClass ram .small pb
      (.construct objBodySEnumName "Arr" [.field (len : F), .mutSlice valTy base cap]))
    (hslotIdx : slotIdx < cap)
    (hslotTy : slotVal.type = valTy)
    (hslotWf : slotVal.wellFormed (repEnums ctors) = true)
    (hLen'Pos : 1 ≤ len') (hLen'LeCap : len' ≤ cap)
    (hNewLen : newFields.length = len')
    (hNewElems : ∀ j (hj : j < len'),
      ∃ v, (ram.set (base + slotIdx) slotVal)[base + j]? = some v ∧
        EncVal ctors cellAddr cellClass (newFields[j]'(by omega)) v) :
    RamRel ctors (st.reuseInPlace a (physArrBody newFields)) cellAddr cellClass
      ((ram.set (base + slotIdx) slotVal).set (cellAddr a)
        (.construct cellSEnumName "Live"
          [.field ((1 : Nat) : F), .construct objBodySEnumName "Arr"
            [.field (len' : F), .mutSlice valTy base cap]])) := by
  have hoA := ramRel_cellOwnsSlice_of_arr h ha hramCell
  have hNoCell := h.sliceNoCell a base cap hoA
  have hposA := h.addrPos a ha
  let ram1 := ram.set (base + slotIdx) slotVal
  let cvNew : MutSourceValue F := .construct cellSEnumName "Live"
    [.field ((1 : Nat) : F), .construct objBodySEnumName "Arr"
      [.field (len' : F), .mutSlice valTy base cap]]
  let ram2 := ram1.set (cellAddr a) cvNew
  obtain ⟨_, _, _, _, _, _, hCapLt, _, hBasePos, hBaseEnd, _, hSlots⟩ := encBody_arr_inv hBody
  have hcellGetNe : ∀ i < st.cells.length, i ≠ a → ram2[cellAddr i]? = ram[cellAddr i]? := by
    intro i hi hne
    have haddrNe : cellAddr a ≠ cellAddr i := fun heq => hne (h.addrInj a i ha hi heq).symm
    have hslotNe : base + slotIdx ≠ cellAddr i := fun heq => hNoCell i hi ⟨by omega, by omega⟩
    dsimp only [ram2, ram1]
    rw [List.getElem?_set_ne haddrNe, List.getElem?_set_ne hslotNe]
  have howns : ∀ i b c,
      CellOwnsSlice (st.reuseInPlace a (physArrBody newFields)) cellAddr ram2 i b c ↔
      CellOwnsSlice st cellAddr ram i b c := by
    intro i b c
    constructor
    · rintro ⟨rc', pb', rcF, lenF, hi, hst', hka, hrg'⟩
      simp only [PhysState.reuseInPlace, List.length_set] at hi
      by_cases hia : i = a
      · subst hia
        dsimp only [ram2] at hrg'
        rw [List.getElem?_set_self (by simpa [ram1] using hposA.2), Option.some.injEq] at hrg'
        simp only [cvNew, MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hrg'
        obtain ⟨_, _, _, ⟨_, _, _, ⟨_, rfl, rfl⟩, _⟩, _⟩ := hrg'
        exact hoA
      · rw [hcellGetNe i hi hia] at hrg'
        simp only [PhysState.reuseInPlace, List.getElem?_set_ne (Ne.symm hia)] at hst'
        exact ⟨rc', pb', rcF, lenF, hi, hst', hka, hrg'⟩
    · rintro ⟨rc', pb', rcF, lenF, hi, hst', hka, hrg⟩
      by_cases hia : i = a
      · subst hia
        rw [hramCell, Option.some.injEq, MutValue.construct.injEq, List.cons.injEq] at hrg
        obtain ⟨_, _, _, hB⟩ := hrg
        simp only [List.cons.injEq, MutValue.construct.injEq, MutValue.mutSlice.injEq] at hB
        obtain ⟨⟨_, _, _, ⟨_, rfl, rfl⟩, _⟩, _⟩ := hB
        exact ⟨1, physArrBody newFields, ((1 : Nat) : F), (len' : F),
          by simpa [PhysState.reuseInPlace] using hi,
          by simp [PhysState.reuseInPlace, List.getElem?_set_self ha],
          by simp [physArrBody, IxCC.Fir.arrInfo],
          List.getElem?_set_self (by simpa [ram1] using hposA.2)⟩
      · exact ⟨rc', pb', rcF, lenF, by simpa [PhysState.reuseInPlace] using hi,
          by simp [PhysState.reuseInPlace, List.getElem?_set_ne (Ne.symm hia), hst'],
          hka, (hcellGetNe i hi hia).trans hrg⟩
  refine
    { ramPos := by simpa [ram2, ram1] using h.ramPos
      flAt0 := by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact h.flAt0
      flLive := fun sc' => by
        have hflEq : (st.reuseInPlace a (physArrBody newFields)).flOf (toHeapClass sc') =
            st.flOf (toHeapClass sc') := by cases sc' <;> rfl
        rw [hflEq]; exact h.flLive sc'
      addrPos := by simpa [PhysState.reuseInPlace, ram2, ram1] using h.addrPos
      addrOut := by simpa [PhysState.reuseInPlace] using h.addrOut
      addrInj := by simpa [PhysState.reuseInPlace] using h.addrInj
      cellEnc := ?_
      sliceNoCell := fun i b c ho => by
        simpa [PhysState.reuseInPlace] using h.sliceNoCell i b c ((howns i b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  intro i hi
  have hi' : i < st.cells.length := by simpa [PhysState.reuseInPlace] using hi
  by_cases hia : i = a
  · subst hia
    refine ⟨cvNew, List.getElem?_set_self (by simpa [ram1] using hposA.2), ?_⟩
    simp only [PhysState.reuseInPlace, List.getElem_set_self, hClass]
    refine .live (Nat.le_refl 1) (by unfold rcLimit; omega) ?_
    refine .arr (by simp [physArrBody, hNewLen]) hLen'Pos hLen'LeCap hCapLt
      (by simp [physArrBody, hNewLen]) hBasePos (by simpa [ram2, ram1] using hBaseEnd) ?_ ?_
    · intro j hj
      obtain ⟨v, hv, hencJ⟩ := hNewElems j hj
      have hne : cellAddr i ≠ base + j := fun heq => hNoCell i ha ⟨by omega, by omega⟩
      exact ⟨v, by rw [List.getElem?_set_ne hne]; exact hv, hencJ⟩
    · intro j hj
      have hne : cellAddr i ≠ base + j := fun heq => hNoCell i ha ⟨by omega, by omega⟩
      rw [List.getElem?_set_ne hne]
      by_cases hjs : j = slotIdx
      · subst hjs
        exact ⟨slotVal, List.getElem?_set_self (by omega), hslotTy, hslotWf⟩
      · obtain ⟨v, hv, hty, hwf⟩ := hSlots j hj
        exact ⟨v, by rw [List.getElem?_set_ne (by omega)]; exact hv, hty, hwf⟩
  · obtain ⟨mv, hmv, henc⟩ := h.cellEnc i hi'
    refine ⟨mv, (hcellGetNe i hi' hia).trans hmv, ?_⟩
    simp only [PhysState.reuseInPlace, List.getElem_set_ne (Ne.symm hia)]
    refine encCell_mono (.refl _ _) henc ?_
    intro rcF lenF b' c' hEq
    subst hEq
    have hoI := ramRel_cellOwnsSlice_of_arr h hi' hmv
    obtain ⟨_, hEnd', _⟩ := ramRel_cellOwnsSlice_bounds h hoI
    have hdisj := h.sliceDisj a base cap i b' c' hoA hoI (Ne.symm hia)
    have hnoA := h.sliceNoCell i b' c' hoI a ha
    refine ⟨by simpa [ram2, ram1] using hEnd', fun j hj => ?_⟩
    rw [List.getElem?_set_ne (fun heq => hnoA ⟨by omega, by omega⟩),
      List.getElem?_set_ne (by omega)]

theorem filterMap_ite_some_map {α β γ : Type} (xs : List α) (p : α → Bool)
    (f : α → β) (g : β → γ) :
    xs.filterMap (fun a => if p a then some (g (f a)) else none) =
      (xs.filterMap (fun a => if p a then some (f a) else none)).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp, ih]

theorem nat_cast_sub_one {F : Type} [Field F] {n : Nat} (hn : 1 ≤ n) :
    (n : F) - ((1 : Nat) : F) = ((n - 1 : Nat) : F) := by
  have h : ((n - 1 : Nat) : F) + ((1 : Nat) : F) = (n : F) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hn]
  rw [← h]; ring

theorem nat_cast_sub {F : Type} [Field F] {a b : Nat} (hle : b ≤ a) :
    (a : F) - (b : F) = ((a - b : Nat) : F) := by
  have h : ((a - b : Nat) : F) + (b : F) = (a : F) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle]
  rw [← h]; ring

theorem fieldPatName_ne_p (j : Nat) : fieldPatName j ≠ "p" := by
  intro h
  have h1 := congrArg String.toList h
  simp [fieldPatName] at h1

theorem fieldPatNames_nodup (n : Nat) : (fieldPatNames n).Nodup := by
  unfold fieldPatNames
  exact List.nodup_range.map (fun _ _ h => fieldPatName_inj h)

@[simp] theorem fieldPatNames_length (n : Nat) : (fieldPatNames n).length = n := by
  simp [fieldPatNames]

@[simp] theorem map_mutPattern_bind {α β : Type} (f : α → β) (names : List String) :
    (names.map MutPattern.bind).map (MutPattern.map f) = names.map MutPattern.bind := by
  induction names with
  | nil => rfl
  | cons nm nms ih => simp [MutPattern.map, ih]

theorem bindingsList_map_bind {F A : Type} [DecidableEq F]
    {names : List String} {vs : List (MutValue F A)} (hlen : names.length = vs.length) :
    MutPattern.bindingsList (names.map MutPattern.bind) vs = some (names.zip vs) := by
  induction names generalizing vs with
  | nil =>
    cases vs with
    | nil => simp [MutPattern.bindingsList]
    | cons _ _ => simp at hlen
  | cons nm nms ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [MutPattern.bindingsList, MutPattern.bindings, ih hlen]

theorem find?_append_of_not_mem {α : Type} {pre rest : List (String × α)} {k : String}
    (hnot : ∀ p ∈ pre, p.1 ≠ k) :
    (pre ++ rest).find? (·.1 == k) = rest.find? (·.1 == k) := by
  induction pre with
  | nil => rfl
  | cons hd tl ih =>
    have hne : hd.1 ≠ k := hnot hd List.mem_cons_self
    simp only [List.cons_append, List.find?_cons, beq_false_of_ne hne]
    exact ih (fun p hp => hnot p (List.mem_cons_of_mem hd hp))

theorem find?_zip_append_of_nodup {α : Type} {names : List String} {vals : List α}
    {rest : List (String × α)} (hnd : names.Nodup) (hlen : names.length = vals.length) :
    ∀ p ∈ names.zip vals, (names.zip vals ++ rest).find? (·.1 == p.1) = some p := by
  induction names generalizing vals with
  | nil => intro p hp; simp at hp
  | cons nm nms ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnd
      intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | htail
      · simp
      · have hne : nm ≠ p.1 := by
          intro heq
          apply hnd.1
          rw [heq]
          exact (List.of_mem_zip htail).1
        simp only [List.zip_cons_cons, List.cons_append, List.find?_cons, beq_false_of_ne hne]
        exact ih hnd.2 hlen p htail

theorem forall₂_lookup_of_zip_append {F : Type} [NatCast F]
    {ctors : List IxCC.Lam.CtorInfo} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {names : List String} {pvs : List PhysVal} {mvs : List (MutSourceValue F)}
    {rest : MutEnvironment F Nat}
    (hnd : names.Nodup)
    (hlen : names.length = mvs.length)
    (hfor : List.Forall₂ (EncVal ctors cellAddr cellClass) pvs mvs) :
    List.Forall₂
      (fun nm pv => ∃ mv, (names.zip mvs ++ rest).find? (·.1 == nm) = some (nm, mv) ∧
        EncVal ctors cellAddr cellClass pv mv)
      names pvs := by
  have hfind := find?_zip_append_of_nodup (rest := rest) hnd hlen
  have hlenP : names.length = pvs.length := hlen.trans hfor.length_eq.symm
  rw [List.forall₂_iff_get]
  refine ⟨hlenP, fun i hi1 hi2 => ?_⟩
  have hi3 : i < mvs.length := by omega
  have hmem : (names[i], mvs[i]) ∈ names.zip mvs := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi1, hi3], by simp⟩
  exact ⟨mvs[i], hfind (names[i], mvs[i]) hmem, (List.forall₂_iff_get.mp hfor).2 i hi2 hi3⟩

/-- Sequential composition of `HeapModel.PhysState.rcIncList` across appended lists. -/
theorem rcIncList_append :
    ∀ {st st₁ st₂ : PhysState} {xs ys : List PhysVal},
      st.rcIncList xs = some st₁ →
      st₁.rcIncList ys = some st₂ →
      st.rcIncList (xs ++ ys) = some st₂
  | st, st₁, st₂, [], ys, h₁, h₂ => by
    simp only [PhysState.rcIncList, Option.some.injEq] at h₁
    subst h₁; exact h₂
  | st, st₁, st₂, x :: xs, ys, h₁, h₂ => by
    simp only [List.cons_append, PhysState.rcIncList, bind, Option.bind] at h₁ ⊢
    cases hx : st.rcInc x 1 with
    | none => simp [hx] at h₁
    | some st' =>
      rw [hx] at h₁
      exact rcIncList_append h₁ h₂

/-- `rcIncList` on all-erased fields (e.g. a reset shell) is a no-op. -/
theorem rcIncList_all_erased :
    ∀ (st : PhysState) (xs : List PhysVal),
      (∀ u ∈ xs, u = .imm .erased) → st.rcIncList xs = some st
  | _, [], _ => rfl
  | st, x :: xs, h => by
    have hx : x = .imm .erased := h x List.mem_cons_self
    subst hx
    simp only [PhysState.rcIncList, PhysState.rcInc, bind, Option.bind]
    exact rcIncList_all_erased st xs (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- `rcDecList` on all-erased fields (e.g. a reset shell) is a no-op given `xs.length` fuel. -/
theorem rcDecList_all_erased :
    ∀ (st : PhysState) (xs : List PhysVal),
      (∀ u ∈ xs, u = .imm .erased) → st.rcDecList xs.length xs = some st
  | _, [], _ => rfl
  | st, x :: xs, h => by
    have hx : x = .imm .erased := h x List.mem_cons_self
    subst hx
    simp only [List.length_cons, PhysState.rcDecList]
    exact rcDecList_all_erased st xs (fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- Sequential composition of `HeapModel.PhysState.rcDecList` across appended worklists. -/
theorem rcDecList_append :
    ∀ {f₁ f₂ : Nat} {st st₁ st₂ : PhysState} {xs ys : List PhysVal},
      st.rcDecList f₁ xs = some st₁ →
      st₁.rcDecList f₂ ys = some st₂ →
      st.rcDecList (f₁ + f₂) (xs ++ ys) = some st₂
  | f₁, f₂, st, st₁, st₂, [], ys, h₁, h₂ => by
    simp only [PhysState.rcDecList, Option.some.injEq] at h₁
    subst h₁
    exact rcDecList_fuel_mono h₂ (Nat.le_add_left f₂ f₁)
  | 0, _, _, _, _, _ :: _, _, h₁, _ => by
    simp [PhysState.rcDecList] at h₁
  | f₁ + 1, f₂, st, st₁, st₂, v :: xs, ys, h₁, h₂ => by
    have hadd : f₁ + 1 + f₂ = (f₁ + f₂) + 1 := by omega
    rw [hadd, List.cons_append]
    cases v with
    | imm w =>
      simp only [PhysState.rcDecList] at h₁ ⊢
      exact rcDecList_append h₁ h₂
    | ptr a =>
      simp only [PhysState.rcDecList] at h₁ ⊢
      cases hcell : st.cells[a]? with
      | none => simp [hcell] at h₁
      | some c =>
        simp only [hcell] at h₁ ⊢
        cases c with
        | free _ _ => simp at h₁
        | live rc b =>
          by_cases h0 : rc = 0
          · simp [h0] at h₁
          · by_cases h1 : rc = 1
            · subst h1
              simp only [beq_iff_eq, ite_true, bind, Option.bind] at h₁ ⊢
              cases hsub : st.rcDecList f₁ b.fields with
              | none => simp [hsub] at h₁
              | some stB =>
                rw [hsub] at h₁
                rw [rcDecList_fuel_mono hsub (Nat.le_add_right f₁ f₂)]
                exact rcDecList_append h₁ h₂
            · simp only [beq_iff_eq, h0, h1, ite_false] at h₁ ⊢
              exact rcDecList_append h₁ h₂

/-! ### `PhysVal.asListAux` Determinism & Automatic Fuel Bound -/

theorem asListAux_det {nilC consC : IxCC.Fir.CtorInfo} {st : PhysState} :
    ∀ {f₁ f₂ : Nat} {v : PhysVal} {xs₁ xs₂ : List PhysVal},
      PhysVal.asListAux nilC consC st f₁ v = some xs₁ →
      PhysVal.asListAux nilC consC st f₂ v = some xs₂ →
      xs₁ = xs₂
  | _, _, .imm (.ctor0 c), _, _, h₁, h₂ => by
    simp only [PhysVal.asListAux] at h₁ h₂
    split at h₁ <;> split at h₂ <;> simp_all
  | _, _, .imm (.lit _), _, _, h₁, _ => by simp [PhysVal.asListAux] at h₁
  | _, _, .imm .erased, _, _, h₁, _ => by simp [PhysVal.asListAux] at h₁
  | _, _, .imm (.loc _), _, _, h₁, _ => by simp [PhysVal.asListAux] at h₁
  | 0, _, .ptr _, _, _, h₁, _ => by simp [PhysVal.asListAux] at h₁
  | _, 0, .ptr _, _, _, _, h₂ => by simp [PhysVal.asListAux] at h₂
  | f₁ + 1, f₂ + 1, .ptr a, xs₁, xs₂, h₁, h₂ => by
    simp only [PhysVal.asListAux] at h₁ h₂
    cases hc : st.cells[a]? with
    | none => simp [hc] at h₁
    | some c =>
      cases c with
      | free _ _ => simp [hc] at h₁
      | live _ pb =>
        simp only [hc] at h₁ h₂
        split at h₁
        · next hnil =>
          simp only [hnil, ↓reduceIte] at h₂
          simp_all
        · next hnnil =>
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnnil)] at h₂
          split at h₁
          · next hcons =>
            simp only [hcons, ↓reduceIte] at h₂
            cases hpf : pb.fields with
            | nil => simp [hpf] at h₁
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hpf] at h₁
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hpf] at h₁
                | nil =>
                  simp only [hpf] at h₁ h₂
                  cases hr1 : PhysVal.asListAux nilC consC st f₁ tl with
                  | none => simp [hr1] at h₁
                  | some ys₁ =>
                    cases hr2 : PhysVal.asListAux nilC consC st f₂ tl with
                    | none => simp [hr2] at h₂
                    | some ys₂ =>
                      simp only [hr1, Option.map_some, Option.some.injEq] at h₁
                      simp only [hr2, Option.map_some, Option.some.injEq] at h₂
                      subst h₁; subst h₂
                      rw [asListAux_det hr1 hr2]
          · simp at h₁

theorem asListAux_fuel_mono {nilC consC : IxCC.Fir.CtorInfo} {st : PhysState} :
    ∀ {f₁ f₂ : Nat} {v : PhysVal} {xs : List PhysVal},
      PhysVal.asListAux nilC consC st f₁ v = some xs → f₁ ≤ f₂ →
      PhysVal.asListAux nilC consC st f₂ v = some xs
  | _, _, .imm (.ctor0 c), _, h, _ => by simpa [PhysVal.asListAux] using h
  | _, _, .imm (.lit _), _, h, _ => by simp [PhysVal.asListAux] at h
  | _, _, .imm .erased, _, h, _ => by simp [PhysVal.asListAux] at h
  | _, _, .imm (.loc _), _, h, _ => by simp [PhysVal.asListAux] at h
  | 0, _, .ptr _, _, h, _ => by simp [PhysVal.asListAux] at h
  | f₁ + 1, f₂, .ptr a, xs, h, hle => by
    obtain ⟨f₂', rfl⟩ : ∃ k, f₂ = k + 1 := ⟨f₂ - 1, by omega⟩
    simp only [PhysVal.asListAux] at h ⊢
    cases hc : st.cells[a]? with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | free _ _ => simp [hc] at h
      | live _ pb =>
        simp only [hc] at h ⊢
        split at h
        · next hnil => simp only [hnil, ↓reduceIte]; exact h
        · next hnnil =>
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnnil)]
          split at h
          · next hcons =>
            simp only [hcons, ↓reduceIte]
            cases hpf : pb.fields with
            | nil => simp [hpf] at h
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hpf] at h
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hpf] at h
                | nil =>
                  simp only [hpf] at h ⊢
                  cases hr : PhysVal.asListAux nilC consC st f₁ tl with
                  | none => simp [hr] at h
                  | some ys =>
                    rw [hr] at h
                    rw [asListAux_fuel_mono hr (by omega)]
                    exact h
          · simp at h

private theorem nodup_lt_length_le :
    ∀ (l : List Nat) (n : Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  intro l n hnd hlt
  have hsub : ∀ x ∈ l, x ∈ List.range n := fun x hx => List.mem_range.mpr (hlt x hx)
  have hle := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
  simpa using hle

private theorem asListAux_spine_nodup {nilC consC : IxCC.Fir.CtorInfo} {st : PhysState} :
    ∀ {f : Nat} {v : PhysVal} {xs : List PhysVal},
      PhysVal.asListAux nilC consC st f v = some xs →
      ∃ addrs : List Nat,
        addrs.Nodup ∧ (∀ a ∈ addrs, a < st.cells.length) ∧
        (∀ a ∈ addrs, ∃ f' ys, PhysVal.asListAux nilC consC st f' (.ptr a) = some ys ∧
          ys.length ≤ xs.length) ∧
        PhysVal.asListAux nilC consC st (addrs.length + 1) v = some xs
  | _, .imm (.ctor0 c), xs, h =>
    ⟨[], .nil, fun _ hm => False.elim (List.not_mem_nil hm),
      fun _ hm => False.elim (List.not_mem_nil hm), by simpa [PhysVal.asListAux] using h⟩
  | _, .imm (.lit _), _, h => by simp [PhysVal.asListAux] at h
  | _, .imm .erased, _, h => by simp [PhysVal.asListAux] at h
  | _, .imm (.loc _), _, h => by simp [PhysVal.asListAux] at h
  | 0, .ptr _, _, h => by simp [PhysVal.asListAux] at h
  | f + 1, .ptr a, xs, h => by
    simp only [PhysVal.asListAux] at h
    cases hc : st.cells[a]? with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | free _ _ => simp [hc] at h
      | live _ pb =>
        have haLt : a < st.cells.length := (List.getElem?_eq_some_iff.mp hc).1
        simp only [hc] at h
        split at h
        · next hnil =>
          simp only [Option.some.injEq] at h; subst h
          refine ⟨[], .nil, fun _ hm => False.elim (List.not_mem_nil hm),
            fun _ hm => False.elim (List.not_mem_nil hm), ?_⟩
          simp [PhysVal.asListAux, hc, hnil]
        · next hnnil =>
          split at h
          · next hcons =>
            cases hpf : pb.fields with
            | nil => simp [hpf] at h
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hpf] at h
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hpf] at h
                | nil =>
                  simp only [hpf] at h
                  cases hr : PhysVal.asListAux nilC consC st f tl with
                  | none => simp [hr] at h
                  | some ys =>
                    simp only [hr, Option.map_some, Option.some.injEq] at h
                    subst h
                    obtain ⟨addrs, hnd, hlt, hreach, hmin⟩ := asListAux_spine_nodup hr
                    have haNotMem : a ∉ addrs := by
                      intro hmem
                      obtain ⟨f', zs, hzs, hle⟩ := hreach a hmem
                      have haFull : PhysVal.asListAux nilC consC st (f + 1) (.ptr a) = some (hd :: ys) := by
                        simp [PhysVal.asListAux, hc, hcons, hpf, hr]
                      have heq := asListAux_det haFull hzs
                      rw [← heq] at hle
                      simp at hle
                    refine ⟨a :: addrs, List.nodup_cons.mpr ⟨haNotMem, hnd⟩, ?_, ?_, ?_⟩
                    · intro x hx
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact haLt
                      · exact hlt x hx'
                    · intro x hx
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact ⟨f + 1, hd :: ys, by simp [PhysVal.asListAux, hc, hcons, hpf, hr],
                          Nat.le_refl _⟩
                      · obtain ⟨f', zs, hzs, hle⟩ := hreach x hx'
                        exact ⟨f', zs, hzs, by simp; omega⟩
                    · simp [PhysVal.asListAux, hc, hcons, hpf, hmin]
          · simp at h

/-- Any terminating `PhysVal.asListAux` derivation automatically fits within `st.cells.length + 1`
fuel, yielding `PhysVal.asList nilC consC st v = some xs`. -/
theorem asList_of_asListAux {nilC consC : IxCC.Fir.CtorInfo} {st : PhysState}
    {f : Nat} {v : PhysVal} {xs : List PhysVal}
    (h : PhysVal.asListAux nilC consC st f v = some xs) :
    v.asList nilC consC st = some xs := by
  obtain ⟨addrs, hnd, hlt, _, hmin⟩ := asListAux_spine_nodup h
  have hle := nodup_lt_length_le addrs st.cells.length hnd hlt
  exact asListAux_fuel_mono hmin (by omega)

/-! ## 4. Big-Step Inversion, Trap Impossibility, `selectArm`, & Strong Induction -/

section EvalHelpers

variable {F : Type} [Field F] [DecidableEq F]

theorem evalExpr_literal_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {v : F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.literal v) s res s') :
    res = .field v ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

theorem evalExpr_var_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.var name) s res s') :
    locals.find? (·.1 == name) = some (name, res) ∧ s' = s := by
  cases h with
  | var hfind => exact ⟨hfind, rfl⟩

theorem evalExpr_var_eq {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {v : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.var name) s res s')
    (hlookup : locals.find? (·.1 == name) = some (name, v)) :
    res = v ∧ s' = s := by
  obtain ⟨hfind, rfl⟩ := evalExpr_var_inv h
  rw [hlookup] at hfind
  exact ⟨(Prod.mk.inj (Option.some.inj hfind)).2.symm, rfl⟩

theorem evalExpr_tuple_nil_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.tuple []) s res s') :
    res = .tuple [] ∧ s' = s := by
  cases h with
  | tuple hargs => cases hargs; exact ⟨rfl, rfl⟩

theorem evalExpr_tuple2_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.tuple [e1, e2]) s res s') :
    ∃ v1 v2 mid, EvalExpr prog locals e1 s v1 mid ∧ EvalExpr prog locals e2 mid v2 s' ∧
      res = .tuple [v1, v2] := by
  cases h with
  | tuple hargs =>
    cases hargs with
    | cons he1 htail =>
      cases htail with
      | cons he2 hnil => cases hnil; exact ⟨_, _, _, he1, he2, rfl⟩

theorem evalExpr_tuple3_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e1 e2 e3 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.tuple [e1, e2, e3]) s res s') :
    ∃ v1 v2 v3 mid1 mid2,
      EvalExpr prog locals e1 s v1 mid1 ∧
      EvalExpr prog locals e2 mid1 v2 mid2 ∧
      EvalExpr prog locals e3 mid2 v3 s' ∧
      res = .tuple [v1, v2, v3] := by
  cases h with
  | tuple hargs =>
    cases hargs with
    | cons he1 h1 =>
      cases h1 with
      | cons he2 h2 =>
        cases h2 with
        | cons he3 hnil => cases hnil; exact ⟨_, _, _, _, _, he1, he2, he3, rfl⟩

theorem evalExpr_call_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {es : List (MutExpr F)} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name es) s res s') :
    ∃ vs mid, EvalArgs prog locals es s vs mid ∧ EvalFn prog name vs mid res s' := by
  cases h with
  | call hargs hcallee => exact ⟨_, _, hargs, hcallee⟩

theorem evalExpr_construct_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {en cn : String} {es : List (MutExpr F)} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.construct en cn es) s res s') :
    ∃ vs, EvalArgs prog locals es s vs s' ∧ res = .construct en cn vs := by
  cases h with
  | construct hargs => exact ⟨_, hargs, rfl⟩

theorem evalExpr_construct0_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {en cn : String} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.construct en cn []) s res s') :
    res = .construct en cn [] ∧ s' = s := by
  obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_inv h
  cases hargs; exact ⟨rfl, rfl⟩

theorem evalExpr_construct1_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {en cn : String} {e : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.construct en cn [e]) s res s') :
    ∃ v, EvalExpr prog locals e s v s' ∧ res = .construct en cn [v] := by
  obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_inv h
  cases hargs with
  | cons he hnil => cases hnil; exact ⟨_, he, rfl⟩

theorem evalExpr_construct2_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {en cn : String} {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.construct en cn [e1, e2]) s res s') :
    ∃ v1 v2 mid, EvalExpr prog locals e1 s v1 mid ∧ EvalExpr prog locals e2 mid v2 s' ∧
      res = .construct en cn [v1, v2] := by
  obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_inv h
  cases hargs with
  | cons he1 htail =>
    cases htail with
    | cons he2 hnil => cases hnil; exact ⟨_, _, _, he1, he2, rfl⟩

theorem evalExpr_construct3_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {en cn : String} {e1 e2 e3 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.construct en cn [e1, e2, e3]) s res s') :
    ∃ v1 v2 v3 mid1 mid2,
      EvalExpr prog locals e1 s v1 mid1 ∧
      EvalExpr prog locals e2 mid1 v2 mid2 ∧
      EvalExpr prog locals e3 mid2 v3 s' ∧
      res = .construct en cn [v1, v2, v3] := by
  obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_inv h
  cases hargs with
  | cons he1 h1 =>
    cases h1 with
    | cons he2 h2 =>
      cases h2 with
      | cons he3 hnil => cases hnil; exact ⟨_, _, _, _, _, he1, he2, he3, rfl⟩

theorem evalExpr_letBind_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {x : String} {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue (.bind x) e1 e2) s res s') :
    ∃ v mid, EvalExpr prog locals e1 s v mid ∧
      EvalExpr prog ((x, v) :: locals) e2 mid res s' := by
  cases h with
  | letValue hv hm hb =>
    simp only [MutPattern.bindings, Option.some.injEq] at hm
    subst hm; exact ⟨_, _, hv, hb⟩

theorem evalExpr_letTuple_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {pats : List (MutPattern F)} {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue (.tuple pats) e1 e2) s res s') :
    ∃ vs bs mid, EvalExpr prog locals e1 s (.tuple vs) mid ∧
      MutPattern.bindingsList pats vs = some bs ∧
      EvalExpr prog (bs ++ locals) e2 mid res s' := by
  cases h
  next inp mid bindings hm hv hb =>
    cases inp with
    | tuple vs => exact ⟨vs, bindings, mid, hv, by simpa [MutPattern.bindings] using hm, hb⟩
    | field _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ | construct _ _ _ =>
      simp [MutPattern.bindings] at hm

theorem evalExpr_seq_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue .wildcard e1 e2) s res s') :
    ∃ v mid, EvalExpr prog locals e1 s v mid ∧ EvalExpr prog locals e2 mid res s' := by
  cases h with
  | letValue hv hm hb =>
    simp only [MutPattern.bindings, Option.some.injEq] at hm
    subst hm; exact ⟨_, _, hv, hb⟩

theorem evalExpr_read_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.read e) s res s') :
    ∃ ptr, EvalExpr prog locals e s ptr s' ∧ readRam s'.2 ptr = .ok res := by
  cases h with
  | read hp hr => exact ⟨_, hp, hr⟩

theorem evalExpr_write_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ep ev : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.write ep ev) s res s') :
    ∃ ptr v mid1 mid2 ram',
      EvalExpr prog locals ep s ptr mid1 ∧
      EvalExpr prog locals ev mid1 v mid2 ∧
      writeRam mid2.2 ptr v = .ok ram' ∧
      res = .tuple [] ∧ s' = (mid2.1, ram') := by
  cases h with
  | write hp hv hw => exact ⟨_, _, _, _, _, hp, hv, hw, rfl, rfl⟩

theorem evalExpr_alloc_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.alloc e) s res s') :
    ∃ v hMid rMid,
      EvalExpr prog locals e s v (hMid, rMid) ∧
      res = .mutPtr v.type rMid.length ∧
      s' = (hMid, rMid ++ [v]) := by
  cases h with
  | alloc hv => exact ⟨_, _, _, hv, rfl, rfl⟩

theorem evalExpr_allocSlice_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {eInit eLen : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.allocSlice eInit eLen) s res s') :
    ∃ (initVal : MutSourceValue F) (mid : MutStore F) (len : Nat)
      (hMid : MutHeap F) (rMid : MutRam F),
      EvalExpr prog locals eInit s initVal mid ∧
      EvalExpr prog locals eLen mid (.field (len : F)) (hMid, rMid) ∧
      len < sliceBound ∧
      res = .mutSlice initVal.type (if len = 0 then 0 else rMid.length) len ∧
      s' = (hMid, rMid ++ List.replicate len initVal) := by
  cases h with
  | allocSlice hi hl hlt => exact ⟨_, _, _, _, _, hi, hl, hlt, rfl, rfl⟩

theorem evalExpr_sliceLen_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {eSlice : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.sliceLen eSlice) s res s') :
    ∃ (target : MutTy) (base len : Nat),
      EvalExpr prog locals eSlice s (.mutSlice target base len) s' ∧
      res = .field (len : F) := by
  cases h with
  | sliceLen hs => exact ⟨_, _, _, hs, rfl⟩

theorem evalExpr_sliceRead_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {eSlice eIdx : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.sliceRead eSlice eIdx) s res s') :
    ∃ (target : MutTy) (base len idx : Nat) (mid : MutStore F),
      EvalExpr prog locals eSlice s (.mutSlice target base len) mid ∧
      EvalExpr prog locals eIdx mid (.field (idx : F)) s' ∧
      idx < sliceBound ∧ idx < len ∧
      s'.2[base + idx]? = some res ∧ res.type = target := by
  cases h with
  | sliceRead hs hi hB hIn hL hT => exact ⟨_, _, _, _, _, hs, hi, hB, hIn, hL, hT⟩

theorem evalExpr_sliceWrite_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {eSlice eIdx eVal : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.sliceWrite eSlice eIdx eVal) s res s') :
    ∃ (target : MutTy) (base len idx : Nat) (mid1 mid2 : MutStore F)
      (val : MutSourceValue F) (after : MutStore F) (existing : MutSourceValue F),
      EvalExpr prog locals eSlice s (.mutSlice target base len) mid1 ∧
      EvalExpr prog locals eIdx mid1 (.field (idx : F)) mid2 ∧
      EvalExpr prog locals eVal mid2 val after ∧
      idx < sliceBound ∧ idx < len ∧
      after.2[base + idx]? = some existing ∧
      existing.type = target ∧ val.type = target ∧
      res = .tuple [] ∧ s' = (after.1, after.2.set (base + idx) val) := by
  cases h with
  | sliceWrite hs hi hv hB hIn hC hET hVT =>
    exact ⟨_, _, _, _, _, _, _, _, _, hs, hi, hv, hB, hIn, hC, hET, hVT, rfl, rfl⟩

theorem evalExpr_binary_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {op : Aiur.BinOp} {l r : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.binary op l r) s res s') :
    ∃ x y mid, EvalExpr prog locals l s x mid ∧ EvalExpr prog locals r mid y s' ∧
      evalBinOp op x y = .ok res := by
  cases h with
  | binary hl hr hop => exact ⟨_, _, _, hl, hr, hop⟩

theorem evalExpr_assertEq_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {a : Aiur.Assertion} {l r : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.assertEq a l r) s res s') :
    ∃ x y mid, EvalExpr prog locals l s x mid ∧ EvalExpr prog locals r mid y s' ∧
      x = y ∧ res = .tuple [] := by
  cases h with
  | assertEq hl hr hop =>
    obtain ⟨_, hxy, hres⟩ := evalAssertEq_ok.mp hop
    exact ⟨_, _, _, hl, hr, hxy, hres⟩

theorem evalExpr_call1_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e]) s res s') :
    ∃ v mid, EvalExpr prog locals e s v mid ∧ EvalFn prog name [v] mid res s' := by
  cases h with
  | call hargs hcallee =>
    cases hargs with
    | cons he hnil => cases hnil; exact ⟨_, _, he, hcallee⟩

theorem evalExpr_call2_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e1, e2]) s res s') :
    ∃ v1 v2 mid1 mid2,
      EvalExpr prog locals e1 s v1 mid1 ∧
      EvalExpr prog locals e2 mid1 v2 mid2 ∧
      EvalFn prog name [v1, v2] mid2 res s' := by
  cases h with
  | call hargs hcallee =>
    cases hargs with
    | cons he1 htail =>
      cases htail with
      | cons he2 hnil => cases hnil; exact ⟨_, _, _, _, he1, he2, hcallee⟩

theorem evalExpr_call3_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 e2 e3 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e1, e2, e3]) s res s') :
    ∃ v1 v2 v3 mid1 mid2 mid3,
      EvalExpr prog locals e1 s v1 mid1 ∧
      EvalExpr prog locals e2 mid1 v2 mid2 ∧
      EvalExpr prog locals e3 mid2 v3 mid3 ∧
      EvalFn prog name [v1, v2, v3] mid3 res s' := by
  cases h with
  | call hargs hcallee =>
    cases hargs with
    | cons he1 h1 =>
      cases h1 with
      | cons he2 h2 =>
        cases h2 with
        | cons he3 hnil => cases hnil; exact ⟨_, _, _, _, _, _, he1, he2, he3, hcallee⟩

theorem evalExpr_call4_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 e2 e3 e4 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e1, e2, e3, e4]) s res s') :
    ∃ v1 v2 v3 v4 mid1 mid2 mid3 mid4,
      EvalExpr prog locals e1 s v1 mid1 ∧
      EvalExpr prog locals e2 mid1 v2 mid2 ∧
      EvalExpr prog locals e3 mid2 v3 mid3 ∧
      EvalExpr prog locals e4 mid3 v4 mid4 ∧
      EvalFn prog name [v1, v2, v3, v4] mid4 res s' := by
  cases h with
  | call hargs hcallee =>
    cases hargs with
    | cons he1 h1 =>
      cases h1 with
      | cons he2 h2 =>
        cases h2 with
        | cons he3 h3 =>
          cases h3 with
          | cons he4 hnil =>
            cases hnil; exact ⟨_, _, _, _, _, _, _, _, he1, he2, he3, he4, hcallee⟩

theorem evalExpr_call5_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 e2 e3 e4 e5 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e1, e2, e3, e4, e5]) s res s') :
    ∃ v1 v2 v3 v4 v5 mid1 mid2 mid3 mid4 mid5,
      EvalExpr prog locals e1 s v1 mid1 ∧
      EvalExpr prog locals e2 mid1 v2 mid2 ∧
      EvalExpr prog locals e3 mid2 v3 mid3 ∧
      EvalExpr prog locals e4 mid3 v4 mid4 ∧
      EvalExpr prog locals e5 mid4 v5 mid5 ∧
      EvalFn prog name [v1, v2, v3, v4, v5] mid5 res s' := by
  cases h with
  | call hargs hcallee =>
    cases hargs with
    | cons he1 h1 =>
      cases h1 with
      | cons he2 h2 =>
        cases h2 with
        | cons he3 h3 =>
          cases h3 with
          | cons he4 h4 =>
            cases h4 with
            | cons he5 hnil =>
              cases hnil; exact ⟨_, _, _, _, _, _, _, _, _, _, he1, he2, he3, he4, he5, hcallee⟩

theorem evalFn_fn_inv {prog : MutProgram F} {name : String} {func : MutFunction F}
    (hfn : prog.findFunction? name = some func)
    {args : List (MutSourceValue F)} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog name args s res s') :
    EvalExpr prog ((func.params.map Prod.fst).zip args) func.body s res s' := by
  cases hev with
  | intro hprep hbody =>
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [hfn] at hfn'; cases hfn'; exact hbody
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [hfn] at hnone; cases hnone

/-! ### Trap Impossibility Lemmas -/

theorem trapAssert_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {msg : String} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((trapAssert msg).map (Nat.cast : Nat → F)) s res s' := by
  intro h
  simp only [trapAssert, litE, MutExpr.map] at h
  obtain ⟨x, y, mid, hl, hr, hxy, _⟩ := evalExpr_assertEq_inv h
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hl
  obtain ⟨rfl, _⟩ := evalExpr_literal_inv hr
  simp only [MutValue.field.injEq, Nat.cast_zero, Nat.cast_one] at hxy
  exact zero_ne_one hxy

theorem evalExpr_letWildcard_trapAssert_impossible {prog : MutProgram F}
    {locals : MutEnvironment F Nat} {msg : String} {cont : MutExpr F}
    {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals
        (.letValue .wildcard ((trapAssert msg).map (Nat.cast : Nat → F)) cont) s res s' := by
  intro h
  obtain ⟨_, _, htrap, _⟩ := evalExpr_seq_inv h
  exact trapAssert_impossible htrap

theorem evalExpr_seq_trapAssert_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {msg : String} {cont : MutExpr Nat} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((seqE (trapAssert msg) cont).map (Nat.cast : Nat → F)) s res s' := by
  intro h
  simp only [seqE, MutExpr.map, MutPattern.map] at h
  exact evalExpr_letWildcard_trapAssert_impossible h

theorem trapValE_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {msg : String} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((trapValE msg).map (Nat.cast : Nat → F)) s res s' :=
  evalExpr_seq_trapAssert_impossible

theorem trapOptCellE_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {msg : String} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((trapOptCellE msg).map (Nat.cast : Nat → F)) s res s' :=
  evalExpr_seq_trapAssert_impossible

theorem trapFieldE_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {msg : String} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((trapFieldE msg).map (Nat.cast : Nat → F)) s res s' :=
  evalExpr_seq_trapAssert_impossible

theorem trapU64E_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {msg : String} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((trapU64E msg).map (Nat.cast : Nat → F)) s res s' :=
  evalExpr_seq_trapAssert_impossible

/-! ### `selectArm` Helpers for Arity-Bucketed Body-Field Dispatch (`decBodyFieldsOfExpr` / `incBodyFieldsOfExpr`) -/

private theorem selectArm_decArityArms_large
    (flVar : String) (ks : List Nat) {k : Nat} (hk : k ∈ ks)
    {idxF : F} {fieldVals : List (MutSourceValue F)} (hlen : fieldVals.length = k) :
    selectArm (.construct objBodyLEnumName (arityCtorName k) (.field idxF :: fieldVals))
      ((ks.map (decArityArm .large flVar)).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames k).zip fieldVals,
      (seqExprs ((fieldPatNames k).map fun nm =>
        .call rtRcDecName [varE flVar, varE nm]) unitE).map (Nat.cast : Nat → F)) := by
  induction ks with
  | nil => exact False.elim (List.not_mem_nil hk)
  | cons x xs ih =>
    by_cases hxk : x = k
    · subst hxk
      simp only [List.map_cons, decArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        selectArm, MutPattern.map, map_mutPattern_bind, MutPattern.bindings,
        MutPattern.bindingsList, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (by simp [hlen])]
      simp
    · have hne : arityCtorName x ≠ arityCtorName k := fun h => hxk (arityCtorName_inj h)
      simp only [List.map_cons, decArityArm, pBodyArity, objBodyEnumNameOf,
        selectArm, MutPattern.map, MutPattern.bindings, hne, and_false, ↓reduceIte]
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact absurd rfl hxk
      · exact ih hmem

private theorem selectArm_incArityArms_large
    (ks : List Nat) {k : Nat} (hk : k ∈ ks)
    {idxF : F} {fieldVals : List (MutSourceValue F)} (hlen : fieldVals.length = k) :
    selectArm (.construct objBodyLEnumName (arityCtorName k) (.field idxF :: fieldVals))
      ((ks.map (incArityArm .large)).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames k).zip fieldVals,
      (seqExprs ((fieldPatNames k).map fun nm =>
        .call rtRcIncName [varE nm, litE 1]) unitE).map (Nat.cast : Nat → F)) := by
  induction ks with
  | nil => exact False.elim (List.not_mem_nil hk)
  | cons x xs ih =>
    by_cases hxk : x = k
    · subst hxk
      simp only [List.map_cons, incArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        selectArm, MutPattern.map, map_mutPattern_bind, MutPattern.bindings,
        MutPattern.bindingsList, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (by simp [hlen])]
      simp
    · have hne : arityCtorName x ≠ arityCtorName k := fun h => hxk (arityCtorName_inj h)
      simp only [List.map_cons, incArityArm, pBodyArity, objBodyEnumNameOf,
        selectArm, MutPattern.map, MutPattern.bindings, hne, and_false, ↓reduceIte]
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact absurd rfl hxk
      · exact ih hmem

/-- Match arms for `decBodyFieldsOfExpr sc ctors flVar`. -/
def decBodyArmsOf (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo) (flVar : String) :
    List (MutPattern Nat × MutExpr Nat) :=
  match sc with
  | .small =>
    [(pBodyShellOf .small, unitE),
     (pBodyArr (.bind "_len") (.bind "_data"),
       .call rtArrDecRangeName [varE flVar, varE "_data", litE 0, varE "_len"]),
     decArityArm .small flVar 1,
     decArityArm .small flVar 2]
  | .medium =>
    [(pBodyShellOf .medium, unitE),
     decArityArm .medium flVar 3,
     decArityArm .medium flVar 4,
     decArityArm .medium flVar 5]
  | .large =>
    (pBodyShellOf .large, unitE) :: (largeArities ctors).map (decArityArm .large flVar)

/-- Match arms for `incBodyFieldsOfExpr sc ctors`. -/
def incBodyArmsOf (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo) :
    List (MutPattern Nat × MutExpr Nat) :=
  match sc with
  | .small =>
    [(pBodyShellOf .small, unitE),
     (pBodyArr .wildcard .wildcard, unitE),
     incArityArm .small 1,
     incArityArm .small 2]
  | .medium =>
    [(pBodyShellOf .medium, unitE),
     incArityArm .medium 3,
     incArityArm .medium 4,
     incArityArm .medium 5]
  | .large =>
    (pBodyShellOf .large, unitE) :: (largeArities ctors).map (incArityArm .large)

theorem decBodyFieldsOfExpr_eq (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo)
    (flVar bodyVar : String) :
    decBodyFieldsOfExpr sc ctors flVar bodyVar =
      .matchValue (varE bodyVar) (decBodyArmsOf sc ctors flVar) := by
  cases sc <;> rfl

theorem incBodyFieldsOfExpr_eq (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo)
    (bodyVar : String) :
    incBodyFieldsOfExpr sc ctors bodyVar =
      .matchValue (varE bodyVar) (incBodyArmsOf sc ctors) := by
  cases sc <;> rfl

/-- `selectArm` for `decBodyFieldsOfExpr` on `ObjBody<sc>::Shell`. -/
theorem selectArm_decBodyFieldsOf_shell (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo)
    (flVar : String) :
    selectArm (.construct (objBodyEnumNameOf sc) "Shell" [] : MutSourceValue F)
      ((decBodyArmsOf sc ctors flVar).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([], unitE.map (Nat.cast : Nat → F)) := by
  cases sc <;> simp [decBodyArmsOf, selectArm, pBodyShellOf, objBodyEnumNameOf, MutPattern.map,
    MutPattern.bindings, MutPattern.bindingsList]

/-- `selectArm` for `decBodyFieldsOfExpr .small` on `ObjBodyS::Arr`. -/
theorem selectArm_decBodyFieldsOf_arr (ctors : List IxCC.Lam.CtorInfo)
    (flVar : String) {lenF : F} {base cap : Nat} :
    selectArm (.construct objBodySEnumName "Arr" [.field lenF, .mutSlice valTy base cap])
      ((decBodyArmsOf .small ctors flVar).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([("_len", .field lenF), ("_data", .mutSlice valTy base cap)],
      (MutExpr.call rtArrDecRangeName [varE flVar, varE "_data", litE 0, varE "_len"]).map
        (Nat.cast : Nat → F)) := by
  have hneS : "Shell" ≠ "Arr" := by decide
  simp only [decBodyArmsOf, List.map_cons, List.map_nil, selectArm, pBodyShellOf, pBodyArr,
    objBodyEnumNameOf, MutPattern.map, MutPattern.bindings, MutPattern.bindingsList,
    hneS, and_false, and_self, ↓reduceIte, bind, Option.bind, pure, List.cons_append,
    List.nil_append]

/-- `selectArm` for `decBodyFieldsOfExpr` on an arity-bucketed constructor `ObjBody<sc>::A<k>`. -/
theorem selectArm_decBodyFieldsOf_ctor (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo)
    (flVar : String) {info : IxCC.Lam.CtorInfo} {idxF : F} {fieldVals : List (MutSourceValue F)}
    (hmem : info ∈ ctors) (hpos : info.arity > 0)
    (hClass : sizeClassOfArity info.arity = sc)
    (hlen : fieldVals.length = info.arity) :
    selectArm (.construct (objBodyEnumNameOf sc) (arityCtorName info.arity) (.field idxF :: fieldVals))
      ((decBodyArmsOf sc ctors flVar).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames info.arity).zip fieldVals,
      (seqExprs ((fieldPatNames info.arity).map fun nm =>
        .call rtRcDecName [varE flVar, varE nm]) unitE).map (Nat.cast : Nat → F)) := by
  cases sc with
  | small =>
    have hle2 : info.arity ≤ 2 := (sizeClassOfArity_eq_small_iff info.arity).mp hClass
    clear hClass
    have hk : info.arity = 1 ∨ info.arity = 2 := by omega
    rcases hk with h1 | h2
    · rw [h1] at hlen ⊢
      simp only [decBodyArmsOf, arityCtorName_one, List.map_cons, selectArm,
        pBodyShellOf, pBodyArr, decArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure]
      rw [bindingsList_map_bind (by simp [hlen])]
      simp
    · rw [h2] at hlen ⊢
      have hneS : "Shell" ≠ "A2" := by decide
      have hneA : "Arr" ≠ "A2" := by decide
      have hne1 : "A1" ≠ "A2" := by decide
      simp only [decBodyArmsOf, arityCtorName_two, arityCtorName_one, List.map_cons, selectArm,
        pBodyShellOf, pBodyArr, decArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, hneA, hne1, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 2) (by simp [hlen])]
      simp
  | medium =>
    have hbd := (sizeClassOfArity_eq_medium_iff info.arity).mp hClass
    clear hClass
    have hk : info.arity = 3 ∨ info.arity = 4 ∨ info.arity = 5 := by omega
    rcases hk with h3 | h4 | h5
    · rw [h3] at hlen ⊢
      have hneS : "Shell" ≠ "A3" := by decide
      simp only [decBodyArmsOf, arityCtorName_three, List.map_cons, selectArm,
        pBodyShellOf, decArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 3) (by simp [hlen])]
      simp
    · rw [h4] at hlen ⊢
      have hneS : "Shell" ≠ "A4" := by decide
      have hne3 : "A3" ≠ "A4" := by decide
      simp only [decBodyArmsOf, arityCtorName_four, arityCtorName_three, List.map_cons, selectArm,
        pBodyShellOf, decArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, hne3, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 4) (by simp [hlen])]
      simp
    · rw [h5] at hlen ⊢
      have hneS : "Shell" ≠ "A5" := by decide
      have hne3 : "A3" ≠ "A5" := by decide
      have hne4 : "A4" ≠ "A5" := by decide
      simp only [decBodyArmsOf, arityCtorName_five, arityCtorName_four, arityCtorName_three,
        List.map_cons, selectArm, pBodyShellOf, decArityArm, pBodyArity,
        fieldPats, objBodyEnumNameOf, MutPattern.map, map_mutPattern_bind,
        MutPattern.bindings, MutPattern.bindingsList, hneS, hne3, hne4, and_false, and_self,
        ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 5) (by simp [hlen])]
      simp
  | large =>
    have hge6 : 6 ≤ info.arity := (sizeClassOfArity_eq_large_iff info.arity).mp hClass
    have hmemLar : info.arity ∈ largeArities ctors :=
      mem_largeArities_iff.mpr ⟨hge6, info, hmem, rfl⟩
    have hneS : "Shell" ≠ arityCtorName info.arity := Ne.symm (arityCtorName_ne_shell info.arity)
    simp only [decBodyArmsOf, List.map_cons, selectArm, pBodyShellOf, objBodyEnumNameOf,
      MutPattern.map, MutPattern.bindings, hneS, and_false, ↓reduceIte]
    exact selectArm_decArityArms_large flVar (largeArities ctors) hmemLar hlen

/-- `selectArm` for `incBodyFieldsOfExpr` on `ObjBody<sc>::Shell`. -/
theorem selectArm_incBodyFieldsOf_shell (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo) :
    selectArm (.construct (objBodyEnumNameOf sc) "Shell" [] : MutSourceValue F)
      ((incBodyArmsOf sc ctors).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([], unitE.map (Nat.cast : Nat → F)) := by
  cases sc <;> simp [incBodyArmsOf, selectArm, pBodyShellOf, objBodyEnumNameOf, MutPattern.map,
    MutPattern.bindings, MutPattern.bindingsList]

/-- `selectArm` for `incBodyFieldsOfExpr` on an arity-bucketed constructor `ObjBody<sc>::A<k>`. -/
theorem selectArm_incBodyFieldsOf_ctor (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo)
    {info : IxCC.Lam.CtorInfo} {idxF : F} {fieldVals : List (MutSourceValue F)}
    (hmem : info ∈ ctors) (hpos : info.arity > 0)
    (hClass : sizeClassOfArity info.arity = sc)
    (hlen : fieldVals.length = info.arity) :
    selectArm (.construct (objBodyEnumNameOf sc) (arityCtorName info.arity) (.field idxF :: fieldVals))
      ((incBodyArmsOf sc ctors).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames info.arity).zip fieldVals,
      (seqExprs ((fieldPatNames info.arity).map fun nm =>
        .call rtRcIncName [varE nm, litE 1]) unitE).map (Nat.cast : Nat → F)) := by
  cases sc with
  | small =>
    have hle2 : info.arity ≤ 2 := (sizeClassOfArity_eq_small_iff info.arity).mp hClass
    clear hClass
    have hk : info.arity = 1 ∨ info.arity = 2 := by omega
    rcases hk with h1 | h2
    · rw [h1] at hlen ⊢
      simp only [incBodyArmsOf, arityCtorName_one, List.map_cons, selectArm,
        pBodyShellOf, pBodyArr, incArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure]
      rw [bindingsList_map_bind (by simp [hlen])]
      simp
    · rw [h2] at hlen ⊢
      have hneS : "Shell" ≠ "A2" := by decide
      have hneA : "Arr" ≠ "A2" := by decide
      have hne1 : "A1" ≠ "A2" := by decide
      simp only [incBodyArmsOf, arityCtorName_two, arityCtorName_one, List.map_cons, selectArm,
        pBodyShellOf, pBodyArr, incArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, hneA, hne1, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 2) (by simp [hlen])]
      simp
  | medium =>
    have hbd := (sizeClassOfArity_eq_medium_iff info.arity).mp hClass
    clear hClass
    have hk : info.arity = 3 ∨ info.arity = 4 ∨ info.arity = 5 := by omega
    rcases hk with h3 | h4 | h5
    · rw [h3] at hlen ⊢
      have hneS : "Shell" ≠ "A3" := by decide
      simp only [incBodyArmsOf, arityCtorName_three, List.map_cons, selectArm,
        pBodyShellOf, incArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 3) (by simp [hlen])]
      simp
    · rw [h4] at hlen ⊢
      have hneS : "Shell" ≠ "A4" := by decide
      have hne3 : "A3" ≠ "A4" := by decide
      simp only [incBodyArmsOf, arityCtorName_four, arityCtorName_three, List.map_cons, selectArm,
        pBodyShellOf, incArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, hne3, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 4) (by simp [hlen])]
      simp
    · rw [h5] at hlen ⊢
      have hneS : "Shell" ≠ "A5" := by decide
      have hne3 : "A3" ≠ "A5" := by decide
      have hne4 : "A4" ≠ "A5" := by decide
      simp only [incBodyArmsOf, arityCtorName_five, arityCtorName_four, arityCtorName_three,
        List.map_cons, selectArm, pBodyShellOf, incArityArm, pBodyArity,
        fieldPats, objBodyEnumNameOf, MutPattern.map, map_mutPattern_bind,
        MutPattern.bindings, MutPattern.bindingsList, hneS, hne3, hne4, and_false, and_self,
        ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 5) (by simp [hlen])]
      simp
  | large =>
    have hge6 : 6 ≤ info.arity := (sizeClassOfArity_eq_large_iff info.arity).mp hClass
    have hmemLar : info.arity ∈ largeArities ctors :=
      mem_largeArities_iff.mpr ⟨hge6, info, hmem, rfl⟩
    have hneS : "Shell" ≠ arityCtorName info.arity := Ne.symm (arityCtorName_ne_shell info.arity)
    simp only [incBodyArmsOf, List.map_cons, selectArm, pBodyShellOf, objBodyEnumNameOf,
      MutPattern.map, MutPattern.bindings, hneS, and_false, ↓reduceIte]
    exact selectArm_incArityArms_large (largeArities ctors) hmemLar hlen

/-! ### Strong Induction Principle on `EvalFn` (Including All Slice Operations) -/

mutual
  /-- Big-step expression evaluation annotated with an inductive hypothesis `P` at every
  nested function call (`EvalExprWith.call`). -/
  inductive EvalExprWith (program : MutProgram F)
      (P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop) :
      MutEnvironment F Nat → MutExpr F → MutStore F → MutSourceValue F → MutStore F → Prop where
    | literal {locals : MutEnvironment F Nat} {value : F} {store : MutStore F} :
        EvalExprWith program P locals (.literal value) store (.field value) store
    | var {locals : MutEnvironment F Nat} {name : String} {value : MutSourceValue F}
        {store : MutStore F}
        (lookup : locals.find? (·.1 == name) = some (name, value)) :
        EvalExprWith program P locals (.var name) store value store
    | tuple {locals : MutEnvironment F Nat} {exprs : List (MutExpr F)}
        {before after : MutStore F} {values : List (MutSourceValue F)}
        (items : EvalArgsWith program P locals exprs before values after) :
        EvalExprWith program P locals (.tuple exprs) before (.tuple values) after
    | construct {locals : MutEnvironment F Nat} {name ctor : String} {exprs : List (MutExpr F)}
        {before after : MutStore F} {values : List (MutSourceValue F)}
        (items : EvalArgsWith program P locals exprs before values after) :
        EvalExprWith program P locals (.construct name ctor exprs) before
          (.construct name ctor values) after
    | project {locals : MutEnvironment F Nat} {expr : MutExpr F} {index : Nat}
        {before after : MutStore F} {input result : MutSourceValue F}
        (value : EvalExprWith program P locals expr before input after)
        (projected : projectValue input index = .ok result) :
        EvalExprWith program P locals (.project expr index) before result after
    | letValue {locals bindings : MutEnvironment F Nat} {pattern : MutPattern F}
        {expr rest : MutExpr F} {before middle after : MutStore F}
        {input result : MutSourceValue F}
        (value : EvalExprWith program P locals expr before input middle)
        (matched : pattern.bindings input = some bindings)
        (body : EvalExprWith program P (bindings ++ locals) rest middle result after) :
        EvalExprWith program P locals (.letValue pattern expr rest) before result after
    | store {locals : MutEnvironment F Nat} {expr : MutExpr F}
        {before : MutStore F} {input : MutSourceValue F}
        {midHeap : MutHeap F} {midRam : MutRam F}
        (value : EvalExprWith program P locals expr before input (midHeap, midRam)) :
        EvalExprWith program P locals (.store expr) before
          (.ptr input.type midHeap.length) (midHeap ++ [input], midRam)
    | load {locals : MutEnvironment F Nat} {expr : MutExpr F}
        {before after : MutStore F} {input result : MutSourceValue F}
        (pointer : EvalExprWith program P locals expr before input after)
        (loaded : loadValue after.1 input = .ok result) :
        EvalExprWith program P locals (.load expr) before result after
    | alloc {locals : MutEnvironment F Nat} {expr : MutExpr F}
        {before : MutStore F} {input : MutSourceValue F}
        {midHeap : MutHeap F} {midRam : MutRam F}
        (value : EvalExprWith program P locals expr before input (midHeap, midRam)) :
        EvalExprWith program P locals (.alloc expr) before
          (.mutPtr input.type midRam.length) (midHeap, midRam ++ [input])
    | read {locals : MutEnvironment F Nat} {expr : MutExpr F}
        {before after : MutStore F} {input result : MutSourceValue F}
        (pointer : EvalExprWith program P locals expr before input after)
        (loaded : readRam after.2 input = .ok result) :
        EvalExprWith program P locals (.read expr) before result after
    | write {locals : MutEnvironment F Nat} {ptrExpr valExpr : MutExpr F}
        {before middle after : MutStore F} {ptrVal val : MutSourceValue F}
        {ram' : MutRam F}
        (pointer : EvalExprWith program P locals ptrExpr before ptrVal middle)
        (value : EvalExprWith program P locals valExpr middle val after)
        (written : writeRam after.2 ptrVal val = .ok ram') :
        EvalExprWith program P locals (.write ptrExpr valExpr) before (.tuple []) (after.1, ram')
    | allocSlice {locals : MutEnvironment F Nat} {initExpr lenExpr : MutExpr F}
        {before middle : MutStore F} {initVal : MutSourceValue F}
        {len : Nat} {midHeap : MutHeap F} {midRam : MutRam F}
        (init : EvalExprWith program P locals initExpr before initVal middle)
        (lenE : EvalExprWith program P locals lenExpr middle (.field (len : F)) (midHeap, midRam))
        (lenBound : len < sliceBound) :
        EvalExprWith program P locals (.allocSlice initExpr lenExpr) before
          (.mutSlice initVal.type (if len = 0 then 0 else midRam.length) len)
          (midHeap, midRam ++ List.replicate len initVal)
    | sliceLen {locals : MutEnvironment F Nat} {sliceExpr : MutExpr F}
        {before after : MutStore F} {target : MutTy} {base len : Nat}
        (slice : EvalExprWith program P locals sliceExpr before (.mutSlice target base len) after) :
        EvalExprWith program P locals (.sliceLen sliceExpr) before (.field (len : F)) after
    | sliceRead {locals : MutEnvironment F Nat} {sliceExpr idxExpr : MutExpr F}
        {before middle after : MutStore F} {target : MutTy} {base len idx : Nat}
        {result : MutSourceValue F}
        (slice : EvalExprWith program P locals sliceExpr before (.mutSlice target base len) middle)
        (index : EvalExprWith program P locals idxExpr middle (.field (idx : F)) after)
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (loaded : after.2[base + idx]? = some result)
        (typed : result.type = target) :
        EvalExprWith program P locals (.sliceRead sliceExpr idxExpr) before result after
    | sliceWrite {locals : MutEnvironment F Nat} {sliceExpr idxExpr valExpr : MutExpr F}
        {before mid1 mid2 after : MutStore F} {target : MutTy} {base len idx : Nat}
        {val existing : MutSourceValue F}
        (slice : EvalExprWith program P locals sliceExpr before (.mutSlice target base len) mid1)
        (index : EvalExprWith program P locals idxExpr mid1 (.field (idx : F)) mid2)
        (value : EvalExprWith program P locals valExpr mid2 val after)
        (idxBound : idx < sliceBound)
        (inBounds : idx < len)
        (cell : after.2[base + idx]? = some existing)
        (existingTyped : existing.type = target)
        (valueTyped : val.type = target) :
        EvalExprWith program P locals (.sliceWrite sliceExpr idxExpr valExpr) before
          (.tuple []) (after.1, after.2.set (base + idx) val)
    | sliceSub {locals : MutEnvironment F Nat} {sliceExpr startExpr lenExpr : MutExpr F}
        {before mid1 mid2 after : MutStore F} {target : MutTy} {base len start newLen : Nat}
        (slice : EvalExprWith program P locals sliceExpr before (.mutSlice target base len) mid1)
        (startE : EvalExprWith program P locals startExpr mid1 (.field (start : F)) mid2)
        (lenE : EvalExprWith program P locals lenExpr mid2 (.field (newLen : F)) after)
        (startBound : start < sliceBound)
        (lenBound : newLen < sliceBound)
        (inBounds : start + newLen ≤ len) :
        EvalExprWith program P locals (.sliceSub sliceExpr startExpr lenExpr) before
          (.mutSlice target (if newLen = 0 then 0 else base + start) newLen) after
    | hint {locals : MutEnvironment F Nat} {type : MutTy} {expr : MutExpr F}
        {channel : String} {before after : MutStore F} {input : MutSourceValue F}
        (key : EvalExprWith program P locals expr before input after)
        {value : MutConstant F} (typed : value.WellTyped program.enums type) :
        EvalExprWith program P locals (.hint type expr channel) before value.toValue after
    | neg {locals : MutEnvironment F Nat} {expr : MutExpr F}
        {before after : MutStore F} {input result : MutSourceValue F}
        (value : EvalExprWith program P locals expr before input after)
        (operation : evalNeg input = .ok result) :
        EvalExprWith program P locals (.neg expr) before result after
    | binary {locals : MutEnvironment F Nat} {op : Aiur.BinOp} {lhs rhs : MutExpr F}
        {before middle after : MutStore F} {x y result : MutSourceValue F}
        (left : EvalExprWith program P locals lhs before x middle)
        (right : EvalExprWith program P locals rhs middle y after)
        (operation : evalBinOp op x y = .ok result) :
        EvalExprWith program P locals (.binary op lhs rhs) before result after
    | assertEq {locals : MutEnvironment F Nat} {assertion : Aiur.Assertion}
        {lhs rhs : MutExpr F} {before middle after : MutStore F}
        {x y result : MutSourceValue F}
        (left : EvalExprWith program P locals lhs before x middle)
        (right : EvalExprWith program P locals rhs middle y after)
        (operation : evalAssertEq assertion x y = .ok result) :
        EvalExprWith program P locals (.assertEq assertion lhs rhs) before result after
    | ptrEq {locals : MutEnvironment F Nat} {lhs rhs : MutExpr F}
        {before middle after : MutStore F} {target : MutTy} {a₁ a₂ : Nat} {equal : Bool}
        (left : EvalExprWith program P locals lhs before (.ptr target a₁) middle)
        (right : EvalExprWith program P locals rhs middle (.ptr target a₂) after)
        (inBounds₁ : a₁ < after.1.length)
        (inBounds₂ : a₂ < after.1.length)
        (sound : equal = true → HeapValueEq after.1 (.ptr target a₁) (.ptr target a₂)) :
        EvalExprWith program P locals (.ptrEq lhs rhs) before
          (.field (if equal then 1 else 0)) after
    | mutPtrEq {locals : MutEnvironment F Nat} {lhs rhs : MutExpr F}
        {before middle after : MutStore F} {target : MutTy} {a₁ a₂ : Nat}
        (left : EvalExprWith program P locals lhs before (.mutPtr target a₁) middle)
        (right : EvalExprWith program P locals rhs middle (.mutPtr target a₂) after)
        (inBounds₁ : a₁ < after.2.length)
        (inBounds₂ : a₂ < after.2.length) :
        EvalExprWith program P locals (.mutPtrEq lhs rhs) before
          (.field (if a₁ = a₂ then 1 else 0)) after
    | call {locals : MutEnvironment F Nat} {name : String} {args : List (MutExpr F)}
        {before middle after : MutStore F} {values : List (MutSourceValue F)}
        {result : MutSourceValue F}
        (arguments : EvalArgsWith program P locals args before values middle)
        (callee : EvalFn program name values middle result after)
        (spec : P name values middle result after) :
        EvalExprWith program P locals (.call name args) before result after
    | matchValue {locals bindings : MutEnvironment F Nat} {expr body : MutExpr F}
        {arms : List (MutPattern F × MutExpr F)} {before middle after : MutStore F}
        {input result : MutSourceValue F}
        (value : EvalExprWith program P locals expr before input middle)
        (selected : selectArm input arms = some (bindings, body))
        (branch : EvalExprWith program P (bindings ++ locals) body middle result after) :
        EvalExprWith program P locals (.matchValue expr arms) before result after

  inductive EvalArgsWith (program : MutProgram F)
      (P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop) :
      MutEnvironment F Nat → List (MutExpr F) → MutStore F →
      List (MutSourceValue F) → MutStore F → Prop where
    | nil {locals : MutEnvironment F Nat} {store : MutStore F} :
        EvalArgsWith program P locals [] store [] store
    | cons {locals : MutEnvironment F Nat} {expr : MutExpr F} {exprs : List (MutExpr F)}
        {before middle after : MutStore F} {value : MutSourceValue F}
        {values : List (MutSourceValue F)}
        (head : EvalExprWith program P locals expr before value middle)
        (tail : EvalArgsWith program P locals exprs middle values after) :
        EvalArgsWith program P locals (expr :: exprs) before (value :: values) after
end

theorem EvalExprWith.toEvalExpr {program : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {locals : MutEnvironment F Nat} {expr : MutExpr F}
    {before after : MutStore F} {result : MutSourceValue F}
    (h : EvalExprWith program P locals expr before result after) :
    EvalExpr program locals expr before result after := by
  induction h using EvalExprWith.rec
    (motive_2 := fun l es b vs a _ => EvalArgs program l es b vs a) with
  | literal => exact .literal
  | var hlu => exact .var hlu
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ hp ih => exact .project ih hp
  | letValue _ hm _ vIH bIH => exact .letValue vIH hm bIH
  | store _ ih => exact .store ih
  | load _ hl ih => exact .load ih hl
  | alloc _ ih => exact .alloc ih
  | read _ hr ih => exact .read ih hr
  | write _ _ hw pIH vIH => exact .write pIH vIH hw
  | allocSlice _ _ hB iIH lIH => exact .allocSlice iIH lIH hB
  | sliceLen _ sIH => exact .sliceLen sIH
  | sliceRead _ _ hB hIn hL hT sIH iIH => exact .sliceRead sIH iIH hB hIn hL hT
  | sliceWrite _ _ _ hB hIn hC hET hVT sIH iIH vIH =>
      exact .sliceWrite sIH iIH vIH hB hIn hC hET hVT
  | sliceSub _ _ _ hSB hLB hIn sIH stIH lIH => exact .sliceSub sIH stIH lIH hSB hLB hIn
  | hint _ ht ih => exact .hint ih ht
  | neg _ hn ih => exact .neg ih hn
  | binary _ _ hop lIH rIH => exact .binary lIH rIH hop
  | assertEq _ _ hop lIH rIH => exact .assertEq lIH rIH hop
  | ptrEq _ _ h1 h2 hs lIH rIH => exact .ptrEq lIH rIH h1 h2 hs
  | mutPtrEq _ _ h1 h2 lIH rIH => exact .mutPtrEq lIH rIH h1 h2
  | call _ hc _ aIH => exact .call aIH hc
  | matchValue _ hs _ vIH bIH => exact .matchValue vIH hs bIH
  | nil => exact .nil
  | cons _ _ hIH tIH => exact .cons hIH tIH

theorem EvalArgsWith.toEvalArgs {program : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {locals : MutEnvironment F Nat} {exprs : List (MutExpr F)}
    {before after : MutStore F} {values : List (MutSourceValue F)}
    (h : EvalArgsWith program P locals exprs before values after) :
    EvalArgs program locals exprs before values after := by
  have h' := (EvalExprWith.tuple h).toEvalExpr
  cases h'; assumption

/-- Strong induction principle over `EvalFn`. -/
theorem evalFn_strong_ind {program : MutProgram F}
    (P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop)
    (hstep : ∀ name args locals body before result after,
      prepareCall program name args = .ok (locals, body) →
      EvalExprWith program P locals body before result after →
      P name args before result after)
    {name : String} {args : List (MutSourceValue F)}
    {before after : MutStore F} {result : MutSourceValue F}
    (hev : EvalFn program name args before result after) :
    P name args before result after := by
  induction hev using EvalFn.rec
    (motive_1 := fun l e b r a _ => EvalExprWith program P l e b r a)
    (motive_2 := fun l es b vs a _ => EvalArgsWith program P l es b vs a) with
  | literal => exact .literal
  | var hlu => exact .var hlu
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ hp ih => exact .project ih hp
  | letValue _ hm _ vIH bIH => exact .letValue vIH hm bIH
  | store _ ih => exact .store ih
  | load _ hl ih => exact .load ih hl
  | alloc _ ih => exact .alloc ih
  | read _ hr ih => exact .read ih hr
  | write _ _ hw pIH vIH => exact .write pIH vIH hw
  | allocSlice _ _ hB iIH lIH => exact .allocSlice iIH lIH hB
  | sliceLen _ sIH => exact .sliceLen sIH
  | sliceRead _ _ hB hIn hL hT sIH iIH => exact .sliceRead sIH iIH hB hIn hL hT
  | sliceWrite _ _ _ hB hIn hC hET hVT sIH iIH vIH =>
      exact .sliceWrite sIH iIH vIH hB hIn hC hET hVT
  | sliceSub _ _ _ hSB hLB hIn sIH stIH lIH => exact .sliceSub sIH stIH lIH hSB hLB hIn
  | hint _ ht ih => exact .hint ih ht
  | neg _ hn ih => exact .neg ih hn
  | binary _ _ hop lIH rIH => exact .binary lIH rIH hop
  | assertEq _ _ hop lIH rIH => exact .assertEq lIH rIH hop
  | ptrEq _ _ h1 h2 hs lIH rIH => exact .ptrEq lIH rIH h1 h2 hs
  | mutPtrEq _ _ h1 h2 lIH rIH => exact .mutPtrEq lIH rIH h1 h2
  | call _ hc aIH cIH => exact .call aIH hc cIH
  | matchValue _ hs _ vIH bIH => exact .matchValue vIH hs bIH
  | nil => exact .nil
  | cons _ _ hIH tIH => exact .cons hIH tIH
  | intro hprep _ bIH => exact hstep _ _ _ _ _ _ _ hprep bIH

end EvalHelpers

/-! ## 5. Pure Recursive Extra Primitives (`p_gcd`, `p_pow`) -/

section ExtraPrims

variable {F : Type} [Field F] [DecidableEq F]

private def GcdOk
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = "p_gcd" →
  ∀ a_lo a_hi b_lo b_hi a b,
    args = [.field a_lo, .field a_hi, .field b_lo, .field b_hi] →
    PrimSpec.U64Val a_lo a_hi a → PrimSpec.U64Val b_lo b_hi b →
    s'.1 = s.1 ∧ s'.2 = s.2 ∧ Nat.gcd a b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧
        PrimSpec.U64Val r_lo r_hi (Nat.gcd a b)) ∧
      IxCC.Lam.Prim.sem .natGcd [a, b] = some (.nat (Nat.gcd a b))

/-- Exact backward soundness of pure recursive 64-bit Euclidean GCD (`p_gcd`). -/
theorem p_gcd_sound
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : PrimSpec.U64Val a_lo a_hi a) (hb : PrimSpec.U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_gcd"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ Nat.gcd a b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧
        PrimSpec.U64Val r_lo r_hi (Nat.gcd a b)) ∧
      IxCC.Lam.Prim.sem .natGcd [a, b] = some (.nat (Nat.gcd a b)) := by
  have hall : GcdOk "p_gcd" [.field a_lo, .field a_hi, .field b_lo, .field b_hi]
      (heap, ram) res (heap', ram') := by
    refine evalFn_strong_ind GcdOk ?_ hev
    intro name args locals body before result after hprep hbody hname aLo aHi bLo bHi na nb
      hargs hna hnb
    subst hname hargs
    rcases before with ⟨hB, rB⟩; rcases after with ⟨hA, rA⟩
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasGcd] at hfn'; cases hfn'
      simp only [fn_gcd, MutFunction.map, MutExpr.map, MutPattern.map, varE,
        List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
      cases hbody with
      | matchValue hscrut hsel hbr =>
        obtain ⟨v1, v2, _, hv1, hv2, rfl⟩ := evalExpr_tuple2_inv hscrut.toEvalExpr
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
        by_cases h0 : ((0 : Nat) : F) = bLo ∧ ((0 : Nat) : F) = bHi
        · obtain ⟨h0lo, h0hi⟩ := h0
          have hnb0 : nb = 0 :=
            (PrimSpec.U64Val.lo_hi_eq_iff sc hnb PrimSpec.U64Val.zero).mp ⟨h0lo.symm, h0hi.symm⟩
          subst hnb0
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
          rw [ite_eq_left_of_eq_true _ _ (eq_true h0lo),
              ite_eq_left_of_eq_true _ _ (eq_true h0hi)] at hsel
          simp only [bind, Option.bind, pure, List.append_nil, Option.some.injEq,
            Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbr.toEvalExpr
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
          obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
          cases hst
          exact ⟨rfl, rfl, by rw [Nat.gcd_zero_right]; exact hna.1,
            ⟨aLo, aHi, rfl, by simpa using hna⟩, rfl⟩
        · have hArm : selectArm (.tuple [.field bLo, .field bHi] : MutSourceValue F)
              [(.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F)],
                .tuple [.var "a_lo", .var "a_hi"]),
               (.wildcard,
                .letValue (.tuple [.bind "r_lo", .bind "r_hi"])
                  (.call "p_mod" [.var "a_lo", .var "a_hi", .var "b_lo", .var "b_hi"])
                  (.call "p_gcd" [.var "b_lo", .var "b_hi", .var "r_lo", .var "r_hi"]))] =
              some ([],
                .letValue (.tuple [.bind "r_lo", .bind "r_hi"])
                  (.call "p_mod" [.var "a_lo", .var "a_hi", .var "b_lo", .var "b_hi"])
                  (.call "p_gcd" [.var "b_lo", .var "b_hi", .var "r_lo", .var "r_hi"])) := by
            by_cases hlo : ((0 : Nat) : F) = bLo
            · have hhi : ((0 : Nat) : F) ≠ bHi := fun h' => h0 ⟨hlo, h'⟩
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hlo),
                  ite_eq_right_of_eq_false _ _ (eq_false hhi)]
              simp
            · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hlo)]
              simp
          rw [hArm] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          cases hbr with
          | @letValue _ _ _ _ _ _ midM _ _ _ hmod hpat hrec =>
            obtain ⟨m1, m2, m3, m4, _, _, _, _, hm1, hm2, hm3, hm4, hfnMod⟩ :=
              evalExpr_call4_inv hmod.toEvalExpr
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm3 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm4 rfl
            rcases midM with ⟨hM, rM⟩
            obtain ⟨hMeq, rMeq, _, ⟨rLo, rHi, rfl, hrU⟩, _⟩ :=
              PrimSpec.p_mod_sound rt.hasPrims sc hna hnb hfnMod
            subst hMeq rMeq
            simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
              List.cons_append, List.nil_append, Option.some.injEq] at hpat
            subst hpat
            cases hrec with
            | call hargsRec _ hspec =>
              cases hargsRec with
              | cons hg1 hr1 =>
                cases hr1 with
                | cons hg2 hr2 =>
                  cases hr2 with
                  | cons hg3 hr3 =>
                    cases hr3 with
                    | cons hg4 hnil =>
                      cases hnil
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hg1.toEvalExpr rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hg2.toEvalExpr rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hg3.toEvalExpr rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hg4.toEvalExpr rfl
                      obtain ⟨hAeq, rAeq, hltG, ⟨oLo, oHi, rfl, hoU⟩, _⟩ :=
                        hspec rfl bLo bHi rLo rHi nb (na % nb) rfl hnb hrU
                      have hgcdEq : Nat.gcd nb (na % nb) = Nat.gcd na nb := by
                        rw [Nat.gcd_comm nb (na % nb), ← Nat.gcd_rec nb na, Nat.gcd_comm]
                      rw [hgcdEq] at hltG hoU
                      exact ⟨hAeq, rAeq, hltG, ⟨oLo, oHi, rfl, hoU⟩, rfl⟩
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasGcd] at hnone; cases hnone
  exact hall rfl a_lo a_hi b_lo b_hi a b rfl ha hb

private def PowOk
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = "p_pow" →
  ∀ a_lo a_hi b_lo b_hi a b,
    args = [.field a_lo, .field a_hi, .field b_lo, .field b_hi] →
    PrimSpec.U64Val a_lo a_hi a → PrimSpec.U64Val b_lo b_hi b →
    s'.1 = s.1 ∧ s'.2 = s.2 ∧ a ^ b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧
        PrimSpec.U64Val r_lo r_hi (a ^ b)) ∧
      IxCC.Lam.Prim.sem .natPow [a, b] = some (.nat (a ^ b))

/-- Exact backward soundness of pure recursive 64-bit binary exponentiation (`p_pow`). -/
theorem p_pow_sound
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {a_lo a_hi b_lo b_hi : F} {a b : Nat}
    (ha : PrimSpec.U64Val a_lo a_hi a) (hb : PrimSpec.U64Val b_lo b_hi b)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_pow"
      [.field a_lo, .field a_hi, .field b_lo, .field b_hi] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧ a ^ b < natLimit ∧
      (∃ r_lo r_hi : F, res = .tuple [.field r_lo, .field r_hi] ∧
        PrimSpec.U64Val r_lo r_hi (a ^ b)) ∧
      IxCC.Lam.Prim.sem .natPow [a, b] = some (.nat (a ^ b)) := by
  have hall : PowOk "p_pow" [.field a_lo, .field a_hi, .field b_lo, .field b_hi]
      (heap, ram) res (heap', ram') := by
    refine evalFn_strong_ind PowOk ?_ hev
    intro name args locals body before result after hprep hbody hname aLo aHi bLo bHi na nb
      hargs hna hnb
    subst hname hargs
    rcases before with ⟨hB, rB⟩; rcases after with ⟨hA, rA⟩
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasPow] at hfn'; cases hfn'
      simp only [fn_pow, MutFunction.map, MutExpr.map, MutPattern.map, varE, litE,
        List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
      cases hbody with
      | matchValue hscrutHi hselHi hbrHi =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutHi.toEvalExpr rfl
        by_cases hhi0 : ((0 : Nat) : F) = bHi
        · simp only [selectArm, MutPattern.bindings] at hselHi
          rw [ite_eq_left_of_eq_true _ _ (eq_true hhi0)] at hselHi
          simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
          obtain ⟨rfl, rfl⟩ := hselHi
          have hnbHi0 : nb / 2 ^ 32 = 0 :=
            (smallCast_limb_inj sc (by unfold limbLimit; omega) hnb.hi_lt (hhi0.trans hnb.2.2)).symm
          have hnbLt32 : nb < 2 ^ 32 := by omega
          have hnbLo : bLo = (nb : F) := by rw [hnb.2.1, Nat.mod_eq_of_lt hnbLt32]
          cases hbrHi with
          | matchValue hscrutLo hselLo hbrLo =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLo.toEvalExpr rfl
            by_cases hlo0 : ((0 : Nat) : F) = bLo
            · simp only [selectArm, MutPattern.bindings] at hselLo
              rw [ite_eq_left_of_eq_true _ _ (eq_true hlo0)] at hselLo
              simp only [Option.some.injEq, Prod.mk.injEq] at hselLo
              obtain ⟨rfl, rfl⟩ := hselLo
              have hnb0 : nb = 0 :=
                (smallCast_limb_inj sc (by unfold limbLimit; omega) hnbLt32 (hlo0.trans hnbLo)).symm
              subst hnb0
              obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbrLo.toEvalExpr
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ht1
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ht2
              cases hst
              exact ⟨rfl, rfl, by simp [natLimit],
                ⟨((1 : Nat) : F), ((0 : Nat) : F), rfl,
                  PrimSpec.U64Val.of_lt_limb (by decide)⟩, rfl⟩
            · simp only [selectArm, MutPattern.bindings] at hselLo
              rw [ite_eq_right_of_eq_false _ _ (eq_false hlo0)] at hselLo
              simp only [Option.some.injEq, Prod.mk.injEq] at hselLo
              obtain ⟨rfl, rfl⟩ := hselLo
              cases hbrLo with
              | @letValue _ _ _ _ _ _ midD _ _ _ hdiv hpatDiv hrest1 =>
                obtain ⟨d1, d2, d3, d4, _, _, _, _, hd1, hd2, hd3, hd4, hfnDiv⟩ :=
                  evalExpr_call4_inv hdiv.toEvalExpr
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hd1 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hd2
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hd3
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hd4
                rcases midD with ⟨hD, rD⟩
                have hbU : PrimSpec.U64Val bLo ((0 : Nat) : F) nb := by
                  rw [hnbLo]; exact PrimSpec.U64Val.of_lt_limb hnbLt32
                have h2U : PrimSpec.U64Val ((2 : Nat) : F) ((0 : Nat) : F) 2 :=
                  PrimSpec.U64Val.of_lt_limb (by decide)
                obtain ⟨hDeq, rDeq, qLo, qHi, rLo, rHi, rfl, hqU, hrU⟩ :=
                  PrimSpec.p_u64_divmod_sound rt.hasPrims sc hbU h2U hfnDiv
                subst hDeq rDeq
                simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
                  List.cons_append, List.nil_append, Option.some.injEq] at hpatDiv
                subst hpatDiv
                cases hrest1 with
                | @letValue _ _ _ _ _ _ midP _ _ _ hpowRec hpatPow hrest2 =>
                  cases hpowRec with
                  | call hargsPow _ hspecPow =>
                    cases hargsPow with
                    | cons hp1 hpRest1 =>
                      cases hpRest1 with
                      | cons hp2 hpRest2 =>
                        cases hpRest2 with
                        | cons hp3 hpRest3 =>
                          cases hpRest3 with
                          | cons hp4 hnil =>
                            cases hnil
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hp1.toEvalExpr rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hp2.toEvalExpr rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hp3.toEvalExpr rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hp4.toEvalExpr rfl
                            rcases midP with ⟨hP, rP⟩
                            obtain ⟨hPeq, rPeq, hPowLt, ⟨hLo, hHi, rfl, hhU⟩, _⟩ :=
                              hspecPow rfl aLo aHi qLo qHi na (nb / 2) rfl hna hqU
                            dsimp only at hPeq rPeq; subst hPeq rPeq
                            simp only [MutPattern.bindings, MutPattern.bindingsList, bind,
                              Option.bind, pure, List.cons_append, List.nil_append,
                              Option.some.injEq] at hpatPow
                            subst hpatPow
                            obtain ⟨vs, bs, midS, hmul1, hpatS, hmatchR⟩ :=
                              evalExpr_letTuple_inv hrest2.toEvalExpr
                            obtain ⟨_, _, _, _, _, _, _, _, hs1, hs2, hs3, hs4, hfnMul1⟩ :=
                              evalExpr_call4_inv hmul1
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs1 rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs2 rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs3 rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hs4 rfl
                            rcases midS with ⟨hS, rS⟩
                            obtain ⟨hSeq, rSeq, hSqLt, ⟨sLo, sHi, hResS, hsU⟩, _⟩ :=
                              PrimSpec.p_mul_sound rt.hasPrims sc hhU hhU hfnMul1
                            subst hSeq rSeq
                            simp only [MutValue.tuple.injEq] at hResS; subst hResS
                            simp only [MutPattern.bindingsList, MutPattern.bindings, bind,
                              Option.bind, pure, List.cons_append, List.nil_append,
                              Option.some.injEq] at hpatS
                            subst hpatS
                            have hsqEq : na ^ (nb / 2) * na ^ (nb / 2) = na ^ (2 * (nb / 2)) := by
                              rw [← Nat.pow_add, Nat.two_mul]
                            rw [hsqEq] at hSqLt hsU
                            cases hmatchR with
                            | matchValue hscrutR hselR hbrR =>
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutR rfl
                              have hrLt2 : nb % 2 < 2 := Nat.mod_lt nb (by omega)
                              have hrLoEq : rLo = ((nb % 2 : Nat) : F) := by
                                rw [hrU.2.1, Nat.mod_eq_of_lt (by omega)]
                              by_cases hr0 : ((0 : Nat) : F) = rLo
                              · simp only [selectArm, MutPattern.bindings] at hselR
                                rw [ite_eq_left_of_eq_true _ _ (eq_true hr0)] at hselR
                                simp only [Option.some.injEq, Prod.mk.injEq] at hselR
                                obtain ⟨rfl, rfl⟩ := hselR
                                have hmod0 : nb % 2 = 0 :=
                                  (smallCast_limb_inj sc (by unfold limbLimit; omega)
                                    (by unfold limbLimit; omega) (hr0.trans hrLoEq)).symm
                                have hnbEq : 2 * (nb / 2) = nb := by omega
                                obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hbrR
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
                                obtain ⟨rfl, hst⟩ := evalExpr_var_eq ht2 rfl
                                cases hst
                                rw [hnbEq] at hSqLt hsU
                                exact ⟨rfl, rfl, hSqLt, ⟨sLo, sHi, rfl, hsU⟩, rfl⟩
                              · simp only [selectArm, MutPattern.bindings] at hselR
                                rw [ite_eq_right_of_eq_false _ _ (eq_false hr0)] at hselR
                                simp only [Option.some.injEq, Prod.mk.injEq] at hselR
                                obtain ⟨rfl, rfl⟩ := hselR
                                have hmod1 : nb % 2 = 1 := by
                                  rcases Nat.mod_two_eq_zero_or_one nb with h0 | h1
                                  · exact absurd (by rw [hrLoEq, h0]) hr0
                                  · exact h1
                                have hnbEq : 2 * (nb / 2) + 1 = nb := by omega
                                obtain ⟨_, _, _, _, _, _, _, _, hm1, hm2, hm3, hm4, hfnMul2⟩ :=
                                  evalExpr_call4_inv hbrR
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm1 rfl
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm2 rfl
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm3 rfl
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm4 rfl
                                obtain ⟨hAeq, rAeq, hFinLt, ⟨oLo, oHi, rfl, hoU⟩, _⟩ :=
                                  PrimSpec.p_mul_sound rt.hasPrims sc hsU hna hfnMul2
                                have hpowFin : na ^ (2 * (nb / 2)) * na = na ^ nb := by
                                  rw [← Nat.pow_succ, show (2 * (nb / 2)).succ = nb by omega]
                                rw [hpowFin] at hFinLt hoU
                                exact ⟨hAeq, rAeq, hFinLt, ⟨oLo, oHi, rfl, hoU⟩, rfl⟩
        · simp only [selectArm, MutPattern.bindings] at hselHi
          rw [ite_eq_right_of_eq_false _ _ (eq_false hhi0)] at hselHi
          simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
          obtain ⟨rfl, rfl⟩ := hselHi
          have hnbNe0 : nb ≠ 0 := by
            intro h0; subst h0; exact hhi0 hnb.2.2.symm
          cases hbrHi.toEvalExpr with
          | matchValue hscrutA hselA hbrA =>
            obtain ⟨t1, t2, _, ht1, ht2, rfl⟩ := evalExpr_tuple2_inv hscrutA
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht1 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ht2 rfl
            by_cases ha0 : ((0 : Nat) : F) = aLo ∧ ((0 : Nat) : F) = aHi
            · obtain ⟨h0l, h0h⟩ := ha0
              have hna0 : na = 0 :=
                (PrimSpec.U64Val.lo_hi_eq_iff sc hna PrimSpec.U64Val.zero).mp ⟨h0l.symm, h0h.symm⟩
              subst hna0
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
              rw [ite_eq_left_of_eq_true _ _ (eq_true h0l),
                  ite_eq_left_of_eq_true _ _ (eq_true h0h)] at hselA
              simp only [bind, Option.bind, pure, List.append_nil, Option.some.injEq,
                Prod.mk.injEq] at hselA
              obtain ⟨rfl, rfl⟩ := hselA
              obtain ⟨o1, o2, _, ho1, ho2, rfl⟩ := evalExpr_tuple2_inv hbrA
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ho1
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ho2
              cases hst
              have hzp : 0 ^ nb = 0 := Nat.zero_pow (Nat.pos_of_ne_zero hnbNe0)
              exact ⟨rfl, rfl, by rw [hzp]; unfold natLimit; omega,
                ⟨((0 : Nat) : F), ((0 : Nat) : F), rfl, by rw [hzp]; exact PrimSpec.U64Val.zero⟩,
                rfl⟩
            · by_cases ha1 : ((1 : Nat) : F) = aLo ∧ ((0 : Nat) : F) = aHi
              · obtain ⟨h1l, h0h⟩ := ha1
                have hna1 : na = 1 :=
                  (PrimSpec.U64Val.lo_hi_eq_iff sc hna
                    (PrimSpec.U64Val.of_lt_limb (n := 1) (by decide))).mp ⟨h1l.symm, h0h.symm⟩
                subst hna1
                have h0ne1 : ((0 : Nat) : F) ≠ aLo := by rw [← h1l]; simp
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
                rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne1),
                    ite_eq_left_of_eq_true _ _ (eq_true h1l),
                    ite_eq_left_of_eq_true _ _ (eq_true h0h)] at hselA
                simp only [bind, Option.bind, pure, List.append_nil, Option.some.injEq,
                  Prod.mk.injEq] at hselA
                obtain ⟨rfl, rfl⟩ := hselA
                obtain ⟨o1, o2, _, ho1, ho2, rfl⟩ := evalExpr_tuple2_inv hbrA
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ho1
                obtain ⟨rfl, hst⟩ := evalExpr_literal_inv ho2
                cases hst
                have hop : 1 ^ nb = 1 := Nat.one_pow nb
                exact ⟨rfl, rfl, by rw [hop]; unfold natLimit; omega,
                  ⟨((1 : Nat) : F), ((0 : Nat) : F), rfl,
                    by rw [hop]; exact PrimSpec.U64Val.of_lt_limb (by decide)⟩, rfl⟩
              · have hArmW : selectArm (.tuple [.field aLo, .field aHi] : MutSourceValue F)
                    [(.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F)],
                      .tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F)]),
                     (.tuple [.literal ((1 : Nat) : F), .literal ((0 : Nat) : F)],
                      .tuple [.literal ((1 : Nat) : F), .literal ((0 : Nat) : F)]),
                     (.wildcard, (trapU64E "p_pow: overflow").map (Nat.cast : Nat → F))] =
                    some ([], (trapU64E "p_pow: overflow").map (Nat.cast : Nat → F)) := by
                  have h1 : MutPattern.bindings (.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F)])
                      (.tuple [.field aLo, .field aHi] : MutSourceValue F) = none := by
                    simp only [MutPattern.bindings, MutPattern.bindingsList]
                    by_cases h0l : ((0 : Nat) : F) = aLo
                    · have h0h : ((0 : Nat) : F) ≠ aHi := fun h' => ha0 ⟨h0l, h'⟩
                      rw [ite_eq_left_of_eq_true _ _ (eq_true h0l),
                          ite_eq_right_of_eq_false _ _ (eq_false h0h)]
                      rfl
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0l)]
                      rfl
                  have h2 : MutPattern.bindings (.tuple [.literal ((1 : Nat) : F), .literal ((0 : Nat) : F)])
                      (.tuple [.field aLo, .field aHi] : MutSourceValue F) = none := by
                    simp only [MutPattern.bindings, MutPattern.bindingsList]
                    by_cases h1l : ((1 : Nat) : F) = aLo
                    · have h0h : ((0 : Nat) : F) ≠ aHi := fun h' => ha1 ⟨h1l, h'⟩
                      rw [ite_eq_left_of_eq_true _ _ (eq_true h1l),
                          ite_eq_right_of_eq_false _ _ (eq_false h0h)]
                      rfl
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1l)]
                      rfl
                  simp only [selectArm, h1, h2, MutPattern.bindings]
                rw [hArmW] at hselA
                simp only [Option.some.injEq, Prod.mk.injEq] at hselA
                obtain ⟨rfl, rfl⟩ := hselA
                exact False.elim (trapU64E_impossible hbrA)
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasPow] at hnone; cases hnone
  exact hall rfl a_lo a_hi b_lo b_hi a b rfl ha hb

end ExtraPrims

/-! ## 6. Core Size-Class Perceus Helpers & Array Loop Helpers -/

section RuntimeFrames

/-- Frame invariant preserved by reference-count increments (`rt_rc_inc`, `rt_rc_inc_list`,
`incBodyFieldsOfExpr`): cell count unchanged, RAM modified only at cell headers, live cell bodies
preserved with monotone RCs, and owned array slices preserved. -/
def RcIncFrame {F : Type} (st st' : PhysState) (cellAddr : Nat → Nat) (ram ram' : MutRam F) : Prop :=
  st'.cells.length = st.cells.length ∧
  RamHeadersOnly st.cells.length cellAddr ram ram' ∧
  (∀ (b rc₀ : Nat) (pb₀ : PhysBody), st.cells[b]? = some (PhysCell.live rc₀ pb₀) →
    ∃ rc₁ : Nat, rc₀ ≤ rc₁ ∧ st'.cells[b]? = some (PhysCell.live rc₁ pb₀)) ∧
  (∀ (b rc₁ : Nat) (pb₀ : PhysBody), st'.cells[b]? = some (PhysCell.live rc₁ pb₀) →
    ∃ rc₀ : Nat, st.cells[b]? = some (PhysCell.live rc₀ pb₀)) ∧
  (∀ b bc cc, CellOwnsSlice st' cellAddr ram' b bc cc ↔ CellOwnsSlice st cellAddr ram b bc cc)

/-- Frame invariant preserved by decrements and free-list pushes (`rt_rc_dec`, `rt_rc_dec_s/m/l`,
`rt_arr_dec_range`, `rt_free_push_s/m/l`, `rt_drop_slot`): cell count unchanged, RAM modified only
at cell headers and `0`, and every remaining live array slice was already live with the same
backing slice. -/
def RcDecFrame {F : Type} (st st' : PhysState) (cellAddr : Nat → Nat) (ram ram' : MutRam F) : Prop :=
  st'.cells.length = st.cells.length ∧
  RamHeadersOnly st.cells.length cellAddr ram ram' ∧
  (∀ b bc cc, CellOwnsSlice st' cellAddr ram' b bc cc → CellOwnsSlice st cellAddr ram b bc cc)

/-- `ram'` has the same length as `ram` and agrees with `ram` outside `{0} ∪ {cellAddr b | b < n} ∪ [lo, hi)`. -/
def RamHeadersOrSlice {F : Type} (n : Nat) (cellAddr : Nat → Nat) (lo hi : Nat)
    (ram ram' : MutRam F) : Prop :=
  ram'.length = ram.length ∧
  ∀ addr, addr ≠ 0 → (∀ b < n, addr ≠ cellAddr b) →
    ¬ (lo ≤ addr ∧ addr < hi) → ram'[addr]? = ram[addr]?

theorem RcIncFrame.refl {F : Type} (st : PhysState) (cellAddr : Nat → Nat) (ram : MutRam F) :
    RcIncFrame st st cellAddr ram ram :=
  ⟨rfl, RamHeadersOnly.refl _ _ _,
    fun _ rc₀ _ h => ⟨rc₀, Nat.le_refl _, h⟩,
    fun _ rc₁ _ h => ⟨rc₁, h⟩,
    fun _ _ _ => Iff.rfl⟩

theorem RcIncFrame.trans {F : Type} {st₁ st₂ st₃ : PhysState} {cellAddr : Nat → Nat}
    {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RcIncFrame st₁ st₂ cellAddr r₁ r₂) (h₂₃ : RcIncFrame st₂ st₃ cellAddr r₂ r₃) :
    RcIncFrame st₁ st₃ cellAddr r₁ r₃ := by
  refine ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.1.trans (h₁₂.1 ▸ h₂₃.2.1), ?_, ?_, ?_⟩
  · intro b rc₀ pb₀ h
    obtain ⟨rc₁, hle1, h2⟩ := h₁₂.2.2.1 b rc₀ pb₀ h
    obtain ⟨rc₂, hle2, h3⟩ := h₂₃.2.2.1 b rc₁ pb₀ h2
    exact ⟨rc₂, le_trans hle1 hle2, h3⟩
  · intro b rc₂ pb₀ h
    obtain ⟨rc₁, h2⟩ := h₂₃.2.2.2.1 b rc₂ pb₀ h
    exact h₁₂.2.2.2.1 b rc₁ pb₀ h2
  · intro b bc cc
    exact (h₂₃.2.2.2.2 b bc cc).trans (h₁₂.2.2.2.2 b bc cc)

theorem RcIncFrame.toDecFrame {F : Type} {st st' : PhysState} {cellAddr : Nat → Nat}
    {ram ram' : MutRam F} (h : RcIncFrame st st' cellAddr ram ram') :
    RcDecFrame st st' cellAddr ram ram' :=
  ⟨h.1, h.2.1, fun b bc cc ho => (h.2.2.2.2 b bc cc).mp ho⟩

theorem RcDecFrame.refl {F : Type} (st : PhysState) (cellAddr : Nat → Nat) (ram : MutRam F) :
    RcDecFrame st st cellAddr ram ram :=
  ⟨rfl, RamHeadersOnly.refl _ _ _, fun _ _ _ h => h⟩

theorem RcDecFrame.trans {F : Type} {st₁ st₂ st₃ : PhysState} {cellAddr : Nat → Nat}
    {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RcDecFrame st₁ st₂ cellAddr r₁ r₂) (h₂₃ : RcDecFrame st₂ st₃ cellAddr r₂ r₃) :
    RcDecFrame st₁ st₃ cellAddr r₁ r₃ :=
  ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.1.trans (h₁₂.1 ▸ h₂₃.2.1),
    fun b bc cc ho => h₁₂.2.2 b bc cc (h₂₃.2.2 b bc cc ho)⟩

theorem RcDecFrame.sliceDisjoint {F : Type} {st st' : PhysState} {cellAddr : Nat → Nat}
    {ram ram' : MutRam F} {base cap : Nat}
    (hf : RcDecFrame st st' cellAddr ram ram')
    (hd : SliceDisjoint st cellAddr ram base cap) :
    SliceDisjoint st' cellAddr ram' base cap :=
  sliceDisjoint_of_sub_live hd hf.1 (by rw [hf.2.1.1]) hf.2.2

theorem RcIncFrame.sliceDisjoint {F : Type} {st st' : PhysState} {cellAddr : Nat → Nat}
    {ram ram' : MutRam F} {base cap : Nat}
    (hf : RcIncFrame st st' cellAddr ram ram')
    (hd : SliceDisjoint st cellAddr ram base cap) :
    SliceDisjoint st' cellAddr ram' base cap :=
  hf.toDecFrame.sliceDisjoint hd

theorem RcIncFrame.canonicalCtors {F : Type} {ctors : List IxCC.Lam.CtorInfo}
    {st st' : PhysState} {cellAddr : Nat → Nat} {ram ram' : MutRam F}
    (hf : RcIncFrame st st' cellAddr ram ram')
    (hc : PhysState.canonicalCtors ctors st) : PhysState.canonicalCtors ctors st' := by
  intro a rc pb hcell
  obtain ⟨rc₀, h0⟩ := hf.2.2.2.1 a rc pb hcell
  exact hc a rc₀ pb h0

theorem BodyFreshForRam.of_set_fl {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc scFl : SizeClass} {pb : PhysBody} {mv : MutSourceValue F} {next : Option Nat}
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hf : BodyFreshForRam ctors st cellAddr cellClass ram sc pb mv) :
    BodyFreshForRam ctors (st.setFl (toHeapClass scFl) next) cellAddr cellClass
      (ram.set 0 (encFreeLists cellAddr (st.setFl (toHeapClass scFl) next))) sc pb mv := by
  let st' := st.setFl (toHeapClass scFl) next
  let ram' := ram.set 0 (encFreeLists cellAddr st')
  have hcellsEq : st'.cells = st.cells := PhysState.cells_setFl st (toHeapClass scFl) next
  have hcellGet : ∀ a < st.cells.length, ram'[cellAddr a]? = ram[cellAddr a]? := by
    intro a ha; have hp := (hram.addrPos a ha).1; exact List.getElem?_set_ne (by omega)
  have howns : ∀ a b c,
      CellOwnsSlice st' cellAddr ram' a b c → CellOwnsSlice st cellAddr ram a b c := by
    rintro a b c ⟨rc, pb', rcF, lenF, ha, hc, hka, hrg⟩
    rw [hcellsEq] at ha hc
    rw [hcellGet a ha] at hrg
    exact ⟨rc, pb', rcF, lenF, ha, hc, hka, hrg⟩
  refine ⟨encBody_mono (.refl _ _) hf.1 ?_, ?_⟩
  · intro lenF base cap hEq
    have hd := hf.2 lenF base cap hEq
    exact ⟨by simpa [ram'] using hd.2.1,
      fun j _ => List.getElem?_set_ne (by have := hd.1; omega)⟩
  · intro lenF base cap hEq
    have hd := hf.2 lenF base cap hEq
    exact sliceDisjoint_of_sub_live hd (by rw [hcellsEq]) (by simp) howns

theorem BodyFreshForRam.of_decFrame {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st st' : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {ram ram' : MutRam F} {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (hf : RcDecFrame st st' cellAddr ram ram')
    (hb : BodyFreshForRam ctors st cellAddr cellClass ram sc pb mv) :
    BodyFreshForRam ctors st' cellAddr cellClass ram' sc pb mv := by
  refine ⟨encBody_mono (.refl _ _) hb.1 ?_, ?_⟩
  · intro lenF base cap hEq
    have hd := hb.2 lenF base cap hEq
    exact ⟨by rw [hf.2.1.1]; exact hd.2.1, hf.2.1.slice_eq hd.1 hd.2.2.1⟩
  · intro lenF base cap hEq
    exact hf.sliceDisjoint (hb.2 lenF base cap hEq)

theorem RamHeadersOrSlice.of_headersOnly {F : Type} {n lo hi : Nat} {cellAddr : Nat → Nat}
    {ram ram' : MutRam F} (h : RamHeadersOnly n cellAddr ram ram') :
    RamHeadersOrSlice n cellAddr lo hi ram ram' :=
  ⟨h.1, fun addr h0 hb _ => h.2 addr h0 hb⟩

theorem RamHeadersOrSlice.set_in_range {F : Type} {n lo hi addr0 : Nat} {cellAddr : Nat → Nat}
    {ram : MutRam F} {v : MutSourceValue F} (hlo : lo ≤ addr0) (hhi : addr0 < hi) :
    RamHeadersOrSlice n cellAddr lo hi ram (ram.set addr0 v) := by
  refine ⟨List.length_set, fun addr _ _ hout => ?_⟩
  have hne : addr0 ≠ addr := fun heq => hout ⟨by omega, by omega⟩
  rw [List.getElem?_set_ne hne]

theorem RamHeadersOrSlice.trans_sub {F : Type} {n lo hi lo₂ hi₂ : Nat} {cellAddr : Nat → Nat}
    {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RamHeadersOrSlice n cellAddr lo hi r₁ r₂)
    (h₂₃ : RamHeadersOrSlice n cellAddr lo₂ hi₂ r₂ r₃)
    (hsubL : lo ≤ lo₂) (hsubH : hi₂ ≤ hi) :
    RamHeadersOrSlice n cellAddr lo hi r₁ r₃ := by
  refine ⟨h₂₃.1.trans h₁₂.1, fun addr h0 hb hout => ?_⟩
  have hout₂ : ¬ (lo₂ ≤ addr ∧ addr < hi₂) := fun ⟨h1, h2⟩ => hout ⟨by omega, by omega⟩
  exact (h₂₃.2 addr h0 hb hout₂).trans (h₁₂.2 addr h0 hb hout)

/-- Frame invariant preserved by element-copy-with-increment loops (`rt_arr_copy_inc`,
`rt_list_fill_inc`): like `RcIncFrame`, except RAM may also be written inside `[lo, hi)`. -/
def RcIncSliceFrame {F : Type} (st st' : PhysState) (cellAddr : Nat → Nat) (lo hi : Nat)
    (ram ram' : MutRam F) : Prop :=
  st'.cells.length = st.cells.length ∧
  RamHeadersOrSlice st.cells.length cellAddr lo hi ram ram' ∧
  (∀ (b rc₀ : Nat) (pb₀ : PhysBody), st.cells[b]? = some (PhysCell.live rc₀ pb₀) →
    ∃ rc₁ : Nat, rc₀ ≤ rc₁ ∧ st'.cells[b]? = some (PhysCell.live rc₁ pb₀)) ∧
  (∀ (b rc₁ : Nat) (pb₀ : PhysBody), st'.cells[b]? = some (PhysCell.live rc₁ pb₀) →
    ∃ rc₀ : Nat, st.cells[b]? = some (PhysCell.live rc₀ pb₀)) ∧
  (∀ b bc cc, CellOwnsSlice st' cellAddr ram' b bc cc ↔ CellOwnsSlice st cellAddr ram b bc cc)

theorem RcIncSliceFrame.refl {F : Type} (st : PhysState) (cellAddr : Nat → Nat) (lo hi : Nat)
    (ram : MutRam F) :
    RcIncSliceFrame st st cellAddr lo hi ram ram :=
  ⟨rfl, RamHeadersOrSlice.of_headersOnly (RamHeadersOnly.refl _ _ _),
    fun _ rc₀ _ h => ⟨rc₀, Nat.le_refl _, h⟩,
    fun _ rc₁ _ h => ⟨rc₁, h⟩,
    fun _ _ _ => Iff.rfl⟩

theorem RcIncSliceFrame.of_rcIncFrame {F : Type} {st st' : PhysState} {cellAddr : Nat → Nat}
    {lo hi : Nat} {ram ram' : MutRam F} (h : RcIncFrame st st' cellAddr ram ram') :
    RcIncSliceFrame st st' cellAddr lo hi ram ram' :=
  ⟨h.1, RamHeadersOrSlice.of_headersOnly h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem RcIncSliceFrame.set_fresh_slice {F : Type} {st : PhysState} {cellAddr : Nat → Nat}
    {lo hi base cap idx : Nat} {ram : MutRam F} {val : MutSourceValue F}
    (hdisj : SliceDisjoint st cellAddr ram base cap)
    (hidx : idx < cap) (hlo : lo ≤ base + idx) (hhi : base + idx < hi) :
    RcIncSliceFrame st st cellAddr lo hi ram (ram.set (base + idx) val) := by
  refine ⟨rfl, RamHeadersOrSlice.set_in_range hlo hhi,
    fun _ rc₀ _ h => ⟨rc₀, Nat.le_refl _, h⟩,
    fun _ rc₁ _ h => ⟨rc₁, h⟩, ?_⟩
  intro b bc cc
  have hcellGet : ∀ i < st.cells.length,
      (ram.set (base + idx) val)[cellAddr i]? = ram[cellAddr i]? := by
    intro i hi'
    have hno := hdisj.2.2.1 i hi'
    rw [List.getElem?_set_ne (fun heq => hno ⟨by omega, by omega⟩)]
  constructor <;> rintro ⟨rc, pb, rcF, lenF, hb, hc, hka, hrg⟩
  · rw [hcellGet b hb] at hrg; exact ⟨rc, pb, rcF, lenF, hb, hc, hka, hrg⟩
  · exact ⟨rc, pb, rcF, lenF, hb, hc, hka, (hcellGet b hb).trans hrg⟩

theorem RcIncSliceFrame.trans_sub {F : Type} {st₁ st₂ st₃ : PhysState} {cellAddr : Nat → Nat}
    {lo hi lo₂ hi₂ : Nat} {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RcIncSliceFrame st₁ st₂ cellAddr lo hi r₁ r₂)
    (h₂₃ : RcIncSliceFrame st₂ st₃ cellAddr lo₂ hi₂ r₂ r₃)
    (hsubL : lo ≤ lo₂) (hsubH : hi₂ ≤ hi) :
    RcIncSliceFrame st₁ st₃ cellAddr lo hi r₁ r₃ := by
  refine ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.1.trans_sub (h₁₂.1 ▸ h₂₃.2.1) hsubL hsubH, ?_, ?_, ?_⟩
  · intro b rc₀ pb₀ h
    obtain ⟨rc₁, hle1, h2⟩ := h₁₂.2.2.1 b rc₀ pb₀ h
    obtain ⟨rc₂, hle2, h3⟩ := h₂₃.2.2.1 b rc₁ pb₀ h2
    exact ⟨rc₂, le_trans hle1 hle2, h3⟩
  · intro b rc₂ pb₀ h
    obtain ⟨rc₁, h2⟩ := h₂₃.2.2.2.1 b rc₂ pb₀ h
    exact h₁₂.2.2.2.1 b rc₁ pb₀ h2
  · intro b bc cc
    exact (h₂₃.2.2.2.2 b bc cc).trans (h₁₂.2.2.2.2 b bc cc)

theorem RcIncSliceFrame.sliceDisjoint {F : Type} {st st' : PhysState} {cellAddr : Nat → Nat}
    {lo hi base cap : Nat} {ram ram' : MutRam F}
    (hf : RcIncSliceFrame st st' cellAddr lo hi ram ram')
    (hd : SliceDisjoint st cellAddr ram base cap) :
    SliceDisjoint st' cellAddr ram' base cap :=
  sliceDisjoint_of_sub_live hd hf.1 (by rw [hf.2.1.1])
    (fun b bc cc ho => (hf.2.2.2.2 b bc cc).mp ho)

theorem RcIncSliceFrame.canonicalCtors {F : Type} {ctors : List IxCC.Lam.CtorInfo}
    {st st' : PhysState} {cellAddr : Nat → Nat} {lo hi : Nat} {ram ram' : MutRam F}
    (hf : RcIncSliceFrame st st' cellAddr lo hi ram ram')
    (hc : PhysState.canonicalCtors ctors st) : PhysState.canonicalCtors ctors st' := by
  intro a rc pb hcell
  obtain ⟨rc₀, h0⟩ := hf.2.2.2.1 a rc pb hcell
  exact hc a rc₀ pb h0

/-- Any RAM transformation that writes only inside a fresh (`SliceDisjoint`) slice preserves
`RamRel` and `SliceDisjoint`. -/
theorem ramRel_of_slice_write_only {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram ram' : MutRam F}
    {dstBase dstCap : Nat}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hdisj : SliceDisjoint st cellAddr ram dstBase dstCap)
    (hlen : ram'.length = ram.length)
    (hframe : ∀ addr, ¬ (dstBase ≤ addr ∧ addr < dstBase + dstCap) → ram'[addr]? = ram[addr]?) :
    RamRel ctors st cellAddr cellClass ram' ∧ SliceDisjoint st cellAddr ram' dstBase dstCap := by
  have hcellGet : ∀ a < st.cells.length, ram'[cellAddr a]? = ram[cellAddr a]? :=
    fun a ha => hframe (cellAddr a) (hdisj.2.2.1 a ha)
  have howns : ∀ a b c,
      CellOwnsSlice st cellAddr ram' a b c ↔ CellOwnsSlice st cellAddr ram a b c := by
    intro a b c
    constructor <;> rintro ⟨rc, pb, rcF, lenF, ha, hc, hka, hrg⟩
    · rw [hcellGet a ha] at hrg; exact ⟨rc, pb, rcF, lenF, ha, hc, hka, hrg⟩
    · exact ⟨rc, pb, rcF, lenF, ha, hc, hka, (hcellGet a ha).trans hrg⟩
  have hram' : RamRel ctors st cellAddr cellClass ram' :=
    { ramPos := by rw [hlen]; exact h.ramPos
      flAt0 := by rw [hframe 0 (by have := hdisj.1; omega)]; exact h.flAt0
      flLive := h.flLive
      addrPos := fun a ha => ⟨(h.addrPos a ha).1, by rw [hlen]; exact (h.addrPos a ha).2⟩
      addrOut := h.addrOut
      addrInj := h.addrInj
      cellEnc := fun a ha => by
        obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha
        refine ⟨mv, (hcellGet a ha).trans hmv, encCell_mono (.refl _ _) henc ?_⟩
        intro rcF lenF b' c' hEq
        subst hEq
        have ho := ramRel_cellOwnsSlice_of_arr h ha hmv
        obtain ⟨_, hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
        have hdisjPair := hdisj.2.2.2 a b' c' ho
        refine ⟨by rw [hlen]; exact hEnd, fun j hj => ?_⟩
        exact hframe (b' + j) (by omega)
      sliceNoCell := fun a b c ho => h.sliceNoCell a b c ((howns a b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  refine ⟨hram', hdisj.1, by rw [hlen]; exact hdisj.2.1, hdisj.2.2.1, ?_⟩
  intro a' b' c' ho'
  exact hdisj.2.2.2 a' b' c' ((howns a' b' c').mp ho')

private theorem sliceDisjoint_set_cell_same_body {F : Type} [NatCast F]
    {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {sc : SizeClass} {a rc : Nat} {pb : PhysBody} {rcF : F} {mvBody : MutSourceValue F}
    {base cap : Nat}
    (hram : RamRel ctors st cellAddr cellClass ram) (ha : a < st.cells.length)
    (hget : ram[cellAddr a]? = some (.construct (cellEnumNameOf sc) "Live" [.field rcF, mvBody]))
    (hdisj : SliceDisjoint st cellAddr ram base cap) :
    SliceDisjoint { st with cells := st.cells.set a (.live rc pb) } cellAddr
      (ram.set (cellAddr a) (.construct (cellEnumNameOf sc) "Live" [.field (rc : F), mvBody]))
      base cap := by
  refine sliceDisjoint_of_sub_live hdisj (by simp) (by simp) ?_
  rintro b bc cc ⟨rc', pb', rcF', lenF, hb, hst', hka, hrg'⟩
  simp only [List.length_set] at hb
  by_cases hba : b = a
  · subst hba
    rw [List.getElem?_set_self (hram.addrPos b ha).2, Option.some.injEq,
      MutValue.construct.injEq] at hrg'
    obtain ⟨hEn, _, hArgsEq⟩ := hrg'
    have hsc : sc = .small := cellEnumNameOf_inj hEn
    subst hsc
    simp only [List.cons.injEq] at hArgsEq
    obtain ⟨_, hBodyEq, _⟩ := hArgsEq
    rw [hBodyEq] at hget
    exact ramRel_cellOwnsSlice_of_arr hram ha hget
  · rw [List.getElem?_set_ne (Ne.symm hba)] at hst'
    have haddrNe : cellAddr a ≠ cellAddr b := fun heq => hba (hram.addrInj a b ha hb heq).symm
    rw [List.getElem?_set_ne haddrNe] at hrg'
    exact ⟨rc', pb', rcF', lenF, hb, hst', hka, hrg'⟩

end RuntimeFrames
section RuntimeCoreAndLoops

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Definitional Unfolding Helpers for Private Builders in `Runtime.lean` -/

private def flSlotVarS : SizeClass → String
  | .small => "fs"
  | .medium => "fm"
  | .large => "fl_"

private def flTupleWithS (sc : SizeClass) (newHead : MutExpr Nat) : MutExpr Nat :=
  match sc with
  | .small => .tuple [newHead, varE "fm", varE "fl_"]
  | .medium => .tuple [varE "fs", newHead, varE "fl_"]
  | .large => .tuple [varE "fs", varE "fm", newHead]

private def rcIncArmE (sc : SizeClass) : MutExpr Nat :=
  .matchValue (.read (varE "p")) [
    (pCellLiveOf sc (.bind "rc") (.bind "body"),
      .matchValue (varE "rc") [
        (.literal 0, seqE (trapAssert "rc_inc: zero rc") unitE),
        (.wildcard,
          letE "rc1" (.call "p_add31" [varE "rc", varE "n"]) <|
          .write (varE "p") (cellLiveOfE sc (varE "rc1") (varE "body")))
      ]),
    (pCellFreeOf sc .wildcard, seqE (trapAssert "rc_inc: freed cell") unitE)
  ]

private def ensureUniqueCloneContE (sc : SizeClass) : MutExpr Nat :=
  .matchValue (.read (varE "p")) [
    (pCellLiveOf sc (.bind "rc1") (.bind "body1"),
      .matchValue (varE "rc1") [
        (.literal 0, trapValE "ensure_unique: zero rc1"),
        (.literal 1, trapValE "ensure_unique: rc1 dropped to 1"),
        (.wildcard,
          seqE (.write (varE "p")
            (cellLiveOfE sc (subE (varE "rc1") (litE 1)) (varE "body1"))) <|
          valPtrOfE sc (.call (rtAllocCellNameOf sc) [varE flParamName, varE "body1"]))
      ]),
    (pCellFreeOf sc .wildcard, trapValE "ensure_unique: freed cell after inc")
  ]

private theorem fn_free_push_of_def (sc : SizeClass) :
    fn_free_push_of sc =
      { name := rtFreePushNameOf sc
        params := [(flParamName, mutFreeListsTy), ("p", mutCellTyOf sc)]
        result := unitTy
        isMutable := true
        body :=
          .letValue (.tuple [.bind "fs", .bind "fm", .bind "fl_"]) (.read (varE flParamName)) <|
          seqE (.write (varE "p") (cellFreeOfE sc (varE (flSlotVarS sc)))) <|
          .write (varE flParamName) (flTupleWithS sc (optSomeOfE sc (varE "p"))) } := by
  cases sc <;> rfl

private theorem fn_alloc_cell_of_def (sc : SizeClass) :
    fn_alloc_cell_of sc =
      { name := rtAllocCellNameOf sc
        params := [(flParamName, mutFreeListsTy), ("body", objBodyTyOf sc)]
        result := mutCellTyOf sc
        isMutable := true
        body :=
          .letValue (.tuple [.bind "fs", .bind "fm", .bind "fl_"]) (.read (varE flParamName)) <|
          .matchValue (varE (flSlotVarS sc)) [
            (pOptSomeOf sc (.bind "p"),
              .matchValue (.read (varE "p")) [
                (pCellFreeOf sc (.bind "next"),
                  seqE (.write (varE flParamName) (flTupleWithS sc (varE "next"))) <|
                  seqE (.write (varE "p") (cellLiveOfE sc (litE 1) (varE "body"))) <|
                  varE "p"),
                (pCellLiveOf sc .wildcard .wildcard,
                  .alloc (cellLiveOfE sc (litE 1) (varE "body")))
              ]),
            (pOptNoneOf sc,
              .alloc (cellLiveOfE sc (litE 1) (varE "body")))
          ] } := by
  cases sc <;> rfl

private theorem fn_rc_inc_def :
    fn_rc_inc =
      { name := rtRcIncName
        params := [("v", valTy), ("n", .field)]
        result := unitTy
        isMutable := true
        body :=
          .matchValue (varE "v") [
            (pValPS (.bind "p"), rcIncArmE .small),
            (pValPM (.bind "p"), rcIncArmE .medium),
            (pValPL (.bind "p"), rcIncArmE .large),
            (.wildcard, unitE)
          ] } := rfl

private theorem fn_ensure_unique_s_def :
    fn_ensure_unique_s =
      { name := rtEnsureUniqueSName
        params := [(flParamName, mutFreeListsTy), ("p", mutCellSTy)]
        result := valTy
        isMutable := true
        body :=
          .matchValue (.read (varE "p")) [
            (pCellLiveOf .small (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, trapValE "ensure_unique: zero rc"),
                (.literal 1, valPSE (varE "p")),
                (.wildcard,
                  .matchValue (varE "body") [
                    (pBodyArr (.bind "_len") (.bind "_data"),
                      letE "_new_data" (.allocSlice valEE (varE "_len")) <|
                      seqE (.call rtArrCopyIncName
                        [varE "_data", varE "_new_data", litE 0, varE "_len", litE 0]) <|
                      .matchValue (.read (varE "p")) [
                        (pCellLiveOf .small (.bind "rc1") .wildcard,
                          .matchValue (varE "rc1") [
                            (.literal 0, trapValE "ensure_unique: zero rc1"),
                            (.literal 1, trapValE "ensure_unique: rc1 dropped to 1"),
                            (.wildcard,
                              seqE (.write (varE "p")
                                (cellLiveOfE .small (subE (varE "rc1") (litE 1))
                                  (bodyArrE (varE "_len") (varE "_data")))) <|
                              valPSE (.call rtAllocCellSName
                                [varE flParamName, bodyArrE (varE "_len") (varE "_new_data")]))
                          ]),
                        (pCellFreeOf .small .wildcard,
                          trapValE "ensure_unique: freed cell after inc")
                      ]),
                    (.wildcard,
                      seqE (incBodyFieldsOfExpr .small [] "body")
                        (ensureUniqueCloneContE .small))
                  ])
              ]),
            (pCellFreeOf .small .wildcard, trapValE "ensure_unique: freed cell")
          ] } := rfl

private def fn_ensure_unique_nonArr_spec_def (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo) :
    MutFunction Nat :=
  { name := rtEnsureUniqueNameOf sc
    params := [(flParamName, mutFreeListsTy), ("p", mutCellTyOf sc)]
    result := valTy
    isMutable := true
    body :=
      .matchValue (.read (varE "p")) [
        (pCellLiveOf sc (.bind "rc") (.bind "body"),
          .matchValue (varE "rc") [
            (.literal 0, trapValE "ensure_unique: zero rc"),
            (.literal 1, valPtrOfE sc (varE "p")),
            (.wildcard,
              seqE (incBodyFieldsOfExpr sc ctors "body") (ensureUniqueCloneContE sc))
          ]),
        (pCellFreeOf sc .wildcard, trapValE "ensure_unique: freed cell")
      ] }

private theorem fn_ensure_unique_m_def :
    fn_ensure_unique_m = fn_ensure_unique_nonArr_spec_def .medium [] := rfl

private theorem fn_ensure_unique_l_def (ctors : List IxCC.Lam.CtorInfo) :
    fn_ensure_unique_l ctors = fn_ensure_unique_nonArr_spec_def .large ctors := rfl

private theorem evalExpr_flTupleWithS
    {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {sc : SizeClass} {e : MutExpr Nat}
    {st : PhysState} {cellAddr : Nat → Nat} {next : Option Nat}
    {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals ((flTupleWithS sc e).map (Nat.cast : Nat → F)) s res s')
    (hfs : locals.find? (·.1 == "fs") = some ("fs", encOptCellOf .small cellAddr st.flS))
    (hfm : locals.find? (·.1 == "fm") = some ("fm", encOptCellOf .medium cellAddr st.flM))
    (hfl_ : locals.find? (·.1 == "fl_") = some ("fl_", encOptCellOf .large cellAddr st.flL))
    (heEval : ∀ u mid, EvalExpr prog locals (e.map Nat.cast) s u mid →
      u = encOptCellOf sc cellAddr next ∧ mid = s) :
    res = encFreeLists cellAddr (st.setFl (toHeapClass sc) next) ∧ s' = s := by
  cases sc with
  | small =>
    simp only [flTupleWithS, varE, MutExpr.map, List.map_cons, List.map_nil] at hev
    obtain ⟨v1, v2, v3, mid1, mid2, h1, h2, h3, rfl⟩ := evalExpr_tuple3_inv hev
    obtain ⟨rfl, rfl⟩ := heEval v1 mid1 h1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 hfm
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h3 hfl_
    exact ⟨rfl, rfl⟩
  | medium =>
    simp only [flTupleWithS, varE, MutExpr.map, List.map_cons, List.map_nil] at hev
    obtain ⟨v1, v2, v3, mid1, mid2, h1, h2, h3, rfl⟩ := evalExpr_tuple3_inv hev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 hfs
    obtain ⟨rfl, rfl⟩ := heEval v2 mid2 h2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h3 hfl_
    exact ⟨rfl, rfl⟩
  | large =>
    simp only [flTupleWithS, varE, MutExpr.map, List.map_cons, List.map_nil] at hev
    obtain ⟨v1, v2, v3, mid1, mid2, h1, h2, h3, rfl⟩ := evalExpr_tuple3_inv hev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 hfs
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 hfm
    obtain ⟨rfl, rfl⟩ := heEval v3 s' h3
    exact ⟨rfl, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem lookup_flSlotVarS
    {st : PhysState} {cellAddr : Nat → Nat} {rest : MutEnvironment F Nat} (sc : SizeClass) :
    ([("fs", (encOptCellOf .small cellAddr st.flS : MutSourceValue F)),
      ("fm", encOptCellOf .medium cellAddr st.flM),
      ("fl_", encOptCellOf .large cellAddr st.flL)] ++ rest).find? (·.1 == flSlotVarS sc) =
    some (flSlotVarS sc, encOptCellOf sc cellAddr (st.flOf (toHeapClass sc))) := by
  cases sc <;> rfl

/-- 1. Backward spec for `rt_free_push_<sc>(fl, p)` (`sc ∈ {small, medium, large}`):
pushes cell `a` onto the head of size class `sc`'s intrusive free list, proving
`a < st.cells.length` and `cellClass a = sc`. -/
theorem rt_free_push_of_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog (rtFreePushNameOf sc) [flPtr, cellPtrOf sc cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧ a < st.cells.length ∧ cellClass a = sc ∧
      RcDecFrame st (st.freePush a (toHeapClass sc)) cellAddr ram ram' ∧
      RamRel ctors (st.freePush a (toHeapClass sc)) cellAddr cellClass ram' := by
  have hbody := evalFn_fn_inv (rt.hasFreePushOf sc) hev
  rw [fn_free_push_of_def] at hbody
  simp only [MutFunction.map, MutExpr.map, MutPattern.map, seqE, varE, cellFreeOfE,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vsFl, bsFl, mid0, hreadFl, hpatFl, hrest1⟩ := evalExpr_letTuple_inv hbody
  obtain ⟨pFl, hpFl, hreadOk⟩ := evalExpr_read_inv hreadFl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpFl rfl
  obtain ⟨_, _, hpEq, hgetFl, _⟩ := readRam_ok hreadOk
  simp only [flPtr, MutValue.mutPtr.injEq] at hpEq
  obtain ⟨rfl, rfl⟩ := hpEq
  rw [ramRel_get_fl hram, Option.some.injEq, encFreeLists, MutValue.tuple.injEq] at hgetFl
  subst vsFl
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpatFl
  subst bsFl
  obtain ⟨_, mid1, hwriteP, hwriteFl⟩ := evalExpr_seq_inv hrest1
  obtain ⟨pCell, vFree, _, _, ram1, hpCell, hvFree, hwP, _, hmid1⟩ := evalExpr_write_inv hwriteP
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
  obtain ⟨vHead', hvHead', rfl⟩ := evalExpr_construct1_inv hvFree
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHead' (lookup_flSlotVarS sc)
  obtain ⟨_, _, existing, hpCellEq, hgetCell, hexTy, _, rfl⟩ := writeRam_ok hwP
  simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpCellEq
  obtain ⟨rfl, rfl⟩ := hpCellEq
  obtain ⟨haLt, hClassA⟩ := ramRel_addr_lt_of_cell_type hram hgetCell hexTy
  have hceFree : EncCell ctors cellAddr cellClass ram (cellClass a)
      (.free (toHeapClass sc) (st.flOf (toHeapClass sc)))
      (.construct (cellEnumNameOf sc) "Free"
        [encOptCellOf sc cellAddr (st.flOf (toHeapClass sc))]) := by
    rw [hClassA]; exact .free (hram.flLive sc)
  have hram1 : RamRel ctors
      { st with cells := st.cells.set a (.free (toHeapClass sc) (st.flOf (toHeapClass sc))) }
      cellAddr cellClass
      (ram.set (cellAddr a)
        (.construct (cellEnumNameOf sc) "Free"
          [encOptCellOf sc cellAddr (st.flOf (toHeapClass sc))])) :=
    ramRel_set_cell_nonArr hram haLt hceFree (by
      intro _ _ _ _ h; simp at h)
  rw [hmid1] at hwriteFl
  obtain ⟨pFl2, vTuple, _, _, ram2, hpFl2, hvTuple, hwFl, rfl, hfin⟩ := evalExpr_write_inv hwriteFl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpFl2 rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_flTupleWithS (st := st) (cellAddr := cellAddr) (next := some a)
    hvTuple rfl rfl rfl (fun u mid hE => by
      simp only [optSomeOfE, MutExpr.map, List.map_cons, List.map_nil] at hE
      obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hE
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
      exact ⟨rfl, rfl⟩)
  obtain ⟨_, _, _, hpFl2Eq, _, _, _, rfl⟩ := writeRam_ok hwFl
  simp only [flPtr, MutValue.mutPtr.injEq] at hpFl2Eq
  obtain ⟨rfl, rfl⟩ := hpFl2Eq
  cases hfin
  have haLive : OptAddrLiveOf cellAddr cellClass sc (some a) := by
    intro a' ha'; cases ha'; exact ⟨(hram.addrPos a haLt).1, hClassA⟩
  have hram2 := ramRel_set_fl hram1 sc haLive
  have hstEq : ({ st with cells := st.cells.set a (.free (toHeapClass sc) (st.flOf (toHeapClass sc))) } :
      PhysState).setFl (toHeapClass sc) (some a) = st.freePush a (toHeapClass sc) := by
    cases sc <;> rfl
  have hflEncEq :
      encFreeLists (F := F) cellAddr
        ({ st with cells := st.cells.set a (.free (toHeapClass sc) (st.flOf (toHeapClass sc))) }.setFl
          (toHeapClass sc) (some a)) =
      encFreeLists cellAddr (st.setFl (toHeapClass sc) (some a)) := by
    cases sc <;> rfl
  rw [hflEncEq, hstEq] at hram2
  have hho : RamHeadersOnly st.cells.length cellAddr ram
      ((ram.set (cellAddr a)
        (.construct (cellEnumNameOf sc) "Free"
          [encOptCellOf sc cellAddr (st.flOf (toHeapClass sc))])).set 0
        (encFreeLists cellAddr (st.setFl (toHeapClass sc) (some a)))) :=
    (RamHeadersOnly.set_cell cellAddr ram _ haLt).trans (RamHeadersOnly.set_zero _ _ _ _)
  have hsub : ∀ x b c, CellOwnsSlice (st.freePush a (toHeapClass sc)) cellAddr
      ((ram.set (cellAddr a)
        (.construct (cellEnumNameOf sc) "Free"
          [encOptCellOf sc cellAddr (st.flOf (toHeapClass sc))])).set 0
        (encFreeLists cellAddr (st.setFl (toHeapClass sc) (some a)))) x b c →
      CellOwnsSlice st cellAddr ram x b c := by
    rintro x b c ⟨rc, pb, rcF, lenF, hx, hst', hka, hrg'⟩
    simp only [PhysState.cells_freePush, List.length_set] at hx
    by_cases hxa : x = a
    · subst hxa
      simp only [PhysState.cells_freePush, List.getElem?_set_self haLt, Option.some.injEq] at hst'
      cases hst'
    · simp only [PhysState.cells_freePush, List.getElem?_set_ne (Ne.symm hxa)] at hst'
      have hposX := (hram.addrPos x hx).1
      have haddrNe : cellAddr a ≠ cellAddr x := fun heq => hxa (hram.addrInj a x haLt hx heq).symm
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne haddrNe] at hrg'
      exact ⟨rc, pb, rcF, lenF, hx, hst', hka, hrg'⟩
  exact ⟨rfl, rfl, haLt, hClassA, ⟨by simp [PhysState.cells_freePush], hho, hsub⟩, hram2⟩

theorem rt_free_push_s_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtFreePushSName [flPtr, cellPtrOf .small cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧ a < st.cells.length ∧ cellClass a = .small ∧
      RcDecFrame st (st.freePush a .small) cellAddr ram ram' ∧
      RamRel ctors (st.freePush a .small) cellAddr cellClass ram' :=
  rt_free_push_of_spec rt .small hev hram

theorem rt_free_push_m_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtFreePushMName [flPtr, cellPtrOf .medium cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧ a < st.cells.length ∧ cellClass a = .medium ∧
      RcDecFrame st (st.freePush a .medium) cellAddr ram ram' ∧
      RamRel ctors (st.freePush a .medium) cellAddr cellClass ram' :=
  rt_free_push_of_spec rt .medium hev hram

theorem rt_free_push_l_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtFreePushLName [flPtr, cellPtrOf .large cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧ a < st.cells.length ∧ cellClass a = .large ∧
      RcDecFrame st (st.freePush a .large) cellAddr ram ram' ∧
      RamRel ctors (st.freePush a .large) cellAddr cellClass ram' :=
  rt_free_push_of_spec rt .large hev hram

/-- Shared helper for the fresh-allocation (append) branch of `rt_alloc_cell_<sc>`. -/
private theorem rt_alloc_cell_append_branch
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    {locals : MutEnvironment F Nat} {sc : SizeClass}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pb : PhysBody} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (halloc : EvalExpr prog locals
      (.alloc (.construct (cellEnumNameOf sc) "Live" [.literal ((1 : Nat) : F), .var "body"]))
      (heap, ram) res (heap', ram'))
    (hbodyLu : locals.find? (·.1 == "body") = some ("body", mv))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hfresh : BodyFreshForRam ctors st cellAddr cellClass ram sc pb mv) :
    heap' = heap ∧
      ∃ cellAddr' cellClass',
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        0 < cellAddr' st.cells.length ∧
        cellClass' st.cells.length = sc ∧
        res = cellPtrOf sc cellAddr' st.cells.length ∧
        EncVal ctors cellAddr' cellClass' (.ptr st.cells.length)
          (.construct valEnumName (valPtrCtorOf sc) [res]) ∧
        RamPreservesOutsideHeaders st.cells.length cellAddr ram ram' ∧
        (∀ i < (st.cells ++ [PhysCell.live 1 pb]).length,
          (i < st.cells.length ∧ cellAddr' i = cellAddr i ∧ cellClass' i = cellClass i) ∨
          (cellAddr' i = ram.length ∧ cellClass' i = sc)) ∧
        RamRel ctors { st with cells := st.cells ++ [.live 1 pb] } cellAddr' cellClass' ram' := by
  obtain ⟨vCell, hMid, rMid, hvCell, rfl, hfin⟩ := evalExpr_alloc_inv halloc
  obtain ⟨v1, vBody, _, hv1, hvBody, rfl⟩ := evalExpr_construct2_inv hvCell
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
  obtain ⟨hvBodyEq, hstMid⟩ := evalExpr_var_eq hvBody hbodyLu
  subst vBody; cases hstMid; cases hfin
  obtain ⟨hext, hnewPos, hnewClass, hpres, hram'⟩ :=
    ramRel_append_cell_fresh hram (Nat.le_refl 1) (by unfold rcLimit; omega) hfresh
  set cellAddr' := Function.update cellAddr st.cells.length ram.length
  set cellClass' := Function.update cellClass st.cells.length sc
  have htyCell : (MutValue.construct (cellEnumNameOf sc) "Live"
      [.field ((1 : Nat) : F), mv] : MutSourceValue F).type = cellTyOf sc := by
    cases sc <;> simp [MutValue.type, cellTyOf, cellEnumNameOf, cellSTy, cellMTy, cellLTy]
  have hresEq : (MutValue.mutPtr
      (MutValue.construct (cellEnumNameOf sc) "Live" [.field ((1 : Nat) : F), mv]).type
      ram.length : MutSourceValue F) = cellPtrOf sc cellAddr' st.cells.length := by
    rw [htyCell]; simp [cellPtrOf, cellAddr']
  have hencPtr : EncVal (F := F) ctors cellAddr' cellClass' (.ptr st.cells.length)
      (.construct valEnumName (valPtrCtorOf sc) [cellPtrOf sc cellAddr' st.cells.length]) := by
    simpa [hnewClass] using EncVal.ptr (F := F) (ctors := ctors) (cellClass := cellClass') hnewPos
  refine ⟨rfl, cellAddr', cellClass', hext, hnewPos, hnewClass, hresEq, hresEq ▸ hencPtr,
    hpres, ?_, hram'⟩
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < st.cells.length
  · exact Or.inl ⟨hlt, Function.update_of_ne (Nat.ne_of_lt hlt) _ _,
      Function.update_of_ne (Nat.ne_of_lt hlt) _ _⟩
  · have heq : i = st.cells.length := by omega
    subst heq; exact Or.inr ⟨Function.update_self .., Function.update_self ..⟩

/-- 2. Backward spec for `rt_alloc_cell_<sc>(fl, body)` (`sc ∈ {small, medium, large}`):
pops size class `sc`'s intrusive free list when its head cell is `.free (toHeapClass sc) next`,
otherwise appends a fresh cell. Returns `cellPtrOf sc cellAddr' a : &mut Cell<sc>`.
Works uniformly for shell, arity-bucketed constructor, and fresh disjoint array bodies. -/
theorem rt_alloc_cell_of_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pb : PhysBody} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog (rtAllocCellNameOf sc) [flPtr, mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hfresh : BodyFreshForRam ctors st cellAddr cellClass ram sc pb mv) :
    let (a, st') := st.allocCell pb
    heap' = heap ∧
      ∃ cellAddr' cellClass',
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        0 < cellAddr' a ∧
        cellClass' a = sc ∧
        res = cellPtrOf sc cellAddr' a ∧
        EncVal ctors cellAddr' cellClass' (.ptr a)
          (.construct valEnumName (valPtrCtorOf sc) [res]) ∧
        RamPreservesOutsideHeaders st.cells.length cellAddr ram ram' ∧
        (∀ i < st'.cells.length,
          (i < st.cells.length ∧ cellAddr' i = cellAddr i ∧ cellClass' i = cellClass i) ∨
          (cellAddr' i = ram.length ∧ cellClass' i = sc)) ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hscBody : HeapModel.sizeClassOfBody pb = toHeapClass sc := encBody_sizeClass hfresh.1
  have hfnBody := evalFn_fn_inv (rt.hasAllocCellOf sc) hev
  rw [fn_alloc_cell_of_def] at hfnBody
  simp only [MutFunction.map, MutExpr.map, MutPattern.map, seqE, varE, litE,
    cellLiveOfE, pOptSomeOf, pOptNoneOf, pCellFreeOf, pCellLiveOf,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  obtain ⟨vsFl, bsFl, mid0, hreadFl, hpatFl, hmatchFl⟩ := evalExpr_letTuple_inv hfnBody
  obtain ⟨pFl, hpFl, hreadFlOk⟩ := evalExpr_read_inv hreadFl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpFl rfl
  obtain ⟨_, _, hpEq, hgetFl, _⟩ := readRam_ok hreadFlOk
  simp only [flPtr, MutValue.mutPtr.injEq] at hpEq
  obtain ⟨rfl, rfl⟩ := hpEq
  rw [ramRel_get_fl hram, Option.some.injEq, encFreeLists, MutValue.tuple.injEq] at hgetFl
  subst vsFl
  simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
    List.cons_append, List.nil_append, Option.some.injEq] at hpatFl
  subst bsFl
  cases hmatchFl with
  | matchValue hscrutFl hselFl hbrFl =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutFl (lookup_flSlotVarS sc)
    cases hhead : st.flOf (toHeapClass sc) with
    | none =>
      simp only [hhead, encOptCellOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
        and_self, ↓reduceIte] at hselFl
      obtain ⟨rfl, rfl⟩ := hselFl
      have hallocEq : st.allocCell pb =
          (st.cells.length, { st with cells := st.cells ++ [.live 1 pb] }) := by
        simp [PhysState.allocCell, hscBody, hhead]
      rw [hallocEq]
      exact rt_alloc_cell_append_branch hbrFl rfl hram hfresh
    | some a =>
      simp only [hhead, encOptCellOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
        and_self, ↓reduceIte, bind, Option.bind, pure, List.append_nil] at hselFl
      obtain ⟨rfl, rfl⟩ := hselFl
      cases hbrFl with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadPOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpCellEq, hgetCell, htyCell⟩ := readRam_ok hreadPOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpCellEq
        obtain ⟨rfl, rfl⟩ := hpCellEq
        obtain ⟨pc, hstCell, haLt, hClassA, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
        cases hpcEnc with
        | @free next hNext =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
            bind, Option.bind, pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          obtain ⟨_, mid1, hwFl, hrest1⟩ := evalExpr_seq_inv hbrP
          obtain ⟨pFl2, vTuple, _, _, ram1, hpFl2, hvTuple, hwFlOk, _, hmid1⟩ :=
            evalExpr_write_inv hwFl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpFl2 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_flTupleWithS (st := st) (cellAddr := cellAddr) (next := next)
            hvTuple rfl rfl rfl (fun u mid hE => by
              simp only [MutExpr.map] at hE
              exact evalExpr_var_eq hE rfl)
          obtain ⟨_, _, _, hpFl2Eq, _, _, _, rfl⟩ := writeRam_ok hwFlOk
          simp only [flPtr, MutValue.mutPtr.injEq] at hpFl2Eq
          obtain ⟨rfl, rfl⟩ := hpFl2Eq
          have hram1 := ramRel_set_fl hram sc hNext
          have hfresh1 := BodyFreshForRam.of_set_fl (scFl := sc) (next := next) hram hfresh
          rw [hmid1] at hrest1
          obtain ⟨_, mid2, hwP, hret⟩ := evalExpr_seq_inv hrest1
          obtain ⟨pCell2, vLive, _, _, ram2, hpCell2, hvLive, hwPOk, _, hmid2⟩ :=
            evalExpr_write_inv hwP
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell2 rfl
          obtain ⟨v1, vBody, _, hv1, hvBody, rfl⟩ := evalExpr_construct2_inv hvLive
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
          obtain ⟨hvBodyEq, rfl⟩ := evalExpr_var_eq hvBody rfl
          subst vBody
          obtain ⟨_, _, _, hpCell2Eq, _, _, _, rfl⟩ := writeRam_ok hwPOk
          simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpCell2Eq
          obtain ⟨rfl, rfl⟩ := hpCell2Eq
          have haLt1 : a < (st.setFl (toHeapClass sc) next).cells.length := by
            rw [PhysState.cells_setFl]; exact haLt
          have hram2 := ramRel_set_cell_fresh hram1 haLt1 hClassA (Nat.le_refl 1)
            (by unfold rcLimit; omega) hfresh1
          rw [hmid2] at hret
          obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hret rfl
          cases hfin
          have hallocEq : st.allocCell pb =
              (a, { st.setFl (toHeapClass sc) next with cells := st.cells.set a (.live 1 pb) }) := by
            simp [PhysState.allocCell, hscBody, hhead, hstCell]
          rw [hallocEq]
          have hposA : 0 < cellAddr a := (hram.addrPos a haLt).1
          have hho : RamHeadersOnly st.cells.length cellAddr ram
              ((ram.set 0 (encFreeLists cellAddr (st.setFl (toHeapClass sc) next))).set (cellAddr a)
                (.construct (cellEnumNameOf sc) "Live" [.field ((1 : Nat) : F), mv])) :=
            (RamHeadersOnly.set_zero _ _ _ _).trans (RamHeadersOnly.set_cell cellAddr _ _ haLt)
          have hencPtr : EncVal (F := F) ctors cellAddr cellClass (.ptr a)
              (.construct valEnumName (valPtrCtorOf sc) [cellPtrOf sc cellAddr a]) := by
            simpa [hClassA] using EncVal.ptr (F := F) (ctors := ctors) (cellClass := cellClass) hposA
          have hst2Eq :
              ({ st.setFl (toHeapClass sc) next with
                  cells := (st.setFl (toHeapClass sc) next).cells.set a (.live 1 pb) } : PhysState) =
              { st.setFl (toHeapClass sc) next with cells := st.cells.set a (.live 1 pb) } := by
            rw [PhysState.cells_setFl]
          rw [hst2Eq] at hram2
          refine ⟨rfl, cellAddr, cellClass, .refl _ _, hposA, hClassA, rfl, hencPtr,
            hho.toPreserves, ?_, hram2⟩
          intro i hi; simp only [List.length_set] at hi; exact Or.inl ⟨hi, rfl, rfl⟩
        | live _ _ _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
            bind, Option.bind, pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          have hallocEq : st.allocCell pb =
              (st.cells.length, { st with cells := st.cells ++ [.live 1 pb] }) := by
            simp [PhysState.allocCell, hscBody, hhead, hstCell]
          rw [hallocEq]
          exact rt_alloc_cell_append_branch hbrP rfl hram hfresh

theorem rt_alloc_cell_s_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pb : PhysBody} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtAllocCellSName [flPtr, mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hfresh : BodyFreshForRam ctors st cellAddr cellClass ram .small pb mv) :
    let (a, st') := st.allocCell pb
    heap' = heap ∧
      ∃ cellAddr' cellClass',
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        0 < cellAddr' a ∧
        cellClass' a = .small ∧
        res = cellPtrOf .small cellAddr' a ∧
        EncVal ctors cellAddr' cellClass' (.ptr a)
          (.construct valEnumName "PS" [res]) ∧
        RamPreservesOutsideHeaders st.cells.length cellAddr ram ram' ∧
        (∀ i < st'.cells.length,
          (i < st.cells.length ∧ cellAddr' i = cellAddr i ∧ cellClass' i = cellClass i) ∨
          (cellAddr' i = ram.length ∧ cellClass' i = .small)) ∧
        RamRel ctors st' cellAddr' cellClass' ram' :=
  rt_alloc_cell_of_spec rt .small hev hram hfresh

theorem rt_alloc_cell_m_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pb : PhysBody} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtAllocCellMName [flPtr, mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hfresh : BodyFreshForRam ctors st cellAddr cellClass ram .medium pb mv) :
    let (a, st') := st.allocCell pb
    heap' = heap ∧
      ∃ cellAddr' cellClass',
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        0 < cellAddr' a ∧
        cellClass' a = .medium ∧
        res = cellPtrOf .medium cellAddr' a ∧
        EncVal ctors cellAddr' cellClass' (.ptr a)
          (.construct valEnumName "PM" [res]) ∧
        RamPreservesOutsideHeaders st.cells.length cellAddr ram ram' ∧
        (∀ i < st'.cells.length,
          (i < st.cells.length ∧ cellAddr' i = cellAddr i ∧ cellClass' i = cellClass i) ∨
          (cellAddr' i = ram.length ∧ cellClass' i = .medium)) ∧
        RamRel ctors st' cellAddr' cellClass' ram' :=
  rt_alloc_cell_of_spec rt .medium hev hram hfresh

theorem rt_alloc_cell_l_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pb : PhysBody} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtAllocCellLName [flPtr, mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hfresh : BodyFreshForRam ctors st cellAddr cellClass ram .large pb mv) :
    let (a, st') := st.allocCell pb
    heap' = heap ∧
      ∃ cellAddr' cellClass',
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        0 < cellAddr' a ∧
        cellClass' a = .large ∧
        res = cellPtrOf .large cellAddr' a ∧
        EncVal ctors cellAddr' cellClass' (.ptr a)
          (.construct valEnumName "PL" [res]) ∧
        RamPreservesOutsideHeaders st.cells.length cellAddr ram ram' ∧
        (∀ i < st'.cells.length,
          (i < st.cells.length ∧ cellAddr' i = cellAddr i ∧ cellClass' i = cellClass i) ∨
          (cellAddr' i = ram.length ∧ cellClass' i = .large)) ∧
        RamRel ctors st' cellAddr' cellClass' ram' :=
  rt_alloc_cell_of_spec rt .large hev hram hfresh

/-! ### `rt_rc_inc`, `rt_rc_inc_list`, & `incBodyFieldsOfExpr` Specs -/

private theorem rcIncArm_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass)
    {locals : MutEnvironment F Nat}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {a n : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals ((rcIncArmE sc).map Nat.cast) (heap, ram) res (heap', ram'))
    (hpLu : locals.find? (·.1 == "p") = some ("p", cellPtrOf sc cellAddr a))
    (hnLu : locals.find? (·.1 == "n") = some ("n", .field (n : F)))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hn : n < rcLimit) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ st', st.rcInc (.ptr a) n = some st' ∧
        RcIncFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' := by
  simp only [rcIncArmE, MutExpr.map, MutPattern.map, letE, seqE, varE, cellLiveOfE, unitE,
    pCellLiveOf, pCellFreeOf, List.map_cons, List.map_nil] at hev
  cases hev with
  | matchValue hreadP hselP hbrP =>
    obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell hpLu
    obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    obtain ⟨pc, hstCell, haLt, hClassA, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
    cases hpcEnc with
    | free _ =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        bind, Option.bind, pure, List.append_nil] at hselP
      obtain ⟨rfl, rfl⟩ := hselP
      exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrP)
    | @live rc pb mvBody hRcPos hRcLt hBody =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP
      obtain ⟨rfl, rfl⟩ := hselP
      cases hbrP with
      | matchValue hscrutRc hselRc hbrRc =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
        have hne0 : ((0 : Nat) : F) ≠ (rc : F) := by
          intro h0; have := (smallCast_rc_eq_zero scCast hRcLt).mp h0; omega
        simp only [selectArm, MutPattern.bindings] at hselRc
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne0)] at hselRc
        simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
        obtain ⟨rfl, rfl⟩ := hselRc
        obtain ⟨vRc1, midAdd, hcallAdd, hwriteP⟩ := evalExpr_letBind_inv hbrRc
        obtain ⟨vRc, vN, _, _, hvRc, hvN, hfnAdd⟩ := evalExpr_call2_inv hcallAdd
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvRc rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvN (by simpa using hnLu)
        rcases midAdd with ⟨hMid, rMid⟩
        obtain ⟨hhMid, hrMid, hsumLt, hresAdd⟩ :=
          PrimSpec.p_add31_sound rt.hasPrims scCast hRcLt hn hfnAdd
        subst hMid rMid vRc1
        obtain ⟨pCell2, vLive, _, _, ram2, hpCell2, hvLive, hwOk, rfl, hfin⟩ :=
          evalExpr_write_inv hwriteP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell2 (by simpa using hpLu)
        obtain ⟨v1, vBody, _, hv1, hvBody, rfl⟩ := evalExpr_construct2_inv hvLive
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
        obtain ⟨hvBodyEq, rfl⟩ := evalExpr_var_eq hvBody rfl
        subst vBody
        obtain ⟨_, _, _, hpCell2Eq, _, _, _, rfl⟩ := writeRam_ok hwOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpCell2Eq
        obtain ⟨rfl, rfl⟩ := hpCell2Eq
        cases hfin
        have hrcNe0 : rc ≠ 0 := by omega
        have hrc1Pos : 1 ≤ rc + n := by omega
        let st' : PhysState := { st with cells := st.cells.set a (.live (rc + n) pb) }
        let ramNext := ram.set (cellAddr a)
          (.construct (cellEnumNameOf sc) "Live" [.field ((rc + n : Nat) : F), mvBody])
        have hram' : RamRel ctors st' cellAddr cellClass ramNext :=
          ramRel_set_cell_same_body hram haLt hClassA hgetCell hrc1Pos hsumLt hBody
        have hframe : RcIncFrame st st' cellAddr ram ramNext := by
          refine ⟨by simp [st'], RamHeadersOnly.set_cell cellAddr ram _ haLt, ?_, ?_, ?_⟩
          · intro b rc₀ pb₀ hcb
            by_cases hba : b = a
            · subst hba
              rw [hstCell, Option.some.injEq, PhysCell.live.injEq] at hcb
              obtain ⟨rfl, rfl⟩ := hcb
              exact ⟨rc + n, by omega, by simp [st', List.getElem?_set_self haLt]⟩
            · exact ⟨rc₀, Nat.le_refl _, by simp [st', List.getElem?_set_ne (Ne.symm hba), hcb]⟩
          · intro b rc₁ pb₀ hcb
            by_cases hba : b = a
            · subst hba
              simp only [st', List.getElem?_set_self haLt, Option.some.injEq,
                PhysCell.live.injEq] at hcb
              obtain ⟨_, rfl⟩ := hcb
              exact ⟨rc, hstCell⟩
            · simp only [st', List.getElem?_set_ne (Ne.symm hba)] at hcb
              exact ⟨rc₁, hcb⟩
          · intro b bc cc
            constructor
            · rintro ⟨rc', pb', rcF, lenF, hb, hst', hka, hrg'⟩
              simp only [st', List.length_set] at hb
              by_cases hba : b = a
              · subst hba
                simp only [ramNext, List.getElem?_set_self (hram.addrPos b haLt).2,
                  Option.some.injEq, MutValue.construct.injEq, List.cons.injEq] at hrg'
                obtain ⟨hEn, _, _, hBodyEq, _⟩ := hrg'
                have hscS : sc = .small := cellEnumNameOf_inj hEn
                subst hscS
                rw [hBodyEq] at hgetCell
                exact ramRel_cellOwnsSlice_of_arr hram haLt hgetCell
              · simp only [st', List.getElem?_set_ne (Ne.symm hba)] at hst'
                have haddrNe : cellAddr a ≠ cellAddr b :=
                  fun heq => hba (hram.addrInj a b haLt hb heq).symm
                simp only [ramNext, List.getElem?_set_ne haddrNe] at hrg'
                exact ⟨rc', pb', rcF, lenF, hb, hst', hka, hrg'⟩
            · rintro ⟨rc', pb', rcF, lenF, hb, hst, hka, hrg⟩
              by_cases hba : b = a
              · subst hba
                rw [hgetCell] at hrg
                simp only [Option.some.injEq, MutValue.construct.injEq, List.cons.injEq] at hrg
                obtain ⟨hEn, _, _, hBodyEq, _⟩ := hrg
                have hscS : sc = .small := cellEnumNameOf_inj hEn
                subst hscS
                rw [hstCell, Option.some.injEq, PhysCell.live.injEq] at hst
                obtain ⟨_, rfl⟩ := hst
                exact ⟨rc + n, pb, ((rc + n : Nat) : F), lenF, by simp [st', haLt],
                  by simp [st', List.getElem?_set_self haLt], hka,
                  by simp [ramNext, cellEnumNameOf, List.getElem?_set_self (hram.addrPos b haLt).2, hBodyEq]⟩
              · have haddrNe : cellAddr a ≠ cellAddr b :=
                  fun heq => hba (hram.addrInj a b haLt hb heq).symm
                exact ⟨rc', pb', rcF, lenF, by simp [st', hb],
                  by simp [st', List.getElem?_set_ne (Ne.symm hba), hst], hka,
                  by simp [ramNext, List.getElem?_set_ne haddrNe, hrg]⟩
        exact ⟨rfl, rfl, st', by simp [st', PhysState.rcInc, hstCell, hrcNe0], hframe, hram'⟩

/-- 3. Backward spec for `rt_rc_inc(v, n)`:
no-op on immediates; increments live cell RC across all 3 size classes (`PS`/`PM`/`PL`) via
`p_add31` (guaranteeing `rc + n < rcLimit`). -/
theorem rt_rc_inc_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F} {n : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcIncName [mv, .field (n : F)] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hv : EncVal ctors cellAddr cellClass pv mv)
    (hn : n < rcLimit) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ st', st.rcInc pv n = some st' ∧
        RcIncFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' := by
  have hfnBody := evalFn_fn_inv rt.hasRcInc hev
  rw [fn_rc_inc_def] at hfnBody
  simp only [MutFunction.map, MutExpr.map, MutPattern.map, varE, unitE,
    pValPS, pValPM, pValPL, pValPtrOf, valPtrCtorOf,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutV hselV hbrV =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutV rfl
    cases hv with
    | nat _ | erased | ctor0 _ _ _ _ | arr0 =>
      simp only [selectArm, MutPattern.bindings] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbrV
      cases hfin
      exact ⟨rfl, rfl, st, rfl, RcIncFrame.refl _ _ _, hram⟩
    | @ptr a hLive =>
      cases hcl : cellClass a with
      | small =>
        rw [hcl] at hselV
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        exact rcIncArm_spec sc rt .small hbrV rfl rfl hram hn
      | medium =>
        rw [hcl] at hselV
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        exact rcIncArm_spec sc rt .medium hbrV rfl rfl hram hn
      | large =>
        rw [hcl] at hselV
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        exact rcIncArm_spec sc rt .large hbrV rfl rfl hram hn

/-- 4. Batch increment sequencer spec (reused by `incBodyFieldsOfExpr` and `resetE`). -/
theorem rt_rc_inc_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat} {names : List String} {pvs : List PhysVal}
    {cont : MutExpr Nat} {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((seqExprs (names.map fun nm => .call rtRcIncName [varE nm, litE 1]) cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hvals : List.Forall₂
      (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        EncVal ctors cellAddr cellClass pv mv)
      names pvs) :
    ∃ st₁ ram₁,
      st.rcIncList pvs = some st₁ ∧
      RcIncFrame st st₁ cellAddr ram ram₁ ∧
      RamRel ctors st₁ cellAddr cellClass ram₁ ∧
      EvalExpr prog locals (cont.map Nat.cast) (heap, ram₁) res (heap', ram') := by
  induction hvals generalizing st ram with
  | nil => exact ⟨st, ram, rfl, RcIncFrame.refl _ _ _, hram, hev⟩
  | @cons nm pv nms pvs hhead htail ih =>
    obtain ⟨mv, hlu, henc⟩ := hhead
    simp only [List.map_cons, seqExprs, seqE, varE, litE, MutExpr.map, MutPattern.map] at hev
    obtain ⟨_, mid, hcall, hrest⟩ := evalExpr_seq_inv hev
    obtain ⟨_, _, _, _, hv1, hv2, hfnInc⟩ := evalExpr_call2_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlu
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv2
    rcases mid with ⟨heap1, ram1⟩
    obtain ⟨rfl, _, st1, hinc1, hf1, hram1⟩ :=
      rt_rc_inc_spec sc rt hfnInc hram henc (by unfold rcLimit; omega)
    obtain ⟨st2, ram2, hincRest, hf2, hram2, hcont⟩ := ih hrest hram1
    exact ⟨st2, ram2, by simp [PhysState.rcIncList, hinc1, hincRest], hf1.trans hf2, hram2, hcont⟩

/-- Spec for `incBodyFieldsOfExpr` on any non-array body (`Shell` or `A<k>` in size class `sc`). -/
theorem incBodyFieldsOfExpr_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {sc : SizeClass} {locals : MutEnvironment F Nat} {bodyVar : String}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pb : PhysBody} {mvBody : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((incBodyFieldsOfExpr sc ctors bodyVar).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hbodyVar : locals.find? (·.1 == bodyVar) = some (bodyVar, mvBody))
    (hNeArr : pb.ctor.key ≠ .arr)
    (hbody : EncBody ctors cellAddr cellClass ram sc pb mvBody)
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ (st₁ : PhysState),
        st.rcIncList pb.fields = some st₁ ∧
        RcIncFrame st st₁ cellAddr ram ram' ∧
        RamRel ctors st₁ cellAddr cellClass ram' := by
  rw [incBodyFieldsOfExpr_eq] at hev
  simp only [varE, MutExpr.map] at hev
  cases hbody with
  | arr hCtor _ _ _ _ _ _ _ _ =>
    exact absurd (by simp [hCtor, IxCC.Fir.arrInfo]) hNeArr
  | shell _ _ hErased =>
    cases hev with
    | matchValue hscrut hsel hbr =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hbodyVar
      rw [selectArm_incBodyFieldsOf_shell sc ctors] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      simp only [unitE, MutExpr.map, List.map_nil] at hbr
      obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbr
      cases hfin
      exact ⟨rfl, rfl, st, rcIncList_all_erased st pb.fields hErased,
        RcIncFrame.refl _ _ _, hram⟩
  | @ctor _ idx entry fieldVals _ _ hEntry hArityPos _ hClass hFieldsLen hFields =>
    obtain ⟨hget, _⟩ := ctorEntry?_sound hEntry
    have hmem : entry ∈ ctors := List.mem_of_getElem? hget
    have hfvLen : fieldVals.length = entry.arity := hFields.length_eq.symm.trans hFieldsLen
    cases hev with
    | matchValue hscrut hsel hbr =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hbodyVar
      rw [selectArm_incBodyFieldsOf_ctor sc ctors hmem hArityPos hClass hfvLen] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hvals := forall₂_lookup_of_zip_append (rest := locals)
        (fieldPatNames_nodup entry.arity) (by simp [hfvLen]) hFields
      obtain ⟨st₁, ram₁, hincL, hf1, hram₁, hcont⟩ := rt_rc_inc_list_spec scCast rt hbr hram hvals
      simp only [unitE, MutExpr.map, List.map_nil] at hcont
      obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hcont
      cases hfin
      exact ⟨rfl, rfl, st₁, hincL, hf1, hram₁⟩

/-! ### Mutually Recursive `rt_rc_dec`, `rt_rc_dec_s/m/l`, & `rt_arr_dec_range` via `evalFn_strong_ind` -/

private def RcDecMutualOk (ctors : List IxCC.Lam.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  (name = rtRcDecName →
    ∀ mv pv st cellAddr cellClass, args = [flPtr, mv] →
      RamRel ctors st cellAddr cellClass s.2 → EncVal ctors cellAddr cellClass pv mv →
      s'.1 = s.1 ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [pv] = some st' ∧
        RcDecFrame st st' cellAddr s.2 s'.2 ∧
        RamRel ctors st' cellAddr cellClass s'.2) ∧
  (∀ sc : SizeClass, name = rtRcDecNameOf sc →
    ∀ a st cellAddr cellClass, args = [flPtr, cellPtrOf sc cellAddr a] →
      RamRel ctors st cellAddr cellClass s.2 →
      s'.1 = s.1 ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr s.2 s'.2 ∧
        RamRel ctors st' cellAddr cellClass s'.2) ∧
  (name = rtArrDecRangeName →
    ∀ (base cap i stop : Nat) (st : PhysState)
      (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (elems : List PhysVal),
      args = [flPtr, .mutSlice valTy base cap, .field (i : F), .field (stop : F)] →
      RamRel ctors st cellAddr cellClass s.2 →
      0 < base → base + cap ≤ s.2.length →
      i < rcLimit → stop < rcLimit →
      (i < stop → stop ≤ cap) →
      (∀ b < st.cells.length, ¬ (base ≤ cellAddr b ∧ cellAddr b < base + cap)) →
      (helLen : elems.length = stop - i) →
      (∀ k (hk : k < stop - i),
        ∃ v, s.2[base + (i + k)]? = some v ∧
          EncVal ctors cellAddr cellClass (elems[k]'(by omega)) v) →
      s'.1 = s.1 ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel elems = some st' ∧
        RcDecFrame st st' cellAddr s.2 s'.2 ∧
        RamRel ctors st' cellAddr cellClass s'.2)

private theorem evalExprWith_rcDecList
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    {locals : MutEnvironment F Nat} {flVar : String} {names : List String} {pvs : List PhysVal}
    {cont : MutExpr Nat} {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExprWith prog (RcDecMutualOk ctors) locals
      ((seqExprs (names.map fun nm => .call rtRcDecName [varE flVar, varE nm]) cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hfl : locals.find? (·.1 == flVar) = some (flVar, flPtr))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hvals : List.Forall₂
      (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        EncVal ctors cellAddr cellClass pv mv)
      names pvs) :
    ∃ fuel st₁ ram₁,
      st.rcDecList fuel pvs = some st₁ ∧
      RcDecFrame st st₁ cellAddr ram ram₁ ∧
      RamRel ctors st₁ cellAddr cellClass ram₁ ∧
      EvalExprWith prog (RcDecMutualOk ctors) locals (cont.map Nat.cast) (heap, ram₁) res (heap', ram') := by
  induction hvals generalizing st ram with
  | nil => exact ⟨0, st, ram, rfl, RcDecFrame.refl _ _ _, hram, hev⟩
  | @cons nm pv nms pvs hhead htail ih =>
    obtain ⟨mv, hlu, henc⟩ := hhead
    simp only [List.map_cons, seqExprs, seqE, varE, MutExpr.map, MutPattern.map] at hev
    cases hev with
    | @letValue _ _ _ _ _ _ mid _ _ _ hcall hpat hrest =>
      simp only [MutPattern.bindings, Option.some.injEq] at hpat
      subst hpat
      cases hcall with
      | call hargs _ hspec =>
        cases hargs with
        | cons heFl hargs1 =>
          cases hargs1 with
          | cons heNm hnil =>
            cases hnil
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq heFl.toEvalExpr hfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq heNm.toEvalExpr hlu
            rcases mid with ⟨heap1, ram1⟩
            obtain ⟨hheap1, _, f1, st1, hdec1, hf1, hram1⟩ :=
              hspec.1 rfl _ pv st cellAddr cellClass rfl hram henc
            dsimp only at hheap1 hf1 hram1
            subst hheap1
            obtain ⟨f2, st2, ram2, hdecRest, hf2, hram2, hcont⟩ := ih hrest hram1
            exact ⟨f1 + f2, st2, ram2, rcDecList_append hdec1 hdecRest, hf1.trans hf2, hram2, hcont⟩

private theorem rcDecMutual_all
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {name : String} {args : List (MutSourceValue F)}
    {before after : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog name args before res after) :
    RcDecMutualOk ctors name args before res after := by
  refine evalFn_strong_ind (RcDecMutualOk ctors) ?_ hev
  intro fnName fnArgs locals body before' result after' hprep hbody
  rcases before' with ⟨hB, rB⟩; rcases after' with ⟨hA, rA⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: `rt_rc_dec` (4-arm size-class dispatcher)
    intro hname mv pv st cellAddr cellClass hargs hram hv
    subst hname hargs
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasRcDec] at hfn'; cases hfn'
      simp only [fn_rc_dec, MutFunction.map, MutExpr.map, MutPattern.map, varE, unitE,
        pValPS, pValPM, pValPL, pValPtrOf, valPtrCtorOf,
        List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
      cases hbody with
      | matchValue hscrutV hselV hbrV =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutV.toEvalExpr rfl
        cases hv with
        | nat _ | erased | ctor0 _ _ _ _ | arr0 =>
          simp only [selectArm, MutPattern.bindings] at hselV
          obtain ⟨rfl, rfl⟩ := hselV
          obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbrV.toEvalExpr
          cases hfin
          exact ⟨rfl, rfl, 1, st, rfl, RcDecFrame.refl _ _ _, hram⟩
        | @ptr a hLive =>
          cases hcl : cellClass a with
          | small =>
            rw [hcl] at hselV
            simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
              bind, Option.bind, pure, List.append_nil] at hselV
            obtain ⟨rfl, rfl⟩ := hselV
            cases hbrV with
            | call hargsD _ hspecD =>
              cases hargsD with
              | cons ha1 hr1 =>
                cases hr1 with
                | cons ha2 hnil =>
                  cases hnil
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                  exact hspecD.2.1 .small rfl a st cellAddr cellClass rfl hram
          | medium =>
            rw [hcl] at hselV
            simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
              bind, Option.bind, pure, List.append_nil] at hselV
            obtain ⟨rfl, rfl⟩ := hselV
            cases hbrV with
            | call hargsD _ hspecD =>
              cases hargsD with
              | cons ha1 hr1 =>
                cases hr1 with
                | cons ha2 hnil =>
                  cases hnil
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                  exact hspecD.2.1 .medium rfl a st cellAddr cellClass rfl hram
          | large =>
            rw [hcl] at hselV
            simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
              bind, Option.bind, pure, List.append_nil] at hselV
            obtain ⟨rfl, rfl⟩ := hselV
            cases hbrV with
            | call hargsD _ hspecD =>
              cases hargsD with
              | cons ha1 hr1 =>
                cases hr1 with
                | cons ha2 hnil =>
                  cases hnil
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                  exact hspecD.2.1 .large rfl a st cellAddr cellClass rfl hram
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasRcDec] at hnone; cases hnone
  · -- Case 2: `rt_rc_dec_<sc>` (`sc ∈ {small, medium, large}`)
    intro sc hname a st cellAddr cellClass hargs hram
    subst hname hargs
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasRcDecOf sc] at hfn'; cases hfn'
      simp only [fn_rc_dec_of, MutFunction.map, MutExpr.map, MutPattern.map, seqE, varE, litE,
        subE, cellLiveOfE, unitE, pCellLiveOf, pCellFreeOf,
        List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
      cases hbody with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP.toEvalExpr
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, haLt, hClassA, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
        cases hpcEnc with
        | free _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
            bind, Option.bind, pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrP.toEvalExpr)
        | @live rc pb mvBody hRcPos hRcLt hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
            bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutRc hselRc hbrRc =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc.toEvalExpr rfl
            have hne0 : ((0 : Nat) : F) ≠ (rc : F) := by
              intro h0; have := (smallCast_rc_eq_zero scCast hRcLt).mp h0; omega
            simp only [selectArm, MutPattern.bindings] at hselRc
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne0)] at hselRc
            by_cases h1 : ((1 : Nat) : F) = (rc : F)
            · have hrc1 : rc = 1 := (smallCast_rc_eq_one scCast hRcLt).mp h1
              subst hrc1
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hselRc
              simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
              obtain ⟨rfl, rfl⟩ := hselRc
              have hscPb : HeapModel.sizeClassOfBody pb = toHeapClass sc := encBody_sizeClass hBody
              cases hbrRc with
              | @letValue _ _ _ _ _ _ midDec _ _ _ hdecBody hpatDec hpush =>
                simp only [MutPattern.bindings, Option.some.injEq] at hpatDec
                subst hpatDec
                rcases midDec with ⟨hM, rM⟩
                rw [decBodyFieldsOfExpr_eq] at hdecBody
                simp only [varE, MutExpr.map] at hdecBody
                have hdecSub : hM = hB ∧
                    ∃ fFields st₁,
                      st.rcDecList fFields pb.fields = some st₁ ∧
                      RcDecFrame st st₁ cellAddr rB rM ∧
                      RamRel ctors st₁ cellAddr cellClass rM := by
                  cases hBody with
                  | shell _ _ hErased =>
                    cases hdecBody with
                    | matchValue hscrutB hselB hbrB =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
                      rw [selectArm_decBodyFieldsOf_shell sc ctors flParamName] at hselB
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      simp only [unitE, MutExpr.map, List.map_nil] at hbrB
                      obtain ⟨_, hfin⟩ := evalExpr_tuple_nil_inv hbrB.toEvalExpr
                      cases hfin
                      exact ⟨rfl, pb.fields.length, st, rcDecList_all_erased st pb.fields hErased,
                        RcDecFrame.refl _ _ _, hram⟩
                  | @ctor _ idx entry fieldVals _ _ hEntry hArityPos _ hClass hFieldsLen hFields =>
                    obtain ⟨hgetCtor, _⟩ := ctorEntry?_sound hEntry
                    have hmem : entry ∈ ctors := List.mem_of_getElem? hgetCtor
                    have hfvLen : fieldVals.length = entry.arity :=
                      hFields.length_eq.symm.trans hFieldsLen
                    cases hdecBody with
                    | matchValue hscrutB hselB hbrB =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
                      rw [selectArm_decBodyFieldsOf_ctor sc ctors flParamName hmem hArityPos hClass
                        hfvLen] at hselB
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      have hpreFl : ∀ q ∈ (fieldPatNames entry.arity).zip fieldVals,
                          q.1 ≠ flParamName := by
                        intro q hq
                        have hm := (List.of_mem_zip hq).1
                        simp only [fieldPatNames, List.mem_map] at hm
                        rcases hm with ⟨j, _, hj⟩
                        rw [← hj]; exact fieldPatName_ne_fl j
                      have hflLu :
                          ((fieldPatNames entry.arity).zip fieldVals ++
                            [("rc", .field ((1 : Nat) : F)),
                             ("body", .construct (objBodyEnumNameOf sc) (arityCtorName entry.arity)
                               (.field (idx : F) :: fieldVals)),
                             (flParamName, flPtr), ("p", cellPtrOf sc cellAddr a)]).find?
                              (·.1 == flParamName) = some (flParamName, flPtr) := by
                        rw [find?_append_of_not_mem hpreFl]; rfl
                      have hvals := forall₂_lookup_of_zip_append
                        (rest := [("rc", .field ((1 : Nat) : F)),
                          ("body", .construct (objBodyEnumNameOf sc) (arityCtorName entry.arity)
                            (.field (idx : F) :: fieldVals)),
                          (flParamName, flPtr), ("p", cellPtrOf sc cellAddr a)])
                        (fieldPatNames_nodup entry.arity) (by simp [hfvLen]) hFields
                      obtain ⟨fFields, st₁, ram₁, hdecFields, hf₁, hram₁, hcont⟩ :=
                        evalExprWith_rcDecList hbrB hflLu hram hvals
                      simp only [unitE, MutExpr.map, List.map_nil] at hcont
                      obtain ⟨_, hfin⟩ := evalExpr_tuple_nil_inv hcont.toEvalExpr
                      cases hfin
                      exact ⟨rfl, fFields, st₁, hdecFields, hf₁, hram₁⟩
                  | @arr _ len base cap hCtor hLenPos hLenLeCap hCapLt hFieldsLen
                      hBasePos hBaseEnd hElems _ =>
                    cases hdecBody with
                    | matchValue hscrutB hselB hbrB =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
                      rw [selectArm_decBodyFieldsOf_arr ctors flParamName] at hselB
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      simp only [varE, litE, MutExpr.map, List.map_cons, List.map_nil] at hbrB
                      cases hbrB with
                      | call hargsR _ hspecR =>
                        cases hargsR with
                        | cons ha1 hr1 =>
                          cases hr1 with
                          | cons ha2 hr2 =>
                            cases hr2 with
                            | cons ha3 hr3 =>
                              cases hr3 with
                              | cons ha4 hnil =>
                                cases hnil
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ha3.toEvalExpr
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha4.toEvalExpr rfl
                                have hoA := ramRel_cellOwnsSlice_of_arr hram haLt hgetCell
                                obtain ⟨h1eq, _, fFields, st₁, hdecFields, hf₁, hram₁⟩ :=
                                  hspecR.2.2 rfl base cap 0 len st cellAddr cellClass pb.fields
                                    rfl hram hBasePos hBaseEnd (by unfold rcLimit; omega)
                                    (by omega) (fun _ => hLenLeCap)
                                    (hram.sliceNoCell a base cap hoA) (by omega)
                                    (fun k hk => by simpa using hElems k (by omega))
                                exact ⟨h1eq, fFields, st₁, hdecFields, hf₁, hram₁⟩
                obtain ⟨rfl, fFields, st₁, hdecFields, hf₁, hram₁⟩ := hdecSub
                have hpushE := hpush.toEvalExpr
                obtain ⟨_, _, _, _, hvFl, hvP, hfnPush⟩ := evalExpr_call2_inv hpushE
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
                obtain ⟨rfl, rfl, _, _, hf₂, hram₂⟩ := rt_free_push_of_spec rt sc hfnPush hram₁
                refine ⟨rfl, rfl, fFields + 1, st₁.freePush a (toHeapClass sc), ?_,
                  hf₁.trans hf₂, hram₂⟩
                change (match st.cells[a]? with
                  | some (.live rc b) =>
                    if rc == 0 then none
                    else if rc == 1 then do
                      let st₁ ← st.rcDecList fFields b.fields
                      let st₂ := st₁.freePush a (HeapModel.sizeClassOfBody b)
                      st₂.rcDecList fFields []
                    else
                      let st₁ := { st with cells := st.cells.set a (.live (rc - 1) b) }
                      st₁.rcDecList fFields []
                  | _ => none) = some (st₁.freePush a (toHeapClass sc))
                simp [hstCell, hdecFields, hscPb, PhysState.rcDecList]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hselRc
              simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
              obtain ⟨rfl, rfl⟩ := hselRc
              have hrcNe0 : rc ≠ 0 := by omega
              have hrcNe1 : rc ≠ 1 := fun heq => h1 (by rw [heq])
              obtain ⟨pCell2, vLive, _, _, ram2, hpCell2, hvLive, hwOk, rfl, hfin⟩ :=
                evalExpr_write_inv hbrRc.toEvalExpr
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell2 rfl
              obtain ⟨vSub, vBody, _, hvSub, hvBody, rfl⟩ := evalExpr_construct2_inv hvLive
              obtain ⟨xRc, x1, _, hxRc, hx1, hop⟩ := evalExpr_binary_inv hvSub
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxRc rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx1
              simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
              obtain ⟨hvBodyEq, rfl⟩ := evalExpr_var_eq hvBody rfl
              subst vBody
              obtain ⟨_, _, _, hpCell2Eq, _, _, _, rfl⟩ := writeRam_ok hwOk
              simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpCell2Eq
              obtain ⟨rfl, rfl⟩ := hpCell2Eq
              cases hfin
              rw [nat_cast_sub_one (by omega)]
              let st' : PhysState := { st with cells := st.cells.set a (.live (rc - 1) pb) }
              let ramNext := rB.set (cellAddr a)
                (.construct (cellEnumNameOf sc) "Live" [.field ((rc - 1 : Nat) : F), mvBody])
              have hram' : RamRel ctors st' cellAddr cellClass ramNext :=
                ramRel_set_cell_same_body hram haLt hClassA hgetCell (by omega) (by omega) hBody
              have hsub : ∀ x b c, CellOwnsSlice st' cellAddr ramNext x b c →
                  CellOwnsSlice st cellAddr rB x b c := by
                rintro x b c ⟨rc', pb', rcF, lenF, hx, hst', hka, hrg'⟩
                simp only [st', List.length_set] at hx
                by_cases hxa : x = a
                · subst hxa
                  simp only [ramNext, List.getElem?_set_self (hram.addrPos x haLt).2,
                    Option.some.injEq, MutValue.construct.injEq, List.cons.injEq] at hrg'
                  obtain ⟨hEn, _, _, hBodyEq, _⟩ := hrg'
                  have hscS : sc = .small := cellEnumNameOf_inj hEn
                  subst hscS
                  rw [hBodyEq] at hgetCell
                  exact ramRel_cellOwnsSlice_of_arr hram haLt hgetCell
                · simp only [st', List.getElem?_set_ne (Ne.symm hxa)] at hst'
                  have haddrNe : cellAddr a ≠ cellAddr x :=
                    fun heq => hxa (hram.addrInj a x haLt hx heq).symm
                  simp only [ramNext, List.getElem?_set_ne haddrNe] at hrg'
                  exact ⟨rc', pb', rcF, lenF, hx, hst', hka, hrg'⟩
              refine ⟨rfl, rfl, 1, st', ?_, ⟨by simp [st'],
                RamHeadersOnly.set_cell cellAddr rB _ haLt, hsub⟩, hram'⟩
              simp [st', PhysState.rcDecList, hstCell, hrcNe0, hrcNe1]
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasRcDecOf sc] at hnone; cases hnone
  · -- Case 3: `rt_arr_dec_range`
    intro hname base cap i stop st cellAddr cellClass elems hargs hram hBasePos hBaseEnd
      hiLt hstopLt hstopCap hNoCell helLen hElems
    subst hname hargs
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasArrDecRange] at hfn'; cases hfn'
      simp only [fn_arr_dec_range, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE,
        varE, litE, addE, unitE, List.map_cons, List.map_nil, List.zip_cons_cons,
        List.zip_nil_right] at hbody
      cases hbody with
      | matchValue hscrut hsel hbr =>
        obtain ⟨_, _, _, _, hvI, hvS, hfnBlt⟩ := evalExpr_call2_inv hscrut.toEvalExpr
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvI rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvS rfl
        obtain ⟨rfl, rfl, _, rfl⟩ := PrimSpec.p_blt31_sound rt.hasPrims scCast hiLt hstopLt hfnBlt
        by_cases hilt : i < stop
        · have hdec : decide (i < stop) = true := decide_eq_true hilt
          have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
          simp only [hdec, PrimSpec.boolToNat, ↓reduceIte, selectArm, MutPattern.bindings] at hsel
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne1)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          cases hbr with
          | @letValue _ _ _ _ _ _ midRead _ _ _ hread hpatRead hrest1 =>
            obtain ⟨tR, bR, lR, idxR, midR, hsR, hiR, hidxB, _, hgetElem, _⟩ :=
              evalExpr_sliceRead_inv hread.toEvalExpr
            obtain ⟨hsliceEq, rfl⟩ := evalExpr_var_eq hsR rfl
            simp only [MutValue.mutSlice.injEq] at hsliceEq
            obtain ⟨htR, hbR, hlR⟩ := hsliceEq
            subst tR bR lR
            obtain ⟨hidxEq, hmidRead⟩ := evalExpr_var_eq hiR rfl
            simp only [MutValue.field.injEq] at hidxEq
            have hidxNat : idxR = i := smallCast_slice_eq_rc scCast hidxB hiLt hidxEq
            subst idxR
            cases hmidRead
            simp only [MutPattern.bindings, Option.some.injEq] at hpatRead
            subst hpatRead
            cases elems with
            | nil => simp at helLen; omega
            | cons e0 es =>
              obtain ⟨v0, hv0, henc0⟩ := hElems 0 (by omega)
              simp only [Nat.add_zero] at hv0
              rw [hgetElem, Option.some.injEq] at hv0
              subst hv0
              cases hrest1 with
              | @letValue _ _ _ _ _ _ midDec _ _ _ hcallDec hpatDec hrec =>
                simp only [MutPattern.bindings, Option.some.injEq] at hpatDec
                subst hpatDec
                cases hcallDec with
                | call hargsD _ hspecD =>
                  cases hargsD with
                  | cons hd1 hdr1 =>
                    cases hdr1 with
                    | cons hd2 hnil =>
                      cases hnil
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hd1.toEvalExpr rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hd2.toEvalExpr rfl
                      rcases midDec with ⟨h1', r1'⟩
                      obtain ⟨h1eq, _, f1, st₁, hdec1, hf₁, hram₁⟩ :=
                        hspecD.1 rfl _ e0 st cellAddr cellClass rfl hram henc0
                      dsimp only at h1eq hf₁ hram₁
                      subst h1eq
                      cases hrec with
                      | call hargsRec _ hspecRec =>
                        cases hargsRec with
                        | cons hr1 hrr1 =>
                          cases hrr1 with
                          | cons hr2 hrr2 =>
                            cases hrr2 with
                            | cons hr3 hrr3 =>
                              cases hrr3 with
                              | cons hr4 hnil =>
                                cases hnil
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1.toEvalExpr rfl
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2.toEvalExpr rfl
                                obtain ⟨x1, x2, _, hx1, hx2, hop⟩ := evalExpr_binary_inv hr3.toEvalExpr
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
                                simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr4.toEvalExpr rfl
                                have haddEq : (i : F) + ((1 : Nat) : F) = ((i + 1 : Nat) : F) := by
                                  push_cast; ring
                                rw [haddEq] at hspecRec
                                have hNoCell₁ : ∀ b < st₁.cells.length,
                                    ¬ (base ≤ cellAddr b ∧ cellAddr b < base + cap) := by
                                  intro b hb; exact hNoCell b (by have := hf₁.1; omega)
                                have hsliceEq := hf₁.2.1.slice_eq hBasePos hNoCell
                                obtain ⟨hAeq, hResEq, f2, st₂, hdec2, hf₂, hram₂⟩ :=
                                  hspecRec.2.2 rfl base cap (i + 1) stop st₁ cellAddr cellClass es
                                    rfl hram₁ hBasePos (by rw [hf₁.2.1.1]; exact hBaseEnd)
                                    (by omega) hstopLt (fun _ => hstopCap hilt) hNoCell₁
                                    (by simp at helLen; omega)
                                    (fun k hk => by
                                      obtain ⟨vk, hvk, henck⟩ := hElems (k + 1) (by omega)
                                      have haddK : i + 1 + k = i + (k + 1) := by omega
                                      rw [haddK, hsliceEq (i + (k + 1)) (by have := hstopCap hilt; omega)]
                                      exact ⟨vk, hvk, henck⟩)
                                refine ⟨hAeq, hResEq, f1 + f2, st₂,
                                  rcDecList_append hdec1 hdec2, hf₁.trans hf₂, hram₂⟩
        · have hdec : decide (i < stop) = false := decide_eq_false hilt
          simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
            selectArm, MutPattern.bindings] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbr.toEvalExpr
          cases hfin
          have helNil : elems = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst helNil
          exact ⟨rfl, rfl, 0, st, rfl, RcDecFrame.refl _ _ _, hram⟩
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasArrDecRange] at hnone; cases hnone

/-- 5a. Backward spec for per-size-class `rt_rc_dec_<sc>(fl, p)`. -/
theorem rt_rc_dec_of_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog (rtRcDecNameOf sc) [flPtr, cellPtrOf sc cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  (rcDecMutual_all scCast rt hev).2.1 sc rfl a st cellAddr cellClass rfl hram

theorem rt_rc_dec_s_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecSName [flPtr, cellPtrOf .small cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  rt_rc_dec_of_spec scCast rt .small hev hram

theorem rt_rc_dec_m_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecMName [flPtr, cellPtrOf .medium cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  rt_rc_dec_of_spec scCast rt .medium hev hram

theorem rt_rc_dec_l_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecLName [flPtr, cellPtrOf .large cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  rt_rc_dec_of_spec scCast rt .large hev hram

/-- 5b. Backward spec for recursive `rt_rc_dec(fl, v)` across all 3 size classes and arrays. -/
theorem rt_rc_dec_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecName [flPtr, mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hv : EncVal ctors cellAddr cellClass pv mv) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [pv] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  (rcDecMutual_all sc rt hev).1 rfl mv pv st cellAddr cellClass rfl hram hv

/-- 6. Backward spec for `rt_arr_dec_range(fl, data, i, stop)`. -/
theorem rt_arr_dec_range_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {base cap i stop : Nat} {elems : List PhysVal}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrDecRangeName
      [flPtr, .mutSlice valTy base cap, .field (i : F), .field (stop : F)]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hBasePos : 0 < base) (hBaseEnd : base + cap ≤ ram.length)
    (hiLt : i < rcLimit) (hstopLt : stop < rcLimit) (hstopCap : i < stop → stop ≤ cap)
    (hNoCell : ∀ b < st.cells.length, ¬ (base ≤ cellAddr b ∧ cellAddr b < base + cap))
    (helLen : elems.length = stop - i)
    (hElems : ∀ k (hk : k < stop - i),
      ∃ v, ram[base + (i + k)]? = some v ∧
        EncVal ctors cellAddr cellClass (elems[k]'(by omega)) v) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel elems = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  (rcDecMutual_all sc rt hev).2.2 rfl base cap i stop st cellAddr cellClass elems rfl hram
    hBasePos hBaseEnd hiLt hstopLt hstopCap hNoCell helLen hElems

/-- Batch decrement sequencer spec (reused by `Backward.lean` for `resetE`'s `deadDecs`). -/
theorem rt_rc_dec_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat} {flVar : String} {names : List String} {pvs : List PhysVal}
    {cont : MutExpr Nat} {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((seqExprs (names.map fun nm => .call rtRcDecName [varE flVar, varE nm]) cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hfl : locals.find? (·.1 == flVar) = some (flVar, flPtr))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hvals : List.Forall₂
      (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        EncVal ctors cellAddr cellClass pv mv)
      names pvs) :
    ∃ fuel st₁ ram₁,
      st.rcDecList fuel pvs = some st₁ ∧
      RcDecFrame st st₁ cellAddr ram ram₁ ∧
      RamRel ctors st₁ cellAddr cellClass ram₁ ∧
      EvalExpr prog locals (cont.map Nat.cast) (heap, ram₁) res (heap', ram') := by
  induction hvals generalizing st ram with
  | nil => exact ⟨0, st, ram, rfl, RcDecFrame.refl _ _ _, hram, hev⟩
  | @cons nm pv nms pvs hhead htail ih =>
    obtain ⟨mv, hlu, henc⟩ := hhead
    simp only [List.map_cons, seqExprs, seqE, varE, MutExpr.map, MutPattern.map] at hev
    obtain ⟨_, mid, hcall, hrest⟩ := evalExpr_seq_inv hev
    obtain ⟨_, _, _, _, hv1, hv2, hfnDec⟩ := evalExpr_call2_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hlu
    rcases mid with ⟨heap1, ram1⟩
    obtain ⟨rfl, _, f1, st1, hdec1, hf1, hram1⟩ := rt_rc_dec_spec sc rt hfnDec hram henc
    obtain ⟨f2, st2, ram2, hdecRest, hf2, hram2, hcont⟩ := ih hrest hram1
    exact ⟨f1 + f2, st2, ram2, rcDecList_append hdec1 hdecRest, hf1.trans hf2, hram2, hcont⟩

/-- 7. Backward spec for `rt_drop_slot(fl, s)`:
pushes `some a` onto its own size-class intrusive free list (proving `a < st.cells.length`)
and is a no-op on `none`. -/
theorem rt_drop_slot_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {slot : Option Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtDropSlotName [flPtr, encOptCell cellAddr cellClass slot]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧
      (∀ a, slot = some a → a < st.cells.length) ∧
      RcDecFrame st (st.dropSlot slot) cellAddr ram ram' ∧
      RamRel ctors (st.dropSlot slot) cellAddr cellClass ram' := by
  have hfnBody := evalFn_fn_inv rt.hasDropSlot hev
  simp only [fn_drop_slot, MutFunction.map, MutExpr.map, MutPattern.map, varE, unitE,
    pOptSomeS, pOptSomeM, pOptSomeL, pOptSomeSlotOf, optSomeCtorOf, pOptNone,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    cases slot with
    | none =>
      simp only [encOptCell, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbr
      cases hfin
      exact ⟨rfl, rfl, (fun _ h => by cases h), RcDecFrame.refl _ _ _, hram⟩
    | some a =>
      have hpushDone : ∀ (sc : SizeClass),
          cellClass a = sc →
          EvalFn prog (rtFreePushNameOf sc) [flPtr, cellPtrOf sc cellAddr a]
            (heap, ram) res (heap', ram') →
          heap' = heap ∧ res = .tuple [] ∧
            (∀ a', some a = some a' → a' < st.cells.length) ∧
            RcDecFrame st (st.dropSlot (some a)) cellAddr ram ram' ∧
            RamRel ctors (st.dropSlot (some a)) cellAddr cellClass ram' := by
        intro sc hcl hfnPush
        obtain ⟨rfl, rfl, haLt, _, hf, hram'⟩ := rt_free_push_of_spec rt sc hfnPush hram
        obtain ⟨_, _, henc⟩ := hram.cellEnc a haLt
        have hscCell : (st.cells[a]'haLt).sizeClass = toHeapClass sc := by
          rw [hcl] at henc; exact encCell_sizeClass henc
        have hdropEq : st.dropSlot (some a) = st.freePush a (toHeapClass sc) := by
          simp [PhysState.dropSlot, List.getElem?_eq_getElem haLt, hscCell]
        rw [hdropEq]
        refine ⟨rfl, rfl, fun a' ha' => ?_, hf, hram'⟩
        cases ha'; exact haLt
      cases hcl : cellClass a with
      | small =>
        simp only [encOptCell, hcl, optSomeCtorOf, selectArm, MutPattern.bindings,
          MutPattern.bindingsList, bind, Option.bind, pure, List.append_nil] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, _, _, hvFl, hvP, hfnPush⟩ := evalExpr_call2_inv hbr
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        exact hpushDone .small hcl hfnPush
      | medium =>
        simp only [encOptCell, hcl, optSomeCtorOf, selectArm, MutPattern.bindings,
          MutPattern.bindingsList, bind, Option.bind, pure, List.append_nil] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, _, _, hvFl, hvP, hfnPush⟩ := evalExpr_call2_inv hbr
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        exact hpushDone .medium hcl hfnPush
      | large =>
        simp only [encOptCell, hcl, optSomeCtorOf, selectArm, MutPattern.bindings,
          MutPattern.bindingsList, bind, Option.bind, pure, List.append_nil] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, _, _, hvFl, hvP, hfnPush⟩ := evalExpr_call2_inv hbr
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        exact hpushDone .large hcl hfnPush

/-! ### `rt_arr_copy_move` and `rt_arr_copy_inc` Specs -/

private def ArrCopyMoveOk
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = rtArrCopyMoveName →
  ∀ (srcBase srcCap dstBase dstCap i stop dstOff : Nat),
    args = [.mutSlice valTy srcBase srcCap, .mutSlice valTy dstBase dstCap,
            .field (i : F), .field (stop : F), .field (dstOff : F)] →
    i < rcLimit → stop < rcLimit → dstCap < rcLimit → dstOff < rcLimit →
    (i < stop → stop ≤ srcCap ∧ dstOff + (stop - i) ≤ dstCap) →
    srcBase + srcCap ≤ s.2.length → dstBase + dstCap ≤ s.2.length →
    (srcBase + srcCap ≤ dstBase ∨ dstBase + dstCap ≤ srcBase) →
    s'.1 = s.1 ∧ res = .tuple [] ∧ s'.2.length = s.2.length ∧
    (∀ addr, ¬ (dstBase + dstOff ≤ addr ∧ addr < dstBase + dstOff + (stop - i)) →
      s'.2[addr]? = s.2[addr]?) ∧
    (∀ k < stop - i, s'.2[dstBase + (dstOff + k)]? = s.2[srcBase + (i + k)]?)

/-- 8. Backward spec for `rt_arr_copy_move(src, dst, i, stop, dst_off)`:
copies `src[i..stop)` to `dst[dst_off..)` with zero RC changes and exact slice frame. -/
theorem rt_arr_copy_move_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {srcBase srcCap dstBase dstCap i stop dstOff : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrCopyMoveName
      [.mutSlice valTy srcBase srcCap, .mutSlice valTy dstBase dstCap,
       .field (i : F), .field (stop : F), .field (dstOff : F)]
      (heap, ram) res (heap', ram'))
    (hiLt : i < rcLimit) (hstopLt : stop < rcLimit)
    (hdstCapLt : dstCap < rcLimit) (hdstLt : dstOff < rcLimit)
    (hbounds : i < stop → stop ≤ srcCap ∧ dstOff + (stop - i) ≤ dstCap)
    (hsrcEnd : srcBase + srcCap ≤ ram.length) (hdstEnd : dstBase + dstCap ≤ ram.length)
    (hdisj : srcBase + srcCap ≤ dstBase ∨ dstBase + dstCap ≤ srcBase) :
    heap' = heap ∧ res = .tuple [] ∧ ram'.length = ram.length ∧
      (∀ addr, ¬ (dstBase + dstOff ≤ addr ∧ addr < dstBase + dstOff + (stop - i)) →
        ram'[addr]? = ram[addr]?) ∧
      (∀ k < stop - i, ram'[dstBase + (dstOff + k)]? = ram[srcBase + (i + k)]?) := by
  have hall : ArrCopyMoveOk rtArrCopyMoveName
      [.mutSlice valTy srcBase srcCap, .mutSlice valTy dstBase dstCap,
       .field (i : F), .field (stop : F), .field (dstOff : F)]
      (heap, ram) res (heap', ram') := by
    refine evalFn_strong_ind ArrCopyMoveOk ?_ hev
    intro fnName fnArgs locals body before' result after' hprep hbody
      hname sB sC dB dC ii stp dO hargs hii hstp hdCLt hdO hbd hsE hdE hdj
    subst hname hargs
    rcases before' with ⟨hB, rB⟩; rcases after' with ⟨hA, rA⟩
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasArrCopyMove] at hfn'; cases hfn'
      simp only [fn_arr_copy_move, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE,
        varE, litE, addE, unitE, List.map_cons, List.map_nil, List.zip_cons_cons,
        List.zip_nil_right] at hbody
      cases hbody with
      | @matchValue _ _ _ _ _ _ midBlt _ _ _ hscrut hsel hbr =>
        rcases midBlt with ⟨hM, rM⟩
        obtain ⟨_, _, _, _, hvI, hvS, hfnBlt⟩ := evalExpr_call2_inv hscrut.toEvalExpr
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvI rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvS rfl
        obtain ⟨hhM, hrM, _, hresBlt⟩ := PrimSpec.p_blt31_sound rt.hasPrims sc hii hstp hfnBlt
        subst hM rM; subst hresBlt
        by_cases hilt : ii < stp
        · have hdec : decide (ii < stp) = true := decide_eq_true hilt
          have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
          simp only [hdec, PrimSpec.boolToNat, ↓reduceIte, selectArm, MutPattern.bindings] at hsel
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne1)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hstopC, hdstC⟩ := hbd hilt
          cases hbr with
          | @letValue _ _ _ _ _ _ midRead _ _ _ hread hpatRead hrest1 =>
            obtain ⟨tR, bR, lR, idxR, _, hsR, hiR, hidxB, _, hgetElem, _⟩ :=
              evalExpr_sliceRead_inv hread.toEvalExpr
            obtain ⟨hsliceEq, rfl⟩ := evalExpr_var_eq hsR rfl
            simp only [MutValue.mutSlice.injEq] at hsliceEq
            obtain ⟨htR, hbR, hlR⟩ := hsliceEq
            subst tR bR lR
            obtain ⟨hidxEq, hmidRead⟩ := evalExpr_var_eq hiR rfl
            simp only [MutValue.field.injEq] at hidxEq
            have hidxNat : idxR = ii := smallCast_slice_eq_rc sc hidxB hii hidxEq
            subst idxR; cases hmidRead
            simp only [MutPattern.bindings, Option.some.injEq] at hpatRead
            subst hpatRead
            cases hrest1 with
            | @letValue _ _ _ _ _ _ midW _ _ _ hwrite hpatW hrec =>
              obtain ⟨tW, bW, lW, idxW, _, _, valW, afterW, _, hsW, hiW, hvW, hidxWB, _,
                _, _, _, _, hmidW⟩ := evalExpr_sliceWrite_inv hwrite.toEvalExpr
              obtain ⟨hswEq, rfl⟩ := evalExpr_var_eq hsW rfl
              simp only [MutValue.mutSlice.injEq] at hswEq
              obtain ⟨htW, hbW, hlW⟩ := hswEq
              subst tW bW lW
              obtain ⟨hiwEq, rfl⟩ := evalExpr_var_eq hiW rfl
              simp only [MutValue.field.injEq] at hiwEq
              have hiwNat : idxW = dO := smallCast_slice_eq_rc sc hidxWB hdO hiwEq
              subst idxW
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvW rfl
              cases hmidW
              simp only [MutPattern.bindings, Option.some.injEq] at hpatW
              subst hpatW
              cases hrec with
              | call hargsRec _ hspecRec =>
                cases hargsRec with
                | cons ha1 hr1 =>
                  cases hr1 with
                  | cons ha2 hr2 =>
                    cases hr2 with
                    | cons ha3 hr3 =>
                      cases hr3 with
                      | cons ha4 hr4 =>
                        cases hr4 with
                        | cons ha5 hnil =>
                          cases hnil
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                          obtain ⟨x1, x2, _, hx1, hx2, hop1⟩ := evalExpr_binary_inv ha3.toEvalExpr
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
                          simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha4.toEvalExpr rfl
                          obtain ⟨y1, y2, _, hy1, hy2, hop2⟩ := evalExpr_binary_inv ha5.toEvalExpr
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hy2
                          simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
                          have haddI : (ii : F) + ((1 : Nat) : F) = ((ii + 1 : Nat) : F) := by push_cast; ring
                          have haddD : (dO : F) + ((1 : Nat) : F) = ((dO + 1 : Nat) : F) := by push_cast; ring
                          rw [haddI, haddD] at hspecRec
                          have hrecOut := hspecRec rfl sB sC dB dC (ii + 1) stp (dO + 1) rfl
                            (by omega) hstp hdCLt (by omega)
                            (fun _ => ⟨hstopC, by omega⟩)
                            (by simpa using hsE) (by simpa using hdE) hdj
                          obtain ⟨hHA, hresA, hlenA, hframeA, hcopyA⟩ := hrecOut
                          refine ⟨hHA, hresA, by simpa using hlenA, ?_, ?_⟩
                          · intro addr hout
                            have hout' : ¬ (dB + (dO + 1) ≤ addr ∧
                                addr < dB + (dO + 1) + (stp - (ii + 1))) := by omega
                            have hne : dB + dO ≠ addr := by omega
                            rw [hframeA addr hout', List.getElem?_set_ne hne]
                          · intro k hk
                            cases k with
                            | zero =>
                              have hout' : ¬ (dB + (dO + 1) ≤ dB + dO ∧
                                  dB + dO < dB + (dO + 1) + (stp - (ii + 1))) := by omega
                              simp only [Nat.add_zero]
                              rw [hframeA (dB + dO) hout', List.getElem?_set_self (by omega), hgetElem]
                            | succ k' =>
                              have h1 : dB + (dO + (k' + 1)) = dB + ((dO + 1) + k') := by omega
                              have h2 : sB + (ii + (k' + 1)) = sB + ((ii + 1) + k') := by omega
                              rw [h1, h2, hcopyA k' (by omega)]
                              have hne : dB + dO ≠ sB + ((ii + 1) + k') := by omega
                              rw [List.getElem?_set_ne hne]
        · have hdec : decide (ii < stp) = false := decide_eq_false hilt
          simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
            selectArm, MutPattern.bindings] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbr.toEvalExpr
          cases hfin
          refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun k hk => by omega⟩
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasArrCopyMove] at hnone; cases hnone
  exact hall rfl srcBase srcCap dstBase dstCap i stop dstOff rfl
    hiLt hstopLt hdstCapLt hdstLt hbounds hsrcEnd hdstEnd hdisj

private def ArrCopyIncOk (ctors : List IxCC.Lam.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = rtArrCopyIncName →
  ∀ (srcBase srcCap dstBase dstCap i stop dstOff : Nat)
    (st : PhysState) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (elems : List PhysVal),
    args = [.mutSlice valTy srcBase srcCap, .mutSlice valTy dstBase dstCap,
            .field (i : F), .field (stop : F), .field (dstOff : F)] →
    RamRel ctors st cellAddr cellClass s.2 →
    0 < srcBase → srcBase + srcCap ≤ s.2.length →
    (∀ b < st.cells.length, ¬ (srcBase ≤ cellAddr b ∧ cellAddr b < srcBase + srcCap)) →
    SliceDisjoint st cellAddr s.2 dstBase dstCap →
    (srcBase + srcCap ≤ dstBase ∨ dstBase + dstCap ≤ srcBase) →
    i < rcLimit → stop < rcLimit → dstCap < rcLimit → dstOff < rcLimit →
    (i < stop → stop ≤ srcCap ∧ dstOff + (stop - i) ≤ dstCap) →
    (helLen : elems.length = stop - i) →
    (∀ k (hk : k < stop - i), ∃ v, s.2[srcBase + (i + k)]? = some v ∧
      EncVal ctors cellAddr cellClass (elems[k]'(by omega)) v) →
    s'.1 = s.1 ∧ res = .tuple [] ∧
      ∃ st', st.rcIncList elems = some st' ∧
        RcIncSliceFrame st st' cellAddr (dstBase + dstOff) (dstBase + dstOff + (stop - i)) s.2 s'.2 ∧
        RamRel ctors st' cellAddr cellClass s'.2 ∧
        SliceDisjoint st' cellAddr s'.2 dstBase dstCap ∧
        (∀ k < stop - i, s'.2[dstBase + (dstOff + k)]? = s.2[srcBase + (i + k)]?)

/-- 9. Backward spec for `rt_arr_copy_inc(src, dst, i, stop, dst_off)`:
copies `src[i..stop)` into a fresh (`SliceDisjoint`) destination slice `dst[dst_off..)` while
retaining each copied element (`st.rcIncList elems`). -/
theorem rt_arr_copy_inc_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {srcBase srcCap dstBase dstCap i stop dstOff : Nat}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {elems : List PhysVal}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrCopyIncName
      [.mutSlice valTy srcBase srcCap, .mutSlice valTy dstBase dstCap,
       .field (i : F), .field (stop : F), .field (dstOff : F)]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hsrcPos : 0 < srcBase) (hsrcEnd : srcBase + srcCap ≤ ram.length)
    (hsrcNoHdr : ∀ b < st.cells.length, ¬ (srcBase ≤ cellAddr b ∧ cellAddr b < srcBase + srcCap))
    (hdstDisj : SliceDisjoint st cellAddr ram dstBase dstCap)
    (hdisj : srcBase + srcCap ≤ dstBase ∨ dstBase + dstCap ≤ srcBase)
    (hiLt : i < rcLimit) (hstopLt : stop < rcLimit)
    (hdstCapLt : dstCap < rcLimit) (hdstLt : dstOff < rcLimit)
    (hbounds : i < stop → stop ≤ srcCap ∧ dstOff + (stop - i) ≤ dstCap)
    (helLen : elems.length = stop - i)
    (hElems : ∀ k (hk : k < stop - i), ∃ v, ram[srcBase + (i + k)]? = some v ∧
      EncVal ctors cellAddr cellClass (elems[k]'(by omega)) v) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ st', st.rcIncList elems = some st' ∧
        RcIncSliceFrame st st' cellAddr (dstBase + dstOff) (dstBase + dstOff + (stop - i)) ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' ∧
        SliceDisjoint st' cellAddr ram' dstBase dstCap ∧
        (∀ k < stop - i, ram'[dstBase + (dstOff + k)]? = ram[srcBase + (i + k)]?) := by
  have hall : ArrCopyIncOk ctors rtArrCopyIncName
      [.mutSlice valTy srcBase srcCap, .mutSlice valTy dstBase dstCap,
       .field (i : F), .field (stop : F), .field (dstOff : F)]
      (heap, ram) res (heap', ram') := by
    refine evalFn_strong_ind (ArrCopyIncOk ctors) ?_ hev
    intro fnName fnArgs locals body before' result after' hprep hbody
      hname sB sC dB dC ii stp dO st₀ cA cC els hargs hram₀ hsPos hsEnd hsNoHdr hdDisj hdj
      hii hstp hdCLt hdO hbd helL hEls
    subst hname hargs
    rcases before' with ⟨hB, rB⟩; rcases after' with ⟨hA, rA⟩
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasArrCopyInc] at hfn'; cases hfn'
      simp only [fn_arr_copy_inc, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE,
        varE, litE, addE, unitE, List.map_cons, List.map_nil, List.zip_cons_cons,
        List.zip_nil_right] at hbody
      cases hbody with
      | @matchValue _ _ _ _ _ _ midBlt _ _ _ hscrut hsel hbr =>
        rcases midBlt with ⟨hM, rM⟩
        obtain ⟨_, _, _, _, hvI, hvS, hfnBlt⟩ := evalExpr_call2_inv hscrut.toEvalExpr
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvI rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvS rfl
        obtain ⟨hhM, hrM, _, hresBlt⟩ := PrimSpec.p_blt31_sound rt.hasPrims sc hii hstp hfnBlt
        subst hM rM; subst hresBlt
        by_cases hilt : ii < stp
        · have hdec : decide (ii < stp) = true := decide_eq_true hilt
          have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
          simp only [hdec, PrimSpec.boolToNat, ↓reduceIte, selectArm, MutPattern.bindings] at hsel
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne1)] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨hstopC, hdstC⟩ := hbd hilt
          cases els with
          | nil => simp at helL; omega
          | cons hd tl =>
            cases hbr with
            | @letValue _ _ _ _ _ _ midRead _ _ _ hread hpatRead hrest1 =>
              obtain ⟨tR, bR, lR, idxR, _, hsR, hiR, hidxB, _, hgetElem, _⟩ :=
                evalExpr_sliceRead_inv hread.toEvalExpr
              obtain ⟨hsliceEq, rfl⟩ := evalExpr_var_eq hsR rfl
              simp only [MutValue.mutSlice.injEq] at hsliceEq
              obtain ⟨htR, hbR, hlR⟩ := hsliceEq
              subst tR bR lR
              obtain ⟨hidxEq, hmidRead⟩ := evalExpr_var_eq hiR rfl
              simp only [MutValue.field.injEq] at hidxEq
              have hidxNat : idxR = ii := smallCast_slice_eq_rc sc hidxB hii hidxEq
              subst idxR; cases hmidRead
              simp only [MutPattern.bindings, Option.some.injEq] at hpatRead
              subst hpatRead
              obtain ⟨v0, hv0Get, hv0Enc⟩ := hEls 0 (by omega)
              simp only [Nat.add_zero, List.getElem_cons_zero] at hv0Get hv0Enc
              rw [hv0Get, Option.some.injEq] at hgetElem; subst hgetElem
              cases hrest1 with
              | @letValue _ _ _ _ _ _ midInc _ _ _ hinc hpatInc hrest2 =>
                obtain ⟨vInc1, _, _, _, hvEl, hv1, hfnInc⟩ := evalExpr_call2_inv hinc.toEvalExpr
                obtain ⟨hvElEq, rfl⟩ := evalExpr_var_eq hvEl rfl
                subst vInc1
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                rcases midInc with ⟨h1, r1⟩
                obtain ⟨rfl, _, st1, hinc1, hf1, hram1⟩ :=
                  rt_rc_inc_spec sc rt hfnInc hram₀ hv0Enc (by unfold rcLimit; omega)
                simp only [MutPattern.bindings, Option.some.injEq] at hpatInc
                subst hpatInc
                have hdDisj1 : SliceDisjoint st1 cA r1 dB dC := hf1.sliceDisjoint hdDisj
                have hr1Src : ∀ j < sC, r1[sB + j]? = rB[sB + j]? :=
                  hf1.2.1.slice_eq hsPos hsNoHdr
                cases hrest2 with
                | @letValue _ _ _ _ _ _ midW _ _ _ hwrite hpatW hrec =>
                  obtain ⟨tW, bW, lW, idxW, _, _, valW, afterW, _, hsW, hiW, hvW, hidxWB, _,
                    _, _, _, _, hmidW⟩ := evalExpr_sliceWrite_inv hwrite.toEvalExpr
                  obtain ⟨hswEq, rfl⟩ := evalExpr_var_eq hsW rfl
                  simp only [MutValue.mutSlice.injEq] at hswEq
                  obtain ⟨htW, hbW, hlW⟩ := hswEq
                  subst tW bW lW
                  obtain ⟨hiwEq, rfl⟩ := evalExpr_var_eq hiW rfl
                  simp only [MutValue.field.injEq] at hiwEq
                  have hiwNat : idxW = dO := smallCast_slice_eq_rc sc hidxWB hdO hiwEq
                  subst idxW
                  obtain ⟨hvWEq, rfl⟩ := evalExpr_var_eq hvW rfl
                  subst valW
                  cases hmidW
                  simp only [MutPattern.bindings, Option.some.injEq] at hpatW
                  subst hpatW
                  have ⟨hram2, hdDisj2⟩ :=
                    ramRel_write_fresh_slice (idx := dO) (val := v0) hram1 hdDisj1 (by omega)
                  have hf2 : RcIncSliceFrame st1 st1 cA (dB + dO) (dB + dO + (stp - ii))
                      r1 (r1.set (dB + dO) v0) :=
                    RcIncSliceFrame.set_fresh_slice hdDisj1 (by omega) (by omega) (by omega)
                  cases hrec with
                  | call hargsRec _ hspecRec =>
                    cases hargsRec with
                    | cons ha1 hr1' =>
                      cases hr1' with
                      | cons ha2 hr2 =>
                        cases hr2 with
                        | cons ha3 hr3 =>
                          cases hr3 with
                          | cons ha4 hr4 =>
                            cases hr4 with
                            | cons ha5 hnil =>
                              cases hnil
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                              obtain ⟨x1, x2, _, hx1, hx2, hop1⟩ := evalExpr_binary_inv ha3.toEvalExpr
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
                              simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha4.toEvalExpr rfl
                              obtain ⟨y1, y2, _, hy1, hy2, hop2⟩ := evalExpr_binary_inv ha5.toEvalExpr
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hy2
                              simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
                              have haddI : (ii : F) + ((1 : Nat) : F) = ((ii + 1 : Nat) : F) := by push_cast; ring
                              have haddD : (dO : F) + ((1 : Nat) : F) = ((dO + 1 : Nat) : F) := by push_cast; ring
                              rw [haddI, haddD] at hspecRec
                              have hr2Src : ∀ j < sC, (r1.set (dB + dO) v0)[sB + j]? = rB[sB + j]? := by
                                intro j hj
                                rw [List.getElem?_set_ne (by omega), hr1Src j hj]
                              have hrecOut := hspecRec rfl sB sC dB dC (ii + 1) stp (dO + 1)
                                st1 cA cC tl rfl hram2 hsPos
                                (by rw [List.length_set, hf1.2.1.1]; exact hsEnd)
                                (by rw [hf1.1]; exact hsNoHdr)
                                hdDisj2 hdj (by omega) hstp hdCLt (by omega)
                                (fun _ => ⟨hstopC, by omega⟩)
                                (by simp at helL; omega)
                                (fun k hk => by
                                  obtain ⟨vk, hvkGet, hvkEnc⟩ := hEls (k + 1) (by omega)
                                  have hidxEq' : ii + (k + 1) = (ii + 1) + k := by omega
                                  rw [hidxEq'] at hvkGet
                                  refine ⟨vk, ?_, by simpa using hvkEnc⟩
                                  rw [hr2Src ((ii + 1) + k) (by omega)]; exact hvkGet)
                              obtain ⟨hHA, hresA, st', hincTl, hf3, hramA, hdDisjA, hcopyA⟩ := hrecOut
                              have hf12 : RcIncSliceFrame st₀ st1 cA
                                  (dB + dO) (dB + dO + (stp - ii)) rB (r1.set (dB + dO) v0) :=
                                (RcIncSliceFrame.of_rcIncFrame hf1).trans_sub hf2 (le_refl _) (le_refl _)
                              have hfAll : RcIncSliceFrame st₀ st' cA
                                  (dB + dO) (dB + dO + (stp - ii)) rB rA :=
                                hf12.trans_sub hf3 (by omega) (by omega)
                              refine ⟨hHA, hresA, st', by simp [PhysState.rcIncList, hinc1, hincTl],
                                hfAll, hramA, hdDisjA, ?_⟩
                              intro k hk
                              cases k with
                              | zero =>
                                simp only [Nat.add_zero]
                                have hne0 : dB + dO ≠ 0 := by have := hdDisj2.1; omega
                                have hneHdr : ∀ b < st1.cells.length, dB + dO ≠ cA b := fun b hb heq =>
                                  hdDisj2.2.2.1 b hb ⟨by omega, by omega⟩
                                have hout : ¬ (dB + (dO + 1) ≤ dB + dO ∧
                                    dB + dO < dB + (dO + 1) + (stp - (ii + 1))) := by omega
                                rw [hf3.2.1.2 (dB + dO) hne0 hneHdr hout,
                                  List.getElem?_set_self (by have := hdDisj1.2.1; dsimp only at *; omega),
                                  hv0Get.symm]
                              | succ k' =>
                                have h1 : dB + (dO + (k' + 1)) = dB + ((dO + 1) + k') := by omega
                                have h2 : sB + (ii + (k' + 1)) = sB + ((ii + 1) + k') := by omega
                                rw [h1, h2, hcopyA k' (by omega), hr2Src ((ii + 1) + k') (by omega)]
        · have hdec : decide (ii < stp) = false := decide_eq_false hilt
          simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
            selectArm, MutPattern.bindings] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbr.toEvalExpr
          cases hfin
          have helNil : els = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst helNil
          exact ⟨rfl, rfl, st₀, rfl, RcIncSliceFrame.refl _ _ _ _ _, hram₀, hdDisj,
            fun k hk => by omega⟩
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasArrCopyInc] at hnone; cases hnone
  exact hall rfl srcBase srcCap dstBase dstCap i stop dstOff st cellAddr cellClass elems rfl
    hram hsrcPos hsrcEnd hsrcNoHdr hdstDisj hdisj hiLt hstopLt hdstCapLt hdstLt hbounds helLen hElems

/-! ### `rt_ensure_unique_s/m/l` & `rt_ensure_unique` Specs -/

private theorem ensureUniqueCloneCont_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass)
    {locals : MutEnvironment F Nat}
    {st st1 : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {a rc : Nat} {pb : PhysBody}
    {heap heap' : MutHeap F} {ram ram1 ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals ((ensureUniqueCloneContE sc).map Nat.cast)
      (heap, ram1) res (heap', ram'))
    (hflLu : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
    (hpLu : locals.find? (·.1 == "p") = some ("p", cellPtrOf sc cellAddr a))
    (hstCell : st.cells[a]? = some (.live rc pb))
    (hrcGe2 : 2 ≤ rc)
    (hNeArr : pb.ctor.key ≠ .arr)
    (hincFields : st.rcIncList pb.fields = some st1)
    (hf1 : RcIncFrame st st1 cellAddr ram ram1)
    (hram1 : RamRel ctors st1 cellAddr cellClass ram1) :
    heap' = heap ∧
      ∃ pv' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  simp only [ensureUniqueCloneContE, MutExpr.map, MutPattern.map, seqE, varE, litE, subE,
    cellLiveOfE, valPtrOfE, pCellLiveOf, pCellFreeOf, List.map_cons, List.map_nil] at hev
  cases hev with
  | matchValue hreadP2 hselP2 hbrP2 =>
    obtain ⟨p2, hp2, hread2Ok⟩ := evalExpr_read_inv hreadP2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hp2 hpLu
    obtain ⟨_, _, hp2Eq, hgetCell2, htyCell2⟩ := readRam_ok hread2Ok
    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hp2Eq
    obtain ⟨rfl, rfl⟩ := hp2Eq
    obtain ⟨pc2, hstCell2, haLt2, hClassA2, _, hpcEnc2⟩ := ramRel_get_cell hram1 hgetCell2 htyCell2
    obtain ⟨rc1', hrcLe, hst1Eq⟩ := hf1.2.2.1 a rc pb hstCell
    rw [hst1Eq, Option.some.injEq] at hstCell2; subst hstCell2
    cases hpcEnc2 with
    | @live _ _ mvBody1 _ hrc1Lt hBody1 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP2
      obtain ⟨rfl, rfl⟩ := hselP2
      cases hbrP2 with
      | matchValue hscrutRc1 hselRc1 hbrRc1 =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc1 rfl
        have hrc1Ge2 : 2 ≤ rc1' := le_trans hrcGe2 hrcLe
        have h1ne0 : ((0 : Nat) : F) ≠ (rc1' : F) := by
          intro h0; have := (smallCast_rc_eq_zero scCast hrc1Lt).mp h0; omega
        have h1ne1 : ((1 : Nat) : F) ≠ (rc1' : F) := by
          intro h1; have := (smallCast_rc_eq_one scCast hrc1Lt).mp h1; omega
        simp only [selectArm, MutPattern.bindings] at hselRc1
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1ne0),
          ite_eq_right_of_eq_false _ _ (eq_false h1ne1)] at hselRc1
        simp only [Option.some.injEq, Prod.mk.injEq] at hselRc1
        obtain ⟨rfl, rfl⟩ := hselRc1
        obtain ⟨_, midW, hwriteP, hwrapAlloc⟩ := evalExpr_seq_inv hbrRc1
        obtain ⟨pW, vLive, _, _, ram2, hpW, hvLive, hwOk, _, hmidW⟩ := evalExpr_write_inv hwriteP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpW (by simpa using hpLu)
        obtain ⟨vSub, vB1, _, hvSub, hvB1, rfl⟩ := evalExpr_construct2_inv hvLive
        obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hvSub
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
        simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
        obtain ⟨hvB1Eq, rfl⟩ := evalExpr_var_eq hvB1 rfl
        subst vB1
        obtain ⟨_, _, _, hpWEq, _, _, _, rfl⟩ := writeRam_ok hwOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpWEq
        obtain ⟨rfl, rfl⟩ := hpWEq
        rw [hmidW] at hwrapAlloc
        have hsubEq : (rc1' : F) - ((1 : Nat) : F) = ((rc1' - 1 : Nat) : F) :=
          nat_cast_sub_one (by omega)
        rw [hsubEq] at hwrapAlloc
        let st2 : PhysState := { st1 with cells := st1.cells.set a (.live (rc1' - 1) pb) }
        let ram2' := ram1.set (cellAddr a)
          (.construct (cellEnumNameOf sc) "Live" [.field ((rc1' - 1 : Nat) : F), mvBody1])
        have hram2 : RamRel ctors st2 cellAddr cellClass ram2' :=
          ramRel_set_cell_same_body hram1 haLt2 hClassA2 hgetCell2 (by omega) (by omega) hBody1
        have hBody1' : EncBody ctors cellAddr cellClass ram2' sc pb mvBody1 :=
          encBody_mono (.refl _ _) hBody1 (fun _ _ _ hEq => by
            subst hEq
            obtain ⟨_, _, _, hCtor, _⟩ := encBody_arr_inv hBody1
            exact absurd (by simp [hCtor, IxCC.Fir.arrInfo]) hNeArr)
        have hfresh : BodyFreshForRam ctors st2 cellAddr cellClass ram2' sc pb mvBody1 :=
          BodyFreshForRam.of_nonArr hNeArr hBody1'
        obtain ⟨vPtr, hcallAlloc, rfl⟩ := evalExpr_construct1_inv hwrapAlloc
        obtain ⟨_, _, _, _, hvFl, hvB2, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl (by
          simp only [List.nil_append, List.cons_append, List.find?_cons, flParamName]
          exact hflLu)
        obtain ⟨hvB2Eq, rfl⟩ := evalExpr_var_eq hvB2 rfl
        subst hvB2Eq
        have halloc := rt_alloc_cell_of_spec rt sc hfnAlloc hram2 hfresh
        cases hst3 : st2.allocCell pb with
        | mk aNew st3 =>
          rw [hst3] at halloc
          obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram3⟩ := halloc
          refine ⟨rfl, .ptr aNew, st3, cellAddr', cellClass', ?_, hext, hencRes, hram3⟩
          have hrcNe0 : rc ≠ 0 := by omega
          have hrcNe1 : rc ≠ 1 := by omega
          have hrc1Gt1 : rc1' > 1 := by omega
          simp [PhysState.ensureUnique, hstCell, hrcNe0, hrcNe1, hincFields,
            hst1Eq, hrc1Gt1, st2, hst3]

/-- 10a. Backward spec for `rt_ensure_unique_s(fl, p)` (arrays + small constructors). -/
theorem rt_ensure_unique_s_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueSName [flPtr, cellPtrOf .small cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧
      ∃ pv' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_fn_inv rt.hasEnsureUniqueS hev
  rw [fn_ensure_unique_s_def] at hfnBody
  simp only [MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE,
    varE, litE, subE, cellLiveOfE, bodyArrE, valPSE, valPtrOfE, valEE,
    pCellLiveOf, pCellFreeOf, pBodyArr,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hreadP hselP hbrP =>
    obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
    obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    obtain ⟨pc, hstCell, haLt, hClassA, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
    cases hpcEnc with
    | free _ =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        bind, Option.bind, pure, List.append_nil] at hselP
      obtain ⟨rfl, rfl⟩ := hselP
      exact False.elim (trapValE_impossible hbrP)
    | @live rc pb mvBody hRcPos hRcLt hBody =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP
      obtain ⟨rfl, rfl⟩ := hselP
      cases hbrP with
      | matchValue hscrutRc hselRc hbrRc =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
        have hne0 : ((0 : Nat) : F) ≠ (rc : F) := by
          intro h0; have := (smallCast_rc_eq_zero sc hRcLt).mp h0; omega
        by_cases hrc1 : rc = 1
        · subst hrc1
          have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
          simp only [selectArm, MutPattern.bindings] at hselRc
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne1)] at hselRc
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc
          obtain ⟨rfl, rfl⟩ := hselRc
          obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hbrRc
          obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
          cases hfin
          have hLive : 0 < cellAddr a := (hram.addrPos a haLt).1
          have hencA : EncVal (F := F) ctors cellAddr cellClass (.ptr a)
              (.construct valEnumName "PS" [cellPtrOf .small cellAddr a]) := by
            simpa [hClassA, valPtrCtorOf] using
              EncVal.ptr (F := F) (ctors := ctors) (cellClass := cellClass) hLive
          exact ⟨rfl, .ptr a, st, cellAddr, cellClass,
            by simp [PhysState.ensureUnique, hstCell], .refl _ _, hencA, hram⟩
        · have hne1 : ((1 : Nat) : F) ≠ (rc : F) := by
            intro h1; have := (smallCast_rc_eq_one sc hRcLt).mp h1; omega
          have hrcGe2 : 2 ≤ rc := by omega
          simp only [selectArm, MutPattern.bindings] at hselRc
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
            ite_eq_right_of_eq_false _ _ (eq_false hne1)] at hselRc
          simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
          obtain ⟨rfl, rfl⟩ := hselRc
          cases hbrRc with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
            cases hBody with
            | @arr _ len base cap hCtor hLenPos hLenLeCap hCapLt hFieldsLen
                hBasePos hBaseEnd hElems hSlots =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                bind, Option.bind, pure, List.cons_append, List.nil_append] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              have hoA := ramRel_cellOwnsSlice_of_arr hram haLt hgetCell
              have hNoHdr := hram.sliceNoCell a base cap hoA
              obtain ⟨vNewData, midAlloc, hallocSlice, hrest1⟩ := evalExpr_letBind_inv hbrB
              obtain ⟨vInit, midInit, lenAlloc, hMid, rMid, hinit, hlenE, hlenB, rfl, hmidAlloc⟩ :=
                evalExpr_allocSlice_inv hallocSlice
              obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
              obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl
              cases hmidE
              simp only [MutValue.field.injEq] at hlenEq
              have hlenNat : lenAlloc = len := smallCast_slice_eq_rc sc hlenB (by omega) hlenEq
              subst lenAlloc
              have hlenNe0 : len ≠ 0 := by omega
              simp only [hlenNe0, ↓reduceIte, MutValue.type, valTy] at hrest1
              rw [hmidAlloc] at hrest1
              have ⟨hram1, hdisj1⟩ := ramRel_allocSlice hram (.construct valEnumName "E" []) len
              obtain ⟨_, midCopy, hcallCopy, hrest2⟩ := evalExpr_seq_inv hrest1
              obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, hfnCopy⟩ :=
                evalExpr_call5_inv hcallCopy
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv h3
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h4 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv h5
              rcases midCopy with ⟨heap2, ram2⟩
              obtain ⟨rfl, _, st1, hincFields, hfCopy, hram2, hdisj2, hcopied⟩ :=
                rt_arr_copy_inc_spec sc rt hfnCopy hram1 hBasePos
                  (by simp; omega) hNoHdr hdisj1 (Or.inl hBaseEnd)
                  (by unfold rcLimit; omega) (by omega) (by omega)
                  (by unfold rcLimit; omega)
                  (fun _ => ⟨hLenLeCap, by omega⟩)
                  (by omega)
                  (fun k hk => by
                    obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems k (by omega)
                    refine ⟨vk, ?_, hvkEnc⟩
                    rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                    exact hvkGet)
              cases hrest2 with
              | matchValue hreadP2 hselP2 hbrP2 =>
                obtain ⟨p2, hp2, hread2Ok⟩ := evalExpr_read_inv hreadP2
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hp2 rfl
                obtain ⟨_, _, hp2Eq, hgetCell2, htyCell2⟩ := readRam_ok hread2Ok
                simp only [cellPtrOf, MutValue.mutPtr.injEq] at hp2Eq
                obtain ⟨rfl, rfl⟩ := hp2Eq
                obtain ⟨pc2, hstCell2, haLt2, hClassA2, _, hpcEnc2⟩ :=
                  ramRel_get_cell hram2 hgetCell2 htyCell2
                obtain ⟨rc1', hrcLe, hst1Eq⟩ := hfCopy.2.2.1 a rc pb hstCell
                rw [hst1Eq, Option.some.injEq] at hstCell2; subst hstCell2
                cases hpcEnc2 with
                | @live _ _ mvBody2 _ hrc1Lt hBody2 =>
                  simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                    ↓reduceIte, bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP2
                  obtain ⟨rfl, rfl⟩ := hselP2
                  cases hbrP2 with
                  | matchValue hscrutRc1 hselRc1 hbrRc1 =>
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc1 rfl
                    have hrc1Ge2 : 2 ≤ rc1' := le_trans hrcGe2 hrcLe
                    have h1ne0 : ((0 : Nat) : F) ≠ (rc1' : F) := by
                      intro h0; have := (smallCast_rc_eq_zero sc hrc1Lt).mp h0; omega
                    have h1ne1 : ((1 : Nat) : F) ≠ (rc1' : F) := by
                      intro h1; have := (smallCast_rc_eq_one sc hrc1Lt).mp h1; omega
                    simp only [selectArm, MutPattern.bindings] at hselRc1
                    rw [ite_eq_right_of_eq_false _ _ (eq_false h1ne0),
                      ite_eq_right_of_eq_false _ _ (eq_false h1ne1)] at hselRc1
                    simp only [Option.some.injEq, Prod.mk.injEq] at hselRc1
                    obtain ⟨rfl, rfl⟩ := hselRc1
                    obtain ⟨_, midW, hwriteP, hwrapAlloc⟩ := evalExpr_seq_inv hbrRc1
                    obtain ⟨pW, vLive, _, _, ram3, hpW, hvLive, hwOk, _, hmidW⟩ :=
                      evalExpr_write_inv hwriteP
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpW rfl
                    obtain ⟨vSub, vBArr, _, hvSub, hvBArr, rfl⟩ := evalExpr_construct2_inv hvLive
                    obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hvSub
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
                    simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
                    obtain ⟨vLenW, vDataW, _, hvLenW, hvDataW, rfl⟩ :=
                      evalExpr_construct2_inv hvBArr
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLenW rfl
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvDataW rfl
                    obtain ⟨_, _, _, hpWEq, _, _, _, rfl⟩ := writeRam_ok hwOk
                    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpWEq
                    obtain ⟨rfl, rfl⟩ := hpWEq
                    rw [hmidW] at hwrapAlloc
                    have hoA1 : CellOwnsSlice st cellAddr
                        (ram ++ List.replicate len (.construct valEnumName "E" [])) a base cap := by
                      refine ⟨rc, pb, (rc : F), (len : F), haLt, hstCell,
                        by simp [hCtor, IxCC.Fir.arrInfo], ?_⟩
                      rw [List.getElem?_append_left (hram.addrPos a haLt).2]; exact hgetCell
                    have hoA2 : CellOwnsSlice st1 cellAddr ram2 a base cap :=
                      (hfCopy.2.2.2.2 a base cap).mpr hoA1
                    obtain ⟨_, _, _, lenF2, _, _, _, hgetCell2'⟩ := hoA2
                    rw [hgetCell2] at hgetCell2'
                    simp only [Option.some.injEq, MutValue.construct.injEq, List.cons.injEq] at hgetCell2'
                    obtain ⟨_, _, _, hBody2Eq, _⟩ := hgetCell2'
                    subst hBody2Eq
                    obtain ⟨_, len2, hlen2Eq, _, _, _, _, hFL2, _, _, _, _⟩ := encBody_arr_inv hBody2
                    have hlenEq2 : len2 = len := by omega
                    subst len2
                    rw [hlen2Eq, hFieldsLen] at hgetCell2 hBody2
                    have hsubEq : (rc1' : F) - ((1 : Nat) : F) = ((rc1' - 1 : Nat) : F) :=
                      nat_cast_sub_one (by omega)
                    rw [hsubEq] at hwrapAlloc
                    let st2 : PhysState := { st1 with cells := st1.cells.set a (.live (rc1' - 1) pb) }
                    let ram3' := ram2.set (cellAddr a)
                      (.construct cellSEnumName "Live" [.field ((rc1' - 1 : Nat) : F),
                        .construct objBodySEnumName "Arr" [.field (len : F), .mutSlice valTy base cap]])
                    have hram3 : RamRel ctors st2 cellAddr cellClass ram3' :=
                      ramRel_set_cell_same_body hram2 haLt2 hClassA2 hgetCell2 (by omega) (by omega) hBody2
                    have hdisj3 : SliceDisjoint st2 cellAddr ram3' ram.length len :=
                      sliceDisjoint_set_cell_same_body hram2 haLt2 hgetCell2 hdisj2
                    have hfresh : BodyFreshForRam ctors st2 cellAddr cellClass ram3' .small pb
                        (.construct objBodySEnumName "Arr"
                          [.field (len : F), .mutSlice valTy ram.length len]) := by
                      refine BodyFreshForRam.of_arr ?_ hdisj3
                      refine .arr hCtor hLenPos (le_refl len) (by omega) hFieldsLen
                        hdisj3.1 hdisj3.2.1 ?_ ?_
                      · intro j hj
                        obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j hj
                        have hneA : cellAddr a ≠ ram.length + j := fun heq =>
                          hdisj2.2.2.1 a haLt2 ⟨by omega, by omega⟩
                        refine ⟨vj, ?_, hvjEnc⟩
                        simp only [ram3', List.getElem?_set_ne hneA]
                        have hcp := hcopied j (by omega)
                        simp only [Nat.zero_add] at hcp
                        rw [hcp, List.getElem?_append_left (by omega)]
                        exact hvjGet
                      · intro j hj
                        obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j hj
                        have hneA : cellAddr a ≠ ram.length + j := fun heq =>
                          hdisj2.2.2.1 a haLt2 ⟨by omega, by omega⟩
                        refine ⟨vj, ?_, encVal_type hvjEnc, encVal_wellFormed hvjEnc⟩
                        simp only [ram3', List.getElem?_set_ne hneA]
                        have hcp := hcopied j (by omega)
                        simp only [Nat.zero_add] at hcp
                        rw [hcp, List.getElem?_append_left (by omega)]
                        exact hvjGet
                    obtain ⟨vPtr, hcallAlloc, rfl⟩ := evalExpr_construct1_inv hwrapAlloc
                    obtain ⟨_, _, _, _, hvFl, hvNewBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                    obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvNewBody
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                    have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hram3 hfresh
                    cases hst3 : st2.allocCell pb with
                    | mk aNew st3 =>
                      rw [hst3] at halloc
                      obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram4⟩ := halloc
                      refine ⟨rfl, .ptr aNew, st3, cellAddr', cellClass', ?_, hext, hencRes, hram4⟩
                      have hrcNe0 : rc ≠ 0 := by omega
                      have hrc1Gt1 : rc1' > 1 := by omega
                      simp [PhysState.ensureUnique, hstCell, hrcNe0, hrc1, hincFields,
                        hst1Eq, hrc1Gt1, st2, hst3]
            | shell hNeArr hClass hErased =>
              have hneA : "Arr" ≠ "Shell" := by decide
              simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              obtain ⟨_, midInc, hincE, hcont⟩ := evalExpr_seq_inv hbrB
              rcases midInc with ⟨h1, r1⟩
              have hincEq : incBodyFieldsOfExpr .small [] "body" =
                  incBodyFieldsOfExpr .small ctors "body" := rfl
              rw [hincEq] at hincE
              obtain ⟨rfl, _, st1, hincFields, hf1, hram1⟩ :=
                incBodyFieldsOfExpr_spec sc rt hincE rfl hNeArr
                  (.shell hNeArr hClass hErased) hram
              exact ensureUniqueCloneCont_spec sc rt .small hcont rfl rfl hstCell hrcGe2
                hNeArr hincFields hf1 hram1
            | @ctor _ idx entry fieldVals _ hNeArr hce har hCtorAr hClass hfl hfields =>
              have hneA : "Arr" ≠ arityCtorName entry.arity :=
                (arityCtorName_ne_arr entry.arity).symm
              simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              obtain ⟨_, midInc, hincE, hcont⟩ := evalExpr_seq_inv hbrB
              rcases midInc with ⟨h1, r1⟩
              have hincEq : incBodyFieldsOfExpr .small [] "body" =
                  incBodyFieldsOfExpr .small ctors "body" := rfl
              rw [hincEq] at hincE
              obtain ⟨rfl, _, st1, hincFields, hf1, hram1⟩ :=
                incBodyFieldsOfExpr_spec sc rt hincE rfl hNeArr
                  (.ctor hNeArr hce har hCtorAr hClass hfl hfields) hram
              exact ensureUniqueCloneCont_spec sc rt .small hcont rfl rfl hstCell hrcGe2
                hNeArr hincFields hf1 hram1

private theorem rt_ensure_unique_nonArr_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    (sc : SizeClass) (hscNe : sc ≠ .small)
    (hfn : prog.findFunction? (rtEnsureUniqueNameOf sc) =
      some ((fn_ensure_unique_nonArr_spec_def sc ctors).map Nat.cast))
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog (rtEnsureUniqueNameOf sc) [flPtr, cellPtrOf sc cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧
      ∃ pv' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_fn_inv hfn hev
  simp only [fn_ensure_unique_nonArr_spec_def, MutFunction.map, MutExpr.map, MutPattern.map,
    seqE, varE, valPtrOfE, pCellLiveOf, pCellFreeOf,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hreadP hselP hbrP =>
    obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
    obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    obtain ⟨pc, hstCell, haLt, hClassA, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
    cases hpcEnc with
    | free _ =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        bind, Option.bind, pure, List.append_nil] at hselP
      obtain ⟨rfl, rfl⟩ := hselP
      exact False.elim (trapValE_impossible hbrP)
    | @live rc pb mvBody hRcPos hRcLt hBody =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP
      obtain ⟨rfl, rfl⟩ := hselP
      cases hbrP with
      | matchValue hscrutRc hselRc hbrRc =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
        have hne0 : ((0 : Nat) : F) ≠ (rc : F) := by
          intro h0; have := (smallCast_rc_eq_zero scCast hRcLt).mp h0; omega
        by_cases hrc1 : rc = 1
        · subst hrc1
          have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
          simp only [selectArm, MutPattern.bindings] at hselRc
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne1)] at hselRc
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc
          obtain ⟨rfl, rfl⟩ := hselRc
          obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hbrRc
          obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
          cases hfin
          have hLive : 0 < cellAddr a := (hram.addrPos a haLt).1
          have hencA : EncVal (F := F) ctors cellAddr cellClass (.ptr a)
              (.construct valEnumName (valPtrCtorOf sc) [cellPtrOf sc cellAddr a]) := by
            simpa [hClassA] using EncVal.ptr (F := F) (ctors := ctors) (cellClass := cellClass) hLive
          exact ⟨rfl, .ptr a, st, cellAddr, cellClass,
            by simp [PhysState.ensureUnique, hstCell], .refl _ _, hencA, hram⟩
        · have hne1 : ((1 : Nat) : F) ≠ (rc : F) := by
            intro h1; have := (smallCast_rc_eq_one scCast hRcLt).mp h1; omega
          have hrcGe2 : 2 ≤ rc := by omega
          simp only [selectArm, MutPattern.bindings] at hselRc
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
            ite_eq_right_of_eq_false _ _ (eq_false hne1)] at hselRc
          simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
          obtain ⟨rfl, rfl⟩ := hselRc
          have hNeArr : pb.ctor.key ≠ .arr := by
            cases hBody with
            | shell h _ _ => exact h
            | ctor h _ _ _ _ _ _ => exact h
            | arr _ _ _ _ _ _ _ _ _ => exact absurd rfl hscNe
          obtain ⟨_, midInc, hincE, hcont⟩ := evalExpr_seq_inv hbrRc
          rcases midInc with ⟨h1, r1⟩
          obtain ⟨rfl, _, st1, hincFields, hf1, hram1⟩ :=
            incBodyFieldsOfExpr_spec scCast rt hincE rfl hNeArr hBody hram
          exact ensureUniqueCloneCont_spec scCast rt sc hcont rfl rfl hstCell hrcGe2
            hNeArr hincFields hf1 hram1

/-- 10b. Backward spec for `rt_ensure_unique_m(fl, p)`. -/
theorem rt_ensure_unique_m_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueMName [flPtr, cellPtrOf .medium cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧
      ∃ pv' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfn : prog.findFunction? (rtEnsureUniqueNameOf .medium) =
      some ((fn_ensure_unique_nonArr_spec_def .medium ctors).map Nat.cast) := by
    have hdef : fn_ensure_unique_m = fn_ensure_unique_nonArr_spec_def .medium ctors := rfl
    simpa [rtEnsureUniqueNameOf, hdef] using rt.hasEnsureUniqueM
  exact rt_ensure_unique_nonArr_spec sc rt .medium (by decide) hfn hev hram

/-- 10c. Backward spec for `rt_ensure_unique_l(fl, p)`. -/
theorem rt_ensure_unique_l_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueLName [flPtr, cellPtrOf .large cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧
      ∃ pv' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfn : prog.findFunction? (rtEnsureUniqueNameOf .large) =
      some ((fn_ensure_unique_nonArr_spec_def .large ctors).map Nat.cast) := by
    simpa [rtEnsureUniqueNameOf, fn_ensure_unique_l_def] using rt.hasEnsureUniqueL
  exact rt_ensure_unique_nonArr_spec sc rt .large (by decide) hfn hev hram

/-- 10d. Parametric backward spec for `rt_ensure_unique_<sc>(fl, p)`. -/
theorem rt_ensure_unique_of_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog (rtEnsureUniqueNameOf sc) [flPtr, cellPtrOf sc cellAddr a]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧
      ∃ pv' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  cases sc
  · exact rt_ensure_unique_s_spec scCast rt hev hram
  · exact rt_ensure_unique_m_spec scCast rt hev hram
  · exact rt_ensure_unique_l_spec scCast rt hev hram

/-- 10. Backward spec for `rt_ensure_unique(fl, v)` dispatcher across all 3 size classes and
arrays, matching `HeapModel.PhysState.ensureUnique`. -/
theorem rt_ensure_unique_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueName [flPtr, mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (henc : EncVal ctors cellAddr cellClass pv mv) :
    heap' = heap ∧
      ∃ pv' st' cellAddr' cellClass',
        st.ensureUnique pv = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_fn_inv rt.hasEnsureUnique hev
  simp only [fn_ensure_unique, MutFunction.map, MutExpr.map, MutPattern.map, varE,
    pValPS, pValPM, pValPL, pValPtrOf, valPtrCtorOf,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutV hselV hbrV =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutV rfl
    cases henc with
    | nat hU64 =>
      simp only [selectArm, MutPattern.bindings] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrV rfl
      cases hfin
      exact ⟨rfl, _, st, cellAddr, cellClass, rfl, .refl _ _, .nat hU64, hram⟩
    | erased =>
      simp only [selectArm, MutPattern.bindings] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrV rfl
      cases hfin
      exact ⟨rfl, _, st, cellAddr, cellClass, rfl, .refl _ _, .erased, hram⟩
    | ctor0 hne hce har hfl =>
      simp only [selectArm, MutPattern.bindings] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrV rfl
      cases hfin
      exact ⟨rfl, _, st, cellAddr, cellClass, rfl, .refl _ _, .ctor0 hne hce har hfl, hram⟩
    | arr0 =>
      simp only [selectArm, MutPattern.bindings] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrV rfl
      cases hfin
      exact ⟨rfl, _, st, cellAddr, cellClass, rfl, .refl _ _, .arr0, hram⟩
    | @ptr a hLive =>
      cases hcl : cellClass a with
      | small =>
        rw [hcl] at hselV
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        obtain ⟨_, _, _, _, hvFl, hvP, hfnU⟩ := evalExpr_call2_inv hbrV
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        exact rt_ensure_unique_s_spec sc rt hfnU hram
      | medium =>
        rw [hcl] at hselV
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        obtain ⟨_, _, _, _, hvFl, hvP, hfnU⟩ := evalExpr_call2_inv hbrV
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        exact rt_ensure_unique_m_spec sc rt hfnU hram
      | large =>
        rw [hcl] at hselV
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        obtain ⟨_, _, _, _, hvFl, hvP, hfnU⟩ := evalExpr_call2_inv hbrV
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        exact rt_ensure_unique_l_spec sc rt hfnU hram

end RuntimeCoreAndLoops

/-! ## 7. List ↔ Array Conversion Loop Helpers -/

section ListArrayLoops

private theorem ctorKey_eq_of_ctorEntry?_same_idx {ctors : List IxCC.Lam.CtorInfo}
    {k₁ k₂ : IxCC.Key.CtorKey} {idx : Nat} {e₁ e₂ : IxCC.Lam.CtorInfo}
    (h₁ : ctorEntry? ctors k₁ = some (idx, e₁))
    (h₂ : ctorEntry? ctors k₂ = some (idx, e₂)) :
    k₁ = k₂ := by
  obtain ⟨hg1, hk1⟩ := ctorEntry?_sound h₁
  obtain ⟨hg2, hk2⟩ := ctorEntry?_sound h₂
  rw [hg1, Option.some.injEq] at hg2
  subst hg2
  exact hk1.symm.trans hk2

private theorem asListAux_of_same_live_bodies {nilC consC : IxCC.Fir.CtorInfo}
    {st₁ st₂ : PhysState}
    (hsame : ∀ (a rc₁ : Nat) (pb : PhysBody), st₁.cells[a]? = some (PhysCell.live rc₁ pb) →
      ∃ rc₂ : Nat, st₂.cells[a]? = some (PhysCell.live rc₂ pb)) :
    ∀ fuel v xs,
      PhysVal.asListAux nilC consC st₁ fuel v = some xs →
      PhysVal.asListAux nilC consC st₂ fuel v = some xs
  | _, .imm (.ctor0 c), _, h => by simpa [PhysVal.asListAux] using h
  | _, .imm (.lit _), _, h => by simp [PhysVal.asListAux] at h
  | _, .imm .erased, _, h => by simp [PhysVal.asListAux] at h
  | _, .imm (.loc _), _, h => by simp [PhysVal.asListAux] at h
  | 0, .ptr _, _, h => by simp [PhysVal.asListAux] at h
  | fuel + 1, .ptr a, xs, h => by
    simp only [PhysVal.asListAux] at h ⊢
    cases hc : st₁.cells[a]? with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | free _ _ => simp [hc] at h
      | live rc₁ pb =>
        obtain ⟨rc₂, hc₂⟩ := hsame a rc₁ pb hc
        simp only [hc] at h
        simp only [hc₂]
        split at h
        · next hnil => simp only [hnil, ↓reduceIte]; exact h
        · next hnnil =>
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnnil)]
          split at h
          · next hcons =>
            simp only [hcons, ↓reduceIte]
            cases hpf : pb.fields with
            | nil => simp [hpf] at h
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hpf] at h
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hpf] at h
                | nil =>
                  simp only [hpf] at h ⊢
                  cases hr : PhysVal.asListAux nilC consC st₁ fuel tl with
                  | none => simp [hr] at h
                  | some ys =>
                    rw [hr] at h
                    rw [asListAux_of_same_live_bodies hsame fuel tl ys hr]
                    exact h
          · simp at h

private theorem reverse_eq_cons_take_reverse {α : Type} {xs : List α} {n : Nat}
    (hlen : xs.length = n + 1) :
    xs.reverse = (xs[n]'(by omega)) :: (xs.take n).reverse := by
  have hsplit : xs = xs.take n ++ [xs[n]'(by omega)] := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    · have hi : i = n := by omega
      subst hi
      rw [List.getElem_append_right (by simp [hlen])]
      simp [hlen]
  conv_lhs => rw [hsplit]
  simp

section ListArrayLoopSpecs

variable {F : Type} [Field F] [DecidableEq F]

/-- If `rt_list_len` succeeds, `listInfo` must be `some (nilIdx, consIdx)`. -/
theorem rt_list_len_listInfo_some
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {mvXs : MutSourceValue F} {accF : F}
    {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog rtListLenName [mvXs, .field accF] s res s') :
    ∃ nilIdx consIdx, listInfo = some (nilIdx, consIdx) := by
  cases hli : listInfo with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have hfn := rt.hasListLen
    rw [hli] at hfn
    have hbody := evalFn_fn_inv hfn hev
    simp only [fn_list_len, MutFunction.map] at hbody
    exact False.elim (trapFieldE_impossible hbody)

private def ListLenOk (ctors : List IxCC.Lam.CtorInfo)
    (nilC consC : IxCC.Fir.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = rtListLenName →
  ∀ (mvXs : MutSourceValue F) (pvXs : PhysVal) (acc : Nat)
    (st : PhysState) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass),
    args = [mvXs, .field (acc : F)] →
    RamRel ctors st cellAddr cellClass s.2 →
    EncVal ctors cellAddr cellClass pvXs mvXs →
    PhysVal.canonicalCtor ctors pvXs →
    PhysState.canonicalCtors ctors st →
    acc < rcLimit →
    s'.1 = s.1 ∧ s'.2 = s.2 ∧
      ∃ fuel xs, PhysVal.asListAux nilC consC st fuel pvXs = some xs ∧
        acc + xs.length < rcLimit ∧ res = .field ((acc + xs.length : Nat) : F)

/-- 11. Backward spec for `rt_list_len(xs, acc)`:
returns `acc + xs.length < rcLimit` without modifying heap or RAM, and witnesses
`PhysVal.asList nilC consC st pvXs = some xs`. -/
theorem rt_list_len_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pvXs : PhysVal} {mvXs : MutSourceValue F} {acc : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtListLenName [mvXs, .field (acc : F)] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (henc : EncVal ctors cellAddr cellClass pvXs mvXs)
    (hcanonV : PhysVal.canonicalCtor ctors pvXs)
    (hcanonS : PhysState.canonicalCtors ctors st)
    (hacc : acc < rcLimit) :
    heap' = heap ∧ ram' = ram ∧
      ∃ xs, PhysVal.asList nilC consC st pvXs = some xs ∧
        acc + xs.length < rcLimit ∧ res = .field ((acc + xs.length : Nat) : F) := by
  have hall : ListLenOk ctors nilC consC rtListLenName
      [mvXs, .field (acc : F)] (heap, ram) res (heap', ram') := by
    refine evalFn_strong_ind (ListLenOk ctors nilC consC) ?_ hev
    intro fnName fnArgs locals body before' result after' hprep hbody
      hname mvX pvX aN st₀ cA cC hargs hram₀ henc₀ hcV hcS haN
    subst hname hargs
    rcases before' with ⟨hB, rB⟩; rcases after' with ⟨hA, rA⟩
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasListLen] at hfn'; cases hfn'
      simp only [fn_list_len, MutFunction.map, MutExpr.map, MutPattern.map, letE, varE, litE,
        pValC0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pCellFreeOf, pBodyArity,
        objBodyEnumNameOf, arityCtorName_two,
        List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
      cases hbody with
      | matchValue hscrutX hselX hbrX =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutX.toEvalExpr rfl
        cases henc₀ with
        | nat _ | erased | arr0 =>
          simp only [selectArm, MutPattern.bindings] at hselX
          obtain ⟨rfl, rfl⟩ := hselX
          exact False.elim (trapFieldE_impossible hbrX.toEvalExpr)
        | @ctor0 c idx entry hNeArr hce har hfl =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselX
          obtain ⟨rfl, rfl⟩ := hselX
          cases hbrX with
          | matchValue hscrutT hselT hbrT =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutT.toEvalExpr rfl
            by_cases htag : ((nilIdx : Nat) : F) = (idx : F)
            · simp only [selectArm, MutPattern.bindings, htag, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hselT
              obtain ⟨rfl, rfl⟩ := hselT
              obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrT.toEvalExpr rfl
              cases hfin
              obtain ⟨eNil, hNilCe, _⟩ := hpins.hNilEntry
              have hnilLt : nilIdx < rcLimit :=
                lt_trans (ctorEntry?_idx_lt hNilCe) rt.ctorsSmall
              have hidxLt : idx < rcLimit :=
                lt_trans (ctorEntry?_idx_lt hce) rt.ctorsSmall
              have hidxEq : nilIdx = idx := smallCast_rc_inj sc hnilLt hidxLt htag
              subst hidxEq
              have hkeyEq : c.key = nilC.key := ctorKey_eq_of_ctorEntry?_same_idx hce hNilCe
              have hcOf : IxCC.Fir.CtorInfo.ofKey ctors c.key = some c := hcV hNeArr
              rw [hkeyEq, hpins.hNilOfKey, Option.some.injEq] at hcOf
              subst hcOf
              refine ⟨rfl, rfl, 0, [], ?_, by omega, by simp⟩
              simp [PhysVal.asListAux]
            · simp only [selectArm, MutPattern.bindings, htag, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hselT
              obtain ⟨rfl, rfl⟩ := hselT
              exact False.elim (trapFieldE_impossible hbrT.toEvalExpr)
        | @ptr a hLive =>
          cases hcl : cC a with
          | medium | large =>
            rw [hcl] at hselX
            simp only [valPtrCtorOf, selectArm, MutPattern.bindings] at hselX
            obtain ⟨rfl, rfl⟩ := hselX
            exact False.elim (trapFieldE_impossible hbrX.toEvalExpr)
          | small =>
            rw [hcl] at hselX
            simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
              bind, Option.bind, pure, List.append_nil] at hselX
            obtain ⟨rfl, rfl⟩ := hselX
            cases hbrX with
            | matchValue hreadP hselP hbrP =>
              obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP.toEvalExpr
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
              obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
              simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
              obtain ⟨rfl, rfl⟩ := hpEq
              obtain ⟨pc, hstCell, _, _, _, hpcEnc⟩ := ramRel_get_cell hram₀ hgetCell htyCell
              cases hpcEnc with
              | free _ =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                  ↓reduceIte, bind, Option.bind, pure, List.append_nil] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                exact False.elim (trapFieldE_impossible hbrP.toEvalExpr)
              | @live rc pb mvBody _ _ hBody =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                  ↓reduceIte, bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                cases hbrP with
                | matchValue hscrutB hselB hbrB =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
                  cases hBody with
                  | shell _ _ _ =>
                    simp only [selectArm, MutPattern.bindings] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (trapFieldE_impossible hbrB.toEvalExpr)
                  | arr _ _ _ _ _ _ _ _ _ =>
                    simp only [selectArm, MutPattern.bindings] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (trapFieldE_impossible hbrB.toEvalExpr)
                  | @ctor _ idx entry fieldVals _ hNeArr hce har hCtorAr hClass hfl hfields =>
                    by_cases har2 : entry.arity = 2
                    · rw [har2] at hfl hselB
                      simp only [arityCtorName_two] at hselB
                      rcases pb with ⟨pbCtor, pfs⟩
                      dsimp only at hNeArr hce hCtorAr hfl hfields
                      have hfvLen : fieldVals.length = 2 := hfields.length_eq.symm.trans hfl
                      cases hfields with
                      | nil => simp at hfvLen
                      | @cons hd vHd pRest vRest hHd hRest =>
                        cases hRest with
                        | nil => simp at hfvLen
                        | @cons tl vTl pRest2 vRest2 hTl hRest2 =>
                          cases hRest2 with
                          | cons _ _ => simp at hfvLen
                          | nil =>
                            by_cases htag : ((consIdx : Nat) : F) = (idx : F)
                            · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                                htag, ↓reduceIte, bind, Option.bind, pure,
                                List.nil_append, List.append_nil] at hselB
                              obtain ⟨rfl, rfl⟩ := hselB
                              obtain ⟨eCons, hConsCe, heConsAr⟩ := hpins.hConsEntry
                              have hconsLt : consIdx < rcLimit :=
                                lt_trans (ctorEntry?_idx_lt hConsCe) rt.ctorsSmall
                              have hidxLt : idx < rcLimit :=
                                lt_trans (ctorEntry?_idx_lt hce) rt.ctorsSmall
                              have hidxEq : consIdx = idx := smallCast_rc_inj sc hconsLt hidxLt htag
                              subst hidxEq
                              have hkeyEq : pbCtor.key = consC.key :=
                                ctorKey_eq_of_ctorEntry?_same_idx hce hConsCe
                              obtain ⟨hcOfKey, hcFields⟩ := hcS a rc ⟨pbCtor, [hd, tl]⟩ hstCell
                              have hpbCtor : pbCtor = consC := by
                                have h1 := hcOfKey hNeArr
                                rw [hkeyEq, hpins.hConsOfKey, Option.some.injEq] at h1
                                exact h1.symm
                              cases hbrB with
                              | @letValue _ _ _ _ _ _ midAdd _ _ _ hcallAdd hpatAdd hrec =>
                                obtain ⟨_, _, _, _, hvA, hv1, hfnAdd⟩ :=
                                  evalExpr_call2_inv hcallAdd.toEvalExpr
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
                                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                                rcases midAdd with ⟨hM, rM⟩
                                obtain ⟨hhM, hrM, hsumLt, hresAdd⟩ :=
                                  PrimSpec.p_add31_sound rt.hasPrims sc haN
                                    (by unfold PrimSpec.rcLimit; omega) hfnAdd
                                subst hM rM; subst hresAdd
                                simp only [MutPattern.bindings, Option.some.injEq] at hpatAdd
                                subst hpatAdd
                                cases hrec with
                                | call hargsRec _ hspecRec =>
                                  cases hargsRec with
                                  | cons ha1 hr1 =>
                                    cases hr1 with
                                    | cons ha2 hnil =>
                                      cases hnil
                                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                                      have hcTl : PhysVal.canonicalCtor ctors tl :=
                                        hcFields tl (by simp)
                                      obtain ⟨hHA, hRA, fuel, ys, hys, hlenLt, hresEq⟩ :=
                                        hspecRec rfl _ tl (aN + 1) st₀ cA cC rfl hram₀ hTl hcTl hcS hsumLt
                                      have hconsNeNil : consC ≠ nilC := by
                                        intro heq
                                        have h1 := hpins.hConsCArity
                                        rw [heq, hpins.hNilCArity] at h1
                                        omega
                                      refine ⟨hHA, hRA, fuel + 1, hd :: ys, ?_, by simp; omega, ?_⟩
                                      · simp [PhysVal.asListAux, hstCell, hpbCtor, hconsNeNil, hys]
                                      · simpa [Nat.add_assoc, Nat.add_comm 1] using hresEq
                            · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                                htag, ↓reduceIte, bind, Option.bind] at hselB
                              obtain ⟨rfl, rfl⟩ := hselB
                              exact False.elim (trapFieldE_impossible hbrB.toEvalExpr)
                    · have hne2 : "A2" ≠ arityCtorName entry.arity := by
                        intro heq; rw [← arityCtorName_two] at heq
                        exact har2 (arityCtorName_inj heq).symm
                      simp only [selectArm, MutPattern.bindings, hne2, and_false, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      exact False.elim (trapFieldE_impossible hbrB.toEvalExpr)
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasListLen] at hnone; cases hnone
  obtain ⟨hH, hR, fuel, xs, haux, hlt, hres⟩ :=
    hall rfl mvXs pvXs acc st cellAddr cellClass rfl hram henc hcanonV hcanonS hacc
  exact ⟨hH, hR, xs, asList_of_asListAux haux, hlt, hres⟩

private def ListFillIncOk (ctors : List IxCC.Lam.CtorInfo)
    (nilC consC : IxCC.Fir.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = rtListFillIncName →
  ∀ (mvXs : MutSourceValue F) (pvXs : PhysVal) (dstBase dstCap i : Nat)
    (st : PhysState) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass),
    args = [mvXs, .mutSlice valTy dstBase dstCap, .field (i : F)] →
    RamRel ctors st cellAddr cellClass s.2 →
    EncVal ctors cellAddr cellClass pvXs mvXs →
    PhysVal.canonicalCtor ctors pvXs →
    PhysState.canonicalCtors ctors st →
    SliceDisjoint st cellAddr s.2 dstBase dstCap →
    dstCap < rcLimit → i ≤ dstCap →
    s'.1 = s.1 ∧ res = .tuple [] ∧
      ∃ fuel xs st',
        PhysVal.asListAux nilC consC st fuel pvXs = some xs ∧
        i + xs.length ≤ dstCap ∧
        st.rcIncList xs = some st' ∧
        RcIncSliceFrame st st' cellAddr (dstBase + i) (dstBase + i + xs.length) s.2 s'.2 ∧
        RamRel ctors st' cellAddr cellClass s'.2 ∧
        SliceDisjoint st' cellAddr s'.2 dstBase dstCap ∧
        (∀ k (hk : k < xs.length),
          ∃ v, s'.2[dstBase + (i + k)]? = some v ∧
            EncVal ctors cellAddr cellClass (xs[k]'hk) v)

/-- 12. Backward spec for `rt_list_fill_inc(xs, dst, i)`:
traverses boxed list `xs`, retains each element via `rt_rc_inc`, and writes elements into
a fresh (`SliceDisjoint`) slice `dst[i..)`. -/
theorem rt_list_fill_inc_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pvXs : PhysVal} {mvXs : MutSourceValue F} {dstBase dstCap i : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtListFillIncName
      [mvXs, .mutSlice valTy dstBase dstCap, .field (i : F)] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (henc : EncVal ctors cellAddr cellClass pvXs mvXs)
    (hcanonV : PhysVal.canonicalCtor ctors pvXs)
    (hcanonS : PhysState.canonicalCtors ctors st)
    (hdisj : SliceDisjoint st cellAddr ram dstBase dstCap)
    (hdstCapLt : dstCap < rcLimit)
    (hiLe : i ≤ dstCap) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ xs st',
        PhysVal.asList nilC consC st pvXs = some xs ∧
        i + xs.length ≤ dstCap ∧
        st.rcIncList xs = some st' ∧
        RcIncSliceFrame st st' cellAddr (dstBase + i) (dstBase + i + xs.length) ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' ∧
        SliceDisjoint st' cellAddr ram' dstBase dstCap ∧
        (∀ k (hk : k < xs.length),
          ∃ v, ram'[dstBase + (i + k)]? = some v ∧
            EncVal ctors cellAddr cellClass (xs[k]'hk) v) := by
  have hall : ListFillIncOk ctors nilC consC rtListFillIncName
      [mvXs, .mutSlice valTy dstBase dstCap, .field (i : F)] (heap, ram) res (heap', ram') := by
    refine evalFn_strong_ind (ListFillIncOk ctors nilC consC) ?_ hev
    intro fnName fnArgs locals body before' result after' hprep hbody
      hname mvX pvX dB dC ii st₀ cA cC hargs hram₀ henc₀ hcV hcS hdDisj hdCLt hiiLe
    subst hname hargs
    rcases before' with ⟨hB, rB⟩; rcases after' with ⟨hA, rA⟩
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasListFillInc] at hfn'; cases hfn'
      simp only [fn_list_fill_inc, MutFunction.map, MutExpr.map, MutPattern.map, seqE, varE, litE,
        addE, unitE, pValC0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pCellFreeOf,
        pBodyArity, objBodyEnumNameOf, arityCtorName_two,
        List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
      cases hbody with
      | matchValue hscrutX hselX hbrX =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutX.toEvalExpr rfl
        cases henc₀ with
        | nat _ | erased | arr0 =>
          simp only [selectArm, MutPattern.bindings] at hselX
          obtain ⟨rfl, rfl⟩ := hselX
          exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrX.toEvalExpr)
        | @ctor0 c idx entry hNeArr hce har hfl =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselX
          obtain ⟨rfl, rfl⟩ := hselX
          cases hbrX with
          | matchValue hscrutT hselT hbrT =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutT.toEvalExpr rfl
            by_cases htag : ((nilIdx : Nat) : F) = (idx : F)
            · simp only [selectArm, MutPattern.bindings, htag, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hselT
              obtain ⟨rfl, rfl⟩ := hselT
              obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbrT.toEvalExpr
              cases hfin
              obtain ⟨eNil, hNilCe, _⟩ := hpins.hNilEntry
              have hnilLt : nilIdx < rcLimit :=
                lt_trans (ctorEntry?_idx_lt hNilCe) rt.ctorsSmall
              have hidxLt : idx < rcLimit :=
                lt_trans (ctorEntry?_idx_lt hce) rt.ctorsSmall
              have hidxEq : nilIdx = idx := smallCast_rc_inj sc hnilLt hidxLt htag
              subst hidxEq
              have hkeyEq : c.key = nilC.key := ctorKey_eq_of_ctorEntry?_same_idx hce hNilCe
              have hcOf : IxCC.Fir.CtorInfo.ofKey ctors c.key = some c := hcV hNeArr
              rw [hkeyEq, hpins.hNilOfKey, Option.some.injEq] at hcOf
              subst hcOf
              refine ⟨rfl, rfl, 0, [], st₀, by simp [PhysVal.asListAux], by omega, rfl,
                RcIncSliceFrame.refl _ _ _ _ _, hram₀, hdDisj, fun k hk => by simp at hk⟩
            · simp only [selectArm, MutPattern.bindings, htag, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hselT
              obtain ⟨rfl, rfl⟩ := hselT
              exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrT.toEvalExpr)
        | @ptr a hLive =>
          cases hcl : cC a with
          | medium | large =>
            rw [hcl] at hselX
            simp only [valPtrCtorOf, selectArm, MutPattern.bindings] at hselX
            obtain ⟨rfl, rfl⟩ := hselX
            exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrX.toEvalExpr)
          | small =>
            rw [hcl] at hselX
            simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
              bind, Option.bind, pure, List.append_nil] at hselX
            obtain ⟨rfl, rfl⟩ := hselX
            cases hbrX with
            | matchValue hreadP hselP hbrP =>
              obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP.toEvalExpr
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
              obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
              simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
              obtain ⟨rfl, rfl⟩ := hpEq
              obtain ⟨pc, hstCell, _, _, _, hpcEnc⟩ := ramRel_get_cell hram₀ hgetCell htyCell
              cases hpcEnc with
              | free _ =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                  ↓reduceIte, bind, Option.bind, pure, List.append_nil] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrP.toEvalExpr)
              | @live rc pb mvBody _ _ hBody =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                  ↓reduceIte, bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                cases hbrP with
                | matchValue hscrutB hselB hbrB =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
                  cases hBody with
                  | shell _ _ _ =>
                    simp only [selectArm, MutPattern.bindings] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrB.toEvalExpr)
                  | arr _ _ _ _ _ _ _ _ _ =>
                    simp only [selectArm, MutPattern.bindings] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrB.toEvalExpr)
                  | @ctor _ idx entry fieldVals _ hNeArr hce har hCtorAr hClass hfl hfields =>
                    by_cases har2 : entry.arity = 2
                    · rw [har2] at hfl hselB
                      simp only [arityCtorName_two] at hselB
                      rcases pb with ⟨pbCtor, pfs⟩
                      dsimp only at hNeArr hce hCtorAr hfl hfields
                      have hfvLen : fieldVals.length = 2 := hfields.length_eq.symm.trans hfl
                      cases hfields with
                      | nil => simp at hfvLen
                      | @cons hd vHd pRest vRest hHd hRest =>
                        cases hRest with
                        | nil => simp at hfvLen
                        | @cons tl vTl pRest2 vRest2 hTl hRest2 =>
                          cases hRest2 with
                          | cons _ _ => simp at hfvLen
                          | nil =>
                            by_cases htag : ((consIdx : Nat) : F) = (idx : F)
                            · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                                htag, ↓reduceIte, bind, Option.bind, pure,
                                List.cons_append, List.nil_append, List.append_nil] at hselB
                              obtain ⟨rfl, rfl⟩ := hselB
                              obtain ⟨eCons, hConsCe, heConsAr⟩ := hpins.hConsEntry
                              have hconsLt : consIdx < rcLimit :=
                                lt_trans (ctorEntry?_idx_lt hConsCe) rt.ctorsSmall
                              have hidxLt : idx < rcLimit :=
                                lt_trans (ctorEntry?_idx_lt hce) rt.ctorsSmall
                              have hidxEq : consIdx = idx := smallCast_rc_inj sc hconsLt hidxLt htag
                              subst hidxEq
                              have hkeyEq : pbCtor.key = consC.key :=
                                ctorKey_eq_of_ctorEntry?_same_idx hce hConsCe
                              obtain ⟨hcOfKey, hcFields⟩ := hcS a rc ⟨pbCtor, [hd, tl]⟩ hstCell
                              have hpbCtor : pbCtor = consC := by
                                have h1 := hcOfKey hNeArr
                                rw [hkeyEq, hpins.hConsOfKey, Option.some.injEq] at h1
                                exact h1.symm
                              cases hbrB with
                              | @letValue _ _ _ _ _ _ midInc _ _ _ hinc hpatInc hrest1 =>
                                obtain ⟨vInc1, _, _, _, hvHd, hv1, hfnInc⟩ :=
                                  evalExpr_call2_inv hinc.toEvalExpr
                                obtain ⟨hvHdEq, rfl⟩ := evalExpr_var_eq hvHd rfl
                                subst vInc1
                                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                                rcases midInc with ⟨h1, r1⟩
                                obtain ⟨rfl, _, st1, hinc1, hf1, hram1⟩ :=
                                  rt_rc_inc_spec sc rt hfnInc hram₀ hHd (by unfold rcLimit; omega)
                                simp only [MutPattern.bindings, Option.some.injEq] at hpatInc
                                subst hpatInc
                                have hdDisj1 : SliceDisjoint st1 cA r1 dB dC :=
                                  hf1.sliceDisjoint hdDisj
                                cases hrest1 with
                                | @letValue _ _ _ _ _ _ midW _ _ _ hwrite hpatW hrec =>
                                  obtain ⟨tW, bW, lW, idxW, _, _, valW, afterW, _, hsW, hiW, hvW,
                                    hidxWB, hidxIn, _, _, _, _, hmidW⟩ :=
                                    evalExpr_sliceWrite_inv hwrite.toEvalExpr
                                  obtain ⟨hswEq, rfl⟩ := evalExpr_var_eq hsW rfl
                                  simp only [MutValue.mutSlice.injEq] at hswEq
                                  obtain ⟨htW, hbW, hlW⟩ := hswEq; subst tW bW lW
                                  obtain ⟨hiwEq, rfl⟩ := evalExpr_var_eq hiW rfl
                                  simp only [MutValue.field.injEq] at hiwEq
                                  have hiwNat : idxW = ii :=
                                    smallCast_slice_eq_rc sc hidxWB (by omega) hiwEq
                                  subst idxW
                                  obtain ⟨hvWEq, rfl⟩ := evalExpr_var_eq hvW rfl
                                  subst valW
                                  cases hmidW
                                  simp only [MutPattern.bindings, Option.some.injEq] at hpatW
                                  subst hpatW
                                  have ⟨hram2, hdDisj2⟩ :=
                                    ramRel_write_fresh_slice (val := vHd) hram1 hdDisj1 hidxIn
                                  cases hrec with
                                  | call hargsRec _ hspecRec =>
                                    cases hargsRec with
                                    | cons ha1 hr1 =>
                                      cases hr1 with
                                      | cons ha2 hr2 =>
                                        cases hr2 with
                                        | cons ha3 hnil =>
                                          cases hnil
                                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                                          obtain ⟨x1, x2, _, hx1, hx2, hop⟩ :=
                                            evalExpr_binary_inv ha3.toEvalExpr
                                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                                          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
                                          simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
                                          have haddI : (ii : F) + ((1 : Nat) : F) = ((ii + 1 : Nat) : F) := by
                                            push_cast; ring
                                          rw [haddI] at hspecRec
                                          have hcTl : PhysVal.canonicalCtor ctors tl :=
                                            hcFields tl (by simp)
                                          have hcS1 : PhysState.canonicalCtors ctors st1 :=
                                            hf1.canonicalCtors hcS
                                          obtain ⟨hHA, hresA, fuel, ys, st', hys1, hfitYs, hincYs,
                                            hfRec, hramA, hdDisjA, hwritten⟩ :=
                                            hspecRec rfl _ tl dB dC (ii + 1) st1 cA cC rfl hram2 hTl
                                              hcTl hcS1 hdDisj2 hdCLt (by omega)
                                          have hys0 : PhysVal.asListAux nilC consC st₀ fuel tl = some ys :=
                                            asListAux_of_same_live_bodies hf1.2.2.2.1 fuel tl ys hys1
                                          have hconsNeNil : consC ≠ nilC := by
                                            intro heq
                                            have h1 := hpins.hConsCArity
                                            rw [heq, hpins.hNilCArity] at h1
                                            omega
                                          have hf2 : RcIncSliceFrame st1 st1 cA
                                              (dB + ii) (dB + ii + (hd :: ys).length)
                                              r1 (r1.set (dB + ii) vHd) :=
                                            RcIncSliceFrame.set_fresh_slice hdDisj1 hidxIn
                                              (by omega) (by simp)
                                          have hf12 : RcIncSliceFrame st₀ st1 cA
                                              (dB + ii) (dB + ii + (hd :: ys).length)
                                              rB (r1.set (dB + ii) vHd) :=
                                            (RcIncSliceFrame.of_rcIncFrame hf1).trans_sub hf2
                                              (le_refl _) (le_refl _)
                                          have hfAll : RcIncSliceFrame st₀ st' cA
                                              (dB + ii) (dB + ii + (hd :: ys).length) rB rA :=
                                            hf12.trans_sub hfRec (by omega) (by simp; omega)
                                          refine ⟨hHA, hresA, fuel + 1, hd :: ys, st', ?_,
                                            by simp; omega, by simp [PhysState.rcIncList, hinc1, hincYs],
                                            hfAll, hramA, hdDisjA, ?_⟩
                                          · simp [PhysVal.asListAux, hstCell, hpbCtor, hconsNeNil, hys0]
                                          · intro k hk
                                            cases k with
                                            | zero =>
                                              simp only [Nat.add_zero, List.getElem_cons_zero]
                                              have hne0 : dB + ii ≠ 0 := by have := hdDisj2.1; omega
                                              have hneHdr : ∀ b < st1.cells.length, dB + ii ≠ cA b :=
                                                fun b hb heq => hdDisj2.2.2.1 b hb ⟨by omega, by omega⟩
                                              have hout : ¬ (dB + (ii + 1) ≤ dB + ii ∧
                                                  dB + ii < dB + (ii + 1) + ys.length) := by omega
                                              refine ⟨vHd, ?_, hHd⟩
                                              rw [hfRec.2.1.2 (dB + ii) hne0 hneHdr hout,
                                                List.getElem?_set_self (by have := hdDisj1.2.1; dsimp only at *; omega)]
                                            | succ k' =>
                                              have hidxEq' : dB + (ii + (k' + 1)) = dB + ((ii + 1) + k') := by omega
                                              rw [hidxEq']
                                              simpa using hwritten k' (by simp at hk; omega)
                            · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                                htag, ↓reduceIte, bind, Option.bind] at hselB
                              obtain ⟨rfl, rfl⟩ := hselB
                              exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrB.toEvalExpr)
                    · have hne2 : "A2" ≠ arityCtorName entry.arity := by
                        intro heq; rw [← arityCtorName_two] at heq
                        exact har2 (arityCtorName_inj heq).symm
                      simp only [selectArm, MutPattern.bindings, hne2, and_false, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrB.toEvalExpr)
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasListFillInc] at hnone; cases hnone
  obtain ⟨hH, hres, fuel, xs, st', haux, hfit, hinc, hf, hram', hd', hw⟩ :=
    hall rfl mvXs pvXs dstBase dstCap i st cellAddr cellClass rfl
      hram henc hcanonV hcanonS hdisj hdstCapLt hiLe
  exact ⟨hH, hres, xs, st', asList_of_asListAux haux, hfit, hinc, hf, hram', hd', hw⟩

private def ArrToListLoopOk (ctors : List IxCC.Lam.CtorInfo)
    (consC : IxCC.Fir.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = rtArrToListLoopName →
  ∀ (base cap i : Nat) (pvAcc : PhysVal) (mvAcc : MutSourceValue F)
    (st : PhysState) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (elems : List PhysVal),
    args = [flPtr, .mutSlice valTy base cap, .field (i : F), mvAcc] →
    RamRel ctors st cellAddr cellClass s.2 →
    EncVal ctors cellAddr cellClass pvAcc mvAcc →
    0 < base → base + cap ≤ s.2.length →
    (∀ b < st.cells.length, ¬ (base ≤ cellAddr b ∧ cellAddr b < base + cap)) →
    i < rcLimit → i ≤ cap →
    (helLen : elems.length = i) →
    (∀ k (hk : k < i), ∃ v, s.2[base + k]? = some v ∧
      EncVal ctors cellAddr cellClass (elems[k]'(by omega)) v) →
    s'.1 = s.1 ∧
      ∃ pv' st' cellAddr' cellClass',
        st.allocListStep consC pvAcc elems.reverse = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' s'.2

/-- 13. Backward spec for `rt_arr_to_list_loop(fl, data, i, acc)`:
walks `data` backwards from `i` down to `0`, allocating `ObjBodyS::A2(consIdx, elem, acc)` cells
in `.small` and mirroring `HeapModel.PhysState.allocListStep` on `elems.reverse`. -/
theorem rt_arr_to_list_loop_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {base cap i : Nat} {pvAcc : PhysVal} {mvAcc : MutSourceValue F}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {elems : List PhysVal}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrToListLoopName
      [flPtr, .mutSlice valTy base cap, .field (i : F), mvAcc] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencAcc : EncVal ctors cellAddr cellClass pvAcc mvAcc)
    (hBasePos : 0 < base) (hBaseEnd : base + cap ≤ ram.length)
    (hNoHdr : ∀ b < st.cells.length, ¬ (base ≤ cellAddr b ∧ cellAddr b < base + cap))
    (hiLt : i < rcLimit) (hiCap : i ≤ cap)
    (helLen : elems.length = i)
    (hElems : ∀ k (hk : k < i), ∃ v, ram[base + k]? = some v ∧
      EncVal ctors cellAddr cellClass (elems[k]'(by omega)) v) :
    heap' = heap ∧
      ∃ pv' st' cellAddr' cellClass',
        st.allocListStep consC pvAcc elems.reverse = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hall : ArrToListLoopOk ctors consC rtArrToListLoopName
      [flPtr, .mutSlice valTy base cap, .field (i : F), mvAcc] (heap, ram) res (heap', ram') := by
    refine evalFn_strong_ind (ArrToListLoopOk ctors consC) ?_ hev
    intro fnName fnArgs locals body before' result after' hprep hbody
      hname bB cC ii pvA mvA st₀ cA cCl els hargs hram₀ hencA hbPos hbEnd hNoH hii hiC helL hEls
    subst hname hargs
    rcases before' with ⟨hB, rB⟩; rcases after' with ⟨hA, rA⟩
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasArrToListLoop] at hfn'; cases hfn'
      simp only [fn_arr_to_list_loop, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE,
        varE, litE, subE, valPSE, valPtrOfE, valPtrCtorOf, bodyArityE, objBodyEnumNameOf,
        arityCtorName_two, List.map_cons, List.map_nil, List.zip_cons_cons,
        List.zip_nil_right] at hbody
      cases hbody with
      | matchValue hscrutI hselI hbrI =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutI.toEvalExpr rfl
        cases ii with
        | zero =>
          simp only [selectArm, MutPattern.bindings, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hselI
          obtain ⟨rfl, rfl⟩ := hselI
          obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrI.toEvalExpr rfl
          cases hfin
          have helNil : els = [] := List.eq_nil_of_length_eq_zero helL
          subst helNil
          exact ⟨rfl, pvA, st₀, cA, cCl, rfl, .refl _ _, hencA, hram₀⟩
        | succ i1 =>
          have hne0 : ((0 : Nat) : F) ≠ ((i1 + 1 : Nat) : F) := by
            intro h0; have := (smallCast_rc_eq_zero sc hii).mp h0; omega
          simp only [selectArm, MutPattern.bindings] at hselI
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0)] at hselI
          simp only [Option.some.injEq, Prod.mk.injEq] at hselI
          obtain ⟨rfl, rfl⟩ := hselI
          cases hbrI with
          | @letValue _ _ _ _ _ _ midSub _ _ _ hsub hpatSub hrest1 =>
            obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hsub.toEvalExpr
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
            obtain ⟨rfl, hmidSub⟩ := evalExpr_literal_inv hx2
            cases hmidSub
            simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
            simp only [MutPattern.bindings, Option.some.injEq] at hpatSub
            subst hpatSub
            have hsubEq : ((i1 + 1 : Nat) : F) - ((1 : Nat) : F) = (i1 : F) := by
              rw [nat_cast_sub_one (by omega)]; simp
            rw [hsubEq] at hrest1
            cases hrest1 with
            | @letValue _ _ _ _ _ _ midRead _ _ _ hread hpatRead hrest2 =>
              obtain ⟨tR, bR, lR, idxR, _, hsR, hiR, hidxB, _, hgetElem, _⟩ :=
                evalExpr_sliceRead_inv hread.toEvalExpr
              obtain ⟨hsliceEq, rfl⟩ := evalExpr_var_eq hsR rfl
              simp only [MutValue.mutSlice.injEq] at hsliceEq
              obtain ⟨htR, hbR, hlR⟩ := hsliceEq; subst tR bR lR
              obtain ⟨hidxEq, hmidRead⟩ := evalExpr_var_eq hiR rfl
              simp only [MutValue.field.injEq] at hidxEq
              have hidxNat : idxR = i1 := smallCast_slice_eq_rc sc hidxB (by omega) hidxEq
              subst idxR; cases hmidRead
              simp only [MutPattern.bindings, Option.some.injEq] at hpatRead
              subst hpatRead
              obtain ⟨vLast, hvLastGet, hvLastEnc⟩ := hEls i1 (by omega)
              rw [hvLastGet, Option.some.injEq] at hgetElem; subst hgetElem
              cases hrest2 with
              | @letValue _ _ _ _ _ _ midInc _ _ _ hinc hpatInc hrest3 =>
                obtain ⟨vInc1, _, _, _, hvEl, hv1, hfnInc⟩ := evalExpr_call2_inv hinc.toEvalExpr
                obtain ⟨hvElEq, rfl⟩ := evalExpr_var_eq hvEl rfl
                subst vInc1
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                rcases midInc with ⟨h1, r1⟩
                obtain ⟨rfl, _, st1, hinc1, hf1, hram1⟩ :=
                  rt_rc_inc_spec sc rt hfnInc hram₀ hvLastEnc (by unfold rcLimit; omega)
                simp only [MutPattern.bindings, Option.some.injEq] at hpatInc
                subst hpatInc
                have hr1Slice : ∀ k < cC, r1[bB + k]? = rB[bB + k]? :=
                  hf1.2.1.slice_eq hbPos hNoH
                cases hrest3 with
                | @letValue _ _ _ _ _ _ midAlloc _ _ _ hallocWrap hpatAlloc hrec =>
                  obtain ⟨vPtr, halloc, rfl⟩ := evalExpr_construct1_inv hallocWrap.toEvalExpr
                  obtain ⟨_, _, _, _, hvFl, hvConsBody, hfnAlloc⟩ := evalExpr_call2_inv halloc
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                  obtain ⟨vIdx, vE, vA', _, _, hvIdx, hvE, hvA', rfl⟩ :=
                    evalExpr_construct3_inv hvConsBody
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvIdx
                  obtain ⟨hvEEq, rfl⟩ := evalExpr_var_eq hvE rfl
                  subst vE
                  obtain ⟨hvAEq, rfl⟩ := evalExpr_var_eq hvA' rfl
                  subst vA'
                  rcases midAlloc with ⟨h2, r2⟩
                  obtain ⟨eCons, hConsCe, heConsAr⟩ := hpins.hConsEntry
                  let pbCons : PhysBody :=
                    { ctor := consC, fields := [els[i1]'(by omega), pvA] }
                  have hfresh : BodyFreshForRam ctors st1 cA cCl r1 .small pbCons
                      (.construct objBodySEnumName "A2"
                        [.field (consIdx : F), vLast, mvA]) := by
                    simpa [objBodyEnumNameOf, arityCtorName_two, heConsAr] using
                      BodyFreshForRam.of_ctor (st := st1) (ram := r1) (sc := .small) (pb := pbCons)
                        hpins.hConsNeArr hConsCe (by omega)
                        (by rw [hpins.hConsCArity, heConsAr])
                        (by rw [heConsAr]; rfl) (by simp [pbCons, heConsAr])
                        (.cons hvLastEnc (.cons hencA .nil))
                  have hallocSpec := rt_alloc_cell_of_spec rt .small hfnAlloc hram1 hfresh
                  cases hst2 : st1.allocCell pbCons with
                  | mk aNode st2 =>
                    rw [hst2] at hallocSpec
                    obtain ⟨rfl, cA1, cCl1, hext1, _, _, _, hencNode, hpres1, hnewAddr1, hram2⟩ :=
                      hallocSpec
                    simp only [MutPattern.bindings, Option.some.injEq] at hpatAlloc
                    subst hpatAlloc
                    dsimp only at hbEnd
                    have hNoH2 : ∀ b < st2.cells.length, ¬ (bB ≤ cA1 b ∧ cA1 b < bB + cC) := by
                      intro b hb
                      rcases hnewAddr1 b hb with ⟨hb1, hEq, _⟩ | ⟨hEq, _⟩
                      · rw [hEq]; exact hNoH b (by rw [← hf1.1]; exact hb1)
                      · rw [hEq, hf1.2.1.1]; omega
                    have hr2Slice : ∀ k < cC, r2[bB + k]? = rB[bB + k]? := by
                      intro k hk
                      have h1 := hpres1.2 (bB + k) (by rw [hf1.2.1.1]; omega) (by omega) (by
                        intro b hb heq
                        exact hNoH b (by rw [← hf1.1]; exact hb) ⟨by omega, by omega⟩)
                      exact h1.trans (hr1Slice k hk)
                    cases hrec with
                    | call hargsRec _ hspecRec =>
                      cases hargsRec with
                      | cons ha1 hr1' =>
                        cases hr1' with
                        | cons ha2 hr2' =>
                          cases hr2' with
                          | cons ha3 hr3' =>
                            cases hr3' with
                            | cons ha4 hnil =>
                              cases hnil
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha3.toEvalExpr rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha4.toEvalExpr rfl
                              obtain ⟨hHA, pv', st', cA2, cCl2, hstepRec, hext2, hencRes, hramA⟩ :=
                                hspecRec rfl bB cC i1 (.ptr aNode) _ st2 cA1 cCl1 (els.take i1) rfl
                                  hram2 hencNode hbPos
                                  (by have := hpres1.1; rw [hf1.2.1.1] at this; dsimp only; omega)
                                  hNoH2 (by omega) (by omega)
                                  (by simp [helL])
                                  (fun k hk => by
                                    obtain ⟨vk, hvkGet, hvkEnc⟩ := hEls k (by omega)
                                    refine ⟨vk, ?_, by simpa using hvkEnc.mono hext1⟩
                                    rw [hr2Slice k (by omega)]
                                    simpa using hvkGet)
                              refine ⟨hHA, pv', st', cA2, cCl2, ?_, hext1.trans hext2, hencRes, hramA⟩
                              rw [reverse_eq_cons_take_reverse helL]
                              simp [PhysState.allocListStep, hinc1, pbCons, hst2, hstepRec]
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasArrToListLoop] at hnone; cases hnone
  exact hall rfl base cap i pvAcc mvAcc st cellAddr cellClass elems rfl
    hram hencAcc hBasePos hBaseEnd hNoHdr hiLt hiCap helLen hElems

end ListArrayLoopSpecs

end ListArrayLoops
/-! ## 8. Dynamic `MutSlice<Val>` Array Primitive Entry Specs (All 12 `ArrOp`s) -/

section ArrOpHelpers

private theorem ne_valPtrCtorOf_N (sc : SizeClass) : "N" ≠ valPtrCtorOf sc := by
  cases sc <;> decide

private theorem encVal_ptr_small {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {a : Nat}
    (hClass : cellClass a = .small) (hLive : 0 < cellAddr a) :
    EncVal (F := F) ctors cellAddr cellClass (.ptr a)
      (.construct valEnumName "PS" [cellPtrOf .small cellAddr a]) := by
  simpa [hClass, valPtrCtorOf] using
    EncVal.ptr (F := F) (ctors := ctors) (cellClass := cellClass) hLive

theorem physPvals_map_val : ∀ (xs : List PhysVal), physPvals (xs.map .val) = some xs
  | [] => rfl
  | x :: xs => by simp [physPvals, physPvals_map_val xs]

theorem asArr_arr0 (st : PhysState) :
    PhysVal.asArr st (.imm (.ctor0 (IxCC.Fir.arrInfo 0))) = some [] := by
  simp [PhysVal.asArr, IxCC.Fir.arrInfo]

theorem asArr_ptr_arr {st : PhysState} {a rc len : Nat} {pb : PhysBody}
    (hcell : st.cells[a]? = some (PhysCell.live rc pb))
    (hctor : pb.ctor = IxCC.Fir.arrInfo len) :
    PhysVal.asArr st (.ptr a) = some pb.fields := by
  simp [PhysVal.asArr, hcell, hctor, IxCC.Fir.arrInfo]

theorem freshArrBody_of_slice {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ram : MutRam F}
    {base cap len : Nat} {elems : List PhysVal}
    (hdisj : SliceDisjoint st cellAddr ram base cap)
    (hLenPos : 1 ≤ len) (hLenLeCap : len ≤ cap) (hCapLt : cap < rcLimit)
    (hLenEq : elems.length = len)
    (hElems : ∀ j (hj : j < len),
      ∃ v, ram[base + j]? = some v ∧ EncVal ctors cellAddr cellClass (elems[j]'(by omega)) v)
    (hPad : ∀ j, len ≤ j → j < cap →
      ∃ v, ram[base + j]? = some v ∧ v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) :
    BodyFreshForRam ctors st cellAddr cellClass ram .small (physArrBody elems)
      (.construct objBodySEnumName "Arr" [.field (len : F), .mutSlice valTy base cap]) := by
  refine BodyFreshForRam.of_arr ?_ hdisj
  refine .arr (by simp [physArrBody, hLenEq]) hLenPos hLenLeCap hCapLt
    (by simp [physArrBody, hLenEq]) hdisj.1 hdisj.2.1
    (fun j hj => by simpa [physArrBody] using hElems j hj) ?_
  intro j hj
  by_cases hlt : j < len
  · obtain ⟨v, hv, henc⟩ := hElems j hlt
    exact ⟨v, hv, encVal_type henc, encVal_wellFormed henc⟩
  · exact hPad j (by omega) hj

theorem list_take_append_drop_succ_len {α : Type} (xs : List α) {idx : Nat} (h : idx < xs.length) :
    (xs.take idx ++ xs.drop (idx + 1)).length = xs.length - 1 := by
  simp [List.length_take, List.length_drop]; omega

theorem extractList_eq_drop_take_min {α : Type} (xs : List α) (start stop : Nat) :
    IxCC.Src.ArraySpec.extractList xs start stop =
      (xs.drop (min start xs.length)).take (min stop xs.length - min start xs.length) := by
  unfold IxCC.Src.ArraySpec.extractList
  by_cases hs : start ≤ xs.length
  · simp [Nat.min_eq_left hs]
  · have hge : xs.length ≤ start := by omega
    have hdrop1 : xs.drop start = [] := List.drop_eq_nil_of_le hge
    have hzero : min stop xs.length - min start xs.length = 0 := by omega
    simp [hdrop1, hzero]

theorem extractList_length {α : Type} (xs : List α) (start stop : Nat) :
    (IxCC.Src.ArraySpec.extractList xs start stop).length =
      min stop xs.length - min start xs.length := by
  rw [extractList_eq_drop_take_min]
  simp only [List.length_take, List.length_drop]
  omega

theorem extractList_getElem {α : Type} (xs : List α) (start stop k : Nat)
    (hk : k < min stop xs.length - min start xs.length) :
    (IxCC.Src.ArraySpec.extractList xs start stop)[k]'(by rw [extractList_length]; exact hk) =
      xs[min start xs.length + k]'(by omega) := by
  simp [extractList_eq_drop_take_min]

theorem copySliceList_eq_three_pieces {α : Type}
    (src : List α) (srcOff : Nat) (dest : List α) (destOff len : Nat) :
    let s0 := min srcOff src.length
    let n := min len (src.length - s0)
    let d0 := min destOff dest.length
    IxCC.Src.ArraySpec.copySliceList src srcOff dest destOff len =
      dest.take d0 ++ (src.drop s0).take n ++ dest.drop (d0 + n) := by
  dsimp only
  unfold IxCC.Src.ArraySpec.copySliceList
  have h1 : IxCC.Src.ArraySpec.extractList dest 0 destOff = dest.take (min destOff dest.length) := by
    simp [IxCC.Src.ArraySpec.extractList]
  have h2 : IxCC.Src.ArraySpec.extractList src srcOff (srcOff + len) =
      (src.drop (min srcOff src.length)).take (min len (src.length - min srcOff src.length)) := by
    rw [extractList_eq_drop_take_min]
    congr 1; omega
  have h3 : IxCC.Src.ArraySpec.extractList dest (destOff + min len (src.length - srcOff)) dest.length =
      dest.drop (min destOff dest.length + min len (src.length - min srcOff src.length)) := by
    unfold IxCC.Src.ArraySpec.extractList
    have hsub : src.length - srcOff = src.length - min srcOff src.length := by omega
    rw [hsub]
    by_cases hd : destOff ≤ dest.length
    · rw [Nat.min_eq_left hd, Nat.min_self]
      exact List.take_of_length_le (by simp)
    · have hge1 : dest.length ≤ destOff + min len (src.length - min srcOff src.length) := by omega
      have hge2 : dest.length ≤ min destOff dest.length + min len (src.length - min srcOff src.length) := by omega
      rw [List.drop_eq_nil_of_le hge1, List.drop_eq_nil_of_le hge2]
      simp
  rw [h1, h2, h3]

section ArrOpSpecs

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
private theorem constant_eq_field_of_type_u32 {c : MutConstant F}
    (ht : c.type = .field) : ∃ x : F, c = .field x := by
  cases c with
  | field x => exact ⟨x, rfl⟩
  | tuple _ | construct _ _ _ => simp [MutValue.type] at ht
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | mutSlice _ b _ => exact Empty.elim b

omit [Field F] [DecidableEq F] in
private theorem constant_toValue_tuple2_u32 {decls : MutDeclarations} {c : MutConstant F}
    (hwt : c.WellTyped decls (.tuple [.field, .field])) :
    ∃ x1 x2 : F, c.toValue = (.tuple [.field x1, .field x2] : MutSourceValue F) := by
  simp only [MutValue.WellTyped, MutValue.hasType, Bool.and_eq_true, decide_eq_true_eq] at hwt
  cases c with
  | field _ | construct _ _ _ => simp [MutValue.type] at hwt
  | ptr _ a => exact Empty.elim a
  | mutPtr _ a => exact Empty.elim a
  | mutSlice _ b _ => exact Empty.elim b
  | tuple cs =>
    rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩
    all_goals try (simp [MutValue.type] at hwt; done)
    simp only [MutValue.type, MutTy.tuple.injEq, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hwt
    obtain ⟨x1, rfl⟩ := constant_eq_field_of_type_u32 hwt.1.1
    obtain ⟨x2, rfl⟩ := constant_eq_field_of_type_u32 hwt.1.2
    exact ⟨x1, x2, by simp [MutConstant.toValue, MutValue.mapAddress]⟩

private theorem evalFn_eq_store {prog : MutProgram F} {name : String} {args : List (MutSourceValue F)}
    {s s' : MutStore F} {res : MutSourceValue F} {P : MutSourceValue F → Prop}
    (hspec : ∀ {h h' r r' v}, EvalFn prog name args (h, r) v (h', r') → h' = h ∧ r' = r ∧ P v)
    (hev : EvalFn prog name args s res s') : s' = s ∧ P res := by
  rcases s with ⟨h, r⟩; rcases s' with ⟨h', r'⟩
  obtain ⟨rfl, rfl, hp⟩ := hspec hev
  exact ⟨rfl, hp⟩

private theorem evalExpr_hint2_u32_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ch n1 n2 : String} {key body : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.letValue (.tuple [.bind n1, .bind n2]) (.hint (.tuple [.field, .field]) key ch) body) s res s')
    (hkey : ∀ v mid, EvalExpr prog locals key s v mid → mid = s) :
    ∃ x1 x2 : F,
      EvalExpr prog ((n1, .field x1) :: (n2, .field x2) :: locals) body s res s' := by
  cases h with
  | letValue hhint hpat hrest =>
    cases hhint with
    | hint hk hwt =>
      have hm := hkey _ _ hk
      subst hm
      obtain ⟨x1, x2, hval⟩ := constant_toValue_tuple2_u32 hwt
      rw [hval] at hpat
      simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      exact ⟨x1, x2, hrest⟩

/-- Soundness of `p_blt31` when the left operand is any 32-bit limb `< 2^32` and the right
operand is `< 2^31` (no modular wraparound since `2^32 + 2^31 + 1 < 2^63 = castBound`). -/
private theorem p_blt31_sound_u32_left
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {a b : Nat} (ha : a < limbLimit) (hb : b < rcLimit)
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog "p_blt31" [.field (a : F), .field (b : F)] (heap, ram) res (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
      res = .field ((PrimSpec.boolToNat (decide (a < b)) : Nat) : F) := by
  have hbody := evalFn_fn_inv (rt.hasPrims.hasFn PrimSpec.pBlt31 (by simp [PrimSpec.primFunctions])) hev
  simp only [PrimSpec.pBlt31, MutFunction.map, MutExpr.map, MutPattern.map, List.map_cons,
    List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  have hkeyPres : ∀ v mid,
      EvalExpr prog [("a", .field (a : F)), ("b", .field (b : F))]
        (.tuple [.var "a", .var "b"]) (heap, ram) v mid → mid = (heap, ram) := by
    intro v mid hk
    obtain ⟨_, _, _, h1, h2, _⟩ := evalExpr_tuple2_inv hk
    have hm1 := (evalExpr_var_inv h1).2; subst hm1
    exact (evalExpr_var_inv h2).2
  obtain ⟨lt, diff, hrest⟩ := evalExpr_hint2_u32_inv hbody hkeyPres
  obtain ⟨_, _, hcall, hmatch⟩ := evalExpr_seq_inv hrest
  obtain ⟨_, _, hvd, hf31⟩ := evalExpr_call1_inv hcall
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvd rfl
  obtain ⟨rfl, rfl, _, d, hd, rfl⟩ := PrimSpec.range31_sound rt.hasPrims hf31
  cases hmatch with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    simp only [selectArm, MutPattern.bindings] at hsel
    by_cases hlt0 : ((0 : Nat) : F) = lt
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
      obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
      obtain ⟨r1, r2, _, hr1, hr2, hop⟩ := evalExpr_binary_inv hrx
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
      simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
      simp only [MutValue.field.injEq] at hxy
      have hnat : a = b + d := sc.inj
        (by unfold limbLimit PrimSpec.castBound at *; omega)
        (by unfold rcLimit PrimSpec.rcLimit PrimSpec.castBound at *; omega)
        (by push_cast; exact hxy)
      obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
      cases hst
      have hdec : decide (a < b) = false := decide_eq_false (by omega)
      exact ⟨rfl, rfl, by simp [hdec, PrimSpec.boolToNat]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt0)] at hsel
      by_cases hlt1 : ((1 : Nat) : F) = lt
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt1)] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr
        obtain ⟨lx, rx, _, hlx, hrx, hxy, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlx rfl
        obtain ⟨r1, r2, _, hr1, hr2, hop1⟩ := evalExpr_binary_inv hrx
        obtain ⟨r11, r12, _, hr11, hr12, hop11⟩ := evalExpr_binary_inv hr1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr11 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hr12
        simp only [evalBinOp, Except.ok.injEq] at hop11; subst hop11
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr2 rfl
        simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
        simp only [MutValue.field.injEq] at hxy
        have hnat : b = a + 1 + d := sc.inj
          (by unfold rcLimit PrimSpec.castBound at *; omega)
          (by unfold limbLimit PrimSpec.rcLimit PrimSpec.castBound at *; omega)
          (by push_cast; simpa using hxy)
        obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hret
        cases hst
        have hdec : decide (a < b) = true := decide_eq_true (by omega)
        exact ⟨rfl, rfl, by simp [hdec, PrimSpec.boolToNat]⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1)] at hsel
        cases hsel

/-- Backward spec for the inline `clampU64ToLenE` expression used in `fn_arr_extract` and
`fn_arr_copy_slice`: evaluates to `min x len < rcLimit` without modifying heap or RAM. -/
private theorem evalExpr_clampU64ToLen_inv
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat} {xLoVar xHiVar lenVar : String}
    {xLo xHi : F} {x len : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((MutExpr.matchValue (.call "p_blt" [varE xLoVar, varE xHiVar, varE lenVar, litE 0]) [
        (.literal 1, varE xLoVar),
        (.wildcard, varE lenVar)
      ]).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hxLo : locals.find? (·.1 == xLoVar) = some (xLoVar, .field xLo))
    (hxHi : locals.find? (·.1 == xHiVar) = some (xHiVar, .field xHi))
    (hlen : locals.find? (·.1 == lenVar) = some (lenVar, .field (len : F)))
    (hx : PrimSpec.U64Val xLo xHi x)
    (hlenLt : len < rcLimit) :
    heap' = heap ∧ ram' = ram ∧ res = .field ((min x len : Nat) : F) := by
  simp only [MutExpr.map, MutPattern.map, varE, litE, List.map_cons, List.map_nil] at hev
  cases hev with
  | matchValue hscrut hsel hbr =>
    obtain ⟨_, _, _, _, _, _, _, _, hv1, hv2, hv3, hv4, hfnBlt⟩ := evalExpr_call4_inv hscrut
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hxLo
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hxHi
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 hlen
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv4
    have hlenU64 : PrimSpec.U64Val (len : F) ((0 : Nat) : F) len := by
      have := PrimSpec.U64Val.of_lt_limb (F := F) (n := len) (by unfold rcLimit at *; omega)
      simpa using this
    obtain ⟨rfl, rfl, hresBlt, _⟩ := PrimSpec.p_blt_sound rt.hasPrims sc hx hlenU64 hfnBlt
    subst hresBlt
    by_cases hlt : x < len
    · have hdec : decide (x < len) = true := decide_eq_true hlt
      simp only [hdec, PrimSpec.boolToNat, ↓reduceIte, selectArm, MutPattern.bindings,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbr hxLo
      cases hfin
      have hxMod : x % 2 ^ 32 = x := Nat.mod_eq_of_lt (by unfold rcLimit at *; omega)
      have hxLoEq : xLo = (x : F) := by rw [hx.2.1, hxMod]
      rw [hxLoEq, Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact ⟨rfl, rfl, rfl⟩
    · have hdec : decide (x < len) = false := decide_eq_false hlt
      have h1ne0 : ((1 : Nat) : F) ≠ ((0 : Nat) : F) := by simp
      simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
        selectArm, MutPattern.bindings] at hsel
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1ne0)] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbr hlen
      cases hfin
      rw [Nat.min_eq_right (by omega)]
      exact ⟨rfl, rfl, rfl⟩

/-- 14. Backward spec for `rt_arr_empty(cap)`. -/
theorem rt_arr_empty_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvCap : PhysVal} {mvCap : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrEmptyName [mvCap] (heap, ram) res (heap', ram'))
    (henc : EncVal ctors cellAddr cellClass pvCap mvCap) :
    heap' = heap ∧ ram' = ram ∧
      (∀ lc, st.evalArr 0 .empty [pvCap] lc =
        some (.imm (.ctor0 (IxCC.Fir.arrInfo 0)), st)) ∧
      EncVal ctors cellAddr cellClass (.imm (.ctor0 (IxCC.Fir.arrInfo 0))) res := by
  have hfnBody := evalFn_fn_inv rt.hasArrEmpty hev
  simp only [fn_arr_empty, MutFunction.map, MutExpr.map, MutPattern.map, varE, valArr0E, pValN,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    cases henc with
    | @nat n lo hi hU64 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        bind, Option.bind, pure, List.append_nil, Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbr
      cases hfin
      refine ⟨rfl, rfl, fun lc => ?_, .arr0⟩
      simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asNat, physPvals,
        PhysState.placeArr, PhysState.placeEmpty, IxCC.Own.Plain.arrSig, physConsumedVals,
        PhysState.rcDecList]
    | erased | ctor0 _ _ _ _ | arr0 =>
      simp only [selectArm, MutPattern.bindings] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact False.elim (trapValE_impossible hbr)
    | ptr _ =>
      simp only [selectArm, MutPattern.bindings, ne_valPtrCtorOf_N, and_false, ↓reduceIte] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact False.elim (trapValE_impossible hbr)

/-- 15. Backward spec for `rt_arr_replicate(fl, n, v)`:
dispatches cleanly to `evalArr` (`n = 0`), `simHeap_replicate_one_opt_backward` (`n = 1`),
and `simHeap_replicate_opt_backward` (`2 ≤ n`). -/
theorem rt_arr_replicate_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvN pvV : PhysVal} {mvN mvV : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrReplicateName [flPtr, mvN, mvV] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencN : EncVal ctors cellAddr cellClass pvN mvN)
    (hencV : EncVal ctors cellAddr cellClass pvV mvV) :
    heap' = heap ∧
      ∃ (n : Nat) (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        pvN = .imm (.lit (.nat n)) ∧ n < rcLimit ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' ∧
        ((n = 0 ∧ ∃ fuel, ∀ lc, st.evalArr fuel .replicate [pvN, pvV] lc = some (pv', st')) ∨
         (n = 1 ∧ ∃ a, pv' = .ptr a ∧ st.allocCell (physArrBody [pvV]) = (a, st')) ∨
         (2 ≤ n ∧ ∃ st₁ a, st.rcInc pvV (n - 1) = some st₁ ∧
           pv' = .ptr a ∧ st₁.allocCell (physArrBody (List.replicate n pvV)) = (a, st'))) := by
  have hfnBody := evalFn_fn_inv rt.hasArrReplicate hev
  simp only [fn_arr_replicate, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE,
    litE, subE, bodyArrE, valArr0E, valPSE, valPtrOfE, valPtrCtorOf, pValN, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutN hselN hbrN =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutN rfl
    cases hencN with
    | erased | ctor0 _ _ _ _ | arr0 =>
      simp only [selectArm, MutPattern.bindings] at hselN
      obtain ⟨rfl, rfl⟩ := hselN
      exact False.elim (trapValE_impossible hbrN)
    | ptr _ =>
      simp only [selectArm, MutPattern.bindings, ne_valPtrCtorOf_N, and_false, ↓reduceIte] at hselN
      obtain ⟨rfl, rfl⟩ := hselN
      exact False.elim (trapValE_impossible hbrN)
    | @nat n nLo nHi hU64 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        bind, Option.bind, pure, List.cons_append, List.nil_append,
        Option.some.injEq, Prod.mk.injEq] at hselN
      obtain ⟨rfl, rfl⟩ := hselN
      cases hbrN with
      | matchValue hscrutHi hselHi hbrHi =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutHi rfl
        by_cases hhi0 : ((0 : Nat) : F) = nHi
        · simp only [selectArm, MutPattern.bindings] at hselHi
          rw [ite_eq_left_of_eq_true _ _ (eq_true hhi0)] at hselHi
          simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
          obtain ⟨rfl, rfl⟩ := hselHi
          have hdiv0 : n / 2 ^ 32 = 0 := by
            have h1 : ((0 : Nat) : F) = ((n / 2 ^ 32 : Nat) : F) := hhi0.trans hU64.2.2
            exact (smallCast_limb_inj sc (by unfold limbLimit; omega) hU64.hi_lt h1).symm
          have hnLimb : n < 2 ^ 32 := by omega
          have hnLoEq : nLo = (n : F) := by rw [hU64.2.1, Nat.mod_eq_of_lt hnLimb]
          obtain ⟨_, midR, hcallR31, hmatchLo⟩ := evalExpr_seq_inv hbrHi
          obtain ⟨_, _, hvLo, hfnR31⟩ := evalExpr_call1_inv hcallR31
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
          rcases midR with ⟨hR, rR⟩
          obtain ⟨hhR, hrR, _, n', hn'Lt, hnLoEq'⟩ := PrimSpec.range31_sound rt.hasPrims hfnR31
          subst hR rR
          have hnEq : n = n' :=
            smallCast_limb_inj sc hnLimb (by unfold PrimSpec.rcLimit limbLimit at *; omega)
              (hnLoEq.symm.trans hnLoEq')
          subst hnEq
          have hnRc : n < rcLimit := by unfold PrimSpec.rcLimit rcLimit at *; omega
          cases hmatchLo with
          | matchValue hscrutLo hselLo hbrLo =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLo rfl
            rw [hnLoEq] at hselLo
            by_cases hn0 : n = 0
            · subst hn0
              simp only [selectArm, MutPattern.bindings, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hselLo
              obtain ⟨rfl, rfl⟩ := hselLo
              obtain ⟨_, midDec, hcallDec, hretArr0⟩ := evalExpr_seq_inv hbrLo
              obtain ⟨_, _, _, _, hvFl, hvV, hfnDec⟩ := evalExpr_call2_inv hcallDec
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvV rfl
              rcases midDec with ⟨h1, r1⟩
              obtain ⟨rfl, _, fuel, st1, hdec1, _, hram1⟩ := rt_rc_dec_spec sc rt hfnDec hram hencV
              obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hretArr0
              cases hfin
              refine ⟨rfl, 0, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st1, cellAddr, cellClass, rfl, hnRc,
                .refl _ _, .arr0, hram1, Or.inl ⟨rfl, fuel, fun lc => ?_⟩⟩
              simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asNat, physPvals,
                PhysState.placeArr, PhysState.placeEmpty, IxCC.Own.Plain.arrSig, physConsumedVals, hdec1]
            · have h0ne : ((0 : Nat) : F) ≠ (n : F) := fun h0 =>
                hn0 ((smallCast_rc_eq_zero sc hnRc).mp h0)
              by_cases hn1 : n = 1
              · subst hn1
                simp only [selectArm, MutPattern.bindings, h0ne, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at hselLo
                obtain ⟨rfl, rfl⟩ := hselLo
                obtain ⟨vData, midAlloc, hallocSlice, hcallAlloc⟩ := evalExpr_letBind_inv hbrLo
                obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB, rfl, hmidAlloc⟩ :=
                  evalExpr_allocSlice_inv hallocSlice
                obtain ⟨hvInitEq, rfl⟩ := evalExpr_var_eq hinit rfl; subst vInit
                obtain ⟨hlenEq, hmidE⟩ := evalExpr_literal_inv hlenE; cases hmidE
                simp only [MutValue.field.injEq] at hlenEq
                have hlenNat : lenAlloc = 1 :=
                  smallCast_slice_eq_rc sc hlenB (by unfold rcLimit; omega) hlenEq
                subst lenAlloc
                have h1ne0 : (1 : Nat) ≠ 0 := by omega
                simp only [h1ne0, ↓reduceIte, encVal_type hencV] at hcallAlloc
                rw [hmidAlloc] at hcallAlloc
                have ⟨hram1, hdisj1⟩ := ramRel_allocSlice hram mvV 1
                have hfresh : BodyFreshForRam ctors st cellAddr cellClass (ram ++ List.replicate 1 mvV) .small
                    (physArrBody [pvV])
                    (.construct objBodySEnumName "Arr"
                      [.field ((1 : Nat) : F), .mutSlice valTy ram.length 1]) := by
                  refine freshArrBody_of_slice hdisj1 (le_refl 1) (le_refl 1)
                    (by unfold rcLimit; omega) rfl ?_ (fun _ h1 h2 => by omega)
                  intro j hj
                  have hj0 : j = 0 := by omega
                  subst hj0
                  exact ⟨mvV, by simp, hencV⟩
                obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvL
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hram1 hfresh
                cases hst' : st.allocCell (physArrBody [pvV]) with
                | mk aNew st' =>
                  rw [hst'] at halloc
                  obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram'⟩ := halloc
                  exact ⟨rfl, 1, .ptr aNew, st', cellAddr', cellClass', rfl, hnRc, hext, hencRes, hram',
                    Or.inr (Or.inl ⟨rfl, aNew, rfl, rfl⟩)⟩
              · have h1ne : ((1 : Nat) : F) ≠ (n : F) := fun h1 =>
                  hn1 ((smallCast_rc_eq_one sc hnRc).mp h1)
                have hnGe2 : 2 ≤ n := by omega
                simp only [selectArm, MutPattern.bindings] at hselLo
                rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne),
                  ite_eq_right_of_eq_false _ _ (eq_false h1ne)] at hselLo
                simp only [Option.some.injEq, Prod.mk.injEq] at hselLo
                obtain ⟨rfl, rfl⟩ := hselLo
                obtain ⟨_, midInc, hcallInc, hrest1⟩ := evalExpr_seq_inv hbrLo
                obtain ⟨vInc1, _, _, _, hvV, hvSub, hfnInc⟩ := evalExpr_call2_inv hcallInc
                obtain ⟨hvVEq, rfl⟩ := evalExpr_var_eq hvV rfl
                subst vInc1
                obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hvSub
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
                simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
                rw [hnLoEq, nat_cast_sub_one (by omega)] at hfnInc
                rcases midInc with ⟨h1, r1⟩
                obtain ⟨rfl, _, st1, hinc1, _, hram1⟩ :=
                  rt_rc_inc_spec sc rt hfnInc hram hencV (by omega)
                obtain ⟨vData, midAlloc, hallocSlice, hcallAlloc⟩ := evalExpr_letBind_inv hrest1
                obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB, rfl, hmidAlloc⟩ :=
                  evalExpr_allocSlice_inv hallocSlice
                obtain ⟨hvInitEq, rfl⟩ := evalExpr_var_eq hinit rfl; subst vInit
                obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                rw [hnLoEq] at hlenEq
                simp only [MutValue.field.injEq] at hlenEq
                have hlenNat : lenAlloc = n := smallCast_slice_eq_rc sc hlenB hnRc hlenEq
                subst lenAlloc
                simp only [hn0, ↓reduceIte, encVal_type hencV] at hcallAlloc
                rw [hmidAlloc] at hcallAlloc
                have ⟨hram2, hdisj2⟩ := ramRel_allocSlice hram1 mvV n
                have hfresh : BodyFreshForRam ctors st1 cellAddr cellClass (r1 ++ List.replicate n mvV) .small
                    (physArrBody (List.replicate n pvV))
                    (.construct objBodySEnumName "Arr"
                      [.field (n : F), .mutSlice valTy r1.length n]) := by
                  refine freshArrBody_of_slice hdisj2 (by omega) (le_refl n) hnRc
                    (by simp) ?_ (fun _ h1 h2 => by omega)
                  intro j hj
                  refine ⟨mvV, ?_, by simpa using hencV⟩
                  rw [List.getElem?_append_right (by omega)]
                  simp [hj]
                obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
                obtain ⟨hvLEq, rfl⟩ := evalExpr_var_eq hvL rfl; rw [hnLoEq] at hvLEq; subst vL
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hram2 hfresh
                cases hst' : st1.allocCell (physArrBody (List.replicate n pvV)) with
                | mk aNew st' =>
                  rw [hst'] at halloc
                  obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram'⟩ := halloc
                  exact ⟨rfl, n, .ptr aNew, st', cellAddr', cellClass', rfl, hnRc, hext, hencRes, hram',
                    Or.inr (Or.inr ⟨hnGe2, st1, aNew, hinc1, rfl, hst'⟩)⟩
        · simp only [selectArm, MutPattern.bindings] at hselHi
          rw [ite_eq_right_of_eq_false _ _ (eq_false hhi0)] at hselHi
          simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
          obtain ⟨rfl, rfl⟩ := hselHi
          exact False.elim (trapValE_impossible hbrHi)

/-- 16. Backward spec for `rt_arr_size(a)`. -/
theorem rt_arr_size_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvA : PhysVal} {mvA : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrSizeName [mvA] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncVal ctors cellAddr cellClass pvA mvA) :
    heap' = heap ∧ ram' = ram ∧
      ∃ pv', (∀ lc, st.evalArr 0 .size [pvA] lc = some (pv', st)) ∧
        EncVal ctors cellAddr cellClass pv' res := by
  have hfnBody := evalFn_fn_inv rt.hasArrSize hev
  simp only [fn_arr_size, MutFunction.map, MutExpr.map, MutPattern.map, varE, litE, valNE,
    pValArr0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pCellFreeOf, cellEnumNameOf, pBodyArr,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | nat _ | erased | ctor0 _ _ _ _ =>
      simp only [selectArm, MutPattern.bindings] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      exact False.elim (trapValE_impossible hbrA)
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨v1, v2, _, hv1, hv2, rfl⟩ := evalExpr_construct2_inv hbrA
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
      obtain ⟨rfl, hfin⟩ := evalExpr_literal_inv hv2
      cases hfin
      refine ⟨rfl, rfl, .imm (.lit (.nat 0)), fun lc => ?_,
        .nat (by simpa using (PrimSpec.U64Val.zero (F := F)))⟩
      simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0,
        IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList]
    | @ptr a hLive =>
      cases hClassA : cellClass a with
      | medium | large =>
        simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        exact False.elim (trapValE_impossible hbrA)
      | small =>
      simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      cases hbrA with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, _, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
        cases hpcEnc with
        | free _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (trapValE_impossible hbrP)
        | @live rc pb mvBody _ _ hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.cons_append, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
            cases hBody with
            | shell _ _ _ =>
              simp only [selectArm, MutPattern.bindings] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
              have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
              simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @arr _ len base cap hCtor _ hLenLeCap hCapLt hFieldsLen _ _ _ _ =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                ↓reduceIte, bind, Option.bind, pure, List.append_nil,
                Option.some.injEq, Prod.mk.injEq] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              obtain ⟨v1, v2, _, hv1, hv2, rfl⟩ := evalExpr_construct2_inv hbrB
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
              obtain ⟨rfl, hfin⟩ := evalExpr_literal_inv hv2
              cases hfin
              have hlenU64 : PrimSpec.U64Val (len : F) ((0 : Nat) : F) len := by
                have := PrimSpec.U64Val.of_lt_limb (F := F) (n := len) (by unfold rcLimit at *; omega)
                simpa using this
              refine ⟨rfl, rfl, .imm (.lit (.nat len)), fun lc => ?_, .nat hlenU64⟩
              simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                asArr_ptr_arr hstCell hCtor, hFieldsLen, IxCC.Own.Plain.arrSig, physConsumedVals,
                PhysState.rcDecList]

/-- 17. Backward spec for `rt_arr_get(a, idx)` (O(1) borrowed element read). -/
theorem rt_arr_get_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvA pvIdx : PhysVal} {mvA mvIdx : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrGetName [mvA, mvIdx] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncVal ctors cellAddr cellClass pvA mvA)
    (hencIdx : EncVal ctors cellAddr cellClass pvIdx mvIdx) :
    heap' = heap ∧ ram' = ram ∧
      ∃ pv', (∀ lc, st.evalArr 0 .get [pvA, pvIdx] lc = some (pv', st)) ∧
        EncVal ctors cellAddr cellClass pv' res := by
  have hfnBody := evalFn_fn_inv rt.hasArrGet hev
  simp only [fn_arr_get, MutFunction.map, MutExpr.map, MutPattern.map, varE,
    pValPS, pValPtrOf, valPtrCtorOf, pValArr0, pValN, pCellLiveOf, pCellFreeOf, cellEnumNameOf, pBodyArr,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | nat _ | erased | ctor0 _ _ _ _ | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      exact False.elim (trapValE_impossible hbrA)
    | @ptr a hLive =>
      cases hClassA : cellClass a with
      | medium | large =>
        simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        exact False.elim (trapValE_impossible hbrA)
      | small =>
      simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      cases hbrA with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, _, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
        cases hpcEnc with
        | free _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (trapValE_impossible hbrP)
        | @live rc pb mvBody _ _ hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.cons_append, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
            cases hBody with
            | shell _ _ _ =>
              simp only [selectArm, MutPattern.bindings] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
              have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
              simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @arr _ len base cap hCtor _ hLenLeCap hCapLt hFieldsLen _ _ hElems _ =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              cases hbrB with
              | matchValue hscrutI hselI hbrI =>
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutI rfl
                cases hencIdx with
                | erased | ctor0 _ _ _ _ | arr0 =>
                  simp only [selectArm, MutPattern.bindings] at hselI
                  obtain ⟨rfl, rfl⟩ := hselI
                  exact False.elim (trapValE_impossible hbrI)
                | ptr _ =>
                  simp only [selectArm, MutPattern.bindings, ne_valPtrCtorOf_N, and_false, ↓reduceIte] at hselI
                  obtain ⟨rfl, rfl⟩ := hselI
                  exact False.elim (trapValE_impossible hbrI)
                | @nat idx iLo iHi hU64 =>
                  simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                    ↓reduceIte, bind, Option.bind, pure, List.cons_append, List.nil_append,
                    Option.some.injEq, Prod.mk.injEq] at hselI
                  obtain ⟨rfl, rfl⟩ := hselI
                  cases hbrI with
                  | matchValue hscrutHi hselHi hbrHi =>
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutHi rfl
                    by_cases hhi0 : ((0 : Nat) : F) = iHi
                    · simp only [selectArm, MutPattern.bindings] at hselHi
                      rw [ite_eq_left_of_eq_true _ _ (eq_true hhi0)] at hselHi
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
                      obtain ⟨rfl, rfl⟩ := hselHi
                      have hdiv0 : idx / 2 ^ 32 = 0 := by
                        have h1 : ((0 : Nat) : F) = ((idx / 2 ^ 32 : Nat) : F) := hhi0.trans hU64.2.2
                        exact (smallCast_limb_inj sc (by unfold limbLimit; omega) hU64.hi_lt h1).symm
                      have hidxLimb : idx < limbLimit := by unfold limbLimit; omega
                      have hiLoEq : iLo = (idx : F) := by
                        rw [hU64.2.1, Nat.mod_eq_of_lt (by unfold limbLimit at *; omega)]
                      cases hbrHi with
                      | matchValue hscrutBlt hselBlt hbrBlt =>
                        obtain ⟨_, _, _, _, hvLo, hvLen, hfnBlt⟩ := evalExpr_call2_inv hscrutBlt
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLen rfl
                        rw [hiLoEq] at hfnBlt
                        obtain ⟨rfl, hresBlt⟩ := evalFn_eq_store
                          (fun h => p_blt31_sound_u32_left sc rt hidxLimb (by omega) h) hfnBlt
                        subst hresBlt
                        by_cases hilt : idx < len
                        · have hdec : decide (idx < len) = true := decide_eq_true hilt
                          simp only [hdec, PrimSpec.boolToNat, ↓reduceIte, selectArm,
                            MutPattern.bindings, Option.some.injEq, Prod.mk.injEq] at hselBlt
                          obtain ⟨rfl, rfl⟩ := hselBlt
                          obtain ⟨tR, bR, lR, idxR, _, hsR, hiR, hidxB, _, hgetEl, _⟩ :=
                            evalExpr_sliceRead_inv hbrBlt
                          obtain ⟨hswEq, rfl⟩ := evalExpr_var_eq hsR rfl
                          simp only [MutValue.mutSlice.injEq] at hswEq
                          obtain ⟨rfl, rfl, rfl⟩ := hswEq
                          obtain ⟨hiEq, hfin⟩ := evalExpr_var_eq hiR rfl
                          cases hfin
                          rw [hiLoEq] at hiEq
                          simp only [MutValue.field.injEq] at hiEq
                          have hidxNat : idxR = idx :=
                            smallCast_slice_eq_rc sc hidxB (by omega) hiEq
                          subst idxR
                          obtain ⟨vIdx, hvIdxGet, hvIdxEnc⟩ := hElems idx hilt
                          rw [hvIdxGet, Option.some.injEq] at hgetEl; subst hgetEl
                          refine ⟨rfl, rfl, pb.fields[idx]'(by omega), fun lc => ?_, hvIdxEnc⟩
                          have hgetFld : (pb.fields.map PhysPVal.val)[idx]? =
                              some (.val (pb.fields[idx]'(by omega))) := by
                            simp [List.getElem?_eq_getElem (by omega : idx < pb.fields.length)]
                          simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                            PhysPVal.asNat, asArr_ptr_arr hstCell hCtor, hgetFld,
                            IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList]
                        · have hdec : decide (idx < len) = false := decide_eq_false hilt
                          have h1ne0 : ((1 : Nat) : F) ≠ ((0 : Nat) : F) := by simp
                          simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
                            selectArm, MutPattern.bindings] at hselBlt
                          rw [ite_eq_right_of_eq_false _ _ (eq_false h1ne0)] at hselBlt
                          simp only [Option.some.injEq, Prod.mk.injEq] at hselBlt
                          obtain ⟨rfl, rfl⟩ := hselBlt
                          exact False.elim (trapValE_impossible hbrBlt)
                    · simp only [selectArm, MutPattern.bindings] at hselHi
                      rw [ite_eq_right_of_eq_false _ _ (eq_false hhi0)] at hselHi
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
                      obtain ⟨rfl, rfl⟩ := hselHi
                      exact False.elim (trapValE_impossible hbrHi)

/-- 18. Backward spec for `rt_arr_set(fl, a, idx, v)`:
dispatches to `evalArr` (unique in-place `rc = 1`) and `simHeap_set_cow_decFirst_backward`
(shared copy-on-write `rc ≥ 2`). -/
theorem rt_arr_set_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvA pvIdx pvV : PhysVal}
    {mvA mvIdx mvV : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrSetName [flPtr, mvA, mvIdx, mvV] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncVal ctors cellAddr cellClass pvA mvA)
    (hencIdx : EncVal ctors cellAddr cellClass pvIdx mvIdx)
    (hencV : EncVal ctors cellAddr cellClass pvV mvV) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' ∧
        ((∃ fuel, ∀ lc, st.evalArr fuel .set [pvA, pvIdx, pvV] lc = some (pv', st')) ∨
         (∃ (a rc idx aNew fuel : Nat) (pb : PhysBody) (st₁ st₂ : PhysState),
           pvA = .ptr a ∧ pvIdx = .imm (.lit (.nat idx)) ∧
           st.cells[a]? = some (PhysCell.live (rc + 2) pb) ∧ pb.ctor.key = .arr ∧
           idx < pb.fields.length ∧
           st.rcIncList (pb.fields.take idx ++ pb.fields.drop (idx + 1)) = some st₁ ∧
           st₁.rcDecList fuel [.ptr a] = some st₂ ∧
           st₂.allocCell (physArrBody (pb.fields.set idx pvV)) = (aNew, st') ∧
           pv' = .ptr aNew)) := by
  have hfnBody := evalFn_fn_inv rt.hasArrSet hev
  simp only [fn_arr_set, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    addE, bodyArrE, valPSE, valPtrOfE, valEE, pValPS, pValPtrOf, valPtrCtorOf, pValArr0, pValN, pCellLiveOf, pCellFreeOf, cellEnumNameOf, pBodyArr,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | nat _ | erased | ctor0 _ _ _ _ | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      exact False.elim (trapValE_impossible hbrA)
    | @ptr a hLive =>
      cases hClassA : cellClass a with
      | medium | large =>
        simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        exact False.elim (trapValE_impossible hbrA)
      | small =>
      simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      cases hbrA with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, haLt, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
        cases hpcEnc with
        | free _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (trapValE_impossible hbrP)
        | @live rc pb mvBody hRcPos hRcLt hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.cons_append, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
            cases hBody with
            | shell _ _ _ =>
              simp only [selectArm, MutPattern.bindings] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
              have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
              simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @arr _ len base cap hCtor hLenPos hLenLeCap hCapLt hFieldsLen
                hBasePos hBaseEnd hElems hSlots =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              cases hbrB with
              | matchValue hscrutI hselI hbrI =>
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutI rfl
                cases hencIdx with
                | erased | ctor0 _ _ _ _ | arr0 =>
                  simp only [selectArm, MutPattern.bindings] at hselI
                  obtain ⟨rfl, rfl⟩ := hselI
                  exact False.elim (trapValE_impossible hbrI)
                | ptr _ =>
                  simp only [selectArm, MutPattern.bindings, ne_valPtrCtorOf_N, and_false, ↓reduceIte] at hselI
                  obtain ⟨rfl, rfl⟩ := hselI
                  exact False.elim (trapValE_impossible hbrI)
                | @nat idx iLo iHi hU64 =>
                  simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                    ↓reduceIte, bind, Option.bind, pure, List.cons_append, List.nil_append,
                    Option.some.injEq, Prod.mk.injEq] at hselI
                  obtain ⟨rfl, rfl⟩ := hselI
                  cases hbrI with
                  | matchValue hscrutHi hselHi hbrHi =>
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutHi rfl
                    by_cases hhi0 : ((0 : Nat) : F) = iHi
                    · simp only [selectArm, MutPattern.bindings] at hselHi
                      rw [ite_eq_left_of_eq_true _ _ (eq_true hhi0)] at hselHi
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
                      obtain ⟨rfl, rfl⟩ := hselHi
                      have hdiv0 : idx / 2 ^ 32 = 0 := by
                        have h1 : ((0 : Nat) : F) = ((idx / 2 ^ 32 : Nat) : F) := hhi0.trans hU64.2.2
                        exact (smallCast_limb_inj sc (by unfold limbLimit; omega) hU64.hi_lt h1).symm
                      have hidxLimb : idx < limbLimit := by unfold limbLimit; omega
                      have hiLoEq : iLo = (idx : F) := by
                        rw [hU64.2.1, Nat.mod_eq_of_lt (by unfold limbLimit at *; omega)]
                      cases hbrHi with
                      | matchValue hscrutBlt hselBlt hbrBlt =>
                        obtain ⟨_, _, _, _, hvLo, hvLen, hfnBlt⟩ := evalExpr_call2_inv hscrutBlt
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLen rfl
                        rw [hiLoEq] at hfnBlt
                        obtain ⟨rfl, hresBlt⟩ := evalFn_eq_store
                          (fun h => p_blt31_sound_u32_left sc rt hidxLimb (by omega) h) hfnBlt
                        subst hresBlt
                        by_cases hilt : idx < len
                        · have hdec : decide (idx < len) = true := decide_eq_true hilt
                          simp only [hdec, PrimSpec.boolToNat, ↓reduceIte, selectArm,
                            MutPattern.bindings, Option.some.injEq, Prod.mk.injEq] at hselBlt
                          obtain ⟨rfl, rfl⟩ := hselBlt
                          cases hbrBlt with
                          | matchValue hscrutRc hselRc hbrRc =>
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
                            have hne0 : ((0 : Nat) : F) ≠ (rc : F) := fun h0 => by
                              have := (smallCast_rc_eq_zero sc hRcLt).mp h0; omega
                            by_cases hrc1 : rc = 1
                            · subst hrc1
                              have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
                              simp only [selectArm, MutPattern.bindings, h0ne1, ↓reduceIte,
                                Option.some.injEq, Prod.mk.injEq] at hselRc
                              obtain ⟨rfl, rfl⟩ := hselRc
                              obtain ⟨vOld, midR, hreadOld, hrest1⟩ := evalExpr_letBind_inv hbrRc
                              obtain ⟨tR, bR, lR, idxR, _, hsR, hiR, hidxB, _, hgetOld, _⟩ :=
                                evalExpr_sliceRead_inv hreadOld
                              obtain ⟨hsREq, rfl⟩ := evalExpr_var_eq hsR rfl
                              simp only [MutValue.mutSlice.injEq] at hsREq
                              obtain ⟨htR, hbR, hlR⟩ := hsREq; subst tR bR lR
                              obtain ⟨hiREq, hmidR⟩ := evalExpr_var_eq hiR rfl
                              cases hmidR
                              rw [hiLoEq] at hiREq
                              simp only [MutValue.field.injEq] at hiREq
                              have hidxNat : idxR = idx :=
                                smallCast_slice_eq_rc sc hidxB (by omega) hiREq
                              subst idxR
                              obtain ⟨vOld', hvOldGet, hvOldEnc⟩ := hElems idx hilt
                              rw [hvOldGet, Option.some.injEq] at hgetOld; subst hgetOld
                              obtain ⟨_, midW, hwriteV, hrest2⟩ := evalExpr_seq_inv hrest1
                              obtain ⟨tW, bW, lW, idxW, _, _, valW, _, _, hsW, hiW, hvW, hidxWB, _,
                                _, _, _, _, hmidW⟩ := evalExpr_sliceWrite_inv hwriteV
                              obtain ⟨hsWEq, rfl⟩ := evalExpr_var_eq hsW rfl
                              simp only [MutValue.mutSlice.injEq] at hsWEq
                              obtain ⟨htW, hbW, hlW⟩ := hsWEq; subst tW bW lW
                              obtain ⟨hiWEq, rfl⟩ := evalExpr_var_eq hiW rfl
                              rw [hiLoEq] at hiWEq
                              simp only [MutValue.field.injEq] at hiWEq
                              have hiwNat : idxW = idx :=
                                smallCast_slice_eq_rc sc hidxWB (by omega) hiWEq
                              subst idxW
                              obtain ⟨hvWEq, rfl⟩ := evalExpr_var_eq hvW rfl; subst valW
                              rw [hmidW] at hrest2
                              have hBodyArr : EncBody ctors cellAddr cellClass ram .small pb
                                  (.construct objBodySEnumName "Arr"
                                    [.field (len : F), .mutSlice valTy base cap]) :=
                                .arr hCtor hLenPos hLenLeCap hCapLt hFieldsLen
                                  hBasePos hBaseEnd hElems hSlots
                              have hram1 : RamRel ctors
                                  (st.reuseInPlace a (physArrBody (pb.fields.set idx pvV))) cellAddr cellClass
                                  (ram.set (base + idx) mvV) :=
                                ramRel_arr_set_inPlace sc hram haLt hClassA (by omega) hgetCell
                                  hBodyArr hilt hencV
                              obtain ⟨_, midDec, hcallDec, hretP⟩ := evalExpr_seq_inv hrest2
                              obtain ⟨_, _, _, _, hvFl, hvOld, hfnDec⟩ := evalExpr_call2_inv hcallDec
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvOld rfl
                              rcases midDec with ⟨h2, r2⟩
                              obtain ⟨rfl, _, fuel, st2, hdecOld, _, hram2⟩ :=
                                rt_rc_dec_spec sc rt hfnDec hram1 hvOldEnc
                              obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hretP
                              obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
                              cases hfin
                              refine ⟨rfl, .ptr a, st2, cellAddr, cellClass, .refl _ _, encVal_ptr_small hClassA hLive, hram2,
                                Or.inl ⟨fuel, fun lc => ?_⟩⟩
                              have hsetList : (pb.fields.map PhysPVal.val).set idx (.val pvV) =
                                  (pb.fields.set idx pvV).map PhysPVal.val := by
                                simp [List.map_set]
                              have hneNil : pb.fields.set idx pvV ≠ [] := by
                                intro heq
                                have hlen0 := congrArg List.length heq
                                simp [hFieldsLen] at hlen0; omega
                              have hgetIdx : pb.fields[idx]? = some (pb.fields[idx]'(by omega)) :=
                                List.getElem?_eq_getElem (by omega)
                              have hInP : st.inPlace .set [.ptr a, .imm (.lit (.nat idx)), pvV] =
                                  some (a, [pb.fields[idx]'(by omega)]) := by
                                simp [PhysState.inPlace, PhysState.uniqueBody, hstCell, hgetIdx]
                              simp only [PhysState.evalArr, List.map_cons, List.map_nil,
                                IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, PhysPVal.asNat,
                                asArr_ptr_arr hstCell hCtor, Option.map_some, List.length_map,
                                hFieldsLen, hilt, ↓reduceIte, hsetList, physPvals_map_val]
                              cases hset : pb.fields.set idx pvV with
                              | nil => exact absurd hset hneNil
                              | cons y ys =>
                                simp only [PhysState.placeArr, hInP, PhysState.placeInPlace,
                                  ← hset, hdecOld, bind, Option.bind]
                            · have hne1 : ((1 : Nat) : F) ≠ (rc : F) := fun h1 =>
                                hrc1 ((smallCast_rc_eq_one sc hRcLt).mp h1)
                              have hrcGe2 : 2 ≤ rc := by omega
                              obtain ⟨rc', hrcEq⟩ : ∃ rc', rc = rc' + 2 := ⟨rc - 2, by omega⟩
                              simp only [selectArm, MutPattern.bindings] at hselRc
                              rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
                                ite_eq_right_of_eq_false _ _ (eq_false hne1)] at hselRc
                              simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
                              obtain ⟨rfl, rfl⟩ := hselRc
                              have hoA := ramRel_cellOwnsSlice_of_arr hram haLt hgetCell
                              have hNoHdr := hram.sliceNoCell a base cap hoA
                              obtain ⟨vNewData, midAlloc, hallocSlice, hrest1⟩ :=
                                evalExpr_letBind_inv hbrRc
                              obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB, rfl, hmidAlloc⟩ :=
                                evalExpr_allocSlice_inv hallocSlice
                              obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                              obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                              simp only [MutValue.field.injEq] at hlenEq
                              have hlenNat : lenAlloc = len :=
                                smallCast_slice_eq_rc sc hlenB (by omega) hlenEq
                              subst lenAlloc
                              have hlenNe0 : len ≠ 0 := by omega
                              simp only [hlenNe0, ↓reduceIte, MutValue.type, valTy] at hrest1
                              rw [hmidAlloc] at hrest1
                              have ⟨hram1, hdisj1⟩ :=
                                ramRel_allocSlice hram (.construct valEnumName "E" []) len
                              -- Copy 1: `[0, idx)`
                              obtain ⟨_, midC1, hcallC1, hrest2⟩ := evalExpr_seq_inv hrest1
                              obtain ⟨_, _, _, _, _, _, _, _, _, _, c11, c12, c13, c14, c15, hfnC1⟩ :=
                                evalExpr_call5_inv hcallC1
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c11 rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c12 rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c13
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c14 rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c15
                              rw [hiLoEq] at hfnC1
                              rcases midC1 with ⟨hC1, rC1⟩
                              obtain ⟨rfl, _, st1a, hincTake, hfC1, hramC1, hdisjC1, hcp1⟩ :=
                                rt_arr_copy_inc_spec (elems := pb.fields.take idx)
                                  sc rt hfnC1 hram1 hBasePos (by simp; omega)
                                  hNoHdr hdisj1 (Or.inl hBaseEnd)
                                  (by unfold rcLimit; omega) (by omega) (by omega)
                                  (by unfold rcLimit; omega)
                                  (fun _ => ⟨by omega, by omega⟩)
                                  (by simp [List.length_take, hFieldsLen]; omega)
                                  (fun k hk => by
                                    obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems k (by omega)
                                    refine ⟨vk, ?_, by simpa using hvkEnc⟩
                                    rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                                    exact hvkGet)
                              -- Copy 2: `[idx + 1, len)`
                              obtain ⟨_, midC2, hcallC2, hrest3⟩ := evalExpr_seq_inv hrest2
                              obtain ⟨_, _, _, _, _, _, _, _, _, _, c21, c22, c23, c24, c25, hfnC2⟩ :=
                                evalExpr_call5_inv hcallC2
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c21 rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c22 rfl
                              obtain ⟨x1, x2, _, hx1, hx2, hop1⟩ := evalExpr_binary_inv c23
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
                              simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c24 rfl
                              obtain ⟨y1, y2, _, hy1, hy2, hop2⟩ := evalExpr_binary_inv c25
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hy2
                              simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
                              have haddIdx : iLo + ((1 : Nat) : F) = ((idx + 1 : Nat) : F) := by
                                rw [hiLoEq]; push_cast; ring
                              rw [haddIdx] at hfnC2
                              rcases midC2 with ⟨hC2, rC2⟩
                              have hrC1Src : ∀ j < cap, rC1[base + j]? = ram[base + j]? := by
                                intro j hj
                                have hne0' : base + j ≠ 0 := by omega
                                have hneH' : ∀ b < st.cells.length, base + j ≠ cellAddr b :=
                                  fun b hb heq => hNoHdr b hb ⟨by omega, by omega⟩
                                have hout' : ¬ (ram.length + 0 ≤ base + j ∧
                                    base + j < ram.length + 0 + (idx - 0)) := by omega
                                rw [hfC1.2.1.2 (base + j) hne0' hneH' hout',
                                  List.getElem?_append_left (by omega)]
                              obtain ⟨rfl, _, st1, hincDrop, hfC2, hramC2, hdisjC2, hcp2⟩ :=
                                rt_arr_copy_inc_spec (elems := pb.fields.drop (idx + 1))
                                  sc rt hfnC2 hramC1 hBasePos
                                  (by rw [hfC1.2.1.1]; simp; omega)
                                  (by rw [hfC1.1]; exact hNoHdr)
                                  hdisjC1 (Or.inl hBaseEnd)
                                  (by omega) (by omega) (by omega) (by omega)
                                  (fun _ => ⟨hLenLeCap, by omega⟩)
                                  (by simp [List.length_drop, hFieldsLen])
                                  (fun k hk => by
                                    obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems ((idx + 1) + k) (by omega)
                                    refine ⟨vk, ?_, by simpa using hvkEnc⟩
                                    rw [hrC1Src ((idx + 1) + k) (by omega)]; exact hvkGet)
                              -- Write `v` at `idx`
                              obtain ⟨_, midW, hwriteV, hrest4⟩ := evalExpr_seq_inv hrest3
                              obtain ⟨tW, bW, lW, idxW, _, _, valW, _, _, hsW, hiW, hvW, hidxWB, _,
                                _, _, _, _, hmidW⟩ := evalExpr_sliceWrite_inv hwriteV
                              obtain ⟨hsWEq, rfl⟩ := evalExpr_var_eq hsW rfl
                              simp only [MutValue.mutSlice.injEq] at hsWEq
                              obtain ⟨htW, hbW, hlW⟩ := hsWEq; subst tW bW lW
                              obtain ⟨hiWEq, rfl⟩ := evalExpr_var_eq hiW rfl
                              rw [hiLoEq] at hiWEq
                              simp only [MutValue.field.injEq] at hiWEq
                              have hiwNat : idxW = idx :=
                                smallCast_slice_eq_rc sc hidxWB (by omega) hiWEq
                              subst idxW
                              obtain ⟨hvWEq, rfl⟩ := evalExpr_var_eq hvW rfl; subst valW
                              rw [hmidW] at hrest4
                              have ⟨hramW, hdisjW⟩ :=
                                ramRel_write_fresh_slice (val := mvV) hramC2 hdisjC2 hilt
                              have hfreshW : BodyFreshForRam ctors st1 cellAddr cellClass
                                  (rC2.set (ram.length + idx) mvV) .small
                                  (physArrBody (pb.fields.set idx pvV))
                                  (.construct objBodySEnumName "Arr"
                                    [.field (len : F), .mutSlice valTy ram.length len]) := by
                                refine freshArrBody_of_slice hdisjW hLenPos (le_refl len)
                                  (by omega) (by simp [hFieldsLen]) ?_ (fun _ h1 h2 => by omega)
                                intro j hj
                                by_cases hjEq : j = idx
                                · subst hjEq
                                  refine ⟨mvV, List.getElem?_set_self (by have := hdisjC2.2.1; omega), ?_⟩
                                  simpa using hencV
                                · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j hj
                                  refine ⟨vj, ?_, by simpa [List.getElem_set_ne (Ne.symm hjEq)] using hvjEnc⟩
                                  rw [List.getElem?_set_ne (by omega)]
                                  by_cases hjLt : j < idx
                                  · have hne0' : ram.length + j ≠ 0 := by have := hdisjC1.1; omega
                                    have hneH' : ∀ b < st1a.cells.length, ram.length + j ≠ cellAddr b :=
                                      fun b hb heq => hdisjC1.2.2.1 b hb ⟨by omega, by omega⟩
                                    have hout' : ¬ (ram.length + (idx + 1) ≤ ram.length + j ∧
                                        ram.length + j < ram.length + (idx + 1) + (len - (idx + 1))) := by omega
                                    rw [hfC2.2.1.2 (ram.length + j) hne0' hneH' hout']
                                    have h1 := hcp1 j (by omega)
                                    simp only [Nat.zero_add] at h1
                                    rw [h1, List.getElem?_append_left (by omega)]
                                    exact hvjGet
                                  · have hgt : idx + 1 ≤ j := by omega
                                    have h2 := hcp2 (j - (idx + 1)) (by omega)
                                    have hidx1 : idx + 1 + (j - (idx + 1)) = j := by omega
                                    rw [hidx1] at h2
                                    rw [h2, hrC1Src j (by omega)]
                                    exact hvjGet
                              -- Decrement `a`
                              obtain ⟨_, midDec, hcallDec, hcallAlloc⟩ := evalExpr_seq_inv hrest4
                              obtain ⟨_, _, _, _, hvFl, hvA, hfnDec⟩ := evalExpr_call2_inv hcallDec
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
                              rcases midDec with ⟨hDec, rDec⟩
                              obtain ⟨rfl, _, fuel, st2, hdecA, hfDec, hramDec⟩ :=
                                rt_rc_dec_spec sc rt hfnDec hramW (.ptr hLive)
                              have hfreshDec := BodyFreshForRam.of_decFrame hfDec hfreshW
                              -- Allocate new array cell
                              obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                              obtain ⟨_, _, _, _, hvFl2, hvNewBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl2 rfl
                              obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvNewBody
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                              have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramDec hfreshDec
                              cases hst' : st2.allocCell (physArrBody (pb.fields.set idx pvV)) with
                              | mk aNew st' =>
                                rw [hst'] at halloc
                                obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram'⟩ := halloc
                                refine ⟨rfl, .ptr aNew, st', cellAddr', cellClass', hext, hencRes, hram',
                                  Or.inr ⟨a, rc', idx, aNew, fuel, pb, st1, st2, rfl, rfl,
                                    hrcEq ▸ hstCell, by simp [hCtor, IxCC.Fir.arrInfo],
                                    by omega, rcIncList_append hincTake hincDrop, hdecA, hst', rfl⟩⟩
                        · have hdec : decide (idx < len) = false := decide_eq_false hilt
                          have h1ne0 : ((1 : Nat) : F) ≠ ((0 : Nat) : F) := by simp
                          simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
                            selectArm, MutPattern.bindings] at hselBlt
                          rw [ite_eq_right_of_eq_false _ _ (eq_false h1ne0)] at hselBlt
                          simp only [Option.some.injEq, Prod.mk.injEq] at hselBlt
                          obtain ⟨rfl, rfl⟩ := hselBlt
                          exact False.elim (trapValE_impossible hbrBlt)
                    · simp only [selectArm, MutPattern.bindings] at hselHi
                      rw [ite_eq_right_of_eq_false _ _ (eq_false hhi0)] at hselHi
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
                      obtain ⟨rfl, rfl⟩ := hselHi
                      exact False.elim (trapValE_impossible hbrHi)

/-- 19. Backward spec for `rt_arr_push(fl, a, v)`:
dispatches to `simHeap_push_empty_opt_backward` (`Arr0`), `evalArr` (`rc = 1`, both in-place
and 2× geometric grow), and `simHeap_push_cow_decFirst_backward` (`rc ≥ 2`). -/
theorem rt_arr_push_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvA pvV : PhysVal} {mvA mvV : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrPushName [flPtr, mvA, mvV] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncVal ctors cellAddr cellClass pvA mvA)
    (hencV : EncVal ctors cellAddr cellClass pvV mvV) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' ∧
        ((∃ a, pvA = .imm (.ctor0 (IxCC.Fir.arrInfo 0)) ∧
           pv' = .ptr a ∧ st.allocCell (physArrBody [pvV]) = (a, st')) ∨
         (∃ fuel, ∀ lc, st.evalArr fuel .push [pvA, pvV] lc = some (pv', st')) ∨
         (∃ (a rc aNew fuel : Nat) (pb : PhysBody) (st₁ st₂ : PhysState),
           pvA = .ptr a ∧ st.cells[a]? = some (PhysCell.live (rc + 2) pb) ∧ pb.ctor.key = .arr ∧
           st.rcIncList pb.fields = some st₁ ∧
           st₁.rcDecList fuel [.ptr a] = some st₂ ∧
           st₂.allocCell (physArrBody (pb.fields ++ [pvV])) = (aNew, st') ∧
           pv' = .ptr aNew)) := by
  have hfnBody := evalFn_fn_inv rt.hasArrPush hev
  simp only [fn_arr_push, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    cellLiveOfE, bodyArrE, valPSE, valPtrOfE, valEE, pValArr0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pCellFreeOf, cellEnumNameOf, pBodyArr,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | nat _ | erased | ctor0 _ _ _ _ =>
      simp only [selectArm, MutPattern.bindings] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      exact False.elim (trapValE_impossible hbrA)
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨vData, midAlloc, hallocSlice, hrest1⟩ := evalExpr_letBind_inv hbrA
      obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB, rfl, hmidAlloc⟩ :=
        evalExpr_allocSlice_inv hallocSlice
      obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
      obtain ⟨hlenEq, hmidE⟩ := evalExpr_literal_inv hlenE; cases hmidE
      simp only [MutValue.field.injEq] at hlenEq
      have hlenNat : lenAlloc = 4 :=
        smallCast_slice_eq_rc sc hlenB (by unfold rcLimit; omega) hlenEq
      subst lenAlloc
      have h4ne0 : (4 : Nat) ≠ 0 := by omega
      simp only [h4ne0, ↓reduceIte, MutValue.type] at hrest1
      rw [hmidAlloc] at hrest1
      have ⟨hram1, hdisj1⟩ := ramRel_allocSlice hram (.construct valEnumName "E" []) 4
      obtain ⟨_, midW, hwrite0, hcallAlloc⟩ := evalExpr_seq_inv hrest1
      obtain ⟨tW, bW, lW, idxW, _, _, valW, _, _, hsW, hiW, hvW, hidxWB, _,
        _, _, _, _, hmidW⟩ := evalExpr_sliceWrite_inv hwrite0
      obtain ⟨hsWEq, rfl⟩ := evalExpr_var_eq hsW rfl
      simp only [MutValue.mutSlice.injEq] at hsWEq
      obtain ⟨htW, hbW, hlW⟩ := hsWEq; subst tW bW lW
      obtain ⟨hiWEq, rfl⟩ := evalExpr_literal_inv hiW
      simp only [MutValue.field.injEq] at hiWEq
      have hiwNat : idxW = 0 := smallCast_slice_eq_rc sc hidxWB (by unfold rcLimit; omega) hiWEq
      subst idxW
      obtain ⟨hvWEq, rfl⟩ := evalExpr_var_eq hvW rfl; subst valW
      rw [hmidW] at hcallAlloc
      have ⟨hram2, hdisj2⟩ := ramRel_write_fresh_slice (idx := 0) (val := mvV) hram1 hdisj1 (by omega)
      have hfresh : BodyFreshForRam ctors st cellAddr cellClass
          ((ram ++ List.replicate 4 (MutValue.construct valEnumName "E" [])).set (ram.length + 0) mvV) .small
          (physArrBody [pvV])
          (.construct objBodySEnumName "Arr"
            [.field ((1 : Nat) : F), .mutSlice valTy ram.length 4]) := by
        refine freshArrBody_of_slice hdisj2 (le_refl 1) (by omega)
          (by unfold rcLimit; omega) rfl ?_ ?_
        · intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact ⟨mvV, List.getElem?_set_self (by simp), hencV⟩
        · intro j hge hlt
          refine ⟨MutValue.construct valEnumName "E" [], ?_,
            encVal_type (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased,
            encVal_wellFormed (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased⟩
          rw [List.getElem?_set_ne (by omega), List.getElem?_append_right (by omega),
            Nat.add_sub_cancel_left, List.getElem?_replicate]
          simp only [hlt, ↓reduceIte]
      obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
      obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
      obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvL
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
      have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hram2 hfresh
      cases hst' : st.allocCell (physArrBody [pvV]) with
      | mk aNew st' =>
        rw [hst'] at halloc
        obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram'⟩ := halloc
        exact ⟨rfl, .ptr aNew, st', cellAddr', cellClass', hext, hencRes, hram',
          Or.inl ⟨aNew, rfl, rfl, rfl⟩⟩
    | @ptr a hLive =>
      cases hClassA : cellClass a with
      | medium | large =>
        simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        exact False.elim (trapValE_impossible hbrA)
      | small =>
      simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      cases hbrA with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, haLt, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
        cases hpcEnc with
        | free _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (trapValE_impossible hbrP)
        | @live rc pb mvBody hRcPos hRcLt hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.cons_append, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
            cases hBody with
            | shell _ _ _ =>
              simp only [selectArm, MutPattern.bindings] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
              have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
              simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @arr _ len base cap hCtor hLenPos hLenLeCap hCapLt hFieldsLen
                hBasePos hBaseEnd hElems hSlots =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              cases hbrB with
              | matchValue hscrutRc hselRc hbrRc =>
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
                have hne0 : ((0 : Nat) : F) ≠ (rc : F) := fun h0 => by
                  have := (smallCast_rc_eq_zero sc hRcLt).mp h0; omega
                have hBodyArr : EncBody ctors cellAddr cellClass ram .small pb
                    (.construct objBodySEnumName "Arr"
                      [.field (len : F), .mutSlice valTy base cap]) :=
                  .arr hCtor hLenPos hLenLeCap hCapLt hFieldsLen hBasePos hBaseEnd hElems hSlots
                by_cases hrc1 : rc = 1
                · subst hrc1
                  have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
                  simp only [selectArm, MutPattern.bindings, h0ne1, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at hselRc
                  obtain ⟨rfl, rfl⟩ := hselRc
                  obtain ⟨vLen1, midAdd, hcallAdd, hrest1⟩ := evalExpr_letBind_inv hbrRc
                  obtain ⟨_, _, _, _, hvL, hv1, hfnAdd⟩ := evalExpr_call2_inv hcallAdd
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                  rcases midAdd with ⟨hA1, rA1⟩
                  obtain ⟨hhA1, hrA1, hlen1Lt, hresAdd⟩ :=
                    PrimSpec.p_add31_sound rt.hasPrims sc (by unfold PrimSpec.rcLimit rcLimit at *; omega)
                      (by unfold PrimSpec.rcLimit; omega) hfnAdd
                  subst hA1 rA1 vLen1
                  have hlen1Rc : len + 1 < rcLimit := by unfold PrimSpec.rcLimit rcLimit at *; omega
                  obtain ⟨vCap, midSL, hsliceLen, hmatchCap⟩ := evalExpr_letBind_inv hrest1
                  obtain ⟨tSL, bSL, cSL, hsSL, rfl⟩ := evalExpr_sliceLen_inv hsliceLen
                  obtain ⟨hsSLEq, hmidSL⟩ := evalExpr_var_eq hsSL rfl; cases hmidSL
                  simp only [MutValue.mutSlice.injEq] at hsSLEq
                  obtain ⟨htSL, hbSL, hcSL⟩ := hsSLEq; subst tSL bSL cSL
                  have hevalPushInPlace : ∀ lc,
                      st.evalArr 0 .push [.ptr a, pvV] lc =
                        some (.ptr a, st.reuseInPlace a (physArrBody (pb.fields ++ [pvV]))) := by
                    intro lc
                    have hmapPush : pb.fields.map PhysPVal.val ++ [.val pvV] =
                        (pb.fields ++ [pvV]).map PhysPVal.val := by simp
                    have hneNil : pb.fields ++ [pvV] ≠ [] := by simp
                    have hInP : st.inPlace .push [.ptr a, pvV] = some (a, []) := by
                      simp [PhysState.inPlace, PhysState.uniqueBody, hstCell]
                    simp only [PhysState.evalArr, List.map_cons, List.map_nil, IxCC.Src.ArrOp.eval,
                      physPModel, PhysPVal.asArr, asArr_ptr_arr hstCell hCtor, Option.map_some,
                      hmapPush, physPvals_map_val]
                    cases hpp : pb.fields ++ [pvV] with
                    | nil => exact absurd hpp hneNil
                    | cons y ys =>
                      simp only [PhysState.placeArr, hInP, PhysState.placeInPlace, ← hpp,
                        PhysState.rcDecList, bind, Option.bind]
                  cases hmatchCap with
                  | matchValue hscrutBlt hselBlt hbrBlt =>
                    obtain ⟨_, _, _, _, hvL2, hvC2, hfnBlt⟩ := evalExpr_call2_inv hscrutBlt
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL2 rfl
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvC2 rfl
                    obtain ⟨rfl, _, hresBlt⟩ := evalFn_eq_store
                      (fun h => PrimSpec.p_blt31_sound rt.hasPrims sc
                        (by unfold PrimSpec.rcLimit rcLimit at *; omega)
                        (by unfold PrimSpec.rcLimit rcLimit at *; omega) h) hfnBlt
                    subst hresBlt
                    by_cases hltCap : len < cap
                    · -- In-place push into existing slice (`len < cap`)
                      have hdec : decide (len < cap) = true := decide_eq_true hltCap
                      simp only [hdec, PrimSpec.boolToNat, ↓reduceIte, selectArm,
                        MutPattern.bindings, Option.some.injEq, Prod.mk.injEq] at hselBlt
                      obtain ⟨rfl, rfl⟩ := hselBlt
                      obtain ⟨_, midW, hwriteV, hrest2⟩ := evalExpr_seq_inv hbrBlt
                      obtain ⟨tW, bW, lW, idxW, _, _, valW, _, _, hsW, hiW, hvW, hidxWB, _,
                        _, _, _, _, hmidW⟩ := evalExpr_sliceWrite_inv hwriteV
                      obtain ⟨hsWEq, rfl⟩ := evalExpr_var_eq hsW rfl
                      simp only [MutValue.mutSlice.injEq] at hsWEq
                      obtain ⟨htW, hbW, hlW⟩ := hsWEq; subst tW bW lW
                      obtain ⟨hiWEq, rfl⟩ := evalExpr_var_eq hiW rfl
                      simp only [MutValue.field.injEq] at hiWEq
                      have hiwNat : idxW = len :=
                        smallCast_slice_eq_rc sc hidxWB (by omega) hiWEq
                      subst idxW
                      obtain ⟨hvWEq, rfl⟩ := evalExpr_var_eq hvW rfl; subst valW
                      rw [hmidW] at hrest2
                      dsimp only at hrest2
                      obtain ⟨_, midWP, hwriteP, hretP⟩ := evalExpr_seq_inv hrest2
                      obtain ⟨pW, vLive, _, _, ramW, hpW, hvLive, hwOk, _, hmidWP⟩ :=
                        evalExpr_write_inv hwriteP
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpW rfl
                      obtain ⟨v1, vBArr, _, hv1, hvBArr, rfl⟩ := evalExpr_construct2_inv hvLive
                      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                      obtain ⟨vL3, vD3, _, hvL3, hvD3, rfl⟩ := evalExpr_construct2_inv hvBArr
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL3 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD3 rfl
                      obtain ⟨_, _, _, hpWEq, _, _, _, rfl⟩ := writeRam_ok hwOk
                      simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpWEq
                      obtain ⟨rfl, rfl⟩ := hpWEq
                      rw [hmidWP] at hretP
                      obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hretP
                      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
                      cases hfin
                      have hram' := ramRel_arr_inplace_same_slice
                        (len' := len + 1) (newFields := pb.fields ++ [pvV]) hram haLt hClassA hgetCell hBodyArr
                        hltCap (encVal_type hencV) (encVal_wellFormed hencV)
                        (by omega) (by omega) (by simp [hFieldsLen]) (fun j hj => by
                          by_cases hjEq : j = len
                          · subst j
                            refine ⟨mvV, List.getElem?_set_self (by omega), ?_⟩
                            have hge' : pb.fields.length ≤ len := by omega
                            rw [List.getElem_append_right hge']
                            simpa [hFieldsLen] using hencV
                          · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j (by omega)
                            refine ⟨vj, by rw [List.getElem?_set_ne (by omega)]; exact hvjGet, ?_⟩
                            have hlt' : j < pb.fields.length := by omega
                            rw [List.getElem_append_left hlt']; exact hvjEnc)
                      exact ⟨rfl, .ptr a, st.reuseInPlace a (physArrBody (pb.fields ++ [pvV])),
                        cellAddr, cellClass, .refl _ _, encVal_ptr_small hClassA hLive, hram', Or.inr (Or.inl ⟨0, hevalPushInPlace⟩)⟩
                    · -- 2× geometric grow (`len = cap`)
                      have hdec : decide (len < cap) = false := decide_eq_false hltCap
                      have h1ne0 : ((1 : Nat) : F) ≠ ((0 : Nat) : F) := by simp
                      simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
                        selectArm, MutPattern.bindings] at hselBlt
                      rw [ite_eq_right_of_eq_false _ _ (eq_false h1ne0)] at hselBlt
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselBlt
                      obtain ⟨rfl, rfl⟩ := hselBlt
                      have hlenEqCap : len = cap := by omega
                      obtain ⟨vNewCap, midCap, hcallCap, hrest2⟩ := evalExpr_letBind_inv hbrBlt
                      obtain ⟨_, _, _, _, hvC3, hvC4, hfnCap⟩ := evalExpr_call2_inv hcallCap
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvC3 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvC4 rfl
                      rcases midCap with ⟨hCap, rCap⟩
                      obtain ⟨hhCap, hrCap, hnewCapLt, hresCap⟩ :=
                        PrimSpec.p_add31_sound rt.hasPrims sc
                          (by unfold PrimSpec.rcLimit rcLimit at *; omega)
                          (by unfold PrimSpec.rcLimit rcLimit at *; omega) hfnCap
                      subst hCap rCap vNewCap
                      have hnewCapRc : cap + cap < rcLimit := by
                        unfold PrimSpec.rcLimit rcLimit at *; omega
                      obtain ⟨vNewData, midAlloc, hallocSlice, hrest3⟩ :=
                        evalExpr_letBind_inv hrest2
                      obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB, rfl, hmidAlloc⟩ :=
                        evalExpr_allocSlice_inv hallocSlice
                      obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                      obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                      simp only [MutValue.field.injEq] at hlenEq
                      have hlenNat : lenAlloc = cap + cap :=
                        smallCast_slice_eq_rc sc hlenB hnewCapRc hlenEq
                      subst lenAlloc
                      have hncNe0 : cap + cap ≠ 0 := by omega
                      simp only [hncNe0, ↓reduceIte, MutValue.type, valTy] at hrest3
                      rw [hmidAlloc] at hrest3
                      have ⟨hram1, hdisj1⟩ :=
                        ramRel_allocSlice hram (.construct valEnumName "E" []) (cap + cap)
                      -- Copy-move `[0, len)` from `_data` to `_new_data`
                      obtain ⟨_, midCM, hcallCM, hrest4⟩ := evalExpr_seq_inv hrest3
                      obtain ⟨_, _, _, _, _, _, _, _, _, _, m1, m2, m3, m4, m5, hfnCM⟩ :=
                        evalExpr_call5_inv hcallCM
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq m1 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq m2 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv m3
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq m4 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv m5
                      rcases midCM with ⟨hCM, rCM⟩
                      obtain ⟨rfl, _, hlenCM, hframeCM, hcpCM⟩ :=
                        rt_arr_copy_move_spec sc rt hfnCM
                          (by unfold rcLimit; omega) (by omega) hnewCapRc
                          (by unfold rcLimit; omega)
                          (fun _ => ⟨hLenLeCap, by omega⟩)
                          (by simp; omega) (by simp) (Or.inl hBaseEnd)
                      have ⟨hram2, hdisj2⟩ := ramRel_of_slice_write_only hram1 hdisj1 hlenCM
                        (fun addr hout => hframeCM addr (by omega))
                      -- Write `v` at `len`
                      obtain ⟨_, midW, hwriteV, hrest5⟩ := evalExpr_seq_inv hrest4
                      obtain ⟨tW, bW, lW, idxW, _, _, valW, _, _, hsW, hiW, hvW, hidxWB, _,
                        _, _, _, _, hmidW⟩ := evalExpr_sliceWrite_inv hwriteV
                      obtain ⟨hsWEq, rfl⟩ := evalExpr_var_eq hsW rfl
                      simp only [MutValue.mutSlice.injEq] at hsWEq
                      obtain ⟨htW, hbW, hlW⟩ := hsWEq; subst tW bW lW
                      obtain ⟨hiWEq, rfl⟩ := evalExpr_var_eq hiW rfl
                      simp only [MutValue.field.injEq] at hiWEq
                      have hiwNat : idxW = len :=
                        smallCast_slice_eq_rc sc hidxWB (by omega) hiWEq
                      subst idxW
                      obtain ⟨hvWEq, rfl⟩ := evalExpr_var_eq hvW rfl; subst valW
                      rw [hmidW] at hrest5
                      dsimp only at hrest5
                      have ⟨hram3, hdisj3⟩ :=
                        ramRel_write_fresh_slice (idx := len) (val := mvV) hram2 hdisj2 (by omega)
                      have hfresh3 : BodyFreshForRam ctors st cellAddr cellClass
                          (rCM.set (ram.length + len) mvV) .small
                          (physArrBody (pb.fields ++ [pvV]))
                          (.construct objBodySEnumName "Arr"
                            [.field ((len + 1 : Nat) : F), .mutSlice valTy ram.length (cap + cap)]) := by
                        refine freshArrBody_of_slice hdisj3 (by omega) (by omega) hnewCapRc
                          (by simp [hFieldsLen]) ?_ ?_
                        · intro j hj
                          by_cases hjEq : j = len
                          · subst j
                            refine ⟨mvV, List.getElem?_set_self (by have := hdisj2.2.1; omega), ?_⟩
                            have hge' : pb.fields.length ≤ len := by omega
                            rw [List.getElem_append_right hge']
                            simpa [hFieldsLen] using hencV
                          · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j (by omega)
                            refine ⟨vj, ?_, ?_⟩
                            · rw [List.getElem?_set_ne (by omega)]
                              have h1 := hcpCM j (by omega)
                              simp only [Nat.zero_add] at h1
                              rw [h1, List.getElem?_append_left (by omega)]
                              exact hvjGet
                            · have hlt' : j < pb.fields.length := by omega
                              rw [List.getElem_append_left hlt']; exact hvjEnc
                        · intro j hge hlt
                          refine ⟨MutValue.construct valEnumName "E" [], ?_,
                            encVal_type (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased,
                            encVal_wellFormed (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased⟩
                          rw [List.getElem?_set_ne (by omega),
                            hframeCM (ram.length + j) (by omega),
                            List.getElem?_append_right (by omega),
                            Nat.add_sub_cancel_left, List.getElem?_replicate]
                          simp only [hlt, ↓reduceIte]
                      -- Write updated cell header to `_p`
                      obtain ⟨_, midWP, hwriteP, hretP⟩ := evalExpr_seq_inv hrest5
                      obtain ⟨pW, vLive, _, _, ramW, hpW, hvLive, hwOk, _, hmidWP⟩ :=
                        evalExpr_write_inv hwriteP
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpW rfl
                      obtain ⟨v1, vBArr, _, hv1, hvBArr, rfl⟩ := evalExpr_construct2_inv hvLive
                      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                      obtain ⟨vL3, vD3, _, hvL3, hvD3, rfl⟩ := evalExpr_construct2_inv hvBArr
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL3 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD3 rfl
                      obtain ⟨_, _, _, hpWEq, _, _, _, rfl⟩ := writeRam_ok hwOk
                      simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpWEq
                      obtain ⟨rfl, rfl⟩ := hpWEq
                      rw [hmidWP] at hretP
                      obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hretP
                      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
                      cases hfin
                      have hram' : RamRel ctors
                          (st.reuseInPlace a (physArrBody (pb.fields ++ [pvV]))) cellAddr cellClass
                          ((rCM.set (ram.length + len) mvV).set (cellAddr a)
                            (.construct cellSEnumName "Live"
                              [.field ((1 : Nat) : F), .construct objBodySEnumName "Arr"
                                [.field ((len + 1 : Nat) : F),
                                 .mutSlice valTy ram.length (cap + cap)]])) :=
                        ramRel_set_cell_fresh hram3 haLt hClassA (le_refl 1) (by unfold rcLimit; omega) hfresh3
                      exact ⟨rfl, .ptr a, st.reuseInPlace a (physArrBody (pb.fields ++ [pvV])),
                        cellAddr, cellClass, .refl _ _, encVal_ptr_small hClassA hLive, hram', Or.inr (Or.inl ⟨0, hevalPushInPlace⟩)⟩
                · -- Shared CoW push (`rc ≥ 2`)
                  have hne1 : ((1 : Nat) : F) ≠ (rc : F) := fun h1 =>
                    hrc1 ((smallCast_rc_eq_one sc hRcLt).mp h1)
                  obtain ⟨rc', hrcEq⟩ : ∃ rc', rc = rc' + 2 := ⟨rc - 2, by omega⟩
                  simp only [selectArm, MutPattern.bindings] at hselRc
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
                    ite_eq_right_of_eq_false _ _ (eq_false hne1)] at hselRc
                  simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
                  obtain ⟨rfl, rfl⟩ := hselRc
                  have hoA := ramRel_cellOwnsSlice_of_arr hram haLt hgetCell
                  have hNoHdr := hram.sliceNoCell a base cap hoA
                  obtain ⟨vLen1, midAdd, hcallAdd, hrest1⟩ := evalExpr_letBind_inv hbrRc
                  obtain ⟨_, _, _, _, hvL, hv1, hfnAdd⟩ := evalExpr_call2_inv hcallAdd
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                  rcases midAdd with ⟨hA1, rA1⟩
                  obtain ⟨hhA1, hrA1, hlen1Lt, hresAdd⟩ :=
                    PrimSpec.p_add31_sound rt.hasPrims sc
                      (by unfold PrimSpec.rcLimit rcLimit at *; omega)
                      (by unfold PrimSpec.rcLimit; omega) hfnAdd
                  subst hA1 rA1 vLen1
                  have hlen1Rc : len + 1 < rcLimit := by unfold PrimSpec.rcLimit rcLimit at *; omega
                  obtain ⟨vNewData, midAlloc, hallocSlice, hrest2⟩ := evalExpr_letBind_inv hrest1
                  obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB, rfl, hmidAlloc⟩ :=
                    evalExpr_allocSlice_inv hallocSlice
                  obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                  obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                  simp only [MutValue.field.injEq] at hlenEq
                  have hlenNat : lenAlloc = len + 1 :=
                    smallCast_slice_eq_rc sc hlenB hlen1Rc hlenEq
                  subst lenAlloc
                  have hlen1Ne0 : len + 1 ≠ 0 := by omega
                  simp only [hlen1Ne0, ↓reduceIte, MutValue.type, valTy] at hrest2
                  rw [hmidAlloc] at hrest2
                  have ⟨hram1, hdisj1⟩ :=
                    ramRel_allocSlice hram (.construct valEnumName "E" []) (len + 1)
                  obtain ⟨_, midC, hcallC, hrest3⟩ := evalExpr_seq_inv hrest2
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, hfnC⟩ :=
                    evalExpr_call5_inv hcallC
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c1 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c2 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c3
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c4 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5
                  rcases midC with ⟨hC, rC⟩
                  obtain ⟨rfl, _, st1, hincFields, _, hramC, hdisjC, hcp⟩ :=
                    rt_arr_copy_inc_spec sc rt hfnC hram1 hBasePos (by simp; omega)
                      hNoHdr hdisj1 (Or.inl hBaseEnd)
                      (by unfold rcLimit; omega) (by omega) hlen1Rc (by unfold rcLimit; omega)
                      (fun _ => ⟨hLenLeCap, by omega⟩) (by omega)
                      (fun k hk => by
                        obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems k (by omega)
                        refine ⟨vk, ?_, hvkEnc⟩
                        rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                        exact hvkGet)
                  obtain ⟨_, midW, hwriteV, hrest4⟩ := evalExpr_seq_inv hrest3
                  obtain ⟨tW, bW, lW, idxW, _, _, valW, _, _, hsW, hiW, hvW, hidxWB, _,
                    _, _, _, _, hmidW⟩ := evalExpr_sliceWrite_inv hwriteV
                  obtain ⟨hsWEq, rfl⟩ := evalExpr_var_eq hsW rfl
                  simp only [MutValue.mutSlice.injEq] at hsWEq
                  obtain ⟨htW, hbW, hlW⟩ := hsWEq; subst tW bW lW
                  obtain ⟨hiWEq, rfl⟩ := evalExpr_var_eq hiW rfl
                  simp only [MutValue.field.injEq] at hiWEq
                  have hiwNat : idxW = len := smallCast_slice_eq_rc sc hidxWB (by omega) hiWEq
                  subst idxW
                  obtain ⟨hvWEq, rfl⟩ := evalExpr_var_eq hvW rfl; subst valW
                  rw [hmidW] at hrest4
                  dsimp only at hrest4
                  have ⟨hramW, hdisjW⟩ :=
                    ramRel_write_fresh_slice (idx := len) (val := mvV) hramC hdisjC (by omega)
                  have hfreshW : BodyFreshForRam ctors st1 cellAddr cellClass
                      (rC.set (ram.length + len) mvV) .small
                      (physArrBody (pb.fields ++ [pvV]))
                      (.construct objBodySEnumName "Arr"
                        [.field ((len + 1 : Nat) : F), .mutSlice valTy ram.length (len + 1)]) := by
                    refine freshArrBody_of_slice hdisjW (by omega) (le_refl (len + 1)) hlen1Rc
                      (by simp [hFieldsLen]) ?_ (fun _ h1 h2 => by omega)
                    intro j hj
                    by_cases hjEq : j = len
                    · subst j
                      refine ⟨mvV, List.getElem?_set_self (by have := hdisjC.2.1; omega), ?_⟩
                      have hge' : pb.fields.length ≤ len := by omega
                      rw [List.getElem_append_right hge']
                      simpa [hFieldsLen] using hencV
                    · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j (by omega)
                      refine ⟨vj, ?_, ?_⟩
                      · rw [List.getElem?_set_ne (by omega)]
                        have h1 := hcp j (by omega)
                        simp only [Nat.zero_add] at h1
                        rw [h1, List.getElem?_append_left (by omega)]
                        exact hvjGet
                      · have hlt' : j < pb.fields.length := by omega
                        rw [List.getElem_append_left hlt']; exact hvjEnc
                  obtain ⟨_, midDec, hcallDec, hcallAlloc⟩ := evalExpr_seq_inv hrest4
                  obtain ⟨_, _, _, _, hvFl, hvA, hfnDec⟩ := evalExpr_call2_inv hcallDec
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
                  rcases midDec with ⟨hDec, rDec⟩
                  obtain ⟨rfl, _, fuel, st2, hdecA, hfDec, hramDec⟩ :=
                    rt_rc_dec_spec sc rt hfnDec hramW (.ptr hLive)
                  have hfreshDec := BodyFreshForRam.of_decFrame hfDec hfreshW
                  obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                  obtain ⟨_, _, _, _, hvFl2, hvNewBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl2 rfl
                  obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvNewBody
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                  have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramDec hfreshDec
                  cases hst' : st2.allocCell (physArrBody (pb.fields ++ [pvV])) with
                  | mk aNew st' =>
                    rw [hst'] at halloc
                    obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram'⟩ := halloc
                    exact ⟨rfl, .ptr aNew, st', cellAddr', cellClass', hext, hencRes, hram',
                      Or.inr (Or.inr ⟨a, rc', aNew, fuel, pb, st1, st2, rfl,
                        hrcEq ▸ hstCell, by simp [hCtor, IxCC.Fir.arrInfo],
                        hincFields, hdecA, hst', rfl⟩)⟩

/-- 20. Backward spec for `rt_arr_pop(fl, a)`:
dispatches to `evalArr` (`Arr0`, `len = 1`, and unique in-place `len ≥ 2 ∧ rc = 1`)
and `simHeap_pop_cow_decFirst_backward` (shared CoW `len ≥ 2 ∧ rc ≥ 2`). -/
theorem rt_arr_pop_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvA : PhysVal} {mvA : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrPopName [flPtr, mvA] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncVal ctors cellAddr cellClass pvA mvA) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' ∧
        ((∃ fuel, ∀ lc, st.evalArr fuel .pop [pvA] lc = some (pv', st')) ∨
         (∃ (a rc aNew fuel : Nat) (pb : PhysBody) (st₁ st₂ : PhysState),
           pvA = .ptr a ∧ st.cells[a]? = some (PhysCell.live (rc + 2) pb) ∧ pb.ctor.key = .arr ∧
           2 ≤ pb.fields.length ∧
           st.rcIncList pb.fields.dropLast = some st₁ ∧
           st₁.rcDecList fuel [.ptr a] = some st₂ ∧
           st₂.allocCell (physArrBody pb.fields.dropLast) = (aNew, st') ∧
           pv' = .ptr aNew)) := by
  have hfnBody := evalFn_fn_inv rt.hasArrPop hev
  simp only [fn_arr_pop, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    subE, cellLiveOfE, bodyArrE, valPSE, valPtrOfE, valArr0E, valEE, pValArr0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pCellFreeOf, cellEnumNameOf,
    pBodyArr, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | nat _ | erased | ctor0 _ _ _ _ =>
      simp only [selectArm, MutPattern.bindings] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      exact False.elim (trapValE_impossible hbrA)
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrA
      cases hfin
      refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass, .refl _ _, .arr0, hram,
        Or.inl ⟨1, fun lc => ?_⟩⟩
      simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0,
        physPvals, PhysState.placeArr, PhysState.placeEmpty, IxCC.Own.Plain.arrSig,
        physConsumedVals, PhysState.rcDecList]
    | @ptr a hLive =>
      cases hClassA : cellClass a with
      | medium | large =>
        simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        exact False.elim (trapValE_impossible hbrA)
      | small =>
      simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      cases hbrA with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, haLt, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
        cases hpcEnc with
        | free _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (trapValE_impossible hbrP)
        | @live rc pb mvBody hRcPos hRcLt hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.cons_append, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
            cases hBody with
            | shell _ _ _ =>
              simp only [selectArm, MutPattern.bindings] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
              have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
              simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @arr _ len base cap hCtor hLenPos hLenLeCap hCapLt hFieldsLen
                hBasePos hBaseEnd hElems hSlots =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              have hBodyArr : EncBody ctors cellAddr cellClass ram .small pb
                  (.construct objBodySEnumName "Arr"
                    [.field (len : F), .mutSlice valTy base cap]) :=
                .arr hCtor hLenPos hLenLeCap hCapLt hFieldsLen hBasePos hBaseEnd hElems hSlots
              cases hbrB with
              | matchValue hscrutLen hselLen hbrLen =>
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLen rfl
                have hlenNe0 : ((0 : Nat) : F) ≠ (len : F) := fun h0 => by
                  have := (smallCast_rc_eq_zero sc (by omega)).mp h0; omega
                by_cases hlen1 : len = 1
                · subst hlen1
                  have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
                  simp only [selectArm, MutPattern.bindings, h0ne1, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at hselLen
                  obtain ⟨rfl, rfl⟩ := hselLen
                  obtain ⟨_, midDec, hcallDec, hretArr0⟩ := evalExpr_seq_inv hbrLen
                  obtain ⟨_, _, _, _, hvFl, hvA, hfnDec⟩ := evalExpr_call2_inv hcallDec
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
                  rcases midDec with ⟨h1, r1⟩
                  obtain ⟨rfl, _, fuel, st1, hdecA, _, hram1⟩ :=
                    rt_rc_dec_spec sc rt hfnDec hram (.ptr hLive)
                  obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hretArr0
                  cases hfin
                  refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st1, cellAddr, cellClass, .refl _ _,
                    .arr0, hram1, Or.inl ⟨fuel, fun lc => ?_⟩⟩
                  have hdlNil : pb.fields.dropLast = [] := by
                    rw [List.dropLast_eq_take, hFieldsLen]; simp
                  have hdlMap : (pb.fields.map PhysPVal.val).dropLast = [] := by
                    rw [List.dropLast_eq_take, List.length_map, hFieldsLen]; simp
                  simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                    asArr_ptr_arr hstCell hCtor, hdlMap, physPvals, PhysState.placeArr,
                    PhysState.placeEmpty, IxCC.Own.Plain.arrSig, physConsumedVals, hdecA]
                · have hlenNe1 : ((1 : Nat) : F) ≠ (len : F) := fun h1 =>
                    hlen1 ((smallCast_rc_eq_one sc (by omega)).mp h1)
                  have hlenGe2 : 2 ≤ len := by omega
                  simp only [selectArm, MutPattern.bindings] at hselLen
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hlenNe0),
                    ite_eq_right_of_eq_false _ _ (eq_false hlenNe1)] at hselLen
                  simp only [Option.some.injEq, Prod.mk.injEq] at hselLen
                  obtain ⟨rfl, rfl⟩ := hselLen
                  cases hbrLen with
                  | matchValue hscrutRc hselRc hbrRc =>
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
                    have hrcNe0 : ((0 : Nat) : F) ≠ (rc : F) := fun h0 => by
                      have := (smallCast_rc_eq_zero sc hRcLt).mp h0; omega
                    by_cases hrc1 : rc = 1
                    · -- In-place pop (`len ≥ 2, rc = 1`)
                      subst hrc1
                      have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
                      simp only [selectArm, MutPattern.bindings, h0ne1, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hselRc
                      obtain ⟨rfl, rfl⟩ := hselRc
                      obtain ⟨vLen1, midSub, hsub, hrest1⟩ := evalExpr_letBind_inv hbrRc
                      obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hsub
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                      obtain ⟨rfl, hmidSub⟩ := evalExpr_literal_inv hx2; cases hmidSub
                      simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
                      rw [nat_cast_sub_one (by omega)] at hrest1
                      obtain ⟨vLast, midRead, hreadLast, hrest2⟩ := evalExpr_letBind_inv hrest1
                      obtain ⟨tR, bR, lR, idxR, _, hsR, hiR, hidxB, _, hgetLast, _⟩ :=
                        evalExpr_sliceRead_inv hreadLast
                      obtain ⟨hsREq, rfl⟩ := evalExpr_var_eq hsR rfl
                      simp only [MutValue.mutSlice.injEq] at hsREq
                      obtain ⟨htR, hbR, hlR⟩ := hsREq; subst tR bR lR
                      obtain ⟨hiREq, hmidRead⟩ := evalExpr_var_eq hiR rfl; cases hmidRead
                      simp only [MutValue.field.injEq] at hiREq
                      have hidxNat : idxR = len - 1 :=
                        smallCast_slice_eq_rc sc hidxB (by omega) hiREq
                      subst idxR
                      obtain ⟨vLast', hvLastGet, hvLastEnc⟩ := hElems (len - 1) (by omega)
                      rw [hvLastGet, Option.some.injEq] at hgetLast; subst hgetLast
                      obtain ⟨_, midW, hwriteE, hrest3⟩ := evalExpr_seq_inv hrest2
                      obtain ⟨tW, bW, lW, idxW, _, _, valW, _, _, hsW, hiW, hvW, hidxWB, _,
                        _, _, _, _, hmidW⟩ := evalExpr_sliceWrite_inv hwriteE
                      obtain ⟨hsWEq, rfl⟩ := evalExpr_var_eq hsW rfl
                      simp only [MutValue.mutSlice.injEq] at hsWEq
                      obtain ⟨htW, hbW, hlW⟩ := hsWEq; subst tW bW lW
                      obtain ⟨hiWEq, rfl⟩ := evalExpr_var_eq hiW rfl
                      simp only [MutValue.field.injEq] at hiWEq
                      have hiwNat : idxW = len - 1 :=
                        smallCast_slice_eq_rc sc hidxWB (by omega) hiWEq
                      subst idxW
                      obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hvW
                      rw [hmidW] at hrest3
                      dsimp only at hrest3
                      obtain ⟨_, midWP, hwriteP, hrest4⟩ := evalExpr_seq_inv hrest3
                      obtain ⟨pW, vLive, _, _, ramWP, hpW, hvLive, hwOk, _, hmidWP⟩ :=
                        evalExpr_write_inv hwriteP
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpW rfl
                      obtain ⟨v1, vBArr, _, hv1, hvBArr, rfl⟩ := evalExpr_construct2_inv hvLive
                      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                      obtain ⟨vL3, vD3, _, hvL3, hvD3, rfl⟩ := evalExpr_construct2_inv hvBArr
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL3 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD3 rfl
                      obtain ⟨_, _, _, hpWEq, _, _, _, rfl⟩ := writeRam_ok hwOk
                      simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpWEq
                      obtain ⟨rfl, rfl⟩ := hpWEq
                      rw [hmidWP] at hrest4
                      have hram1 := ramRel_arr_inplace_same_slice
                        (len' := len - 1) (newFields := pb.fields.dropLast) hram haLt hClassA hgetCell hBodyArr
                        (by omega : len - 1 < cap)
                        (encVal_type (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased)
                        (encVal_wellFormed (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased)
                        (by omega) (by omega)
                        (by rw [List.dropLast_eq_take]; simp [hFieldsLen])
                        (fun j hj => by
                          obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j (by omega)
                          refine ⟨vj, by rw [List.getElem?_set_ne (by omega)]; exact hvjGet, ?_⟩
                          simpa [List.dropLast_eq_take] using hvjEnc)
                      obtain ⟨_, midDec, hcallDec, hretP⟩ := evalExpr_seq_inv hrest4
                      obtain ⟨_, _, _, _, hvFl, hvLast, hfnDec⟩ := evalExpr_call2_inv hcallDec
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLast rfl
                      rcases midDec with ⟨h2, r2⟩
                      obtain ⟨rfl, _, fuel, st2, hdecLast, _, hram2⟩ :=
                        rt_rc_dec_spec sc rt hfnDec hram1 hvLastEnc
                      obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hretP
                      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
                      cases hfin
                      refine ⟨rfl, .ptr a, st2, cellAddr, cellClass, .refl _ _, encVal_ptr_small hClassA hLive, hram2,
                        Or.inl ⟨fuel, fun lc => ?_⟩⟩
                      have hmapDrop : (pb.fields.map PhysPVal.val).dropLast =
                          pb.fields.dropLast.map PhysPVal.val := by
                        rw [List.dropLast_eq_take, List.dropLast_eq_take, List.length_map, List.map_take]
                      have hneNil : pb.fields.dropLast ≠ [] := by
                        intro heq
                        have hlen0 := congrArg List.length heq
                        rw [List.dropLast_eq_take] at hlen0; simp [hFieldsLen] at hlen0; omega
                      have hgetLast? : pb.fields.getLast? = some (pb.fields[len - 1]'(by omega)) := by
                        have hidxEq : pb.fields.length - 1 = len - 1 := by omega
                        simp [List.getLast?_eq_getElem?, hidxEq]
                      have hInP : st.inPlace .pop [.ptr a] =
                          some (a, [pb.fields[len - 1]'(by omega)]) := by
                        simp [PhysState.inPlace, PhysState.uniqueBody, hstCell, hgetLast?]
                      simp only [PhysState.evalArr, List.map_cons, List.map_nil, IxCC.Src.ArrOp.eval,
                        physPModel, PhysPVal.asArr, asArr_ptr_arr hstCell hCtor, Option.map_some,
                        hmapDrop, physPvals_map_val]
                      cases hdl : pb.fields.dropLast with
                      | nil => exact absurd hdl hneNil
                      | cons y ys =>
                        simp only [PhysState.placeArr, hInP, PhysState.placeInPlace, ← hdl,
                          hdecLast, bind, Option.bind]
                    · -- Shared CoW pop (`len ≥ 2, rc ≥ 2`)
                      have hrcNe1 : ((1 : Nat) : F) ≠ (rc : F) := fun h1 =>
                        hrc1 ((smallCast_rc_eq_one sc hRcLt).mp h1)
                      obtain ⟨rc', hrcEq⟩ : ∃ rc', rc = rc' + 2 := ⟨rc - 2, by omega⟩
                      simp only [selectArm, MutPattern.bindings] at hselRc
                      rw [ite_eq_right_of_eq_false _ _ (eq_false hrcNe0),
                        ite_eq_right_of_eq_false _ _ (eq_false hrcNe1)] at hselRc
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
                      obtain ⟨rfl, rfl⟩ := hselRc
                      have hoA := ramRel_cellOwnsSlice_of_arr hram haLt hgetCell
                      have hNoHdr := hram.sliceNoCell a base cap hoA
                      obtain ⟨vLen1, midSub, hsub, hrest1⟩ := evalExpr_letBind_inv hbrRc
                      obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hsub
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                      obtain ⟨rfl, hmidSub⟩ := evalExpr_literal_inv hx2; cases hmidSub
                      simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
                      rw [nat_cast_sub_one (by omega)] at hrest1
                      obtain ⟨vNewData, midAlloc, hallocSlice, hrest2⟩ :=
                        evalExpr_letBind_inv hrest1
                      obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB, rfl, hmidAlloc⟩ :=
                        evalExpr_allocSlice_inv hallocSlice
                      obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                      obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                      simp only [MutValue.field.injEq] at hlenEq
                      have hlenNat : lenAlloc = len - 1 :=
                        smallCast_slice_eq_rc sc hlenB (by omega) hlenEq
                      subst lenAlloc
                      have hlen1Ne0 : len - 1 ≠ 0 := by omega
                      simp only [hlen1Ne0, ↓reduceIte, MutValue.type, valTy] at hrest2
                      rw [hmidAlloc] at hrest2
                      have ⟨hram1, hdisj1⟩ :=
                        ramRel_allocSlice hram (.construct valEnumName "E" []) (len - 1)
                      obtain ⟨_, midC, hcallC, hrest3⟩ := evalExpr_seq_inv hrest2
                      obtain ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, hfnC⟩ :=
                        evalExpr_call5_inv hcallC
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c1 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c2 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c3
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c4 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5
                      rcases midC with ⟨hC, rC⟩
                      obtain ⟨rfl, _, st1, hincDrop, _, hramC, hdisjC, hcp⟩ :=
                        rt_arr_copy_inc_spec (elems := pb.fields.dropLast)
                          sc rt hfnC hram1 hBasePos (by simp; omega)
                          hNoHdr hdisj1 (Or.inl hBaseEnd)
                          (by unfold rcLimit; omega) (by omega) (by omega)
                          (by unfold rcLimit; omega)
                          (fun _ => ⟨by omega, by omega⟩)
                          (by rw [List.dropLast_eq_take]; simp [hFieldsLen])
                          (fun k hk => by
                            obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems k (by omega)
                            refine ⟨vk, ?_, by simpa [List.dropLast_eq_take] using hvkEnc⟩
                            rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                            exact hvkGet)
                      have hfreshC : BodyFreshForRam ctors st1 cellAddr cellClass rC .small
                          (physArrBody pb.fields.dropLast)
                          (.construct objBodySEnumName "Arr"
                            [.field ((len - 1 : Nat) : F), .mutSlice valTy ram.length (len - 1)]) := by
                        refine freshArrBody_of_slice hdisjC (by omega) (le_refl (len - 1))
                          (by omega) (by rw [List.dropLast_eq_take]; simp [hFieldsLen])
                          ?_ (fun _ h1 h2 => by omega)
                        intro j hj
                        obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j (by omega)
                        refine ⟨vj, ?_, by simpa [List.dropLast_eq_take] using hvjEnc⟩
                        have h1 := hcp j (by omega)
                        simp only [Nat.zero_add] at h1
                        rw [h1, List.getElem?_append_left (by omega)]
                        exact hvjGet
                      obtain ⟨_, midDec, hcallDec, hcallAlloc⟩ := evalExpr_seq_inv hrest3
                      obtain ⟨_, _, _, _, hvFl, hvA, hfnDec⟩ := evalExpr_call2_inv hcallDec
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
                      rcases midDec with ⟨hDec, rDec⟩
                      obtain ⟨rfl, _, fuel, st2, hdecA, hfDec, hramDec⟩ :=
                        rt_rc_dec_spec sc rt hfnDec hramC (.ptr hLive)
                      have hfreshDec := BodyFreshForRam.of_decFrame hfDec hfreshC
                      obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                      obtain ⟨_, _, _, _, hvFl2, hvNewBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl2 rfl
                      obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvNewBody
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                      have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramDec hfreshDec
                      cases hst' : st2.allocCell (physArrBody pb.fields.dropLast) with
                      | mk aNew st' =>
                        rw [hst'] at halloc
                        obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram'⟩ := halloc
                        exact ⟨rfl, .ptr aNew, st', cellAddr', cellClass', hext, hencRes, hram',
                          Or.inr ⟨a, rc', aNew, fuel, pb, st1, st2, rfl,
                            hrcEq ▸ hstCell, by simp [hCtor, IxCC.Fir.arrInfo],
                            by omega, hincDrop, hdecA, hst', rfl⟩⟩

/-- Helper lemma: `placeCopy` on non-empty `us` matches `evalArr` for operations with
`inPlace = none` (`append`, `extract`, `copySlice`, `ofList`). -/
private theorem evalArr_of_placeCopy_nonempty {fuel : Nat} {st st₁ st₂ st₃ : PhysState}
    {op : IxCC.Src.ArrOp} {pvs us : List PhysVal} {aNew : Nat}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    (heval : op.eval (physPModel st lc) (pvs.map .val) = .ok (.arr (us.map .val)))
    (hne : us ≠ [])
    (hinp : st.inPlace op pvs = none)
    (hinc : st.rcIncList us = some st₁)
    (halloc : st₁.allocCell (physArrBody us) = (aNew, st₂))
    (hdec : st₂.rcDecList fuel (physConsumedVals (IxCC.Own.Plain.arrSig op).args pvs) = some st₃) :
    st.evalArr fuel op pvs lc = some (.ptr aNew, st₃) := by
  simp only [PhysState.evalArr, heval, physPvals_map_val]
  cases hus : us with
  | nil => exact absurd hus hne
  | cons y ys =>
    simp only [PhysState.placeArr, hinp, PhysState.placeCopy, ← hus, hinc, halloc, hdec,
      bind, Option.bind]

/-- Helper lemma: `placeEmpty` matches `evalArr` when the array result is empty. -/
private theorem evalArr_of_placeEmpty {fuel : Nat} {st st₁ : PhysState}
    {op : IxCC.Src.ArrOp} {pvs : List PhysVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    (heval : op.eval (physPModel st lc) (pvs.map .val) = .ok (.arr []))
    (hdec : st.rcDecList fuel (physConsumedVals (IxCC.Own.Plain.arrSig op).args pvs) = some st₁) :
    st.evalArr fuel op pvs lc = some (.imm (.ctor0 (IxCC.Fir.arrInfo 0)), st₁) := by
  simp [PhysState.evalArr, heval, physPvals, PhysState.placeArr, PhysState.placeEmpty, hdec]

/-- 21. Backward spec for `rt_arr_append(fl, a, b)`. -/
theorem rt_arr_append_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvA pvB : PhysVal} {mvA mvB : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrAppendName [flPtr, mvA, mvB] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncVal ctors cellAddr cellClass pvA mvA)
    (hencB : EncVal ctors cellAddr cellClass pvB mvB) :
    heap' = heap ∧
      ∃ (fuel : Nat) (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        (∀ lc, st.evalArr fuel .append [pvA, pvB] lc = some (pv', st')) ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_fn_inv rt.hasArrAppend hev
  simp only [fn_arr_append, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    bodyArrE, valArr0E, valPSE, valPtrOfE, valEE, pValArr0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pCellFreeOf, cellEnumNameOf, pBodyArr,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutT hselT hbrT =>
    obtain ⟨vA', vB', _, hvA', hvB', rfl⟩ := evalExpr_tuple2_inv hscrutT
    obtain ⟨hvAEq, rfl⟩ := evalExpr_var_eq hvA' rfl; subst vA'
    obtain ⟨hvBEq, rfl⟩ := evalExpr_var_eq hvB' rfl; subst vB'
    cases hencA with
    | nat _ | erased | ctor0 _ _ _ _ =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselT
      obtain ⟨rfl, rfl⟩ := hselT
      exact False.elim (trapValE_impossible hbrT)
    | arr0 =>
      cases hencB with
      | nat _ | erased | ctor0 _ _ _ _ =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        exact False.elim (trapValE_impossible hbrT)
      | arr0 =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
          bind, Option.bind, pure, List.append_nil] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrT
        cases hfin
        refine ⟨rfl, 1, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass, fun lc => ?_,
          .refl _ _, .arr0, hram⟩
        exact evalArr_of_placeEmpty (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0])
          (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])
      | @ptr b hLiveB =>
        cases hClassB : cellClass b with
        | medium | large =>
          simp only [hClassB, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselT
          obtain ⟨rfl, rfl⟩ := hselT
          exact False.elim (trapValE_impossible hbrT)
        | small =>
        simp only [hClassB, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        cases hbrT with
        | matchValue hreadB hselB hbrB =>
          obtain ⟨pB, hpB, hreadBOk⟩ := evalExpr_read_inv hreadB
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpB rfl
          obtain ⟨_, _, hpBEq, hgetCellB, htyCellB⟩ := readRam_ok hreadBOk
          simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpBEq
          obtain ⟨rfl, rfl⟩ := hpBEq
          obtain ⟨pcB, hstCellB, hbLt, _, _, hpcEncB⟩ := ramRel_get_cell hram hgetCellB htyCellB
          cases hpcEncB with
          | free _ =>
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.append_nil] at hselB
            obtain ⟨rfl, rfl⟩ := hselB
            exact False.elim (trapValE_impossible hbrB)
          | @live rcB pbB mvBodyB _ _ hBodyB =>
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.cons_append, List.nil_append] at hselB
            obtain ⟨rfl, rfl⟩ := hselB
            cases hbrB with
            | matchValue hscrutBB hselBB hbrBB =>
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutBB rfl
              cases hBodyB with
              | shell _ _ _ =>
                simp only [selectArm, MutPattern.bindings] at hselBB
                obtain ⟨rfl, rfl⟩ := hselBB
                exact False.elim (trapValE_impossible hbrBB)
              | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
                have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
                simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselBB
                obtain ⟨rfl, rfl⟩ := hselBB
                exact False.elim (trapValE_impossible hbrBB)
              | @arr _ lenB baseB capB hCtorB hLenBPos hLenBLeCap hCapBLt hFieldsBLen
                  hBaseBPos hBaseBEnd hElemsB _ =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                  bind, Option.bind, pure, List.cons_append, List.nil_append] at hselBB
                obtain ⟨rfl, rfl⟩ := hselBB
                cases hbrBB with
                | matchValue hscrutLB hselLB hbrLB =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLB rfl
                  have hne0B : ((0 : Nat) : F) ≠ (lenB : F) := fun h0 => by
                    have := (smallCast_rc_eq_zero sc (by omega)).mp h0; omega
                  simp only [selectArm, MutPattern.bindings] at hselLB
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hne0B)] at hselLB
                  obtain ⟨rfl, rfl⟩ := hselLB
                  have hoB := ramRel_cellOwnsSlice_of_arr hram hbLt hgetCellB
                  have hNoHdrB := hram.sliceNoCell b baseB capB hoB
                  obtain ⟨vNewData, midAlloc, hallocSlice, hrest1⟩ := evalExpr_letBind_inv hbrLB
                  obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB', rfl, hmidAlloc⟩ :=
                    evalExpr_allocSlice_inv hallocSlice
                  obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                  obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                  simp only [MutValue.field.injEq] at hlenEq
                  have hlenNat : lenAlloc = lenB :=
                    smallCast_slice_eq_rc sc hlenB' (by omega) hlenEq
                  subst lenAlloc
                  have hlenBNe0 : lenB ≠ 0 := by omega
                  simp only [hlenBNe0, ↓reduceIte, MutValue.type, valTy] at hrest1
                  rw [hmidAlloc] at hrest1
                  have ⟨hram1, hdisj1⟩ :=
                    ramRel_allocSlice hram (.construct valEnumName "E" []) lenB
                  obtain ⟨_, midC, hcallC, hcallAlloc⟩ := evalExpr_seq_inv hrest1
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, hfnC⟩ :=
                    evalExpr_call5_inv hcallC
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c1 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c2 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c3
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c4 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5
                  rcases midC with ⟨hC, rC⟩
                  obtain ⟨rfl, _, st1, hincB, _, hramC, hdisjC, hcp⟩ :=
                    rt_arr_copy_inc_spec sc rt hfnC hram1 hBaseBPos (by simp; omega)
                      hNoHdrB hdisj1 (Or.inl hBaseBEnd)
                      (by unfold rcLimit; omega) (by omega) (by omega) (by unfold rcLimit; omega)
                      (fun _ => ⟨hLenBLeCap, by omega⟩) (by omega)
                      (fun k hk => by
                        obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsB k (by omega)
                        refine ⟨vk, ?_, hvkEnc⟩
                        rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                        exact hvkGet)
                  have hfreshC : BodyFreshForRam ctors st1 cellAddr cellClass rC .small (physArrBody pbB.fields)
                      (.construct objBodySEnumName "Arr"
                        [.field (lenB : F), .mutSlice valTy ram.length lenB]) := by
                    refine freshArrBody_of_slice hdisjC hLenBPos (le_refl lenB) (by omega)
                      hFieldsBLen ?_ (fun _ h1 h2 => by omega)
                    intro j hj
                    obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsB j hj
                    refine ⟨vj, ?_, hvjEnc⟩
                    have h1 := hcp j (by omega)
                    simp only [Nat.zero_add] at h1
                    rw [h1, List.getElem?_append_left (by omega)]
                    exact hvjGet
                  obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                  obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                  obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                  have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramC hfreshC
                  cases hst2 : st1.allocCell (physArrBody pbB.fields) with
                  | mk aNew st2 =>
                    rw [hst2] at halloc
                    obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram2⟩ := halloc
                    refine ⟨rfl, 1, .ptr aNew, st2, cellAddr', cellClass', fun lc => ?_, hext, hencRes, hram2⟩
                    have hneNil : pbB.fields ≠ [] := fun heq => by
                      have := congrArg List.length heq; simp [hFieldsBLen] at this; omega
                    exact evalArr_of_placeCopy_nonempty
                      (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0,
                        asArr_ptr_arr hstCellB hCtorB])
                      hneNil rfl hincB hst2
                      (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])
    | @ptr a hLiveA =>
      cases hClassA : cellClass a with
      | medium | large =>
        simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        exact False.elim (trapValE_impossible hbrT)
      | small =>
      cases hencB with
      | nat _ | erased | ctor0 _ _ _ _ =>
        simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        exact False.elim (trapValE_impossible hbrT)
      | arr0 =>
        simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        cases hbrT with
        | matchValue hreadA hselA hbrA =>
          obtain ⟨pA, hpA, hreadAOk⟩ := evalExpr_read_inv hreadA
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpA rfl
          obtain ⟨_, _, hpAEq, hgetCellA, htyCellA⟩ := readRam_ok hreadAOk
          simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpAEq
          obtain ⟨rfl, rfl⟩ := hpAEq
          obtain ⟨pcA, hstCellA, haLt, _, _, hpcEncA⟩ := ramRel_get_cell hram hgetCellA htyCellA
          cases hpcEncA with
          | free _ =>
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.append_nil] at hselA
            obtain ⟨rfl, rfl⟩ := hselA
            exact False.elim (trapValE_impossible hbrA)
          | @live rcA pbA mvBodyA _ _ hBodyA =>
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.cons_append, List.nil_append] at hselA
            obtain ⟨rfl, rfl⟩ := hselA
            cases hbrA with
            | matchValue hscrutBA hselBA hbrBA =>
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutBA rfl
              cases hBodyA with
              | shell _ _ _ =>
                simp only [selectArm, MutPattern.bindings] at hselBA
                obtain ⟨rfl, rfl⟩ := hselBA
                exact False.elim (trapValE_impossible hbrBA)
              | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
                have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
                simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselBA
                obtain ⟨rfl, rfl⟩ := hselBA
                exact False.elim (trapValE_impossible hbrBA)
              | @arr _ lenA baseA capA hCtorA hLenAPos hLenALeCap hCapALt hFieldsALen
                  hBaseAPos hBaseAEnd hElemsA _ =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                  bind, Option.bind, pure, List.cons_append, List.nil_append] at hselBA
                obtain ⟨rfl, rfl⟩ := hselBA
                cases hbrBA with
                | matchValue hscrutLA hselLA hbrLA =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLA rfl
                  have hne0A : ((0 : Nat) : F) ≠ (lenA : F) := fun h0 => by
                    have := (smallCast_rc_eq_zero sc (by omega)).mp h0; omega
                  simp only [selectArm, MutPattern.bindings] at hselLA
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hne0A)] at hselLA
                  obtain ⟨rfl, rfl⟩ := hselLA
                  have hoA := ramRel_cellOwnsSlice_of_arr hram haLt hgetCellA
                  have hNoHdrA := hram.sliceNoCell a baseA capA hoA
                  obtain ⟨vNewData, midAlloc, hallocSlice, hrest1⟩ := evalExpr_letBind_inv hbrLA
                  obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB', rfl, hmidAlloc⟩ :=
                    evalExpr_allocSlice_inv hallocSlice
                  obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                  obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                  simp only [MutValue.field.injEq] at hlenEq
                  have hlenNat : lenAlloc = lenA :=
                    smallCast_slice_eq_rc sc hlenB' (by omega) hlenEq
                  subst lenAlloc
                  have hlenANe0 : lenA ≠ 0 := by omega
                  simp only [hlenANe0, ↓reduceIte, MutValue.type, valTy] at hrest1
                  rw [hmidAlloc] at hrest1
                  have ⟨hram1, hdisj1⟩ :=
                    ramRel_allocSlice hram (.construct valEnumName "E" []) lenA
                  obtain ⟨_, midC, hcallC, hrest2⟩ := evalExpr_seq_inv hrest1
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, hfnC⟩ :=
                    evalExpr_call5_inv hcallC
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c1 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c2 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c3
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c4 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5
                  rcases midC with ⟨hC, rC⟩
                  obtain ⟨rfl, _, st1, hincA, _, hramC, hdisjC, hcp⟩ :=
                    rt_arr_copy_inc_spec sc rt hfnC hram1 hBaseAPos (by simp; omega)
                      hNoHdrA hdisj1 (Or.inl hBaseAEnd)
                      (by unfold rcLimit; omega) (by omega) (by omega) (by unfold rcLimit; omega)
                      (fun _ => ⟨hLenALeCap, by omega⟩) (by omega)
                      (fun k hk => by
                        obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsA k (by omega)
                        refine ⟨vk, ?_, hvkEnc⟩
                        rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                        exact hvkGet)
                  have hfreshC : BodyFreshForRam ctors st1 cellAddr cellClass rC .small (physArrBody pbA.fields)
                      (.construct objBodySEnumName "Arr"
                        [.field (lenA : F), .mutSlice valTy ram.length lenA]) := by
                    refine freshArrBody_of_slice hdisjC hLenAPos (le_refl lenA) (by omega)
                      hFieldsALen ?_ (fun _ h1 h2 => by omega)
                    intro j hj
                    obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsA j hj
                    refine ⟨vj, ?_, hvjEnc⟩
                    have h1 := hcp j (by omega)
                    simp only [Nat.zero_add] at h1
                    rw [h1, List.getElem?_append_left (by omega)]
                    exact hvjGet
                  obtain ⟨vRes, midAlloc2, hcallAlloc, hrest3⟩ := evalExpr_letBind_inv hrest2
                  obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                  obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                  obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                  rcases midAlloc2 with ⟨h2, r2⟩
                  have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramC hfreshC
                  cases hst2 : st1.allocCell (physArrBody pbA.fields) with
                  | mk aNew st2 =>
                    rw [hst2] at halloc
                    obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram2⟩ := halloc
                    obtain ⟨_, midDec, hcallDec, hretRes⟩ := evalExpr_seq_inv hrest3
                    obtain ⟨_, _, _, _, hvFl2, hvA, hfnDec⟩ := evalExpr_call2_inv hcallDec
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl2 rfl
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
                    rcases midDec with ⟨h3, r3⟩
                    have hencA' : EncVal ctors cellAddr' cellClass' (.ptr a)
                        (.construct valEnumName (valPtrCtorOf (cellClass a))
                          [cellPtrOf (cellClass a) cellAddr a]) :=
                      (EncVal.ptr (F := F) (ctors := ctors) (cellClass := cellClass) hLiveA).mono hext
                    obtain ⟨rfl, _, fuel, st3, hdecA, _, hram3⟩ :=
                      rt_rc_dec_spec sc rt hfnDec hram2 hencA'
                    obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hretRes rfl
                    cases hfin
                    refine ⟨rfl, fuel, .ptr aNew, st3, cellAddr', cellClass', fun lc => ?_, hext, hencRes, hram3⟩
                    have hneNil : pbA.fields ≠ [] := fun heq => by
                      have := congrArg List.length heq; simp [hFieldsALen] at this; omega
                    exact evalArr_of_placeCopy_nonempty
                      (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0,
                        asArr_ptr_arr hstCellA hCtorA])
                      hneNil rfl hincA hst2
                      (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, hdecA])
      | @ptr b hLiveB =>
        cases hClassB : cellClass b with
        | medium | large =>
          simp only [hClassA, hClassB, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselT
          obtain ⟨rfl, rfl⟩ := hselT
          exact False.elim (trapValE_impossible hbrT)
        | small =>
        simp only [hClassA, hClassB, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        cases hbrT with
        | matchValue hreadA hselA hbrA =>
          obtain ⟨pA, hpA, hreadAOk⟩ := evalExpr_read_inv hreadA
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpA rfl
          obtain ⟨_, _, hpAEq, hgetCellA, htyCellA⟩ := readRam_ok hreadAOk
          simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpAEq
          obtain ⟨rfl, rfl⟩ := hpAEq
          obtain ⟨pcA, hstCellA, haLt, _, _, hpcEncA⟩ := ramRel_get_cell hram hgetCellA htyCellA
          cases hpcEncA with
          | free _ =>
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.append_nil] at hselA
            obtain ⟨rfl, rfl⟩ := hselA
            exact False.elim (trapValE_impossible hbrA)
          | @live rcA pbA mvBodyA _ _ hBodyA =>
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.cons_append, List.nil_append] at hselA
            obtain ⟨rfl, rfl⟩ := hselA
            cases hbrA with
            | matchValue hscrutBA hselBA hbrBA =>
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutBA rfl
              cases hBodyA with
              | shell _ _ _ =>
                simp only [selectArm, MutPattern.bindings] at hselBA
                obtain ⟨rfl, rfl⟩ := hselBA
                exact False.elim (trapValE_impossible hbrBA)
              | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
                have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
                simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselBA
                obtain ⟨rfl, rfl⟩ := hselBA
                exact False.elim (trapValE_impossible hbrBA)
              | @arr _ lenA baseA capA hCtorA hLenAPos hLenALeCap hCapALt hFieldsALen
                  hBaseAPos hBaseAEnd hElemsA _ =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                  bind, Option.bind, pure, List.cons_append, List.nil_append] at hselBA
                obtain ⟨rfl, rfl⟩ := hselBA
                cases hbrBA with
                | matchValue hreadB hselB hbrB =>
                  obtain ⟨pB, hpB, hreadBOk⟩ := evalExpr_read_inv hreadB
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpB rfl
                  obtain ⟨_, _, hpBEq, hgetCellB, htyCellB⟩ := readRam_ok hreadBOk
                  simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpBEq
                  obtain ⟨rfl, rfl⟩ := hpBEq
                  obtain ⟨pcB, hstCellB, hbLt, _, _, hpcEncB⟩ := ramRel_get_cell hram hgetCellB htyCellB
                  cases hpcEncB with
                  | free _ =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.append_nil] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (trapValE_impossible hbrB)
                  | @live rcB pbB mvBodyB _ _ hBodyB =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.cons_append, List.nil_append] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    cases hbrB with
                    | matchValue hscrutBB hselBB hbrBB =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutBB rfl
                      cases hBodyB with
                      | shell _ _ _ =>
                        simp only [selectArm, MutPattern.bindings] at hselBB
                        obtain ⟨rfl, rfl⟩ := hselBB
                        exact False.elim (trapValE_impossible hbrBB)
                      | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
                        have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
                        simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselBB
                        obtain ⟨rfl, rfl⟩ := hselBB
                        exact False.elim (trapValE_impossible hbrBB)
                      | @arr _ lenB baseB capB hCtorB hLenBPos hLenBLeCap hCapBLt hFieldsBLen
                          hBaseBPos hBaseBEnd hElemsB _ =>
                        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                          bind, Option.bind, pure, List.cons_append, List.nil_append] at hselBB
                        obtain ⟨rfl, rfl⟩ := hselBB
                        obtain ⟨vLenT, midAdd, hcallAdd, hmatchLT⟩ := evalExpr_letBind_inv hbrBB
                        obtain ⟨_, _, _, _, hvLA, hvLB, hfnAdd⟩ := evalExpr_call2_inv hcallAdd
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLA rfl
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLB rfl
                        rcases midAdd with ⟨hAdd, rAdd⟩
                        obtain ⟨hhAdd, hrAdd, hlenTLt, hresAdd⟩ :=
                          PrimSpec.p_add31_sound rt.hasPrims sc
                            (by unfold PrimSpec.rcLimit rcLimit at *; omega)
                            (by unfold PrimSpec.rcLimit rcLimit at *; omega) hfnAdd
                        subst hAdd rAdd vLenT
                        have hlenTRc : lenA + lenB < rcLimit := by
                          unfold PrimSpec.rcLimit rcLimit at *; omega
                        cases hmatchLT with
                        | matchValue hscrutLT hselLT hbrLT =>
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLT rfl
                          have hne0T : ((0 : Nat) : F) ≠ ((lenA + lenB : Nat) : F) := fun h0 => by
                            have := (smallCast_rc_eq_zero sc hlenTRc).mp h0; omega
                          simp only [selectArm, MutPattern.bindings] at hselLT
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0T)] at hselLT
                          obtain ⟨rfl, rfl⟩ := hselLT
                          have hoA := ramRel_cellOwnsSlice_of_arr hram haLt hgetCellA
                          have hoB := ramRel_cellOwnsSlice_of_arr hram hbLt hgetCellB
                          have hNoHdrA := hram.sliceNoCell a baseA capA hoA
                          have hNoHdrB := hram.sliceNoCell b baseB capB hoB
                          obtain ⟨vNewData, midAlloc, hallocSlice, hrest1⟩ :=
                            evalExpr_letBind_inv hbrLT
                          obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB', rfl, hmidAlloc⟩ :=
                            evalExpr_allocSlice_inv hallocSlice
                          obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                          obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                          simp only [MutValue.field.injEq] at hlenEq
                          have hlenNat : lenAlloc = lenA + lenB :=
                            smallCast_slice_eq_rc sc hlenB' hlenTRc hlenEq
                          subst lenAlloc
                          have hlenTNe0 : lenA + lenB ≠ 0 := by omega
                          simp only [hlenTNe0, ↓reduceIte, MutValue.type, valTy] at hrest1
                          rw [hmidAlloc] at hrest1
                          have ⟨hram1, hdisj1⟩ :=
                            ramRel_allocSlice hram (.construct valEnumName "E" []) (lenA + lenB)
                          -- Copy 1: `a[0..lenA)` → `new[0..lenA)`
                          obtain ⟨_, midC1, hcallC1, hrest2⟩ := evalExpr_seq_inv hrest1
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, c11, c12, c13, c14, c15, hfnC1⟩ :=
                            evalExpr_call5_inv hcallC1
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c11 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c12 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c13
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c14 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c15
                          rcases midC1 with ⟨hC1, rC1⟩
                          obtain ⟨rfl, _, st1a, hincA, hfC1, hramC1, hdisjC1, hcp1⟩ :=
                            rt_arr_copy_inc_spec sc rt hfnC1 hram1 hBaseAPos (by simp; omega)
                              hNoHdrA hdisj1 (Or.inl hBaseAEnd)
                              (by unfold rcLimit; omega) (by omega) hlenTRc
                              (by unfold rcLimit; omega)
                              (fun _ => ⟨hLenALeCap, by omega⟩) (by omega)
                              (fun k hk => by
                                obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsA k (by omega)
                                refine ⟨vk, ?_, hvkEnc⟩
                                rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                                exact hvkGet)
                          have hrC1SrcB : ∀ j < capB, rC1[baseB + j]? = ram[baseB + j]? := by
                            intro j hj
                            have hne0' : baseB + j ≠ 0 := by omega
                            have hneH' : ∀ x < st.cells.length, baseB + j ≠ cellAddr x :=
                              fun x hx heq => hNoHdrB x hx ⟨by omega, by omega⟩
                            have hout' : ¬ (ram.length + 0 ≤ baseB + j ∧
                                baseB + j < ram.length + 0 + (lenA - 0)) := by omega
                            rw [hfC1.2.1.2 (baseB + j) hne0' hneH' hout',
                              List.getElem?_append_left (by omega)]
                          -- Copy 2: `b[0..lenB)` → `new[lenA..lenA+lenB)`
                          obtain ⟨_, midC2, hcallC2, hrest3⟩ := evalExpr_seq_inv hrest2
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, c21, c22, c23, c24, c25, hfnC2⟩ :=
                            evalExpr_call5_inv hcallC2
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c21 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c22 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c23
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c24 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c25 rfl
                          rcases midC2 with ⟨hC2, rC2⟩
                          obtain ⟨rfl, _, st1, hincB, hfC2, hramC2, hdisjC2, hcp2⟩ :=
                            rt_arr_copy_inc_spec sc rt hfnC2 hramC1 hBaseBPos
                              (by rw [hfC1.2.1.1]; simp; omega)
                              (by rw [hfC1.1]; exact hNoHdrB)
                              hdisjC1 (Or.inl hBaseBEnd)
                              (by unfold rcLimit; omega) (by omega) hlenTRc (by omega)
                              (fun _ => ⟨hLenBLeCap, by omega⟩) (by omega)
                              (fun k hk => by
                                obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsB k (by omega)
                                refine ⟨vk, ?_, hvkEnc⟩
                                rw [Nat.zero_add, hrC1SrcB k (by omega)]
                                exact hvkGet)
                          have hfreshC2 : BodyFreshForRam ctors st1 cellAddr cellClass rC2 .small
                              (physArrBody (pbA.fields ++ pbB.fields))
                              (.construct objBodySEnumName "Arr"
                                [.field ((lenA + lenB : Nat) : F),
                                 .mutSlice valTy ram.length (lenA + lenB)]) := by
                            refine freshArrBody_of_slice hdisjC2 (by omega) (le_refl (lenA + lenB))
                              hlenTRc (by simp [hFieldsALen, hFieldsBLen]) ?_
                              (fun _ h1 h2 => by omega)
                            intro j hj
                            by_cases hjA : j < lenA
                            · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsA j hjA
                              have hne0' : ram.length + j ≠ 0 := by have := hdisjC1.1; omega
                              have hneH' : ∀ x < st1a.cells.length, ram.length + j ≠ cellAddr x :=
                                fun x hx heq => hdisjC1.2.2.1 x hx ⟨by omega, by omega⟩
                              have hout' : ¬ (ram.length + lenA ≤ ram.length + j ∧
                                  ram.length + j < ram.length + lenA + (lenB - 0)) := by omega
                              refine ⟨vj, ?_, ?_⟩
                              · rw [hfC2.2.1.2 (ram.length + j) hne0' hneH' hout']
                                have h1 := hcp1 j (by omega)
                                simp only [Nat.zero_add] at h1
                                rw [h1, List.getElem?_append_left (by omega)]
                                exact hvjGet
                              · have hlt' : j < pbA.fields.length := by omega
                                rw [List.getElem_append_left hlt']; exact hvjEnc
                            · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsB (j - lenA) (by omega)
                              refine ⟨vj, ?_, ?_⟩
                              · have h2 := hcp2 (j - lenA) (by omega)
                                have hidxEq : lenA + (j - lenA) = j := by omega
                                rw [hidxEq, Nat.zero_add] at h2
                                rw [h2, hrC1SrcB (j - lenA) (by omega)]
                                exact hvjGet
                              · have hge' : pbA.fields.length ≤ j := by omega
                                rw [List.getElem_append_right hge']
                                simpa [hFieldsALen] using hvjEnc
                          obtain ⟨vRes, midAlloc2, hcallAlloc, hrest4⟩ :=
                            evalExpr_letBind_inv hrest3
                          obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                          obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                          obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                          rcases midAlloc2 with ⟨h2, r2⟩
                          have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramC2 hfreshC2
                          cases hst2 : st1.allocCell (physArrBody (pbA.fields ++ pbB.fields)) with
                          | mk aNew st2 =>
                            rw [hst2] at halloc
                            obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram2⟩ := halloc
                            obtain ⟨_, midDec, hcallDec, hretRes⟩ := evalExpr_seq_inv hrest4
                            obtain ⟨_, _, _, _, hvFl2, hvA, hfnDec⟩ := evalExpr_call2_inv hcallDec
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl2 rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
                            rcases midDec with ⟨h3, r3⟩
                            have hencA' : EncVal ctors cellAddr' cellClass' (.ptr a)
                                (.construct valEnumName (valPtrCtorOf (cellClass a))
                                  [cellPtrOf (cellClass a) cellAddr a]) :=
                              (EncVal.ptr (F := F) (ctors := ctors) (cellClass := cellClass) hLiveA).mono hext
                            obtain ⟨rfl, _, fuel, st3, hdecA, _, hram3⟩ :=
                              rt_rc_dec_spec sc rt hfnDec hram2 hencA'
                            obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hretRes rfl
                            cases hfin
                            refine ⟨rfl, fuel, .ptr aNew, st3, cellAddr', cellClass', fun lc => ?_,
                              hext, hencRes, hram3⟩
                            have hneNil : pbA.fields ++ pbB.fields ≠ [] := fun heq => by
                              have := congrArg List.length heq
                              simp [hFieldsALen, hFieldsBLen] at this; omega
                            exact evalArr_of_placeCopy_nonempty
                              (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                                asArr_ptr_arr hstCellA hCtorA, asArr_ptr_arr hstCellB hCtorB])
                              hneNil rfl (rcIncList_append hincA hincB) hst2
                              (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, hdecA])

/-- 22. Backward spec for `rt_arr_extract(fl, a, start, stop)`. -/
theorem rt_arr_extract_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvA pvStart pvStop : PhysVal}
    {mvA mvStart mvStop : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrExtractName [flPtr, mvA, mvStart, mvStop] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncVal ctors cellAddr cellClass pvA mvA)
    (hencStart : EncVal ctors cellAddr cellClass pvStart mvStart)
    (hencStop : EncVal ctors cellAddr cellClass pvStop mvStop) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        (∀ lc, st.evalArr 0 .extract [pvA, pvStart, pvStop] lc = some (pv', st')) ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_fn_inv rt.hasArrExtract hev
  simp only [fn_arr_extract, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    subE, bodyArrE, valArr0E, valPSE, valPtrOfE, valEE, pValN, pValArr0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pCellFreeOf, cellEnumNameOf, pBodyArr,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutT hselT hbrT =>
    obtain ⟨vS, vE, _, hvS, hvE, rfl⟩ := evalExpr_tuple2_inv hscrutT
    obtain ⟨hvSEq, rfl⟩ := evalExpr_var_eq hvS rfl; subst vS
    obtain ⟨hvEEq, rfl⟩ := evalExpr_var_eq hvE rfl; subst vE
    cases hencStart with
    | erased | ctor0 _ _ _ _ | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselT
      obtain ⟨rfl, rfl⟩ := hselT
      exact False.elim (trapValE_impossible hbrT)
    | ptr _ =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, ne_valPtrCtorOf_N, and_false, ↓reduceIte] at hselT
      obtain ⟨rfl, rfl⟩ := hselT
      exact False.elim (trapValE_impossible hbrT)
    | @nat nStart sLo sHi hStartU =>
      cases hencStop with
      | erased | ctor0 _ _ _ _ | arr0 =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        exact False.elim (trapValE_impossible hbrT)
      | ptr _ =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, ne_valPtrCtorOf_N, and_false, ↓reduceIte] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        exact False.elim (trapValE_impossible hbrT)
      | @nat nStop eLo eHi hStopU =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
          pure, List.cons_append, List.nil_append, List.append_nil] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        cases hbrT with
        | matchValue hscrutA hselA hbrA =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
          cases hencA with
          | nat _ | erased | ctor0 _ _ _ _ =>
            simp only [selectArm, MutPattern.bindings] at hselA
            obtain ⟨rfl, rfl⟩ := hselA
            exact False.elim (trapValE_impossible hbrA)
          | arr0 =>
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
            obtain ⟨rfl, rfl⟩ := hselA
            obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrA
            cases hfin
            refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass, fun lc => ?_,
              .refl _ _, .arr0, hram⟩
            exact evalArr_of_placeEmpty
              (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, PhysPVal.asNat,
                asArr_arr0, IxCC.Src.ArraySpec.extractList])
              (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])
          | @ptr a hLive =>
            cases hClassA : cellClass a with
            | medium | large =>
              simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
              obtain ⟨rfl, rfl⟩ := hselA
              exact False.elim (trapValE_impossible hbrA)
            | small =>
            simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.append_nil] at hselA
            obtain ⟨rfl, rfl⟩ := hselA
            cases hbrA with
            | matchValue hreadP hselP hbrP =>
              obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
              obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
              simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
              obtain ⟨rfl, rfl⟩ := hpEq
              obtain ⟨pc, hstCell, haLt, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
              cases hpcEnc with
              | free _ =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                  Option.bind, pure, List.append_nil] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                exact False.elim (trapValE_impossible hbrP)
              | @live rc pb mvBody _ _ hBody =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                  Option.bind, pure, List.cons_append, List.nil_append] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                cases hbrP with
                | matchValue hscrutB hselB hbrB =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
                  cases hBody with
                  | shell _ _ _ =>
                    simp only [selectArm, MutPattern.bindings] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (trapValE_impossible hbrB)
                  | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
                    have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
                    simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (trapValE_impossible hbrB)
                  | @arr _ len base cap hCtor hLenPos hLenLeCap hCapLt hFieldsLen
                      hBasePos hBaseEnd hElems _ =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.cons_append, List.nil_append] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    obtain ⟨vStartC, midS, hclampS, hrest1⟩ := evalExpr_letBind_inv hbrB
                    rcases midS with ⟨hS, rS⟩
                    obtain ⟨hhS, hrS, hresS⟩ :=
                      evalExpr_clampU64ToLen_inv sc rt hclampS rfl rfl rfl hStartU (by omega)
                    subst hS rS vStartC
                    obtain ⟨vStopC, midE, hclampE, hmatchBlt⟩ := evalExpr_letBind_inv hrest1
                    rcases midE with ⟨hE, rE⟩
                    obtain ⟨hhE, hrE, hresE⟩ :=
                      evalExpr_clampU64ToLen_inv sc rt hclampE rfl rfl rfl hStopU (by omega)
                    subst hE rE vStopC
                    set s0 := min nStart len
                    set e0 := min nStop len
                    have hs0Le : s0 ≤ len := Nat.min_le_right _ _
                    have he0Le : e0 ≤ len := Nat.min_le_right _ _
                    have hs0Lt : s0 < rcLimit := by omega
                    have he0Lt : e0 < rcLimit := by omega
                    cases hmatchBlt with
                    | matchValue hscrutBlt hselBlt hbrBlt =>
                      obtain ⟨_, _, _, _, hv1, hv2, hfnBlt⟩ := evalExpr_call2_inv hscrutBlt
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
                      obtain ⟨rfl, _, hresBlt⟩ := evalFn_eq_store
                        (fun h => PrimSpec.p_blt31_sound rt.hasPrims sc
                          (by unfold PrimSpec.rcLimit rcLimit at *; omega)
                          (by unfold PrimSpec.rcLimit rcLimit at *; omega) h) hfnBlt
                      subst hresBlt
                      have hexMap : IxCC.Src.ArraySpec.extractList (pb.fields.map PhysPVal.val)
                          nStart nStop =
                          (IxCC.Src.ArraySpec.extractList pb.fields nStart nStop).map PhysPVal.val := by
                        simp [IxCC.Src.ArraySpec.extractList, List.map_take, List.map_drop]
                      by_cases hilt : s0 < e0
                      · have hdec : decide (s0 < e0) = true := decide_eq_true hilt
                        have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
                        simp only [hdec, PrimSpec.boolToNat, ↓reduceIte, selectArm,
                          MutPattern.bindings] at hselBlt
                        rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne1)] at hselBlt
                        obtain ⟨rfl, rfl⟩ := hselBlt
                        have hoA := ramRel_cellOwnsSlice_of_arr hram haLt hgetCell
                        have hNoHdr := hram.sliceNoCell a base cap hoA
                        obtain ⟨vOutLen, midSub, hsub, hrest2⟩ := evalExpr_letBind_inv hbrBlt
                        obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hsub
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                        obtain ⟨rfl, hmidSub⟩ := evalExpr_var_eq hx2 rfl; cases hmidSub
                        simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
                        rw [nat_cast_sub (Nat.le_of_lt hilt)] at hrest2
                        obtain ⟨vNewData, midAlloc, hallocSlice, hrest3⟩ :=
                          evalExpr_letBind_inv hrest2
                        obtain ⟨vInit, _, lenAlloc, hM2, rM2, hinit, hlenE, hlenB', rfl, hmidAlloc⟩ :=
                          evalExpr_allocSlice_inv hallocSlice
                        obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                        obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                        simp only [MutValue.field.injEq] at hlenEq
                        have hlenNat : lenAlloc = e0 - s0 :=
                          smallCast_slice_eq_rc sc hlenB' (by omega) hlenEq
                        subst lenAlloc
                        have houtNe0 : e0 - s0 ≠ 0 := by omega
                        simp only [houtNe0, ↓reduceIte, MutValue.type, valTy] at hrest3
                        rw [hmidAlloc] at hrest3
                        have ⟨hram1, hdisj1⟩ :=
                          ramRel_allocSlice hram (.construct valEnumName "E" []) (e0 - s0)
                        obtain ⟨_, midC, hcallC, hcallAlloc⟩ := evalExpr_seq_inv hrest3
                        obtain ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, hfnC⟩ :=
                          evalExpr_call5_inv hcallC
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c1 rfl
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c2 rfl
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c3 rfl
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c4 rfl
                        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5
                        rcases midC with ⟨hC, rC⟩
                        set out := IxCC.Src.ArraySpec.extractList pb.fields nStart nStop
                        have houtLen : out.length = e0 - s0 := by
                          simpa [out, s0, e0, hFieldsLen] using
                            extractList_length pb.fields nStart nStop
                        have hs0Eq : min nStart pb.fields.length = s0 := by simp [s0, hFieldsLen]
                        have hgetOut : ∀ k (hk : k < e0 - s0),
                            out[k]'(by omega) = pb.fields[s0 + k]'(by omega) := by
                          intro k hk
                          have h1 := extractList_getElem pb.fields nStart nStop k
                            (by rw [hFieldsLen]; exact hk)
                          simpa [out, hs0Eq] using h1
                        obtain ⟨rfl, _, st1, hincOut, _, hramC, hdisjC, hcp⟩ :=
                          rt_arr_copy_inc_spec (elems := out)
                            sc rt hfnC hram1 hBasePos (by simp; omega)
                            hNoHdr hdisj1 (Or.inl hBaseEnd)
                            hs0Lt he0Lt (by omega) (by unfold rcLimit; omega)
                            (fun _ => ⟨by omega, by omega⟩) houtLen
                            (fun k hk => by
                              obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems (s0 + k) (by omega)
                              refine ⟨vk, ?_, ?_⟩
                              · rw [List.getElem?_append_left (by omega)]; exact hvkGet
                              · rw [hgetOut k hk]; exact hvkEnc)
                        have hfreshC : BodyFreshForRam ctors st1 cellAddr cellClass rC .small (physArrBody out)
                            (.construct objBodySEnumName "Arr"
                              [.field ((e0 - s0 : Nat) : F), .mutSlice valTy ram.length (e0 - s0)]) := by
                          refine freshArrBody_of_slice hdisjC (by omega) (le_refl (e0 - s0))
                            (by omega) houtLen ?_ (fun _ h1 h2 => by omega)
                          intro j hj
                          obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems (s0 + j) (by omega)
                          refine ⟨vj, ?_, ?_⟩
                          · have h1 := hcp j (by omega)
                            simp only [Nat.zero_add] at h1
                            rw [h1, List.getElem?_append_left (by omega)]
                            exact hvjGet
                          · rw [hgetOut j hj]; exact hvjEnc
                        obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                        obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                        obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                        have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramC hfreshC
                        cases hst2 : st1.allocCell (physArrBody out) with
                        | mk aNew st2 =>
                          rw [hst2] at halloc
                          obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram2⟩ := halloc
                          refine ⟨rfl, .ptr aNew, st2, cellAddr', cellClass', fun lc => ?_,
                            hext, hencRes, hram2⟩
                          have hneNil : out ≠ [] := fun heq => by
                            have h0 := congrArg List.length heq
                            simp only [houtLen, List.length_nil] at h0; omega
                          exact evalArr_of_placeCopy_nonempty
                            (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                              PhysPVal.asNat, asArr_ptr_arr hstCell hCtor, hexMap, out])
                            hneNil rfl hincOut hst2
                            (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])
                      · have hdec : decide (s0 < e0) = false := decide_eq_false hilt
                        simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
                          selectArm, MutPattern.bindings] at hselBlt
                        obtain ⟨rfl, rfl⟩ := hselBlt
                        obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrBlt
                        cases hfin
                        have hexNil : IxCC.Src.ArraySpec.extractList pb.fields nStart nStop = [] := by
                          apply List.eq_nil_of_length_eq_zero
                          rw [extractList_length, hFieldsLen]; omega
                        refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass,
                          fun lc => ?_, .refl _ _, .arr0, hram⟩
                        exact evalArr_of_placeEmpty
                          (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                            PhysPVal.asNat, asArr_ptr_arr hstCell hCtor, hexMap, hexNil])
                          (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])

/-- Factored `(P ps, P pd)` body spec for `rt_arr_copy_slice` (keeps elaboration fast and modular). -/
private theorem rt_arr_copy_slice_pp_body
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat}
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {ps pd rcS rcD lenS baseS capS lenD baseD capD srcOff dstOff copyLen : Nat}
    {soLo soHi doLo doHi lLo lHi : F}
    {pbS pbD : PhysBody}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      (.letValue (.bind "_s0")
        ((MutExpr.matchValue (.call "p_blt" [varE "_so_lo", varE "_so_hi", varE "_src_len", litE 0])
          [(.literal 1, varE "_so_lo"), (.wildcard, varE "_src_len")]).map Nat.cast) <|
        .letValue (.bind "_avail") (.binary .sub (.var "_src_len") (.var "_s0")) <|
        .letValue (.bind "_n")
          ((MutExpr.matchValue (.call "p_blt" [varE "_l_lo", varE "_l_hi", varE "_avail", litE 0])
            [(.literal 1, varE "_l_lo"), (.wildcard, varE "_avail")]).map Nat.cast) <|
        .letValue (.bind "_d0")
          ((MutExpr.matchValue (.call "p_blt" [varE "_do_lo", varE "_do_hi", varE "_dst_len", litE 0])
            [(.literal 1, varE "_do_lo"), (.wildcard, varE "_dst_len")]).map Nat.cast) <|
        .letValue (.bind "_mid_end") (.call "p_add31" [.var "_d0", .var "_n"]) <|
        .letValue (.bind "_out_len")
          (.matchValue (.call "p_blt31" [.var "_mid_end", .var "_dst_len"]) [
            (.literal ((1 : Nat) : F), .var "_dst_len"),
            (.wildcard, .var "_mid_end")
          ]) <|
        .matchValue (.var "_out_len") [
          (.literal ((0 : Nat) : F),
            .letValue .wildcard (.call rtRcDecName [.var flParamName, .var "dst"])
              (.construct valEnumName "Arr0" [])),
          (.wildcard,
            .letValue (.bind "_new_data")
              (.allocSlice (.construct valEnumName "E" []) (.var "_out_len")) <|
            .letValue .wildcard
              (.call rtArrCopyIncName
                [.var "_dst_data", .var "_new_data",
                 .literal ((0 : Nat) : F), .var "_d0", .literal ((0 : Nat) : F)]) <|
            .letValue .wildcard
              (.call rtArrCopyIncName
                [.var "_src_data", .var "_new_data",
                 .var "_s0", .binary .add (.var "_s0") (.var "_n"), .var "_d0"]) <|
            .letValue .wildcard
              (.call rtArrCopyIncName
                [.var "_dst_data", .var "_new_data",
                 .var "_mid_end", .var "_dst_len", .var "_mid_end"]) <|
            .letValue (.bind "_res")
              (.construct valEnumName "PS"
                [.call rtAllocCellSName
                  [.var flParamName,
                   .construct objBodySEnumName "Arr" [.var "_out_len", .var "_new_data"]]]) <|
            .letValue .wildcard (.call rtRcDecName [.var flParamName, .var "dst"]) <|
            .var "_res")
        ])
      (heap, ram) res (heap', ram'))
    (hluSoLo : locals.find? (·.1 == "_so_lo") = some ("_so_lo", .field soLo))
    (hluSoHi : locals.find? (·.1 == "_so_hi") = some ("_so_hi", .field soHi))
    (hluDoLo : locals.find? (·.1 == "_do_lo") = some ("_do_lo", .field doLo))
    (hluDoHi : locals.find? (·.1 == "_do_hi") = some ("_do_hi", .field doHi))
    (hluLLo : locals.find? (·.1 == "_l_lo") = some ("_l_lo", .field lLo))
    (hluLHi : locals.find? (·.1 == "_l_hi") = some ("_l_hi", .field lHi))
    (hluSrcLen : locals.find? (·.1 == "_src_len") = some ("_src_len", .field (lenS : F)))
    (hluSrcData : locals.find? (·.1 == "_src_data") = some ("_src_data", .mutSlice valTy baseS capS))
    (hluDstLen : locals.find? (·.1 == "_dst_len") = some ("_dst_len", .field (lenD : F)))
    (hluDstData : locals.find? (·.1 == "_dst_data") = some ("_dst_data", .mutSlice valTy baseD capD))
    (hluFl : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
    (hluDst : locals.find? (·.1 == "dst") = some ("dst", .construct valEnumName "PS" [cellPtrOf .small cellAddr pd]))
    (hSOU : PrimSpec.U64Val soLo soHi srcOff)
    (hDOU : PrimSpec.U64Val doLo doHi dstOff)
    (hLU : PrimSpec.U64Val lLo lHi copyLen)
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hLiveD : 0 < cellAddr pd) (hClassD : cellClass pd = .small)
    (hstCellS : st.cells[ps]? = some (PhysCell.live rcS pbS))
    (hstCellD : st.cells[pd]? = some (PhysCell.live rcD pbD))
    (hNoHdrS : ∀ x < st.cells.length, ¬ (baseS ≤ cellAddr x ∧ cellAddr x < baseS + capS))
    (hNoHdrD : ∀ x < st.cells.length, ¬ (baseD ≤ cellAddr x ∧ cellAddr x < baseD + capD))
    (hCtorS : pbS.ctor = IxCC.Fir.arrInfo lenS)
    (hLenSLeCap : lenS ≤ capS) (hCapSLt : capS < rcLimit) (hFieldsSLen : pbS.fields.length = lenS)
    (hBaseSPos : 0 < baseS) (hBaseSEnd : baseS + capS ≤ ram.length)
    (hElemsS : ∀ j (hj : j < lenS), ∃ v, ram[baseS + j]? = some v ∧
      EncVal ctors cellAddr cellClass (pbS.fields[j]'(by omega)) v)
    (hCtorD : pbD.ctor = IxCC.Fir.arrInfo lenD)
    (hLenDPos : 1 ≤ lenD) (hLenDLeCap : lenD ≤ capD) (hCapDLt : capD < rcLimit)
    (hFieldsDLen : pbD.fields.length = lenD)
    (hBaseDPos : 0 < baseD) (hBaseDEnd : baseD + capD ≤ ram.length)
    (hElemsD : ∀ j (hj : j < lenD), ∃ v, ram[baseD + j]? = some v ∧
      EncVal ctors cellAddr cellClass (pbD.fields[j]'(by omega)) v) :
    heap' = heap ∧
      ∃ (fuel : Nat) (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        (∀ lc, st.evalArr fuel .copySlice
          [.ptr ps, .imm (.lit (.nat srcOff)), .ptr pd, .imm (.lit (.nat dstOff)),
           .imm (.lit (.nat copyLen))] lc = some (pv', st')) ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  obtain ⟨vS0, midS0, hclampS0, hrest1⟩ := evalExpr_letBind_inv hev
  rcases midS0 with ⟨hS0, rS0⟩
  obtain ⟨hhS0, hrS0, hresS0⟩ :=
    evalExpr_clampU64ToLen_inv sc rt hclampS0 hluSoLo hluSoHi hluSrcLen hSOU (by omega)
  subst hS0 rS0 vS0
  set s0 := min srcOff lenS
  have hs0Le : s0 ≤ lenS := Nat.min_le_right _ _
  obtain ⟨vAvail, midAv, hsubAv, hrest2⟩ := evalExpr_letBind_inv hrest1
  obtain ⟨x1, x2, _, hx1, hx2, hopAv⟩ := evalExpr_binary_inv hsubAv
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 (by simpa using hluSrcLen)
  obtain ⟨rfl, hmidAv⟩ := evalExpr_var_eq hx2 rfl; cases hmidAv
  simp only [evalBinOp, Except.ok.injEq] at hopAv; subst hopAv
  rw [nat_cast_sub hs0Le] at hrest2
  obtain ⟨vN, midN, hclampN, hrest3⟩ := evalExpr_letBind_inv hrest2
  rcases midN with ⟨hN, rN⟩
  obtain ⟨hhN, hrN, hresN⟩ :=
    evalExpr_clampU64ToLen_inv sc rt hclampN (by simpa using hluLLo) (by simpa using hluLHi) rfl hLU (by omega)
  subst hN rN vN
  set n := min copyLen (lenS - s0)
  have hnLe : n ≤ lenS - s0 := Nat.min_le_right _ _
  obtain ⟨vD0, midD0, hclampD0, hrest4⟩ := evalExpr_letBind_inv hrest3
  rcases midD0 with ⟨hD0, rD0⟩
  obtain ⟨hhD0, hrD0, hresD0⟩ :=
    evalExpr_clampU64ToLen_inv sc rt hclampD0 (by simpa using hluDoLo) (by simpa using hluDoHi)
      (by simpa using hluDstLen) hDOU (by omega)
  subst hD0 rD0 vD0
  set d0 := min dstOff lenD
  have hd0Le : d0 ≤ lenD := Nat.min_le_right _ _
  obtain ⟨vMidEnd, midAdd, hcallAdd, hrest5⟩ := evalExpr_letBind_inv hrest4
  obtain ⟨_, _, _, _, hvD0', hvN', hfnAdd⟩ := evalExpr_call2_inv hcallAdd
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD0' rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvN' rfl
  rcases midAdd with ⟨hAdd, rAdd⟩
  obtain ⟨hhAdd, hrAdd, hmidLt, hresAdd⟩ :=
    PrimSpec.p_add31_sound rt.hasPrims sc
      (by unfold PrimSpec.rcLimit rcLimit at *; omega)
      (by unfold PrimSpec.rcLimit rcLimit at *; omega) hfnAdd
  subst hAdd rAdd vMidEnd
  have hmidRc : d0 + n < rcLimit := by unfold PrimSpec.rcLimit rcLimit at *; omega
  obtain ⟨vOutLen, midOutL, hmatchOutL, hmatchOut0⟩ := evalExpr_letBind_inv hrest5
  rcases midOutL with ⟨hOL, rOL⟩
  have hOutL : hOL = heap ∧ rOL = ram ∧ vOutLen = .field ((max (d0 + n) lenD : Nat) : F) := by
    cases hmatchOutL with
    | matchValue hscrutO hselO hbrO =>
      obtain ⟨_, _, _, _, hvM, hvLD, hfnBlt⟩ := evalExpr_call2_inv hscrutO
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvM rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLD (by simpa using hluDstLen)
      obtain ⟨rfl, _, hresBlt⟩ := evalFn_eq_store
        (fun h => PrimSpec.p_blt31_sound rt.hasPrims sc
          (by unfold PrimSpec.rcLimit rcLimit at *; omega)
          (by unfold PrimSpec.rcLimit rcLimit at *; omega) h) hfnBlt
      subst hresBlt
      by_cases hltD : d0 + n < lenD
      · have hdec : decide (d0 + n < lenD) = true := decide_eq_true hltD
        simp only [hdec, PrimSpec.boolToNat, ↓reduceIte, selectArm, MutPattern.bindings] at hselO
        obtain ⟨rfl, rfl⟩ := hselO
        obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrO (by simpa using hluDstLen)
        cases hfin
        rw [Nat.max_eq_right (Nat.le_of_lt hltD)]
        exact ⟨rfl, rfl, rfl⟩
      · have hdec : decide (d0 + n < lenD) = false := decide_eq_false hltD
        have h1ne0 : ((1 : Nat) : F) ≠ ((0 : Nat) : F) := by simp
        simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
          selectArm, MutPattern.bindings] at hselO
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1ne0)] at hselO
        obtain ⟨rfl, rfl⟩ := hselO
        obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrO rfl
        cases hfin
        rw [Nat.max_eq_left (by omega)]
        exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hhOL, hrOL, hvOutEq⟩ := hOutL
  subst hOL rOL vOutLen
  set outLen := max (d0 + n) lenD
  have houtLenPos : 1 ≤ outLen := by omega
  have houtLenRc : outLen < rcLimit := by omega
  cases hmatchOut0 with
  | matchValue hscrutO0 hselO0 hbrO0 =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutO0 rfl
    have hne0O : ((0 : Nat) : F) ≠ (outLen : F) := fun h0 => by
      have := (smallCast_rc_eq_zero sc houtLenRc).mp h0; omega
    simp only [selectArm, MutPattern.bindings] at hselO0
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne0O)] at hselO0
    obtain ⟨rfl, rfl⟩ := hselO0
    obtain ⟨vNewData, midAlloc, hallocSlice, hrest6⟩ := evalExpr_letBind_inv hbrO0
    obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB', rfl, hmidAlloc⟩ :=
      evalExpr_allocSlice_inv hallocSlice
    obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
    obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
    simp only [MutValue.field.injEq] at hlenEq
    have hlenNat : lenAlloc = outLen := smallCast_slice_eq_rc sc hlenB' houtLenRc hlenEq
    subst lenAlloc
    have houtNe0 : outLen ≠ 0 := by omega
    simp only [houtNe0, ↓reduceIte, MutValue.type] at hrest6
    rw [hmidAlloc] at hrest6
    have ⟨hram1, hdisj1⟩ := ramRel_allocSlice hram (.construct valEnumName "E" []) outLen
    -- Copy 1: `dst[0..d0)` → `new[0..d0)`
    obtain ⟨_, midC1, hcallC1, hrest7⟩ := evalExpr_seq_inv hrest6
    obtain ⟨_, _, _, _, _, _, _, _, _, _, c11, c12, c13, c14, c15, hfnC1⟩ :=
      evalExpr_call5_inv hcallC1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c11 (by simpa using hluDstData)
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c12 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c13
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c14 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c15
    rcases midC1 with ⟨hC1, rC1⟩
    obtain ⟨rfl, _, st1a, hinc1, hfC1, hramC1, hdisjC1, hcp1⟩ :=
      rt_arr_copy_inc_spec (elems := pbD.fields.take d0)
        sc rt hfnC1 hram1 hBaseDPos (by simp; omega)
        hNoHdrD hdisj1 (Or.inl hBaseDEnd)
        (by unfold rcLimit; omega) (by omega) houtLenRc (by unfold rcLimit; omega)
        (fun _ => ⟨by omega, by omega⟩)
        (by simp [List.length_take, hFieldsDLen]; omega)
        (fun k hk => by
          obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsD k (by omega)
          refine ⟨vk, ?_, by simpa using hvkEnc⟩
          rw [Nat.zero_add, List.getElem?_append_left (by omega)]
          exact hvkGet)
    have hrC1SrcS : ∀ j < capS, rC1[baseS + j]? = ram[baseS + j]? := by
      intro j hj
      have hne0' : baseS + j ≠ 0 := by omega
      have hneH' : ∀ x < st.cells.length, baseS + j ≠ cellAddr x :=
        fun x hx heq => hNoHdrS x hx ⟨by omega, by omega⟩
      have hout' : ¬ (ram.length + 0 ≤ baseS + j ∧ baseS + j < ram.length + 0 + (d0 - 0)) := by omega
      rw [hfC1.2.1.2 (baseS + j) hne0' hneH' hout', List.getElem?_append_left (by omega)]
    have hrC1SrcD : ∀ j < capD, rC1[baseD + j]? = ram[baseD + j]? := by
      intro j hj
      have hne0' : baseD + j ≠ 0 := by omega
      have hneH' : ∀ x < st.cells.length, baseD + j ≠ cellAddr x :=
        fun x hx heq => hNoHdrD x hx ⟨by omega, by omega⟩
      have hout' : ¬ (ram.length + 0 ≤ baseD + j ∧ baseD + j < ram.length + 0 + (d0 - 0)) := by omega
      rw [hfC1.2.1.2 (baseD + j) hne0' hneH' hout', List.getElem?_append_left (by omega)]
    -- Copy 2: `src[s0..s0+n)` → `new[d0..d0+n)`
    obtain ⟨_, midC2, hcallC2, hrest8⟩ := evalExpr_seq_inv hrest7
    obtain ⟨_, _, _, _, _, _, _, _, _, _, c21, c22, c23, c24, c25, hfnC2⟩ :=
      evalExpr_call5_inv hcallC2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c21 (by simpa using hluSrcData)
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c22 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c23 rfl
    obtain ⟨x1, x2, _, hx1, hx2, hopAdd⟩ := evalExpr_binary_inv c24
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl
    simp only [evalBinOp, Except.ok.injEq] at hopAdd; subst hopAdd
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c25 rfl
    have haddS0 : (s0 : F) + (n : F) = ((s0 + n : Nat) : F) := by push_cast; ring
    rw [haddS0] at hfnC2
    rcases midC2 with ⟨hC2, rC2⟩
    obtain ⟨rfl, _, st1b, hinc2, hfC2, hramC2, hdisjC2, hcp2⟩ :=
      rt_arr_copy_inc_spec (elems := (pbS.fields.drop s0).take n)
        sc rt hfnC2 hramC1 hBaseSPos
        (by rw [hfC1.2.1.1]; simp; omega)
        (by rw [hfC1.1]; exact hNoHdrS)
        hdisjC1 (Or.inl hBaseSEnd)
        (by omega) (by omega) houtLenRc (by omega)
        (fun _ => ⟨by omega, by omega⟩)
        (by simp [List.length_take, List.length_drop, hFieldsSLen]; omega)
        (fun k hk => by
          obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsS (s0 + k) (by omega)
          refine ⟨vk, ?_, by simpa using hvkEnc⟩
          rw [hrC1SrcS (s0 + k) (by omega)]; exact hvkGet)
    have hrC2SrcD : ∀ j < capD, rC2[baseD + j]? = ram[baseD + j]? := by
      intro j hj
      have hne0' : baseD + j ≠ 0 := by omega
      have hneH' : ∀ x < st1a.cells.length, baseD + j ≠ cellAddr x :=
        fun x hx heq => hNoHdrD x (by rw [← hfC1.1]; exact hx) ⟨by omega, by omega⟩
      have hout' : ¬ (ram.length + d0 ≤ baseD + j ∧
          baseD + j < ram.length + d0 + (s0 + n - s0)) := by omega
      rw [hfC2.2.1.2 (baseD + j) hne0' hneH' hout', hrC1SrcD j hj]
    -- Copy 3: `dst[d0+n..lenD)` → `new[d0+n..lenD)` (0 iterations when `lenD ≤ d0+n`)
    obtain ⟨_, midC3, hcallC3, hrest9⟩ := evalExpr_seq_inv hrest8
    obtain ⟨_, _, _, _, _, _, _, _, _, _, c31, c32, c33, c34, c35, hfnC3⟩ :=
      evalExpr_call5_inv hcallC3
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c31 (by simpa using hluDstData)
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c32 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c33 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c34 (by simpa using hluDstLen)
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c35 rfl
    rcases midC3 with ⟨hC3, rC3⟩
    obtain ⟨rfl, _, st1, hinc3, hfC3, hramC3, hdisjC3, hcp3⟩ :=
      rt_arr_copy_inc_spec (elems := pbD.fields.drop (d0 + n))
        sc rt hfnC3 hramC2 hBaseDPos
        (by rw [hfC2.2.1.1, hfC1.2.1.1]; simp; omega)
        (by rw [hfC2.1, hfC1.1]; exact hNoHdrD)
        hdisjC2 (Or.inl hBaseDEnd)
        hmidRc (by omega) houtLenRc hmidRc
        (fun _ => ⟨hLenDLeCap, by omega⟩)
        (by simp [List.length_drop, hFieldsDLen])
        (fun k hk => by
          obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsD ((d0 + n) + k) (by omega)
          refine ⟨vk, ?_, by simpa using hvkEnc⟩
          rw [hrC2SrcD ((d0 + n) + k) (by omega)]; exact hvkGet)
    set out := pbD.fields.take d0 ++ (pbS.fields.drop s0).take n ++ pbD.fields.drop (d0 + n)
    have hcsEq : IxCC.Src.ArraySpec.copySliceList pbS.fields srcOff pbD.fields dstOff copyLen = out := by
      rw [copySliceList_eq_three_pieces]
      simp [out, s0, n, d0, hFieldsSLen, hFieldsDLen]
    have houtLenEq : out.length = outLen := by
      simp only [out, List.length_append, List.length_take, List.length_drop,
        hFieldsSLen, hFieldsDLen]
      omega
    have hfreshC3 : BodyFreshForRam ctors st1 cellAddr cellClass rC3 .small (physArrBody out)
        (.construct objBodySEnumName "Arr" [.field (outLen : F), .mutSlice valTy ram.length outLen]) := by
      refine freshArrBody_of_slice hdisjC3 houtLenPos (le_refl outLen) houtLenRc houtLenEq
        ?_ (fun _ h1 h2 => by omega)
      intro j hj
      by_cases hj1 : j < d0
      · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsD j (by omega)
        have hne0' : ram.length + j ≠ 0 := by have := hdisjC1.1; omega
        have hneH2 : ∀ x < st1b.cells.length, ram.length + j ≠ cellAddr x :=
          fun x hx heq => hdisjC2.2.2.1 x hx ⟨by omega, by omega⟩
        have hneH1 : ∀ x < st1a.cells.length, ram.length + j ≠ cellAddr x :=
          fun x hx heq => hdisjC1.2.2.1 x hx ⟨by omega, by omega⟩
        have hout3 : ¬ (ram.length + (d0 + n) ≤ ram.length + j ∧
            ram.length + j < ram.length + (d0 + n) + (lenD - (d0 + n))) := by omega
        have hout2 : ¬ (ram.length + d0 ≤ ram.length + j ∧
            ram.length + j < ram.length + d0 + (s0 + n - s0)) := by omega
        refine ⟨vj, ?_, ?_⟩
        · rw [hfC3.2.1.2 (ram.length + j) hne0' hneH2 hout3,
            hfC2.2.1.2 (ram.length + j) hne0' hneH1 hout2]
          have h1 := hcp1 j (by omega)
          simp only [Nat.zero_add] at h1
          rw [h1, List.getElem?_append_left (by omega)]
          exact hvjGet
        · have hltA : j < (pbD.fields.take d0 ++ (pbS.fields.drop s0).take n).length := by
            simp [List.length_take, hFieldsDLen]; omega
          have hltT : j < (pbD.fields.take d0).length := by
            simp [List.length_take, hFieldsDLen]; omega
          simp only [out]
          rw [List.getElem_append_left hltA, List.getElem_append_left hltT]
          simpa using hvjEnc
      · by_cases hj2 : j < d0 + n
        · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsS (s0 + (j - d0)) (by omega)
          have hne0' : ram.length + j ≠ 0 := by have := hdisjC2.1; omega
          have hneH2 : ∀ x < st1b.cells.length, ram.length + j ≠ cellAddr x :=
            fun x hx heq => hdisjC2.2.2.1 x hx ⟨by omega, by omega⟩
          have hout3 : ¬ (ram.length + (d0 + n) ≤ ram.length + j ∧
              ram.length + j < ram.length + (d0 + n) + (lenD - (d0 + n))) := by omega
          refine ⟨vj, ?_, ?_⟩
          · rw [hfC3.2.1.2 (ram.length + j) hne0' hneH2 hout3]
            have h2 := hcp2 (j - d0) (by omega)
            have hidxEq : d0 + (j - d0) = j := by omega
            rw [hidxEq] at h2
            rw [h2, hrC1SrcS (s0 + (j - d0)) (by omega)]
            exact hvjGet
          · have hlenT : (pbD.fields.take d0).length = d0 := by
              simp [List.length_take, hFieldsDLen]; omega
            have hltA : j < (pbD.fields.take d0 ++ (pbS.fields.drop s0).take n).length := by
              simp [List.length_take, List.length_drop, hFieldsSLen, hFieldsDLen]; omega
            simp only [out]
            rw [List.getElem_append_left hltA, List.getElem_append_right (by omega)]
            simpa [hlenT] using hvjEnc
        · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsD j (by omega)
          refine ⟨vj, ?_, ?_⟩
          · have h3 := hcp3 (j - (d0 + n)) (by omega)
            have hidxEq : (d0 + n) + (j - (d0 + n)) = j := by omega
            rw [hidxEq] at h3
            rw [h3, hrC2SrcD j (by omega)]
            exact hvjGet
          · have hlenP : (pbD.fields.take d0 ++ (pbS.fields.drop s0).take n).length = d0 + n := by
              simp [List.length_take, List.length_drop, hFieldsSLen, hFieldsDLen]; omega
            simp only [out]
            rw [List.getElem_append_right (by omega)]
            have haddIdx : d0 + n + (j - (d0 + n)) = j := by omega
            simpa [hlenP, haddIdx] using hvjEnc
    obtain ⟨vRes, midAlloc2, hcallAlloc, hrest10⟩ := evalExpr_letBind_inv hrest9
    obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
    obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl (by simpa [flParamName] using hluFl)
    obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
    rcases midAlloc2 with ⟨h2, r2⟩
    have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramC3 hfreshC3
    cases hst2 : st1.allocCell (physArrBody out) with
    | mk aNew st2 =>
      rw [hst2] at halloc
      obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram2⟩ := halloc
      obtain ⟨_, midDec, hcallDec, hretRes⟩ := evalExpr_seq_inv hrest10
      obtain ⟨_, _, _, _, hvFl2, hvD2, hfnDec⟩ := evalExpr_call2_inv hcallDec
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl2 (by simpa [flParamName] using hluFl)
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD2 (by simpa using hluDst)
      rcases midDec with ⟨h3, r3⟩
      have hencD' : EncVal (F := F) ctors cellAddr' cellClass' (.ptr pd)
          (.construct valEnumName "PS" [cellPtrOf .small cellAddr pd]) :=
        (encVal_ptr_small (F := F) hClassD hLiveD).mono hext
      obtain ⟨rfl, _, fuel, st3, hdecD, _, hram3⟩ :=
        rt_rc_dec_spec sc rt hfnDec hram2 hencD'
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hretRes rfl
      cases hfin
      have hincAll : st.rcIncList out = some st1 :=
        rcIncList_append (rcIncList_append hinc1 hinc2) hinc3
      have hneNil : out ≠ [] := fun heq => by
        have h0 := congrArg List.length heq
        simp only [houtLenEq, List.length_nil] at h0; omega
      have hcsMap : IxCC.Src.ArraySpec.copySliceList (pbS.fields.map PhysPVal.val) srcOff
          (pbD.fields.map PhysPVal.val) dstOff copyLen = out.map PhysPVal.val := by
        rw [← hcsEq]
        simp [IxCC.Src.ArraySpec.copySliceList, IxCC.Src.ArraySpec.extractList,
          List.map_take, List.map_drop]
      refine ⟨rfl, fuel, .ptr aNew, st3, cellAddr', cellClass', fun lc => ?_, hext, hencRes, hram3⟩
      exact evalArr_of_placeCopy_nonempty
        (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, PhysPVal.asNat,
          asArr_ptr_arr hstCellS hCtorS, asArr_ptr_arr hstCellD hCtorD, hcsMap])
        hneNil rfl hincAll hst2
        (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, hdecD])

/-- 23. Backward spec for `rt_arr_copy_slice(fl, src, src_off, dst, dst_off, len)`. -/
theorem rt_arr_copy_slice_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {pvSrc pvSrcOff pvDst pvDstOff pvLen : PhysVal}
    {mvSrc mvSrcOff mvDst mvDstOff mvLen : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrCopySliceName
      [flPtr, mvSrc, mvSrcOff, mvDst, mvDstOff, mvLen] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencSrc : EncVal ctors cellAddr cellClass pvSrc mvSrc)
    (hencSrcOff : EncVal ctors cellAddr cellClass pvSrcOff mvSrcOff)
    (hencDst : EncVal ctors cellAddr cellClass pvDst mvDst)
    (hencDstOff : EncVal ctors cellAddr cellClass pvDstOff mvDstOff)
    (hencLen : EncVal ctors cellAddr cellClass pvLen mvLen) :
    heap' = heap ∧
      ∃ (fuel : Nat) (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        (∀ lc, st.evalArr fuel .copySlice [pvSrc, pvSrcOff, pvDst, pvDstOff, pvLen] lc =
          some (pv', st')) ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_fn_inv rt.hasArrCopySlice hev
  simp only [fn_arr_copy_slice, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE,
    litE, addE, subE, bodyArrE, valArr0E, valPSE, valPtrOfE, valEE, pValN, pValArr0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pCellFreeOf, cellEnumNameOf,
    pBodyArr, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutN hselN hbrN =>
    obtain ⟨vSO, vDO, vL, _, _, hvSO, hvDO, hvL, rfl⟩ := evalExpr_tuple3_inv hscrutN
    obtain ⟨hvSOEq, rfl⟩ := evalExpr_var_eq hvSO rfl; subst vSO
    obtain ⟨hvDOEq, rfl⟩ := evalExpr_var_eq hvDO rfl; subst vDO
    obtain ⟨hvLEq, rfl⟩ := evalExpr_var_eq hvL rfl; subst vL
    cases hencSrcOff with
    | erased | ctor0 _ _ _ _ | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselN
      obtain ⟨rfl, rfl⟩ := hselN
      exact False.elim (trapValE_impossible hbrN)
    | ptr _ =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, ne_valPtrCtorOf_N, and_false, ↓reduceIte] at hselN
      obtain ⟨rfl, rfl⟩ := hselN
      exact False.elim (trapValE_impossible hbrN)
    | @nat srcOff soLo soHi hSOU =>
      cases hencDstOff with
      | erased | ctor0 _ _ _ _ | arr0 =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselN
        obtain ⟨rfl, rfl⟩ := hselN
        exact False.elim (trapValE_impossible hbrN)
      | ptr _ =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, ne_valPtrCtorOf_N, and_false, ↓reduceIte] at hselN
        obtain ⟨rfl, rfl⟩ := hselN
        exact False.elim (trapValE_impossible hbrN)
      | @nat dstOff doLo doHi hDOU =>
        cases hencLen with
        | erased | ctor0 _ _ _ _ | arr0 =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselN
          obtain ⟨rfl, rfl⟩ := hselN
          exact False.elim (trapValE_impossible hbrN)
        | ptr _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, ne_valPtrCtorOf_N, and_false, ↓reduceIte] at hselN
          obtain ⟨rfl, rfl⟩ := hselN
          exact False.elim (trapValE_impossible hbrN)
        | @nat copyLen lLo lHi hLU =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.cons_append, List.nil_append, List.append_nil] at hselN
          obtain ⟨rfl, rfl⟩ := hselN
          have hcsMap : ∀ (xs ys : List PhysVal),
              IxCC.Src.ArraySpec.copySliceList (xs.map PhysPVal.val) srcOff
                (ys.map PhysPVal.val) dstOff copyLen =
              (IxCC.Src.ArraySpec.copySliceList xs srcOff ys dstOff copyLen).map PhysPVal.val := by
            intro xs ys
            simp [IxCC.Src.ArraySpec.copySliceList, IxCC.Src.ArraySpec.extractList,
              List.map_take, List.map_drop]
          cases hbrN with
          | matchValue hscrutA hselA hbrA =>
            obtain ⟨vSrc, vDst, _, hvSrc, hvDst, rfl⟩ := evalExpr_tuple2_inv hscrutA
            obtain ⟨hvSrcEq, rfl⟩ := evalExpr_var_eq hvSrc rfl; subst vSrc
            obtain ⟨hvDstEq, rfl⟩ := evalExpr_var_eq hvDst rfl; subst vDst
            cases hencSrc with
            | nat _ | erased | ctor0 _ _ _ _ =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
              obtain ⟨rfl, rfl⟩ := hselA
              exact False.elim (trapValE_impossible hbrA)
            | arr0 =>
              cases hencDst with
              | nat _ | erased | ctor0 _ _ _ _ =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
                obtain ⟨rfl, rfl⟩ := hselA
                exact False.elim (trapValE_impossible hbrA)
              | arr0 =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                  ↓reduceIte, bind, Option.bind, pure, List.append_nil] at hselA
                obtain ⟨rfl, rfl⟩ := hselA
                obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrA
                cases hfin
                refine ⟨rfl, 1, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass, fun lc => ?_,
                  .refl _ _, .arr0, hram⟩
                exact evalArr_of_placeEmpty
                  (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, PhysPVal.asNat,
                    asArr_arr0, IxCC.Src.ArraySpec.copySliceList, IxCC.Src.ArraySpec.extractList])
                  (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])
              | @ptr pd hLiveD =>
                cases hClassD : cellClass pd with
                | medium | large =>
                  simp only [hClassD, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
                  obtain ⟨rfl, rfl⟩ := hselA
                  exact False.elim (trapValE_impossible hbrA)
                | small =>
                simp only [hClassD, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
                  bind, Option.bind, pure, List.append_nil] at hselA
                obtain ⟨rfl, rfl⟩ := hselA
                cases hbrA with
                | matchValue hreadD hselD hbrD =>
                  obtain ⟨pD, hpD, hreadDOk⟩ := evalExpr_read_inv hreadD
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpD rfl
                  obtain ⟨_, _, hpDEq, hgetCellD, htyCellD⟩ := readRam_ok hreadDOk
                  simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpDEq
                  obtain ⟨rfl, rfl⟩ := hpDEq
                  obtain ⟨pcD, hstCellD, hdLt, _, _, hpcEncD⟩ := ramRel_get_cell hram hgetCellD htyCellD
                  cases hpcEncD with
                  | free _ =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.append_nil] at hselD
                    obtain ⟨rfl, rfl⟩ := hselD
                    exact False.elim (trapValE_impossible hbrD)
                  | @live rcD pbD mvBodyD _ _ hBodyD =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.cons_append, List.nil_append] at hselD
                    obtain ⟨rfl, rfl⟩ := hselD
                    cases hbrD with
                    | matchValue hscrutBD hselBD hbrBD =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutBD rfl
                      cases hBodyD with
                      | shell _ _ _ =>
                        simp only [selectArm, MutPattern.bindings] at hselBD
                        obtain ⟨rfl, rfl⟩ := hselBD
                        exact False.elim (trapValE_impossible hbrBD)
                      | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
                        have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
                        simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselBD
                        obtain ⟨rfl, rfl⟩ := hselBD
                        exact False.elim (trapValE_impossible hbrBD)
                      | @arr _ lenD baseD capD hCtorD hLenDPos hLenDLeCap hCapDLt hFieldsDLen
                          hBaseDPos hBaseDEnd hElemsD _ =>
                        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                          Option.bind, pure, List.cons_append, List.nil_append] at hselBD
                        obtain ⟨rfl, rfl⟩ := hselBD
                        cases hbrBD with
                        | matchValue hscrutLD hselLD hbrLD =>
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLD rfl
                          have hne0D : ((0 : Nat) : F) ≠ (lenD : F) := fun h0 => by
                            have := (smallCast_rc_eq_zero sc (by omega)).mp h0; omega
                          simp only [selectArm, MutPattern.bindings] at hselLD
                          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0D)] at hselLD
                          obtain ⟨rfl, rfl⟩ := hselLD
                          have hoD := ramRel_cellOwnsSlice_of_arr hram hdLt hgetCellD
                          have hNoHdrD := hram.sliceNoCell pd baseD capD hoD
                          obtain ⟨vNewData, midAlloc, hallocSlice, hrest1⟩ :=
                            evalExpr_letBind_inv hbrLD
                          obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB', rfl, hmidAlloc⟩ :=
                            evalExpr_allocSlice_inv hallocSlice
                          obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                          obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                          simp only [MutValue.field.injEq] at hlenEq
                          have hlenNat : lenAlloc = lenD :=
                            smallCast_slice_eq_rc sc hlenB' (by omega) hlenEq
                          subst lenAlloc
                          have hlenDNe0 : lenD ≠ 0 := by omega
                          simp only [hlenDNe0, ↓reduceIte, MutValue.type, valTy] at hrest1
                          rw [hmidAlloc] at hrest1
                          have ⟨hram1, hdisj1⟩ :=
                            ramRel_allocSlice hram (.construct valEnumName "E" []) lenD
                          obtain ⟨_, midC, hcallC, hrest2⟩ := evalExpr_seq_inv hrest1
                          obtain ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, hfnC⟩ :=
                            evalExpr_call5_inv hcallC
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c1 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c2 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c3
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c4 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5
                          rcases midC with ⟨hC, rC⟩
                          obtain ⟨rfl, _, st1, hincD, _, hramC, hdisjC, hcp⟩ :=
                            rt_arr_copy_inc_spec sc rt hfnC hram1 hBaseDPos (by simp; omega)
                              hNoHdrD hdisj1 (Or.inl hBaseDEnd)
                              (by unfold rcLimit; omega) (by omega) (by omega)
                              (by unfold rcLimit; omega)
                              (fun _ => ⟨hLenDLeCap, by omega⟩) (by omega)
                              (fun k hk => by
                                obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsD k (by omega)
                                refine ⟨vk, ?_, hvkEnc⟩
                                rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                                exact hvkGet)
                          have hfreshC : BodyFreshForRam ctors st1 cellAddr cellClass rC .small (physArrBody pbD.fields)
                              (.construct objBodySEnumName "Arr"
                                [.field (lenD : F), .mutSlice valTy ram.length lenD]) := by
                            refine freshArrBody_of_slice hdisjC hLenDPos (le_refl lenD) (by omega)
                              hFieldsDLen ?_ (fun _ h1 h2 => by omega)
                            intro j hj
                            obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsD j hj
                            refine ⟨vj, ?_, hvjEnc⟩
                            have h1 := hcp j (by omega)
                            simp only [Nat.zero_add] at h1
                            rw [h1, List.getElem?_append_left (by omega)]
                            exact hvjGet
                          obtain ⟨vRes, midAlloc2, hcallAlloc, hrest3⟩ :=
                            evalExpr_letBind_inv hrest2
                          obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                          obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                          obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                          rcases midAlloc2 with ⟨h2, r2⟩
                          have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramC hfreshC
                          cases hst2 : st1.allocCell (physArrBody pbD.fields) with
                          | mk aNew st2 =>
                            rw [hst2] at halloc
                            obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram2⟩ := halloc
                            obtain ⟨_, midDec, hcallDec, hretRes⟩ := evalExpr_seq_inv hrest3
                            obtain ⟨_, _, _, _, hvFl2, hvD2, hfnDec⟩ := evalExpr_call2_inv hcallDec
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl2 rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD2 rfl
                            rcases midDec with ⟨h3, r3⟩
                            have hencD' : EncVal ctors cellAddr' cellClass' (.ptr pd)
                                (.construct valEnumName (valPtrCtorOf (cellClass pd))
                                  [cellPtrOf (cellClass pd) cellAddr pd]) :=
                              (EncVal.ptr (F := F) (ctors := ctors) (cellClass := cellClass) hLiveD).mono hext
                            obtain ⟨rfl, _, fuel, st3, hdecD, _, hram3⟩ :=
                              rt_rc_dec_spec sc rt hfnDec hram2 hencD'
                            obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hretRes rfl
                            cases hfin
                            have hcsEq : IxCC.Src.ArraySpec.copySliceList ([] : List PhysVal)
                                srcOff pbD.fields dstOff copyLen = pbD.fields := by
                              rw [copySliceList_eq_three_pieces]; simp
                            have hcsArr0 : IxCC.Src.ArraySpec.copySliceList ([] : List PhysPVal)
                                srcOff (pbD.fields.map PhysPVal.val) dstOff copyLen =
                                pbD.fields.map PhysPVal.val := by
                              rw [← List.map_nil (f := PhysPVal.val), hcsMap, hcsEq]
                            have hneNil : pbD.fields ≠ [] := fun heq => by
                              have := congrArg List.length heq; simp [hFieldsDLen] at this; omega
                            refine ⟨rfl, fuel, .ptr aNew, st3, cellAddr', cellClass', fun lc => ?_,
                              hext, hencRes, hram3⟩
                            exact evalArr_of_placeCopy_nonempty
                              (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                                PhysPVal.asNat, asArr_arr0, asArr_ptr_arr hstCellD hCtorD, hcsArr0])
                              hneNil rfl hincD hst2
                              (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, hdecD])
            | @ptr ps hLiveS =>
              cases hClassS : cellClass ps with
              | medium | large =>
                simp only [hClassS, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
                obtain ⟨rfl, rfl⟩ := hselA
                exact False.elim (trapValE_impossible hbrA)
              | small =>
              cases hencDst with
              | nat _ | erased | ctor0 _ _ _ _ =>
                simp only [hClassS, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
                obtain ⟨rfl, rfl⟩ := hselA
                exact False.elim (trapValE_impossible hbrA)
              | arr0 =>
                simp only [hClassS, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
                  bind, Option.bind, pure, List.append_nil] at hselA
                obtain ⟨rfl, rfl⟩ := hselA
                cases hbrA with
                | matchValue hreadS hselS hbrS =>
                  obtain ⟨pS, hpS, hreadSOk⟩ := evalExpr_read_inv hreadS
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpS rfl
                  obtain ⟨_, _, hpSEq, hgetCellS, htyCellS⟩ := readRam_ok hreadSOk
                  simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpSEq
                  obtain ⟨rfl, rfl⟩ := hpSEq
                  obtain ⟨pcS, hstCellS, hsLt, _, _, hpcEncS⟩ := ramRel_get_cell hram hgetCellS htyCellS
                  cases hpcEncS with
                  | free _ =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.append_nil] at hselS
                    obtain ⟨rfl, rfl⟩ := hselS
                    exact False.elim (trapValE_impossible hbrS)
                  | @live rcS pbS mvBodyS _ _ hBodyS =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.cons_append, List.nil_append] at hselS
                    obtain ⟨rfl, rfl⟩ := hselS
                    cases hbrS with
                    | matchValue hscrutBS hselBS hbrBS =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutBS rfl
                      cases hBodyS with
                      | shell _ _ _ =>
                        simp only [selectArm, MutPattern.bindings] at hselBS
                        obtain ⟨rfl, rfl⟩ := hselBS
                        exact False.elim (trapValE_impossible hbrBS)
                      | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
                        have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
                        simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselBS
                        obtain ⟨rfl, rfl⟩ := hselBS
                        exact False.elim (trapValE_impossible hbrBS)
                      | @arr _ lenS baseS capS hCtorS hLenSPos hLenSLeCap hCapSLt hFieldsSLen
                          hBaseSPos hBaseSEnd hElemsS _ =>
                        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                          Option.bind, pure, List.cons_append, List.nil_append] at hselBS
                        obtain ⟨rfl, rfl⟩ := hselBS
                        obtain ⟨vS0, midS0, hclampS0, hrest1⟩ := evalExpr_letBind_inv hbrBS
                        rcases midS0 with ⟨hS0, rS0⟩
                        obtain ⟨hhS0, hrS0, hresS0⟩ :=
                          evalExpr_clampU64ToLen_inv sc rt hclampS0 rfl rfl rfl hSOU (by omega)
                        subst hS0 rS0 vS0
                        set s0 := min srcOff lenS
                        have hs0Le : s0 ≤ lenS := Nat.min_le_right _ _
                        obtain ⟨vAvail, midAv, hsubAv, hrest2⟩ := evalExpr_letBind_inv hrest1
                        obtain ⟨x1, x2, _, hx1, hx2, hopAv⟩ := evalExpr_binary_inv hsubAv
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                        obtain ⟨rfl, hmidAv⟩ := evalExpr_var_eq hx2 rfl; cases hmidAv
                        simp only [evalBinOp, Except.ok.injEq] at hopAv; subst hopAv
                        rw [nat_cast_sub hs0Le] at hrest2
                        obtain ⟨vN, midN, hclampN, hmatchN⟩ := evalExpr_letBind_inv hrest2
                        rcases midN with ⟨hN, rN⟩
                        obtain ⟨hhN, hrN, hresN⟩ :=
                          evalExpr_clampU64ToLen_inv sc rt hclampN rfl rfl rfl hLU (by omega)
                        subst hN rN vN
                        set n := min copyLen (lenS - s0)
                        have hnLe : n ≤ lenS - s0 := Nat.min_le_right _ _
                        have hcsEq : IxCC.Src.ArraySpec.copySliceList pbS.fields srcOff []
                            dstOff copyLen = (pbS.fields.drop s0).take n := by
                          rw [copySliceList_eq_three_pieces]
                          simp [s0, n, hFieldsSLen]
                        have hcsArr0 : IxCC.Src.ArraySpec.copySliceList
                            (pbS.fields.map PhysPVal.val) srcOff ([] : List PhysPVal) dstOff copyLen =
                            ((pbS.fields.drop s0).take n).map PhysPVal.val := by
                          rw [← List.map_nil (f := PhysPVal.val), hcsMap, hcsEq]
                        have hcsLen : ((pbS.fields.drop s0).take n).length = n := by
                          simp [List.length_take, List.length_drop, hFieldsSLen]; omega
                        cases hmatchN with
                        | matchValue hscrutN2 hselN2 hbrN2 =>
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutN2 rfl
                          by_cases hn0 : n = 0
                          · rw [hn0] at hselN2
                            simp only [selectArm, MutPattern.bindings, ↓reduceIte] at hselN2
                            obtain ⟨rfl, rfl⟩ := hselN2
                            obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrN2
                            cases hfin
                            refine ⟨rfl, 1, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass,
                              fun lc => ?_, .refl _ _, .arr0, hram⟩
                            exact evalArr_of_placeEmpty
                              (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                                PhysPVal.asNat, asArr_arr0, asArr_ptr_arr hstCellS hCtorS,
                                hcsArr0, hn0])
                              (by simp [IxCC.Own.Plain.arrSig, physConsumedVals,
                                PhysState.rcDecList])
                          · have h0ne : ((0 : Nat) : F) ≠ (n : F) := fun h0 =>
                              hn0 ((smallCast_rc_eq_zero sc (by omega)).mp h0)
                            simp only [selectArm, MutPattern.bindings] at hselN2
                            rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne)] at hselN2
                            obtain ⟨rfl, rfl⟩ := hselN2
                            have hoS := ramRel_cellOwnsSlice_of_arr hram hsLt hgetCellS
                            have hNoHdrS := hram.sliceNoCell ps baseS capS hoS
                            obtain ⟨vNewData, midAlloc, hallocSlice, hrest3⟩ :=
                              evalExpr_letBind_inv hbrN2
                            obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB', rfl, hmidAlloc⟩ :=
                              evalExpr_allocSlice_inv hallocSlice
                            obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
                            obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
                            simp only [MutValue.field.injEq] at hlenEq
                            have hlenNat : lenAlloc = n :=
                              smallCast_slice_eq_rc sc hlenB' (by omega) hlenEq
                            subst lenAlloc
                            simp only [hn0, ↓reduceIte, MutValue.type, valTy] at hrest3
                            rw [hmidAlloc] at hrest3
                            have ⟨hram1, hdisj1⟩ :=
                              ramRel_allocSlice hram (.construct valEnumName "E" []) n
                            obtain ⟨_, midC, hcallC, hcallAlloc⟩ := evalExpr_seq_inv hrest3
                            obtain ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, hfnC⟩ :=
                              evalExpr_call5_inv hcallC
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c1 rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c2 rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c3 rfl
                            obtain ⟨x1, x2, _, hx1, hx2, hopAdd⟩ := evalExpr_binary_inv c4
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl
                            simp only [evalBinOp, Except.ok.injEq] at hopAdd; subst hopAdd
                            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5
                            have haddS0 : (s0 : F) + (n : F) = ((s0 + n : Nat) : F) := by push_cast; ring
                            rw [haddS0] at hfnC
                            rcases midC with ⟨hC, rC⟩
                            set out := (pbS.fields.drop s0).take n
                            obtain ⟨rfl, _, st1, hincOut, _, hramC, hdisjC, hcp⟩ :=
                              rt_arr_copy_inc_spec (elems := out)
                                sc rt hfnC hram1 hBaseSPos (by simp; omega)
                                hNoHdrS hdisj1 (Or.inl hBaseSEnd)
                                (by omega) (by omega) (by omega) (by unfold rcLimit; omega)
                                (fun _ => ⟨by omega, by omega⟩) (by omega)
                                (fun k hk => by
                                  obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsS (s0 + k) (by omega)
                                  refine ⟨vk, ?_, by simpa [out] using hvkEnc⟩
                                  rw [List.getElem?_append_left (by omega)]; exact hvkGet)
                            have hfreshC : BodyFreshForRam ctors st1 cellAddr cellClass rC .small (physArrBody out)
                                (.construct objBodySEnumName "Arr"
                                  [.field (n : F), .mutSlice valTy ram.length n]) := by
                              refine freshArrBody_of_slice hdisjC (by omega) (le_refl n) (by omega)
                                hcsLen ?_ (fun _ h1 h2 => by omega)
                              intro j hj
                              obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsS (s0 + j) (by omega)
                              refine ⟨vj, ?_, by simpa [out] using hvjEnc⟩
                              have h1 := hcp j (by omega)
                              simp only [Nat.zero_add] at h1
                              rw [h1, List.getElem?_append_left (by omega)]
                              exact hvjGet
                            obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
                            obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
                            obtain ⟨vL, vD, _, hvL, hvD, rfl⟩ := evalExpr_construct2_inv hvBody
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
                            have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramC hfreshC
                            cases hst2 : st1.allocCell (physArrBody out) with
                            | mk aNew st2 =>
                              rw [hst2] at halloc
                              obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram2⟩ := halloc
                              refine ⟨rfl, 1, .ptr aNew, st2, cellAddr', cellClass', fun lc => ?_,
                                hext, hencRes, hram2⟩
                              have hneNil : out ≠ [] := fun heq =>
                                hn0 (by simpa [out, hcsLen] using congrArg List.length heq)
                              exact evalArr_of_placeCopy_nonempty
                                (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                                  PhysPVal.asNat, asArr_arr0, asArr_ptr_arr hstCellS hCtorS,
                                  hcsArr0, out])
                                hneNil rfl hincOut hst2
                                (by simp [IxCC.Own.Plain.arrSig, physConsumedVals,
                                  PhysState.rcDecList])
              | @ptr pd hLiveD =>
                cases hClassD : cellClass pd with
                | medium | large =>
                  simp only [hClassS, hClassD, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
                  obtain ⟨rfl, rfl⟩ := hselA
                  exact False.elim (trapValE_impossible hbrA)
                | small =>
                simp only [hClassS, hClassD, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
                  bind, Option.bind, pure, List.append_nil] at hselA
                obtain ⟨rfl, rfl⟩ := hselA
                cases hbrA with
                | matchValue hreadS hselS hbrS =>
                  obtain ⟨pS, hpS, hreadSOk⟩ := evalExpr_read_inv hreadS
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpS rfl
                  obtain ⟨_, _, hpSEq, hgetCellS, htyCellS⟩ := readRam_ok hreadSOk
                  simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpSEq
                  obtain ⟨rfl, rfl⟩ := hpSEq
                  obtain ⟨pcS, hstCellS, hsLt, _, _, hpcEncS⟩ := ramRel_get_cell hram hgetCellS htyCellS
                  cases hpcEncS with
                  | free _ =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.append_nil] at hselS
                    obtain ⟨rfl, rfl⟩ := hselS
                    exact False.elim (trapValE_impossible hbrS)
                  | @live rcS pbS mvBodyS _ _ hBodyS =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.cons_append, List.nil_append] at hselS
                    obtain ⟨rfl, rfl⟩ := hselS
                    cases hbrS with
                    | matchValue hscrutBS hselBS hbrBS =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutBS rfl
                      cases hBodyS with
                      | shell _ _ _ =>
                        simp only [selectArm, MutPattern.bindings] at hselBS
                        obtain ⟨rfl, rfl⟩ := hselBS
                        exact False.elim (trapValE_impossible hbrBS)
                      | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
                        have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
                        simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselBS
                        obtain ⟨rfl, rfl⟩ := hselBS
                        exact False.elim (trapValE_impossible hbrBS)
                      | @arr _ lenS baseS capS hCtorS hLenSPos hLenSLeCap hCapSLt hFieldsSLen
                          hBaseSPos hBaseSEnd hElemsS _ =>
                        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                          Option.bind, pure, List.cons_append, List.nil_append] at hselBS
                        obtain ⟨rfl, rfl⟩ := hselBS
                        cases hbrBS with
                        | matchValue hreadD hselD hbrD =>
                          obtain ⟨pD, hpD, hreadDOk⟩ := evalExpr_read_inv hreadD
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpD rfl
                          obtain ⟨_, _, hpDEq, hgetCellD, htyCellD⟩ := readRam_ok hreadDOk
                          simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpDEq
                          obtain ⟨rfl, rfl⟩ := hpDEq
                          obtain ⟨pcD, hstCellD, hdLt, _, _, hpcEncD⟩ := ramRel_get_cell hram hgetCellD htyCellD
                          cases hpcEncD with
                          | free _ =>
                            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                              bind, Option.bind, pure, List.append_nil] at hselD
                            obtain ⟨rfl, rfl⟩ := hselD
                            exact False.elim (trapValE_impossible hbrD)
                          | @live rcD pbD mvBodyD _ _ hBodyD =>
                            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                              bind, Option.bind, pure, List.cons_append, List.nil_append] at hselD
                            obtain ⟨rfl, rfl⟩ := hselD
                            cases hbrD with
                            | matchValue hscrutBD hselBD hbrBD =>
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutBD rfl
                              cases hBodyD with
                              | shell _ _ _ =>
                                simp only [selectArm, MutPattern.bindings] at hselBD
                                obtain ⟨rfl, rfl⟩ := hselBD
                                exact False.elim (trapValE_impossible hbrBD)
                              | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
                                have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
                                simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselBD
                                obtain ⟨rfl, rfl⟩ := hselBD
                                exact False.elim (trapValE_impossible hbrBD)
                              | @arr _ lenD baseD capD hCtorD hLenDPos hLenDLeCap hCapDLt hFieldsDLen
                                  hBaseDPos hBaseDEnd hElemsD _ =>
                                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                                  bind, Option.bind, pure, List.cons_append, List.nil_append] at hselBD
                                obtain ⟨rfl, rfl⟩ := hselBD
                                have hoS := ramRel_cellOwnsSlice_of_arr hram hsLt hgetCellS
                                have hoD := ramRel_cellOwnsSlice_of_arr hram hdLt hgetCellD
                                exact rt_arr_copy_slice_pp_body sc rt hbrBD
                                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by rw [hClassD]; rfl)
                                  hSOU hDOU hLU hram hLiveD hClassD hstCellS hstCellD
                                  (hram.sliceNoCell ps baseS capS hoS)
                                  (hram.sliceNoCell pd baseD capD hoD)
                                  hCtorS hLenSLeCap hCapSLt hFieldsSLen hBaseSPos hBaseSEnd hElemsS
                                  hCtorD hLenDPos hLenDLeCap hCapDLt hFieldsDLen hBaseDPos hBaseDEnd hElemsD

/-- If `rt_arr_of_list` succeeds, `listInfo` must be `some (nilIdx, consIdx)`. -/
theorem rt_arr_of_list_listInfo_some
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {mvXs : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrOfListName [flPtr, mvXs] s res s') :
    ∃ nilIdx consIdx, listInfo = some (nilIdx, consIdx) := by
  cases hli : listInfo with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have hfn := rt.hasArrOfList
    rw [hli] at hfn
    have hbody := evalFn_fn_inv hfn hev
    simp only [fn_arr_of_list, MutFunction.map] at hbody
    exact False.elim (trapValE_impossible hbody)

/-- 24. Backward spec for `rt_arr_of_list(fl, xs)`. -/
theorem rt_arr_of_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvXs : PhysVal} {mvXs : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrOfListName [flPtr, mvXs] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencXs : EncVal ctors cellAddr cellClass pvXs mvXs)
    (hcanonV : PhysVal.canonicalCtor ctors pvXs)
    (hcanonS : PhysState.canonicalCtors ctors st) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        st.evalArr 0 .ofList [pvXs] (some (nilC, consC)) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_fn_inv rt.hasArrOfList hev
  simp only [fn_arr_of_list, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    bodyArrE, valArr0E, valPSE, valPtrOfE, valPtrCtorOf, valEE, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right] at hfnBody
  obtain ⟨vLen, midLen, hcallLen, hmatchLen⟩ := evalExpr_letBind_inv hfnBody
  obtain ⟨_, _, _, _, hvXs, hv0, hfnLen⟩ := evalExpr_call2_inv hcallLen
  obtain ⟨hvXsEq, rfl⟩ := evalExpr_var_eq hvXs rfl
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv0
  subst hvXsEq
  rcases midLen with ⟨hL, rL⟩
  obtain ⟨hhL, hrL, xs, hxsList, hxsLt, hresLen⟩ :=
    rt_list_len_spec sc rt hpins hfnLen hram hencXs hcanonV hcanonS (by unfold rcLimit; omega)
  subst hL rL vLen
  simp only [Nat.zero_add] at hxsLt hmatchLen
  cases hmatchLen with
  | matchValue hscrutL hselL hbrL =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutL rfl
    by_cases hlen0 : xs.length = 0
    · have hxsNil : xs = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hxsNil
      simp only [List.length_nil, selectArm, MutPattern.bindings, ↓reduceIte] at hselL
      obtain ⟨rfl, rfl⟩ := hselL
      obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrL
      cases hfin
      refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass, ?_, .refl _ _, .arr0, hram⟩
      exact evalArr_of_placeEmpty
        (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asList, hxsList])
        (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])
    · have h0ne : ((0 : Nat) : F) ≠ (xs.length : F) := fun h0 =>
        hlen0 ((smallCast_rc_eq_zero sc hxsLt).mp h0)
      simp only [selectArm, MutPattern.bindings] at hselL
      rw [ite_eq_right_of_eq_false _ _ (eq_false h0ne)] at hselL
      obtain ⟨rfl, rfl⟩ := hselL
      obtain ⟨vData, midAlloc, hallocSlice, hrest1⟩ := evalExpr_letBind_inv hbrL
      obtain ⟨vInit, _, lenAlloc, hM, rM, hinit, hlenE, hlenB', rfl, hmidAlloc⟩ :=
        evalExpr_allocSlice_inv hallocSlice
      obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hinit
      obtain ⟨hlenEq, hmidE⟩ := evalExpr_var_eq hlenE rfl; cases hmidE
      simp only [MutValue.field.injEq] at hlenEq
      have hlenNat : lenAlloc = xs.length := smallCast_slice_eq_rc sc hlenB' hxsLt hlenEq
      subst lenAlloc
      simp only [hlen0, ↓reduceIte, MutValue.type] at hrest1
      rw [hmidAlloc] at hrest1
      have ⟨hram1, hdisj1⟩ := ramRel_allocSlice hram (.construct valEnumName "E" []) xs.length
      obtain ⟨_, midFill, hcallFill, hcallAlloc⟩ := evalExpr_seq_inv hrest1
      obtain ⟨_, _, _, _, _, _, hvXs2, hvD, hv0', hfnFill⟩ := evalExpr_call3_inv hcallFill
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvXs2 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv0'
      rcases midFill with ⟨hF, rF⟩
      obtain ⟨rfl, _, xs', st1, hxs'List, _, hincXs, _, hramF, hdisjF, hwritten⟩ :=
        rt_list_fill_inc_spec sc rt hpins hfnFill hram1 hencXs hcanonV hcanonS hdisj1 hxsLt
          (Nat.zero_le _)
      have hxsEq : xs' = xs := asListAux_det hxs'List hxsList
      subst xs'
      have hfreshF : BodyFreshForRam ctors st1 cellAddr cellClass rF .small (physArrBody xs)
          (.construct objBodySEnumName "Arr"
            [.field (xs.length : F), .mutSlice valTy ram.length xs.length]) := by
        refine freshArrBody_of_slice hdisjF (by omega) (le_refl xs.length) hxsLt rfl ?_
          (fun _ h1 h2 => by omega)
        intro j hj
        simpa [Nat.zero_add] using hwritten j hj
      obtain ⟨_, hcallAlloc', rfl⟩ := evalExpr_construct1_inv hcallAlloc
      obtain ⟨_, _, _, _, hvFl, hvBody, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc'
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
      obtain ⟨vL, vD2, _, hvL, hvD2, rfl⟩ := evalExpr_construct2_inv hvBody
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD2 rfl
      have halloc := rt_alloc_cell_of_spec rt .small hfnAlloc hramF hfreshF
      cases hst2 : st1.allocCell (physArrBody xs) with
      | mk aNew st2 =>
        rw [hst2] at halloc
        obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram2⟩ := halloc
        have hneNil : xs ≠ [] := fun heq => hlen0 (by simp [heq])
        refine ⟨rfl, .ptr aNew, st2, cellAddr', cellClass', ?_, hext, hencRes, hram2⟩
        exact evalArr_of_placeCopy_nonempty
          (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asList, hxsList])
          hneNil rfl hincXs hst2
          (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])

/-- If `rt_arr_to_list` succeeds, `listInfo` must be `some (nilIdx, consIdx)`. -/
theorem rt_arr_to_list_listInfo_some
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {mvA : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrToListName [flPtr, mvA] s res s') :
    ∃ nilIdx consIdx, listInfo = some (nilIdx, consIdx) := by
  cases hli : listInfo with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have hfn := rt.hasArrToList
    rw [hli] at hfn
    have hbody := evalFn_fn_inv hfn hev
    simp only [fn_arr_to_list, MutFunction.map] at hbody
    exact False.elim (trapValE_impossible hbody)

/-- 25. Backward spec for `rt_arr_to_list(fl, a)`. -/
theorem rt_arr_to_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {st : PhysState} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {pvA : PhysVal} {mvA : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrToListName [flPtr, mvA] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncVal ctors cellAddr cellClass pvA mvA) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState) (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
        st.evalArr 0 .toList [pvA] (some (nilC, consC)) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_fn_inv rt.hasArrToList hev
  simp only [fn_arr_to_list, MutFunction.map, MutExpr.map, MutPattern.map, varE, litE, valC0E,
    pValArr0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pCellFreeOf, cellEnumNameOf, pBodyArr,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  obtain ⟨eNil, hNilCe, heNilAr⟩ := hpins.hNilEntry
  have hencNil : EncVal ctors cellAddr cellClass (.imm (.ctor0 nilC))
      (.construct valEnumName "C0" [.field (nilIdx : F)]) :=
    .ctor0 hpins.hNilNeArr hNilCe heNilAr hpins.hNilCFieldless
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | nat _ | erased | ctor0 _ _ _ _ =>
      simp only [selectArm, MutPattern.bindings] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      exact False.elim (trapValE_impossible hbrA)
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨vIdx, hvIdx, rfl⟩ := evalExpr_construct1_inv hbrA
      obtain ⟨rfl, hfin⟩ := evalExpr_literal_inv hvIdx
      cases hfin
      refine ⟨rfl, .imm (.ctor0 nilC), st, cellAddr, cellClass, ?_, .refl _ _, hencNil, hram⟩
      simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0,
        physPvals, PhysState.allocList, PhysState.allocListStep, IxCC.Own.Plain.arrSig,
        physConsumedVals, PhysState.rcDecList]
    | @ptr a hLive =>
      cases hClassA : cellClass a with
      | medium | large =>
        simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        exact False.elim (trapValE_impossible hbrA)
      | small =>
      simp only [hClassA, valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      cases hbrA with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, haLt, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
        cases hpcEnc with
        | free _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (trapValE_impossible hbrP)
        | @live rc pb mvBody _ _ hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.cons_append, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
            cases hBody with
            | shell _ _ _ =>
              simp only [selectArm, MutPattern.bindings] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @ctor _ _ entry _ _ _ _ _ _ _ _ _ =>
              have hneA : "Arr" ≠ arityCtorName entry.arity := (arityCtorName_ne_arr entry.arity).symm
              simp only [selectArm, MutPattern.bindings, hneA, and_false, ↓reduceIte] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapValE_impossible hbrB)
            | @arr _ len base cap hCtor hLenPos hLenLeCap hCapLt hFieldsLen
                hBasePos hBaseEnd hElems _ =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                Option.bind, pure, List.cons_append, List.nil_append] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              have hoA := ramRel_cellOwnsSlice_of_arr hram haLt hgetCell
              have hNoHdr := hram.sliceNoCell a base cap hoA
              obtain ⟨_, _, _, _, _, _, _, _, hvFl, hvData, hvLen, hvNil, hfnLoop⟩ :=
                evalExpr_call4_inv hbrB
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvData rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLen rfl
              obtain ⟨vIdx, hvIdx, rfl⟩ := evalExpr_construct1_inv hvNil
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvIdx
              obtain ⟨rfl, pv', st', cellAddr', cellClass', hstep, hext, hencRes, hram'⟩ :=
                rt_arr_to_list_loop_spec sc rt hpins hfnLoop hram hencNil hBasePos hBaseEnd
                  hNoHdr (by omega) hLenLeCap hFieldsLen hElems
              refine ⟨rfl, pv', st', cellAddr', cellClass', ?_, hext, hencRes, hram'⟩
              simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                asArr_ptr_arr hstCell hCtor, physPvals_map_val, PhysState.allocList, hstep,
                IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList]

end ArrOpSpecs

end ArrOpHelpers

end IxCCAiur.Mutable
