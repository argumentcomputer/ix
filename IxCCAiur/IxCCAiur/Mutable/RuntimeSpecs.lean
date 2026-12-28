import IxCCAiur.Mutable.Lower
import IxCCAiur.Mutable.HeapModel

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Typed Unboxed 4-Class (`CellS`/`CellM`/`CellL` + Dedicated `ArrCell`) Full-RC + Leaking Runtime Bridge & Big-Step Specs (`IxCCAiur.Mutable.RuntimeSpecs`)

Bridges the 4-class Full-RC + Leaking physical RAM (`HeapModel.PhysState`) to concrete Mutable
Aiur values (`MutRep`, `ArrVal`, `Val`) and RAM (`MutSourceValue F` / `MutRam F`) under
interleaved 1-constructor `CellS`/`CellM`/`CellL` (`Live(rc, body)`), dedicated 4-col
`ArrCell::Live(rc, len, data)`, and `MutSlice<Val>` allocations (exact `rc ≥ 1`, zero free lists):
- Empty physical RAM `PhysState.empty` maps directly to empty concrete RAM `ram = []`
  (`ramRel_empty` / `RamRel.empty`) with `cellAddr := fun _ => none`.
- Every physical cell `a < st.cells.length` has a fixed 4-class `cellClass a : HeapModel.SizeClass`
  (`.small` / `.medium` / `.large` / `.arr`) and lives at an injective address
  `cellAddr a = some addr` (`addr < ram.length`), with `cellAddr a = none` for
  `a ≥ st.cells.length`.
- Every live array cell (`cellClass a = .arr`, `ArrCell::Live(rc, len, data)`) owns a backing
  `MutSlice<Val>` `[base, base + cap)` disjoint from all cell header addresses and all other live
  array cells' backing slices.

Main components:
1. **4-Class Size-Class Bridge & Concrete Representation Relations:** `toHeapClass`, `toRepClass?`,
   `heapCellTyOf`, `cellPtrOf`, `arrCellPtr`, `encOptCell`, `OptAddrLive`, `CellAddrExtends`,
   `EncVal`, `EncArrVal`, `EncRepVal` (all 9 `MutRep` variants), `EncBody` (non-array only),
   `EncCell` (`Cell<sc>::Live` + `ArrCell::Live`), `CellOwnsSlice`, `SliceDisjoint`, `RamRel`,
   `RamHeadersOnly`, `RamPreservesOutsideHeaders`, and canonical constructor predicates, together
   with typing, well-formedness, monotonicity, and inline `.alloc`/`.read`/`.write`/`OptCell`/
   `reuseE` lemmas.
2. **Runtime World Predicate (`RuntimeEnv`), `demotePureMutFns` Invariance, & `ListPins`:**
   Bundles constructor-table invariants, `PrimSpec.HasPrims`, `p_gcd`, `p_pow`, and `HasMutFn`
   lookups for all 33 Full-RC + Leaking runtime helpers (invariant under `demotePureMutFns`),
   plus `RuntimeEnv.of_lowerOwnPlainWithCert`, `RuntimeEnv.of_lowerOwnPlain`, and bidirectional
   `ListPins` bridges to `IxCC.Fir.listCtors`.
3. **SmallCast, `coerceRep` Backward Soundness, Big-Step Inversion, Trap Impossibility, `selectArm`,
   & Strong Induction:** `EvalExprWith` covering all 5 slice operations, `evalFn_strong_ind`,
   fail-closed `evalExprWith_coerceRep_backward` / `evalExpr_coerceRep_backward`, and 1-ctor
   `Cell<sc>::Live` & `ArrCell::Live` helpers.
4. **Pure Recursive Extra Primitives:** `p_gcd_sound` and `p_pow_sound`.
5. **All 33 Runtime Function Specs:** 15 core Perceus helpers (`rt_rc_inc_{s,m,l,a}`, `rt_rc_inc`,
   `rt_rc_dec_{s,m,l,a}`, `rt_rc_dec`, `rt_ensure_unique_{s,m,l,a}`, `rt_ensure_unique`), 6 array/
   list loop helpers, all 12 typed `ArrOp` entry helpers (including `rt_arr_get_u32`), and unified
   `rt_arr_op_spec` on `arrPrimE`.
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCCAiur.Mutable.HeapModel hiding SizeClass sizeClassOfCtor

/-! ## 0. 4-Class Size-Class Conversion Bridge (`Rep.SizeClass` ↔ `HeapModel.SizeClass`) -/

/-- Map a `Rep.lean` constructor `SizeClass` (`small`/`medium`/`large`) to `HeapModel.SizeClass`. -/
def toHeapClass : SizeClass → HeapModel.SizeClass
  | .small => .small
  | .medium => .medium
  | .large => .large

/-- Map a `HeapModel.SizeClass` back to `Option SizeClass` (`none` on dedicated `.arr`). -/
def toRepClass? : HeapModel.SizeClass → Option SizeClass
  | .small => some .small
  | .medium => some .medium
  | .large => some .large
  | .arr => none

@[simp] theorem toRepClass?_toHeapClass (sc : SizeClass) :
    toRepClass? (toHeapClass sc) = some sc := by
  cases sc <;> rfl

@[simp] theorem toRepClass?_arr : toRepClass? .arr = none := rfl

theorem toHeapClass_of_toRepClass?_some {hc : HeapModel.SizeClass} {sc : SizeClass}
    (h : toRepClass? hc = some sc) : hc = toHeapClass sc := by
  cases hc <;> simp [toRepClass?] at h
  all_goals subst h; rfl

theorem toHeapClass_inj {a b : SizeClass} (h : toHeapClass a = toHeapClass b) : a = b := by
  cases a <;> cases b <;> simp [toHeapClass] at h ⊢

@[simp] theorem toHeapClass_ne_arr (sc : SizeClass) : toHeapClass sc ≠ .arr := by
  cases sc <;> decide

@[simp] theorem arr_ne_toHeapClass (sc : SizeClass) :
    HeapModel.SizeClass.arr ≠ toHeapClass sc := by
  cases sc <;> decide

theorem toHeapClass_sizeClassOfCtor {ctor : IxCC.Fir.CtorInfo} (h : ctor.key ≠ .arr) :
    toHeapClass (sizeClassOfCtor ctor) = HeapModel.sizeClassOfCtor ctor := by
  unfold sizeClassOfCtor HeapModel.sizeClassOfCtor
  have hbeq : (ctor.key == .arr) = false := beq_false_of_ne h
  simp only [h, hbeq, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : ctor.arity ≤ 2
  · simp [h1, toHeapClass]
  · by_cases h2 : ctor.arity ≤ 5 <;> simp [h1, h2, toHeapClass]

theorem toHeapClass_sizeClassOfArity {ctor : IxCC.Fir.CtorInfo} (h : ctor.key ≠ .arr) :
    toHeapClass (sizeClassOfArity ctor.arity) = HeapModel.sizeClassOfCtor ctor := by
  rw [← sizeClassOfCtor_of_ne_arr h, toHeapClass_sizeClassOfCtor h]

@[simp] theorem sizeClassOfBody_arr_ctor (len : Nat) (fs : List PhysVal) :
    HeapModel.sizeClassOfBody { ctor := IxCC.Fir.arrInfo len, fields := fs } = .arr := by
  simp [HeapModel.sizeClassOfBody, HeapModel.sizeClassOfCtor, IxCC.Fir.arrInfo]

theorem sizeClassOfBody_physResetShell (ctor : IxCC.Fir.CtorInfo) :
    HeapModel.sizeClassOfBody (physResetShell ctor) = HeapModel.sizeClassOfCtor ctor := rfl

/-- Mutable Aiur cell type corresponding to a 4-class `HeapModel.SizeClass`. -/
def heapCellTyOf : HeapModel.SizeClass → MutTy
  | .small => cellSTy
  | .medium => cellMTy
  | .large => cellLTy
  | .arr => arrCellTy

@[simp] theorem heapCellTyOf_toHeapClass (sc : SizeClass) :
    heapCellTyOf (toHeapClass sc) = cellTyOf sc := by
  cases sc <;> rfl

@[simp] theorem heapCellTyOf_arr : heapCellTyOf .arr = arrCellTy := rfl

theorem cellTyOf_inj {a b : SizeClass} (h : cellTyOf a = cellTyOf b) : a = b := by
  cases a <;> cases b <;> simp [cellTyOf, cellSTy, cellMTy, cellLTy,
    cellSEnumName, cellMEnumName, cellLEnumName] at h ⊢

theorem mutCellTyOf_inj {a b : SizeClass} (h : mutCellTyOf a = mutCellTyOf b) : a = b := by
  cases a <;> cases b <;> simp [mutCellTyOf, mutCellSTy, mutCellMTy, mutCellLTy,
    cellSTy, cellMTy, cellLTy, cellSEnumName, cellMEnumName, cellLEnumName] at h ⊢

theorem cellTyOf_ne_arrCellTy (sc : SizeClass) : cellTyOf sc ≠ arrCellTy := by
  cases sc <;> simp [cellTyOf, cellSTy, cellMTy, cellLTy, arrCellTy,
    cellSEnumName, cellMEnumName, cellLEnumName, arrCellEnumName]

theorem heapCellTyOf_inj {a b : HeapModel.SizeClass} (h : heapCellTyOf a = heapCellTyOf b) :
    a = b := by
  cases a <;> cases b <;> simp [heapCellTyOf, cellSTy, cellMTy, cellLTy, arrCellTy,
    cellSEnumName, cellMEnumName, cellLEnumName, arrCellEnumName] at h ⊢

/-! ## 1. Concrete Value, `ArrVal`, `MutRep`, Slice, & 4-Class RAM Encoding -/

/-- RAM pointer to a constructor heap cell of size class `sc` (`p : &mut Cell<sc>`) at concrete RAM
address `addr`. -/
def cellPtrOf {F : Type} (sc : SizeClass) (addr : Nat) : MutSourceValue F :=
  .mutPtr (cellTyOf sc) addr

/-- RAM pointer to a dedicated 4-col dynamic array cell (`p : &mut ArrCell`) at concrete RAM
address `addr`. -/
def arrCellPtr {F : Type} (addr : Nat) : MutSourceValue F :=
  .mutPtr arrCellTy addr

/-- Concrete unified `OptCell` encoding of an optional non-array reset-slot cell address
(`None`, `SomeS`, `SomeM`, `SomeL`). -/
def encOptCell {F : Type} (cellAddr : Nat → Option Nat)
    (cellClass : Nat → HeapModel.SizeClass) :
    Option Nat → MutSourceValue F
  | none => .construct optCellEnumName "None" []
  | some a =>
    match toRepClass? (cellClass a) with
    | some sc =>
      .construct optCellEnumName (optSomeCtorOf sc) [cellPtrOf sc ((cellAddr a).getD 0)]
    | none => .construct optCellEnumName "None" []

theorem encOptCell_some_eq {F : Type} {cellAddr : Nat → Option Nat}
    {cellClass : Nat → HeapModel.SizeClass} {sc : SizeClass}
    {a addr : Nat} (hAddr : cellAddr a = some addr) (hClass : cellClass a = toHeapClass sc) :
    (encOptCell cellAddr cellClass (some a) : MutSourceValue F) =
      .construct optCellEnumName (optSomeCtorOf sc) [cellPtrOf sc addr] := by
  simp [encOptCell, hAddr, hClass]

/-- An optional physical reset-slot cell address points to a mapped non-array RAM cell
(`∃ sc addr, cellAddr a = some addr ∧ cellClass a = toHeapClass sc`). -/
def OptAddrLive (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass)
    (o : Option Nat) : Prop :=
  ∀ a, o = some a → ∃ (sc : SizeClass) (addr : Nat),
    cellAddr a = some addr ∧ cellClass a = toHeapClass sc

theorem OptAddrLive.none (cellAddr : Nat → Option Nat)
    (cellClass : Nat → HeapModel.SizeClass) : OptAddrLive cellAddr cellClass none :=
  fun _ h => by cases h

theorem OptAddrLive.of_some {cellAddr : Nat → Option Nat}
    {cellClass : Nat → HeapModel.SizeClass} {sc : SizeClass} {a addr : Nat}
    (hAddr : cellAddr a = some addr) (hClass : cellClass a = toHeapClass sc) :
    OptAddrLive cellAddr cellClass (some a) :=
  fun _ ha => by cases ha; exact ⟨sc, addr, hAddr, hClass⟩

/-- Monotone extension of the cell-address and 4-class maps: every previously allocated cell
keeps both its exact RAM address and its 4-class bucket. -/
def CellAddrExtends (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass)
    (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass) : Prop :=
  ∀ a addr, cellAddr a = some addr → cellAddr' a = some addr ∧ cellClass' a = cellClass a

theorem CellAddrExtends.refl (cellAddr : Nat → Option Nat)
    (cellClass : Nat → HeapModel.SizeClass) :
    CellAddrExtends cellAddr cellClass cellAddr cellClass :=
  fun _ _ h => ⟨h, rfl⟩

theorem CellAddrExtends.trans {c₁ c₂ c₃ : Nat → Option Nat}
    {k₁ k₂ k₃ : Nat → HeapModel.SizeClass}
    (h₁₂ : CellAddrExtends c₁ k₁ c₂ k₂) (h₂₃ : CellAddrExtends c₂ k₂ c₃ k₃) :
    CellAddrExtends c₁ k₁ c₃ k₃ := by
  intro a addr h1
  obtain ⟨ha12, hk12⟩ := h₁₂ a addr h1
  obtain ⟨ha23, hk23⟩ := h₂₃ a addr ha12
  exact ⟨ha23, hk23.trans hk12⟩

theorem OptAddrLive.mono {c₁ c₂ : Nat → Option Nat} {k₁ k₂ : Nat → HeapModel.SizeClass}
    {o : Option Nat}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (hl : OptAddrLive c₁ k₁ o) : OptAddrLive c₂ k₂ o := by
  intro a ha
  obtain ⟨sc, addr, haddr, hcls⟩ := hl a ha
  obtain ⟨haEq, hkEq⟩ := hext a addr haddr
  exact ⟨sc, addr, haEq, hkEq.trans hcls⟩

theorem encOptCell_eq_of_extends {F : Type} {c₁ c₂ : Nat → Option Nat}
    {k₁ k₂ : Nat → HeapModel.SizeClass} {o : Option Nat}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (hl : OptAddrLive c₁ k₁ o) :
    (encOptCell c₂ k₂ o : MutSourceValue F) = encOptCell c₁ k₁ o := by
  cases o with
  | none => rfl
  | some a =>
    obtain ⟨sc, addr, haddr, hcls⟩ := hl a rfl
    obtain ⟨haEq, hkEq⟩ := hext a addr haddr
    simp only [encOptCell, haddr, haEq, hkEq, hcls, toRepClass?_toHeapClass]

/-- Concrete encoding relation between `HeapModel.PhysVal` and Mutable Aiur `Val` values
(width 3: `N`, `E`, `C0`, `Arr0`, `PA`, `PS`, `PM`, `PL`). -/
inductive EncVal {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) :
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
  | ptr {a addr : Nat} {sc : SizeClass}
      (hAddr : cellAddr a = some addr)
      (hClass : cellClass a = toHeapClass sc) :
      EncVal ctors cellAddr cellClass (.ptr a)
        (.construct valEnumName (valPtrCtorOf sc) [cellPtrOf sc addr])
  | ptrArr {a addr : Nat}
      (hAddr : cellAddr a = some addr)
      (hClass : cellClass a = .arr) :
      EncVal ctors cellAddr cellClass (.ptr a)
        (.construct valEnumName "PA" [arrCellPtr addr])

/-- Concrete encoding relation between `HeapModel.PhysVal` and unboxed `ArrVal`
(`Arr0 | Some(&mut ArrCell)`, width 2). -/
inductive EncArrVal {F : Type} (cellAddr : Nat → Option Nat)
    (cellClass : Nat → HeapModel.SizeClass) :
    PhysVal → MutSourceValue F → Prop where
  | arr0 :
      EncArrVal cellAddr cellClass (.imm (.ctor0 (IxCC.Fir.arrInfo 0)))
        (.construct arrValEnumName "Arr0" [])
  | some {a addr : Nat}
      (hAddr : cellAddr a = some addr)
      (hClass : cellClass a = .arr) :
      EncArrVal cellAddr cellClass (.ptr a)
        (.construct arrValEnumName "Some" [arrCellPtr addr])

/-- Concrete typed-unboxed encoding relation for all 9 `MutRep` variants. -/
inductive EncRepVal {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) :
    MutRep → PhysVal → MutSourceValue F → Prop where
  | irr :
      EncRepVal ctors cellAddr cellClass .irr (.imm .erased) (.tuple [])
  | u8 {n : Nat} (hn : n < 2 ^ 8) :
      EncRepVal ctors cellAddr cellClass .u8 (.imm (.lit (.nat n))) (.field (n : F))
  | u16 {n : Nat} (hn : n < 2 ^ 16) :
      EncRepVal ctors cellAddr cellClass .u16 (.imm (.lit (.nat n))) (.field (n : F))
  | u32 {n : Nat} (hn : n < 2 ^ 32) :
      EncRepVal ctors cellAddr cellClass .u32 (.imm (.lit (.nat n))) (.field (n : F))
  | u64 {n : Nat} {lo hi : F} (hU64 : PrimSpec.U64Val lo hi n) :
      EncRepVal ctors cellAddr cellClass .u64 (.imm (.lit (.nat n)))
        (.tuple [.field lo, .field hi])
  | enum {c : IxCC.Fir.CtorInfo} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
      (hNeArr : c.key ≠ .arr)
      (hEntry : ctorEntry? ctors c.key = some (idx, entry))
      (hArity : entry.arity = 0)
      (hFieldless : c.fieldless = true) :
      EncRepVal ctors cellAddr cellClass .enum (.imm (.ctor0 c)) (.field (idx : F))
  | ptr {sc : SizeClass} {a addr : Nat}
      (hAddr : cellAddr a = some addr)
      (hClass : cellClass a = toHeapClass sc) :
      EncRepVal ctors cellAddr cellClass (.ptr sc) (.ptr a) (cellPtrOf sc addr)
  | arr {pv : PhysVal} {mv : MutSourceValue F}
      (hArr : EncArrVal cellAddr cellClass pv mv) :
      EncRepVal ctors cellAddr cellClass .arr pv mv
  | val {pv : PhysVal} {mv : MutSourceValue F}
      (hVal : EncVal ctors cellAddr cellClass pv mv) :
      EncRepVal ctors cellAddr cellClass .val pv mv

theorem EncVal.nat_of_lt {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {n : Nat} (hn : n < natLimit) :
    EncVal ctors cellAddr cellClass (.imm (.lit (.nat n)))
      (.construct valEnumName "N"
        [.field ((n % 2 ^ 32 : Nat) : F), .field ((n / 2 ^ 32 : Nat) : F)]) :=
  .nat (PrimSpec.U64Val.of_lt_natLimit hn)

theorem EncVal.mono {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {c₁ c₂ : Nat → Option Nat} {k₁ k₂ : Nat → HeapModel.SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (h : EncVal ctors c₁ k₁ pv mv) :
    EncVal ctors c₂ k₂ pv mv := by
  cases h with
  | nat hU => exact .nat hU
  | erased => exact .erased
  | ctor0 hNe hE hA hFl => exact .ctor0 hNe hE hA hFl
  | arr0 => exact .arr0
  | ptr hAddr hClass =>
    obtain ⟨haEq, hkEq⟩ := hext _ _ hAddr
    exact .ptr haEq (hkEq.trans hClass)
  | ptrArr hAddr hClass =>
    obtain ⟨haEq, hkEq⟩ := hext _ _ hAddr
    exact .ptrArr haEq (hkEq.trans hClass)

theorem EncArrVal.mono {F : Type} {c₁ c₂ : Nat → Option Nat}
    {k₁ k₂ : Nat → HeapModel.SizeClass} {pv : PhysVal} {mv : MutSourceValue F}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (h : EncArrVal c₁ k₁ pv mv) :
    EncArrVal c₂ k₂ pv mv := by
  cases h with
  | arr0 => exact .arr0
  | some hAddr hClass =>
    obtain ⟨haEq, hkEq⟩ := hext _ _ hAddr
    exact .some haEq (hkEq.trans hClass)

theorem EncRepVal.mono {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {c₁ c₂ : Nat → Option Nat} {k₁ k₂ : Nat → HeapModel.SizeClass}
    {r : MutRep} {pv : PhysVal} {mv : MutSourceValue F}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂) (h : EncRepVal ctors c₁ k₁ r pv mv) :
    EncRepVal ctors c₂ k₂ r pv mv := by
  cases h with
  | irr => exact .irr
  | u8 hn => exact .u8 hn
  | u16 hn => exact .u16 hn
  | u32 hn => exact .u32 hn
  | u64 hU => exact .u64 hU
  | «enum» hNe hE hA hFl => exact .enum hNe hE hA hFl
  | ptr hAddr hClass =>
    obtain ⟨haEq, hkEq⟩ := hext _ _ hAddr
    exact .ptr haEq (hkEq.trans hClass)
  | arr hA => exact .arr (hA.mono hext)
  | val hV => exact .val (hV.mono hext)

theorem EncRepVal.isImm_of_isScalar {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {r : MutRep} {pv : PhysVal} {mv : MutSourceValue F}
    (hsc : r.isScalar = true) (h : EncRepVal ctors cellAddr cellClass r pv mv) :
    ∃ v, pv = .imm v := by
  cases h <;> first | exact ⟨_, rfl⟩ | simp [MutRep.isScalar] at hsc

theorem EncRepVal.nat_of_isSmallNat {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {r : MutRep} {pv : PhysVal} {mv : MutSourceValue F}
    (hsm : r.isSmallNat = true) (h : EncRepVal ctors cellAddr cellClass r pv mv) :
    ∃ n : Nat, n < limbLimit ∧ pv = .imm (.lit (.nat n)) ∧ mv = .field (n : F) := by
  cases h with
  | u8 hn => exact ⟨_, by unfold limbLimit; omega, rfl, rfl⟩
  | u16 hn => exact ⟨_, by unfold limbLimit; omega, rfl, rfl⟩
  | u32 hn => exact ⟨_, hn, rfl, rfl⟩
  | irr | u64 _ | «enum» _ _ _ _ | ptr _ _ | arr _ | val _ =>
    simp [MutRep.isSmallNat] at hsm

theorem EncRepVal.nat_of_isNat {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {r : MutRep} {pv : PhysVal} {mv : MutSourceValue F}
    (hnat : r.isNat = true) (h : EncRepVal ctors cellAddr cellClass r pv mv) :
    ∃ n : Nat, n < natLimit ∧ pv = .imm (.lit (.nat n)) := by
  cases h with
  | u8 hn => exact ⟨_, by unfold natLimit; omega, rfl⟩
  | u16 hn => exact ⟨_, by unfold natLimit; omega, rfl⟩
  | u32 hn => exact ⟨_, by unfold natLimit; omega, rfl⟩
  | u64 hU => exact ⟨_, hU.1, rfl⟩
  | irr | «enum» _ _ _ _ | ptr _ _ | arr _ | val _ =>
    simp [MutRep.isNat] at hnat

theorem EncRepVal.of_width_lt {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {w : IxCC.Src.Width} {n : Nat} (hn : n < w.size) :
    match w with
    | .w8 => EncRepVal ctors cellAddr cellClass .u8 (.imm (.lit (.nat n))) (.field (n : F))
    | .w16 => EncRepVal ctors cellAddr cellClass .u16 (.imm (.lit (.nat n))) (.field (n : F))
    | .w32 => EncRepVal ctors cellAddr cellClass .u32 (.imm (.lit (.nat n))) (.field (n : F))
    | .w64 => EncRepVal ctors cellAddr cellClass .u64 (.imm (.lit (.nat n)))
        (.tuple [.field ((n % 2 ^ 32 : Nat) : F), .field ((n / 2 ^ 32 : Nat) : F)]) := by
  cases w with
  | w8 => exact .u8 (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits] using hn)
  | w16 => exact .u16 (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits] using hn)
  | w32 => exact .u32 (by simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits] using hn)
  | w64 =>
    exact .u64 (PrimSpec.U64Val.of_lt_natLimit
      (by unfold PrimSpec.natLimit; simpa [IxCC.Src.Width.size, IxCC.Src.Width.bits] using hn))

/-- Concrete encoding relation between non-array `HeapModel.PhysBody` and arity-bucketed
`ObjBodyS/M/L` values (reset shell `Shell` or arity-bucketed constructor `A<k>(idx, fields...)`).
Independent of `ram`, since dynamic arrays live in dedicated 4-col `ArrCell` cells. -/
inductive EncBody {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) :
    SizeClass → PhysBody → MutSourceValue F → Prop where
  | shell {pb : PhysBody} {sc : SizeClass}
      (hNeArr : pb.ctor.key ≠ .arr)
      (hClass : sizeClassOfCtor pb.ctor = sc)
      (hErased : ∀ u ∈ pb.fields, u = .imm .erased) :
      EncBody ctors cellAddr cellClass sc pb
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
      EncBody ctors cellAddr cellClass sc pb
        (.construct (objBodyEnumNameOf sc) (arityCtorName entry.arity)
          (.field (idx : F) :: fieldVals))

/-- Concrete encoding relation between 4-class 1-constructor `HeapModel.PhysCell` and either:
- `CellS/M/L::Live(rc, body)` at `toHeapClass sc` (non-array constructor or shell), or
- `ArrCell::Live(rc, len, .mutSlice valTy base cap)` at `.arr` (non-empty dynamic array). -/
inductive EncCell {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) (ram : MutRam F) :
    HeapModel.SizeClass → PhysCell → MutSourceValue F → Prop where
  | live {sc : SizeClass} {rc : Nat} {pb : PhysBody} {mv : MutSourceValue F}
      (hRcPos : 1 ≤ rc)
      (hRcLt : rc < rcLimit)
      (hBody : EncBody ctors cellAddr cellClass sc pb mv) :
      EncCell ctors cellAddr cellClass ram (toHeapClass sc) (.live rc pb)
        (.construct (cellEnumNameOf sc) "Live" [.field (rc : F), mv])
  | liveArr {rc len base cap : Nat} {pb : PhysBody}
      (hRcPos : 1 ≤ rc)
      (hRcLt : rc < rcLimit)
      (_hCtor : pb.ctor = IxCC.Fir.arrInfo len)
      (hLenPos : 1 ≤ len)
      (hLenLeCap : len ≤ cap)
      (hCapLt : cap < rcLimit)
      (hFieldsLen : pb.fields.length = len)
      (hBaseEnd : base + cap ≤ ram.length)
      (hElems : ∀ j (hj : j < len),
        ∃ v, ram[base + j]? = some v ∧
          EncVal ctors cellAddr cellClass (pb.fields[j]'(by omega)) v)
      (hSlots : ∀ j < cap,
        ∃ v, ram[base + j]? = some v ∧
          v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) :
      EncCell ctors cellAddr cellClass ram .arr (.live rc pb)
        (.construct arrCellEnumName "Live"
          [.field (rc : F), .field (len : F), .mutSlice valTy base cap])

theorem encBody_ne_arr {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (h : EncBody ctors cellAddr cellClass sc pb mv) :
    pb.ctor.key ≠ .arr := by
  cases h <;> assumption

theorem encBody_sizeClass {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (h : EncBody ctors cellAddr cellClass sc pb mv) :
    HeapModel.sizeClassOfBody pb = toHeapClass sc := by
  cases h with
  | shell hNeArr hClass _ =>
    rw [← hClass, toHeapClass_sizeClassOfCtor hNeArr]; rfl
  | ctor hNeArr _ _ hCtorArity hClass _ _ =>
    rw [← hClass, ← hCtorArity, toHeapClass_sizeClassOfArity hNeArr]; rfl

theorem encCell_sizeClass {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass} {ram : MutRam F}
    {hc : HeapModel.SizeClass} {pc : PhysCell} {cv : MutSourceValue F}
    (h : EncCell ctors cellAddr cellClass ram hc pc cv) :
    pc.sizeClass = hc := by
  cases h with
  | live _ _ hBody => exact encBody_sizeClass hBody
  | liveArr _ _ hCtor _ _ _ _ _ _ _ =>
    simp [PhysCell.sizeClass, HeapModel.sizeClassOfBody, hCtor]

/-- Inversion lemma for `EncCell` on an `ArrCell::Live(rcF, lenF, mutSlice valTy base cap)` value. -/
theorem encCell_liveArr_inv {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass} {ram : MutRam F}
    {hc : HeapModel.SizeClass} {pc : PhysCell} {rcF lenF : F} {base cap : Nat}
    (h : EncCell ctors cellAddr cellClass ram hc pc
      (.construct arrCellEnumName "Live"
        [.field rcF, .field lenF, .mutSlice valTy base cap])) :
    hc = .arr ∧
    ∃ (rc len : Nat) (pb : PhysBody),
      pc = .live rc pb ∧
      rcF = (rc : F) ∧ 1 ≤ rc ∧ rc < rcLimit ∧
      lenF = (len : F) ∧
      pb.ctor = IxCC.Fir.arrInfo len ∧
      1 ≤ len ∧ len ≤ cap ∧ cap < rcLimit ∧
      pb.fields.length = len ∧
      base + cap ≤ ram.length ∧
      (∀ j (hj : j < pb.fields.length),
        ∃ v, ram[base + j]? = some v ∧
          EncVal ctors cellAddr cellClass (pb.fields[j]'hj) v) ∧
      (∀ j < cap,
        ∃ v, ram[base + j]? = some v ∧
          v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) := by
  generalize hcv : (MutValue.construct arrCellEnumName "Live"
    [.field rcF, .field lenF, .mutSlice valTy base cap] : MutSourceValue F) = cv at h
  cases h with
  | @live sc _ _ _ _ _ _ =>
    simp only [MutValue.construct.injEq] at hcv
    cases sc <;> simp [arrCellEnumName, cellEnumNameOf, cellSEnumName, cellMEnumName,
      cellLEnumName] at hcv
  | liveArr hRcPos hRcLt hCtor hLenPos hLenLeCap hCapLt hFieldsLen hBaseEnd hElems hSlots =>
    simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.field.injEq,
      MutValue.mutSlice.injEq] at hcv
    obtain ⟨_, _, rfl, rfl, ⟨_, rfl, rfl⟩, _⟩ := hcv
    exact ⟨rfl, _, _, _, rfl, rfl, hRcPos, hRcLt, rfl, hCtor, hLenPos, hLenLeCap, hCapLt,
      hFieldsLen, hBaseEnd, fun j hj => hElems j (by omega), hSlots⟩

/-- Cell `a` in `(st, cellAddr, ram)` is a live `.arr` cell (`ArrCell::Live`) owning backing slice
`[base, base + cap)`. -/
def CellOwnsSlice {F : Type} (st : PhysState) (cellAddr : Nat → Option Nat) (ram : MutRam F)
    (a base cap : Nat) : Prop :=
  ∃ (rc addr : Nat) (pb : PhysBody) (rcF lenF : F),
    a < st.cells.length ∧
    cellAddr a = some addr ∧
    st.cells[a]? = some (PhysCell.live rc pb) ∧
    pb.ctor.key = .arr ∧
    ram[addr]? = some (.construct arrCellEnumName "Live"
      [.field rcF, .field lenF, .mutSlice valTy base cap])

/-- A slice `[base, base + cap)` in `ram` is disjoint from every physical cell header
`cellAddr a' = some addr'` and every live array cell's backing slice in `(st, cellAddr, ram)`. -/
def SliceDisjoint {F : Type} (st : PhysState) (cellAddr : Nat → Option Nat) (ram : MutRam F)
    (base cap : Nat) : Prop :=
  base + cap ≤ ram.length ∧
  (∀ a' addr', cellAddr a' = some addr' → ¬ (base ≤ addr' ∧ addr' < base + cap)) ∧
  (∀ a' b' c', CellOwnsSlice st cellAddr ram a' b' c' →
    base + cap ≤ b' ∨ b' + c' ≤ base)

/-- Concrete 4-class Full-RC + Leaking RAM invariant (zero free lists, `ram = []` initially):
- Every physical cell `a < st.cells.length` has 4-class bucket `cellClass a : HeapModel.SizeClass`
  and sits at an injective RAM address `cellAddr a = some addr` (`addr < ram.length`) encoding
  `st.cells[a]` at type `heapCellTyOf (cellClass a)`; out-of-range indices `a ≥ st.cells.length`
  have `cellAddr a = none`.
- Every live array cell's backing slice `[base, base + cap)` is disjoint from all cell headers and
  all other live array cells' backing slices. -/
structure RamRel {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (st : PhysState) (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass)
    (ram : MutRam F) : Prop where
  addrMapped : ∀ a < st.cells.length, ∃ addr, cellAddr a = some addr ∧ addr < ram.length
  addrNone : ∀ a, st.cells.length ≤ a → cellAddr a = none
  addrInj : ∀ a₁ a₂ addr, cellAddr a₁ = some addr → cellAddr a₂ = some addr → a₁ = a₂
  cellEnc : ∀ a (ha : a < st.cells.length) addr, cellAddr a = some addr →
    ∃ mv, ram[addr]? = some mv ∧
      EncCell ctors cellAddr cellClass ram (cellClass a) (st.cells[a]'ha) mv
  sliceNoCell : ∀ a base cap, CellOwnsSlice st cellAddr ram a base cap →
    ∀ a' addr', cellAddr a' = some addr' → ¬ (base ≤ addr' ∧ addr' < base + cap)
  sliceDisj : ∀ a₁ b₁ c₁ a₂ b₂ c₂,
    CellOwnsSlice st cellAddr ram a₁ b₁ c₁ →
    CellOwnsSlice st cellAddr ram a₂ b₂ c₂ →
    a₁ ≠ a₂ → b₁ + c₁ ≤ b₂ ∨ b₂ + c₂ ≤ b₁

/-- `ram'` has the same length as `ram` and agrees with `ram` outside `{addr | ∃ b, cellAddr b = some addr}`. -/
def RamHeadersOnly {F : Type} (cellAddr : Nat → Option Nat) (ram ram' : MutRam F) : Prop :=
  ram'.length = ram.length ∧
  ∀ addr, (∀ b, cellAddr b ≠ some addr) → ram'[addr]? = ram[addr]?

/-- `ram'` is at least as long as `ram` and agrees with `ram` at every address `< ram.length`
outside `{addr | ∃ b, cellAddr b = some addr}`. -/
def RamPreservesOutsideHeaders {F : Type} (cellAddr : Nat → Option Nat)
    (ram ram' : MutRam F) : Prop :=
  ram.length ≤ ram'.length ∧
  ∀ addr < ram.length, (∀ b, cellAddr b ≠ some addr) → ram'[addr]? = ram[addr]?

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

@[simp] theorem cellPtrOf_type {F : Type} (sc : SizeClass) (addr : Nat) :
    (cellPtrOf sc addr : MutSourceValue F).type = mutCellTyOf sc := by
  cases sc <;> simp [cellPtrOf, MutValue.type, mutCellTyOf, mutCellSTy, mutCellMTy, mutCellLTy,
    cellTyOf]

@[simp] theorem arrCellPtr_type {F : Type} (addr : Nat) :
    (arrCellPtr addr : MutSourceValue F).type = mutArrCellTy := by
  simp [arrCellPtr, MutValue.type, mutArrCellTy, arrCellTy]

@[simp] theorem encOptCell_type {F : Type} (cellAddr : Nat → Option Nat)
    (cellClass : Nat → HeapModel.SizeClass) (o : Option Nat) :
    (encOptCell cellAddr cellClass o : MutSourceValue F).type = optCellTy := by
  cases o with
  | none => simp [encOptCell, MutValue.type, optCellTy]
  | some a =>
    cases h : toRepClass? (cellClass a) <;> simp [encOptCell, h, MutValue.type, optCellTy]

theorem encVal_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F}
    (h : EncVal ctors cellAddr cellClass pv mv) :
    mv.type = valTy := by
  cases h <;> simp [MutValue.type, valTy]

theorem encArrVal_type {F : Type} {cellAddr : Nat → Option Nat}
    {cellClass : Nat → HeapModel.SizeClass} {pv : PhysVal} {mv : MutSourceValue F}
    (h : EncArrVal cellAddr cellClass pv mv) :
    mv.type = arrValTy := by
  cases h <;> simp [MutValue.type, arrValTy]

theorem encRepVal_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {r : MutRep} {pv : PhysVal} {mv : MutSourceValue F}
    (h : EncRepVal ctors cellAddr cellClass r pv mv) :
    mv.type = r.aiurTy := by
  cases h with
  | irr => simp [MutValue.type, MutRep.aiurTy, unitTy]
  | u8 _ | u16 _ | u32 _ | «enum» _ _ _ _ => simp [MutValue.type, MutRep.aiurTy]
  | u64 _ => simp [MutValue.type, MutRep.aiurTy]
  | ptr _ _ => simp [MutRep.aiurTy, cellPtrOf_type]
  | arr hA => exact encArrVal_type hA
  | val hV => exact encVal_type hV

theorem encBody_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (h : EncBody ctors cellAddr cellClass sc pb mv) :
    mv.type = objBodyTyOf sc := by
  cases h <;>
    (cases sc <;> simp [MutValue.type, objBodyTyOf, objBodyEnumNameOf,
      objBodySTy, objBodyMTy, objBodyLTy])

theorem encCell_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass} {ram : MutRam F}
    {hc : HeapModel.SizeClass} {pc : PhysCell} {cv : MutSourceValue F}
    (h : EncCell ctors cellAddr cellClass ram hc pc cv) :
    cv.type = heapCellTyOf hc := by
  cases h with
  | @live sc _ _ _ _ _ _ =>
    cases sc <;> simp [MutValue.type, heapCellTyOf, toHeapClass, cellEnumNameOf,
      cellSTy, cellMTy, cellLTy]
  | liveArr _ _ _ _ _ _ _ _ _ _ =>
    simp [MutValue.type, heapCellTyOf, arrCellTy]

theorem encOptCell_wellFormed {F : Type} (ctors : List IxCC.Lam.CtorInfo)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) (o : Option Nat) :
    (encOptCell cellAddr cellClass o : MutSourceValue F).wellFormed (repEnums ctors) = true := by
  cases o with
  | none =>
    rw [encOptCell, MutValue.wellFormed_construct]
    exact ⟨{ name := "None", fields := [] }, repEnums_findConstructor_optCell_none ctors,
      rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | some a =>
    cases h : toRepClass? (cellClass a) with
    | none =>
      simp only [encOptCell, h]
      rw [MutValue.wellFormed_construct]
      exact ⟨{ name := "None", fields := [] }, repEnums_findConstructor_optCell_none ctors,
        rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩
    | some sc =>
      simp only [encOptCell, h]
      rw [MutValue.wellFormed_construct]
      refine ⟨{ name := optSomeCtorOf sc, fields := [mutCellTyOf sc] },
        repEnums_findConstructor_optCell_someOf ctors sc, ?_, ?_⟩
      · simp [cellPtrOf_type]
      · intro v hv; simp only [List.mem_singleton] at hv; subst hv
        simp [cellPtrOf]

theorem encVal_wellFormed {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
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
  | @ptr _ _ sc _ _ =>
    rw [MutValue.wellFormed_construct]
    refine ⟨{ name := valPtrCtorOf sc, fields := [mutCellTyOf sc] },
      repEnums_findConstructor_val_ptrOf ctors sc, ?_, ?_⟩
    · simp [cellPtrOf_type]
    · intro v hv; simp only [List.mem_singleton] at hv; subst hv
      simp [cellPtrOf]
  | ptrArr _ _ =>
    simp [MutValue.wellFormed, repEnums_findConstructor_val_PA, arrCellPtr,
      MutValue.type, mutArrCellTy]

theorem encArrVal_wellFormed {F : Type} (ctors : List IxCC.Lam.CtorInfo)
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F}
    (h : EncArrVal cellAddr cellClass pv mv) :
    mv.wellFormed (repEnums ctors) = true := by
  cases h with
  | arr0 =>
    simp [MutValue.wellFormed, repEnums_findConstructor_arrVal_arr0]
  | some _ _ =>
    simp [MutValue.wellFormed, repEnums_findConstructor_arrVal_some, arrCellPtr,
      MutValue.type, mutArrCellTy]

theorem encRepVal_wellFormed {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {r : MutRep} {pv : PhysVal} {mv : MutSourceValue F}
    (h : EncRepVal ctors cellAddr cellClass r pv mv) :
    mv.wellFormed (repEnums ctors) = true := by
  cases h with
  | irr | u8 _ | u16 _ | u32 _ | u64 _ | «enum» _ _ _ _ => simp [MutValue.wellFormed]
  | ptr _ _ => simp [cellPtrOf]
  | arr hA => exact encArrVal_wellFormed ctors hA
  | val hV => exact encVal_wellFormed hV

private theorem encVal_list_types_wf {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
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
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (h : EncBody ctors cellAddr cellClass sc pb mv) :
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

theorem encCell_wellFormed {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass} {ram : MutRam F}
    {hc : HeapModel.SizeClass} {pc : PhysCell} {cv : MutSourceValue F}
    (h : EncCell ctors cellAddr cellClass ram hc pc cv) :
    cv.wellFormed (repEnums ctors) = true := by
  cases h with
  | @live sc rc pb mvBody _ _ hBody =>
    rw [MutValue.wellFormed_construct]
    refine ⟨{ name := "Live", fields := [.field, objBodyTyOf sc] },
      repEnums_findConstructor_cellOf_live ctors sc, ?_, ?_⟩
    · simp [MutValue.type, encBody_type hBody]
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · simp
      · exact encBody_wellFormed hBody
  | liveArr _ _ _ _ _ _ _ _ _ _ =>
    simp [MutValue.wellFormed, repEnums_findConstructor_arrCell_live, MutValue.type, mutValSliceTy]

theorem encBody_physResetShell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ctor : IxCC.Fir.CtorInfo} {sc : SizeClass}
    (hNeArr : ctor.key ≠ .arr)
    (hClass : sizeClassOfCtor ctor = sc) :
    EncBody (F := F) ctors cellAddr cellClass sc (physResetShell ctor)
      (.construct (objBodyEnumNameOf sc) "Shell" []) :=
  .shell hNeArr hClass (fun _ hu => List.eq_of_mem_replicate hu)

theorem encBody_mono {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {c₁ c₂ : Nat → Option Nat} {k₁ k₂ : Nat → HeapModel.SizeClass}
    {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂)
    (hBody : EncBody ctors c₁ k₁ sc pb mv) :
    EncBody ctors c₂ k₂ sc pb mv := by
  cases hBody with
  | shell hNeArr hClass hErased =>
    exact .shell hNeArr hClass hErased
  | ctor hNeArr hEntry hArityPos hCtorArity hClass hFieldsLen hFields =>
    refine .ctor hNeArr hEntry hArityPos hCtorArity hClass hFieldsLen ?_
    exact hFields.imp (fun _ _ hv => hv.mono hext)

theorem encCell_mono {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {c₁ c₂ : Nat → Option Nat} {k₁ k₂ : Nat → HeapModel.SizeClass} {ram₁ ram₂ : MutRam F}
    {hc : HeapModel.SizeClass} {pc : PhysCell} {cv : MutSourceValue F}
    (hext : CellAddrExtends c₁ k₁ c₂ k₂)
    (hCell : EncCell ctors c₁ k₁ ram₁ hc pc cv)
    (hSlice : ∀ rcF lenF base cap,
      cv = .construct arrCellEnumName "Live"
        [.field rcF, .field lenF, .mutSlice valTy base cap] →
      base + cap ≤ ram₂.length ∧ ∀ j < cap, ram₂[base + j]? = ram₁[base + j]?) :
    EncCell ctors c₂ k₂ ram₂ hc pc cv := by
  cases hCell with
  | live hRcPos hRcLt hBody =>
    exact .live hRcPos hRcLt (encBody_mono hext hBody)
  | @liveArr rc len base cap pb hRcPos hRcLt hCtor hLenPos hLenLeCap hCapLt
      hFieldsLen _ hElems hSlots =>
    obtain ⟨hEnd₂, hAgree⟩ := hSlice (rc : F) (len : F) base cap rfl
    refine .liveArr hRcPos hRcLt hCtor hLenPos hLenLeCap hCapLt hFieldsLen hEnd₂ ?_ ?_
    · intro j hj
      obtain ⟨v, hv, henc⟩ := hElems j hj
      exact ⟨v, (hAgree j (by omega)).trans hv, henc.mono hext⟩
    · intro j hj
      obtain ⟨v, hv, hty, hwf⟩ := hSlots j hj
      exact ⟨v, (hAgree j hj).trans hv, hty, hwf⟩

theorem ctorEntry?_idx_lt {ctors : List IxCC.Lam.CtorInfo} {k : IxCC.Key.CtorKey}
    {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (h : ctorEntry? ctors k = some (idx, entry)) :
    idx < ctors.length :=
  (List.getElem?_eq_some_iff.mp (ctorEntry?_sound h).1).1

/-! ### `RamRel`, `RamHeadersOnly`, & Slice Structural Lemmas -/

theorem RamHeadersOnly.refl {F : Type} (cellAddr : Nat → Option Nat) (ram : MutRam F) :
    RamHeadersOnly cellAddr ram ram :=
  ⟨rfl, fun _ _ => rfl⟩

theorem RamHeadersOnly.trans {F : Type} {cellAddr : Nat → Option Nat}
    {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RamHeadersOnly cellAddr r₁ r₂) (h₂₃ : RamHeadersOnly cellAddr r₂ r₃) :
    RamHeadersOnly cellAddr r₁ r₃ :=
  ⟨h₂₃.1.trans h₁₂.1, fun addr hb => (h₂₃.2 addr hb).trans (h₁₂.2 addr hb)⟩

theorem RamHeadersOnly.set_cell {F : Type} {a addr0 : Nat} (cellAddr : Nat → Option Nat)
    (ram : MutRam F) (v : MutSourceValue F) (haddr : cellAddr a = some addr0) :
    RamHeadersOnly cellAddr ram (ram.set addr0 v) := by
  refine ⟨List.length_set, fun addr hb => ?_⟩
  have hne : addr0 ≠ addr := fun heq => hb a (heq ▸ haddr)
  rw [List.getElem?_set_ne hne]

theorem RamHeadersOnly.toPreserves {F : Type} {cellAddr : Nat → Option Nat}
    {ram ram' : MutRam F} (h : RamHeadersOnly cellAddr ram ram') :
    RamPreservesOutsideHeaders cellAddr ram ram' :=
  ⟨by rw [h.1], fun addr _ hb => h.2 addr hb⟩

theorem RamHeadersOnly.slice_eq {F : Type} {cellAddr : Nat → Option Nat}
    {ram ram' : MutRam F} {base cap : Nat}
    (h : RamHeadersOnly cellAddr ram ram')
    (hNoCell : ∀ b addr', cellAddr b = some addr' → ¬ (base ≤ addr' ∧ addr' < base + cap)) :
    ∀ j < cap, ram'[base + j]? = ram[base + j]? := by
  intro j hj
  apply h.2 (base + j)
  intro b hb
  exact hNoCell b (base + j) hb ⟨by omega, by omega⟩

theorem RamPreservesOutsideHeaders.slice_eq {F : Type} {cellAddr : Nat → Option Nat}
    {ram ram' : MutRam F} {base cap : Nat}
    (h : RamPreservesOutsideHeaders cellAddr ram ram')
    (hBaseEnd : base + cap ≤ ram.length)
    (hNoCell : ∀ b addr', cellAddr b = some addr' → ¬ (base ≤ addr' ∧ addr' < base + cap)) :
    ∀ j < cap, ram'[base + j]? = ram[base + j]? := by
  intro j hj
  apply h.2 (base + j) (by omega)
  intro b hb
  exact hNoCell b (base + j) hb ⟨by omega, by omega⟩

theorem ramRel_empty {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo) :
    RamRel (F := F) ctors PhysState.empty (fun _ => none) (fun _ => .small) [] where
  addrMapped := fun _ ha => by simp [PhysState.empty] at ha
  addrNone := fun _ _ => rfl
  addrInj := fun _ _ _ h => by cases h
  cellEnc := fun _ ha => by simp [PhysState.empty] at ha
  sliceNoCell := fun _ _ _ hc => by rcases hc with ⟨_, _, _, _, _, ha, _⟩; simp [PhysState.empty] at ha
  sliceDisj := fun _ _ _ _ _ _ hc => by rcases hc with ⟨_, _, _, _, _, ha, _⟩; simp [PhysState.empty] at ha

abbrev RamRel.empty := @ramRel_empty

theorem ramRel_addr_lt_of_some {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F}
    (h : RamRel ctors st cellAddr cellClass ram) {a addr : Nat} (hAddr : cellAddr a = some addr) :
    a < st.cells.length := by
  by_contra hge
  have hn := h.addrNone a (by omega)
  rw [hAddr] at hn
  cases hn

theorem ramRel_addr_lt_ram {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F}
    (h : RamRel ctors st cellAddr cellClass ram) {a addr : Nat} (hAddr : cellAddr a = some addr) :
    addr < ram.length := by
  obtain ⟨addr', hAddr', hlt⟩ := h.addrMapped a (ramRel_addr_lt_of_some h hAddr)
  rw [hAddr] at hAddr'
  cases hAddr'
  exact hlt

theorem ramRel_addr_lt_of_heapCell_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {hc : HeapModel.SizeClass} {a addr : Nat} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hget : ram[addr]? = some cv) (hty : cv.type = heapCellTyOf hc) :
    a < st.cells.length ∧ cellClass a = hc := by
  have ha : a < st.cells.length := ramRel_addr_lt_of_some h hAddr
  obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha addr hAddr
  rw [hget, Option.some.injEq] at hmv
  subst hmv
  have hty' : heapCellTyOf (cellClass a) = heapCellTyOf hc := (encCell_type henc).symm.trans hty
  exact ⟨ha, heapCellTyOf_inj hty'⟩

theorem ramRel_addr_lt_of_cell_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {sc : SizeClass} {a addr : Nat} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hget : ram[addr]? = some cv) (hty : cv.type = cellTyOf sc) :
    a < st.cells.length ∧ cellClass a = toHeapClass sc :=
  ramRel_addr_lt_of_heapCell_type (hc := toHeapClass sc) h hAddr hget (by simpa using hty)

theorem ramRel_get_cell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {hc : HeapModel.SizeClass} {a addr : Nat} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hget : ram[addr]? = some cv) (hty : cv.type = heapCellTyOf hc) :
    ∃ pc, st.cells[a]? = some pc ∧ a < st.cells.length ∧ cellClass a = hc ∧
      pc.sizeClass = hc ∧ EncCell ctors cellAddr cellClass ram hc pc cv := by
  obtain ⟨ha, hcl⟩ := ramRel_addr_lt_of_heapCell_type h hAddr hget hty
  obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha addr hAddr
  rw [hget, Option.some.injEq] at hmv
  subst hmv
  rw [hcl] at henc
  exact ⟨st.cells[a]'ha, List.getElem?_eq_getElem ha, ha, hcl, encCell_sizeClass henc, henc⟩

theorem ramRel_get_live_cell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {sc : SizeClass} {a addr : Nat} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hget : ram[addr]? = some cv) (hty : cv.type = cellTyOf sc) :
    ∃ rc pb mvBody,
      st.cells[a]? = some (.live rc pb) ∧
      a < st.cells.length ∧
      cellClass a = toHeapClass sc ∧
      1 ≤ rc ∧ rc < rcLimit ∧
      cv = .construct (cellEnumNameOf sc) "Live" [.field (rc : F), mvBody] ∧
      HeapModel.sizeClassOfBody pb = toHeapClass sc ∧
      EncBody ctors cellAddr cellClass sc pb mvBody := by
  obtain ⟨pc, hstCell, ha, hcl, hsz, henc⟩ :=
    ramRel_get_cell (hc := toHeapClass sc) h hAddr hget (by simpa using hty)
  generalize hhc : toHeapClass sc = hc at henc
  cases henc with
  | @live sc' rc pb mvBody hRcPos hRcLt hBody =>
    have hscEq : sc = sc' := toHeapClass_inj hhc
    subst hscEq
    exact ⟨rc, pb, mvBody, hstCell, ha, hcl, hRcPos, hRcLt, rfl, hsz, hBody⟩
  | liveArr _ _ _ _ _ _ _ _ _ _ =>
    exact absurd hhc (toHeapClass_ne_arr sc)

theorem ramRel_get_live_arrCell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {a addr : Nat} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hget : ram[addr]? = some cv) (hty : cv.type = arrCellTy) :
    ∃ rc len base cap pb,
      st.cells[a]? = some (.live rc pb) ∧
      a < st.cells.length ∧
      cellClass a = .arr ∧
      1 ≤ rc ∧ rc < rcLimit ∧
      pb.ctor = IxCC.Fir.arrInfo len ∧
      1 ≤ len ∧ len ≤ cap ∧ cap < rcLimit ∧
      ∃ (hFieldsLen : pb.fields.length = len),
      base + cap ≤ ram.length ∧
      cv = .construct arrCellEnumName "Live"
        [.field (rc : F), .field (len : F), .mutSlice valTy base cap] ∧
      (∀ j (hj : j < len),
        ∃ v, ram[base + j]? = some v ∧
          EncVal ctors cellAddr cellClass (pb.fields[j]'(by omega)) v) ∧
      (∀ j < cap,
        ∃ v, ram[base + j]? = some v ∧
          v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) := by
  obtain ⟨pc, hstCell, ha, hcl, _, henc⟩ :=
    ramRel_get_cell (hc := .arr) h hAddr hget hty
  generalize hhc : HeapModel.SizeClass.arr = hc at henc
  cases henc with
  | @live sc _ _ _ _ _ _ =>
    exact absurd hhc.symm (toHeapClass_ne_arr sc)
  | liveArr hRcPos hRcLt hCtor hLenPos hLenLeCap hCapLt hFieldsLen hBaseEnd hElems hSlots =>
    exact ⟨_, _, _, _, _, hstCell, ha, hcl, hRcPos, hRcLt, hCtor, hLenPos, hLenLeCap, hCapLt,
      hFieldsLen, hBaseEnd, rfl, hElems, hSlots⟩

theorem ramRel_get_cell_of_st {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {a : Nat} {pc : PhysCell}
    (h : RamRel ctors st cellAddr cellClass ram) (hget : st.cells[a]? = some pc) :
    ∃ addr cv, cellAddr a = some addr ∧ addr < ram.length ∧ ram[addr]? = some cv ∧
      pc.sizeClass = cellClass a ∧
      EncCell ctors cellAddr cellClass ram (cellClass a) pc cv := by
  have ha : a < st.cells.length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨addr, hAddr, hlt⟩ := h.addrMapped a ha
  obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha addr hAddr
  have hpc : st.cells[a]'ha = pc := by
    rw [List.getElem?_eq_getElem ha, Option.some.injEq] at hget
    exact hget
  rw [hpc] at henc
  exact ⟨addr, mv, hAddr, hlt, hmv, encCell_sizeClass henc, henc⟩

theorem ramRel_cellOwnsSlice_bounds {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {a base cap : Nat}
    (h : RamRel ctors st cellAddr cellClass ram) (ho : CellOwnsSlice st cellAddr ram a base cap) :
    base + cap ≤ ram.length ∧ cap < rcLimit := by
  rcases ho with ⟨rc, addr, pb, rcF, lenF, _, hAddr, hstCell, _, hramCell⟩
  obtain ⟨addr', cv, hAddr', _, hcv, _, henc⟩ := ramRel_get_cell_of_st h hstCell
  rw [hAddr] at hAddr'; cases hAddr'
  rw [hramCell, Option.some.injEq] at hcv
  subst hcv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCapLt, _, hBaseEnd, _, _⟩ :=
    encCell_liveArr_inv henc
  exact ⟨hBaseEnd, hCapLt⟩

theorem ramRel_cellOwnsSlice_of_arr {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {a addr : Nat} {rcF lenF : F} {base cap : Nat}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hramCell : ram[addr]? = some (.construct arrCellEnumName "Live"
      [.field rcF, .field lenF, .mutSlice valTy base cap])) :
    CellOwnsSlice st cellAddr ram a base cap := by
  have ha : a < st.cells.length := ramRel_addr_lt_of_some h hAddr
  obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha addr hAddr
  rw [hramCell, Option.some.injEq] at hmv
  subst hmv
  obtain ⟨_, rc, len, pb, hpc, _, _, _, _, hCtor, _, _, _, _, _, _, _⟩ :=
    encCell_liveArr_inv henc
  exact ⟨rc, addr, pb, rcF, lenF, ha, hAddr, by rw [List.getElem?_eq_getElem ha, hpc],
    by simp [hCtor, IxCC.Fir.arrInfo], hramCell⟩

/-- Update a cell header `ram[addr]` (where `cellAddr a = some addr`) at 4-class `cellClass a`
with a cell whose slice (if live array `ArrCell::Live`) is disjoint from all cell headers and all
other live array cells' slices. -/
theorem ramRel_set_cell_gen {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {a addr : Nat} {pc : PhysCell} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hpc : EncCell ctors cellAddr cellClass ram (cellClass a) pc cv)
    (hSliceNew : ∀ rcF lenF base cap,
      cv = .construct arrCellEnumName "Live"
        [.field rcF, .field lenF, .mutSlice valTy base cap] →
      (∀ a' addr', cellAddr a' = some addr' → ¬ (base ≤ addr' ∧ addr' < base + cap)) ∧
      (∀ a' b' c', CellOwnsSlice st cellAddr ram a' b' c' → a' ≠ a →
        base + cap ≤ b' ∨ b' + c' ≤ base)) :
    RamRel ctors { st with cells := st.cells.set a pc } cellAddr cellClass
      (ram.set addr cv) := by
  have ha : a < st.cells.length := ramRel_addr_lt_of_some h hAddr
  have haddrLt : addr < ram.length := ramRel_addr_lt_ram h hAddr
  have hho : RamHeadersOnly cellAddr ram (ram.set addr cv) :=
    RamHeadersOnly.set_cell cellAddr ram cv hAddr
  have howns_ne : ∀ a' b c, a' ≠ a →
      (CellOwnsSlice { st with cells := st.cells.set a pc } cellAddr (ram.set addr cv) a' b c →
       CellOwnsSlice st cellAddr ram a' b c) := by
    intro a' b c hne ⟨rc, addr', pb, rcF, lenF, ha', hAddr', hst', hka, hrg'⟩
    simp only [List.length_set] at ha'
    rw [List.getElem?_set_ne hne.symm] at hst'
    have haddrNe : addr ≠ addr' := fun heq => hne.symm (h.addrInj a a' addr hAddr (heq ▸ hAddr'))
    rw [List.getElem?_set_ne haddrNe] at hrg'
    exact ⟨rc, addr', pb, rcF, lenF, ha', hAddr', hst', hka, hrg'⟩
  have howns_eq : ∀ b c,
      CellOwnsSlice { st with cells := st.cells.set a pc } cellAddr (ram.set addr cv) a b c →
      ∃ rcF lenF, cv = .construct arrCellEnumName "Live"
        [.field rcF, .field lenF, .mutSlice valTy b c] := by
    intro b c ⟨_, addr', _, rcF, lenF, _, hAddr', _, _, hrg⟩
    rw [hAddr] at hAddr'; cases hAddr'
    rw [List.getElem?_set_self haddrLt, Option.some.injEq] at hrg
    exact ⟨rcF, lenF, hrg⟩
  refine
    { addrMapped := by simpa using h.addrMapped
      addrNone := by simpa using h.addrNone
      addrInj := h.addrInj
      cellEnc := ?_
      sliceNoCell := ?_
      sliceDisj := ?_ }
  · intro i hi addrI hAddrI
    have hi' : i < st.cells.length := by simpa using hi
    by_cases hia : i = a
    · subst hia
      rw [hAddr] at hAddrI; cases hAddrI
      refine ⟨cv, List.getElem?_set_self haddrLt, ?_⟩
      simp only [List.getElem_set_self]
      refine encCell_mono (.refl _ _) hpc ?_
      intro rcF lenF base cap hEq
      have hNoCell := (hSliceNew rcF lenF base cap hEq).1
      rw [hEq] at hpc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hBaseEnd, _, _⟩ :=
        encCell_liveArr_inv hpc
      exact ⟨by simpa using hBaseEnd, hho.slice_eq hNoCell⟩
    · have haddrNe : addr ≠ addrI := fun heq => hia (h.addrInj a i addr hAddr (heq ▸ hAddrI)).symm
      obtain ⟨mv, hmv, henc⟩ := h.cellEnc i hi' addrI hAddrI
      refine ⟨mv, by rw [List.getElem?_set_ne haddrNe]; exact hmv, ?_⟩
      simp only [List.getElem_set_ne (Ne.symm hia)]
      refine encCell_mono (.refl _ _) henc ?_
      intro rcF lenF base cap hEq
      subst hEq
      have ho := ramRel_cellOwnsSlice_of_arr h hAddrI hmv
      obtain ⟨hBaseEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
      exact ⟨by simpa using hBaseEnd, hho.slice_eq (h.sliceNoCell i base cap ho)⟩
  · intro i base cap ho a' addr' hAddr'
    by_cases hia : i = a
    · subst hia
      obtain ⟨rcF, lenF, hEq⟩ := howns_eq base cap ho
      exact (hSliceNew rcF lenF base cap hEq).1 a' addr' hAddr'
    · exact h.sliceNoCell i base cap (howns_ne i base cap hia ho) a' addr' hAddr'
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

/-- Update a non-array constructor/shell cell `a` (of class `toHeapClass sc`) in place. -/
theorem ramRel_set_cell_nonArr {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {sc : SizeClass} {a addr rc : Nat} {pb : PhysBody} {mv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hClass : cellClass a = toHeapClass sc)
    (hRcPos : 1 ≤ rc) (hRcLt : rc < rcLimit)
    (hBody : EncBody ctors cellAddr cellClass sc pb mv) :
    RamRel ctors { st with cells := st.cells.set a (.live rc pb) } cellAddr cellClass
      (ram.set addr (.construct (cellEnumNameOf sc) "Live" [.field (rc : F), mv])) := by
  have hce : EncCell ctors cellAddr cellClass ram (cellClass a) (.live rc pb)
      (.construct (cellEnumNameOf sc) "Live" [.field (rc : F), mv]) := by
    rw [hClass]; exact .live hRcPos hRcLt hBody
  refine ramRel_set_cell_gen h hAddr hce ?_
  intro rcF lenF base cap hEq
  simp only [MutValue.construct.injEq] at hEq
  cases sc <;> simp [cellEnumNameOf, cellSEnumName, cellMEnumName, cellLEnumName,
    arrCellEnumName] at hEq

/-- Update an existing live non-array cell `a` keeping its exact same `mvBody` (used by
`rt_rc_inc_<sc>`, `rt_rc_dec_<sc>` for `rc > 1`, `rt_ensure_unique_<sc>`, and `resetE`). -/
theorem ramRel_set_cell_same_body {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {sc : SizeClass} {a addr rc₁ : Nat} {pb : PhysBody} {mvBody : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hClass : cellClass a = toHeapClass sc)
    (hRcPos : 1 ≤ rc₁) (hRcLt : rc₁ < rcLimit)
    (hBody : EncBody ctors cellAddr cellClass sc pb mvBody) :
    RamRel ctors { st with cells := st.cells.set a (.live rc₁ pb) } cellAddr cellClass
      (ram.set addr (.construct (cellEnumNameOf sc) "Live" [.field (rc₁ : F), mvBody])) :=
  ramRel_set_cell_nonArr h hAddr hClass hRcPos hRcLt hBody

/-- Update an existing live `.arr` cell `a` in place keeping its exact same backing slice
`[base, base + cap)` (used by `rt_rc_inc_a`, `rt_rc_dec_a` for `rc > 1`, `rt_ensure_unique_a`,
and CoW `set`/`push`/`pop` write-first header updates). -/
theorem ramRel_set_arrCell_same_slice {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {a addr rc₀ rc₁ len base cap : Nat} {pb : PhysBody}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hClass : cellClass a = .arr)
    (hramCell : ram[addr]? = some (.construct arrCellEnumName "Live"
      [.field (rc₀ : F), .field (len : F), .mutSlice valTy base cap]))
    (hRcPos : 1 ≤ rc₁) (hRcLt : rc₁ < rcLimit)
    (hCtor : pb.ctor = IxCC.Fir.arrInfo len)
    (hLenPos : 1 ≤ len) (hLenLeCap : len ≤ cap) (hCapLt : cap < rcLimit)
    (hFieldsLen : pb.fields.length = len)
    (hBaseEnd : base + cap ≤ ram.length)
    (hElems : ∀ j (hj : j < len),
      ∃ v, ram[base + j]? = some v ∧
        EncVal ctors cellAddr cellClass (pb.fields[j]'(by omega)) v)
    (hSlots : ∀ j < cap,
      ∃ v, ram[base + j]? = some v ∧
        v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) :
    RamRel ctors { st with cells := st.cells.set a (.live rc₁ pb) } cellAddr cellClass
      (ram.set addr (.construct arrCellEnumName "Live"
        [.field (rc₁ : F), .field (len : F), .mutSlice valTy base cap])) := by
  have hce : EncCell ctors cellAddr cellClass ram (cellClass a) (.live rc₁ pb)
      (.construct arrCellEnumName "Live"
        [.field (rc₁ : F), .field (len : F), .mutSlice valTy base cap]) := by
    rw [hClass]
    exact .liveArr hRcPos hRcLt hCtor hLenPos hLenLeCap hCapLt hFieldsLen hBaseEnd hElems hSlots
  refine ramRel_set_cell_gen h hAddr hce ?_
  intro rcF lenF base' cap' hEq
  simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hEq
  obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hEq
  have ho := ramRel_cellOwnsSlice_of_arr h hAddr hramCell
  exact ⟨h.sliceNoCell a base cap ho,
    fun a' b' c' ho' hne => h.sliceDisj a base cap a' b' c' ho ho' hne.symm⟩

/-- Update an existing live `.arr` cell `a` in place with a fresh (`SliceDisjoint`) backing slice
`[base, base + cap)` (used by `rt_arr_push` geometric 2× growth). -/
theorem ramRel_set_arrCell_fresh_slice {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {a addr rc len base cap : Nat} {pb : PhysBody}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hClass : cellClass a = .arr)
    (hRcPos : 1 ≤ rc) (hRcLt : rc < rcLimit)
    (hCtor : pb.ctor = IxCC.Fir.arrInfo len)
    (hLenPos : 1 ≤ len) (hLenLeCap : len ≤ cap) (hCapLt : cap < rcLimit)
    (hFieldsLen : pb.fields.length = len)
    (hdisj : SliceDisjoint st cellAddr ram base cap)
    (hElems : ∀ j (hj : j < len),
      ∃ v, ram[base + j]? = some v ∧
        EncVal ctors cellAddr cellClass (pb.fields[j]'(by omega)) v)
    (hSlots : ∀ j < cap,
      ∃ v, ram[base + j]? = some v ∧
        v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) :
    RamRel ctors { st with cells := st.cells.set a (.live rc pb) } cellAddr cellClass
      (ram.set addr (.construct arrCellEnumName "Live"
        [.field (rc : F), .field (len : F), .mutSlice valTy base cap])) := by
  have hce : EncCell ctors cellAddr cellClass ram (cellClass a) (.live rc pb)
      (.construct arrCellEnumName "Live"
        [.field (rc : F), .field (len : F), .mutSlice valTy base cap]) := by
    rw [hClass]
    exact .liveArr hRcPos hRcLt hCtor hLenPos hLenLeCap hCapLt hFieldsLen hdisj.1 hElems hSlots
  refine ramRel_set_cell_gen h hAddr hce ?_
  intro rcF lenF base' cap' hEq
  simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hEq
  obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hEq
  exact ⟨hdisj.2.1, fun a' b' c' ho' _ => hdisj.2.2 a' b' c' ho'⟩

/-- Append a new live cell of 4-class `hc` at `ram.length`, extending `cellAddr` and `cellClass`
monotonically (works including `ram = []`). -/
theorem ramRel_append_cell_gen {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {hc : HeapModel.SizeClass} {pc : PhysCell} {cv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hpc : EncCell ctors cellAddr cellClass ram hc pc cv)
    (hSliceNew : ∀ rcF lenF base cap,
      cv = .construct arrCellEnumName "Live"
        [.field rcF, .field lenF, .mutSlice valTy base cap] →
      SliceDisjoint st cellAddr ram base cap) :
    let cellAddr' := Function.update cellAddr st.cells.length (some ram.length)
    let cellClass' := Function.update cellClass st.cells.length hc
    CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
    cellAddr' st.cells.length = some ram.length ∧
    cellClass' st.cells.length = hc ∧
    RamPreservesOutsideHeaders cellAddr ram (ram ++ [cv]) ∧
    (∀ i addr, cellAddr' i = some addr →
      (cellAddr i = some addr ∧ cellClass' i = cellClass i) ∨
      (i = st.cells.length ∧ addr = ram.length ∧ cellClass' i = hc)) ∧
    RamRel ctors { st with cells := st.cells ++ [pc] } cellAddr' cellClass'
      (ram ++ [cv]) := by
  dsimp only
  set cellAddr' := Function.update cellAddr st.cells.length (some ram.length)
  set cellClass' := Function.update cellClass st.cells.length hc
  have hext : CellAddrExtends cellAddr cellClass cellAddr' cellClass' := by
    intro a addr hAddr
    have hlt : a < st.cells.length := ramRel_addr_lt_of_some h hAddr
    dsimp only [cellAddr', cellClass']
    exact ⟨by rw [Function.update_of_ne (Nat.ne_of_lt hlt)]; exact hAddr,
      Function.update_of_ne (Nat.ne_of_lt hlt) _ _⟩
  have hnewAddr : cellAddr' st.cells.length = some ram.length := Function.update_self ..
  have hnewClass : cellClass' st.cells.length = hc := Function.update_self ..
  have hpres : RamPreservesOutsideHeaders cellAddr ram (ram ++ [cv]) :=
    ⟨by simp, fun addr hlt _ => List.getElem?_append_left hlt⟩
  have hsplit : ∀ i addr, cellAddr' i = some addr →
      (cellAddr i = some addr ∧ cellClass' i = cellClass i) ∨
      (i = st.cells.length ∧ addr = ram.length ∧ cellClass' i = hc) := by
    intro i addr hi
    by_cases hieq : i = st.cells.length
    · subst hieq
      rw [hnewAddr, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm, hnewClass⟩
    · rw [show cellAddr' i = cellAddr i from Function.update_of_ne hieq _ _] at hi
      exact Or.inl ⟨hi, Function.update_of_ne hieq _ _⟩
  have howns_old : ∀ i b c, i < st.cells.length →
      CellOwnsSlice { st with cells := st.cells ++ [pc] } cellAddr' (ram ++ [cv]) i b c →
      CellOwnsSlice st cellAddr ram i b c := by
    intro i b c hi ⟨rc', addr', pb', rcF, lenF, _, hAddr', hst', hka, hrg'⟩
    rw [List.getElem?_append_left hi] at hst'
    have hca : cellAddr' i = cellAddr i := Function.update_of_ne (Nat.ne_of_lt hi) _ _
    rw [hca] at hAddr'
    rw [List.getElem?_append_left (ramRel_addr_lt_ram h hAddr')] at hrg'
    exact ⟨rc', addr', pb', rcF, lenF, hi, hAddr', hst', hka, hrg'⟩
  have howns_new : ∀ b c,
      CellOwnsSlice { st with cells := st.cells ++ [pc] } cellAddr' (ram ++ [cv])
        st.cells.length b c →
      ∃ rcF lenF, cv = .construct arrCellEnumName "Live"
        [.field rcF, .field lenF, .mutSlice valTy b c] := by
    intro b c ⟨_, addr', _, rcF, lenF, _, hAddr', _, _, hrg⟩
    rw [hnewAddr, Option.some.injEq] at hAddr'
    subst addr'
    simp only [List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hrg
    exact ⟨rcF, lenF, hrg⟩
  refine ⟨hext, hnewAddr, hnewClass, hpres, hsplit, ?_⟩
  refine
    { addrMapped := ?_
      addrNone := ?_
      addrInj := ?_
      cellEnc := ?_
      sliceNoCell := ?_
      sliceDisj := ?_ }
  · intro a ha
    simp only [List.length_append, List.length_singleton] at ha
    by_cases hlt : a < st.cells.length
    · obtain ⟨addr, hAddr, hltR⟩ := h.addrMapped a hlt
      exact ⟨addr, (hext a addr hAddr).1, by simp; omega⟩
    · have heq : a = st.cells.length := by omega
      subst heq
      exact ⟨ram.length, hnewAddr, by simp⟩
  · intro a ha
    simp only [List.length_append, List.length_singleton] at ha
    rw [show cellAddr' a = cellAddr a from Function.update_of_ne (by omega) _ _]
    exact h.addrNone a (by omega)
  · intro a₁ a₂ addr h₁ h₂
    by_cases hl1 : a₁ = st.cells.length <;> by_cases hl2 : a₂ = st.cells.length
    · rw [hl1, hl2]
    · subst hl1
      rw [hnewAddr, Option.some.injEq] at h₁; subst addr
      rw [show cellAddr' a₂ = cellAddr a₂ from Function.update_of_ne hl2 _ _] at h₂
      have := ramRel_addr_lt_ram h h₂; omega
    · subst hl2
      rw [hnewAddr, Option.some.injEq] at h₂; subst addr
      rw [show cellAddr' a₁ = cellAddr a₁ from Function.update_of_ne hl1 _ _] at h₁
      have := ramRel_addr_lt_ram h h₁; omega
    · rw [show cellAddr' a₁ = cellAddr a₁ from Function.update_of_ne hl1 _ _] at h₁
      rw [show cellAddr' a₂ = cellAddr a₂ from Function.update_of_ne hl2 _ _] at h₂
      exact h.addrInj a₁ a₂ addr h₁ h₂
  · intro a ha addr hAddr
    simp only [List.length_append, List.length_singleton] at ha
    by_cases hlt : a < st.cells.length
    · have hca : cellAddr' a = cellAddr a := Function.update_of_ne (Nat.ne_of_lt hlt) _ _
      have hcc : cellClass' a = cellClass a := Function.update_of_ne (Nat.ne_of_lt hlt) _ _
      rw [hca] at hAddr
      obtain ⟨mv', hmv', henc⟩ := h.cellEnc a hlt addr hAddr
      refine ⟨mv', by rw [List.getElem?_append_left (ramRel_addr_lt_ram h hAddr)]; exact hmv', ?_⟩
      simp only [List.getElem_append_left hlt, hcc]
      refine encCell_mono hext henc ?_
      intro rcF lenF base cap hEq
      subst hEq
      have ho := ramRel_cellOwnsSlice_of_arr h hAddr hmv'
      obtain ⟨hBaseEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
      exact ⟨by simp; omega, fun j hj => List.getElem?_append_left (by omega)⟩
    · have heq : a = st.cells.length := by omega
      subst heq
      rw [hnewAddr, Option.some.injEq] at hAddr; subst addr
      refine ⟨cv, by simp, ?_⟩
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero, hnewClass]
      refine encCell_mono hext hpc ?_
      intro rcF lenF base cap hEq
      have hdisj := hSliceNew rcF lenF base cap hEq
      exact ⟨by simp; have := hdisj.1; omega,
        fun j hj => List.getElem?_append_left (by have := hdisj.1; omega)⟩
  · intro i base cap ho a' addr' hAddr'
    have hiLen : i < st.cells.length + 1 := by
      rcases ho with ⟨_, _, _, _, _, hi, _⟩; simpa using hi
    by_cases hilt : i < st.cells.length
    · have hoOld := howns_old i base cap hilt ho
      obtain ⟨hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h hoOld
      by_cases ha'eq : a' = st.cells.length
      · subst ha'eq
        rw [hnewAddr, Option.some.injEq] at hAddr'; subst addr'
        omega
      · rw [show cellAddr' a' = cellAddr a' from Function.update_of_ne ha'eq _ _] at hAddr'
        exact h.sliceNoCell i base cap hoOld a' addr' hAddr'
    · have hieq : i = st.cells.length := by omega
      subst hieq
      obtain ⟨rcF, lenF, hcvEq⟩ := howns_new base cap ho
      have hdisj := hSliceNew rcF lenF base cap hcvEq
      by_cases ha'eq : a' = st.cells.length
      · subst ha'eq
        rw [hnewAddr, Option.some.injEq] at hAddr'; subst addr'
        have := hdisj.1; omega
      · rw [show cellAddr' a' = cellAddr a' from Function.update_of_ne ha'eq _ _] at hAddr'
        exact hdisj.2.1 a' addr' hAddr'
  · intro a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne
    have h1Len : a₁ < st.cells.length + 1 := by rcases ho₁ with ⟨_, _, _, _, _, h1, _⟩; simpa using h1
    have h2Len : a₂ < st.cells.length + 1 := by rcases ho₂ with ⟨_, _, _, _, _, h2, _⟩; simpa using h2
    by_cases hl1 : a₁ < st.cells.length <;> by_cases hl2 : a₂ < st.cells.length
    · exact h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂
        (howns_old a₁ b₁ c₁ hl1 ho₁) (howns_old a₂ b₂ c₂ hl2 ho₂) hne
    · have he2 : a₂ = st.cells.length := by omega
      subst he2
      obtain ⟨rcF, lenF, hcvEq⟩ := howns_new b₂ c₂ ho₂
      exact ((hSliceNew rcF lenF b₂ c₂ hcvEq).2.2 a₁ b₁ c₁ (howns_old a₁ b₁ c₁ hl1 ho₁)).symm
    · have he1 : a₁ = st.cells.length := by omega
      subst he1
      obtain ⟨rcF, lenF, hcvEq⟩ := howns_new b₁ c₁ ho₁
      exact (hSliceNew rcF lenF b₁ c₁ hcvEq).2.2 a₂ b₂ c₂ (howns_old a₂ b₂ c₂ hl2 ho₂)
    · omega

/-- Allocate a fresh non-array constructor/shell cell `st.allocCell pb` (rc = 1) at `ram.length`. -/
theorem ramRel_allocCell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {sc : SizeClass} {pb : PhysBody} {mv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hBody : EncBody ctors cellAddr cellClass sc pb mv) :
    let (a, st') := st.allocCell pb
    let cellAddr' := Function.update cellAddr a (some ram.length)
    let cellClass' := Function.update cellClass a (toHeapClass sc)
    let cv : MutSourceValue F := .construct (cellEnumNameOf sc) "Live" [.field ((1 : Nat) : F), mv]
    CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
    cellAddr' a = some ram.length ∧
    cellClass' a = toHeapClass sc ∧
    EncVal (F := F) ctors cellAddr' cellClass' (.ptr a)
      (.construct valEnumName (valPtrCtorOf sc) [cellPtrOf sc ram.length]) ∧
    RamPreservesOutsideHeaders cellAddr ram (ram ++ [cv]) ∧
    (∀ i addr, cellAddr' i = some addr →
      (cellAddr i = some addr ∧ cellClass' i = cellClass i) ∨
      (i = a ∧ addr = ram.length ∧ cellClass' i = toHeapClass sc)) ∧
    RamRel ctors st' cellAddr' cellClass' (ram ++ [cv]) := by
  have hpc : EncCell ctors cellAddr cellClass ram (toHeapClass sc) (.live 1 pb)
      (.construct (cellEnumNameOf sc) "Live" [.field ((1 : Nat) : F), mv]) :=
    .live (Nat.le_refl 1) (by unfold rcLimit; omega) hBody
  obtain ⟨hext, hnewAddr, hnewClass, hpres, hsplit, hram'⟩ :=
    ramRel_append_cell_gen h hpc (fun _ _ _ _ hEq => by
      simp only [MutValue.construct.injEq] at hEq
      cases sc <;> simp [cellEnumNameOf, cellSEnumName, cellMEnumName, cellLEnumName,
        arrCellEnumName] at hEq)
  dsimp only [PhysState.allocCell]
  exact ⟨hext, hnewAddr, hnewClass, .ptr hnewAddr hnewClass, hpres, hsplit, hram'⟩

/-- Allocate a fresh 4-col dynamic array cell `ArrCell::Live(1, len, mutSlice valTy base cap)`
backed by a fresh (`SliceDisjoint`) slice `[base, base + cap)`. -/
theorem ramRel_allocArrCell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {len base cap : Nat} {elems : List PhysVal}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hdisj : SliceDisjoint st cellAddr ram base cap)
    (hLenPos : 1 ≤ len) (hLenLeCap : len ≤ cap) (hCapLt : cap < rcLimit)
    (hLenEq : elems.length = len)
    (hElems : ∀ j (hj : j < len),
      ∃ v, ram[base + j]? = some v ∧ EncVal ctors cellAddr cellClass (elems[j]'(by omega)) v)
    (hPad : ∀ j, len ≤ j → j < cap →
      ∃ v, ram[base + j]? = some v ∧ v.type = valTy ∧ v.wellFormed (repEnums ctors) = true) :
    let (a, st') := st.allocCell (physArrBody elems)
    let cellAddr' := Function.update cellAddr a (some ram.length)
    let cellClass' := Function.update cellClass a .arr
    let cv : MutSourceValue F := .construct arrCellEnumName "Live"
      [.field ((1 : Nat) : F), .field (len : F), .mutSlice valTy base cap]
    CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
    cellAddr' a = some ram.length ∧
    cellClass' a = .arr ∧
    EncArrVal (F := F) cellAddr' cellClass' (.ptr a)
      (.construct arrValEnumName "Some" [arrCellPtr ram.length]) ∧
    EncVal (F := F) ctors cellAddr' cellClass' (.ptr a)
      (.construct valEnumName "PA" [arrCellPtr ram.length]) ∧
    RamPreservesOutsideHeaders cellAddr ram (ram ++ [cv]) ∧
    RamRel ctors st' cellAddr' cellClass' (ram ++ [cv]) := by
  have hSlots : ∀ j < cap,
      ∃ v, ram[base + j]? = some v ∧ v.type = valTy ∧ v.wellFormed (repEnums ctors) = true := by
    intro j hj
    by_cases hlt : j < len
    · obtain ⟨v, hv, henc⟩ := hElems j hlt
      exact ⟨v, hv, encVal_type henc, encVal_wellFormed henc⟩
    · exact hPad j (by omega) hj
  have hpc : EncCell ctors cellAddr cellClass ram .arr (.live 1 (physArrBody elems))
      (.construct arrCellEnumName "Live"
        [.field ((1 : Nat) : F), .field (len : F), .mutSlice valTy base cap]) :=
    .liveArr (Nat.le_refl 1) (by unfold rcLimit; omega) (by simp [physArrBody, hLenEq])
      hLenPos hLenLeCap hCapLt (by simp [physArrBody, hLenEq]) hdisj.1
      (fun j hj => by simpa [physArrBody] using hElems j hj) hSlots
  obtain ⟨hext, hnewAddr, hnewClass, hpres, _, hram'⟩ :=
    ramRel_append_cell_gen h hpc (fun _ _ base' cap' hEq => by
      simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hEq
      obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hEq
      exact hdisj)
  dsimp only [PhysState.allocCell]
  exact ⟨hext, hnewAddr, hnewClass, .some hnewAddr hnewClass, .ptrArr hnewAddr hnewClass,
    hpres, hram'⟩

/-- Appending a freshly allocated slice `List.replicate cap initVal` to `ram` preserves `RamRel`
and yields `SliceDisjoint` for the new slice `[ram.length, ram.length + cap)` (works including
`ram = []`). -/
theorem ramRel_allocSlice {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F}
    (h : RamRel ctors st cellAddr cellClass ram) (initVal : MutSourceValue F) (cap : Nat) :
    RamRel ctors st cellAddr cellClass (ram ++ List.replicate cap initVal) ∧
    SliceDisjoint st cellAddr (ram ++ List.replicate cap initVal) ram.length cap := by
  have hcellGet : ∀ a addr, cellAddr a = some addr →
      (ram ++ List.replicate cap initVal)[addr]? = ram[addr]? :=
    fun a addr hAddr => List.getElem?_append_left (ramRel_addr_lt_ram h hAddr)
  have howns : ∀ a b c,
      CellOwnsSlice st cellAddr (ram ++ List.replicate cap initVal) a b c ↔
      CellOwnsSlice st cellAddr ram a b c := by
    intro a b c
    constructor <;> rintro ⟨rc, addr, pb, rcF, lenF, ha, hAddr, hc, hka, hrg⟩
    · rw [hcellGet a addr hAddr] at hrg
      exact ⟨rc, addr, pb, rcF, lenF, ha, hAddr, hc, hka, hrg⟩
    · exact ⟨rc, addr, pb, rcF, lenF, ha, hAddr, hc, hka, (hcellGet a addr hAddr).trans hrg⟩
  have hram' : RamRel ctors st cellAddr cellClass (ram ++ List.replicate cap initVal) :=
    { addrMapped := fun a ha => by
        obtain ⟨addr, hAddr, hlt⟩ := h.addrMapped a ha
        exact ⟨addr, hAddr, by simp; omega⟩
      addrNone := h.addrNone
      addrInj := h.addrInj
      cellEnc := fun a ha addr hAddr => by
        obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha addr hAddr
        refine ⟨mv, (hcellGet a addr hAddr).trans hmv, encCell_mono (.refl _ _) henc ?_⟩
        intro rcF lenF base c' hEq
        subst hEq
        have ho := ramRel_cellOwnsSlice_of_arr h hAddr hmv
        obtain ⟨hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
        exact ⟨by simp; omega, fun j hj => List.getElem?_append_left (by omega)⟩
      sliceNoCell := fun a b c ho => h.sliceNoCell a b c ((howns a b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  refine ⟨hram', by simp, ?_, ?_⟩
  · intro a' addr' hAddr'
    have := ramRel_addr_lt_ram h hAddr'
    omega
  · intro a' b' c' ho'
    have hoOld := (howns a' b' c').mp ho'
    obtain ⟨hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h hoOld
    exact Or.inr hEnd

/-- Writing into a fresh (`SliceDisjoint`) slice preserves `RamRel` and `SliceDisjoint`. -/
theorem ramRel_write_fresh_slice {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {base cap idx : Nat} {val : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hdisj : SliceDisjoint st cellAddr ram base cap)
    (hidx : idx < cap) :
    RamRel ctors st cellAddr cellClass (ram.set (base + idx) val) ∧
    SliceDisjoint st cellAddr (ram.set (base + idx) val) base cap := by
  have hcellGet : ∀ a addr, cellAddr a = some addr →
      (ram.set (base + idx) val)[addr]? = ram[addr]? := by
    intro a addr hAddr
    have hno := hdisj.2.1 a addr hAddr
    have hne : base + idx ≠ addr := fun heq => hno ⟨by omega, by omega⟩
    rw [List.getElem?_set_ne hne]
  have howns : ∀ a b c,
      CellOwnsSlice st cellAddr (ram.set (base + idx) val) a b c ↔
      CellOwnsSlice st cellAddr ram a b c := by
    intro a b c
    constructor <;> rintro ⟨rc, addr, pb, rcF, lenF, ha, hAddr, hc, hka, hrg⟩
    · rw [hcellGet a addr hAddr] at hrg
      exact ⟨rc, addr, pb, rcF, lenF, ha, hAddr, hc, hka, hrg⟩
    · exact ⟨rc, addr, pb, rcF, lenF, ha, hAddr, hc, hka, (hcellGet a addr hAddr).trans hrg⟩
  have hram' : RamRel ctors st cellAddr cellClass (ram.set (base + idx) val) :=
    { addrMapped := by simpa using h.addrMapped
      addrNone := h.addrNone
      addrInj := h.addrInj
      cellEnc := fun a ha addr hAddr => by
        obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha addr hAddr
        refine ⟨mv, (hcellGet a addr hAddr).trans hmv, encCell_mono (.refl _ _) henc ?_⟩
        intro rcF lenF b' c' hEq
        subst hEq
        have ho := ramRel_cellOwnsSlice_of_arr h hAddr hmv
        obtain ⟨hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
        have hdisjPair := hdisj.2.2 a b' c' ho
        refine ⟨by simpa using hEnd, fun j hj => ?_⟩
        have hne : base + idx ≠ b' + j := by omega
        rw [List.getElem?_set_ne hne]
      sliceNoCell := fun a b c ho => h.sliceNoCell a b c ((howns a b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  refine ⟨hram', by simpa using hdisj.1, hdisj.2.1, ?_⟩
  intro a' b' c' ho'
  exact hdisj.2.2 a' b' c' ((howns a' b' c').mp ho')

/-- In-place reuse of non-array constructor cell `a` (at `cellAddr a = some addr`, class
`toHeapClass sc`) with a new constructor/shell body `EncBody`. -/
theorem ramRel_reuseInPlace {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {sc : SizeClass} {a addr : Nat} {pb : PhysBody} {mv : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram) (hAddr : cellAddr a = some addr)
    (hClass : cellClass a = toHeapClass sc)
    (hBody : EncBody ctors cellAddr cellClass sc pb mv) :
    RamRel ctors (st.reuseInPlace a pb) cellAddr cellClass
      (ram.set addr (.construct (cellEnumNameOf sc) "Live" [.field ((1 : Nat) : F), mv])) :=
  ramRel_set_cell_nonArr h hAddr hClass (Nat.le_refl 1) (by unfold rcLimit; omega) hBody

theorem sliceDisjoint_of_sub_live {F : Type} {st st' : PhysState}
    {cellAddr : Nat → Option Nat} {ram ram' : MutRam F} {base cap : Nat}
    (hdisj : SliceDisjoint st cellAddr ram base cap)
    (hramLen : ram.length ≤ ram'.length)
    (hsub : ∀ a' b' c', CellOwnsSlice st' cellAddr ram' a' b' c' →
      CellOwnsSlice st cellAddr ram a' b' c') :
    SliceDisjoint st' cellAddr ram' base cap :=
  ⟨le_trans hdisj.1 hramLen, hdisj.2.1,
    fun a' b' c' ho' => hdisj.2.2 a' b' c' (hsub a' b' c' ho')⟩

/-! ## 2. `HasMutFn`, `demotePureMutFns` Invariance, `RuntimeEnv`, & `ListPins` -/

/-- `prog` contains `func` (mapped to `F`), up to `isMutable` demotion by `demotePureMutFns`. -/
def HasMutFn {F : Type} [NatCast F] (prog : MutProgram F) (func : MutFunction Nat) : Prop :=
  ∃ m : Bool, prog.findFunction? func.name = some ({ func with isMutable := m }.map Nat.cast)

theorem demotePureMutFns_mem_up_to_mut {prog : MutProgram Nat} {func : MutFunction Nat}
    (hmem : func ∈ prog.functions) :
    ∃ m : Bool, { func with isMutable := m } ∈ (demotePureMutFns prog).functions := by
  by_cases h : (func.isMutable && (computePureFnSet prog).contains func.name) = true
  · refine ⟨false, ?_⟩
    simp only [demotePureMutFns, List.mem_map]
    exact ⟨func, hmem, by simp [h]⟩
  · refine ⟨func.isMutable, ?_⟩
    simp only [demotePureMutFns, List.mem_map]
    exact ⟨func, hmem, by simp [h]⟩

private theorem find?_map_of_pred {α β : Type} {l : List α} {f : α → β}
    {p : α → Bool} {q : β → Bool} (h : ∀ x, q (f x) = p x) :
    (l.map f).find? q = (l.find? p).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, h x]
    cases p x <;> simp [ih]

theorem findFunction?_demotePureMutFns_toField {F : Type} [NatCast F]
    (prog : MutProgram Nat) (name : String) :
    ((demotePureMutFns prog).toField F).findFunction? name =
      ((prog.toField F).findFunction? name).map fun f =>
        if f.isMutable && (computePureFnSet prog).contains f.name then
          { f with isMutable := false }
        else f := by
  unfold MutProgram.findFunction? MutProgram.toField MutProgram.map demotePureMutFns
  dsimp only
  have hmap :
      (prog.functions.map fun f =>
        if f.isMutable && (computePureFnSet prog).contains f.name then
          { f with isMutable := false }
        else f).map (MutFunction.map (fun n => (Nat.cast n : F))) =
      (prog.functions.map (MutFunction.map (fun n => (Nat.cast n : F)))).map fun f =>
        if f.isMutable && (computePureFnSet prog).contains f.name then
          { f with isMutable := false }
        else f := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro f _
    by_cases h : (f.isMutable && (computePureFnSet prog).contains f.name) = true
    · simp only [Function.comp_def, h, ↓reduceIte, MutFunction.map]
    · simp only [Function.comp_def, h, Bool.false_eq_true, ↓reduceIte, MutFunction.map]
  rw [hmap]
  exact find?_map_of_pred (fun f => by split <;> rfl)

theorem prepareCall_demotePureMutFns_eq {F : Type} [NatCast F] [DecidableEq F]
    {Address : Type} (prog : MutProgram Nat) (name : String)
    (args : List (MutValue F Address)) :
    prepareCall ((demotePureMutFns prog).toField F) name args =
      prepareCall (prog.toField F) name args := by
  unfold prepareCall
  rw [findFunction?_demotePureMutFns_toField]
  cases hfn : (prog.toField F).findFunction? name with
  | none =>
    simp only [Option.map_none]
    rfl
  | some func =>
    simp only [Option.map_some]
    by_cases h : (func.isMutable && (computePureFnSet prog).contains func.name) = true <;>
      simp [h, demotePureMutFns, MutProgram.toField, MutProgram.map]

theorem evalExpr_demotePureMutFns_iff {F : Type} [Field F] [DecidableEq F]
    (prog : MutProgram Nat) {locals : MutEnvironment F Nat} {expr : MutExpr F}
    {before after : MutStore F} {result : MutSourceValue F} :
    EvalExpr ((demotePureMutFns prog).toField F) locals expr before result after ↔
      EvalExpr (prog.toField F) locals expr before result after := by
  have fwd : ∀ {p₁ p₂ : MutProgram F},
      p₁.enums = p₂.enums →
      (∀ (name : String) (args : List (MutSourceValue F)),
        prepareCall p₁ name args = prepareCall p₂ name args) →
      ∀ {l e b r a}, EvalExpr p₁ l e b r a → EvalExpr p₂ l e b r a := by
    intro p₁ p₂ henums hprep l e b r a h
    induction h using EvalExpr.rec
      (motive_2 := fun l es b vs a _ => EvalArgs p₂ l es b vs a)
      (motive_3 := fun nm vs b r a _ => EvalFn p₂ nm vs b r a) with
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
    | hint _ ht ih => exact .hint ih (henums ▸ ht)
    | neg _ hn ih => exact .neg ih hn
    | binary _ _ hop lIH rIH => exact .binary lIH rIH hop
    | assertEq _ _ hop lIH rIH => exact .assertEq lIH rIH hop
    | ptrEq _ _ h1 h2 hs lIH rIH => exact .ptrEq lIH rIH h1 h2 hs
    | mutPtrEq _ _ h1 h2 lIH rIH => exact .mutPtrEq lIH rIH h1 h2
    | call _ _ aIH cIH => exact .call aIH cIH
    | matchValue _ hs _ vIH bIH => exact .matchValue vIH hs bIH
    | nil => exact .nil
    | cons _ _ hIH tIH => exact .cons hIH tIH
    | intro hp _ bIH => exact .intro ((hprep _ _).symm.trans hp) bIH
  constructor
  · exact fwd (p₁ := (demotePureMutFns prog).toField F) (p₂ := prog.toField F) rfl
      (fun nm as => prepareCall_demotePureMutFns_eq prog nm as)
  · exact fwd (p₁ := prog.toField F) (p₂ := (demotePureMutFns prog).toField F) rfl
      (fun nm as => (prepareCall_demotePureMutFns_eq prog nm as).symm)

theorem evalFn_demotePureMutFns_iff {F : Type} [Field F] [DecidableEq F]
    (prog : MutProgram Nat) {name : String} {args : List (MutSourceValue F)}
    {before after : MutStore F} {result : MutSourceValue F} :
    EvalFn ((demotePureMutFns prog).toField F) name args before result after ↔
      EvalFn (prog.toField F) name args before result after := by
  constructor
  · rintro ⟨hprep, hbody⟩
    rw [prepareCall_demotePureMutFns_eq] at hprep
    exact ⟨hprep, (evalExpr_demotePureMutFns_iff prog).mp hbody⟩
  · rintro ⟨hprep, hbody⟩
    rw [← prepareCall_demotePureMutFns_eq] at hprep
    exact ⟨hprep, (evalExpr_demotePureMutFns_iff prog).mpr hbody⟩

theorem evalExprWith_demotePureMutFns_eq {F : Type} [Field F] [DecidableEq F]
    (prog : MutProgram Nat)
    (hints : MutHintProvider F (prog.toField F).enums) (natDec : MutNatDecoder F) :
    ∀ (fuel : Nat) (locals : MutEnvironment F Nat) (expr : MutExpr F) (s : MutStore F),
      evalExprWith ((demotePureMutFns prog).toField F) hints natDec locals fuel expr s =
        evalExprWith (prog.toField F) hints natDec locals fuel expr s
  | 0, _, _, _ => rfl
  | fuel + 1, locals, expr, s => by
    have ih := evalExprWith_demotePureMutFns_eq prog hints natDec fuel
    have hmap : ∀ (es : List (MutExpr F)) (s0 : MutStore F),
        es.mapM (evalExprWith ((demotePureMutFns prog).toField F) hints natDec locals fuel) s0 =
        es.mapM (evalExprWith (prog.toField F) hints natDec locals fuel) s0 := by
      intro es
      induction es with
      | nil => intro _; rfl
      | cons e es ihEs =>
        intro s0
        simp only [List.mapM_cons, bind, StateT.bind, Except.bind, ih locals e s0]
        cases evalExprWith (prog.toField F) hints natDec locals fuel e s0 with
        | error err => rfl
        | ok p => simp only [ihEs p.2]
    cases expr with
    | literal _ | var _ => rfl
    | tuple es =>
      simp only [evalExprWith, bind, StateT.bind, Except.bind, hmap es s]
    | construct _ _ es =>
      simp only [evalExprWith, bind, StateT.bind, Except.bind, hmap es s]
    | project e _ | store e | load e | alloc e | read e | sliceLen e | neg e =>
      simp only [evalExprWith, bind, StateT.bind, Except.bind, ih locals e s]
    | hint _ e _ =>
      simp only [evalExprWith, bind, StateT.bind, Except.bind, ih locals e s]
      rfl
    | letValue pat e b =>
      simp only [evalExprWith, bind, StateT.bind, Except.bind, ih locals e s]
      cases evalExprWith (prog.toField F) hints natDec locals fuel e s with
      | error _ => rfl
      | ok p =>
        dsimp only
        cases pat.bindings p.1 with
        | none => rfl
        | some bs => exact ih (bs ++ locals) b p.2
    | write e1 e2 | allocSlice e1 e2 | sliceRead e1 e2 | binary _ e1 e2
    | assertEq _ e1 e2 | ptrEq e1 e2 | mutPtrEq e1 e2 =>
      simp only [evalExprWith, bind, StateT.bind, Except.bind, ih locals e1 s]
      cases evalExprWith (prog.toField F) hints natDec locals fuel e1 s with
      | error _ => rfl
      | ok p => simp only [ih locals e2 p.2]
    | sliceWrite e1 e2 e3 | sliceSub e1 e2 e3 =>
      simp only [evalExprWith, bind, StateT.bind, Except.bind, ih locals e1 s]
      cases evalExprWith (prog.toField F) hints natDec locals fuel e1 s with
      | error _ => rfl
      | ok p1 =>
        simp only [ih locals e2 p1.2]
        cases evalExprWith (prog.toField F) hints natDec locals fuel e2 p1.2 with
        | error _ => rfl
        | ok p2 => simp only [ih locals e3 p2.2]
    | call nm es =>
      simp only [evalExprWith, bind, StateT.bind, Except.bind, hmap es s]
      cases es.mapM (evalExprWith (prog.toField F) hints natDec locals fuel) s with
      | error _ => rfl
      | ok p =>
        dsimp only
        simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift,
          prepareCall_demotePureMutFns_eq]
        cases prepareCall (prog.toField F) nm p.1 with
        | error _ => rfl
        | ok cb => exact ih cb.1 cb.2 p.2
    | matchValue e arms =>
      simp only [evalExprWith, bind, StateT.bind, Except.bind, ih locals e s]
      cases evalExprWith (prog.toField F) hints natDec locals fuel e s with
      | error _ => rfl
      | ok p =>
        dsimp only
        cases selectArm p.1 arms with
        | none => rfl
        | some br => exact ih (br.1 ++ locals) br.2 p.2

/-- World predicate bundling constructor-table invariants, `PrimSpec.HasPrims`, pure recursive
extra primitives (`p_gcd`, `p_pow`), and `HasMutFn` lookups for all 33 Full-RC + Leaking
size-class + dedicated `ArrCell` runtime helpers (invariant under `demotePureMutFns`). -/
structure RuntimeEnv {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (listInfo : Option (Nat × Nat)) (prog : MutProgram F) : Prop where
  ctorsNodup : (ctors.map (·.key)).Nodup
  ctorsSmall : ctors.length < rcLimit
  hasPrims : PrimSpec.HasPrims prog
  hasGcd : prog.findFunction? "p_gcd" = some (fn_gcd.map Nat.cast)
  hasPow : prog.findFunction? "p_pow" = some (fn_pow.map Nat.cast)
  hasRcIncS : HasMutFn prog fn_rc_inc_s
  hasRcIncM : HasMutFn prog fn_rc_inc_m
  hasRcIncL : HasMutFn prog fn_rc_inc_l
  hasRcIncA : HasMutFn prog fn_rc_inc_a
  hasRcInc : HasMutFn prog fn_rc_inc
  hasRcDecS : HasMutFn prog fn_rc_dec_s
  hasRcDecM : HasMutFn prog fn_rc_dec_m
  hasRcDecL : HasMutFn prog (fn_rc_dec_l ctors)
  hasRcDecA : HasMutFn prog fn_rc_dec_a
  hasRcDec : HasMutFn prog fn_rc_dec
  hasEnsureUniqueS : HasMutFn prog fn_ensure_unique_s
  hasEnsureUniqueM : HasMutFn prog fn_ensure_unique_m
  hasEnsureUniqueL : HasMutFn prog (fn_ensure_unique_l ctors)
  hasEnsureUniqueA : HasMutFn prog fn_ensure_unique_a
  hasEnsureUnique : HasMutFn prog fn_ensure_unique
  hasArrDecRange : HasMutFn prog fn_arr_dec_range
  hasArrCopyMove : HasMutFn prog fn_arr_copy_move
  hasArrCopyInc : HasMutFn prog fn_arr_copy_inc
  hasListLen : HasMutFn prog (fn_list_len listInfo)
  hasListFillInc : HasMutFn prog (fn_list_fill_inc listInfo)
  hasArrToListLoop : HasMutFn prog (fn_arr_to_list_loop listInfo)
  hasArrReplicate : HasMutFn prog fn_arr_replicate
  hasArrSize : HasMutFn prog fn_arr_size
  hasArrGetU32 : HasMutFn prog fn_arr_get_u32
  hasArrGet : HasMutFn prog fn_arr_get
  hasArrSet : HasMutFn prog fn_arr_set
  hasArrPush : HasMutFn prog fn_arr_push
  hasArrPop : HasMutFn prog fn_arr_pop
  hasArrAppend : HasMutFn prog fn_arr_append
  hasArrExtract : HasMutFn prog fn_arr_extract
  hasArrCopySlice : HasMutFn prog fn_arr_copy_slice
  hasArrOfList : HasMutFn prog (fn_arr_of_list listInfo)
  hasArrToList : HasMutFn prog (fn_arr_to_list listInfo)

theorem RuntimeEnv.hasRcIncOf {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass) :
    HasMutFn prog (fn_rc_inc_of sc) := by
  cases sc
  · exact rt.hasRcIncS
  · exact rt.hasRcIncM
  · exact rt.hasRcIncL

theorem RuntimeEnv.hasRcDecOf {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass) :
    HasMutFn prog (fn_rc_dec_of sc ctors) := by
  cases sc
  · exact rt.hasRcDecS
  · exact rt.hasRcDecM
  · exact rt.hasRcDecL

theorem RuntimeEnv.hasEnsureUniqueOf {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass) :
    HasMutFn prog (fn_ensure_unique_of sc ctors) := by
  cases sc
  · exact rt.hasEnsureUniqueS
  · exact rt.hasEnsureUniqueM
  · exact rt.hasEnsureUniqueL

private theorem lowerOwnPlainWithCert_decomp {P : IxCC.Own.Plain.Program}
    {cert : IxCC.Fir.Shape.ShapeCert} {prog : MutProgram Nat}
    (hlow : lowerOwnPlainWithCert P cert = .ok prog) :
    ∃ entries fns,
      prog = demotePureMutFns {
        functions := entries ++ fns ++
          runtimeFunctions P.source.ctors (Cx.listIndices { F := P.source }) ++ defaultPrimFns
        enums := repEnums P.source.ctors
        tables := defaultPrimTables
        maps := defaultPrimMaps
        noMemoize := true
      } := by
  unfold lowerOwnPlainWithCert at hlow
  by_cases hdist : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [hdist, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hlow
    by_cases hnoArr : P.source.ctors.all (·.key != .arr) = true
    · simp only [hnoArr, ↓reduceIte] at hlow
      by_cases hlt : P.source.ctors.length < rcLimit
      · simp only [hlt, ↓reduceIte] at hlow
        obtain ⟨fnGroups, _, hrest⟩ := Aiur.except_bind_ok.mp hlow
        obtain ⟨entries, _, hdone⟩ := Aiur.except_bind_ok.mp hrest
        obtain rfl := Aiur.except_pure_ok.mp hdone
        exact ⟨entries, fnGroups.flatten, rfl⟩
      · simp [hlt, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [hnoArr, throw, throwThe, MonadExceptOf.throw] at hlow
  · simp [hdist, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hlow

private theorem hasMutFn_of_lowerOwnPlainWithCert {F : Type} [NatCast F] [DecidableEq F]
    {P : IxCC.Own.Plain.Program} {cert : IxCC.Fir.Shape.ShapeCert} {prog : MutProgram Nat}
    (hlow : lowerOwnPlainWithCert P cert = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ())
    (func : MutFunction Nat)
    (hmem : func ∈ runtimeFunctions P.source.ctors (Cx.listIndices { F := P.source })) :
    HasMutFn (prog.toField F) func := by
  obtain ⟨entries, fns, rfl⟩ := lowerOwnPlainWithCert_decomp hlow
  let baseProg : MutProgram Nat := {
    functions := entries ++ fns ++
      runtimeFunctions P.source.ctors (Cx.listIndices { F := P.source }) ++ defaultPrimFns
    enums := repEnums P.source.ctors
    tables := defaultPrimTables
    maps := defaultPrimMaps
    noMemoize := true
  }
  have hmemP : func ∈ baseProg.functions := by simp [baseProg, hmem]
  obtain ⟨m, hmemD⟩ := demotePureMutFns_mem_up_to_mut (prog := baseProg) hmemP
  exact ⟨m, findFunction?_toField_of_mem_typecheck htc hmemD⟩

private theorem findFunction?_extraPrim_of_lowerOwnPlainWithCert
    {F : Type} [NatCast F] [DecidableEq F]
    {P : IxCC.Own.Plain.Program} {cert : IxCC.Fir.Shape.ShapeCert} {prog : MutProgram Nat}
    (hlow : lowerOwnPlainWithCert P cert = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ())
    (func : MutFunction Nat) (hmem : func ∈ extraPrimFunctions) :
    (prog.toField F).findFunction? func.name = some (func.map Nat.cast) := by
  obtain ⟨entries, fns, rfl⟩ := lowerOwnPlainWithCert_decomp hlow
  let baseProg : MutProgram Nat := {
    functions := entries ++ fns ++
      runtimeFunctions P.source.ctors (Cx.listIndices { F := P.source }) ++ defaultPrimFns
    enums := repEnums P.source.ctors
    tables := defaultPrimTables
    maps := defaultPrimMaps
    noMemoize := true
  }
  have hmemP : func ∈ baseProg.functions := by simp [baseProg, defaultPrimFns, hmem]
  have hmemD := demotePureMutFns_preserves_pure
    (prog := baseProg) hmemP (extraPrimFunctions_allPure func hmem)
  exact findFunction?_toField_of_mem_typecheck htc hmemD

/-- Any typechecked program lowered via `lowerOwnPlainWithCert` (for ANY `ShapeCert`) satisfies
`RuntimeEnv` across all 33 runtime functions and all 52+2 pure primitives. -/
theorem RuntimeEnv.of_lowerOwnPlainWithCert {F : Type} [NatCast F] [DecidableEq F]
    {P : IxCC.Own.Plain.Program} {cert : IxCC.Fir.Shape.ShapeCert} {prog : MutProgram Nat}
    (hlow : lowerOwnPlainWithCert P cert = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ()) :
    RuntimeEnv P.source.ctors (Cx.listIndices { F := P.source }) (prog.toField F) where
  ctorsNodup := lowerOwnPlainWithCert_ctors_nodup hlow
  ctorsSmall := lowerOwnPlainWithCert_ctors_lt_rcLimit hlow
  hasPrims := lowerOwnPlainWithCert_hasPrims hlow htc
  hasGcd := findFunction?_extraPrim_of_lowerOwnPlainWithCert hlow htc fn_gcd
    (by simp [extraPrimFunctions])
  hasPow := findFunction?_extraPrim_of_lowerOwnPlainWithCert hlow htc fn_pow
    (by simp [extraPrimFunctions])
  hasRcIncS := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_rc_inc_s (by simp [runtimeFunctions])
  hasRcIncM := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_rc_inc_m (by simp [runtimeFunctions])
  hasRcIncL := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_rc_inc_l (by simp [runtimeFunctions])
  hasRcIncA := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_rc_inc_a (by simp [runtimeFunctions])
  hasRcInc := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_rc_inc (by simp [runtimeFunctions])
  hasRcDecS := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_rc_dec_s (by simp [runtimeFunctions])
  hasRcDecM := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_rc_dec_m (by simp [runtimeFunctions])
  hasRcDecL := hasMutFn_of_lowerOwnPlainWithCert hlow htc (fn_rc_dec_l P.source.ctors) (by simp [runtimeFunctions])
  hasRcDecA := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_rc_dec_a (by simp [runtimeFunctions])
  hasRcDec := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_rc_dec (by simp [runtimeFunctions])
  hasEnsureUniqueS := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_ensure_unique_s (by simp [runtimeFunctions])
  hasEnsureUniqueM := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_ensure_unique_m (by simp [runtimeFunctions])
  hasEnsureUniqueL := hasMutFn_of_lowerOwnPlainWithCert hlow htc (fn_ensure_unique_l P.source.ctors) (by simp [runtimeFunctions])
  hasEnsureUniqueA := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_ensure_unique_a (by simp [runtimeFunctions])
  hasEnsureUnique := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_ensure_unique (by simp [runtimeFunctions])
  hasArrDecRange := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_dec_range (by simp [runtimeFunctions])
  hasArrCopyMove := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_copy_move (by simp [runtimeFunctions])
  hasArrCopyInc := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_copy_inc (by simp [runtimeFunctions])
  hasListLen := hasMutFn_of_lowerOwnPlainWithCert hlow htc (fn_list_len (Cx.listIndices { F := P.source })) (by simp [runtimeFunctions])
  hasListFillInc := hasMutFn_of_lowerOwnPlainWithCert hlow htc (fn_list_fill_inc (Cx.listIndices { F := P.source })) (by simp [runtimeFunctions])
  hasArrToListLoop := hasMutFn_of_lowerOwnPlainWithCert hlow htc (fn_arr_to_list_loop (Cx.listIndices { F := P.source })) (by simp [runtimeFunctions])
  hasArrReplicate := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_replicate (by simp [runtimeFunctions])
  hasArrSize := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_size (by simp [runtimeFunctions])
  hasArrGetU32 := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_get_u32 (by simp [runtimeFunctions])
  hasArrGet := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_get (by simp [runtimeFunctions])
  hasArrSet := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_set (by simp [runtimeFunctions])
  hasArrPush := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_push (by simp [runtimeFunctions])
  hasArrPop := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_pop (by simp [runtimeFunctions])
  hasArrAppend := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_append (by simp [runtimeFunctions])
  hasArrExtract := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_extract (by simp [runtimeFunctions])
  hasArrCopySlice := hasMutFn_of_lowerOwnPlainWithCert hlow htc fn_arr_copy_slice (by simp [runtimeFunctions])
  hasArrOfList := hasMutFn_of_lowerOwnPlainWithCert hlow htc (fn_arr_of_list (Cx.listIndices { F := P.source })) (by simp [runtimeFunctions])
  hasArrToList := hasMutFn_of_lowerOwnPlainWithCert hlow htc (fn_arr_to_list (Cx.listIndices { F := P.source })) (by simp [runtimeFunctions])

/-- Any typechecked program lowered via `lowerOwnPlain` satisfies `RuntimeEnv`. -/
theorem RuntimeEnv.of_lowerOwnPlain {F : Type} [NatCast F] [DecidableEq F]
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hlow : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ()) :
    RuntimeEnv P.source.ctors (Cx.listIndices { F := P.source }) (prog.toField F) :=
  RuntimeEnv.of_lowerOwnPlainWithCert hlow htc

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
      Cx.listIndices { F := F } = some (nilIdx, consIdx) ∧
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
              have hInfo : Cx.listIndices { F := F } = some (iN, iC) := by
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
    (hli : Cx.listIndices { F := F } = some (nilIdx, consIdx)) :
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
              have hli0 : Cx.listIndices { F := F } = some (pN.1, pC.1) := by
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

/-- In-place slice element overwrite on unique live `.arr` cell `a`
(`rt_arr_set` for `rc = 1`). -/
theorem ramRel_arr_set_inPlace {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F}
    {a addr len base cap idx : Nat} {pb : PhysBody} {pvV : PhysVal} {mvV : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hClass : cellClass a = .arr)
    (hramCell : ram[addr]? = some (.construct arrCellEnumName "Live"
      [.field ((1 : Nat) : F), .field (len : F), .mutSlice valTy base cap]))
    (_hCtor : pb.ctor = IxCC.Fir.arrInfo len)
    (hLenPos : 1 ≤ len) (hLenLeCap : len ≤ cap) (hCapLt : cap < rcLimit)
    (hFieldsLen : pb.fields.length = len)
    (hBaseEnd : base + cap ≤ ram.length)
    (hElems : ∀ j (hj : j < len),
      ∃ v, ram[base + j]? = some v ∧
        EncVal ctors cellAddr cellClass (pb.fields[j]'(by omega)) v)
    (hSlots : ∀ j < cap,
      ∃ v, ram[base + j]? = some v ∧
        v.type = valTy ∧ v.wellFormed (repEnums ctors) = true)
    (hidx : idx < len)
    (hv : EncVal ctors cellAddr cellClass pvV mvV) :
    RamRel ctors (st.reuseInPlace a (physArrBody (pb.fields.set idx pvV))) cellAddr cellClass
      (ram.set (base + idx) mvV) := by
  have ha : a < st.cells.length := ramRel_addr_lt_of_some h hAddr
  have hoA := ramRel_cellOwnsSlice_of_arr h hAddr hramCell
  have hNoCell := h.sliceNoCell a base cap hoA
  have hcellGet : ∀ i addrI, cellAddr i = some addrI →
      (ram.set (base + idx) mvV)[addrI]? = ram[addrI]? := by
    intro i addrI hAddrI
    have hne : base + idx ≠ addrI := fun heq => hNoCell i addrI hAddrI ⟨by omega, by omega⟩
    rw [List.getElem?_set_ne hne]
  have howns : ∀ i b c,
      CellOwnsSlice (st.reuseInPlace a (physArrBody (pb.fields.set idx pvV))) cellAddr
        (ram.set (base + idx) mvV) i b c ↔
      CellOwnsSlice st cellAddr ram i b c := by
    intro i b c
    constructor
    · rintro ⟨rc', addr', pb', rcF, lenF, hi, hAddr', hst', hka, hrg'⟩
      simp only [PhysState.reuseInPlace, List.length_set] at hi
      rw [hcellGet i addr' hAddr'] at hrg'
      by_cases hia : i = a
      · subst hia
        rw [hAddr] at hAddr'; cases hAddr'
        rw [hramCell, Option.some.injEq] at hrg'
        simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hrg'
        obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hrg'
        exact hoA
      · simp only [PhysState.reuseInPlace, List.getElem?_set_ne (Ne.symm hia)] at hst'
        exact ⟨rc', addr', pb', rcF, lenF, hi, hAddr', hst', hka, hrg'⟩
    · rintro ⟨rc', addr', pb', rcF, lenF, hi, hAddr', hst', hka, hrg⟩
      by_cases hia : i = a
      · subst hia
        rw [hAddr] at hAddr'; cases hAddr'
        rw [hramCell, Option.some.injEq] at hrg
        refine ⟨1, addr, physArrBody (pb.fields.set idx pvV), rcF, lenF,
          by simpa [PhysState.reuseInPlace] using hi, hAddr,
          by simp [PhysState.reuseInPlace, List.getElem?_set_self ha],
          by simp [physArrBody, IxCC.Fir.arrInfo],
          (hcellGet i addr hAddr).trans (by rw [hramCell, hrg])⟩
      · exact ⟨rc', addr', pb', rcF, lenF, by simpa [PhysState.reuseInPlace] using hi, hAddr',
          by simp [PhysState.reuseInPlace, List.getElem?_set_ne (Ne.symm hia), hst'],
          hka, (hcellGet i addr' hAddr').trans hrg⟩
  refine
    { addrMapped := by simpa [PhysState.reuseInPlace] using h.addrMapped
      addrNone := by simpa [PhysState.reuseInPlace] using h.addrNone
      addrInj := h.addrInj
      cellEnc := ?_
      sliceNoCell := fun i b c ho => h.sliceNoCell i b c ((howns i b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  intro i hi addrI hAddrI
  have hi' : i < st.cells.length := by simpa [PhysState.reuseInPlace] using hi
  by_cases hia : i = a
  · subst hia
    rw [hAddr] at hAddrI; cases hAddrI
    refine ⟨.construct arrCellEnumName "Live"
      [.field ((1 : Nat) : F), .field (len : F), .mutSlice valTy base cap],
      (hcellGet i addr hAddr).trans hramCell, ?_⟩
    simp only [PhysState.reuseInPlace, List.getElem_set_self, hClass]
    refine .liveArr (Nat.le_refl 1) (by unfold rcLimit; omega)
      (by simp [physArrBody, hFieldsLen]) hLenPos hLenLeCap hCapLt
      (by simp [physArrBody, hFieldsLen]) (by simpa using hBaseEnd) ?_ ?_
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
  · obtain ⟨mv, hmv, henc⟩ := h.cellEnc i hi' addrI hAddrI
    refine ⟨mv, (hcellGet i addrI hAddrI).trans hmv, ?_⟩
    simp only [PhysState.reuseInPlace, List.getElem_set_ne (Ne.symm hia)]
    refine encCell_mono (.refl _ _) henc ?_
    intro rcF lenF b' c' hEq
    subst hEq
    have hoI := ramRel_cellOwnsSlice_of_arr h hAddrI hmv
    obtain ⟨hEnd', _⟩ := ramRel_cellOwnsSlice_bounds h hoI
    have hdisj := h.sliceDisj a base cap i b' c' hoA hoI (Ne.symm hia)
    refine ⟨by simpa using hEnd', fun j hj => ?_⟩
    rw [List.getElem?_set_ne (by omega)]

/-- In-place `push` (when `len < cap`) or `pop` (when `len ≥ 2`) on unique live `.arr` cell `a`:
updates one slot `base + slotIdx` inside `a`'s existing slice AND updates `ram[addr]` (where
`cellAddr a = some addr`) to the new length `len'` (`1 ≤ len' ≤ cap`). -/
theorem ramRel_arr_inplace_same_slice {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F}
    {a addr len len' base cap slotIdx : Nat} {newFields : List PhysVal}
    {slotVal : MutSourceValue F}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hClass : cellClass a = .arr)
    (hramCell : ram[addr]? = some (.construct arrCellEnumName "Live"
      [.field ((1 : Nat) : F), .field (len : F), .mutSlice valTy base cap]))
    (hCapLt : cap < rcLimit)
    (hBaseEnd : base + cap ≤ ram.length)
    (hSlots : ∀ j < cap,
      ∃ v, ram[base + j]? = some v ∧
        v.type = valTy ∧ v.wellFormed (repEnums ctors) = true)
    (hslotIdx : slotIdx < cap)
    (hslotTy : slotVal.type = valTy)
    (hslotWf : slotVal.wellFormed (repEnums ctors) = true)
    (hLen'Pos : 1 ≤ len') (hLen'LeCap : len' ≤ cap)
    (hNewLen : newFields.length = len')
    (hNewElems : ∀ j (hj : j < len'),
      ∃ v, (ram.set (base + slotIdx) slotVal)[base + j]? = some v ∧
        EncVal ctors cellAddr cellClass (newFields[j]'(by omega)) v) :
    RamRel ctors (st.reuseInPlace a (physArrBody newFields)) cellAddr cellClass
      ((ram.set (base + slotIdx) slotVal).set addr
        (.construct arrCellEnumName "Live"
          [.field ((1 : Nat) : F), .field (len' : F), .mutSlice valTy base cap])) := by
  have ha : a < st.cells.length := ramRel_addr_lt_of_some h hAddr
  have haddrLt : addr < ram.length := ramRel_addr_lt_ram h hAddr
  have hoA := ramRel_cellOwnsSlice_of_arr h hAddr hramCell
  have hNoCell := h.sliceNoCell a base cap hoA
  let ram1 := ram.set (base + slotIdx) slotVal
  let cvNew : MutSourceValue F := .construct arrCellEnumName "Live"
    [.field ((1 : Nat) : F), .field (len' : F), .mutSlice valTy base cap]
  let ram2 := ram1.set addr cvNew
  have hcellGetNe : ∀ i addrI, cellAddr i = some addrI → i ≠ a → ram2[addrI]? = ram[addrI]? := by
    intro i addrI hAddrI hne
    have haddrNe : addr ≠ addrI := fun heq => hne (h.addrInj a i addr hAddr (heq ▸ hAddrI)).symm
    have hslotNe : base + slotIdx ≠ addrI := fun heq => hNoCell i addrI hAddrI ⟨by omega, by omega⟩
    dsimp only [ram2, ram1]
    rw [List.getElem?_set_ne haddrNe, List.getElem?_set_ne hslotNe]
  have howns : ∀ i b c,
      CellOwnsSlice (st.reuseInPlace a (physArrBody newFields)) cellAddr ram2 i b c ↔
      CellOwnsSlice st cellAddr ram i b c := by
    intro i b c
    constructor
    · rintro ⟨rc', addr', pb', rcF, lenF, hi, hAddr', hst', hka, hrg'⟩
      simp only [PhysState.reuseInPlace, List.length_set] at hi
      by_cases hia : i = a
      · subst hia
        rw [hAddr] at hAddr'; cases hAddr'
        dsimp only [ram2] at hrg'
        rw [List.getElem?_set_self (by simpa [ram1] using haddrLt), Option.some.injEq] at hrg'
        simp only [cvNew, MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hrg'
        obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hrg'
        exact hoA
      · rw [hcellGetNe i addr' hAddr' hia] at hrg'
        simp only [PhysState.reuseInPlace, List.getElem?_set_ne (Ne.symm hia)] at hst'
        exact ⟨rc', addr', pb', rcF, lenF, hi, hAddr', hst', hka, hrg'⟩
    · rintro ⟨rc', addr', pb', rcF, lenF, hi, hAddr', hst', hka, hrg⟩
      by_cases hia : i = a
      · subst hia
        rw [hAddr] at hAddr'; cases hAddr'
        rw [hramCell, Option.some.injEq] at hrg
        simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hrg
        obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hrg
        exact ⟨1, addr, physArrBody newFields, ((1 : Nat) : F), (len' : F),
          by simpa [PhysState.reuseInPlace] using hi, hAddr,
          by simp [PhysState.reuseInPlace, List.getElem?_set_self ha],
          by simp [physArrBody, IxCC.Fir.arrInfo],
          List.getElem?_set_self (by simpa [ram1] using haddrLt)⟩
      · exact ⟨rc', addr', pb', rcF, lenF, by simpa [PhysState.reuseInPlace] using hi, hAddr',
          by simp [PhysState.reuseInPlace, List.getElem?_set_ne (Ne.symm hia), hst'],
          hka, (hcellGetNe i addr' hAddr' hia).trans hrg⟩
  refine
    { addrMapped := by simpa [PhysState.reuseInPlace, ram2, ram1] using h.addrMapped
      addrNone := by simpa [PhysState.reuseInPlace] using h.addrNone
      addrInj := h.addrInj
      cellEnc := ?_
      sliceNoCell := fun i b c ho => h.sliceNoCell i b c ((howns i b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  intro i hi addrI hAddrI
  have hi' : i < st.cells.length := by simpa [PhysState.reuseInPlace] using hi
  by_cases hia : i = a
  · subst hia
    rw [hAddr] at hAddrI; cases hAddrI
    refine ⟨cvNew, List.getElem?_set_self (by simpa [ram1] using haddrLt), ?_⟩
    simp only [PhysState.reuseInPlace, List.getElem_set_self, hClass]
    refine .liveArr (Nat.le_refl 1) (by unfold rcLimit; omega)
      (by simp [physArrBody, hNewLen]) hLen'Pos hLen'LeCap hCapLt
      (by simp [physArrBody, hNewLen]) (by simpa [ram2, ram1] using hBaseEnd) ?_ ?_
    · intro j hj
      obtain ⟨v, hv, hencJ⟩ := hNewElems j hj
      have hne : addr ≠ base + j := fun heq => hNoCell i addr hAddr ⟨by omega, by omega⟩
      exact ⟨v, by rw [List.getElem?_set_ne hne]; exact hv, hencJ⟩
    · intro j hj
      have hne : addr ≠ base + j := fun heq => hNoCell i addr hAddr ⟨by omega, by omega⟩
      rw [List.getElem?_set_ne hne]
      by_cases hjs : j = slotIdx
      · subst hjs
        exact ⟨slotVal, List.getElem?_set_self (by omega), hslotTy, hslotWf⟩
      · obtain ⟨v, hv, hty, hwf⟩ := hSlots j hj
        exact ⟨v, by rw [List.getElem?_set_ne (by omega)]; exact hv, hty, hwf⟩
  · obtain ⟨mv, hmv, henc⟩ := h.cellEnc i hi' addrI hAddrI
    refine ⟨mv, (hcellGetNe i addrI hAddrI hia).trans hmv, ?_⟩
    simp only [PhysState.reuseInPlace, List.getElem_set_ne (Ne.symm hia)]
    refine encCell_mono (.refl _ _) henc ?_
    intro rcF lenF b' c' hEq
    subst hEq
    have hoI := ramRel_cellOwnsSlice_of_arr h hAddrI hmv
    obtain ⟨hEnd', _⟩ := ramRel_cellOwnsSlice_bounds h hoI
    have hdisj := h.sliceDisj a base cap i b' c' hoA hoI (Ne.symm hia)
    have hnoA := h.sliceNoCell i b' c' hoI a addr hAddr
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
    {ctors : List IxCC.Lam.CtorInfo} {cellAddr : Nat → Option Nat}
    {cellClass : Nat → HeapModel.SizeClass}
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

theorem evalExpr_call8_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {name : String} {e1 e2 e3 e4 e5 e6 e7 e8 : MutExpr F}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.call name [e1, e2, e3, e4, e5, e6, e7, e8]) s res s') :
    ∃ v1 v2 v3 v4 v5 v6 v7 v8 mid1 mid2 mid3 mid4 mid5 mid6 mid7 mid8,
      EvalExpr prog locals e1 s v1 mid1 ∧
      EvalExpr prog locals e2 mid1 v2 mid2 ∧
      EvalExpr prog locals e3 mid2 v3 mid3 ∧
      EvalExpr prog locals e4 mid3 v4 mid4 ∧
      EvalExpr prog locals e5 mid4 v5 mid5 ∧
      EvalExpr prog locals e6 mid5 v6 mid6 ∧
      EvalExpr prog locals e7 mid6 v7 mid7 ∧
      EvalExpr prog locals e8 mid7 v8 mid8 ∧
      EvalFn prog name [v1, v2, v3, v4, v5, v6, v7, v8] mid8 res s' := by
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
            | cons he5 h5 =>
              cases h5 with
              | cons he6 h6 =>
                cases h6 with
                | cons he7 h7 =>
                  cases h7 with
                  | cons he8 hnil =>
                    cases hnil
                    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                      he1, he2, he3, he4, he5, he6, he7, he8, hcallee⟩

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

theorem evalFn_hasMutFn_inv {prog : MutProgram F} {func : MutFunction Nat}
    (hfn : HasMutFn prog func)
    {args : List (MutSourceValue F)} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog func.name args s res s') :
    EvalExpr prog ((func.params.map Prod.fst).zip args) (func.body.map Nat.cast) s res s' := by
  obtain ⟨m, hm⟩ := hfn
  exact evalFn_fn_inv hm hev

theorem prepareCall_hasMutFn_inv {prog : MutProgram F} {func : MutFunction Nat}
    (hfn : HasMutFn prog func) {args : List (MutSourceValue F)}
    {locals : MutEnvironment F Nat} {body : MutExpr F}
    (hprep : prepareCall prog func.name args = .ok (locals, body)) :
    locals = (func.params.map Prod.fst).zip args ∧ body = func.body.map Nat.cast := by
  obtain ⟨m, hm⟩ := hfn
  rcases prepareCall_spec hprep with fnCase | mapCase
  · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
    rw [hm] at hfn'; cases hfn'; exact ⟨rfl, rfl⟩
  · obtain ⟨_, hnone, _, _, _⟩ := mapCase
    rw [hm] at hnone; cases hnone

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

theorem trapUnitE_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {msg : String} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((trapUnitE msg).map (Nat.cast : Nat → F)) s res s' :=
  evalExpr_seq_trapAssert_impossible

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

theorem trapArrValE_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {msg : String} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((trapArrValE msg).map (Nat.cast : Nat → F)) s res s' :=
  evalExpr_seq_trapAssert_impossible

theorem trapPtrOfE_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {sc : SizeClass} {msg : String} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((trapPtrOfE sc msg).map (Nat.cast : Nat → F)) s res s' :=
  evalExpr_seq_trapAssert_impossible

theorem trapForRep_impossible {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {r : MutRep} {msg : String} {s s' : MutStore F} {res : MutSourceValue F} :
    ¬ EvalExpr prog locals ((trapForRep r msg).map (Nat.cast : Nat → F)) s res s' := by
  cases r <;> exact evalExpr_seq_trapAssert_impossible

/-! ### `selectArm` Helpers for Arity-Bucketed Body-Field Dispatch (`decBodyFieldsOfExpr` / `incBodyFieldsOfExpr`) -/

private theorem selectArm_decArityArms_large
    (ks : List Nat) {k : Nat} (hk : k ∈ ks)
    {idxF : F} {fieldVals : List (MutSourceValue F)} (hlen : fieldVals.length = k) :
    selectArm (.construct objBodyLEnumName (arityCtorName k) (.field idxF :: fieldVals))
      ((ks.map (decArityArm .large)).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames k).zip fieldVals,
      (seqExprs ((fieldPatNames k).map fun nm =>
        .call rtRcDecName [varE nm]) unitE).map (Nat.cast : Nat → F)) := by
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

/-- Match arms for `decBodyFieldsOfExpr sc ctors` (non-array constructor bodies only). -/
def decBodyArmsOf (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo) :
    List (MutPattern Nat × MutExpr Nat) :=
  match sc with
  | .small =>
    [(pBodyShellOf .small, unitE),
     decArityArm .small 1,
     decArityArm .small 2]
  | .medium =>
    [(pBodyShellOf .medium, unitE),
     decArityArm .medium 3,
     decArityArm .medium 4,
     decArityArm .medium 5]
  | .large =>
    (pBodyShellOf .large, unitE) :: (largeArities ctors).map (decArityArm .large)

/-- Match arms for `incBodyFieldsOfExpr sc ctors` (non-array constructor bodies only). -/
def incBodyArmsOf (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo) :
    List (MutPattern Nat × MutExpr Nat) :=
  match sc with
  | .small =>
    [(pBodyShellOf .small, unitE),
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
    (bodyVar : String) :
    decBodyFieldsOfExpr sc ctors bodyVar =
      .matchValue (varE bodyVar) (decBodyArmsOf sc ctors) := by
  cases sc <;> rfl

theorem incBodyFieldsOfExpr_eq (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo)
    (bodyVar : String) :
    incBodyFieldsOfExpr sc ctors bodyVar =
      .matchValue (varE bodyVar) (incBodyArmsOf sc ctors) := by
  cases sc <;> rfl

/-- `selectArm` for `decBodyFieldsOfExpr` on `ObjBody<sc>::Shell`. -/
theorem selectArm_decBodyFieldsOf_shell (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo) :
    selectArm (.construct (objBodyEnumNameOf sc) "Shell" [] : MutSourceValue F)
      ((decBodyArmsOf sc ctors).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([], unitE.map (Nat.cast : Nat → F)) := by
  cases sc <;> simp [decBodyArmsOf, selectArm, pBodyShellOf, objBodyEnumNameOf, MutPattern.map,
    MutPattern.bindings, MutPattern.bindingsList]

/-- `selectArm` for `decBodyFieldsOfExpr` on an arity-bucketed constructor `ObjBody<sc>::A<k>`. -/
theorem selectArm_decBodyFieldsOf_ctor (sc : SizeClass) (ctors : List IxCC.Lam.CtorInfo)
    {info : IxCC.Lam.CtorInfo} {idxF : F} {fieldVals : List (MutSourceValue F)}
    (hmem : info ∈ ctors) (hpos : info.arity > 0)
    (hClass : sizeClassOfArity info.arity = sc)
    (hlen : fieldVals.length = info.arity) :
    selectArm (.construct (objBodyEnumNameOf sc) (arityCtorName info.arity) (.field idxF :: fieldVals))
      ((decBodyArmsOf sc ctors).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames info.arity).zip fieldVals,
      (seqExprs ((fieldPatNames info.arity).map fun nm =>
        .call rtRcDecName [varE nm]) unitE).map (Nat.cast : Nat → F)) := by
  cases sc with
  | small =>
    have hle2 : info.arity ≤ 2 := (sizeClassOfArity_eq_small_iff info.arity).mp hClass
    clear hClass
    have hk : info.arity = 1 ∨ info.arity = 2 := by omega
    rcases hk with h1 | h2
    · rw [h1] at hlen ⊢
      have hneS : "Shell" ≠ "A1" := by decide
      simp only [decBodyArmsOf, arityCtorName_one, List.map_cons, selectArm,
        pBodyShellOf, decArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 1) (by simp [hlen])]
      simp
    · rw [h2] at hlen ⊢
      have hneS : "Shell" ≠ "A2" := by decide
      have hne1 : "A1" ≠ "A2" := by decide
      simp only [decBodyArmsOf, arityCtorName_two, arityCtorName_one, List.map_cons, selectArm,
        pBodyShellOf, decArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, hne1, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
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
    exact selectArm_decArityArms_large (largeArities ctors) hmemLar hlen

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
      have hneS : "Shell" ≠ "A1" := by decide
      simp only [incBodyArmsOf, arityCtorName_one, List.map_cons, selectArm,
        pBodyShellOf, incArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
      rw [bindingsList_map_bind (names := fieldPatNames 1) (by simp [hlen])]
      simp
    · rw [h2] at hlen ⊢
      have hneS : "Shell" ≠ "A2" := by decide
      have hne1 : "A1" ≠ "A2" := by decide
      simp only [incBodyArmsOf, arityCtorName_two, arityCtorName_one, List.map_cons, selectArm,
        pBodyShellOf, incArityArm, pBodyArity, fieldPats, objBodyEnumNameOf,
        MutPattern.map, map_mutPattern_bind, MutPattern.bindings, MutPattern.bindingsList,
        hneS, hne1, and_false, and_self, ↓reduceIte, bind, Option.bind, pure]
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

/-- Lift any `EvalExpr` derivation to `EvalExprWith` with trivial call invariant `True`. -/
theorem EvalExpr.toEvalExprWith_true {program : MutProgram F}
    {locals : MutEnvironment F Nat} {expr : MutExpr F}
    {before after : MutStore F} {result : MutSourceValue F}
    (h : EvalExpr program locals expr before result after) :
    EvalExprWith program (fun _ _ _ _ _ => True) locals expr before result after := by
  induction h using EvalExpr.rec
    (motive_2 := fun l es b vs a _ =>
      EvalArgsWith program (fun _ _ _ _ _ => True) l es b vs a)
    (motive_3 := fun _ _ _ _ _ _ => True) with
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
  | call _ hc aIH _ => exact .call aIH hc trivial
  | matchValue _ hs _ vIH bIH => exact .matchValue vIH hs bIH
  | nil => exact .nil
  | cons _ _ hIH tIH => exact .cons hIH tIH
  | intro _ _ _ => trivial

/-! ### Fail-Closed Backward Soundness of `coerceRep` (All 81 `MutRep × MutRep` Pairs) -/

private theorem evalExprWith_seq_trapForRep_inv
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {locals : MutEnvironment F Nat} {src dst : MutRep} {e : MutExpr Nat} {msg : String}
    {s s' : MutStore F} {mv' : MutSourceValue F}
    (hev : EvalExprWith prog P locals ((seqE e (trapForRep dst msg)).map Nat.cast) s mv' s') :
    ∃ mv mid,
      EvalExprWith prog P locals (e.map Nat.cast) s mv mid ∧
      ∀ cellAddr cellClass pv,
        EncRepVal ctors cellAddr cellClass src pv mv →
        s' = mid ∧ EncRepVal ctors cellAddr cellClass dst pv mv' := by
  simp only [seqE, MutExpr.map, MutPattern.map] at hev
  cases hev with
  | letValue hv _ htrap =>
    exact False.elim (trapForRep_impossible htrap.toEvalExpr)

/-- Fail-closed backward soundness of `coerceRep src dst e` in `EvalExprWith`:
for ANY `src dst : MutRep` (without trusting `ShapeCert`), evaluating `coerceRep src dst e`
evaluates `e` once to `mv` at store `mid`, and for every `EncRepVal ... src pv mv`, the coercion
leaves the store unchanged (`s' = mid`) and enforces `EncRepVal ... dst pv mv'`. -/
theorem evalExprWith_coerceRep_backward
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat} {src dst : MutRep} {e : MutExpr Nat}
    {s s' : MutStore F} {mv' : MutSourceValue F}
    (hev : EvalExprWith prog P locals ((coerceRep src dst e).map Nat.cast) s mv' s') :
    ∃ mv mid,
      EvalExprWith prog P locals (e.map Nat.cast) s mv mid ∧
      ∀ cellAddr cellClass pv,
        EncRepVal ctors cellAddr cellClass src pv mv →
        s' = mid ∧ EncRepVal ctors cellAddr cellClass dst pv mv' := by
  by_cases hEq : src = dst
  · subst hEq
    simp only [coerceRep, beq_self_eq_true, ↓reduceIte] at hev
    exact ⟨mv', s', hev, fun _ _ _ h => ⟨rfl, h⟩⟩
  · have hbeq : (src == dst) = false := beq_false_of_ne hEq
    unfold coerceRep at hev
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hev
    cases src with
    | irr =>
      cases dst with
      | val =>
        simp only [seqE, valEE, MutExpr.map, MutPattern.map] at hev
        cases hev with
        | letValue hv hpat hbody =>
          obtain ⟨rfl, hst⟩ := evalExpr_construct0_inv hbody.toEvalExpr
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc
          exact ⟨hst, .val .erased⟩
      | irr => exact absurd rfl hEq
      | u8 | u16 | u32 | u64 | «enum» | ptr _ | arr =>
        exact evalExprWith_seq_trapForRep_inv hev
    | u8 =>
      cases dst with
      | u8 => exact absurd rfl hEq
      | u16 =>
        refine ⟨mv', s', hev, fun _ _ _ hEnc => ?_⟩
        cases hEnc with | u8 hn => exact ⟨rfl, .u16 (by omega)⟩
      | u32 =>
        refine ⟨mv', s', hev, fun _ _ _ hEnc => ?_⟩
        cases hEnc with | u8 hn => exact ⟨rfl, .u32 (by omega)⟩
      | u64 =>
        simp only [litE, MutExpr.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | tuple hargs =>
          cases hargs with
          | cons he htail =>
            cases htail with
            | cons h0 hnil =>
              cases hnil
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv h0.toEvalExpr
              refine ⟨_, _, he, fun _ _ _ hEnc => ?_⟩
              cases hEnc with
              | u8 hn =>
                exact ⟨hst, .u64 (PrimSpec.U64Val.of_lt_limb (by omega))⟩
      | val =>
        simp only [valNE, litE, MutExpr.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | construct hargs =>
          cases hargs with
          | cons he htail =>
            cases htail with
            | cons h0 hnil =>
              cases hnil
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv h0.toEvalExpr
              refine ⟨_, _, he, fun _ _ _ hEnc => ?_⟩
              cases hEnc with
              | u8 hn =>
                exact ⟨hst, .val (.nat (PrimSpec.U64Val.of_lt_limb (by omega)))⟩
      | irr | «enum» | ptr _ | arr =>
        exact evalExprWith_seq_trapForRep_inv hev
    | u16 =>
      cases dst with
      | u16 => exact absurd rfl hEq
      | u8 =>
        simp only [letE, seqE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | letValue hv hpat hrest =>
          simp only [MutPattern.bindings, Option.some.injEq] at hpat
          subst hpat
          obtain ⟨_, mid1, hcall, hret⟩ := evalExpr_seq_inv hrest.toEvalExpr
          obtain ⟨v1, _, hv1, hfn⟩ := evalExpr_call1_inv hcall
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
          obtain ⟨hmid1, _, m, hmLt, hmEq⟩ := PrimSpec.u8_range_sound rt.hasPrims hfn
          subst hmid1
          obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | u16 hn =>
            simp only [MutValue.field.injEq] at hmEq
            have hnm : _ = m := smallCast_limb_inj sc (by unfold limbLimit; omega)
              (by unfold limbLimit; omega) hmEq
            subst hnm
            exact ⟨hst, .u8 hmLt⟩
      | u32 =>
        refine ⟨mv', s', hev, fun _ _ _ hEnc => ?_⟩
        cases hEnc with | u16 hn => exact ⟨rfl, .u32 (by omega)⟩
      | u64 =>
        simp only [litE, MutExpr.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | tuple hargs =>
          cases hargs with
          | cons he htail =>
            cases htail with
            | cons h0 hnil =>
              cases hnil
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv h0.toEvalExpr
              refine ⟨_, _, he, fun _ _ _ hEnc => ?_⟩
              cases hEnc with
              | u16 hn =>
                exact ⟨hst, .u64 (PrimSpec.U64Val.of_lt_limb (by omega))⟩
      | val =>
        simp only [valNE, litE, MutExpr.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | construct hargs =>
          cases hargs with
          | cons he htail =>
            cases htail with
            | cons h0 hnil =>
              cases hnil
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv h0.toEvalExpr
              refine ⟨_, _, he, fun _ _ _ hEnc => ?_⟩
              cases hEnc with
              | u16 hn =>
                exact ⟨hst, .val (.nat (PrimSpec.U64Val.of_lt_limb (by omega)))⟩
      | irr | «enum» | ptr _ | arr =>
        exact evalExprWith_seq_trapForRep_inv hev
    | u32 =>
      cases dst with
      | u32 => exact absurd rfl hEq
      | u8 =>
        simp only [letE, seqE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | letValue hv hpat hrest =>
          simp only [MutPattern.bindings, Option.some.injEq] at hpat
          subst hpat
          obtain ⟨_, mid1, hcall, hret⟩ := evalExpr_seq_inv hrest.toEvalExpr
          obtain ⟨v1, _, hv1, hfn⟩ := evalExpr_call1_inv hcall
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
          obtain ⟨hmid1, _, m, hmLt, hmEq⟩ := PrimSpec.u8_range_sound rt.hasPrims hfn
          subst hmid1
          obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | u32 hn =>
            simp only [MutValue.field.injEq] at hmEq
            have hnm : _ = m := smallCast_limb_inj sc hn (by unfold limbLimit; omega) hmEq
            subst hnm
            exact ⟨hst, .u8 hmLt⟩
      | u16 =>
        simp only [letE, seqE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | letValue hv hpat hrest =>
          simp only [MutPattern.bindings, Option.some.injEq] at hpat
          subst hpat
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | u32 hn =>
            obtain ⟨_, mid1, hcall, hret⟩ := evalExpr_seq_inv hrest.toEvalExpr
            obtain ⟨v1, _, hv1, hfn⟩ := evalExpr_call1_inv hcall
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
            rcases mid1 with ⟨h1, r1⟩
            rename_i mid0
            rcases mid0 with ⟨h0, r0⟩
            obtain ⟨hh1, hr1, _, m, hmLt, hmEq⟩ := PrimSpec.range16_sound rt.hasPrims hfn
            subst hh1 hr1
            obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
            have hnm : _ = m := smallCast_limb_inj sc hn (by unfold limbLimit; omega) hmEq
            subst hnm
            exact ⟨hst, .u16 hmLt⟩
      | u64 =>
        simp only [litE, MutExpr.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | tuple hargs =>
          cases hargs with
          | cons he htail =>
            cases htail with
            | cons h0 hnil =>
              cases hnil
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv h0.toEvalExpr
              refine ⟨_, _, he, fun _ _ _ hEnc => ?_⟩
              cases hEnc with
              | u32 hn =>
                exact ⟨hst, .u64 (PrimSpec.U64Val.of_lt_limb hn)⟩
      | val =>
        simp only [valNE, litE, MutExpr.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | construct hargs =>
          cases hargs with
          | cons he htail =>
            cases htail with
            | cons h0 hnil =>
              cases hnil
              obtain ⟨rfl, hst⟩ := evalExpr_literal_inv h0.toEvalExpr
              refine ⟨_, _, he, fun _ _ _ hEnc => ?_⟩
              cases hEnc with
              | u32 hn =>
                exact ⟨hst, .val (.nat (PrimSpec.U64Val.of_lt_limb hn))⟩
      | irr | «enum» | ptr _ | arr =>
        exact evalExprWith_seq_trapForRep_inv hev
    | u64 =>
      cases dst with
      | u64 => exact absurd rfl hEq
      | u8 =>
        simp only [seqE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | letValue hv hpat hrest =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | @u64 n lo hi hU64 =>
            simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
              List.cons_append, List.nil_append, Option.some.injEq] at hpat
            subst hpat
            obtain ⟨_, mid1, hcall, hret⟩ := evalExpr_seq_inv hrest.toEvalExpr
            obtain ⟨_, _, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
            rcases mid1 with ⟨h1, r1⟩
            rename_i mid0
            rcases mid0 with ⟨h0, r0⟩
            obtain ⟨hh1, hr1, _, hn8⟩ := PrimSpec.p_check_w8_sound rt.hasPrims sc hU64 hfn
            subst hh1 hr1
            obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
            have hlo : lo = (n : F) := by rw [hU64.2.1, Nat.mod_eq_of_lt (by omega)]
            rw [hlo]
            exact ⟨hst, .u8 hn8⟩
      | u16 =>
        simp only [seqE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | letValue hv hpat hrest =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | @u64 n lo hi hU64 =>
            simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
              List.cons_append, List.nil_append, Option.some.injEq] at hpat
            subst hpat
            obtain ⟨_, mid1, hcall, hret⟩ := evalExpr_seq_inv hrest.toEvalExpr
            obtain ⟨_, _, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
            rcases mid1 with ⟨h1, r1⟩
            rename_i mid0
            rcases mid0 with ⟨h0, r0⟩
            obtain ⟨hh1, hr1, _, hn16⟩ := PrimSpec.p_check_w16_sound rt.hasPrims sc hU64 hfn
            subst hh1 hr1
            obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
            have hlo : lo = (n : F) := by rw [hU64.2.1, Nat.mod_eq_of_lt (by omega)]
            rw [hlo]
            exact ⟨hst, .u16 hn16⟩
      | u32 =>
        simp only [seqE, varE, litE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | letValue hv hpat hrest =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | @u64 n lo hi hU64 =>
            simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
              List.cons_append, List.nil_append, Option.some.injEq] at hpat
            subst hpat
            obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hrest.toEvalExpr
            obtain ⟨x, y, _, hx, hy, hxy, _⟩ := evalExpr_assertEq_inv hass
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hy
            simp only [MutValue.field.injEq] at hxy
            have hhi0 : n / 2 ^ 32 = 0 :=
              smallCast_limb_inj sc hU64.hi_lt (by unfold limbLimit; omega) (hU64.2.2.symm.trans hxy)
            have hn32 : n < 2 ^ 32 := by omega
            have hlo : lo = (n : F) := by rw [hU64.2.1, Nat.mod_eq_of_lt hn32]
            obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
            rw [hlo]
            exact ⟨hst, .u32 hn32⟩
      | val =>
        simp only [valNE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | letValue hv hpat hrest =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | @u64 n lo hi hU64 =>
            simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
              List.cons_append, List.nil_append, Option.some.injEq] at hpat
            subst hpat
            obtain ⟨v1, v2, _, hv1, hv2, rfl⟩ := evalExpr_construct2_inv hrest.toEvalExpr
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
            obtain ⟨rfl, hst⟩ := evalExpr_var_eq hv2 rfl
            exact ⟨hst, .val (.nat hU64)⟩
      | irr | «enum» | ptr _ | arr =>
        exact evalExprWith_seq_trapForRep_inv hev
    | «enum» =>
      cases dst with
      | «enum» => exact absurd rfl hEq
      | val =>
        simp only [valC0E, MutExpr.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | construct hargs =>
          cases hargs with
          | cons he hnil =>
            cases hnil
            refine ⟨_, _, he, fun _ _ _ hEnc => ?_⟩
            cases hEnc with
            | «enum» hNe hE hA hFl => exact ⟨rfl, .val (.ctor0 hNe hE hA hFl)⟩
      | irr | u8 | u16 | u32 | u64 | ptr _ | arr =>
        exact evalExprWith_seq_trapForRep_inv hev
    | ptr scSrc =>
      cases dst with
      | val =>
        simp only [valPtrOfE, MutExpr.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | construct hargs =>
          cases hargs with
          | cons he hnil =>
            cases hnil
            refine ⟨_, _, he, fun _ _ _ hEnc => ?_⟩
            cases hEnc with
            | ptr hAddr hClass => exact ⟨rfl, .val (.ptr hAddr hClass)⟩
      | irr | u8 | u16 | u32 | u64 | «enum» | ptr _ | arr =>
        exact evalExprWith_seq_trapForRep_inv hev
    | arr =>
      cases dst with
      | arr => exact absurd rfl hEq
      | val =>
        simp only [pArrVal0, pArrValSome, valArr0E, valPAE, varE, MutExpr.map, MutPattern.map,
          List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hv hsel hbr =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | arr hArr =>
            cases hArr with
            | arr0 =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨rfl, hst⟩ := evalExpr_construct0_inv hbr.toEvalExpr
              exact ⟨hst, .val .arr0⟩
            | some hAddr hClass =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                bind, Option.bind, pure, List.append_nil] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hbr.toEvalExpr
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hvP rfl
              exact ⟨hst, .val (.ptrArr hAddr hClass)⟩
      | irr | u8 | u16 | u32 | u64 | «enum» | ptr _ =>
        exact evalExprWith_seq_trapForRep_inv hev
    | val =>
      cases dst with
      | val => exact absurd rfl hEq
      | irr =>
        simp only [pValE, unitE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hv hsel hbr =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | val hVal =>
            cases hVal with
            | erased =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨rfl, hst⟩ := evalExpr_tuple_nil_inv hbr.toEvalExpr
              exact ⟨hst, .irr⟩
            | nat _ | ctor0 _ _ _ _ | arr0 | ptrArr _ _ =>
              simp only [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapUnitE_impossible hbr.toEvalExpr)
            | @ptr _ _ scP _ _ =>
              have hne : "E" ≠ valPtrCtorOf scP := (valPtrCtorOf_ne_E scP).symm
              simp only [selectArm, MutPattern.bindings, hne, and_false, ↓reduceIte] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapUnitE_impossible hbr.toEvalExpr)
      | u8 =>
        simp only [pValN, seqE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hv hsel hbr =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | val hVal =>
            cases hVal with
            | @nat n lo hi hU64 =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                Option.bind, pure, List.cons_append, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨_, mid1, hcall, hret⟩ := evalExpr_seq_inv hbr.toEvalExpr
              obtain ⟨_, _, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
              rcases mid1 with ⟨h1, r1⟩
              rename_i mid0
              rcases mid0 with ⟨h0, r0⟩
              obtain ⟨hh1, hr1, _, hn8⟩ := PrimSpec.p_check_w8_sound rt.hasPrims sc hU64 hfn
              subst hh1 hr1
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
              have hlo : lo = (n : F) := by rw [hU64.2.1, Nat.mod_eq_of_lt (by omega)]
              rw [hlo]
              exact ⟨hst, .u8 hn8⟩
            | erased | ctor0 _ _ _ _ | arr0 | ptrArr _ _ =>
              simp only [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapFieldE_impossible hbr.toEvalExpr)
            | @ptr _ _ scP _ _ =>
              have hne : "N" ≠ valPtrCtorOf scP := (valPtrCtorOf_ne_N scP).symm
              simp only [selectArm, MutPattern.bindings, hne, and_false, ↓reduceIte] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapFieldE_impossible hbr.toEvalExpr)
      | u16 =>
        simp only [pValN, seqE, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hv hsel hbr =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | val hVal =>
            cases hVal with
            | @nat n lo hi hU64 =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                Option.bind, pure, List.cons_append, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨_, mid1, hcall, hret⟩ := evalExpr_seq_inv hbr.toEvalExpr
              obtain ⟨_, _, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
              rcases mid1 with ⟨h1, r1⟩
              rename_i mid0
              rcases mid0 with ⟨h0, r0⟩
              obtain ⟨hh1, hr1, _, hn16⟩ := PrimSpec.p_check_w16_sound rt.hasPrims sc hU64 hfn
              subst hh1 hr1
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
              have hlo : lo = (n : F) := by rw [hU64.2.1, Nat.mod_eq_of_lt (by omega)]
              rw [hlo]
              exact ⟨hst, .u16 hn16⟩
            | erased | ctor0 _ _ _ _ | arr0 | ptrArr _ _ =>
              simp only [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapFieldE_impossible hbr.toEvalExpr)
            | @ptr _ _ scP _ _ =>
              have hne : "N" ≠ valPtrCtorOf scP := (valPtrCtorOf_ne_N scP).symm
              simp only [selectArm, MutPattern.bindings, hne, and_false, ↓reduceIte] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapFieldE_impossible hbr.toEvalExpr)
      | u32 =>
        simp only [pValN, seqE, varE, litE, MutExpr.map, MutPattern.map,
          List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hv hsel hbr =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | val hVal =>
            cases hVal with
            | @nat n lo hi hU64 =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                Option.bind, pure, List.cons_append, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨_, _, hass, hret⟩ := evalExpr_seq_inv hbr.toEvalExpr
              obtain ⟨x, y, _, hx, hy, hxy, _⟩ := evalExpr_assertEq_inv hass
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hy
              simp only [MutValue.field.injEq] at hxy
              have hhi0 : n / 2 ^ 32 = 0 :=
                smallCast_limb_inj sc hU64.hi_lt (by unfold limbLimit; omega)
                  (hU64.2.2.symm.trans hxy)
              have hn32 : n < 2 ^ 32 := by omega
              have hlo : lo = (n : F) := by rw [hU64.2.1, Nat.mod_eq_of_lt hn32]
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hret rfl
              rw [hlo]
              exact ⟨hst, .u32 hn32⟩
            | erased | ctor0 _ _ _ _ | arr0 | ptrArr _ _ =>
              simp only [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapFieldE_impossible hbr.toEvalExpr)
            | @ptr _ _ scP _ _ =>
              have hne : "N" ≠ valPtrCtorOf scP := (valPtrCtorOf_ne_N scP).symm
              simp only [selectArm, MutPattern.bindings, hne, and_false, ↓reduceIte] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapFieldE_impossible hbr.toEvalExpr)
      | u64 =>
        simp only [pValN, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hv hsel hbr =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | val hVal =>
            cases hVal with
            | nat hU64 =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                Option.bind, pure, List.cons_append, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨v1, v2, _, hv1, hv2, rfl⟩ := evalExpr_tuple2_inv hbr.toEvalExpr
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hv2 rfl
              exact ⟨hst, .u64 hU64⟩
            | erased | ctor0 _ _ _ _ | arr0 | ptrArr _ _ =>
              simp only [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapU64E_impossible hbr.toEvalExpr)
            | @ptr _ _ scP _ _ =>
              have hne : "N" ≠ valPtrCtorOf scP := (valPtrCtorOf_ne_N scP).symm
              simp only [selectArm, MutPattern.bindings, hne, and_false, ↓reduceIte] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapU64E_impossible hbr.toEvalExpr)
      | «enum» =>
        simp only [pValC0, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hv hsel hbr =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | val hVal =>
            cases hVal with
            | ctor0 hNe hE hA hFl =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                Option.bind, pure, List.append_nil] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hbr.toEvalExpr rfl
              exact ⟨hst, .enum hNe hE hA hFl⟩
            | nat _ | erased | arr0 | ptrArr _ _ =>
              simp only [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapFieldE_impossible hbr.toEvalExpr)
            | @ptr _ _ scP _ _ =>
              have hne : "C0" ≠ valPtrCtorOf scP := (valPtrCtorOf_ne_C0 scP).symm
              simp only [selectArm, MutPattern.bindings, hne, and_false, ↓reduceIte] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapFieldE_impossible hbr.toEvalExpr)
      | ptr scDst =>
        simp only [pValPtrOf, varE, MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hv hsel hbr =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | val hVal =>
            cases hVal with
            | nat _ =>
              simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_N, and_false,
                ↓reduceIte] at hsel
              cases hsel
            | erased =>
              simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_E, and_false,
                ↓reduceIte] at hsel
              cases hsel
            | ctor0 _ _ _ _ =>
              simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_C0, and_false,
                ↓reduceIte] at hsel
              cases hsel
            | arr0 =>
              simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_Arr0, and_false,
                ↓reduceIte] at hsel
              cases hsel
            | ptrArr _ _ =>
              simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_PA, and_false,
                ↓reduceIte] at hsel
              cases hsel
            | @ptr a addr scP hAddr hClass =>
              by_cases hscEq : scDst = scP
              · subst hscEq
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
                  ↓reduceIte, bind, Option.bind, pure, List.append_nil] at hsel
                obtain ⟨rfl, rfl⟩ := hsel
                obtain ⟨rfl, hst⟩ := evalExpr_var_eq hbr.toEvalExpr rfl
                exact ⟨hst, .ptr hAddr hClass⟩
              · have hne : valPtrCtorOf scDst ≠ valPtrCtorOf scP :=
                  fun h => hscEq (valPtrCtorOf_inj h)
                simp only [selectArm, MutPattern.bindings, hne, and_false, ↓reduceIte] at hsel
                cases hsel
      | arr =>
        simp only [pValArr0, pValPA, arrVal0E, arrValSomeE, varE, MutExpr.map, MutPattern.map,
          List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hv hsel hbr =>
          refine ⟨_, _, hv, fun _ _ _ hEnc => ?_⟩
          cases hEnc with
          | val hVal =>
            cases hVal with
            | arr0 =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨rfl, hst⟩ := evalExpr_construct0_inv hbr.toEvalExpr
              exact ⟨hst, .arr .arr0⟩
            | ptrArr hAddr hClass =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                bind, Option.bind, pure, List.append_nil] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hbr.toEvalExpr
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hvP rfl
              exact ⟨hst, .arr (.some hAddr hClass)⟩
            | nat _ | erased | ctor0 _ _ _ _ =>
              simp only [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapArrValE_impossible hbr.toEvalExpr)
            | @ptr _ _ scP _ _ =>
              have hne1 : "Arr0" ≠ valPtrCtorOf scP := (valPtrCtorOf_ne_Arr0 scP).symm
              have hne2 : "PA" ≠ valPtrCtorOf scP := (valPtrCtorOf_ne_PA scP).symm
              simp only [selectArm, MutPattern.bindings, hne1, hne2, and_false, ↓reduceIte] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapArrValE_impossible hbr.toEvalExpr)

/-- `EvalExpr` specialization of `evalExprWith_coerceRep_backward`. -/
theorem evalExpr_coerceRep_backward
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat} {src dst : MutRep} {e : MutExpr Nat}
    {s s' : MutStore F} {mv' : MutSourceValue F}
    (hev : EvalExpr prog locals ((coerceRep src dst e).map Nat.cast) s mv' s') :
    ∃ mv mid,
      EvalExpr prog locals (e.map Nat.cast) s mv mid ∧
      ∀ cellAddr cellClass pv,
        EncRepVal ctors cellAddr cellClass src pv mv →
        s' = mid ∧ EncRepVal ctors cellAddr cellClass dst pv mv' := by
  obtain ⟨mv, mid, hmv, hpost⟩ :=
    evalExprWith_coerceRep_backward sc rt (EvalExpr.toEvalExprWith_true hev)
  exact ⟨mv, mid, hmv.toEvalExpr, hpost⟩

/-- Pure-argument specialization of `evalExpr_coerceRep_backward`: when `e` is known to evaluate
purely (`mid = s`) to an `EncRepVal ... src pv mv`, `coerceRep src dst e` evaluates purely
(`s' = s`) to `mv'` with `EncRepVal ... dst pv mv'`. -/
theorem evalExpr_coerceRep_pure_backward
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat} {src dst : MutRep} {e : MutExpr Nat}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pv : PhysVal} {s s' : MutStore F} {mv' : MutSourceValue F}
    (hev : EvalExpr prog locals ((coerceRep src dst e).map Nat.cast) s mv' s')
    (he : ∀ mv mid, EvalExpr prog locals (e.map Nat.cast) s mv mid →
      mid = s ∧ EncRepVal ctors cellAddr cellClass src pv mv) :
    s' = s ∧ EncRepVal ctors cellAddr cellClass dst pv mv' := by
  obtain ⟨mv, mid, hmv, hpost⟩ := evalExpr_coerceRep_backward sc rt hev
  obtain ⟨rfl, hEnc⟩ := he mv mid hmv
  exact hpost cellAddr cellClass pv hEnc

/-! ### 1-Constructor `Cell<sc>::Live` & `ArrCell::Live` Read, Write, Inline `.alloc`, & `OptCell` Reuse Helpers -/

omit [Field F] [DecidableEq F] in
theorem arrCellLive_type (rcVal lenVal dataVal : MutSourceValue F) :
    (MutValue.construct arrCellEnumName "Live" [rcVal, lenVal, dataVal]).type = arrCellTy := by
  simp [MutValue.type, arrCellTy]

omit [Field F] [DecidableEq F] in
theorem cellLive_type (sc : SizeClass) (rcVal bodyVal : MutSourceValue F) :
    (MutValue.construct (cellEnumNameOf sc) "Live" [rcVal, bodyVal]).type = cellTyOf sc := by
  cases sc <;> simp [MutValue.type, cellEnumNameOf, cellTyOf, cellSTy, cellMTy, cellLTy]

/-- Invert a 1-constructor irrefutable `let Cell<sc>::Live(rcVar, bodyVar) = *pVar; cont`
expression in `EvalExpr`. -/
theorem evalExpr_letCellLive_read_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {sc : SizeClass} {rcVar bodyVar pVar : String} {cont : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExpr prog locals
      (.letValue (.construct (cellEnumNameOf sc) "Live" [.bind rcVar, .bind bodyVar])
        (.read (.var pVar)) cont) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, cellPtrOf sc addr)) :
    ∃ rcVal bodyVal,
      ram[addr]? = some (.construct (cellEnumNameOf sc) "Live" [rcVal, bodyVal]) ∧
      (MutValue.construct (cellEnumNameOf sc) "Live" [rcVal, bodyVal]).type = cellTyOf sc ∧
      EvalExpr prog ((rcVar, rcVal) :: (bodyVar, bodyVal) :: locals) cont (heap, ram) res s' := by
  cases h with
  | letValue hread hpat hcont =>
    obtain ⟨ptr, hptr, hreadOk⟩ := evalExpr_read_inv hread
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hptr hlu
    obtain ⟨_, _, hpEq, hget, hty⟩ := readRam_ok hreadOk
    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    rename_i cv _
    cases cv with
    | construct en cn fs =>
      simp only [MutPattern.bindings] at hpat
      split at hpat
      · next hEq =>
        obtain ⟨rfl, rfl⟩ := hEq
        cases fs with
        | nil => simp [MutPattern.bindingsList] at hpat
        | cons rcVal rest =>
          cases rest with
          | nil => simp [MutPattern.bindingsList] at hpat
          | cons bodyVal tail =>
            cases tail with
            | cons _ _ => simp [MutPattern.bindingsList] at hpat
            | nil =>
              simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
                List.cons_append, List.nil_append, Option.some.injEq] at hpat
              subst hpat
              exact ⟨rcVal, bodyVal, hget, hty, hcont⟩
      · cases hpat
    | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
      simp [MutPattern.bindings] at hpat

/-- Invert a 1-constructor irrefutable `let Cell<sc>::Live(_, bodyVar) = *pVar; cont`
expression in `EvalExpr`. -/
theorem evalExpr_letCellLive_wild_read_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {sc : SizeClass} {bodyVar pVar : String} {cont : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExpr prog locals
      (.letValue (.construct (cellEnumNameOf sc) "Live" [.wildcard, .bind bodyVar])
        (.read (.var pVar)) cont) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, cellPtrOf sc addr)) :
    ∃ rcVal bodyVal,
      ram[addr]? = some (.construct (cellEnumNameOf sc) "Live" [rcVal, bodyVal]) ∧
      (MutValue.construct (cellEnumNameOf sc) "Live" [rcVal, bodyVal]).type = cellTyOf sc ∧
      EvalExpr prog ((bodyVar, bodyVal) :: locals) cont (heap, ram) res s' := by
  cases h with
  | letValue hread hpat hcont =>
    obtain ⟨ptr, hptr, hreadOk⟩ := evalExpr_read_inv hread
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hptr hlu
    obtain ⟨_, _, hpEq, hget, hty⟩ := readRam_ok hreadOk
    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    rename_i cv _
    cases cv with
    | construct en cn fs =>
      simp only [MutPattern.bindings] at hpat
      split at hpat
      · next hEq =>
        obtain ⟨rfl, rfl⟩ := hEq
        cases fs with
        | nil => simp [MutPattern.bindingsList] at hpat
        | cons rcVal rest =>
          cases rest with
          | nil => simp [MutPattern.bindingsList] at hpat
          | cons bodyVal tail =>
            cases tail with
            | cons _ _ => simp [MutPattern.bindingsList] at hpat
            | nil =>
              simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
                List.cons_append, List.nil_append, Option.some.injEq] at hpat
              subst hpat
              exact ⟨rcVal, bodyVal, hget, hty, hcont⟩
      · cases hpat
    | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
      simp [MutPattern.bindings] at hpat

/-- `EvalExprWith` version of `evalExpr_letCellLive_read_inv`. -/
theorem evalExprWith_letCellLive_read_inv {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {locals : MutEnvironment F Nat}
    {sc : SizeClass} {rcVar bodyVar pVar : String} {cont : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExprWith prog P locals
      (.letValue (.construct (cellEnumNameOf sc) "Live" [.bind rcVar, .bind bodyVar])
        (.read (.var pVar)) cont) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, cellPtrOf sc addr)) :
    ∃ rcVal bodyVal,
      ram[addr]? = some (.construct (cellEnumNameOf sc) "Live" [rcVal, bodyVal]) ∧
      (MutValue.construct (cellEnumNameOf sc) "Live" [rcVal, bodyVal]).type = cellTyOf sc ∧
      EvalExprWith prog P ((rcVar, rcVal) :: (bodyVar, bodyVal) :: locals) cont (heap, ram) res s' := by
  cases h with
  | letValue hread hpat hcont =>
    rename_i _ cv
    obtain ⟨ptr, hptr, hreadOk⟩ := evalExpr_read_inv hread.toEvalExpr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hptr hlu
    obtain ⟨_, _, hpEq, hget, hty⟩ := readRam_ok hreadOk
    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    cases cv with
    | construct en cn fs =>
      simp only [MutPattern.bindings] at hpat
      split at hpat
      · next hEq =>
        obtain ⟨rfl, rfl⟩ := hEq
        cases fs with
        | nil => simp [MutPattern.bindingsList] at hpat
        | cons rcVal rest =>
          cases rest with
          | nil => simp [MutPattern.bindingsList] at hpat
          | cons bodyVal tail =>
            cases tail with
            | cons _ _ => simp [MutPattern.bindingsList] at hpat
            | nil =>
              simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
                List.cons_append, List.nil_append, Option.some.injEq] at hpat
              subst hpat
              exact ⟨rcVal, bodyVal, hget, hty, hcont⟩
      · cases hpat
    | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
      simp [MutPattern.bindings] at hpat

/-- `EvalExprWith` version of `evalExpr_letCellLive_wild_read_inv`. -/
theorem evalExprWith_letCellLive_wild_read_inv {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {locals : MutEnvironment F Nat}
    {sc : SizeClass} {bodyVar pVar : String} {cont : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExprWith prog P locals
      (.letValue (.construct (cellEnumNameOf sc) "Live" [.wildcard, .bind bodyVar])
        (.read (.var pVar)) cont) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, cellPtrOf sc addr)) :
    ∃ rcVal bodyVal,
      ram[addr]? = some (.construct (cellEnumNameOf sc) "Live" [rcVal, bodyVal]) ∧
      (MutValue.construct (cellEnumNameOf sc) "Live" [rcVal, bodyVal]).type = cellTyOf sc ∧
      EvalExprWith prog P ((bodyVar, bodyVal) :: locals) cont (heap, ram) res s' := by
  cases h with
  | letValue hread hpat hcont =>
    rename_i _ cv
    obtain ⟨ptr, hptr, hreadOk⟩ := evalExpr_read_inv hread.toEvalExpr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hptr hlu
    obtain ⟨_, _, hpEq, hget, hty⟩ := readRam_ok hreadOk
    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    cases cv with
    | construct en cn fs =>
      simp only [MutPattern.bindings] at hpat
      split at hpat
      · next hEq =>
        obtain ⟨rfl, rfl⟩ := hEq
        cases fs with
        | nil => simp [MutPattern.bindingsList] at hpat
        | cons rcVal rest =>
          cases rest with
          | nil => simp [MutPattern.bindingsList] at hpat
          | cons bodyVal tail =>
            cases tail with
            | cons _ _ => simp [MutPattern.bindingsList] at hpat
            | nil =>
              simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
                List.cons_append, List.nil_append, Option.some.injEq] at hpat
              subst hpat
              exact ⟨rcVal, bodyVal, hget, hty, hcont⟩
      · cases hpat
    | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
      simp [MutPattern.bindings] at hpat

/-- Invert a cell write `(*pVar := valExpr)` when `pVar` points to `cellPtrOf sc addr`. -/
theorem evalExpr_write_cellPtr_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {sc : SizeClass} {pVar : String} {valExpr : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExpr prog locals (.write (.var pVar) valExpr) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, cellPtrOf sc addr)) :
    ∃ v existing hMid rMid,
      EvalExpr prog locals valExpr (heap, ram) v (hMid, rMid) ∧
      rMid[addr]? = some existing ∧ existing.type = cellTyOf sc ∧ v.type = cellTyOf sc ∧
      res = .tuple [] ∧ s' = (hMid, rMid.set addr v) := by
  obtain ⟨ptr, v, mid1, mid2, ram', hp, hv, hw, rfl, rfl⟩ := evalExpr_write_inv h
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hp hlu
  rcases mid2 with ⟨hMid, rMid⟩
  obtain ⟨_, _, existing, hpEq, hget, hexTy, hvTy, rfl⟩ := writeRam_ok hw
  simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
  obtain ⟨rfl, rfl⟩ := hpEq
  exact ⟨v, existing, hMid, rMid, hv, hget, hexTy, hvTy, rfl, rfl⟩

/-- Invert an inline cell allocation `alloc (Cell<sc>::Live(1, bodyExpr))` returning `&mut Cell<sc>`. -/
theorem evalExpr_alloc_cellLive_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {sc : SizeClass} {bodyExpr : MutExpr F}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.alloc (.construct (cellEnumNameOf sc) "Live" [.literal ((1 : Nat) : F), bodyExpr]))
      s res s') :
    ∃ mv hMid rMid,
      EvalExpr prog locals bodyExpr s mv (hMid, rMid) ∧
      res = cellPtrOf sc rMid.length ∧
      s' = (hMid, rMid ++ [.construct (cellEnumNameOf sc) "Live" [.field ((1 : Nat) : F), mv]]) := by
  obtain ⟨cellVal, hMid, rMid, hcell, rfl, rfl⟩ := evalExpr_alloc_inv h
  obtain ⟨rcVal, mv, mid1, hrc, hmv, rfl⟩ := evalExpr_construct2_inv hcell
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrc
  exact ⟨mv, hMid, rMid, hmv, by simp [cellPtrOf, cellLive_type], rfl⟩

/-- Invert an inline cell allocation `Val::P<sc>(alloc (Cell<sc>::Live(1, bodyExpr)))`. -/
theorem evalExpr_valPtr_alloc_cellLive_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {sc : SizeClass} {bodyExpr : MutExpr F}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.construct valEnumName (valPtrCtorOf sc)
        [.alloc (.construct (cellEnumNameOf sc) "Live" [.literal ((1 : Nat) : F), bodyExpr])])
      s res s') :
    ∃ mv hMid rMid,
      EvalExpr prog locals bodyExpr s mv (hMid, rMid) ∧
      res = .construct valEnumName (valPtrCtorOf sc) [cellPtrOf sc rMid.length] ∧
      s' = (hMid, rMid ++ [.construct (cellEnumNameOf sc) "Live" [.field ((1 : Nat) : F), mv]]) := by
  obtain ⟨ptrVal, halloc, rfl⟩ := evalExpr_construct1_inv h
  obtain ⟨mv, hMid, rMid, hmv, rfl, rfl⟩ := evalExpr_alloc_cellLive_inv halloc
  exact ⟨mv, hMid, rMid, hmv, rfl, rfl⟩

/-- Invert a 1-constructor irrefutable `let ArrCell::Live(rcVar, lenVar, dataVar) = *pVar; cont`
expression in `EvalExpr`. -/
theorem evalExpr_letArrCellLive_read_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {rcVar lenVar dataVar pVar : String} {cont : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExpr prog locals
      (.letValue (.construct arrCellEnumName "Live" [.bind rcVar, .bind lenVar, .bind dataVar])
        (.read (.var pVar)) cont) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, arrCellPtr addr)) :
    ∃ rcVal lenVal dataVal,
      ram[addr]? = some (.construct arrCellEnumName "Live" [rcVal, lenVal, dataVal]) ∧
      (MutValue.construct arrCellEnumName "Live" [rcVal, lenVal, dataVal]).type = arrCellTy ∧
      EvalExpr prog ((rcVar, rcVal) :: (lenVar, lenVal) :: (dataVar, dataVal) :: locals)
        cont (heap, ram) res s' := by
  cases h with
  | letValue hread hpat hcont =>
    obtain ⟨ptr, hptr, hreadOk⟩ := evalExpr_read_inv hread
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hptr hlu
    obtain ⟨_, _, hpEq, hget, hty⟩ := readRam_ok hreadOk
    simp only [arrCellPtr, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    rename_i cv _
    cases cv with
    | construct en cn fs =>
      simp only [MutPattern.bindings] at hpat
      split at hpat
      · next hEq =>
        obtain ⟨rfl, rfl⟩ := hEq
        rcases fs with _ | ⟨rcVal, _ | ⟨lenVal, _ | ⟨dataVal, _ | _⟩⟩⟩
        all_goals try (simp [MutPattern.bindingsList] at hpat; done)
        simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
          List.cons_append, List.nil_append, Option.some.injEq] at hpat
        subst hpat
        exact ⟨rcVal, lenVal, dataVal, hget, hty, hcont⟩
      · cases hpat
    | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
      simp [MutPattern.bindings] at hpat

/-- Invert a 1-constructor irrefutable `let ArrCell::Live(_, lenVar, dataVar) = *pVar; cont`
expression in `EvalExpr`. -/
theorem evalExpr_letArrCellLive_wild_read_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {lenVar dataVar pVar : String} {cont : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExpr prog locals
      (.letValue (.construct arrCellEnumName "Live" [.wildcard, .bind lenVar, .bind dataVar])
        (.read (.var pVar)) cont) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, arrCellPtr addr)) :
    ∃ rcVal lenVal dataVal,
      ram[addr]? = some (.construct arrCellEnumName "Live" [rcVal, lenVal, dataVal]) ∧
      (MutValue.construct arrCellEnumName "Live" [rcVal, lenVal, dataVal]).type = arrCellTy ∧
      EvalExpr prog ((lenVar, lenVal) :: (dataVar, dataVal) :: locals)
        cont (heap, ram) res s' := by
  cases h with
  | letValue hread hpat hcont =>
    obtain ⟨ptr, hptr, hreadOk⟩ := evalExpr_read_inv hread
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hptr hlu
    obtain ⟨_, _, hpEq, hget, hty⟩ := readRam_ok hreadOk
    simp only [arrCellPtr, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    rename_i cv _
    cases cv with
    | construct en cn fs =>
      simp only [MutPattern.bindings] at hpat
      split at hpat
      · next hEq =>
        obtain ⟨rfl, rfl⟩ := hEq
        rcases fs with _ | ⟨rcVal, _ | ⟨lenVal, _ | ⟨dataVal, _ | _⟩⟩⟩
        all_goals try (simp [MutPattern.bindingsList] at hpat; done)
        simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
          List.cons_append, List.nil_append, Option.some.injEq] at hpat
        subst hpat
        exact ⟨rcVal, lenVal, dataVal, hget, hty, hcont⟩
      · cases hpat
    | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
      simp [MutPattern.bindings] at hpat

/-- Invert a 1-constructor irrefutable `let ArrCell::Live(_, lenVar, _) = *pVar; cont`
expression in `EvalExpr` (used by `rt_arr_size`). -/
theorem evalExpr_letArrCellLive_len_read_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {lenVar pVar : String} {cont : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExpr prog locals
      (.letValue (.construct arrCellEnumName "Live" [.wildcard, .bind lenVar, .wildcard])
        (.read (.var pVar)) cont) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, arrCellPtr addr)) :
    ∃ rcVal lenVal dataVal,
      ram[addr]? = some (.construct arrCellEnumName "Live" [rcVal, lenVal, dataVal]) ∧
      (MutValue.construct arrCellEnumName "Live" [rcVal, lenVal, dataVal]).type = arrCellTy ∧
      EvalExpr prog ((lenVar, lenVal) :: locals) cont (heap, ram) res s' := by
  cases h with
  | letValue hread hpat hcont =>
    obtain ⟨ptr, hptr, hreadOk⟩ := evalExpr_read_inv hread
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hptr hlu
    obtain ⟨_, _, hpEq, hget, hty⟩ := readRam_ok hreadOk
    simp only [arrCellPtr, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    rename_i cv _
    cases cv with
    | construct en cn fs =>
      simp only [MutPattern.bindings] at hpat
      split at hpat
      · next hEq =>
        obtain ⟨rfl, rfl⟩ := hEq
        rcases fs with _ | ⟨rcVal, _ | ⟨lenVal, _ | ⟨dataVal, _ | _⟩⟩⟩
        all_goals try (simp [MutPattern.bindingsList] at hpat; done)
        simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
          List.nil_append, List.append_nil, Option.some.injEq] at hpat
        subst hpat
        exact ⟨rcVal, lenVal, dataVal, hget, hty, hcont⟩
      · cases hpat
    | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
      simp [MutPattern.bindings] at hpat

/-- `EvalExprWith` version of `evalExpr_letArrCellLive_read_inv`. -/
theorem evalExprWith_letArrCellLive_read_inv {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {locals : MutEnvironment F Nat}
    {rcVar lenVar dataVar pVar : String} {cont : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExprWith prog P locals
      (.letValue (.construct arrCellEnumName "Live" [.bind rcVar, .bind lenVar, .bind dataVar])
        (.read (.var pVar)) cont) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, arrCellPtr addr)) :
    ∃ rcVal lenVal dataVal,
      ram[addr]? = some (.construct arrCellEnumName "Live" [rcVal, lenVal, dataVal]) ∧
      (MutValue.construct arrCellEnumName "Live" [rcVal, lenVal, dataVal]).type = arrCellTy ∧
      EvalExprWith prog P ((rcVar, rcVal) :: (lenVar, lenVal) :: (dataVar, dataVal) :: locals)
        cont (heap, ram) res s' := by
  cases h with
  | letValue hread hpat hcont =>
    rename_i _ cv
    obtain ⟨ptr, hptr, hreadOk⟩ := evalExpr_read_inv hread.toEvalExpr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hptr hlu
    obtain ⟨_, _, hpEq, hget, hty⟩ := readRam_ok hreadOk
    simp only [arrCellPtr, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    cases cv with
    | construct en cn fs =>
      simp only [MutPattern.bindings] at hpat
      split at hpat
      · next hEq =>
        obtain ⟨rfl, rfl⟩ := hEq
        rcases fs with _ | ⟨rcVal, _ | ⟨lenVal, _ | ⟨dataVal, _ | _⟩⟩⟩
        all_goals try (simp [MutPattern.bindingsList] at hpat; done)
        simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind, pure,
          List.cons_append, List.nil_append, Option.some.injEq] at hpat
        subst hpat
        exact ⟨rcVal, lenVal, dataVal, hget, hty, hcont⟩
      · cases hpat
    | field _ | tuple _ | ptr _ _ | mutPtr _ _ | mutSlice _ _ _ =>
      simp [MutPattern.bindings] at hpat

/-- Invert an `ArrCell` write `(*pVar := valExpr)` when `pVar` points to `arrCellPtr addr`. -/
theorem evalExpr_write_arrCellPtr_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {pVar : String} {valExpr : MutExpr F}
    {addr : Nat} {heap : MutHeap F} {ram : MutRam F} {res : MutSourceValue F} {s' : MutStore F}
    (h : EvalExpr prog locals (.write (.var pVar) valExpr) (heap, ram) res s')
    (hlu : locals.find? (·.1 == pVar) = some (pVar, arrCellPtr addr)) :
    ∃ v existing hMid rMid,
      EvalExpr prog locals valExpr (heap, ram) v (hMid, rMid) ∧
      rMid[addr]? = some existing ∧ existing.type = arrCellTy ∧ v.type = arrCellTy ∧
      res = .tuple [] ∧ s' = (hMid, rMid.set addr v) := by
  obtain ⟨ptr, v, mid1, mid2, ram', hp, hv, hw, rfl, rfl⟩ := evalExpr_write_inv h
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hp hlu
  rcases mid2 with ⟨hMid, rMid⟩
  obtain ⟨_, _, existing, hpEq, hget, hexTy, hvTy, rfl⟩ := writeRam_ok hw
  simp only [arrCellPtr, MutValue.mutPtr.injEq] at hpEq
  obtain ⟨rfl, rfl⟩ := hpEq
  exact ⟨v, existing, hMid, rMid, hv, hget, hexTy, hvTy, rfl, rfl⟩

/-- Invert an inline `ArrVal::Some(alloc (ArrCell::Live(1, lenExpr, dataExpr)))` allocation. -/
theorem evalExpr_arrValSome_alloc_arrCellLive_inv {prog : MutProgram F}
    {locals : MutEnvironment F Nat} {lenExpr dataExpr : MutExpr F}
    {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals
      (.construct arrValEnumName "Some"
        [.alloc (.construct arrCellEnumName "Live"
          [.literal ((1 : Nat) : F), lenExpr, dataExpr])])
      s res s') :
    ∃ lenVal dataVal mid1 hMid rMid,
      EvalExpr prog locals lenExpr s lenVal mid1 ∧
      EvalExpr prog locals dataExpr mid1 dataVal (hMid, rMid) ∧
      res = .construct arrValEnumName "Some" [arrCellPtr rMid.length] ∧
      s' = (hMid, rMid ++ [.construct arrCellEnumName "Live"
        [.field ((1 : Nat) : F), lenVal, dataVal]]) := by
  obtain ⟨ptrVal, halloc, rfl⟩ := evalExpr_construct1_inv h
  obtain ⟨cellVal, hMid, rMid, hcell, rfl, rfl⟩ := evalExpr_alloc_inv halloc
  obtain ⟨rcVal, lenVal, dataVal, mid0, mid1, hrc, hlen, hdata, rfl⟩ :=
    evalExpr_construct3_inv hcell
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hrc
  exact ⟨lenVal, dataVal, mid1, hMid, rMid, hlen, hdata, by simp [arrCellPtr, arrCellLive_type], rfl⟩

/-- `selectArm` on `reuseE`'s 3-arm match when the reset slot holds `some a` of the matching
size class `cellClass a = toHeapClass scReset = toHeapClass sc` (FBIP in-place overwrite,
returning unboxed `&mut Cell<sc>`). -/
theorem selectArm_reuseSlotArms_some_same (sc : SizeClass)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) (noneArm : MutExpr Nat)
    {a addr : Nat} (hAddr : cellAddr a = some addr) (hClass : cellClass a = toHeapClass sc) :
    selectArm (encOptCell (F := F) cellAddr cellClass (some a))
      ([reuseSlotClassArm sc sc, (pOptNone, noneArm),
        (.wildcard, trapPtrOfE sc "reuse: unexpected slot class")].map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([("_p", cellPtrOf sc addr)],
      (seqE (.write (varE "_p") (cellLiveOfE sc (litE 1) (varE "_body")))
        (varE "_p")).map (Nat.cast : Nat → F)) := by
  cases sc <;>
    simp [encOptCell, hAddr, hClass, toHeapClass, toRepClass?, reuseSlotClassArm, pOptSomeSlotOf,
      pOptNone, optSomeCtorOf, selectArm, MutPattern.map, MutPattern.bindings,
      MutPattern.bindingsList]

/-- `selectArm` on `reuseE`'s 3-arm match when the reset slot holds `some a` of the statically
known class `cellClass a = toHeapClass scReset ≠ toHeapClass sc` (cross-class leak + inline
`.alloc`, returning unboxed `&mut Cell<sc>`). -/
theorem selectArm_reuseSlotArms_some_cross (sc scReset : SizeClass)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) (noneArm : MutExpr Nat)
    {a addr : Nat} (hAddr : cellAddr a = some addr)
    (hClass : cellClass a = toHeapClass scReset) (hne : scReset ≠ sc) :
    selectArm (encOptCell (F := F) cellAddr cellClass (some a))
      ([reuseSlotClassArm sc scReset, (pOptNone, noneArm),
        (.wildcard, trapPtrOfE sc "reuse: unexpected slot class")].map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([],
      (MutExpr.alloc (cellLiveOfE sc (litE 1) (varE "_body"))).map (Nat.cast : Nat → F)) := by
  cases sc <;> cases scReset <;> first
    | exact absurd rfl hne
    | simp [encOptCell, hAddr, hClass, toHeapClass, toRepClass?, reuseSlotClassArm, pOptSomeSlotOf,
        pOptNone, optSomeCtorOf, selectArm, MutPattern.map, MutPattern.bindings,
        MutPattern.bindingsList]

/-- `selectArm` on `reuseE`'s 3-arm match when the reset slot holds `some a` of an unexpected
non-array size class `cellClass a = toHeapClass scOther` with `scOther ≠ scReset` (falls through
to trap wildcard). -/
theorem selectArm_reuseSlotArms_some_ne (sc scReset scOther : SizeClass)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) (noneArm : MutExpr Nat)
    {a : Nat} (hClass : cellClass a = toHeapClass scOther) (hne : scOther ≠ scReset) :
    selectArm (encOptCell (F := F) cellAddr cellClass (some a))
      ([reuseSlotClassArm sc scReset, (pOptNone, noneArm),
        (.wildcard, trapPtrOfE sc "reuse: unexpected slot class")].map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([], (trapPtrOfE sc "reuse: unexpected slot class").map (Nat.cast : Nat → F)) := by
  cases scOther <;> cases scReset <;> cases sc <;>
    simp [encOptCell, hClass, toHeapClass, toRepClass?, reuseSlotClassArm, pOptSomeSlotOf,
      pOptNone, optSomeCtorOf, selectArm, MutPattern.map, MutPattern.bindings] at hne ⊢

/-- `selectArm` on `reuseE`'s 3-arm match when the reset slot is `OptCell::None`. -/
theorem selectArm_reuseSlotArms_none (sc scReset : SizeClass)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass) (noneArm : MutExpr Nat) :
    selectArm (encOptCell (F := F) cellAddr cellClass none)
      ([reuseSlotClassArm sc scReset, (pOptNone, noneArm),
        (.wildcard, trapPtrOfE sc "reuse: unexpected slot class")].map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([], noneArm.map (Nat.cast : Nat → F)) := by
  cases sc <;> cases scReset <;>
    simp [encOptCell, reuseSlotClassArm, pOptSomeSlotOf, pOptNone, optSomeCtorOf,
      selectArm, MutPattern.map, MutPattern.bindings, MutPattern.bindingsList]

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

/-- Frame invariant preserved by reference-count increments (`rt_rc_inc_s/m/l`, `rt_rc_inc`,
`rt_rc_inc_list`, `incBodyFieldsOfExpr`): cell count unchanged, RAM modified only at cell headers,
live cell bodies preserved with monotone RCs, and owned array slices preserved. -/
def RcIncFrame {F : Type} (st st' : PhysState) (cellAddr : Nat → Option Nat)
    (ram ram' : MutRam F) : Prop :=
  st'.cells.length = st.cells.length ∧
  RamHeadersOnly cellAddr ram ram' ∧
  (∀ (b rc₀ : Nat) (pb₀ : PhysBody), st.cells[b]? = some (PhysCell.live rc₀ pb₀) →
    ∃ rc₁ : Nat, rc₀ ≤ rc₁ ∧ st'.cells[b]? = some (PhysCell.live rc₁ pb₀)) ∧
  (∀ (b rc₁ : Nat) (pb₀ : PhysBody), st'.cells[b]? = some (PhysCell.live rc₁ pb₀) →
    ∃ rc₀ : Nat, st.cells[b]? = some (PhysCell.live rc₀ pb₀)) ∧
  (∀ b bc cc, CellOwnsSlice st' cellAddr ram' b bc cc ↔ CellOwnsSlice st cellAddr ram b bc cc)

/-- Frame invariant preserved by leaking decrements (`rt_rc_dec`, `rt_rc_dec_s/m/l`,
`rt_arr_dec_range`): cell count unchanged, RAM modified only at cell headers, and every live array
slice was already live with the same backing slice. -/
def RcDecFrame {F : Type} (st st' : PhysState) (cellAddr : Nat → Option Nat)
    (ram ram' : MutRam F) : Prop :=
  st'.cells.length = st.cells.length ∧
  RamHeadersOnly cellAddr ram ram' ∧
  (∀ b bc cc, CellOwnsSlice st' cellAddr ram' b bc cc → CellOwnsSlice st cellAddr ram b bc cc)

/-- `ram'` has the same length as `ram` and agrees with `ram` outside
`{addr | ∃ b, cellAddr b = some addr} ∪ [lo, hi)`. -/
def RamHeadersOrSlice {F : Type} (cellAddr : Nat → Option Nat) (lo hi : Nat)
    (ram ram' : MutRam F) : Prop :=
  ram'.length = ram.length ∧
  ∀ addr, (∀ b, cellAddr b ≠ some addr) →
    ¬ (lo ≤ addr ∧ addr < hi) → ram'[addr]? = ram[addr]?

theorem RcIncFrame.refl {F : Type} (st : PhysState) (cellAddr : Nat → Option Nat)
    (ram : MutRam F) :
    RcIncFrame st st cellAddr ram ram :=
  ⟨rfl, RamHeadersOnly.refl _ _,
    fun _ rc₀ _ h => ⟨rc₀, Nat.le_refl _, h⟩,
    fun _ rc₁ _ h => ⟨rc₁, h⟩,
    fun _ _ _ => Iff.rfl⟩

theorem RcIncFrame.trans {F : Type} {st₁ st₂ st₃ : PhysState} {cellAddr : Nat → Option Nat}
    {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RcIncFrame st₁ st₂ cellAddr r₁ r₂) (h₂₃ : RcIncFrame st₂ st₃ cellAddr r₂ r₃) :
    RcIncFrame st₁ st₃ cellAddr r₁ r₃ := by
  refine ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.1.trans h₂₃.2.1, ?_, ?_, ?_⟩
  · intro b rc₀ pb₀ h
    obtain ⟨rc₁, hle1, h2⟩ := h₁₂.2.2.1 b rc₀ pb₀ h
    obtain ⟨rc₂, hle2, h3⟩ := h₂₃.2.2.1 b rc₁ pb₀ h2
    exact ⟨rc₂, le_trans hle1 hle2, h3⟩
  · intro b rc₂ pb₀ h
    obtain ⟨rc₁, h2⟩ := h₂₃.2.2.2.1 b rc₂ pb₀ h
    exact h₁₂.2.2.2.1 b rc₁ pb₀ h2
  · intro b bc cc
    exact (h₂₃.2.2.2.2 b bc cc).trans (h₁₂.2.2.2.2 b bc cc)

theorem RcIncFrame.toDecFrame {F : Type} {st st' : PhysState} {cellAddr : Nat → Option Nat}
    {ram ram' : MutRam F} (h : RcIncFrame st st' cellAddr ram ram') :
    RcDecFrame st st' cellAddr ram ram' :=
  ⟨h.1, h.2.1, fun b bc cc ho => (h.2.2.2.2 b bc cc).mp ho⟩

theorem RcDecFrame.refl {F : Type} (st : PhysState) (cellAddr : Nat → Option Nat)
    (ram : MutRam F) :
    RcDecFrame st st cellAddr ram ram :=
  ⟨rfl, RamHeadersOnly.refl _ _, fun _ _ _ h => h⟩

theorem RcDecFrame.trans {F : Type} {st₁ st₂ st₃ : PhysState} {cellAddr : Nat → Option Nat}
    {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RcDecFrame st₁ st₂ cellAddr r₁ r₂) (h₂₃ : RcDecFrame st₂ st₃ cellAddr r₂ r₃) :
    RcDecFrame st₁ st₃ cellAddr r₁ r₃ :=
  ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.1.trans h₂₃.2.1,
    fun b bc cc ho => h₁₂.2.2 b bc cc (h₂₃.2.2 b bc cc ho)⟩

theorem RcDecFrame.sliceDisjoint {F : Type} {st st' : PhysState} {cellAddr : Nat → Option Nat}
    {ram ram' : MutRam F} {base cap : Nat}
    (hf : RcDecFrame st st' cellAddr ram ram')
    (hd : SliceDisjoint st cellAddr ram base cap) :
    SliceDisjoint st' cellAddr ram' base cap :=
  sliceDisjoint_of_sub_live hd (by rw [hf.2.1.1]) hf.2.2

theorem RcIncFrame.sliceDisjoint {F : Type} {st st' : PhysState} {cellAddr : Nat → Option Nat}
    {ram ram' : MutRam F} {base cap : Nat}
    (hf : RcIncFrame st st' cellAddr ram ram')
    (hd : SliceDisjoint st cellAddr ram base cap) :
    SliceDisjoint st' cellAddr ram' base cap :=
  hf.toDecFrame.sliceDisjoint hd

theorem RcIncFrame.canonicalCtors {F : Type} {ctors : List IxCC.Lam.CtorInfo}
    {st st' : PhysState} {cellAddr : Nat → Option Nat} {ram ram' : MutRam F}
    (hf : RcIncFrame st st' cellAddr ram ram')
    (hc : PhysState.canonicalCtors ctors st) : PhysState.canonicalCtors ctors st' := by
  intro a rc pb hcell
  obtain ⟨rc₀, h0⟩ := hf.2.2.2.1 a rc pb hcell
  exact hc a rc₀ pb h0

theorem RamHeadersOrSlice.of_headersOnly {F : Type} {lo hi : Nat} {cellAddr : Nat → Option Nat}
    {ram ram' : MutRam F} (h : RamHeadersOnly cellAddr ram ram') :
    RamHeadersOrSlice cellAddr lo hi ram ram' :=
  ⟨h.1, fun addr hb _ => h.2 addr hb⟩

theorem RamHeadersOrSlice.set_in_range {F : Type} {lo hi addr0 : Nat}
    {cellAddr : Nat → Option Nat} {ram : MutRam F} {v : MutSourceValue F}
    (hlo : lo ≤ addr0) (hhi : addr0 < hi) :
    RamHeadersOrSlice cellAddr lo hi ram (ram.set addr0 v) := by
  refine ⟨List.length_set, fun addr _ hout => ?_⟩
  have hne : addr0 ≠ addr := fun heq => hout ⟨by omega, by omega⟩
  rw [List.getElem?_set_ne hne]

theorem RamHeadersOrSlice.trans_sub {F : Type} {lo hi lo₂ hi₂ : Nat}
    {cellAddr : Nat → Option Nat} {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RamHeadersOrSlice cellAddr lo hi r₁ r₂)
    (h₂₃ : RamHeadersOrSlice cellAddr lo₂ hi₂ r₂ r₃)
    (hsubL : lo ≤ lo₂) (hsubH : hi₂ ≤ hi) :
    RamHeadersOrSlice cellAddr lo hi r₁ r₃ := by
  refine ⟨h₂₃.1.trans h₁₂.1, fun addr hb hout => ?_⟩
  have hout₂ : ¬ (lo₂ ≤ addr ∧ addr < hi₂) := fun ⟨h1, h2⟩ => hout ⟨by omega, by omega⟩
  exact (h₂₃.2 addr hb hout₂).trans (h₁₂.2 addr hb hout)

/-- Frame invariant preserved by element-copy-with-increment loops (`rt_arr_copy_inc`,
`rt_list_fill_inc`): like `RcIncFrame`, except RAM may also be written inside `[lo, hi)`. -/
def RcIncSliceFrame {F : Type} (st st' : PhysState) (cellAddr : Nat → Option Nat)
    (lo hi : Nat) (ram ram' : MutRam F) : Prop :=
  st'.cells.length = st.cells.length ∧
  RamHeadersOrSlice cellAddr lo hi ram ram' ∧
  (∀ (b rc₀ : Nat) (pb₀ : PhysBody), st.cells[b]? = some (PhysCell.live rc₀ pb₀) →
    ∃ rc₁ : Nat, rc₀ ≤ rc₁ ∧ st'.cells[b]? = some (PhysCell.live rc₁ pb₀)) ∧
  (∀ (b rc₁ : Nat) (pb₀ : PhysBody), st'.cells[b]? = some (PhysCell.live rc₁ pb₀) →
    ∃ rc₀ : Nat, st.cells[b]? = some (PhysCell.live rc₀ pb₀)) ∧
  (∀ b bc cc, CellOwnsSlice st' cellAddr ram' b bc cc ↔ CellOwnsSlice st cellAddr ram b bc cc)

theorem RcIncSliceFrame.refl {F : Type} (st : PhysState) (cellAddr : Nat → Option Nat)
    (lo hi : Nat) (ram : MutRam F) :
    RcIncSliceFrame st st cellAddr lo hi ram ram :=
  ⟨rfl, RamHeadersOrSlice.of_headersOnly (RamHeadersOnly.refl _ _),
    fun _ rc₀ _ h => ⟨rc₀, Nat.le_refl _, h⟩,
    fun _ rc₁ _ h => ⟨rc₁, h⟩,
    fun _ _ _ => Iff.rfl⟩

theorem RcIncSliceFrame.of_rcIncFrame {F : Type} {st st' : PhysState}
    {cellAddr : Nat → Option Nat} {lo hi : Nat} {ram ram' : MutRam F}
    (h : RcIncFrame st st' cellAddr ram ram') :
    RcIncSliceFrame st st' cellAddr lo hi ram ram' :=
  ⟨h.1, RamHeadersOrSlice.of_headersOnly h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem RcIncSliceFrame.set_fresh_slice {F : Type} {st : PhysState}
    {cellAddr : Nat → Option Nat} {lo hi base cap idx : Nat} {ram : MutRam F}
    {val : MutSourceValue F}
    (hdisj : SliceDisjoint st cellAddr ram base cap)
    (hidx : idx < cap) (hlo : lo ≤ base + idx) (hhi : base + idx < hi) :
    RcIncSliceFrame st st cellAddr lo hi ram (ram.set (base + idx) val) := by
  refine ⟨rfl, RamHeadersOrSlice.set_in_range hlo hhi,
    fun _ rc₀ _ h => ⟨rc₀, Nat.le_refl _, h⟩,
    fun _ rc₁ _ h => ⟨rc₁, h⟩, ?_⟩
  intro b bc cc
  have hcellGet : ∀ i addrI, cellAddr i = some addrI →
      (ram.set (base + idx) val)[addrI]? = ram[addrI]? := by
    intro i addrI hAddrI
    have hno := hdisj.2.1 i addrI hAddrI
    rw [List.getElem?_set_ne (fun heq => hno ⟨by omega, by omega⟩)]
  constructor <;> rintro ⟨rc, addr, pb, rcF, lenF, hb, hAddr, hc, hka, hrg⟩
  · rw [hcellGet b addr hAddr] at hrg
    exact ⟨rc, addr, pb, rcF, lenF, hb, hAddr, hc, hka, hrg⟩
  · exact ⟨rc, addr, pb, rcF, lenF, hb, hAddr, hc, hka, (hcellGet b addr hAddr).trans hrg⟩

theorem RcIncSliceFrame.trans_sub {F : Type} {st₁ st₂ st₃ : PhysState}
    {cellAddr : Nat → Option Nat} {lo hi lo₂ hi₂ : Nat} {r₁ r₂ r₃ : MutRam F}
    (h₁₂ : RcIncSliceFrame st₁ st₂ cellAddr lo hi r₁ r₂)
    (h₂₃ : RcIncSliceFrame st₂ st₃ cellAddr lo₂ hi₂ r₂ r₃)
    (hsubL : lo ≤ lo₂) (hsubH : hi₂ ≤ hi) :
    RcIncSliceFrame st₁ st₃ cellAddr lo hi r₁ r₃ := by
  refine ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.1.trans_sub h₂₃.2.1 hsubL hsubH, ?_, ?_, ?_⟩
  · intro b rc₀ pb₀ h
    obtain ⟨rc₁, hle1, h2⟩ := h₁₂.2.2.1 b rc₀ pb₀ h
    obtain ⟨rc₂, hle2, h3⟩ := h₂₃.2.2.1 b rc₁ pb₀ h2
    exact ⟨rc₂, le_trans hle1 hle2, h3⟩
  · intro b rc₂ pb₀ h
    obtain ⟨rc₁, h2⟩ := h₂₃.2.2.2.1 b rc₂ pb₀ h
    exact h₁₂.2.2.2.1 b rc₁ pb₀ h2
  · intro b bc cc
    exact (h₂₃.2.2.2.2 b bc cc).trans (h₁₂.2.2.2.2 b bc cc)

theorem RcIncSliceFrame.sliceDisjoint {F : Type} {st st' : PhysState}
    {cellAddr : Nat → Option Nat} {lo hi base cap : Nat} {ram ram' : MutRam F}
    (hf : RcIncSliceFrame st st' cellAddr lo hi ram ram')
    (hd : SliceDisjoint st cellAddr ram base cap) :
    SliceDisjoint st' cellAddr ram' base cap :=
  sliceDisjoint_of_sub_live hd (by rw [hf.2.1.1])
    (fun b bc cc ho => (hf.2.2.2.2 b bc cc).mp ho)

theorem RcIncSliceFrame.canonicalCtors {F : Type} {ctors : List IxCC.Lam.CtorInfo}
    {st st' : PhysState} {cellAddr : Nat → Option Nat} {lo hi : Nat} {ram ram' : MutRam F}
    (hf : RcIncSliceFrame st st' cellAddr lo hi ram ram')
    (hc : PhysState.canonicalCtors ctors st) : PhysState.canonicalCtors ctors st' := by
  intro a rc pb hcell
  obtain ⟨rc₀, h0⟩ := hf.2.2.2.1 a rc pb hcell
  exact hc a rc₀ pb h0

/-- Any RAM transformation that writes only inside a fresh (`SliceDisjoint`) slice preserves
`RamRel` and `SliceDisjoint`. -/
theorem ramRel_of_slice_write_only {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram ram' : MutRam F} {dstBase dstCap : Nat}
    (h : RamRel ctors st cellAddr cellClass ram)
    (hdisj : SliceDisjoint st cellAddr ram dstBase dstCap)
    (hlen : ram'.length = ram.length)
    (hframe : ∀ addr, ¬ (dstBase ≤ addr ∧ addr < dstBase + dstCap) → ram'[addr]? = ram[addr]?) :
    RamRel ctors st cellAddr cellClass ram' ∧ SliceDisjoint st cellAddr ram' dstBase dstCap := by
  have hcellGet : ∀ a addr, cellAddr a = some addr → ram'[addr]? = ram[addr]? :=
    fun a addr hAddr => hframe addr (hdisj.2.1 a addr hAddr)
  have howns : ∀ a b c,
      CellOwnsSlice st cellAddr ram' a b c ↔ CellOwnsSlice st cellAddr ram a b c := by
    intro a b c
    constructor <;> rintro ⟨rc, addr, pb, rcF, lenF, ha, hAddr, hc, hka, hrg⟩
    · rw [hcellGet a addr hAddr] at hrg
      exact ⟨rc, addr, pb, rcF, lenF, ha, hAddr, hc, hka, hrg⟩
    · exact ⟨rc, addr, pb, rcF, lenF, ha, hAddr, hc, hka, (hcellGet a addr hAddr).trans hrg⟩
  have hram' : RamRel ctors st cellAddr cellClass ram' :=
    { addrMapped := fun a ha => by
        obtain ⟨addr, hAddr, hlt⟩ := h.addrMapped a ha
        exact ⟨addr, hAddr, by rw [hlen]; exact hlt⟩
      addrNone := h.addrNone
      addrInj := h.addrInj
      cellEnc := fun a ha addr hAddr => by
        obtain ⟨mv, hmv, henc⟩ := h.cellEnc a ha addr hAddr
        refine ⟨mv, (hcellGet a addr hAddr).trans hmv, encCell_mono (.refl _ _) henc ?_⟩
        intro rcF lenF b' c' hEq
        subst hEq
        have ho := ramRel_cellOwnsSlice_of_arr h hAddr hmv
        obtain ⟨hEnd, _⟩ := ramRel_cellOwnsSlice_bounds h ho
        have hdisjPair := hdisj.2.2 a b' c' ho
        refine ⟨by rw [hlen]; exact hEnd, fun j hj => ?_⟩
        exact hframe (b' + j) (by omega)
      sliceNoCell := fun a b c ho => h.sliceNoCell a b c ((howns a b c).mp ho)
      sliceDisj := fun a₁ b₁ c₁ a₂ b₂ c₂ ho₁ ho₂ hne =>
        h.sliceDisj a₁ b₁ c₁ a₂ b₂ c₂ ((howns a₁ b₁ c₁).mp ho₁) ((howns a₂ b₂ c₂).mp ho₂) hne }
  refine ⟨hram', by rw [hlen]; exact hdisj.1, hdisj.2.1, ?_⟩
  intro a' b' c' ho'
  exact hdisj.2.2 a' b' c' ((howns a' b' c').mp ho')

private theorem sliceDisjoint_set_arrCell_same_slice {F : Type} [NatCast F]
    {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ram : MutRam F} {a addr rc len baseA capA base cap : Nat} {pb : PhysBody} {rcF : F}
    (hram : RamRel ctors st cellAddr cellClass ram) (hAddr : cellAddr a = some addr)
    (hget : ram[addr]? = some (.construct arrCellEnumName "Live"
      [.field rcF, .field (len : F), .mutSlice valTy baseA capA]))
    (hdisj : SliceDisjoint st cellAddr ram base cap) :
    SliceDisjoint { st with cells := st.cells.set a (.live rc pb) } cellAddr
      (ram.set addr (.construct arrCellEnumName "Live"
        [.field (rc : F), .field (len : F), .mutSlice valTy baseA capA]))
      base cap := by
  have haddrLt : addr < ram.length := ramRel_addr_lt_ram hram hAddr
  refine sliceDisjoint_of_sub_live hdisj (by simp) ?_
  rintro b bc cc ⟨rc', addr', pb', rcF', lenF, hb, hAddr', hst', hka, hrg'⟩
  simp only [List.length_set] at hb
  by_cases hba : b = a
  · subst hba
    rw [hAddr] at hAddr'; cases hAddr'
    rw [List.getElem?_set_self haddrLt, Option.some.injEq] at hrg'
    simp only [MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hrg'
    obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hrg'
    exact ramRel_cellOwnsSlice_of_arr hram hAddr hget
  · rw [List.getElem?_set_ne (Ne.symm hba)] at hst'
    have haddrNe : addr ≠ addr' := fun heq => hba (hram.addrInj a b addr hAddr (heq ▸ hAddr')).symm
    rw [List.getElem?_set_ne haddrNe] at hrg'
    exact ⟨rc', addr', pb', rcF', lenF, hb, hAddr', hst', hka, hrg'⟩

end RuntimeFrames

section RuntimeCoreAndLoops

variable {F : Type} [Field F] [DecidableEq F]

/-! ### `rt_rc_inc_{s,m,l,a}`, `rt_rc_inc`, `rt_rc_inc_list`, & `incBodyFieldsOfExpr` Specs -/

/-- 1a. Backward spec for per-size-class `rt_rc_inc_<sc>(p, n)`:
increments the live constructor cell's exact RC at `cellAddr a = some addr` via `p_add31`
(guaranteeing `rc + n < rcLimit`). -/
theorem rt_rc_inc_of_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr n : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog (rtRcIncNameOf sc) [cellPtrOf sc addr, .field (n : F)]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr)
    (hn : n < rcLimit) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ st', st.rcInc (.ptr a) n = some st' ∧
        RcIncFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' := by
  have hfnBody := evalFn_hasMutFn_inv (rt.hasRcIncOf sc) hev
  simp only [fn_rc_inc_of, MutExpr.map, MutPattern.map, letE, seqE, varE,
    cellLiveOfE, unitE, pCellLiveOf, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right] at hfnBody
  obtain ⟨rcVal, bodyVal, hgetCell, htyCell, hmatchRc⟩ :=
    evalExpr_letCellLive_read_inv hfnBody rfl
  obtain ⟨rc, pb, mvBody, hstCell, haLt, hClassA, hRcPos, hRcLt, hcvEq, _, hBody⟩ :=
    ramRel_get_live_cell hram hAddr hgetCell htyCell
  simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
  obtain ⟨_, _, rfl, rfl, _⟩ := hcvEq
  cases hmatchRc with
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
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvN rfl
    rcases midAdd with ⟨hMid, rMid⟩
    obtain ⟨hhMid, hrMid, hsumLt, hresAdd⟩ :=
      PrimSpec.p_add31_sound rt.hasPrims scCast hRcLt hn hfnAdd
    subst hMid rMid vRc1
    obtain ⟨vLive, _, hMid2, rMid2, hvLive, _, _, _, rfl, hfin⟩ :=
      evalExpr_write_cellPtr_inv hwriteP rfl
    obtain ⟨v1, vBody, _, hv1, hvBody, rfl⟩ := evalExpr_construct2_inv hvLive
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
    obtain ⟨hvBodyEq, hmid2⟩ := evalExpr_var_eq hvBody rfl
    subst vBody; cases hmid2; cases hfin
    have hrcNe0 : rc ≠ 0 := by omega
    have hrc1Pos : 1 ≤ rc + n := by omega
    have haddrLt : addr < ram.length := ramRel_addr_lt_ram hram hAddr
    have hNeArr : pb.ctor.key ≠ .arr := encBody_ne_arr hBody
    let st' : PhysState := { st with cells := st.cells.set a (.live (rc + n) pb) }
    let ramNext := ram.set addr
      (.construct (cellEnumNameOf sc) "Live" [.field ((rc + n : Nat) : F), bodyVal])
    have hram' : RamRel ctors st' cellAddr cellClass ramNext :=
      ramRel_set_cell_same_body hram hAddr hClassA hrc1Pos hsumLt hBody
    have hframe : RcIncFrame st st' cellAddr ram ramNext := by
      refine ⟨by simp [st'], RamHeadersOnly.set_cell cellAddr ram _ hAddr, ?_, ?_, ?_⟩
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
        · rintro ⟨rc', addr', pb', rcF, lenF, hb, hAddr', hst', hka, hrg'⟩
          simp only [st', List.length_set] at hb
          by_cases hba : b = a
          · subst hba
            simp only [st', List.getElem?_set_self haLt, Option.some.injEq,
              PhysCell.live.injEq] at hst'
            obtain ⟨_, rfl⟩ := hst'
            exact absurd hka hNeArr
          · simp only [st', List.getElem?_set_ne (Ne.symm hba)] at hst'
            have haddrNe : addr ≠ addr' :=
              fun heq => hba (hram.addrInj a b addr hAddr (heq ▸ hAddr')).symm
            simp only [ramNext, List.getElem?_set_ne haddrNe] at hrg'
            exact ⟨rc', addr', pb', rcF, lenF, hb, hAddr', hst', hka, hrg'⟩
        · rintro ⟨rc', addr', pb', rcF, lenF, hb, hAddr', hst, hka, hrg⟩
          by_cases hba : b = a
          · subst hba
            rw [hstCell, Option.some.injEq, PhysCell.live.injEq] at hst
            obtain ⟨_, rfl⟩ := hst
            exact absurd hka hNeArr
          · have haddrNe : addr ≠ addr' :=
              fun heq => hba (hram.addrInj a b addr hAddr (heq ▸ hAddr')).symm
            exact ⟨rc', addr', pb', rcF, lenF, by simp [st', hb], hAddr',
              by simp [st', List.getElem?_set_ne (Ne.symm hba), hst], hka,
              by simp [ramNext, List.getElem?_set_ne haddrNe, hrg]⟩
    exact ⟨rfl, rfl, st', by simp [st', PhysState.rcInc, hstCell, hrcNe0], hframe, hram'⟩

theorem rt_rc_inc_s_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr n : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcIncSName [cellPtrOf .small addr, .field (n : F)]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) (hn : n < rcLimit) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ st', st.rcInc (.ptr a) n = some st' ∧
        RcIncFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  rt_rc_inc_of_spec scCast rt .small hev hram hAddr hn

theorem rt_rc_inc_m_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr n : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcIncMName [cellPtrOf .medium addr, .field (n : F)]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) (hn : n < rcLimit) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ st', st.rcInc (.ptr a) n = some st' ∧
        RcIncFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  rt_rc_inc_of_spec scCast rt .medium hev hram hAddr hn

theorem rt_rc_inc_l_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr n : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcIncLName [cellPtrOf .large addr, .field (n : F)]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) (hn : n < rcLimit) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ st', st.rcInc (.ptr a) n = some st' ∧
        RcIncFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  rt_rc_inc_of_spec scCast rt .large hev hram hAddr hn

/-- 1b. Backward spec for dedicated 4-col `rt_rc_inc_a(p, n)`:
increments the live `ArrCell`'s exact RC at `cellAddr a = some addr` via `p_add31`. -/
theorem rt_rc_inc_a_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr n : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcIncAName [arrCellPtr addr, .field (n : F)]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) (hn : n < rcLimit) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ st', st.rcInc (.ptr a) n = some st' ∧
        RcIncFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasRcIncA hev
  simp only [fn_rc_inc_a, MutExpr.map, MutPattern.map, letE, seqE, varE,
    arrCellLiveE, unitE, pArrCellLive, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right] at hfnBody
  obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hmatchRc⟩ :=
    evalExpr_letArrCellLive_read_inv hfnBody rfl
  obtain ⟨rc, len, base, cap, pb, hstCell, haLt, hClassA, hRcPos, hRcLt, hCtor,
    hLenPos, hLenLeCap, hCapLt, hFieldsLen, hBaseEnd, hcvEq, hElems, hSlots⟩ :=
    ramRel_get_live_arrCell hram hAddr hgetCell htyCell
  simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
  obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
  cases hmatchRc with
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
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvN rfl
    rcases midAdd with ⟨hMid, rMid⟩
    obtain ⟨hhMid, hrMid, hsumLt, hresAdd⟩ :=
      PrimSpec.p_add31_sound rt.hasPrims scCast hRcLt hn hfnAdd
    subst hMid rMid vRc1
    obtain ⟨vLive, _, hMid2, rMid2, hvLive, _, _, _, rfl, hfin⟩ :=
      evalExpr_write_arrCellPtr_inv hwriteP rfl
    obtain ⟨v1, vL, vD, _, _, hv1, hvL, hvD, rfl⟩ := evalExpr_construct3_inv hvLive
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
    obtain ⟨rfl, hmid2⟩ := evalExpr_var_eq hvD rfl
    cases hmid2; cases hfin
    have hrcNe0 : rc ≠ 0 := by omega
    have hrc1Pos : 1 ≤ rc + n := by omega
    have haddrLt : addr < ram.length := ramRel_addr_lt_ram hram hAddr
    let st' : PhysState := { st with cells := st.cells.set a (.live (rc + n) pb) }
    let ramNext := ram.set addr
      (.construct arrCellEnumName "Live"
        [.field ((rc + n : Nat) : F), .field (len : F), .mutSlice valTy base cap])
    have hram' : RamRel ctors st' cellAddr cellClass ramNext :=
      ramRel_set_arrCell_same_slice hram hAddr hClassA hgetCell hrc1Pos hsumLt hCtor
        hLenPos hLenLeCap hCapLt hFieldsLen hBaseEnd hElems hSlots
    have hframe : RcIncFrame st st' cellAddr ram ramNext := by
      refine ⟨by simp [st'], RamHeadersOnly.set_cell cellAddr ram _ hAddr, ?_, ?_, ?_⟩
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
        · rintro ⟨rc', addr', pb', rcF, lenF, hb, hAddr', hst', hka, hrg'⟩
          simp only [st', List.length_set] at hb
          by_cases hba : b = a
          · subst hba
            rw [hAddr] at hAddr'; cases hAddr'
            simp only [ramNext, List.getElem?_set_self haddrLt, Option.some.injEq,
              MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hrg'
            obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hrg'
            exact ramRel_cellOwnsSlice_of_arr hram hAddr hgetCell
          · simp only [st', List.getElem?_set_ne (Ne.symm hba)] at hst'
            have haddrNe : addr ≠ addr' :=
              fun heq => hba (hram.addrInj a b addr hAddr (heq ▸ hAddr')).symm
            simp only [ramNext, List.getElem?_set_ne haddrNe] at hrg'
            exact ⟨rc', addr', pb', rcF, lenF, hb, hAddr', hst', hka, hrg'⟩
        · rintro ⟨rc', addr', pb', rcF, lenF, hb, hAddr', hst, hka, hrg⟩
          by_cases hba : b = a
          · subst hba
            rw [hAddr] at hAddr'; cases hAddr'
            rw [hgetCell] at hrg
            simp only [Option.some.injEq, MutValue.construct.injEq, List.cons.injEq,
              MutValue.mutSlice.injEq] at hrg
            obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hrg
            rw [hstCell, Option.some.injEq, PhysCell.live.injEq] at hst
            obtain ⟨_, rfl⟩ := hst
            exact ⟨rc + n, addr, pb, ((rc + n : Nat) : F), (len : F), by simp [st', haLt], hAddr,
              by simp [st', List.getElem?_set_self haLt], hka,
              by simp [ramNext, List.getElem?_set_self haddrLt]⟩
          · have haddrNe : addr ≠ addr' :=
              fun heq => hba (hram.addrInj a b addr hAddr (heq ▸ hAddr')).symm
            exact ⟨rc', addr', pb', rcF, lenF, by simp [st', hb], hAddr',
              by simp [st', List.getElem?_set_ne (Ne.symm hba), hst], hka,
              by simp [ramNext, List.getElem?_set_ne haddrNe, hrg]⟩
    exact ⟨rfl, rfl, st', by simp [st', PhysState.rcInc, hstCell, hrcNe0], hframe, hram'⟩

/-- 1c. Backward spec for 5-arm `rt_rc_inc(v, n)`:
no-op on immediates; dispatches live pointers across all 4 classes (`PA`/`PS`/`PM`/`PL`) to
`rt_rc_inc_{a,s,m,l}`. -/
theorem rt_rc_inc_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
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
  have hfnBody := evalFn_hasMutFn_inv rt.hasRcInc hev
  simp only [fn_rc_inc, MutExpr.map, MutPattern.map, varE, unitE,
    pValPA, pValPS, pValPM, pValPL, pValPtrOf, valPtrCtorOf,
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
    | @ptrArr a addr hAddr _ =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨_, _, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hbrV
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
      exact rt_rc_inc_a_spec sc rt hfn hram hAddr hn
    | @ptr a addr scP hAddr _ =>
      cases scP with
      | small =>
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        obtain ⟨_, _, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hbrV
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
        exact rt_rc_inc_s_spec sc rt hfn hram hAddr hn
      | medium =>
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        obtain ⟨_, _, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hbrV
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
        exact rt_rc_inc_m_spec sc rt hfn hram hAddr hn
      | large =>
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        obtain ⟨_, _, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hbrV
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
        exact rt_rc_inc_l_spec sc rt hfn hram hAddr hn

/-- 2. Batch increment sequencer spec (reused by `incBodyFieldsOfExpr` and `resetE`). -/
theorem rt_rc_inc_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat} {names : List String} {pvs : List PhysVal}
    {cont : MutExpr Nat} {st : PhysState} {cellAddr : Nat → Option Nat}
    {cellClass : Nat → HeapModel.SizeClass}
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
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pb : PhysBody} {mvBody : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((incBodyFieldsOfExpr sc ctors bodyVar).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hbodyVar : locals.find? (·.1 == bodyVar) = some (bodyVar, mvBody))
    (hbody : EncBody ctors cellAddr cellClass sc pb mvBody)
    (hram : RamRel ctors st cellAddr cellClass ram) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ (st₁ : PhysState),
        st.rcIncList pb.fields = some st₁ ∧
        RcIncFrame st st₁ cellAddr ram ram' ∧
        RamRel ctors st₁ cellAddr cellClass ram' := by
  rw [incBodyFieldsOfExpr_eq] at hev
  simp only [varE, MutExpr.map] at hev
  cases hbody with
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

/-! ### Mutually Recursive Leaking `rt_rc_dec`, `rt_rc_dec_{s,m,l,a}`, & `rt_arr_dec_range` via `evalFn_strong_ind` -/

private def RcDecMutualOk (ctors : List IxCC.Lam.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  (name = rtRcDecName →
    ∀ mv pv st cellAddr cellClass, args = [mv] →
      RamRel ctors st cellAddr cellClass s.2 → EncVal ctors cellAddr cellClass pv mv →
      s'.1 = s.1 ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [pv] = some st' ∧
        RcDecFrame st st' cellAddr s.2 s'.2 ∧
        RamRel ctors st' cellAddr cellClass s'.2) ∧
  (∀ sc : SizeClass, name = rtRcDecNameOf sc →
    ∀ a addr st cellAddr cellClass, args = [cellPtrOf sc addr] →
      RamRel ctors st cellAddr cellClass s.2 → cellAddr a = some addr →
      s'.1 = s.1 ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr s.2 s'.2 ∧
        RamRel ctors st' cellAddr cellClass s'.2) ∧
  (name = rtRcDecAName →
    ∀ a addr st cellAddr cellClass, args = [arrCellPtr addr] →
      RamRel ctors st cellAddr cellClass s.2 → cellAddr a = some addr →
      s'.1 = s.1 ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr s.2 s'.2 ∧
        RamRel ctors st' cellAddr cellClass s'.2) ∧
  (name = rtArrDecRangeName →
    ∀ (base cap i stop : Nat) (st : PhysState)
      (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass)
      (elems : List PhysVal),
      args = [.mutSlice valTy base cap, .field (i : F), .field (stop : F)] →
      RamRel ctors st cellAddr cellClass s.2 →
      base + cap ≤ s.2.length →
      i < rcLimit → stop < rcLimit →
      (i < stop → stop ≤ cap) →
      (∀ b addr', cellAddr b = some addr' → ¬ (base ≤ addr' ∧ addr' < base + cap)) →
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
    {locals : MutEnvironment F Nat} {names : List String} {pvs : List PhysVal}
    {cont : MutExpr Nat} {st : PhysState} {cellAddr : Nat → Option Nat}
    {cellClass : Nat → HeapModel.SizeClass}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExprWith prog (RcDecMutualOk ctors) locals
      ((seqExprs (names.map fun nm => .call rtRcDecName [varE nm]) cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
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
        | cons heNm hnil =>
          cases hnil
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case 1: `rt_rc_dec` (5-arm array/size-class dispatcher)
    intro hname mv pv st cellAddr cellClass hargs hram hv
    subst hname hargs
    obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv rt.hasRcDec hprep
    simp only [fn_rc_dec, MutExpr.map, MutPattern.map, varE, unitE,
      pValPA, pValPS, pValPM, pValPL, pValPtrOf, valPtrCtorOf,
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
      | @ptrArr a addr hAddr _ =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        cases hbrV with
        | call hargsD _ hspecD =>
          cases hargsD with
          | cons ha1 hnil =>
            cases hnil
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
            exact hspecD.2.2.1 rfl a addr st cellAddr cellClass rfl hram hAddr
      | @ptr a addr scP hAddr _ =>
        cases scP with
        | small =>
          simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
            bind, Option.bind, pure, List.append_nil] at hselV
          obtain ⟨rfl, rfl⟩ := hselV
          cases hbrV with
          | call hargsD _ hspecD =>
            cases hargsD with
            | cons ha1 hnil =>
              cases hnil
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
              exact hspecD.2.1 .small rfl a addr st cellAddr cellClass rfl hram hAddr
        | medium =>
          simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
            bind, Option.bind, pure, List.append_nil] at hselV
          obtain ⟨rfl, rfl⟩ := hselV
          cases hbrV with
          | call hargsD _ hspecD =>
            cases hargsD with
            | cons ha1 hnil =>
              cases hnil
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
              exact hspecD.2.1 .medium rfl a addr st cellAddr cellClass rfl hram hAddr
        | large =>
          simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
            bind, Option.bind, pure, List.append_nil] at hselV
          obtain ⟨rfl, rfl⟩ := hselV
          cases hbrV with
          | call hargsD _ hspecD =>
            cases hargsD with
            | cons ha1 hnil =>
              cases hnil
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
              exact hspecD.2.1 .large rfl a addr st cellAddr cellClass rfl hram hAddr
  · -- Case 2: leaking `rt_rc_dec_<sc>` (`sc ∈ {small, medium, large}`)
    intro sc hname a addr st cellAddr cellClass hargs hram hAddr
    subst hname hargs
    obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv (rt.hasRcDecOf sc) hprep
    simp only [fn_rc_dec_of, MutExpr.map, MutPattern.map, seqE, varE, litE,
      subE, cellLiveOfE, unitE, pCellLiveOf,
      List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
    obtain ⟨rcVal, bodyVal, hgetCell, htyCell, hmatchRc⟩ :=
      evalExprWith_letCellLive_read_inv hbody rfl
    obtain ⟨rc, pb, mvBody, hstCell, haLt, hClassA, hRcPos, hRcLt, hcvEq, _, hBody⟩ :=
      ramRel_get_live_cell hram hAddr hgetCell htyCell
    simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
    obtain ⟨_, _, rfl, rfl, _⟩ := hcvEq
    cases hmatchRc with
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
        rw [decBodyFieldsOfExpr_eq] at hbrRc
        simp only [varE, MutExpr.map] at hbrRc
        have hdecSub : hA = hB ∧ result = .tuple [] ∧
            ∃ fFields st₁,
              st.rcDecList fFields pb.fields = some st₁ ∧
              RcDecFrame st st₁ cellAddr rB rA ∧
              RamRel ctors st₁ cellAddr cellClass rA := by
          cases hBody with
          | shell _ _ hErased =>
            cases hbrRc with
            | matchValue hscrutB hselB hbrB =>
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
              rw [selectArm_decBodyFieldsOf_shell sc ctors] at hselB
              simp only [Option.some.injEq, Prod.mk.injEq] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              simp only [unitE, MutExpr.map, List.map_nil] at hbrB
              obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbrB.toEvalExpr
              cases hfin
              exact ⟨rfl, rfl, pb.fields.length, st, rcDecList_all_erased st pb.fields hErased,
                RcDecFrame.refl _ _ _, hram⟩
          | @ctor _ idx entry fieldVals _ _ hEntry hArityPos _ hClass hFieldsLen hFields =>
            obtain ⟨hgetCtor, _⟩ := ctorEntry?_sound hEntry
            have hmem : entry ∈ ctors := List.mem_of_getElem? hgetCtor
            have hfvLen : fieldVals.length = entry.arity :=
              hFields.length_eq.symm.trans hFieldsLen
            cases hbrRc with
            | matchValue hscrutB hselB hbrB =>
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
              rw [selectArm_decBodyFieldsOf_ctor sc ctors hmem hArityPos hClass hfvLen] at hselB
              simp only [Option.some.injEq, Prod.mk.injEq] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              have hvals := forall₂_lookup_of_zip_append
                (rest := [("rc", .field ((1 : Nat) : F)),
                  ("body", .construct (objBodyEnumNameOf sc) (arityCtorName entry.arity)
                    (.field (idx : F) :: fieldVals)),
                  ("p", cellPtrOf sc addr)])
                (fieldPatNames_nodup entry.arity) (by simp [hfvLen]) hFields
              obtain ⟨fFields, st₁, ram₁, hdecFields, hf₁, hram₁, hcont⟩ :=
                evalExprWith_rcDecList hbrB hram hvals
              simp only [unitE, MutExpr.map, List.map_nil] at hcont
              obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hcont.toEvalExpr
              cases hfin
              exact ⟨rfl, rfl, fFields, st₁, hdecFields, hf₁, hram₁⟩
        obtain ⟨rfl, rfl, fFields, st₁, hdecFields, hf₁, hram₁⟩ := hdecSub
        refine ⟨rfl, rfl, fFields + 1, st₁, ?_, hf₁, hram₁⟩
        simp [PhysState.rcDecList, hstCell, hdecFields]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hselRc
        simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
        obtain ⟨rfl, rfl⟩ := hselRc
        have hrcNe0 : rc ≠ 0 := by omega
        have hrcNe1 : rc ≠ 1 := fun heq => h1 (by rw [heq])
        have hNeArr : pb.ctor.key ≠ .arr := encBody_ne_arr hBody
        obtain ⟨vLive, _, hMid2, rMid2, hvLive, _, _, _, rfl, hfin⟩ :=
          evalExpr_write_cellPtr_inv hbrRc.toEvalExpr rfl
        obtain ⟨vSub, vBody, _, hvSub, hvBody, rfl⟩ := evalExpr_construct2_inv hvLive
        obtain ⟨xRc, x1, _, hxRc, hx1, hop⟩ := evalExpr_binary_inv hvSub
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxRc rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx1
        simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
        obtain ⟨hvBodyEq, hmid2⟩ := evalExpr_var_eq hvBody rfl
        subst vBody; cases hmid2; cases hfin
        rw [nat_cast_sub_one (by omega)]
        let st' : PhysState := { st with cells := st.cells.set a (.live (rc - 1) pb) }
        let ramNext := rB.set addr
          (.construct (cellEnumNameOf sc) "Live" [.field ((rc - 1 : Nat) : F), bodyVal])
        have hram' : RamRel ctors st' cellAddr cellClass ramNext :=
          ramRel_set_cell_same_body hram hAddr hClassA (by omega) (by omega) hBody
        have hsub : ∀ x b c, CellOwnsSlice st' cellAddr ramNext x b c →
            CellOwnsSlice st cellAddr rB x b c := by
          rintro x b c ⟨rc', addr', pb', rcF, lenF, hx, hAddr', hst', hka, hrg'⟩
          simp only [st', List.length_set] at hx
          by_cases hxa : x = a
          · subst hxa
            simp only [st', List.getElem?_set_self haLt, Option.some.injEq,
              PhysCell.live.injEq] at hst'
            obtain ⟨_, rfl⟩ := hst'
            exact absurd hka hNeArr
          · simp only [st', List.getElem?_set_ne (Ne.symm hxa)] at hst'
            have haddrNe : addr ≠ addr' :=
              fun heq => hxa (hram.addrInj a x addr hAddr (heq ▸ hAddr')).symm
            simp only [ramNext, List.getElem?_set_ne haddrNe] at hrg'
            exact ⟨rc', addr', pb', rcF, lenF, hx, hAddr', hst', hka, hrg'⟩
        refine ⟨rfl, rfl, 1, st', ?_, ⟨by simp [st'],
          RamHeadersOnly.set_cell cellAddr rB _ hAddr, hsub⟩, hram'⟩
        simp [st', PhysState.rcDecList, hstCell, hrcNe0, hrcNe1]
  · -- Case 3: leaking `rt_rc_dec_a` (dedicated 4-col `ArrCell`)
    intro hname a addr st cellAddr cellClass hargs hram hAddr
    subst hname hargs
    obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv rt.hasRcDecA hprep
    simp only [fn_rc_dec_a, MutExpr.map, MutPattern.map, seqE, varE, litE,
      subE, arrCellLiveE, unitE, pArrCellLive,
      List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
    obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hmatchRc⟩ :=
      evalExprWith_letArrCellLive_read_inv hbody rfl
    obtain ⟨rc, len, base, cap, pb, hstCell, haLt, hClassA, hRcPos, hRcLt, hCtor,
      hLenPos, hLenLeCap, hCapLt, hFieldsLen, hBaseEnd, hcvEq, hElems, hSlots⟩ :=
      ramRel_get_live_arrCell hram hAddr hgetCell htyCell
    simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
    obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
    cases hmatchRc with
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
        cases hbrRc with
        | call hargsR _ hspecR =>
          cases hargsR with
          | cons ha1 hr1 =>
            cases hr1 with
            | cons ha2 hr2 =>
              cases hr2 with
              | cons ha3 hnil =>
                cases hnil
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ha2.toEvalExpr
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha3.toEvalExpr rfl
                have hoA := ramRel_cellOwnsSlice_of_arr hram hAddr hgetCell
                obtain ⟨rfl, rfl, fFields, st₁, hdecFields, hf₁, hram₁⟩ :=
                  hspecR.2.2.2 rfl base cap 0 len st cellAddr cellClass pb.fields
                    rfl hram hBaseEnd (by unfold rcLimit; omega) (by omega)
                    (fun _ => hLenLeCap) (hram.sliceNoCell a base cap hoA) (by omega)
                    (fun k hk => by simpa using hElems k (by omega))
                refine ⟨rfl, rfl, fFields + 1, st₁, ?_, hf₁, hram₁⟩
                simp [PhysState.rcDecList, hstCell, hdecFields]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hselRc
        simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
        obtain ⟨rfl, rfl⟩ := hselRc
        have hrcNe0 : rc ≠ 0 := by omega
        have hrcNe1 : rc ≠ 1 := fun heq => h1 (by rw [heq])
        have haddrLt : addr < rB.length := ramRel_addr_lt_ram hram hAddr
        obtain ⟨vLive, _, hMid2, rMid2, hvLive, _, _, _, rfl, hfin⟩ :=
          evalExpr_write_arrCellPtr_inv hbrRc.toEvalExpr rfl
        obtain ⟨vSub, vL, vD, _, _, hvSub, hvL, hvD, rfl⟩ := evalExpr_construct3_inv hvLive
        obtain ⟨xRc, x1, _, hxRc, hx1, hop⟩ := evalExpr_binary_inv hvSub
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxRc rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx1
        simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
        obtain ⟨rfl, hmid2⟩ := evalExpr_var_eq hvD rfl
        cases hmid2; cases hfin
        rw [nat_cast_sub_one (by omega)]
        let st' : PhysState := { st with cells := st.cells.set a (.live (rc - 1) pb) }
        let ramNext := rB.set addr
          (.construct arrCellEnumName "Live"
            [.field ((rc - 1 : Nat) : F), .field (len : F), .mutSlice valTy base cap])
        have hram' : RamRel ctors st' cellAddr cellClass ramNext :=
          ramRel_set_arrCell_same_slice hram hAddr hClassA hgetCell (by omega) (by omega) hCtor
            hLenPos hLenLeCap hCapLt hFieldsLen hBaseEnd hElems hSlots
        have hsub : ∀ x b c, CellOwnsSlice st' cellAddr ramNext x b c →
            CellOwnsSlice st cellAddr rB x b c := by
          rintro x b c ⟨rc', addr', pb', rcF, lenF, hx, hAddr', hst', hka, hrg'⟩
          simp only [st', List.length_set] at hx
          by_cases hxa : x = a
          · subst hxa
            rw [hAddr] at hAddr'; cases hAddr'
            simp only [ramNext, List.getElem?_set_self haddrLt, Option.some.injEq,
              MutValue.construct.injEq, List.cons.injEq, MutValue.mutSlice.injEq] at hrg'
            obtain ⟨_, _, _, _, ⟨_, rfl, rfl⟩, _⟩ := hrg'
            exact ramRel_cellOwnsSlice_of_arr hram hAddr hgetCell
          · simp only [st', List.getElem?_set_ne (Ne.symm hxa)] at hst'
            have haddrNe : addr ≠ addr' :=
              fun heq => hxa (hram.addrInj a x addr hAddr (heq ▸ hAddr')).symm
            simp only [ramNext, List.getElem?_set_ne haddrNe] at hrg'
            exact ⟨rc', addr', pb', rcF, lenF, hx, hAddr', hst', hka, hrg'⟩
        refine ⟨rfl, rfl, 1, st', ?_, ⟨by simp [st'],
          RamHeadersOnly.set_cell cellAddr rB _ hAddr, hsub⟩, hram'⟩
        simp [st', PhysState.rcDecList, hstCell, hrcNe0, hrcNe1]
  · -- Case 4: `rt_arr_dec_range`
    intro hname base cap i stop st cellAddr cellClass elems hargs hram hBaseEnd
      hiLt hstopLt hstopCap hNoCell helLen hElems
    subst hname hargs
    obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv rt.hasArrDecRange hprep
    simp only [fn_arr_dec_range, MutExpr.map, MutPattern.map, letE, seqE,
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
                | cons hd1 hnil =>
                  cases hnil
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hd1.toEvalExpr rfl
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
                        | cons hr3 hnil =>
                          cases hnil
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr1.toEvalExpr rfl
                          obtain ⟨x1, x2, _, hx1, hx2, hop⟩ := evalExpr_binary_inv hr2.toEvalExpr
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
                          simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hr3.toEvalExpr rfl
                          have haddEq : (i : F) + ((1 : Nat) : F) = ((i + 1 : Nat) : F) := by
                            push_cast; ring
                          rw [haddEq] at hspecRec
                          have hsliceEq := hf₁.2.1.slice_eq hNoCell
                          obtain ⟨hAeq, hResEq, f2, st₂, hdec2, hf₂, hram₂⟩ :=
                            hspecRec.2.2.2 rfl base cap (i + 1) stop st₁ cellAddr cellClass es
                              rfl hram₁ (by rw [hf₁.2.1.1]; exact hBaseEnd)
                              (by omega) hstopLt (fun _ => hstopCap hilt) hNoCell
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

/-- 3a. Backward spec for per-size-class leaking `rt_rc_dec_<sc>(p)`. -/
theorem rt_rc_dec_of_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog (rtRcDecNameOf sc) [cellPtrOf sc addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  (rcDecMutual_all scCast rt hev).2.1 sc rfl a addr st cellAddr cellClass rfl hram hAddr

theorem rt_rc_dec_s_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecSName [cellPtrOf .small addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  rt_rc_dec_of_spec scCast rt .small hev hram hAddr

theorem rt_rc_dec_m_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecMName [cellPtrOf .medium addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  rt_rc_dec_of_spec scCast rt .medium hev hram hAddr

theorem rt_rc_dec_l_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecLName [cellPtrOf .large addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  rt_rc_dec_of_spec scCast rt .large hev hram hAddr

/-- 3b. Backward spec for dedicated 4-col leaking `rt_rc_dec_a(p)`. -/
theorem rt_rc_dec_a_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecAName [arrCellPtr addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [.ptr a] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  (rcDecMutual_all scCast rt hev).2.2.1 rfl a addr st cellAddr cellClass rfl hram hAddr

/-- 3c. Backward spec for 5-arm recursive leaking `rt_rc_dec(v)` across all 4 classes. -/
theorem rt_rc_dec_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecName [mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hv : EncVal ctors cellAddr cellClass pv mv) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [pv] = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  (rcDecMutual_all sc rt hev).1 rfl mv pv st cellAddr cellClass rfl hram hv

/-- 4. Backward spec for `rt_arr_dec_range(data, i, stop)`. -/
theorem rt_arr_dec_range_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {base cap i stop : Nat} {elems : List PhysVal}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrDecRangeName
      [.mutSlice valTy base cap, .field (i : F), .field (stop : F)]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hBaseEnd : base + cap ≤ ram.length)
    (hiLt : i < rcLimit) (hstopLt : stop < rcLimit) (hstopCap : i < stop → stop ≤ cap)
    (hNoCell : ∀ b addr', cellAddr b = some addr' → ¬ (base ≤ addr' ∧ addr' < base + cap))
    (helLen : elems.length = stop - i)
    (hElems : ∀ k (hk : k < stop - i),
      ∃ v, ram[base + (i + k)]? = some v ∧
        EncVal ctors cellAddr cellClass (elems[k]'(by omega)) v) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel elems = some st' ∧
        RcDecFrame st st' cellAddr ram ram' ∧
        RamRel ctors st' cellAddr cellClass ram' :=
  (rcDecMutual_all sc rt hev).2.2.2 rfl base cap i stop st cellAddr cellClass elems rfl hram
    hBaseEnd hiLt hstopLt hstopCap hNoCell helLen hElems

/-- Batch decrement sequencer spec (reused by `Backward.lean` for `resetE`'s `deadDecs`). -/
theorem rt_rc_dec_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat} {names : List String} {pvs : List PhysVal}
    {cont : MutExpr Nat} {st : PhysState} {cellAddr : Nat → Option Nat}
    {cellClass : Nat → HeapModel.SizeClass}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((seqExprs (names.map fun nm => .call rtRcDecName [varE nm]) cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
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
    obtain ⟨_, _, hv1, hfnDec⟩ := evalExpr_call1_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlu
    rcases mid with ⟨heap1, ram1⟩
    obtain ⟨rfl, _, f1, st1, hdec1, hf1, hram1⟩ := rt_rc_dec_spec sc rt hfnDec hram henc
    obtain ⟨f2, st2, ram2, hdecRest, hf2, hram2, hcont⟩ := ih hrest hram1
    exact ⟨f1 + f2, st2, ram2, rcDecList_append hdec1 hdecRest, hf1.trans hf2, hram2, hcont⟩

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

/-- 5. Backward spec for `rt_arr_copy_move(src, dst, i, stop, dst_off)`:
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
    obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv rt.hasArrCopyMove hprep
    simp only [fn_arr_copy_move, MutExpr.map, MutPattern.map, letE, seqE,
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
  exact hall rfl srcBase srcCap dstBase dstCap i stop dstOff rfl
    hiLt hstopLt hdstCapLt hdstLt hbounds hsrcEnd hdstEnd hdisj

private def ArrCopyIncOk (ctors : List IxCC.Lam.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = rtArrCopyIncName →
  ∀ (srcBase srcCap dstBase dstCap i stop dstOff : Nat)
    (st : PhysState) (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass)
    (elems : List PhysVal),
    args = [.mutSlice valTy srcBase srcCap, .mutSlice valTy dstBase dstCap,
            .field (i : F), .field (stop : F), .field (dstOff : F)] →
    RamRel ctors st cellAddr cellClass s.2 →
    srcBase + srcCap ≤ s.2.length →
    (∀ b addr', cellAddr b = some addr' → ¬ (srcBase ≤ addr' ∧ addr' < srcBase + srcCap)) →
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

/-- 6. Backward spec for `rt_arr_copy_inc(src, dst, i, stop, dst_off)`:
copies `src[i..stop)` into a fresh (`SliceDisjoint`) destination slice `dst[dst_off..)` while
retaining each copied element (`st.rcIncList elems`). -/
theorem rt_arr_copy_inc_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {srcBase srcCap dstBase dstCap i stop dstOff : Nat}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {elems : List PhysVal}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrCopyIncName
      [.mutSlice valTy srcBase srcCap, .mutSlice valTy dstBase dstCap,
       .field (i : F), .field (stop : F), .field (dstOff : F)]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hsrcEnd : srcBase + srcCap ≤ ram.length)
    (hsrcNoHdr : ∀ b addr', cellAddr b = some addr' →
      ¬ (srcBase ≤ addr' ∧ addr' < srcBase + srcCap))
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
      hname sB sC dB dC ii stp dO st₀ cA cC els hargs hram₀ hsEnd hsNoHdr hdDisj hdj
      hii hstp hdCLt hdO hbd helL hEls
    subst hname hargs
    rcases before' with ⟨hB, rB⟩; rcases after' with ⟨hA, rA⟩
    obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv rt.hasArrCopyInc hprep
    simp only [fn_arr_copy_inc, MutExpr.map, MutPattern.map, letE, seqE,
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
                hf1.2.1.slice_eq hsNoHdr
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
                              st1 cA cC tl rfl hram2
                              (by rw [List.length_set, hf1.2.1.1]; exact hsEnd)
                              hsNoHdr hdDisj2 hdj (by omega) hstp hdCLt (by omega)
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
                              have hneHdr : ∀ b, cA b ≠ some (dB + dO) := fun b hb =>
                                hdDisj2.2.1 b (dB + dO) hb ⟨by omega, by omega⟩
                              have hout : ¬ (dB + (dO + 1) ≤ dB + dO ∧
                                  dB + dO < dB + (dO + 1) + (stp - (ii + 1))) := by omega
                              rw [hf3.2.1.2 (dB + dO) hneHdr hout,
                                List.getElem?_set_self (by dsimp only; have := hdDisj1.1; omega),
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
  exact hall rfl srcBase srcCap dstBase dstCap i stop dstOff st cellAddr cellClass elems rfl
    hram hsrcEnd hsrcNoHdr hdstDisj hdisj hiLt hstopLt hdstCapLt hdstLt hbounds helLen hElems

/-! ### `rt_ensure_unique_{s,m,l,a}` & `rt_ensure_unique` Specs (Unboxed Pointer / `ArrVal` Returns) -/

/-- 7a. Parametric backward spec for `rt_ensure_unique_<sc>(p)` (`small`/`medium`/`large`):
returns unboxed `&mut Cell<sc>` (`cellPtrOf sc addr'`) directly (no `Val` wrapper). -/
theorem rt_ensure_unique_of_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog) (sc : SizeClass)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog (rtEnsureUniqueNameOf sc) [cellPtrOf sc addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧
      ∃ a' addr' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (.ptr a', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        cellAddr' a' = some addr' ∧
        cellClass' a' = toHeapClass sc ∧
        res = cellPtrOf sc addr' ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_hasMutFn_inv (rt.hasEnsureUniqueOf sc) hev
  simp only [fn_ensure_unique_of, MutExpr.map, MutPattern.map,
    seqE, varE, litE, subE, cellLiveOfE, pCellLiveOf,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  obtain ⟨rcVal, bodyVal, hgetCell, htyCell, hmatchRc⟩ :=
    evalExpr_letCellLive_read_inv hfnBody rfl
  obtain ⟨rc, pb, mvBody, hstCell, haLt, hClassA, hRcPos, hRcLt, hcvEq, _, hBody⟩ :=
    ramRel_get_live_cell hram hAddr hgetCell htyCell
  simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
  obtain ⟨_, _, rfl, rfl, _⟩ := hcvEq
  cases hmatchRc with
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
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrRc rfl
      cases hfin
      exact ⟨rfl, a, addr, st, cellAddr, cellClass,
        by simp [PhysState.ensureUnique, hstCell], .refl _ _, hAddr, hClassA, rfl, hram⟩
    · have hne1 : ((1 : Nat) : F) ≠ (rc : F) := by
        intro h1; have := (smallCast_rc_eq_one scCast hRcLt).mp h1; omega
      have hrcGe2 : 2 ≤ rc := by omega
      have hrcNe0 : rc ≠ 0 := by omega
      simp only [selectArm, MutPattern.bindings] at hselRc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
        ite_eq_right_of_eq_false _ _ (eq_false hne1)] at hselRc
      simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
      obtain ⟨rfl, rfl⟩ := hselRc
      -- Write-first: `p := Cell<sc>::Live(rc - 1, body)`
      obtain ⟨_, midW, hwriteP, hrest1⟩ := evalExpr_seq_inv hbrRc
      obtain ⟨vLive, _, hMidW, rMidW, hvLive, _, _, _, _, hmidW⟩ :=
        evalExpr_write_cellPtr_inv hwriteP rfl
      obtain ⟨vSub, vBodyW, _, hvSub, hvBodyW, rfl⟩ := evalExpr_construct2_inv hvLive
      obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hvSub
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
      simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
      obtain ⟨hvBodyWEq, hmidW0⟩ := evalExpr_var_eq hvBodyW rfl
      subst vBodyW; cases hmidW0; rw [hmidW] at hrest1
      rw [nat_cast_sub_one (by omega)] at hrest1
      let st1 : PhysState := { st with cells := st.cells.set a (.live (rc - 1) pb) }
      let ram1 := ram.set addr
        (.construct (cellEnumNameOf sc) "Live" [.field ((rc - 1 : Nat) : F), bodyVal])
      have hram1 : RamRel ctors st1 cellAddr cellClass ram1 :=
        ramRel_set_cell_same_body hram hAddr hClassA (by omega) (by omega) hBody
      obtain ⟨_, midInc, hincE, hallocE⟩ := evalExpr_seq_inv hrest1
      rcases midInc with ⟨h2, r2⟩
      obtain ⟨rfl, _, st2, hincFields, _, hram2⟩ :=
        incBodyFieldsOfExpr_spec scCast rt hincE rfl hBody hram1
      obtain ⟨mvNew, hMidA, rMidA, hmvNew, rfl, hfin⟩ :=
        evalExpr_alloc_cellLive_inv hallocE
      obtain ⟨hmvEq, hmidA⟩ := evalExpr_var_eq hmvNew rfl
      subst mvNew; cases hmidA; cases hfin
      have halloc := ramRel_allocCell hram2 hBody
      cases hst3 : st2.allocCell pb with
      | mk aNew st3 =>
        rw [hst3] at halloc
        obtain ⟨hext, hNewAddr, hNewClass, _, _, _, hram3⟩ := halloc
        have haNew : st2.cells.length = aNew := (Prod.mk.inj hst3).1
        refine ⟨rfl, aNew, r2.length, st3, _, _, ?_, hext, hNewAddr, hNewClass, rfl, hram3⟩
        simp [PhysState.ensureUnique, hstCell, hrcNe0, hrc1, st1, hincFields, hst3, haNew]

/-- 7b. Backward spec for `rt_ensure_unique_s(p)`. -/
theorem rt_ensure_unique_s_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueSName [cellPtrOf .small addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧
      ∃ a' addr' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (.ptr a', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        cellAddr' a' = some addr' ∧
        cellClass' a' = toHeapClass .small ∧
        res = cellPtrOf .small addr' ∧
        RamRel ctors st' cellAddr' cellClass' ram' :=
  rt_ensure_unique_of_spec sc rt .small hev hram hAddr

/-- 7c. Backward spec for `rt_ensure_unique_m(p)`. -/
theorem rt_ensure_unique_m_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueMName [cellPtrOf .medium addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧
      ∃ a' addr' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (.ptr a', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        cellAddr' a' = some addr' ∧
        cellClass' a' = toHeapClass .medium ∧
        res = cellPtrOf .medium addr' ∧
        RamRel ctors st' cellAddr' cellClass' ram' :=
  rt_ensure_unique_of_spec sc rt .medium hev hram hAddr

/-- 7d. Backward spec for `rt_ensure_unique_l(p)`. -/
theorem rt_ensure_unique_l_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueLName [cellPtrOf .large addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧
      ∃ a' addr' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (.ptr a', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        cellAddr' a' = some addr' ∧
        cellClass' a' = toHeapClass .large ∧
        res = cellPtrOf .large addr' ∧
        RamRel ctors st' cellAddr' cellClass' ram' :=
  rt_ensure_unique_of_spec sc rt .large hev hram hAddr

/-- 7e. Backward spec for `rt_ensure_unique_a(p)` (dedicated 4-col `ArrCell` returning
`ArrVal::Some(arrCellPtr addr')`). -/
theorem rt_ensure_unique_a_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a addr : Nat} {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueAName [arrCellPtr addr]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddr : cellAddr a = some addr) :
    heap' = heap ∧
      ∃ a' addr' st' cellAddr' cellClass',
        st.ensureUnique (.ptr a) = some (.ptr a', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        cellAddr' a' = some addr' ∧
        cellClass' a' = .arr ∧
        res = .construct arrValEnumName "Some" [arrCellPtr addr'] ∧
        EncArrVal cellAddr' cellClass' (.ptr a') res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasEnsureUniqueA hev
  simp only [fn_ensure_unique_a, MutExpr.map, MutPattern.map, letE, seqE,
    varE, litE, subE, arrCellLiveE, arrValSomeE, valEE, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hmatchRc⟩ :=
    evalExpr_letArrCellLive_read_inv hfnBody rfl
  obtain ⟨rc, len, base, cap, pb, hstCell, _, hClassA, hRcPos, hRcLt, hCtor, hLenPos, hLenLeCap,
    hCapLt, hFieldsLen, hBaseEnd, hcvEq, hElems, hSlots⟩ :=
    ramRel_get_live_arrCell hram hAddr hgetCell htyCell
  simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
  obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
  cases hmatchRc with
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
      exact ⟨rfl, a, addr, st, cellAddr, cellClass,
        by simp [PhysState.ensureUnique, hstCell], .refl _ _, hAddr, hClassA, rfl,
        .some hAddr hClassA, hram⟩
    · have hne1 : ((1 : Nat) : F) ≠ (rc : F) := by
        intro h1; have := (smallCast_rc_eq_one sc hRcLt).mp h1; omega
      have hrcGe2 : 2 ≤ rc := by omega
      have hrcNe0 : rc ≠ 0 := by omega
      simp only [selectArm, MutPattern.bindings] at hselRc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
        ite_eq_right_of_eq_false _ _ (eq_false hne1)] at hselRc
      simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
      obtain ⟨rfl, rfl⟩ := hselRc
      -- Write-first: `p := ArrCell::Live(rc - 1, len, data)` before cloning elements
      obtain ⟨_, midW, hwriteP, hrest0⟩ := evalExpr_seq_inv hbrRc
      obtain ⟨vLive, _, hMidW, rMidW, hvLive, _, _, _, _, hmidW⟩ :=
        evalExpr_write_arrCellPtr_inv hwriteP rfl
      obtain ⟨vSub, vLenW, vDataW, _, _, hvSub, hvLenW, hvDataW, rfl⟩ :=
        evalExpr_construct3_inv hvLive
      obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hvSub
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
      simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLenW rfl
      obtain ⟨rfl, hmidW0⟩ := evalExpr_var_eq hvDataW rfl
      cases hmidW0; rw [hmidW] at hrest0
      rw [nat_cast_sub_one (by omega)] at hrest0
      let st1 : PhysState := { st with cells := st.cells.set a (.live (rc - 1) pb) }
      let ram1 := ram.set addr (.construct arrCellEnumName "Live"
        [.field ((rc - 1 : Nat) : F), .field (len : F), .mutSlice valTy base cap])
      change EvalExpr _ _ _ (heap, ram1) _ _ at hrest0
      have hram1 : RamRel ctors st1 cellAddr cellClass ram1 :=
        ramRel_set_arrCell_same_slice hram hAddr hClassA hgetCell (by omega) (by omega)
          hCtor hLenPos hLenLeCap hCapLt hFieldsLen hBaseEnd hElems hSlots
      have hoA := ramRel_cellOwnsSlice_of_arr hram hAddr hgetCell
      have hNoHdr := hram.sliceNoCell a base cap hoA
      have hram1Src : ∀ j < cap, ram1[base + j]? = ram[base + j]? := by
        intro j hj
        have hne : addr ≠ base + j := fun heq => hNoHdr a addr hAddr ⟨by omega, by omega⟩
        exact List.getElem?_set_ne hne
      obtain ⟨vNewData, midAlloc, hallocSlice, hrest1⟩ := evalExpr_letBind_inv hrest0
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
      have ⟨hram2, hdisj2⟩ := ramRel_allocSlice hram1 (.construct valEnumName "E" []) len
      obtain ⟨_, midCopy, hcallCopy, hrest2⟩ := evalExpr_seq_inv hrest1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, hfnCopy⟩ :=
        evalExpr_call5_inv hcallCopy
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv h3
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h4 rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv h5
      rcases midCopy with ⟨heap3, ram3⟩
      have hBaseEnd1 : base + cap ≤ ram1.length := by simpa [ram1] using hBaseEnd
      obtain ⟨rfl, _, st2, hincFields, hfCopy, hram3, hdisj3, hcopied⟩ :=
        rt_arr_copy_inc_spec sc rt hfnCopy hram2
          (by simp; omega) hNoHdr hdisj2 (Or.inl hBaseEnd1)
          (by unfold rcLimit; omega) (by omega) (by omega)
          (by unfold rcLimit; omega)
          (fun _ => ⟨hLenLeCap, by omega⟩) (by omega)
          (fun k hk => by
            obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems k (by omega)
            refine ⟨vk, ?_, hvkEnc⟩
            rw [Nat.zero_add, List.getElem?_append_left (by omega), hram1Src k (by omega)]
            exact hvkGet)
      obtain ⟨lenVal', dataVal', mid1, hMidA, rMidA, hlen', hdata', rfl, hfin⟩ :=
        evalExpr_arrValSome_alloc_arrCellLive_inv hrest2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlen' rfl
      obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hdata' rfl
      cases hmidA; cases hfin
      have hpbEq : physArrBody pb.fields = pb := by
        cases pb with | mk pc pfs => simp [physArrBody] at hCtor hFieldsLen ⊢; rw [hCtor, hFieldsLen]
      have halloc := ramRel_allocArrCell hram3 hdisj3 hLenPos (le_refl len) (by omega) hFieldsLen
        (fun j hj => by
          obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j hj
          refine ⟨vj, ?_, hvjEnc⟩
          have hcp := hcopied j (by omega)
          simp only [Nat.zero_add] at hcp
          rw [hcp, List.getElem?_append_left (by omega), hram1Src j (by omega)]
          exact hvjGet)
        (fun j hj1 hj2 => by omega)
      rw [hpbEq] at halloc
      cases hst3 : st2.allocCell pb with
      | mk aNew st3 =>
        rw [hst3] at halloc
        obtain ⟨hext, hNewAddr, hNewClass, hencArrRes, _, _, hram4⟩ := halloc
        have haNew : st2.cells.length = aNew := (Prod.mk.inj hst3).1
        refine ⟨rfl, aNew, ram3.length, st3, _, _, ?_, hext, hNewAddr, hNewClass, rfl,
          hencArrRes, hram4⟩
        simp [PhysState.ensureUnique, hstCell, hrcNe0, hrc1, st1, hincFields, hst3, haNew]

/-- 7. Backward spec for `rt_ensure_unique(v)` 5-arm dispatcher across `PA`, `PS`, `PM`, `PL`,
and immediates, matching `HeapModel.PhysState.ensureUnique`. -/
theorem rt_ensure_unique_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pv : PhysVal} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueName [mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (henc : EncVal ctors cellAddr cellClass pv mv) :
    heap' = heap ∧
      ∃ pv' st' cellAddr' cellClass',
        st.ensureUnique pv = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasEnsureUnique hev
  simp only [fn_ensure_unique, MutExpr.map, MutPattern.map, varE,
    pValPA, pValPS, pValPM, pValPL, pValPtrOf, valPtrCtorOf,
    pArrVal0, pArrValSome, valArr0E, valPAE, valPSE, valPME, valPLE, valPtrOfE,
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
    | @ptrArr a addr hAddr hClass =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      cases hbrV with
      | matchValue hcallA hselA hbrA =>
        rename_i _ midA _ _
        obtain ⟨_, _, hvP, hfnU⟩ := evalExpr_call1_inv hcallA
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        rcases midA with ⟨hA', rA'⟩
        obtain ⟨rfl, a', addr', st', cellAddr', cellClass', heu, hext, hAddr', hClass',
          rfl, _, hram'⟩ := rt_ensure_unique_a_spec sc rt hfnU hram hAddr
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        obtain ⟨vQ, hvQ, rfl⟩ := evalExpr_construct1_inv hbrA
        obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvQ rfl
        cases hfin
        exact ⟨rfl, .ptr a', st', cellAddr', cellClass', heu, hext,
          .ptrArr hAddr' hClass', hram'⟩
    | @ptr a addr scP hAddr hClass =>
      cases scP with
      | small =>
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        obtain ⟨vP, hcallU, rfl⟩ := evalExpr_construct1_inv hbrV
        obtain ⟨_, _, hvP, hfnU⟩ := evalExpr_call1_inv hcallU
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        obtain ⟨rfl, a', addr', st', cellAddr', cellClass', heu, hext, hAddr', hClass',
          rfl, hram'⟩ := rt_ensure_unique_s_spec sc rt hfnU hram hAddr
        exact ⟨rfl, .ptr a', st', cellAddr', cellClass', heu, hext, .ptr hAddr' hClass', hram'⟩
      | medium =>
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        obtain ⟨vP, hcallU, rfl⟩ := evalExpr_construct1_inv hbrV
        obtain ⟨_, _, hvP, hfnU⟩ := evalExpr_call1_inv hcallU
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        obtain ⟨rfl, a', addr', st', cellAddr', cellClass', heu, hext, hAddr', hClass',
          rfl, hram'⟩ := rt_ensure_unique_m_spec sc rt hfnU hram hAddr
        exact ⟨rfl, .ptr a', st', cellAddr', cellClass', heu, hext, .ptr hAddr' hClass', hram'⟩
      | large =>
        simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselV
        obtain ⟨rfl, rfl⟩ := hselV
        obtain ⟨vP, hcallU, rfl⟩ := evalExpr_construct1_inv hbrV
        obtain ⟨_, _, hvP, hfnU⟩ := evalExpr_call1_inv hcallU
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
        obtain ⟨rfl, a', addr', st', cellAddr', cellClass', heu, hext, hAddr', hClass',
          rfl, hram'⟩ := rt_ensure_unique_l_spec sc rt hfnU hram hAddr
        exact ⟨rfl, .ptr a', st', cellAddr', cellClass', heu, hext, .ptr hAddr' hClass', hram'⟩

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
    have hbody := evalFn_hasMutFn_inv hfn hev
    simp only [fn_list_len] at hbody
    exact False.elim (trapFieldE_impossible hbody)

private def ListLenOk (ctors : List IxCC.Lam.CtorInfo)
    (nilC consC : IxCC.Fir.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = rtListLenName →
  ∀ (mvXs : MutSourceValue F) (pvXs : PhysVal) (acc : Nat)
    (st : PhysState) (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass),
    args = [mvXs, .field (acc : F)] →
    RamRel ctors st cellAddr cellClass s.2 →
    EncVal ctors cellAddr cellClass pvXs mvXs →
    PhysVal.canonicalCtor ctors pvXs →
    PhysState.canonicalCtors ctors st →
    acc < rcLimit →
    s'.1 = s.1 ∧ s'.2 = s.2 ∧
      ∃ fuel xs, PhysVal.asListAux nilC consC st fuel pvXs = some xs ∧
        acc + xs.length < rcLimit ∧ res = .field ((acc + xs.length : Nat) : F)

/-- 8. Backward spec for `rt_list_len(xs, acc)`:
returns `acc + xs.length < rcLimit` without modifying heap or RAM, and witnesses
`PhysVal.asList nilC consC st pvXs = some xs`. -/
theorem rt_list_len_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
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
    obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv rt.hasListLen hprep
    simp only [fn_list_len, MutExpr.map, MutPattern.map, letE, varE, litE,
      pValC0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf, pBodyArity,
      objBodyEnumNameOf, arityCtorName_two,
      List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
    cases hbody with
    | matchValue hscrutX hselX hbrX =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutX.toEvalExpr rfl
      cases henc₀ with
      | nat _ | erased | arr0 | ptrArr _ _ =>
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
      | @ptr a addr scP hAddr hClass =>
        cases scP with
        | medium | large =>
          simp only [valPtrCtorOf, selectArm, MutPattern.bindings] at hselX
          obtain ⟨rfl, rfl⟩ := hselX
          exact False.elim (trapFieldE_impossible hbrX.toEvalExpr)
        | small =>
          simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
            bind, Option.bind, pure, List.append_nil] at hselX
          obtain ⟨rfl, rfl⟩ := hselX
          obtain ⟨rcVal, bodyVal, hgetCell, htyCell, hmatchB⟩ :=
            evalExprWith_letCellLive_wild_read_inv (sc := .small) hbrX rfl
          obtain ⟨rc, pb, mvBody, hstCell, _, _, _, _, hcvEq, _, hBody⟩ :=
            ramRel_get_live_cell hram₀ hAddr hgetCell htyCell
          simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
          obtain ⟨_, _, rfl, rfl, _⟩ := hcvEq
          cases hmatchB with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
            cases hBody with
            | shell _ _ _ =>
              simp only [selectArm, MutPattern.bindings] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (trapFieldE_impossible hbrB.toEvalExpr)
            | @ctor _ idx entry fieldVals _ hNeArr hce har hCtorAr hClass' hfl hfields =>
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
  obtain ⟨hH, hR, fuel, xs, haux, hlt, hres⟩ :=
    hall rfl mvXs pvXs acc st cellAddr cellClass rfl hram henc hcanonV hcanonS hacc
  exact ⟨hH, hR, xs, asList_of_asListAux haux, hlt, hres⟩

private def ListFillIncOk (ctors : List IxCC.Lam.CtorInfo)
    (nilC consC : IxCC.Fir.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = rtListFillIncName →
  ∀ (mvXs : MutSourceValue F) (pvXs : PhysVal) (dstBase dstCap i : Nat)
    (st : PhysState) (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass),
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

/-- 9. Backward spec for `rt_list_fill_inc(xs, dst, i)`:
traverses boxed list `xs`, retains each element via `rt_rc_inc`, and writes elements into
a fresh (`SliceDisjoint`) slice `dst[i..)`. -/
theorem rt_list_fill_inc_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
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
    obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv rt.hasListFillInc hprep
    simp only [fn_list_fill_inc, MutExpr.map, MutPattern.map, seqE, varE, litE,
      addE, unitE, pValC0, pValPS, pValPtrOf, valPtrCtorOf, pCellLiveOf,
      pBodyArity, objBodyEnumNameOf, arityCtorName_two,
      List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
    cases hbody with
    | matchValue hscrutX hselX hbrX =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutX.toEvalExpr rfl
      cases henc₀ with
      | nat _ | erased | arr0 | ptrArr _ _ =>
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
      | @ptr a addr scP hAddr hClass =>
        cases scP with
        | medium | large =>
          simp only [valPtrCtorOf, selectArm, MutPattern.bindings] at hselX
          obtain ⟨rfl, rfl⟩ := hselX
          exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrX.toEvalExpr)
        | small =>
          simp only [valPtrCtorOf, selectArm, MutPattern.bindings, MutPattern.bindingsList,
            bind, Option.bind, pure, List.append_nil] at hselX
          obtain ⟨rfl, rfl⟩ := hselX
          obtain ⟨rcVal, bodyVal, hgetCell, htyCell, hmatchB⟩ :=
            evalExprWith_letCellLive_wild_read_inv (sc := .small) hbrX rfl
          obtain ⟨rc, pb, mvBody, hstCell, _, _, _, _, hcvEq, _, hBody⟩ :=
            ramRel_get_live_cell hram₀ hAddr hgetCell htyCell
          simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
          obtain ⟨_, _, rfl, rfl, _⟩ := hcvEq
          cases hmatchB with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
            cases hBody with
            | shell _ _ _ =>
              simp only [selectArm, MutPattern.bindings] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrB.toEvalExpr)
            | @ctor _ idx entry fieldVals _ hNeArr hce har hCtorAr hClass' hfl hfields =>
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
                                        have hneHdr : ∀ b, cA b ≠ some (dB + ii) :=
                                          fun b hb => hdDisj2.2.1 b (dB + ii) hb ⟨by omega, by omega⟩
                                        have hout : ¬ (dB + (ii + 1) ≤ dB + ii ∧
                                            dB + ii < dB + (ii + 1) + ys.length) := by omega
                                        refine ⟨vHd, ?_, hHd⟩
                                        rw [hfRec.2.1.2 (dB + ii) hneHdr hout,
                                          List.getElem?_set_self (by dsimp only; have := hdDisj1.1; omega)]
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
    (st : PhysState) (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass)
    (elems : List PhysVal),
    args = [.mutSlice valTy base cap, .field (i : F), mvAcc] →
    RamRel ctors st cellAddr cellClass s.2 →
    EncVal ctors cellAddr cellClass pvAcc mvAcc →
    base + cap ≤ s.2.length →
    (∀ b addr', cellAddr b = some addr' → ¬ (base ≤ addr' ∧ addr' < base + cap)) →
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

/-- 10. Backward spec for `rt_arr_to_list_loop(data, i, acc)`:
walks `data` backwards from `i` down to `0`, allocating `ObjBodyS::A2(consIdx, elem, acc)` cells
inline in `.small` and mirroring `HeapModel.PhysState.allocListStep` on `elems.reverse`. -/
theorem rt_arr_to_list_loop_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {base cap i : Nat} {pvAcc : PhysVal} {mvAcc : MutSourceValue F}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {elems : List PhysVal}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrToListLoopName
      [.mutSlice valTy base cap, .field (i : F), mvAcc] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencAcc : EncVal ctors cellAddr cellClass pvAcc mvAcc)
    (hBaseEnd : base + cap ≤ ram.length)
    (hNoHdr : ∀ b addr', cellAddr b = some addr' → ¬ (base ≤ addr' ∧ addr' < base + cap))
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
      [.mutSlice valTy base cap, .field (i : F), mvAcc] (heap, ram) res (heap', ram') := by
    refine evalFn_strong_ind (ArrToListLoopOk ctors consC) ?_ hev
    intro fnName fnArgs locals body before' result after' hprep hbody
      hname bB cC ii pvA mvA st₀ cA cCl els hargs hram₀ hencA hbEnd hNoH hii hiC helL hEls
    subst hname hargs
    rcases before' with ⟨hB, rB⟩; rcases after' with ⟨hA, rA⟩
    obtain ⟨rfl, rfl⟩ := prepareCall_hasMutFn_inv rt.hasArrToListLoop hprep
    simp only [fn_arr_to_list_loop, MutExpr.map, MutPattern.map, letE, seqE,
      varE, litE, subE, valPSE, valPtrOfE, valPtrCtorOf, cellLiveOfE, bodyArityE,
      objBodyEnumNameOf, arityCtorName_two, List.map_cons, List.map_nil, List.zip_cons_cons,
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
                hf1.2.1.slice_eq hNoH
              cases hrest3 with
              | @letValue _ _ _ _ _ _ midAlloc _ _ _ hallocWrap hpatAlloc hrec =>
                obtain ⟨mvCons, hMidA, rMidA, hmvCons, rfl, hmidAlloc⟩ :=
                  evalExpr_valPtr_alloc_cellLive_inv (sc := .small) hallocWrap.toEvalExpr
                obtain ⟨vIdx, vE, vA', _, _, hvIdx, hvE, hvA', rfl⟩ :=
                  evalExpr_construct3_inv hmvCons
                obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvIdx
                obtain ⟨hvEEq, rfl⟩ := evalExpr_var_eq hvE rfl
                subst vE
                obtain ⟨hvAEq, hmidA⟩ := evalExpr_var_eq hvA' rfl
                subst vA'; cases hmidA
                rcases midAlloc with ⟨h2, r2⟩
                cases hmidAlloc
                obtain ⟨eCons, hConsCe, heConsAr⟩ := hpins.hConsEntry
                let pbCons : PhysBody :=
                  { ctor := consC, fields := [els[i1]'(by omega), pvA] }
                have hBodyCons : EncBody ctors cA cCl .small pbCons
                    (.construct objBodySEnumName "A2"
                      [.field (consIdx : F), vLast, mvA]) := by
                  simpa [objBodyEnumNameOf, arityCtorName_two, heConsAr] using
                    EncBody.ctor (ctors := ctors) (cellAddr := cA) (cellClass := cCl)
                      (sc := .small) (pb := pbCons)
                      hpins.hConsNeArr hConsCe (by omega)
                      (by rw [hpins.hConsCArity, heConsAr])
                      (by rw [heConsAr]; rfl) (by simp [pbCons, heConsAr])
                      (.cons hvLastEnc (.cons hencA .nil))
                have hallocSpec := ramRel_allocCell hram1 hBodyCons
                cases hst2 : st1.allocCell pbCons with
                | mk aNode st2 =>
                  rw [hst2] at hallocSpec
                  obtain ⟨hext1, _, _, hencNode, hpres1, hnewAddr1, hram2⟩ := hallocSpec
                  simp only [MutPattern.bindings, Option.some.injEq] at hpatAlloc
                  subst hpatAlloc
                  dsimp only at hbEnd
                  have hNoH2 : ∀ b addr', Function.update cA aNode (some r1.length) b = some addr' →
                      ¬ (bB ≤ addr' ∧ addr' < bB + cC) := by
                    intro b addr' hAddr'
                    rcases hnewAddr1 b addr' hAddr' with ⟨hOld, _⟩ | ⟨_, rfl, _⟩
                    · exact hNoH b addr' hOld
                    · rw [hf1.2.1.1]; omega
                  have hr2Slice : ∀ k < cC,
                      (r1 ++ [.construct (cellEnumNameOf .small) "Live"
                        [.field ((1 : Nat) : F),
                         .construct objBodySEnumName "A2"
                           [.field (consIdx : F), vLast, mvA]]])[bB + k]? = rB[bB + k]? := by
                    intro k hk
                    rw [List.getElem?_append_left (by rw [hf1.2.1.1]; omega)]
                    exact hr1Slice k hk
                  cases hrec with
                  | call hargsRec _ hspecRec =>
                    cases hargsRec with
                    | cons ha1 hr1' =>
                      cases hr1' with
                      | cons ha2 hr2' =>
                        cases hr2' with
                        | cons ha3 hnil =>
                          cases hnil
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha1.toEvalExpr rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha2.toEvalExpr rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq ha3.toEvalExpr rfl
                          obtain ⟨hHA, pv', st', cA2, cCl2, hstepRec, hext2, hencRes, hramA⟩ :=
                            hspecRec rfl bB cC i1 (.ptr aNode) _ st2
                              (Function.update cA aNode (some r1.length))
                              (Function.update cCl aNode (toHeapClass .small))
                              (els.take i1) rfl hram2 hencNode
                              (by dsimp only; simp only [List.length_append, List.length_singleton,
                                hf1.2.1.1]; omega)
                              hNoH2 (by omega) (by omega)
                              (by simp [helL])
                              (fun k hk => by
                                obtain ⟨vk, hvkGet, hvkEnc⟩ := hEls k (by omega)
                                refine ⟨vk, ?_, by simpa using hvkEnc.mono hext1⟩
                                dsimp only
                                rw [hr2Slice k (by omega)]
                                simpa using hvkGet)
                          have haNode : st1.cells.length = aNode := (Prod.mk.inj hst2).1
                          refine ⟨hHA, pv', st', cA2, cCl2, ?_, hext1.trans hext2, hencRes, hramA⟩
                          rw [reverse_eq_cons_take_reverse helL]
                          simp [PhysState.allocListStep, hinc1, pbCons, hst2, haNode, hstepRec]
  exact hall rfl base cap i pvAcc mvAcc st cellAddr cellClass elems rfl
    hram hencAcc hBaseEnd hNoHdr hiLt hiCap helLen hElems

end ListArrayLoopSpecs

end ListArrayLoops
/-! ## 8. Dedicated `ArrVal` / `ArrCell` Array Primitive Entry Specs (All 12 `ArrOp`s) -/

section ArrOpHelpers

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

private theorem evalFn_eq_store {prog : MutProgram F} {name : String} {args : List (MutSourceValue F)}
    {s s' : MutStore F} {res : MutSourceValue F} {P : MutSourceValue F → Prop}
    (hspec : ∀ {h h' r r' v}, EvalFn prog name args (h, r) v (h', r') → h' = h ∧ r' = r ∧ P v)
    (hev : EvalFn prog name args s res s') : s' = s ∧ P res := by
  rcases s with ⟨h, r⟩; rcases s' with ⟨h', r'⟩
  obtain ⟨rfl, rfl, hp⟩ := hspec hev
  exact ⟨rfl, hp⟩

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

/-- 11. Backward spec for `rt_arr_replicate(n_lo, n_hi, v)`:
returns `ArrVal` and dispatches cleanly to `evalArr` (`n = 0`),
`simHeap_replicate_one_opt_backward` (`n = 1`), and `simHeap_replicate_opt_backward` (`2 ≤ n`). -/
theorem rt_arr_replicate_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {n : Nat} {nLo nHi : F} {pvV : PhysVal} {mvV : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrReplicateName [.field nLo, .field nHi, mvV]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hU64 : PrimSpec.U64Val nLo nHi n)
    (hencV : EncVal ctors cellAddr cellClass pvV mvV) :
    heap' = heap ∧ n < rcLimit ∧
      ∃ (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncArrVal cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' ∧
        ((n = 0 ∧ ∃ fuel, ∀ lc, st.evalArr fuel .replicate [.imm (.lit (.nat n)), pvV] lc =
            some (pv', st')) ∨
         (n = 1 ∧ ∃ a, pv' = .ptr a ∧ st.allocCell (physArrBody [pvV]) = (a, st')) ∨
         (2 ≤ n ∧ ∃ st₁ a, st.rcInc pvV (n - 1) = some st₁ ∧
           pv' = .ptr a ∧ st₁.allocCell (physArrBody (List.replicate n pvV)) = (a, st'))) := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrReplicate hev
  simp only [fn_arr_replicate, MutExpr.map, MutPattern.map, letE, seqE, varE,
    litE, subE, arrCellLiveE, arrVal0E, arrValSomeE,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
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
          obtain ⟨_, _, hvV, hfnDec⟩ := evalExpr_call1_inv hcallDec
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvV rfl
          rcases midDec with ⟨h1, r1⟩
          obtain ⟨rfl, _, fuel, st1, hdec1, _, hram1⟩ := rt_rc_dec_spec sc rt hfnDec hram hencV
          obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hretArr0
          cases hfin
          refine ⟨rfl, hnRc, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st1, cellAddr, cellClass,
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
            obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hfin⟩ :=
              evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvL
            obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
            cases hmidA; cases hfin
            have halloc := ramRel_allocArrCell hram1 hdisj1 (le_refl 1) (le_refl 1)
              (by unfold rcLimit; omega) (elems := [pvV]) rfl
              (fun j hj => by
                have hj0 : j = 0 := by omega
                subst hj0
                exact ⟨mvV, by simp, hencV⟩)
              (fun _ h1 h2 => by omega)
            cases hst' : st.allocCell (physArrBody [pvV]) with
            | mk aNew st' =>
              rw [hst'] at halloc
              obtain ⟨hext, _, _, hencRes, _, _, hram'⟩ := halloc
              exact ⟨rfl, hnRc, .ptr aNew, st', _, _, hext, hencRes, hram',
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
            obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hfin⟩ :=
              evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
            obtain ⟨hvLEq, rfl⟩ := evalExpr_var_eq hvL rfl; rw [hnLoEq] at hvLEq; subst vL
            obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
            cases hmidA; cases hfin
            have halloc := ramRel_allocArrCell hram2 hdisj2 (by omega) (le_refl n) hnRc
              (elems := List.replicate n pvV) (by simp)
              (fun j hj => by
                refine ⟨mvV, ?_, by simpa using hencV⟩
                rw [List.getElem?_append_right (by omega)]
                simp [hj])
              (fun _ h1 h2 => by omega)
            cases hst' : st1.allocCell (physArrBody (List.replicate n pvV)) with
            | mk aNew st' =>
              rw [hst'] at halloc
              obtain ⟨hext, _, _, hencRes, _, _, hram'⟩ := halloc
              exact ⟨rfl, hnRc, .ptr aNew, st', _, _, hext, hencRes, hram',
                Or.inr (Or.inr ⟨hnGe2, st1, aNew, hinc1, rfl, hst'⟩)⟩
    · simp only [selectArm, MutPattern.bindings] at hselHi
      rw [ite_eq_right_of_eq_false _ _ (eq_false hhi0)] at hselHi
      simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
      obtain ⟨rfl, rfl⟩ := hselHi
      exact False.elim (trapArrValE_impossible hbrHi)

/-- 12. Backward spec for `rt_arr_size(a)` (1-col `< 2^31` `Field` result, `EncRepVal ... .u32`). -/
theorem rt_arr_size_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvA : PhysVal} {mvA : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrSizeName [mvA] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncArrVal cellAddr cellClass pvA mvA) :
    heap' = heap ∧ ram' = ram ∧
      ∃ len, len < rcLimit ∧
        (∀ lc, st.evalArr 0 .size [pvA] lc = some (.imm (.lit (.nat len)), st)) ∧
        res = .field (len : F) ∧
        EncRepVal ctors cellAddr cellClass .u32 (.imm (.lit (.nat len))) res := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrSize hev
  simp only [fn_arr_size, MutExpr.map, MutPattern.map, varE, litE,
    pArrVal0, pArrValSome, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rfl, hfin⟩ := evalExpr_literal_inv hbrA
      cases hfin
      refine ⟨rfl, rfl, 0, by unfold rcLimit; omega, fun lc => ?_, rfl, .u32 (by omega)⟩
      simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0,
        IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList]
    | @some a addr hAddr hClass =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hretLen⟩ :=
        evalExpr_letArrCellLive_len_read_inv hbrA rfl
      obtain ⟨rc, len, base, cap, pb, hstCell, _, _, _, _, hCtor, _, hLenLeCap, hCapLt,
        hFieldsLen, _, hcvEq, _, _⟩ := ramRel_get_live_arrCell hram hAddr hgetCell htyCell
      simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
      obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hretLen rfl
      cases hfin
      have hlenRc : len < rcLimit := by omega
      refine ⟨rfl, rfl, len, hlenRc, fun lc => ?_, rfl,
        .u32 (by unfold rcLimit at hlenRc; omega)⟩
      simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
        asArr_ptr_arr hstCell hCtor, hFieldsLen, IxCC.Own.Plain.arrSig, physConsumedVals,
        PhysState.rcDecList]

/-- 13. Backward spec for `rt_arr_get_u32(a, idx)` (O(1) borrowed element read with 1-col `< 2^32`
index via `PrimSpec.p_blt31_sound_left_u32`). -/
theorem rt_arr_get_u32_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvA : PhysVal} {mvA : MutSourceValue F} {idx : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrGetU32Name [mvA, .field (idx : F)] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncArrVal cellAddr cellClass pvA mvA)
    (hidx : idx < limbLimit) :
    heap' = heap ∧ ram' = ram ∧
      ∃ pv', (∀ lc, st.evalArr 0 .get [pvA, .imm (.lit (.nat idx))] lc = some (pv', st)) ∧
        EncVal ctors cellAddr cellClass pv' res := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrGetU32 hev
  simp only [fn_arr_get_u32, MutExpr.map, MutPattern.map, varE,
    pArrValSome, pArrVal0, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      exact False.elim (trapValE_impossible hbrA)
    | @some a addr hAddr hClass =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hmatchBlt⟩ :=
        evalExpr_letArrCellLive_wild_read_inv hbrA rfl
      obtain ⟨rc, len, base, cap, pb, hstCell, _, _, _, _, hCtor, _, hLenLeCap, hCapLt,
        hFieldsLen, _, hcvEq, hElems, _⟩ := ramRel_get_live_arrCell hram hAddr hgetCell htyCell
      simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
      obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
      cases hmatchBlt with
      | matchValue hscrutBlt hselBlt hbrBlt =>
        obtain ⟨_, _, _, _, hvIdx, hvLen, hfnBlt⟩ := evalExpr_call2_inv hscrutBlt
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvIdx rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLen rfl
        obtain ⟨rfl, _, hresBlt⟩ := evalFn_eq_store
          (fun h => PrimSpec.p_blt31_sound_left_u32 rt.hasPrims sc
            (by unfold PrimSpec.limbLimit limbLimit at *; omega)
            (by unfold PrimSpec.rcLimit rcLimit at *; omega) h) hfnBlt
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
          simp only [MutValue.field.injEq] at hiEq
          have hidxNat : idxR = idx := smallCast_slice_eq_rc sc hidxB (by omega) hiEq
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

/-- 14. Backward spec for `rt_arr_get(a, i_lo, i_hi)` (O(1) borrowed element read). -/
theorem rt_arr_get_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvA : PhysVal} {mvA : MutSourceValue F} {idx : Nat} {iLo iHi : F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrGetName [mvA, .field iLo, .field iHi] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncArrVal cellAddr cellClass pvA mvA)
    (hU64 : PrimSpec.U64Val iLo iHi idx) :
    heap' = heap ∧ ram' = ram ∧
      ∃ pv', (∀ lc, st.evalArr 0 .get [pvA, .imm (.lit (.nat idx))] lc = some (pv', st)) ∧
        EncVal ctors cellAddr cellClass pv' res := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrGet hev
  simp only [fn_arr_get, MutExpr.map, MutPattern.map, varE,
    pArrValSome, pArrVal0, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      exact False.elim (trapValE_impossible hbrA)
    | @some a addr hAddr hClass =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hmatchHi⟩ :=
        evalExpr_letArrCellLive_wild_read_inv hbrA rfl
      obtain ⟨rc, len, base, cap, pb, hstCell, _, _, _, _, hCtor, _, hLenLeCap, hCapLt,
        hFieldsLen, _, hcvEq, hElems, _⟩ := ramRel_get_live_arrCell hram hAddr hgetCell htyCell
      simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
      obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
      cases hmatchHi with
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
          have hidxLimb : idx < PrimSpec.limbLimit := by unfold PrimSpec.limbLimit; omega
          have hiLoEq : iLo = (idx : F) := by
            rw [hU64.2.1, Nat.mod_eq_of_lt (by unfold PrimSpec.limbLimit at *; omega)]
          cases hbrHi with
          | matchValue hscrutBlt hselBlt hbrBlt =>
            obtain ⟨_, _, _, _, hvLo, hvLen, hfnBlt⟩ := evalExpr_call2_inv hscrutBlt
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLen rfl
            rw [hiLoEq] at hfnBlt
            obtain ⟨rfl, _, hresBlt⟩ := evalFn_eq_store
              (fun h => PrimSpec.p_blt31_sound_left_u32 rt.hasPrims sc hidxLimb
                (by unfold PrimSpec.rcLimit rcLimit at *; omega) h) hfnBlt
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

/-- 15. Backward spec for `rt_arr_set(a, i_lo, i_hi, v)`:
returns `ArrVal` and dispatches to `evalArr` (unique in-place `rc = 1`) and
`simHeap_set_cow_writeFirst_backward` (shared write-first copy-on-write `rc ≥ 2`). -/
theorem rt_arr_set_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvA pvV : PhysVal} {mvA mvV : MutSourceValue F} {idx : Nat} {iLo iHi : F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrSetName [mvA, .field iLo, .field iHi, mvV]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncArrVal cellAddr cellClass pvA mvA)
    (hU64 : PrimSpec.U64Val iLo iHi idx)
    (hencV : EncVal ctors cellAddr cellClass pvV mvV) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncArrVal cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' ∧
        ((∃ fuel, ∀ lc, st.evalArr fuel .set [pvA, .imm (.lit (.nat idx)), pvV] lc =
            some (pv', st')) ∨
         (∃ (a rc aNew : Nat) (pb : PhysBody) (st₂ : PhysState),
           pvA = .ptr a ∧
           st.cells[a]? = some (PhysCell.live (rc + 2) pb) ∧ pb.ctor.key = .arr ∧
           idx < pb.fields.length ∧
           (PhysState.mk (st.cells.set a (.live (rc + 1) pb))).rcIncList
             (pb.fields.take idx ++ pb.fields.drop (idx + 1)) = some st₂ ∧
           st₂.allocCell (physArrBody (pb.fields.set idx pvV)) = (aNew, st') ∧
           pv' = .ptr aNew)) := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrSet hev
  simp only [fn_arr_set, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    addE, subE, arrCellLiveE, arrValSomeE, valEE, pArrValSome, pArrVal0, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      exact False.elim (trapArrValE_impossible hbrA)
    | @some a addr hAddr hClassA =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hmatchHi⟩ :=
        evalExpr_letArrCellLive_read_inv hbrA rfl
      obtain ⟨rc, len, base, cap, pb, hstCell, haLt, _, hRcPos, hRcLt, hCtor, hLenPos, hLenLeCap,
        hCapLt, hFieldsLen, hBaseEnd, hcvEq, hElems, hSlots⟩ :=
        ramRel_get_live_arrCell hram hAddr hgetCell htyCell
      simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
      obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
      cases hmatchHi with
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
          have hidxLimb : idx < PrimSpec.limbLimit := by unfold PrimSpec.limbLimit; omega
          have hiLoEq : iLo = (idx : F) := by
            rw [hU64.2.1, Nat.mod_eq_of_lt (by unfold PrimSpec.limbLimit at *; omega)]
          cases hbrHi with
          | matchValue hscrutBlt hselBlt hbrBlt =>
            obtain ⟨_, _, _, _, hvLo, hvLen, hfnBlt⟩ := evalExpr_call2_inv hscrutBlt
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLen rfl
            rw [hiLoEq] at hfnBlt
            obtain ⟨rfl, _, hresBlt⟩ := evalFn_eq_store
              (fun h => PrimSpec.p_blt31_sound_left_u32 rt.hasPrims sc hidxLimb
                (by unfold PrimSpec.rcLimit rcLimit at *; omega) h) hfnBlt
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
                  have hram1 : RamRel ctors
                      (st.reuseInPlace a (physArrBody (pb.fields.set idx pvV))) cellAddr cellClass
                      (ram.set (base + idx) mvV) :=
                    ramRel_arr_set_inPlace hram hAddr hClassA hgetCell hCtor hLenPos hLenLeCap
                      hCapLt hFieldsLen hBaseEnd hElems hSlots hilt hencV
                  obtain ⟨_, midDec, hcallDec, hretP⟩ := evalExpr_seq_inv hrest2
                  obtain ⟨_, _, hvOld, hfnDec⟩ := evalExpr_call1_inv hcallDec
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvOld rfl
                  rcases midDec with ⟨h2, r2⟩
                  obtain ⟨rfl, _, fuel, st2, hdecOld, _, hram2⟩ :=
                    rt_rc_dec_spec sc rt hfnDec hram1 hvOldEnc
                  obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hretP
                  obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
                  cases hfin
                  refine ⟨rfl, .ptr a, st2, cellAddr, cellClass, .refl _ _,
                    .some hAddr hClassA, hram2, Or.inl ⟨fuel, fun lc => ?_⟩⟩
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
                · -- Write-first CoW set (`rc ≥ 2`)
                  have hne1 : ((1 : Nat) : F) ≠ (rc : F) := fun h1 =>
                    hrc1 ((smallCast_rc_eq_one sc hRcLt).mp h1)
                  obtain ⟨rc', hrcEq⟩ : ∃ rc', rc = rc' + 2 := ⟨rc - 2, by omega⟩
                  simp only [selectArm, MutPattern.bindings] at hselRc
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
                    ite_eq_right_of_eq_false _ _ (eq_false hne1)] at hselRc
                  simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
                  obtain ⟨rfl, rfl⟩ := hselRc
                  have hoA := ramRel_cellOwnsSlice_of_arr hram hAddr hgetCell
                  have hNoHdr := hram.sliceNoCell a base cap hoA
                  -- Write `_p := ArrCell::Live(rc - 1, _len, _data)` first
                  obtain ⟨_, midWP, hwriteP, hrest0⟩ := evalExpr_seq_inv hbrRc
                  obtain ⟨vLive, _, hMidWP, rMidWP, hvLive, _, _, _, _, hmidWP⟩ :=
                    evalExpr_write_arrCellPtr_inv hwriteP rfl
                  obtain ⟨vSub, vLenW, vDataW, _, _, hvSub, hvLenW, hvDataW, rfl⟩ :=
                    evalExpr_construct3_inv hvLive
                  obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hvSub
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
                  simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLenW rfl
                  obtain ⟨rfl, hmidWP0⟩ := evalExpr_var_eq hvDataW rfl
                  cases hmidWP0; rw [hmidWP] at hrest0
                  rw [nat_cast_sub_one (by omega)] at hrest0
                  have hrcSubEq : rc - 1 = rc' + 1 := by omega
                  rw [hrcSubEq] at hrest0
                  let st0 : PhysState := ⟨st.cells.set a (.live (rc' + 1) pb)⟩
                  let ram0 := ram.set addr (.construct arrCellEnumName "Live"
                    [.field ((rc' + 1 : Nat) : F), .field (len : F), .mutSlice valTy base cap])
                  change EvalExpr _ _ _ (heap, ram0) _ _ at hrest0
                  have hram0Len : ram0.length = ram.length := by simp [ram0]
                  have hram0 : RamRel ctors st0 cellAddr cellClass ram0 :=
                    ramRel_set_arrCell_same_slice hram hAddr hClassA hgetCell
                      (by omega) (by omega) hCtor hLenPos hLenLeCap hCapLt hFieldsLen
                      hBaseEnd hElems hSlots
                  have hram0Src : ∀ j < cap, ram0[base + j]? = ram[base + j]? := by
                    intro j hj
                    have hne : addr ≠ base + j := fun heq =>
                      hNoHdr a addr hAddr ⟨by omega, by omega⟩
                    exact List.getElem?_set_ne hne
                  have hBaseEnd0 : base + cap ≤ ram0.length := by omega
                  -- Allocate new slice `_new_data`
                  obtain ⟨vNewData, midAlloc, hallocSlice, hrest1⟩ :=
                    evalExpr_letBind_inv hrest0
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
                    ramRel_allocSlice hram0 (.construct valEnumName "E" []) len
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
                      sc rt hfnC1 hram1 (by simp; omega)
                      hNoHdr hdisj1 (Or.inl hBaseEnd0)
                      (by unfold rcLimit; omega) (by omega) (by omega)
                      (by unfold rcLimit; omega)
                      (fun _ => ⟨by omega, by omega⟩)
                      (by simp [List.length_take, hFieldsLen]; omega)
                      (fun k hk => by
                        obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems k (by omega)
                        refine ⟨vk, ?_, by simpa using hvkEnc⟩
                        rw [Nat.zero_add, List.getElem?_append_left (by omega),
                          hram0Src k (by omega)]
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
                    have hneH' : ∀ b, cellAddr b ≠ some (base + j) :=
                      fun b hb => hNoHdr b (base + j) hb ⟨by omega, by omega⟩
                    have hout' : ¬ (ram0.length + 0 ≤ base + j ∧
                        base + j < ram0.length + 0 + (idx - 0)) := by omega
                    rw [hfC1.2.1.2 (base + j) hneH' hout',
                      List.getElem?_append_left (by omega), hram0Src j hj]
                  obtain ⟨rfl, _, st2, hincDrop, hfC2, hramC2, hdisjC2, hcp2⟩ :=
                    rt_arr_copy_inc_spec (elems := pb.fields.drop (idx + 1))
                      sc rt hfnC2 hramC1
                      (by rw [hfC1.2.1.1]; simp; omega)
                      hNoHdr hdisjC1 (Or.inl hBaseEnd0)
                      (by omega) (by omega) (by omega) (by omega)
                      (fun _ => ⟨hLenLeCap, by omega⟩)
                      (by simp [List.length_drop, hFieldsLen])
                      (fun k hk => by
                        obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems ((idx + 1) + k) (by omega)
                        refine ⟨vk, ?_, by simpa using hvkEnc⟩
                        rw [hrC1Src ((idx + 1) + k) (by omega)]; exact hvkGet)
                  -- Write `v` at `idx`
                  obtain ⟨_, midW, hwriteV, hcallAlloc⟩ := evalExpr_seq_inv hrest3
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
                  rw [hmidW] at hcallAlloc
                  have ⟨hramW, hdisjW⟩ :=
                    ramRel_write_fresh_slice (val := mvV) hramC2 hdisjC2 hilt
                  obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hfin⟩ :=
                    evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
                  obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
                  cases hmidA; cases hfin
                  have halloc := ramRel_allocArrCell hramW hdisjW hLenPos (le_refl len)
                    (by omega) (elems := pb.fields.set idx pvV) (by simp [hFieldsLen])
                    (fun j hj => by
                      by_cases hjEq : j = idx
                      · subst hjEq
                        refine ⟨mvV, List.getElem?_set_self (by have := hdisjC2.1; omega), ?_⟩
                        simpa using hencV
                      · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j hj
                        refine ⟨vj, ?_, by simpa [List.getElem_set_ne (Ne.symm hjEq)] using hvjEnc⟩
                        rw [List.getElem?_set_ne (by omega)]
                        by_cases hjLt : j < idx
                        · have hneH' : ∀ b, cellAddr b ≠ some (ram0.length + j) :=
                            fun b hb => hdisjC1.2.1 b (ram0.length + j) hb ⟨by omega, by omega⟩
                          have hout' : ¬ (ram0.length + (idx + 1) ≤ ram0.length + j ∧
                              ram0.length + j < ram0.length + (idx + 1) + (len - (idx + 1))) := by omega
                          rw [hfC2.2.1.2 (ram0.length + j) hneH' hout']
                          have h1 := hcp1 j (by omega)
                          simp only [Nat.zero_add] at h1
                          rw [h1, List.getElem?_append_left (by omega), hram0Src j (by omega)]
                          exact hvjGet
                        · have hgt : idx + 1 ≤ j := by omega
                          have h2 := hcp2 (j - (idx + 1)) (by omega)
                          have hidx1 : idx + 1 + (j - (idx + 1)) = j := by omega
                          rw [hidx1] at h2
                          rw [h2, hrC1Src j (by omega)]
                          exact hvjGet)
                    (fun _ h1 h2 => by omega)
                  cases hst' : st2.allocCell (physArrBody (pb.fields.set idx pvV)) with
                  | mk aNew st' =>
                    rw [hst'] at halloc
                    obtain ⟨hext, _, _, hencRes, _, _, hram'⟩ := halloc
                    refine ⟨rfl, .ptr aNew, st', _, _, hext, hencRes, hram',
                      Or.inr ⟨a, rc', aNew, pb, st2, rfl,
                        hrcEq ▸ hstCell, by simp [hCtor, IxCC.Fir.arrInfo],
                        by omega, rcIncList_append hincTake hincDrop, hst', rfl⟩⟩
            · have hdec : decide (idx < len) = false := decide_eq_false hilt
              have h1ne0 : ((1 : Nat) : F) ≠ ((0 : Nat) : F) := by simp
              simp only [hdec, PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
                selectArm, MutPattern.bindings] at hselBlt
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1ne0)] at hselBlt
              simp only [Option.some.injEq, Prod.mk.injEq] at hselBlt
              obtain ⟨rfl, rfl⟩ := hselBlt
              exact False.elim (trapArrValE_impossible hbrBlt)
        · simp only [selectArm, MutPattern.bindings] at hselHi
          rw [ite_eq_right_of_eq_false _ _ (eq_false hhi0)] at hselHi
          simp only [Option.some.injEq, Prod.mk.injEq] at hselHi
          obtain ⟨rfl, rfl⟩ := hselHi
          exact False.elim (trapArrValE_impossible hbrHi)

/-- 16. Backward spec for `rt_arr_push(a, v)`:
returns `ArrVal` and dispatches to `simHeap_push_empty_opt_backward` (`Arr0`), `evalArr`
(`rc = 1`, both in-place and 2× geometric grow), and `simHeap_push_cow_writeFirst_backward`
(write-first CoW `rc ≥ 2`). -/
theorem rt_arr_push_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvA pvV : PhysVal} {mvA mvV : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrPushName [mvA, mvV] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncArrVal cellAddr cellClass pvA mvA)
    (hencV : EncVal ctors cellAddr cellClass pvV mvV) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncArrVal cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' ∧
        ((∃ a, pvA = .imm (.ctor0 (IxCC.Fir.arrInfo 0)) ∧
           pv' = .ptr a ∧ st.allocCell (physArrBody [pvV]) = (a, st')) ∨
         (∃ fuel, ∀ lc, st.evalArr fuel .push [pvA, pvV] lc = some (pv', st')) ∨
         (∃ (a rc aNew : Nat) (pb : PhysBody) (st₂ : PhysState),
           pvA = .ptr a ∧ st.cells[a]? = some (PhysCell.live (rc + 2) pb) ∧ pb.ctor.key = .arr ∧
           (PhysState.mk (st.cells.set a (.live (rc + 1) pb))).rcIncList pb.fields = some st₂ ∧
           st₂.allocCell (physArrBody (pb.fields ++ [pvV])) = (aNew, st') ∧
           pv' = .ptr aNew)) := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrPush hev
  simp only [fn_arr_push, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    subE, arrCellLiveE, arrValSomeE, valEE, pArrVal0, pArrValSome, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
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
      obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hfin⟩ :=
        evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvL
      obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
      cases hmidA; cases hfin
      have halloc := ramRel_allocArrCell hram2 hdisj2 (le_refl 1) (by omega)
        (by unfold rcLimit; omega) (elems := [pvV]) rfl
        (fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0
          exact ⟨mvV, List.getElem?_set_self (by simp), hencV⟩)
        (fun j hge hlt => by
          refine ⟨MutValue.construct valEnumName "E" [], ?_,
            encVal_type (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased,
            encVal_wellFormed (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased⟩
          rw [List.getElem?_set_ne (by omega), List.getElem?_append_right (by omega),
            Nat.add_sub_cancel_left, List.getElem?_replicate]
          simp only [hlt, ↓reduceIte])
      cases hst' : st.allocCell (physArrBody [pvV]) with
      | mk aNew st' =>
        rw [hst'] at halloc
        obtain ⟨hext, _, _, hencRes, _, _, hram'⟩ := halloc
        exact ⟨rfl, .ptr aNew, st', _, _, hext, hencRes, hram', Or.inl ⟨aNew, rfl, rfl, rfl⟩⟩
    | @some a addr hAddr hClassA =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hmatchRc⟩ :=
        evalExpr_letArrCellLive_read_inv hbrA rfl
      obtain ⟨rc, len, base, cap, pb, hstCell, haLt, _, hRcPos, hRcLt, hCtor, hLenPos, hLenLeCap,
        hCapLt, hFieldsLen, hBaseEnd, hcvEq, hElems, hSlots⟩ :=
        ramRel_get_live_arrCell hram hAddr hgetCell htyCell
      simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
      obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
      cases hmatchRc with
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
              obtain ⟨vLive, _, hMidWP, rMidWP, hvLive, _, _, _, _, hmidWP⟩ :=
                evalExpr_write_arrCellPtr_inv hwriteP rfl
              obtain ⟨v1, vL3, vD3, _, _, hv1, hvL3, hvD3, rfl⟩ := evalExpr_construct3_inv hvLive
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL3 rfl
              obtain ⟨rfl, hmidWP0⟩ := evalExpr_var_eq hvD3 rfl
              cases hmidWP0; rw [hmidWP] at hretP
              obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hretP
              obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
              cases hfin
              have hram' := ramRel_arr_inplace_same_slice
                (len' := len + 1) (newFields := pb.fields ++ [pvV]) hram hAddr hClassA hgetCell
                hCapLt hBaseEnd hSlots hltCap (encVal_type hencV) (encVal_wellFormed hencV)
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
                cellAddr, cellClass, .refl _ _, .some hAddr hClassA, hram',
                Or.inr (Or.inl ⟨0, hevalPushInPlace⟩)⟩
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
              -- Write updated `ArrCell` header to `_p`
              obtain ⟨_, midWP, hwriteP, hretP⟩ := evalExpr_seq_inv hrest5
              obtain ⟨vLive, _, hMidWP, rMidWP, hvLive, _, _, _, _, hmidWP⟩ :=
                evalExpr_write_arrCellPtr_inv hwriteP rfl
              obtain ⟨v1, vL3, vD3, _, _, hv1, hvL3, hvD3, rfl⟩ := evalExpr_construct3_inv hvLive
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL3 rfl
              obtain ⟨rfl, hmidWP0⟩ := evalExpr_var_eq hvD3 rfl
              cases hmidWP0; rw [hmidWP] at hretP
              obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hretP
              obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
              cases hfin
              have hElems3 : ∀ j (hj : j < len + 1),
                  ∃ v, (rCM.set (ram.length + len) mvV)[ram.length + j]? = some v ∧
                    EncVal ctors cellAddr cellClass
                      ((physArrBody (pb.fields ++ [pvV])).fields[j]'(by simp [physArrBody, hFieldsLen]; omega)) v := by
                intro j hj
                by_cases hjEq : j = len
                · subst j
                  refine ⟨mvV, List.getElem?_set_self (by have := hdisj2.1; omega), ?_⟩
                  have hge' : pb.fields.length ≤ len := by omega
                  simp only [physArrBody]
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
                    simp only [physArrBody]
                    rw [List.getElem_append_left hlt']; exact hvjEnc
              have hSlots3 : ∀ j < cap + cap,
                  ∃ v, (rCM.set (ram.length + len) mvV)[ram.length + j]? = some v ∧
                    v.type = valTy ∧ v.wellFormed (repEnums ctors) = true := by
                intro j hj
                by_cases hlt : j < len + 1
                · obtain ⟨v, hv, henc⟩ := hElems3 j hlt
                  exact ⟨v, hv, encVal_type henc, encVal_wellFormed henc⟩
                · refine ⟨MutValue.construct valEnumName "E" [], ?_,
                    encVal_type (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased,
                    encVal_wellFormed (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased⟩
                  rw [List.getElem?_set_ne (by omega),
                    hframeCM (ram.length + j) (by omega),
                    List.getElem?_append_right (by omega),
                    Nat.add_sub_cancel_left, List.getElem?_replicate]
                  simp only [hj, ↓reduceIte]
              have hram' : RamRel ctors
                  (st.reuseInPlace a (physArrBody (pb.fields ++ [pvV]))) cellAddr cellClass
                  ((rCM.set (ram.length + len) mvV).set addr
                    (.construct arrCellEnumName "Live"
                      [.field ((1 : Nat) : F), .field ((len + 1 : Nat) : F),
                       .mutSlice valTy ram.length (cap + cap)])) :=
                ramRel_set_arrCell_fresh_slice hram3 hAddr hClassA (le_refl 1)
                  (by unfold rcLimit; omega) (by simp [physArrBody, hFieldsLen])
                  (by omega) (by omega) hnewCapRc (by simp [physArrBody, hFieldsLen])
                  hdisj3 hElems3 hSlots3
              exact ⟨rfl, .ptr a, st.reuseInPlace a (physArrBody (pb.fields ++ [pvV])),
                cellAddr, cellClass, .refl _ _, .some hAddr hClassA, hram',
                Or.inr (Or.inl ⟨0, hevalPushInPlace⟩)⟩
        · -- Write-first CoW push (`rc ≥ 2`)
          have hne1 : ((1 : Nat) : F) ≠ (rc : F) := fun h1 =>
            hrc1 ((smallCast_rc_eq_one sc hRcLt).mp h1)
          obtain ⟨rc', hrcEq⟩ : ∃ rc', rc = rc' + 2 := ⟨rc - 2, by omega⟩
          simp only [selectArm, MutPattern.bindings] at hselRc
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0),
            ite_eq_right_of_eq_false _ _ (eq_false hne1)] at hselRc
          simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
          obtain ⟨rfl, rfl⟩ := hselRc
          have hoA := ramRel_cellOwnsSlice_of_arr hram hAddr hgetCell
          have hNoHdr := hram.sliceNoCell a base cap hoA
          obtain ⟨vLen1, midAdd, hcallAdd, hrest0⟩ := evalExpr_letBind_inv hbrRc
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
          -- Write `_p := ArrCell::Live(rc - 1, _len, _data)` first
          obtain ⟨_, midWP, hwriteP, hrest1⟩ := evalExpr_seq_inv hrest0
          obtain ⟨vLive, _, hMidWP, rMidWP, hvLive, _, _, _, _, hmidWP⟩ :=
            evalExpr_write_arrCellPtr_inv hwriteP rfl
          obtain ⟨vSub, vLenW, vDataW, _, _, hvSub, hvLenW, hvDataW, rfl⟩ :=
            evalExpr_construct3_inv hvLive
          obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hvSub
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
          simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLenW rfl
          obtain ⟨rfl, hmidWP0⟩ := evalExpr_var_eq hvDataW rfl
          cases hmidWP0; rw [hmidWP] at hrest1
          rw [nat_cast_sub_one (by omega)] at hrest1
          have hrcSubEq : rc - 1 = rc' + 1 := by omega
          rw [hrcSubEq] at hrest1
          let st0 : PhysState := ⟨st.cells.set a (.live (rc' + 1) pb)⟩
          let ram0 := ram.set addr (.construct arrCellEnumName "Live"
            [.field ((rc' + 1 : Nat) : F), .field (len : F), .mutSlice valTy base cap])
          change EvalExpr _ _ _ (heap, ram0) _ _ at hrest1
          have hram0Len : ram0.length = ram.length := by simp [ram0]
          have hram0 : RamRel ctors st0 cellAddr cellClass ram0 :=
            ramRel_set_arrCell_same_slice hram hAddr hClassA hgetCell
              (by omega) (by omega) hCtor hLenPos hLenLeCap hCapLt hFieldsLen
              hBaseEnd hElems hSlots
          have hram0Src : ∀ j < cap, ram0[base + j]? = ram[base + j]? := by
            intro j hj
            have hne : addr ≠ base + j := fun heq =>
              hNoHdr a addr hAddr ⟨by omega, by omega⟩
            exact List.getElem?_set_ne hne
          have hBaseEnd0 : base + cap ≤ ram0.length := by omega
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
            ramRel_allocSlice hram0 (.construct valEnumName "E" []) (len + 1)
          obtain ⟨_, midC, hcallC, hrest3⟩ := evalExpr_seq_inv hrest2
          obtain ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, hfnC⟩ :=
            evalExpr_call5_inv hcallC
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c1 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c2 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c3
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c4 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5
          rcases midC with ⟨hC, rC⟩
          obtain ⟨rfl, _, st2, hincFields, _, hramC, hdisjC, hcp⟩ :=
            rt_arr_copy_inc_spec sc rt hfnC hram1 (by simp; omega)
              hNoHdr hdisj1 (Or.inl hBaseEnd0)
              (by unfold rcLimit; omega) (by omega) hlen1Rc (by unfold rcLimit; omega)
              (fun _ => ⟨hLenLeCap, by omega⟩) (by omega)
              (fun k hk => by
                obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems k (by omega)
                refine ⟨vk, ?_, hvkEnc⟩
                rw [Nat.zero_add, List.getElem?_append_left (by omega), hram0Src k (by omega)]
                exact hvkGet)
          obtain ⟨_, midW, hwriteV, hcallAlloc⟩ := evalExpr_seq_inv hrest3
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
          rw [hmidW] at hcallAlloc
          dsimp only at hcallAlloc
          have ⟨hramW, hdisjW⟩ :=
            ramRel_write_fresh_slice (idx := len) (val := mvV) hramC hdisjC (by omega)
          obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hfin⟩ :=
            evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
          obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
          cases hmidA; cases hfin
          have halloc := ramRel_allocArrCell hramW hdisjW (by omega) (le_refl (len + 1)) hlen1Rc
            (elems := pb.fields ++ [pvV]) (by simp [hFieldsLen])
            (fun j hj => by
              by_cases hjEq : j = len
              · subst j
                refine ⟨mvV, List.getElem?_set_self (by have := hdisjC.1; omega), ?_⟩
                have hge' : pb.fields.length ≤ len := by omega
                rw [List.getElem_append_right hge']
                simpa [hFieldsLen] using hencV
              · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j (by omega)
                refine ⟨vj, ?_, ?_⟩
                · rw [List.getElem?_set_ne (by omega)]
                  have h1 := hcp j (by omega)
                  simp only [Nat.zero_add] at h1
                  rw [h1, List.getElem?_append_left (by omega), hram0Src j (by omega)]
                  exact hvjGet
                · have hlt' : j < pb.fields.length := by omega
                  rw [List.getElem_append_left hlt']; exact hvjEnc)
            (fun _ h1 h2 => by omega)
          cases hst' : st2.allocCell (physArrBody (pb.fields ++ [pvV])) with
          | mk aNew st' =>
            rw [hst'] at halloc
            obtain ⟨hext, _, _, hencRes, _, _, hram'⟩ := halloc
            exact ⟨rfl, .ptr aNew, st', _, _, hext, hencRes, hram',
              Or.inr (Or.inr ⟨a, rc', aNew, pb, st2, rfl,
                hrcEq ▸ hstCell, by simp [hCtor, IxCC.Fir.arrInfo],
                hincFields, hst', rfl⟩)⟩

/-- 17. Backward spec for `rt_arr_pop(a)`:
returns `ArrVal` and dispatches to `evalArr` (`Arr0`, leaking `rc = 1 ∧ len = 1`, unique in-place
`rc = 1 ∧ len ≥ 2`, and shared `rc ≥ 2 ∧ len = 1`) and `simHeap_pop_cow_writeFirst_backward`
(shared write-first CoW `rc ≥ 2 ∧ len ≥ 2`). -/
theorem rt_arr_pop_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvA : PhysVal} {mvA : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrPopName [mvA] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncArrVal cellAddr cellClass pvA mvA) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncArrVal cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' ∧
        ((∃ fuel, ∀ lc, st.evalArr fuel .pop [pvA] lc = some (pv', st')) ∨
         (∃ (a rc aNew : Nat) (pb : PhysBody) (st₂ : PhysState),
           pvA = .ptr a ∧ st.cells[a]? = some (PhysCell.live (rc + 2) pb) ∧ pb.ctor.key = .arr ∧
           2 ≤ pb.fields.length ∧
           (PhysState.mk (st.cells.set a (.live (rc + 1) pb))).rcIncList
             pb.fields.dropLast = some st₂ ∧
           st₂.allocCell (physArrBody pb.fields.dropLast) = (aNew, st') ∧
           pv' = .ptr aNew)) := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrPop hev
  simp only [fn_arr_pop, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    subE, arrCellLiveE, arrVal0E, arrValSomeE, valEE, pArrVal0, pArrValSome, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrA
      cases hfin
      refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass, .refl _ _, .arr0, hram,
        Or.inl ⟨1, fun lc => ?_⟩⟩
      simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0,
        physPvals, PhysState.placeArr, PhysState.placeEmpty, IxCC.Own.Plain.arrSig,
        physConsumedVals, PhysState.rcDecList]
    | @some a addr hAddr hClassA =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hmatchRc⟩ :=
        evalExpr_letArrCellLive_read_inv hbrA rfl
      obtain ⟨rc, len, base, cap, pb, hstCell, haLt, _, hRcPos, hRcLt, hCtor, hLenPos, hLenLeCap,
        hCapLt, hFieldsLen, hBaseEnd, hcvEq, hElems, hSlots⟩ :=
        ramRel_get_live_arrCell hram hAddr hgetCell htyCell
      simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
      obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
      cases hmatchRc with
      | matchValue hscrutRc hselRc hbrRc =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
        have hrcNe0 : ((0 : Nat) : F) ≠ (rc : F) := fun h0 => by
          have := (smallCast_rc_eq_zero sc hRcLt).mp h0; omega
        have hlenNe0 : ((0 : Nat) : F) ≠ (len : F) := fun h0 => by
          have := (smallCast_rc_eq_zero sc (by omega)).mp h0; omega
        by_cases hrc1 : rc = 1
        · -- Unique (`rc = 1`)
          subst hrc1
          have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
          simp only [selectArm, MutPattern.bindings, h0ne1, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hselRc
          obtain ⟨rfl, rfl⟩ := hselRc
          cases hbrRc with
          | matchValue hscrutLen hselLen hbrLen =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLen rfl
            by_cases hlen1 : len = 1
            · -- Leaking unique 1-element pop: dec `_last`, return `Arr0` (0 writes to `_p`)
              subst hlen1
              simp only [selectArm, MutPattern.bindings, h0ne1, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hselLen
              obtain ⟨rfl, rfl⟩ := hselLen
              obtain ⟨vLast, midR, hreadLast, hrest1⟩ := evalExpr_letBind_inv hbrLen
              obtain ⟨tR, bR, lR, idxR, _, hsR, hiR, hidxB, _, hgetLast, _⟩ :=
                evalExpr_sliceRead_inv hreadLast
              obtain ⟨hsREq, rfl⟩ := evalExpr_var_eq hsR rfl
              simp only [MutValue.mutSlice.injEq] at hsREq
              obtain ⟨htR, hbR, hlR⟩ := hsREq; subst tR bR lR
              obtain ⟨hiREq, hmidR⟩ := evalExpr_literal_inv hiR; cases hmidR
              simp only [MutValue.field.injEq] at hiREq
              have hidxNat : idxR = 0 :=
                smallCast_slice_eq_rc sc hidxB (by unfold rcLimit; omega) hiREq
              subst idxR
              obtain ⟨vLast', hvLastGet, hvLastEnc⟩ := hElems 0 (by omega)
              rw [hvLastGet, Option.some.injEq] at hgetLast; subst hgetLast
              obtain ⟨_, midDec, hcallDec, hretArr0⟩ := evalExpr_seq_inv hrest1
              obtain ⟨_, _, hvLast, hfnDec⟩ := evalExpr_call1_inv hcallDec
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLast rfl
              rcases midDec with ⟨h1, r1⟩
              obtain ⟨rfl, _, fuel, st1, hdecLast, _, hram1⟩ :=
                rt_rc_dec_spec sc rt hfnDec hram hvLastEnc
              obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hretArr0
              cases hfin
              obtain ⟨x0, hx0⟩ := List.length_eq_one_iff.mp hFieldsLen
              have hfldsEq : pb.fields = [pb.fields[0]'(by omega)] := by simp [hx0]
              have hdecA : st.rcDecList (fuel + 1) [.ptr a] = some st1 := by
                simp only [PhysState.rcDecList, hstCell, beq_iff_eq, ↓reduceIte,
                  bind, Option.bind]
                rw [hfldsEq, hdecLast]
                rfl
              refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st1, cellAddr, cellClass,
                .refl _ _, .arr0, hram1, Or.inl ⟨fuel + 1, fun lc => ?_⟩⟩
              have hdlMap : (pb.fields.map PhysPVal.val).dropLast = [] := by
                rw [List.dropLast_eq_take, List.length_map, hFieldsLen]; simp
              simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                asArr_ptr_arr hstCell hCtor, hdlMap, physPvals, PhysState.placeArr,
                PhysState.placeEmpty, IxCC.Own.Plain.arrSig, physConsumedVals, hdecA]
            · -- Unique in-place pop (`rc = 1, len ≥ 2`)
              have hlenNe1 : ((1 : Nat) : F) ≠ (len : F) := fun h1 =>
                hlen1 ((smallCast_rc_eq_one sc (by omega)).mp h1)
              have hlenGe2 : 2 ≤ len := by omega
              simp only [selectArm, MutPattern.bindings] at hselLen
              rw [ite_eq_right_of_eq_false _ _ (eq_false hlenNe0),
                ite_eq_right_of_eq_false _ _ (eq_false hlenNe1)] at hselLen
              simp only [Option.some.injEq, Prod.mk.injEq] at hselLen
              obtain ⟨rfl, rfl⟩ := hselLen
              obtain ⟨vLen1, midSub, hsub, hrest1⟩ := evalExpr_letBind_inv hbrLen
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
              obtain ⟨vLive, _, hMidWP, rMidWP, hvLive, _, _, _, _, hmidWP⟩ :=
                evalExpr_write_arrCellPtr_inv hwriteP rfl
              obtain ⟨v1, vL3, vD3, _, _, hv1, hvL3, hvD3, rfl⟩ := evalExpr_construct3_inv hvLive
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL3 rfl
              obtain ⟨rfl, hmidWP0⟩ := evalExpr_var_eq hvD3 rfl
              cases hmidWP0; rw [hmidWP] at hrest4
              have hram1 := ramRel_arr_inplace_same_slice
                (len' := len - 1) (newFields := pb.fields.dropLast) hram hAddr hClassA hgetCell
                hCapLt hBaseEnd hSlots (by omega : len - 1 < cap)
                (encVal_type (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased)
                (encVal_wellFormed (ctors := ctors) (cellAddr := cellAddr) (cellClass := cellClass) EncVal.erased)
                (by omega) (by omega)
                (by rw [List.dropLast_eq_take]; simp [hFieldsLen])
                (fun j hj => by
                  obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j (by omega)
                  refine ⟨vj, by rw [List.getElem?_set_ne (by omega)]; exact hvjGet, ?_⟩
                  simpa [List.dropLast_eq_take] using hvjEnc)
              obtain ⟨_, midDec, hcallDec, hretP⟩ := evalExpr_seq_inv hrest4
              obtain ⟨_, _, hvLast, hfnDec⟩ := evalExpr_call1_inv hcallDec
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLast rfl
              rcases midDec with ⟨h2, r2⟩
              obtain ⟨rfl, _, fuel, st2, hdecLast, _, hram2⟩ :=
                rt_rc_dec_spec sc rt hfnDec hram1 hvLastEnc
              obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hretP
              obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
              cases hfin
              refine ⟨rfl, .ptr a, st2, cellAddr, cellClass, .refl _ _,
                .some hAddr hClassA, hram2, Or.inl ⟨fuel, fun lc => ?_⟩⟩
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
        · -- Shared (`rc ≥ 2`): write `_p := ArrCell::Live(rc - 1, _len, _data)` first, then match `_len`
          have hrcNe1 : ((1 : Nat) : F) ≠ (rc : F) := fun h1 =>
            hrc1 ((smallCast_rc_eq_one sc hRcLt).mp h1)
          obtain ⟨rc', hrcEq⟩ : ∃ rc', rc = rc' + 2 := ⟨rc - 2, by omega⟩
          simp only [selectArm, MutPattern.bindings] at hselRc
          rw [ite_eq_right_of_eq_false _ _ (eq_false hrcNe0),
            ite_eq_right_of_eq_false _ _ (eq_false hrcNe1)] at hselRc
          simp only [Option.some.injEq, Prod.mk.injEq] at hselRc
          obtain ⟨rfl, rfl⟩ := hselRc
          have hoA := ramRel_cellOwnsSlice_of_arr hram hAddr hgetCell
          have hNoHdr := hram.sliceNoCell a base cap hoA
          obtain ⟨_, midWP, hwriteP, hmatchLen⟩ := evalExpr_seq_inv hbrRc
          obtain ⟨vLive, _, hMidWP, rMidWP, hvLive, _, _, _, _, hmidWP⟩ :=
            evalExpr_write_arrCellPtr_inv hwriteP rfl
          obtain ⟨vSub, vLenW, vDataW, _, _, hvSub, hvLenW, hvDataW, rfl⟩ :=
            evalExpr_construct3_inv hvLive
          obtain ⟨x1, x2, _, hx1, hx2, hopSub⟩ := evalExpr_binary_inv hvSub
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx2
          simp only [evalBinOp, Except.ok.injEq] at hopSub; subst hopSub
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLenW rfl
          obtain ⟨rfl, hmidWP0⟩ := evalExpr_var_eq hvDataW rfl
          cases hmidWP0; rw [hmidWP] at hmatchLen
          rw [nat_cast_sub_one (by omega)] at hmatchLen
          have hrcSubEq : rc - 1 = rc' + 1 := by omega
          rw [hrcSubEq] at hmatchLen
          let st0 : PhysState := ⟨st.cells.set a (.live (rc' + 1) pb)⟩
          let ram0 := ram.set addr (.construct arrCellEnumName "Live"
            [.field ((rc' + 1 : Nat) : F), .field (len : F), .mutSlice valTy base cap])
          change EvalExpr _ _ _ (heap, ram0) _ _ at hmatchLen
          have hram0Len : ram0.length = ram.length := by simp [ram0]
          have hram0 : RamRel ctors st0 cellAddr cellClass ram0 :=
            ramRel_set_arrCell_same_slice hram hAddr hClassA hgetCell
              (by omega) (by omega) hCtor hLenPos hLenLeCap hCapLt hFieldsLen
              hBaseEnd hElems hSlots
          cases hmatchLen with
          | matchValue hscrutLen hselLen hbrLen =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLen rfl
            by_cases hlen1 : len = 1
            · -- Shared 1-element pop: already decremented `_p` to `rc - 1`, return `Arr0`
              subst hlen1
              have h0ne1 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
              simp only [selectArm, MutPattern.bindings, h0ne1, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hselLen
              obtain ⟨rfl, rfl⟩ := hselLen
              obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrLen
              obtain ⟨rfl, hram'Eq⟩ := Prod.mk.inj hfin
              subst hram'Eq
              have hdecA : st.rcDecList 1 [.ptr a] = some st0 := by
                have hne0' : rc ≠ 0 := by omega
                have hne1' : rc ≠ 1 := by omega
                simp [PhysState.rcDecList, hstCell, hne0', hne1', st0, hrcSubEq]
              refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st0, cellAddr, cellClass,
                .refl _ _, .arr0, hram0, Or.inl ⟨1, fun lc => ?_⟩⟩
              have hdlMap : (pb.fields.map PhysPVal.val).dropLast = [] := by
                rw [List.dropLast_eq_take, List.length_map, hFieldsLen]; simp
              simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                asArr_ptr_arr hstCell hCtor, hdlMap, physPvals, PhysState.placeArr,
                PhysState.placeEmpty, IxCC.Own.Plain.arrSig, physConsumedVals, hdecA]
            · -- Shared write-first CoW pop (`rc ≥ 2, len ≥ 2`)
              have hlenNe1 : ((1 : Nat) : F) ≠ (len : F) := fun h1 =>
                hlen1 ((smallCast_rc_eq_one sc (by omega)).mp h1)
              have hlenGe2 : 2 ≤ len := by omega
              simp only [selectArm, MutPattern.bindings] at hselLen
              rw [ite_eq_right_of_eq_false _ _ (eq_false hlenNe0),
                ite_eq_right_of_eq_false _ _ (eq_false hlenNe1)] at hselLen
              simp only [Option.some.injEq, Prod.mk.injEq] at hselLen
              obtain ⟨rfl, rfl⟩ := hselLen
              have hram0Src : ∀ j < cap, ram0[base + j]? = ram[base + j]? := by
                intro j hj
                have hne : addr ≠ base + j := fun heq =>
                  hNoHdr a addr hAddr ⟨by omega, by omega⟩
                exact List.getElem?_set_ne hne
              have hBaseEnd0 : base + cap ≤ ram0.length := by simpa [ram0] using hBaseEnd
              obtain ⟨vLen1, midSub, hsub, hrest1⟩ := evalExpr_letBind_inv hbrLen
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
                ramRel_allocSlice hram0 (.construct valEnumName "E" []) (len - 1)
              obtain ⟨_, midC, hcallC, hcallAlloc⟩ := evalExpr_seq_inv hrest2
              obtain ⟨_, _, _, _, _, _, _, _, _, _, c1, c2, c3, c4, c5, hfnC⟩ :=
                evalExpr_call5_inv hcallC
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c1 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c2 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c3
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq c4 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv c5
              rcases midC with ⟨hC, rC⟩
              obtain ⟨rfl, _, st2, hincDrop, _, hramC, hdisjC, hcp⟩ :=
                rt_arr_copy_inc_spec (elems := pb.fields.dropLast)
                  sc rt hfnC hram1 (by simp; omega)
                  hNoHdr hdisj1 (Or.inl hBaseEnd0)
                  (by unfold rcLimit; omega) (by omega) (by omega)
                  (by unfold rcLimit; omega)
                  (fun _ => ⟨by omega, by omega⟩)
                  (by rw [List.dropLast_eq_take]; simp [hFieldsLen])
                  (fun k hk => by
                    obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems k (by omega)
                    refine ⟨vk, ?_, by simpa [List.dropLast_eq_take] using hvkEnc⟩
                    rw [Nat.zero_add, List.getElem?_append_left (by omega),
                      hram0Src k (by omega)]
                    exact hvkGet)
              obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hfin⟩ :=
                evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
              obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
              cases hmidA; cases hfin
              have halloc := ramRel_allocArrCell hramC hdisjC (by omega) (le_refl (len - 1))
                (by omega) (elems := pb.fields.dropLast)
                (by rw [List.dropLast_eq_take]; simp [hFieldsLen])
                (fun j hj => by
                  obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems j (by omega)
                  refine ⟨vj, ?_, by simpa [List.dropLast_eq_take] using hvjEnc⟩
                  have h1 := hcp j (by omega)
                  simp only [Nat.zero_add] at h1
                  rw [h1, List.getElem?_append_left (by omega), hram0Src j (by omega)]
                  exact hvjGet)
                (fun _ h1 h2 => by omega)
              cases hst' : st2.allocCell (physArrBody pb.fields.dropLast) with
              | mk aNew st' =>
                rw [hst'] at halloc
                obtain ⟨hext, _, _, hencRes, _, _, hram'⟩ := halloc
                exact ⟨rfl, .ptr aNew, st', _, _, hext, hencRes, hram',
                  Or.inr ⟨a, rc', aNew, pb, st2, rfl,
                    hrcEq ▸ hstCell, by simp [hCtor, IxCC.Fir.arrInfo],
                    by omega, hincDrop, hst', rfl⟩⟩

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

/-- 18. Backward spec for `rt_arr_append(a, b)` (returns `ArrVal`, consumes `a` via `rt_rc_dec_a`). -/
theorem rt_arr_append_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvA pvB : PhysVal} {mvA mvB : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrAppendName [mvA, mvB] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncArrVal cellAddr cellClass pvA mvA)
    (hencB : EncArrVal cellAddr cellClass pvB mvB) :
    heap' = heap ∧
      ∃ (fuel : Nat) (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        (∀ lc, st.evalArr fuel .append [pvA, pvB] lc = some (pv', st')) ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncArrVal cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrAppend hev
  simp only [fn_arr_append, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    arrCellLiveE, arrVal0E, arrValSomeE, valEE, pArrVal0, pArrValSome, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutT hselT hbrT =>
    obtain ⟨vA', vB', _, hvA', hvB', rfl⟩ := evalExpr_tuple2_inv hscrutT
    obtain ⟨hvAEq, rfl⟩ := evalExpr_var_eq hvA' rfl; subst vA'
    obtain ⟨hvBEq, rfl⟩ := evalExpr_var_eq hvB' rfl; subst vB'
    cases hencA with
    | arr0 =>
      cases hencB with
      | arr0 =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
          bind, Option.bind, pure, List.append_nil] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrT
        cases hfin
        refine ⟨rfl, 1, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass, fun lc => ?_,
          .refl _ _, .arr0, hram⟩
        exact evalArr_of_placeEmpty
          (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0])
          (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])
      | @some b addrB hAddrB hClassB =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        obtain ⟨rcValB, lenValB, dataValB, hgetCellB, htyCellB, hmatchLB⟩ :=
          evalExpr_letArrCellLive_wild_read_inv hbrT rfl
        obtain ⟨rcB, lenB, baseB, capB, pbB, hstCellB, _, _, _, _, hCtorB, hLenBPos, hLenBLeCap,
          hCapBLt, hFieldsBLen, hBaseBEnd, hcvEqB, hElemsB, _⟩ :=
          ramRel_get_live_arrCell hram hAddrB hgetCellB htyCellB
        simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEqB
        obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEqB
        cases hmatchLB with
        | matchValue hscrutLB hselLB hbrLB =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLB rfl
          have hne0B : ((0 : Nat) : F) ≠ (lenB : F) := fun h0 => by
            have := (smallCast_rc_eq_zero sc (by omega)).mp h0; omega
          simp only [selectArm, MutPattern.bindings] at hselLB
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0B)] at hselLB
          obtain ⟨rfl, rfl⟩ := hselLB
          have hoB := ramRel_cellOwnsSlice_of_arr hram hAddrB hgetCellB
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
            rt_arr_copy_inc_spec sc rt hfnC hram1 (by simp; omega)
              hNoHdrB hdisj1 (Or.inl hBaseBEnd)
              (by unfold rcLimit; omega) (by omega) (by omega) (by unfold rcLimit; omega)
              (fun _ => ⟨hLenBLeCap, by omega⟩) (by omega)
              (fun k hk => by
                obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsB k (by omega)
                refine ⟨vk, ?_, hvkEnc⟩
                rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                exact hvkGet)
          obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hfin⟩ :=
            evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
          obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
          cases hmidA; cases hfin
          have halloc := ramRel_allocArrCell hramC hdisjC hLenBPos (le_refl lenB) (by omega)
            (elems := pbB.fields) hFieldsBLen
            (fun j hj => by
              obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsB j hj
              refine ⟨vj, ?_, hvjEnc⟩
              have h1 := hcp j (by omega)
              simp only [Nat.zero_add] at h1
              rw [h1, List.getElem?_append_left (by omega)]
              exact hvjGet)
            (fun _ h1 h2 => by omega)
          cases hst2 : st1.allocCell (physArrBody pbB.fields) with
          | mk aNew st2 =>
            rw [hst2] at halloc
            obtain ⟨hext, _, _, hencRes, _, _, hram2⟩ := halloc
            refine ⟨rfl, 1, .ptr aNew, st2, _, _, fun lc => ?_, hext, hencRes, hram2⟩
            have hneNil : pbB.fields ≠ [] := fun heq => by
              have := congrArg List.length heq; simp [hFieldsBLen] at this; omega
            exact evalArr_of_placeCopy_nonempty
              (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0,
                asArr_ptr_arr hstCellB hCtorB])
              hneNil rfl hincB hst2
              (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])
    | @some a addrA hAddrA hClassA =>
      cases hencB with
      | arr0 =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        obtain ⟨rcValA, lenValA, dataValA, hgetCellA, htyCellA, hmatchLA⟩ :=
          evalExpr_letArrCellLive_wild_read_inv hbrT rfl
        obtain ⟨rcA, lenA, baseA, capA, pbA, hstCellA, _, _, _, _, hCtorA, hLenAPos, hLenALeCap,
          hCapALt, hFieldsALen, hBaseAEnd, hcvEqA, hElemsA, _⟩ :=
          ramRel_get_live_arrCell hram hAddrA hgetCellA htyCellA
        simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEqA
        obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEqA
        cases hmatchLA with
        | matchValue hscrutLA hselLA hbrLA =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLA rfl
          have hne0A : ((0 : Nat) : F) ≠ (lenA : F) := fun h0 => by
            have := (smallCast_rc_eq_zero sc (by omega)).mp h0; omega
          simp only [selectArm, MutPattern.bindings] at hselLA
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0A)] at hselLA
          obtain ⟨rfl, rfl⟩ := hselLA
          have hoA := ramRel_cellOwnsSlice_of_arr hram hAddrA hgetCellA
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
            rt_arr_copy_inc_spec sc rt hfnC hram1 (by simp; omega)
              hNoHdrA hdisj1 (Or.inl hBaseAEnd)
              (by unfold rcLimit; omega) (by omega) (by omega) (by unfold rcLimit; omega)
              (fun _ => ⟨hLenALeCap, by omega⟩) (by omega)
              (fun k hk => by
                obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsA k (by omega)
                refine ⟨vk, ?_, hvkEnc⟩
                rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                exact hvkGet)
          obtain ⟨vRes, midAlloc2, hcallAlloc, hrest3⟩ := evalExpr_letBind_inv hrest2
          obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hmidAlloc2⟩ :=
            evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
          obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
          cases hmidA; rw [hmidAlloc2] at hrest3
          have halloc := ramRel_allocArrCell hramC hdisjC hLenAPos (le_refl lenA) (by omega)
            (elems := pbA.fields) hFieldsALen
            (fun j hj => by
              obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsA j hj
              refine ⟨vj, ?_, hvjEnc⟩
              have h1 := hcp j (by omega)
              simp only [Nat.zero_add] at h1
              rw [h1, List.getElem?_append_left (by omega)]
              exact hvjGet)
            (fun _ h1 h2 => by omega)
          cases hst2 : st1.allocCell (physArrBody pbA.fields) with
          | mk aNew st2 =>
            rw [hst2] at halloc
            obtain ⟨hext, _, _, hencRes, _, _, hram2⟩ := halloc
            obtain ⟨_, midDec, hcallDec, hretRes⟩ := evalExpr_seq_inv hrest3
            obtain ⟨_, _, hvA, hfnDec⟩ := evalExpr_call1_inv hcallDec
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
            rcases midDec with ⟨h3, r3⟩
            obtain ⟨rfl, _, fuel, st3, hdecA, _, hram3⟩ :=
              rt_rc_dec_a_spec sc rt hfnDec hram2 (hext a addrA hAddrA).1
            obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hretRes rfl
            cases hfin
            refine ⟨rfl, fuel, .ptr aNew, st3, _, _, fun lc => ?_, hext, hencRes, hram3⟩
            have hneNil : pbA.fields ≠ [] := fun heq => by
              have := congrArg List.length heq; simp [hFieldsALen] at this; omega
            exact evalArr_of_placeCopy_nonempty
              (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, asArr_arr0,
                asArr_ptr_arr hstCellA hCtorA])
              hneNil rfl hincA hst2
              (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, hdecA])
      | @some b addrB hAddrB hClassB =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        obtain ⟨rcValA, lenValA, dataValA, hgetCellA, htyCellA, hrestB⟩ :=
          evalExpr_letArrCellLive_wild_read_inv hbrT rfl
        obtain ⟨rcA, lenA, baseA, capA, pbA, hstCellA, _, _, _, _, hCtorA, hLenAPos, hLenALeCap,
          hCapALt, hFieldsALen, hBaseAEnd, hcvEqA, hElemsA, _⟩ :=
          ramRel_get_live_arrCell hram hAddrA hgetCellA htyCellA
        simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEqA
        obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEqA
        obtain ⟨rcValB, lenValB, dataValB, hgetCellB, htyCellB, hrestAdd⟩ :=
          evalExpr_letArrCellLive_wild_read_inv hrestB rfl
        obtain ⟨rcB, lenB, baseB, capB, pbB, hstCellB, _, _, _, _, hCtorB, hLenBPos, hLenBLeCap,
          hCapBLt, hFieldsBLen, hBaseBEnd, hcvEqB, hElemsB, _⟩ :=
          ramRel_get_live_arrCell hram hAddrB hgetCellB htyCellB
        simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEqB
        obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEqB
        obtain ⟨vLenT, midAdd, hcallAdd, hmatchLT⟩ := evalExpr_letBind_inv hrestAdd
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
          have hoA := ramRel_cellOwnsSlice_of_arr hram hAddrA hgetCellA
          have hoB := ramRel_cellOwnsSlice_of_arr hram hAddrB hgetCellB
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
            rt_arr_copy_inc_spec sc rt hfnC1 hram1 (by simp; omega)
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
            have hneH' : ∀ x, cellAddr x ≠ some (baseB + j) :=
              fun x hEq => hNoHdrB x (baseB + j) hEq ⟨by omega, by omega⟩
            have hout' : ¬ (ram.length + 0 ≤ baseB + j ∧
                baseB + j < ram.length + 0 + (lenA - 0)) := by omega
            rw [hfC1.2.1.2 (baseB + j) hneH' hout',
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
            rt_arr_copy_inc_spec sc rt hfnC2 hramC1
              (by rw [hfC1.2.1.1]; simp; omega)
              hNoHdrB hdisjC1 (Or.inl hBaseBEnd)
              (by unfold rcLimit; omega) (by omega) hlenTRc (by omega)
              (fun _ => ⟨hLenBLeCap, by omega⟩) (by omega)
              (fun k hk => by
                obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsB k (by omega)
                refine ⟨vk, ?_, hvkEnc⟩
                rw [Nat.zero_add, hrC1SrcB k (by omega)]
                exact hvkGet)
          obtain ⟨vRes, midAlloc2, hcallAlloc, hrest4⟩ := evalExpr_letBind_inv hrest3
          obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hmidAlloc2⟩ :=
            evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
          obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
          cases hmidA; rw [hmidAlloc2] at hrest4
          have halloc := ramRel_allocArrCell hramC2 hdisjC2 (by omega) (le_refl (lenA + lenB))
            hlenTRc (elems := pbA.fields ++ pbB.fields) (by simp [hFieldsALen, hFieldsBLen])
            (fun j hj => by
              by_cases hjA : j < lenA
              · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsA j hjA
                have hneH' : ∀ x, cellAddr x ≠ some (ram.length + j) :=
                  fun x hEq => hdisjC1.2.1 x (ram.length + j) hEq ⟨by omega, by omega⟩
                have hout' : ¬ (ram.length + lenA ≤ ram.length + j ∧
                    ram.length + j < ram.length + lenA + (lenB - 0)) := by omega
                refine ⟨vj, ?_, ?_⟩
                · rw [hfC2.2.1.2 (ram.length + j) hneH' hout']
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
                  simpa [hFieldsALen] using hvjEnc)
            (fun _ h1 h2 => by omega)
          cases hst2 : st1.allocCell (physArrBody (pbA.fields ++ pbB.fields)) with
          | mk aNew st2 =>
            rw [hst2] at halloc
            obtain ⟨hext, _, _, hencRes, _, _, hram2⟩ := halloc
            obtain ⟨_, midDec, hcallDec, hretRes⟩ := evalExpr_seq_inv hrest4
            obtain ⟨_, _, hvA, hfnDec⟩ := evalExpr_call1_inv hcallDec
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
            rcases midDec with ⟨h3, r3⟩
            obtain ⟨rfl, _, fuel, st3, hdecA, _, hram3⟩ :=
              rt_rc_dec_a_spec sc rt hfnDec hram2 (hext a addrA hAddrA).1
            obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hretRes rfl
            cases hfin
            refine ⟨rfl, fuel, .ptr aNew, st3, _, _, fun lc => ?_,
              hext, hencRes, hram3⟩
            have hneNil : pbA.fields ++ pbB.fields ≠ [] := fun heq => by
              have := congrArg List.length heq
              simp [hFieldsALen, hFieldsBLen] at this; omega
            exact evalArr_of_placeCopy_nonempty
              (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                asArr_ptr_arr hstCellA hCtorA, asArr_ptr_arr hstCellB hCtorB])
              hneNil rfl (rcIncList_append hincA hincB) hst2
              (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, hdecA])

/-- 19. Backward spec for `rt_arr_extract(a, s_lo, s_hi, e_lo, e_hi)` (returns `ArrVal`). -/
theorem rt_arr_extract_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvA : PhysVal} {mvA : MutSourceValue F} {nStart nStop : Nat} {sLo sHi eLo eHi : F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrExtractName
      [mvA, .field sLo, .field sHi, .field eLo, .field eHi] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncArrVal cellAddr cellClass pvA mvA)
    (hStartU : PrimSpec.U64Val sLo sHi nStart)
    (hStopU : PrimSpec.U64Val eLo eHi nStop) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        (∀ lc, st.evalArr 0 .extract
          [pvA, .imm (.lit (.nat nStart)), .imm (.lit (.nat nStop))] lc = some (pv', st')) ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncArrVal cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrExtract hev
  simp only [fn_arr_extract, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    subE, arrCellLiveE, arrVal0E, arrValSomeE, valEE, pArrVal0, pArrValSome, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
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
    | @some a addr hAddr hClassA =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hrest0⟩ :=
        evalExpr_letArrCellLive_wild_read_inv hbrA rfl
      obtain ⟨rc, len, base, cap, pb, hstCell, _, _, _, _, hCtor, hLenPos, hLenLeCap, hCapLt,
        hFieldsLen, hBaseEnd, hcvEq, hElems, _⟩ :=
        ramRel_get_live_arrCell hram hAddr hgetCell htyCell
      simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
      obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
      obtain ⟨vStartC, midS, hclampS, hrest1⟩ := evalExpr_letBind_inv hrest0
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
          have hoA := ramRel_cellOwnsSlice_of_arr hram hAddr hgetCell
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
              sc rt hfnC hram1 (by simp; omega)
              hNoHdr hdisj1 (Or.inl hBaseEnd)
              hs0Lt he0Lt (by omega) (by unfold rcLimit; omega)
              (fun _ => ⟨by omega, by omega⟩) houtLen
              (fun k hk => by
                obtain ⟨vk, hvkGet, hvkEnc⟩ := hElems (s0 + k) (by omega)
                refine ⟨vk, ?_, ?_⟩
                · rw [List.getElem?_append_left (by omega)]; exact hvkGet
                · rw [hgetOut k hk]; exact hvkEnc)
          obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hfin⟩ :=
            evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
          obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
          cases hmidA; cases hfin
          have halloc := ramRel_allocArrCell hramC hdisjC (by omega) (le_refl (e0 - s0))
            (by omega) (elems := out) houtLen
            (fun j hj => by
              obtain ⟨vj, hvjGet, hvjEnc⟩ := hElems (s0 + j) (by omega)
              refine ⟨vj, ?_, ?_⟩
              · have h1 := hcp j (by omega)
                simp only [Nat.zero_add] at h1
                rw [h1, List.getElem?_append_left (by omega)]
                exact hvjGet
              · rw [hgetOut j hj]; exact hvjEnc)
            (fun _ h1 h2 => by omega)
          cases hst2 : st1.allocCell (physArrBody out) with
          | mk aNew st2 =>
            rw [hst2] at halloc
            obtain ⟨hext, _, _, hencRes, _, _, hram2⟩ := halloc
            refine ⟨rfl, .ptr aNew, st2, _, _, fun lc => ?_,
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

/-- Factored `(ArrVal::Some _ps, ArrVal::Some _pd)` body spec for `rt_arr_copy_slice`. -/
private theorem rt_arr_copy_slice_pp_body
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {locals : MutEnvironment F Nat}
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {ps pd addrD rcS rcD lenS baseS capS lenD baseD capD srcOff dstOff copyLen : Nat}
    {soLo soHi doLo doHi lLo lHi : F}
    {pbS pbD : PhysBody}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      (.letValue (.bind "_s0")
        ((MutExpr.matchValue (.call "p_blt" [varE "so_lo", varE "so_hi", varE "_src_len", litE 0])
          [(.literal 1, varE "so_lo"), (.wildcard, varE "_src_len")]).map Nat.cast) <|
        .letValue (.bind "_avail") (.binary .sub (.var "_src_len") (.var "_s0")) <|
        .letValue (.bind "_n")
          ((MutExpr.matchValue (.call "p_blt" [varE "len_lo", varE "len_hi", varE "_avail", litE 0])
            [(.literal 1, varE "len_lo"), (.wildcard, varE "_avail")]).map Nat.cast) <|
        .letValue (.bind "_d0")
          ((MutExpr.matchValue (.call "p_blt" [varE "do_lo", varE "do_hi", varE "_dst_len", litE 0])
            [(.literal 1, varE "do_lo"), (.wildcard, varE "_dst_len")]).map Nat.cast) <|
        .letValue (.bind "_mid_end") (.call "p_add31" [.var "_d0", .var "_n"]) <|
        .letValue (.bind "_out_len")
          (.matchValue (.call "p_blt31" [.var "_mid_end", .var "_dst_len"]) [
            (.literal ((1 : Nat) : F), .var "_dst_len"),
            (.wildcard, .var "_mid_end")
          ]) <|
        .matchValue (.var "_out_len") [
          (.literal ((0 : Nat) : F),
            .letValue .wildcard (.call rtRcDecAName [.var "_pd"])
              (.construct arrValEnumName "Arr0" [])),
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
              (.construct arrValEnumName "Some"
                [.alloc (.construct arrCellEnumName "Live"
                  [.literal ((1 : Nat) : F), .var "_out_len", .var "_new_data"])]) <|
            .letValue .wildcard (.call rtRcDecAName [.var "_pd"]) <|
            .var "_res")
        ])
      (heap, ram) res (heap', ram'))
    (hluSoLo : locals.find? (·.1 == "so_lo") = some ("so_lo", .field soLo))
    (hluSoHi : locals.find? (·.1 == "so_hi") = some ("so_hi", .field soHi))
    (hluDoLo : locals.find? (·.1 == "do_lo") = some ("do_lo", .field doLo))
    (hluDoHi : locals.find? (·.1 == "do_hi") = some ("do_hi", .field doHi))
    (hluLLo : locals.find? (·.1 == "len_lo") = some ("len_lo", .field lLo))
    (hluLHi : locals.find? (·.1 == "len_hi") = some ("len_hi", .field lHi))
    (hluSrcLen : locals.find? (·.1 == "_src_len") = some ("_src_len", .field (lenS : F)))
    (hluSrcData : locals.find? (·.1 == "_src_data") = some ("_src_data", .mutSlice valTy baseS capS))
    (hluDstLen : locals.find? (·.1 == "_dst_len") = some ("_dst_len", .field (lenD : F)))
    (hluDstData : locals.find? (·.1 == "_dst_data") = some ("_dst_data", .mutSlice valTy baseD capD))
    (hluPd : locals.find? (·.1 == "_pd") = some ("_pd", arrCellPtr addrD))
    (hSOU : PrimSpec.U64Val soLo soHi srcOff)
    (hDOU : PrimSpec.U64Val doLo doHi dstOff)
    (hLU : PrimSpec.U64Val lLo lHi copyLen)
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hAddrD : cellAddr pd = some addrD)
    (hstCellS : st.cells[ps]? = some (PhysCell.live rcS pbS))
    (hstCellD : st.cells[pd]? = some (PhysCell.live rcD pbD))
    (hNoHdrS : ∀ x addr', cellAddr x = some addr' → ¬ (baseS ≤ addr' ∧ addr' < baseS + capS))
    (hNoHdrD : ∀ x addr', cellAddr x = some addr' → ¬ (baseD ≤ addr' ∧ addr' < baseD + capD))
    (hCtorS : pbS.ctor = IxCC.Fir.arrInfo lenS)
    (hLenSLeCap : lenS ≤ capS) (hCapSLt : capS < rcLimit) (hFieldsSLen : pbS.fields.length = lenS)
    (hBaseSEnd : baseS + capS ≤ ram.length)
    (hElemsS : ∀ j (hj : j < lenS), ∃ v, ram[baseS + j]? = some v ∧
      EncVal ctors cellAddr cellClass (pbS.fields[j]'(by omega)) v)
    (hCtorD : pbD.ctor = IxCC.Fir.arrInfo lenD)
    (hLenDPos : 1 ≤ lenD) (hLenDLeCap : lenD ≤ capD) (hCapDLt : capD < rcLimit)
    (hFieldsDLen : pbD.fields.length = lenD)
    (hBaseDEnd : baseD + capD ≤ ram.length)
    (hElemsD : ∀ j (hj : j < lenD), ∃ v, ram[baseD + j]? = some v ∧
      EncVal ctors cellAddr cellClass (pbD.fields[j]'(by omega)) v) :
    heap' = heap ∧
      ∃ (fuel : Nat) (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        (∀ lc, st.evalArr fuel .copySlice
          [.ptr ps, .imm (.lit (.nat srcOff)), .ptr pd, .imm (.lit (.nat dstOff)),
           .imm (.lit (.nat copyLen))] lc = some (pv', st')) ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncArrVal cellAddr' cellClass' pv' res ∧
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
        sc rt hfnC1 hram1 (by simp; omega)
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
      have hneH' : ∀ x, cellAddr x ≠ some (baseS + j) :=
        fun x hEq => hNoHdrS x (baseS + j) hEq ⟨by omega, by omega⟩
      have hout' : ¬ (ram.length + 0 ≤ baseS + j ∧ baseS + j < ram.length + 0 + (d0 - 0)) := by omega
      rw [hfC1.2.1.2 (baseS + j) hneH' hout', List.getElem?_append_left (by omega)]
    have hrC1SrcD : ∀ j < capD, rC1[baseD + j]? = ram[baseD + j]? := by
      intro j hj
      have hneH' : ∀ x, cellAddr x ≠ some (baseD + j) :=
        fun x hEq => hNoHdrD x (baseD + j) hEq ⟨by omega, by omega⟩
      have hout' : ¬ (ram.length + 0 ≤ baseD + j ∧ baseD + j < ram.length + 0 + (d0 - 0)) := by omega
      rw [hfC1.2.1.2 (baseD + j) hneH' hout', List.getElem?_append_left (by omega)]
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
        sc rt hfnC2 hramC1
        (by rw [hfC1.2.1.1]; simp; omega)
        hNoHdrS hdisjC1 (Or.inl hBaseSEnd)
        (by omega) (by omega) houtLenRc (by omega)
        (fun _ => ⟨by omega, by omega⟩)
        (by simp [List.length_take, List.length_drop, hFieldsSLen]; omega)
        (fun k hk => by
          obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsS (s0 + k) (by omega)
          refine ⟨vk, ?_, by simpa using hvkEnc⟩
          rw [hrC1SrcS (s0 + k) (by omega)]; exact hvkGet)
    have hrC2SrcD : ∀ j < capD, rC2[baseD + j]? = ram[baseD + j]? := by
      intro j hj
      have hneH' : ∀ x, cellAddr x ≠ some (baseD + j) :=
        fun x hEq => hNoHdrD x (baseD + j) hEq ⟨by omega, by omega⟩
      have hout' : ¬ (ram.length + d0 ≤ baseD + j ∧
          baseD + j < ram.length + d0 + (s0 + n - s0)) := by omega
      rw [hfC2.2.1.2 (baseD + j) hneH' hout', hrC1SrcD j hj]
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
        sc rt hfnC3 hramC2
        (by rw [hfC2.2.1.1, hfC1.2.1.1]; simp; omega)
        hNoHdrD hdisjC2 (Or.inl hBaseDEnd)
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
    obtain ⟨vRes, midAlloc2, hcallAlloc, hrest10⟩ := evalExpr_letBind_inv hrest9
    obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hmidAlloc2⟩ :=
      evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
    obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
    cases hmidA; rw [hmidAlloc2] at hrest10
    have halloc := ramRel_allocArrCell hramC3 hdisjC3 houtLenPos (le_refl outLen) houtLenRc
      (elems := out) houtLenEq
      (fun j hj => by
        by_cases hj1 : j < d0
        · obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsD j (by omega)
          have hneH' : ∀ x, cellAddr x ≠ some (ram.length + j) :=
            fun x hEq => hdisjC1.2.1 x (ram.length + j) hEq ⟨by omega, by omega⟩
          have hout3 : ¬ (ram.length + (d0 + n) ≤ ram.length + j ∧
              ram.length + j < ram.length + (d0 + n) + (lenD - (d0 + n))) := by omega
          have hout2 : ¬ (ram.length + d0 ≤ ram.length + j ∧
              ram.length + j < ram.length + d0 + (s0 + n - s0)) := by omega
          refine ⟨vj, ?_, ?_⟩
          · rw [hfC3.2.1.2 (ram.length + j) hneH' hout3,
              hfC2.2.1.2 (ram.length + j) hneH' hout2]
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
            have hneH' : ∀ x, cellAddr x ≠ some (ram.length + j) :=
              fun x hEq => hdisjC2.2.1 x (ram.length + j) hEq ⟨by omega, by omega⟩
            have hout3 : ¬ (ram.length + (d0 + n) ≤ ram.length + j ∧
                ram.length + j < ram.length + (d0 + n) + (lenD - (d0 + n))) := by omega
            refine ⟨vj, ?_, ?_⟩
            · rw [hfC3.2.1.2 (ram.length + j) hneH' hout3]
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
              simpa [hlenP, haddIdx] using hvjEnc)
      (fun _ h1 h2 => by omega)
    cases hst2 : st1.allocCell (physArrBody out) with
    | mk aNew st2 =>
      rw [hst2] at halloc
      obtain ⟨hext, _, _, hencRes, _, _, hram2⟩ := halloc
      obtain ⟨_, midDec, hcallDec, hretRes⟩ := evalExpr_seq_inv hrest10
      obtain ⟨_, _, hvD2, hfnDec⟩ := evalExpr_call1_inv hcallDec
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD2 (by simpa using hluPd)
      rcases midDec with ⟨h3, r3⟩
      obtain ⟨rfl, _, fuel, st3, hdecD, _, hram3⟩ :=
        rt_rc_dec_a_spec sc rt hfnDec hram2 (hext pd addrD hAddrD).1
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
      refine ⟨rfl, fuel, .ptr aNew, st3, _, _, fun lc => ?_, hext, hencRes, hram3⟩
      exact evalArr_of_placeCopy_nonempty
        (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, PhysPVal.asNat,
          asArr_ptr_arr hstCellS hCtorS, asArr_ptr_arr hstCellD hCtorD, hcsMap])
        hneNil rfl hincAll hst2
        (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, hdecD])

/-- 20. Backward spec for `rt_arr_copy_slice(src, so_lo, so_hi, dst, do_lo, do_hi, len_lo, len_hi)`
(returns `ArrVal`, consumes `dst` via `rt_rc_dec_a`). -/
theorem rt_arr_copy_slice_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvSrc pvDst : PhysVal} {mvSrc mvDst : MutSourceValue F}
    {srcOff dstOff copyLen : Nat} {soLo soHi doLo doHi lLo lHi : F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrCopySliceName
      [mvSrc, .field soLo, .field soHi, mvDst, .field doLo, .field doHi, .field lLo, .field lHi]
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencSrc : EncArrVal cellAddr cellClass pvSrc mvSrc)
    (hSOU : PrimSpec.U64Val soLo soHi srcOff)
    (hencDst : EncArrVal cellAddr cellClass pvDst mvDst)
    (hDOU : PrimSpec.U64Val doLo doHi dstOff)
    (hLU : PrimSpec.U64Val lLo lHi copyLen) :
    heap' = heap ∧
      ∃ (fuel : Nat) (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        (∀ lc, st.evalArr fuel .copySlice
          [pvSrc, .imm (.lit (.nat srcOff)), pvDst, .imm (.lit (.nat dstOff)),
           .imm (.lit (.nat copyLen))] lc = some (pv', st')) ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncArrVal cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrCopySlice hev
  simp only [fn_arr_copy_slice, MutExpr.map, MutPattern.map, letE, seqE, varE,
    litE, addE, subE, arrCellLiveE, arrVal0E, arrValSomeE, valEE,
    pArrVal0, pArrValSome, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  have hcsMap : ∀ (xs ys : List PhysVal),
      IxCC.Src.ArraySpec.copySliceList (xs.map PhysPVal.val) srcOff
        (ys.map PhysPVal.val) dstOff copyLen =
      (IxCC.Src.ArraySpec.copySliceList xs srcOff ys dstOff copyLen).map PhysPVal.val := by
    intro xs ys
    simp [IxCC.Src.ArraySpec.copySliceList, IxCC.Src.ArraySpec.extractList,
      List.map_take, List.map_drop]
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨vSrc, vDst, _, hvSrc, hvDst, rfl⟩ := evalExpr_tuple2_inv hscrutA
    obtain ⟨hvSrcEq, rfl⟩ := evalExpr_var_eq hvSrc rfl; subst vSrc
    obtain ⟨hvDstEq, rfl⟩ := evalExpr_var_eq hvDst rfl; subst vDst
    cases hencSrc with
    | arr0 =>
      cases hencDst with
      | arr0 =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self,
          ↓reduceIte, bind, Option.bind, pure, List.append_nil] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbrA
        cases hfin
        refine ⟨rfl, 1, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass,
          fun lc => ?_, .refl _ _, .arr0, hram⟩
        exact evalArr_of_placeEmpty
          (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr, PhysPVal.asNat,
            asArr_arr0, IxCC.Src.ArraySpec.copySliceList, IxCC.Src.ArraySpec.extractList])
          (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])
      | @some pd addrD hAddrD hClassD =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        obtain ⟨rcValD, lenValD, dataValD, hgetCellD, htyCellD, hmatchLD⟩ :=
          evalExpr_letArrCellLive_wild_read_inv hbrA rfl
        obtain ⟨rcD, lenD, baseD, capD, pbD, hstCellD, _, _, _, _, hCtorD, hLenDPos, hLenDLeCap,
          hCapDLt, hFieldsDLen, hBaseDEnd, hcvEqD, hElemsD, _⟩ :=
          ramRel_get_live_arrCell hram hAddrD hgetCellD htyCellD
        simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEqD
        obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEqD
        cases hmatchLD with
        | matchValue hscrutLD hselLD hbrLD =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutLD rfl
          have hne0D : ((0 : Nat) : F) ≠ (lenD : F) := fun h0 => by
            have := (smallCast_rc_eq_zero sc (by omega)).mp h0; omega
          simp only [selectArm, MutPattern.bindings] at hselLD
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne0D)] at hselLD
          obtain ⟨rfl, rfl⟩ := hselLD
          have hoD := ramRel_cellOwnsSlice_of_arr hram hAddrD hgetCellD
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
            rt_arr_copy_inc_spec sc rt hfnC hram1 (by simp; omega)
              hNoHdrD hdisj1 (Or.inl hBaseDEnd)
              (by unfold rcLimit; omega) (by omega) (by omega)
              (by unfold rcLimit; omega)
              (fun _ => ⟨hLenDLeCap, by omega⟩) (by omega)
              (fun k hk => by
                obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsD k (by omega)
                refine ⟨vk, ?_, hvkEnc⟩
                rw [Nat.zero_add, List.getElem?_append_left (by omega)]
                exact hvkGet)
          obtain ⟨vRes, midAlloc2, hcallAlloc, hrest3⟩ := evalExpr_letBind_inv hrest2
          obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hmidAlloc2⟩ :=
            evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
          obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
          cases hmidA; rw [hmidAlloc2] at hrest3
          have halloc := ramRel_allocArrCell hramC hdisjC hLenDPos (le_refl lenD) (by omega)
            (elems := pbD.fields) hFieldsDLen
            (fun j hj => by
              obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsD j hj
              refine ⟨vj, ?_, hvjEnc⟩
              have h1 := hcp j (by omega)
              simp only [Nat.zero_add] at h1
              rw [h1, List.getElem?_append_left (by omega)]
              exact hvjGet)
            (fun _ h1 h2 => by omega)
          cases hst2 : st1.allocCell (physArrBody pbD.fields) with
          | mk aNew st2 =>
            rw [hst2] at halloc
            obtain ⟨hext, _, _, hencRes, _, _, hram2⟩ := halloc
            obtain ⟨_, midDec, hcallDec, hretRes⟩ := evalExpr_seq_inv hrest3
            obtain ⟨_, _, hvD2, hfnDec⟩ := evalExpr_call1_inv hcallDec
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvD2 rfl
            rcases midDec with ⟨h3, r3⟩
            obtain ⟨rfl, _, fuel, st3, hdecD, _, hram3⟩ :=
              rt_rc_dec_a_spec sc rt hfnDec hram2 (hext pd addrD hAddrD).1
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
            refine ⟨rfl, fuel, .ptr aNew, st3, _, _, fun lc => ?_,
              hext, hencRes, hram3⟩
            exact evalArr_of_placeCopy_nonempty
              (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
                PhysPVal.asNat, asArr_arr0, asArr_ptr_arr hstCellD hCtorD, hcsArr0])
              hneNil rfl hincD hst2
              (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, hdecD])
    | @some ps addrS hAddrS hClassS =>
      cases hencDst with
      | arr0 =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        obtain ⟨rcValS, lenValS, dataValS, hgetCellS, htyCellS, hrest0⟩ :=
          evalExpr_letArrCellLive_wild_read_inv hbrA rfl
        obtain ⟨rcS, lenS, baseS, capS, pbS, hstCellS, _, _, _, _, hCtorS, hLenSPos, hLenSLeCap,
          hCapSLt, hFieldsSLen, hBaseSEnd, hcvEqS, hElemsS, _⟩ :=
          ramRel_get_live_arrCell hram hAddrS hgetCellS htyCellS
        simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEqS
        obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEqS
        obtain ⟨vS0, midS0, hclampS0, hrest1⟩ := evalExpr_letBind_inv hrest0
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
            have hoS := ramRel_cellOwnsSlice_of_arr hram hAddrS hgetCellS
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
                sc rt hfnC hram1 (by simp; omega)
                hNoHdrS hdisj1 (Or.inl hBaseSEnd)
                (by omega) (by omega) (by omega) (by unfold rcLimit; omega)
                (fun _ => ⟨by omega, by omega⟩) (by omega)
                (fun k hk => by
                  obtain ⟨vk, hvkGet, hvkEnc⟩ := hElemsS (s0 + k) (by omega)
                  refine ⟨vk, ?_, by simpa [out] using hvkEnc⟩
                  rw [List.getElem?_append_left (by omega)]; exact hvkGet)
            obtain ⟨vL, vD, _, hMidA, rMidA, hvL, hvD, rfl, hfin⟩ :=
              evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
            obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD rfl
            cases hmidA; cases hfin
            have halloc := ramRel_allocArrCell hramC hdisjC (by omega) (le_refl n) (by omega)
              (elems := out) hcsLen
              (fun j hj => by
                obtain ⟨vj, hvjGet, hvjEnc⟩ := hElemsS (s0 + j) (by omega)
                refine ⟨vj, ?_, by simpa [out] using hvjEnc⟩
                have h1 := hcp j (by omega)
                simp only [Nat.zero_add] at h1
                rw [h1, List.getElem?_append_left (by omega)]
                exact hvjGet)
              (fun _ h1 h2 => by omega)
            cases hst2 : st1.allocCell (physArrBody out) with
            | mk aNew st2 =>
              rw [hst2] at halloc
              obtain ⟨hext, _, _, hencRes, _, _, hram2⟩ := halloc
              refine ⟨rfl, 1, .ptr aNew, st2, _, _, fun lc => ?_,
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
      | @some pd addrD hAddrD hClassD =>
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
          bind, Option.bind, pure, List.append_nil] at hselA
        obtain ⟨rfl, rfl⟩ := hselA
        obtain ⟨rcValS, lenValS, dataValS, hgetCellS, htyCellS, hrestD⟩ :=
          evalExpr_letArrCellLive_wild_read_inv hbrA rfl
        obtain ⟨rcS, lenS, baseS, capS, pbS, hstCellS, _, _, _, _, hCtorS, hLenSPos, hLenSLeCap,
          hCapSLt, hFieldsSLen, hBaseSEnd, hcvEqS, hElemsS, _⟩ :=
          ramRel_get_live_arrCell hram hAddrS hgetCellS htyCellS
        simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEqS
        obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEqS
        obtain ⟨rcValD, lenValD, dataValD, hgetCellD, htyCellD, hbodyPP⟩ :=
          evalExpr_letArrCellLive_wild_read_inv hrestD rfl
        obtain ⟨rcD, lenD, baseD, capD, pbD, hstCellD, _, _, _, _, hCtorD, hLenDPos, hLenDLeCap,
          hCapDLt, hFieldsDLen, hBaseDEnd, hcvEqD, hElemsD, _⟩ :=
          ramRel_get_live_arrCell hram hAddrD hgetCellD htyCellD
        simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEqD
        obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEqD
        have hoS := ramRel_cellOwnsSlice_of_arr hram hAddrS hgetCellS
        have hoD := ramRel_cellOwnsSlice_of_arr hram hAddrD hgetCellD
        exact rt_arr_copy_slice_pp_body sc rt hbodyPP
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hSOU hDOU hLU hram hAddrD hstCellS hstCellD
          (hram.sliceNoCell ps baseS capS hoS)
          (hram.sliceNoCell pd baseD capD hoD)
          hCtorS hLenSLeCap hCapSLt hFieldsSLen hBaseSEnd hElemsS
          hCtorD hLenDPos hLenDLeCap hCapDLt hFieldsDLen hBaseDEnd hElemsD

/-- If `rt_arr_of_list` succeeds, `listInfo` must be `some (nilIdx, consIdx)`. -/
theorem rt_arr_of_list_listInfo_some
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {mvXs : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrOfListName [mvXs] s res s') :
    ∃ nilIdx consIdx, listInfo = some (nilIdx, consIdx) := by
  cases hli : listInfo with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have hfn := rt.hasArrOfList
    rw [hli] at hfn
    have hbody := evalFn_hasMutFn_inv hfn hev
    simp only [fn_arr_of_list] at hbody
    exact False.elim (trapArrValE_impossible hbody)

/-- 21. Backward spec for `rt_arr_of_list(xs)` (takes `Val`, returns `ArrVal`). -/
theorem rt_arr_of_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvXs : PhysVal} {mvXs : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrOfListName [mvXs] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencXs : EncVal ctors cellAddr cellClass pvXs mvXs)
    (hcanonV : PhysVal.canonicalCtor ctors pvXs)
    (hcanonS : PhysState.canonicalCtors ctors st) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        st.evalArr 0 .ofList [pvXs] (some (nilC, consC)) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncArrVal cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrOfList hev
  simp only [fn_arr_of_list, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    arrCellLiveE, arrVal0E, arrValSomeE, valEE,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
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
      refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass, ?_,
        .refl _ _, .arr0, hram⟩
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
      obtain ⟨vL, vD2, _, hMidA, rMidA, hvL, hvD2, rfl, hfin⟩ :=
        evalExpr_arrValSome_alloc_arrCellLive_inv hcallAlloc
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvL rfl
      obtain ⟨rfl, hmidA⟩ := evalExpr_var_eq hvD2 rfl
      cases hmidA; cases hfin
      have halloc := ramRel_allocArrCell hramF hdisjF (by omega) (le_refl xs.length) hxsLt
        (elems := xs) rfl
        (fun j hj => by simpa [Nat.zero_add] using hwritten j hj)
        (fun _ h1 h2 => by omega)
      cases hst2 : st1.allocCell (physArrBody xs) with
      | mk aNew st2 =>
        rw [hst2] at halloc
        obtain ⟨hext, _, _, hencRes, _, _, hram2⟩ := halloc
        have hneNil : xs ≠ [] := fun heq => hlen0 (by simp [heq])
        refine ⟨rfl, .ptr aNew, st2, _, _, ?_, hext, hencRes, hram2⟩
        exact evalArr_of_placeCopy_nonempty
          (by simp [IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asList, hxsList])
          hneNil rfl hincXs hst2
          (by simp [IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList])

/-- If `rt_arr_to_list` succeeds, `listInfo` must be `some (nilIdx, consIdx)`. -/
theorem rt_arr_to_list_listInfo_some
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (rt : RuntimeEnv ctors listInfo prog)
    {mvA : MutSourceValue F} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrToListName [mvA] s res s') :
    ∃ nilIdx consIdx, listInfo = some (nilIdx, consIdx) := by
  cases hli : listInfo with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have hfn := rt.hasArrToList
    rw [hli] at hfn
    have hbody := evalFn_hasMutFn_inv hfn hev
    simp only [fn_arr_to_list] at hbody
    exact False.elim (trapValE_impossible hbody)

/-- 22. Backward spec for `rt_arr_to_list(a)` (takes `ArrVal`, returns `Val`). -/
theorem rt_arr_to_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {nilIdx consIdx : Nat}
    {nilC consC : IxCC.Fir.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors (some (nilIdx, consIdx)) prog)
    (hpins : ListPins ctors nilIdx consIdx nilC consC)
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvA : PhysVal} {mvA : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtArrToListName [mvA] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hencA : EncArrVal cellAddr cellClass pvA mvA) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        st.evalArr 0 .toList [pvA] (some (nilC, consC)) = some (pv', st') ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncVal ctors cellAddr' cellClass' pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  have hfnBody := evalFn_hasMutFn_inv rt.hasArrToList hev
  simp only [fn_arr_to_list, MutExpr.map, MutPattern.map, varE, litE, valC0E,
    pArrVal0, pArrValSome, pArrCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  obtain ⟨eNil, hNilCe, heNilAr⟩ := hpins.hNilEntry
  have hencNil : EncVal ctors cellAddr cellClass (.imm (.ctor0 nilC))
      (.construct valEnumName "C0" [.field (nilIdx : F)]) :=
    .ctor0 hpins.hNilNeArr hNilCe heNilAr hpins.hNilCFieldless
  cases hfnBody with
  | matchValue hscrutA hselA hbrA =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutA rfl
    cases hencA with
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
    | @some a addr hAddr hClassA =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselA
      obtain ⟨rfl, rfl⟩ := hselA
      obtain ⟨rcVal, lenVal, dataVal, hgetCell, htyCell, hcallLoop⟩ :=
        evalExpr_letArrCellLive_wild_read_inv hbrA rfl
      obtain ⟨rc, len, base, cap, pb, hstCell, _, _, _, _, hCtor, hLenPos, hLenLeCap, hCapLt,
        hFieldsLen, hBaseEnd, hcvEq, hElems, _⟩ :=
        ramRel_get_live_arrCell hram hAddr hgetCell htyCell
      simp only [MutValue.construct.injEq, List.cons.injEq] at hcvEq
      obtain ⟨_, _, rfl, rfl, rfl, _⟩ := hcvEq
      have hoA := ramRel_cellOwnsSlice_of_arr hram hAddr hgetCell
      have hNoHdr := hram.sliceNoCell a base cap hoA
      obtain ⟨_, _, _, _, _, _, hvData, hvLen, hvNil, hfnLoop⟩ :=
        evalExpr_call3_inv hcallLoop
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvData rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLen rfl
      obtain ⟨vIdx, hvIdx, rfl⟩ := evalExpr_construct1_inv hvNil
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvIdx
      obtain ⟨rfl, pv', st', cellAddr', cellClass', hstep, hext, hencRes, hram'⟩ :=
        rt_arr_to_list_loop_spec sc rt hpins hfnLoop hram hencNil hBaseEnd
          hNoHdr (by omega) hLenLeCap hFieldsLen hElems
      refine ⟨rfl, pv', st', cellAddr', cellClass', ?_, hext, hencRes, hram'⟩
      simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asArr,
        asArr_ptr_arr hstCell hCtor, physPvals_map_val, PhysState.allocList, hstep,
        IxCC.Own.Plain.arrSig, physConsumedVals, PhysState.rcDecList]

/-- Physical semantics step produced by any of the 12 `rt_arr_*` runtime helpers:
either a direct `PhysState.evalArr` step or one of the 6 specialized fast-path / write-first CoW
steps discharged in `HeapModel.lean` (`simHeap_replicate_one_opt_backward`,
`simHeap_replicate_opt_backward`, `simHeap_push_empty_opt_backward`,
`simHeap_{set,push,pop}_cow_writeFirst_backward`). -/
inductive ArrOpStep
    (op : IxCC.Src.ArrOp) (pvs : List PhysVal)
    (lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo))
    (st : PhysState) (pv' : PhysVal) (st' : PhysState) : Prop where
  | evalArr (fuel : Nat) (h : st.evalArr fuel op pvs lc = some (pv', st'))
  | replicateOne (pvV : PhysVal) (a : Nat)
      (hop : op = .replicate)
      (hpvs : pvs = [.imm (.lit (.nat 1)), pvV])
      (hpv' : pv' = .ptr a)
      (halloc : st.allocCell (physArrBody [pvV]) = (a, st'))
  | replicateMany (n : Nat) (pvV : PhysVal) (st₁ : PhysState) (a : Nat)
      (hop : op = .replicate)
      (hpvs : pvs = [.imm (.lit (.nat n)), pvV])
      (hn2 : 2 ≤ n)
      (hinc : st.rcInc pvV (n - 1) = some st₁)
      (hpv' : pv' = .ptr a)
      (halloc : st₁.allocCell (physArrBody (List.replicate n pvV)) = (a, st'))
  | pushEmpty (pvV : PhysVal) (a : Nat)
      (hop : op = .push)
      (hpvs : pvs = [.imm (.ctor0 (IxCC.Fir.arrInfo 0)), pvV])
      (hpv' : pv' = .ptr a)
      (halloc : st.allocCell (physArrBody [pvV]) = (a, st'))
  | setCowWriteFirst (a rc idx aNew : Nat) (pb : PhysBody) (pvV : PhysVal) (st₂ : PhysState)
      (hop : op = .set)
      (hpvs : pvs = [.ptr a, .imm (.lit (.nat idx)), pvV])
      (hcell : st.cells[a]? = some (PhysCell.live (rc + 2) pb))
      (hkey : pb.ctor.key = .arr)
      (hidx : idx < pb.fields.length)
      (hinc : (PhysState.mk (st.cells.set a (.live (rc + 1) pb))).rcIncList
        (pb.fields.take idx ++ pb.fields.drop (idx + 1)) = some st₂)
      (halloc : st₂.allocCell (physArrBody (pb.fields.set idx pvV)) = (aNew, st'))
      (hpv' : pv' = .ptr aNew)
  | pushCowWriteFirst (a rc aNew : Nat) (pb : PhysBody) (pvV : PhysVal) (st₂ : PhysState)
      (hop : op = .push)
      (hpvs : pvs = [.ptr a, pvV])
      (hcell : st.cells[a]? = some (PhysCell.live (rc + 2) pb))
      (hkey : pb.ctor.key = .arr)
      (hinc : (PhysState.mk (st.cells.set a (.live (rc + 1) pb))).rcIncList pb.fields = some st₂)
      (halloc : st₂.allocCell (physArrBody (pb.fields ++ [pvV])) = (aNew, st'))
      (hpv' : pv' = .ptr aNew)
  | popCowWriteFirst (a rc aNew : Nat) (pb : PhysBody) (st₂ : PhysState)
      (hop : op = .pop)
      (hpvs : pvs = [.ptr a])
      (hcell : st.cells[a]? = some (PhysCell.live (rc + 2) pb))
      (hkey : pb.ctor.key = .arr)
      (hlen2 : 2 ≤ pb.fields.length)
      (hinc : (PhysState.mk (st.cells.set a (.live (rc + 1) pb))).rcIncList
        pb.fields.dropLast = some st₂)
      (halloc : st₂.allocCell (physArrBody pb.fields.dropLast) = (aNew, st'))
      (hpv' : pv' = .ptr aNew)

/-- Evaluation soundness predicate for a single Fir `Arg` lowered via `argWithRep` in `locals`:
it denotes `pv` at its natural `MutRep`, evaluates purely under any `"_*"`-prefixed temporary
let-bindings (`ext ++ locals`), and is invariant across such extensions. -/
def ArgRepOk (ctors : List IxCC.Lam.CtorInfo) (prog : MutProgram F) (vm : VarMap)
    (locals : MutEnvironment F Nat)
    (cellAddr : Nat → Option Nat) (cellClass : Nat → HeapModel.SizeClass)
    (a : IxCC.Fir.Arg) (pv : PhysVal) : Prop :=
  ∀ src ae, argWithRep vm a = .ok (src, ae) →
    ∃ mv, EncRepVal ctors cellAddr cellClass src pv mv ∧
      ∀ ext s s' mv', (∀ p ∈ ext, p.1.toList.head? = some '_') →
        EvalExpr prog (ext ++ locals) (ae.map Nat.cast) s mv' s' →
        s' = s ∧ mv' = mv

/-- Discharge `ArgRepOk` from a variable-environment invariant (with non-`"_*"`-prefixed local
names, as produced by `Lower.freshLocal`) plus literal/erased denotations. -/
theorem argWithRep_enc
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F} {vm : VarMap}
    {locals : MutEnvironment F Nat}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {a : IxCC.Fir.Arg} {pv : PhysVal}
    (hvar : ∀ x vb, a = .var x → vm.lookup x = some vb →
      ∃ mv, locals.find? (·.1 == vb.name) = some (vb.name, mv) ∧
        EncRepVal ctors cellAddr cellClass vb.rep pv mv ∧
        vb.name.toList.head? ≠ some '_')
    (hlit : ∀ n, a = .lit (.nat n) → pv = .imm (.lit (.nat n)))
    (herased : a = .erased → pv = .imm .erased) :
    ArgRepOk ctors prog vm locals cellAddr cellClass a pv := by
  intro src ae harg
  cases a with
  | var x =>
    simp only [argWithRep] at harg
    cases hlu : vm.lookup x with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at harg
    | some vb =>
      rw [hlu] at harg
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
      obtain ⟨rfl, rfl⟩ := harg
      obtain ⟨mv, hloc, henc, hnoUnder⟩ := hvar x vb rfl hlu
      refine ⟨mv, henc, fun ext s s' mv' hext hev => ?_⟩
      have hnot : ∀ p ∈ ext, p.1 ≠ vb.name := fun p hp heq => hnoUnder (heq ▸ hext p hp)
      have hfind : (ext ++ locals).find? (·.1 == vb.name) = some (vb.name, mv) := by
        rw [find?_append_of_not_mem hnot]; exact hloc
      simp only [varE, MutExpr.map] at hev
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hev hfind
      exact ⟨rfl, rfl⟩
  | erased =>
    simp only [argWithRep, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
    obtain ⟨rfl, rfl⟩ := harg
    have hpv := herased rfl; subst hpv
    refine ⟨.tuple [], .irr, fun ext s s' mv' _ hev => ?_⟩
    simp only [unitE, MutExpr.map, List.map_nil] at hev
    obtain ⟨rfl, rfl⟩ := evalExpr_tuple_nil_inv hev
    exact ⟨rfl, rfl⟩
  | lit l =>
    cases l with
    | str s => simp [argWithRep, throw, throwThe, MonadExceptOf.throw] at harg
    | nat n =>
      have hpv := hlit n rfl; subst hpv
      simp only [argWithRep] at harg
      by_cases h8 : n < 2 ^ 8
      · simp only [h8, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
        obtain ⟨rfl, rfl⟩ := harg
        refine ⟨.field (n : F), .u8 h8, fun _ _ _ _ _ hev => ?_⟩
        simp only [litE, MutExpr.map] at hev
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hev; exact ⟨rfl, rfl⟩
      · by_cases h16 : n < 2 ^ 16
        · simp only [h8, h16, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at harg
          obtain ⟨rfl, rfl⟩ := harg
          refine ⟨.field (n : F), .u16 h16, fun _ _ _ _ _ hev => ?_⟩
          simp only [litE, MutExpr.map] at hev
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hev; exact ⟨rfl, rfl⟩
        · by_cases h32 : n < 2 ^ 32
          · simp only [h8, h16, h32, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at harg
            obtain ⟨rfl, rfl⟩ := harg
            refine ⟨.field (n : F), .u32 h32, fun _ _ _ _ _ hev => ?_⟩
            simp only [litE, MutExpr.map] at hev
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hev; exact ⟨rfl, rfl⟩
          · by_cases h64 : n < natLimit
            · simp only [h8, h16, h32, h64, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at harg
              obtain ⟨rfl, rfl⟩ := harg
              refine ⟨.tuple [.field ((n % limbLimit : Nat) : F),
                  .field ((n / limbLimit : Nat) : F)],
                .u64 (PrimSpec.U64Val.of_lt_natLimit h64), fun _ _ _ _ _ hev => ?_⟩
              simp only [litE, MutExpr.map, List.map_cons, List.map_nil] at hev
              obtain ⟨v1, v2, mid, h1, h2, rfl⟩ := evalExpr_tuple2_inv hev
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv h1
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv h2
              exact ⟨rfl, rfl⟩
            · have h256 : ¬(n < 256) := by omega
              have h65536 : ¬(n < 65536) := by omega
              have h4294967296 : ¬(n < 4294967296) := by omega
              simp [h256, h65536, h4294967296, h64, throw, throwThe, MonadExceptOf.throw] at harg

/-- Evaluating `argCoerced vm dst a` under any `"_*"`-prefixed extension of `locals` is pure and
yields `EncRepVal ... dst pv mv'`. -/
theorem evalExpr_argCoerced_inv
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {vm : VarMap} {locals ext : MutEnvironment F Nat}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {dst : MutRep} {a : IxCC.Fir.Arg} {pv : PhysVal} {e : MutExpr Nat}
    {s s' : MutStore F} {mv' : MutSourceValue F}
    (harg : ArgRepOk ctors prog vm locals cellAddr cellClass a pv)
    (hext : ∀ p ∈ ext, p.1.toList.head? = some '_')
    (hco : argCoerced vm dst a = .ok e)
    (hev : EvalExpr prog (ext ++ locals) (e.map Nat.cast) s mv' s') :
    s' = s ∧ EncRepVal ctors cellAddr cellClass dst pv mv' := by
  unfold argCoerced at hco
  simp only [bind, Except.bind, pure, Except.pure] at hco
  cases haw : argWithRep vm a with
  | error err => simp [haw] at hco
  | ok p =>
    rw [haw] at hco
    simp only [Except.ok.injEq] at hco
    subst hco
    obtain ⟨mv, henc, heval⟩ := harg p.1 p.2 haw
    exact evalExpr_coerceRep_pure_backward sc rt hev (fun mv0 mid h0 => by
      obtain ⟨rfl, rfl⟩ := heval ext s mid mv0 hext h0
      exact ⟨rfl, henc⟩)

/-- Local mirror of `Lower`'s `withU64Limbs` (definitionally identical, used by `arrPrimE_*_eq`). -/
private def withU64Limbs' (vm : VarMap) (loNm hiNm : String) (a : IxCC.Fir.Arg)
    (k : MutExpr Nat → MutExpr Nat → Except String (MutExpr Nat)) : Except String (MutExpr Nat) := do
  let (src, e) ← argWithRep vm a
  if src.isSmallNat then
    k e (litE 0)
  else
    let body ← k (varE loNm) (varE hiNm)
    return .letValue (.tuple [.bind loNm, .bind hiNm]) (coerceRep src .u64 e) body

private theorem arrPrimE_replicate_eq (vm : VarMap) (n v : IxCC.Fir.Arg) :
    arrPrimE vm .replicate [n, v] =
      (do
        let ve ← argCoerced vm .val v
        let body ← withU64Limbs' vm "_nlo" "_nhi" n fun lo hi =>
          pure (.call rtArrReplicateName [lo, hi, ve])
        return (.arr, body)) := rfl

private theorem arrPrimE_set_eq (vm : VarMap) (a idx v : IxCC.Fir.Arg) :
    arrPrimE vm .set [a, idx, v] =
      (do
        let ae ← argCoerced vm .arr a
        let ve ← argCoerced vm .val v
        let body ← withU64Limbs' vm "_ilo" "_ihi" idx fun lo hi =>
          pure (.call rtArrSetName [ae, lo, hi, ve])
        return (.arr, body)) := rfl

private theorem arrPrimE_extract_eq (vm : VarMap) (a s e : IxCC.Fir.Arg) :
    arrPrimE vm .extract [a, s, e] =
      (do
        let ae ← argCoerced vm .arr a
        let body ← withU64Limbs' vm "_slo" "_shi" s fun sLo sHi =>
          withU64Limbs' vm "_elo" "_ehi" e fun eLo eHi =>
            pure (.call rtArrExtractName [ae, sLo, sHi, eLo, eHi])
        return (.arr, body)) := rfl

private theorem arrPrimE_copySlice_eq (vm : VarMap) (src so dst do_ len : IxCC.Fir.Arg) :
    arrPrimE vm .copySlice [src, so, dst, do_, len] =
      (do
        let srcE ← argCoerced vm .arr src
        let dstE ← argCoerced vm .arr dst
        let body ← withU64Limbs' vm "_solo" "_sohi" so fun soLo soHi =>
          withU64Limbs' vm "_dolo" "_dohi" do_ fun doLo doHi =>
            withU64Limbs' vm "_llo" "_lhi" len fun lLo lHi =>
              pure (.call rtArrCopySliceName [srcE, soLo, soHi, dstE, doLo, doHi, lLo, lHi])
        return (.arr, body)) := rfl

/-- Backward inversion for `withU64Limbs'`: extracts `pv = .imm (.lit (.nat n))` and
`PrimSpec.U64Val lo hi n` along with pure evaluation of `loE`/`hiE` under any further
non-shadowing `"_*"`-prefixed temporary bindings `ext2`. -/
private theorem evalExpr_withU64Limbs'_inv
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    {vm : VarMap} {locals ext : MutEnvironment F Nat}
    {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {loNm hiNm : String} {a : IxCC.Fir.Arg} {pv : PhysVal}
    {k : MutExpr Nat → MutExpr Nat → Except String (MutExpr Nat)} {expr : MutExpr Nat}
    {s s' : MutStore F} {res : MutSourceValue F}
    (hlo : loNm.toList.head? = some '_') (hhi : hiNm.toList.head? = some '_') (hne : loNm ≠ hiNm)
    (hext : ∀ p ∈ ext, p.1.toList.head? = some '_')
    (harg : ArgRepOk ctors prog vm locals cellAddr cellClass a pv)
    (hw : withU64Limbs' vm loNm hiNm a k = .ok expr)
    (hev : EvalExpr prog (ext ++ locals) (expr.map Nat.cast) s res s') :
    ∃ (n : Nat) (lo hi : F) (loE hiE body : MutExpr Nat) (ext1 : MutEnvironment F Nat),
      pv = .imm (.lit (.nat n)) ∧
      PrimSpec.U64Val lo hi n ∧
      k loE hiE = .ok body ∧
      (∀ p ∈ ext1, p.1.toList.head? = some '_' ∧ (p.1 = loNm ∨ p.1 = hiNm)) ∧
      (∀ ext2 s1 s2 mv, (∀ p ∈ ext2, p.1.toList.head? = some '_' ∧ p.1 ≠ loNm ∧ p.1 ≠ hiNm) →
        EvalExpr prog (ext2 ++ ext1 ++ ext ++ locals) (loE.map Nat.cast) s1 mv s2 →
          s2 = s1 ∧ mv = .field lo) ∧
      (∀ ext2 s1 s2 mv, (∀ p ∈ ext2, p.1.toList.head? = some '_' ∧ p.1 ≠ loNm ∧ p.1 ≠ hiNm) →
        EvalExpr prog (ext2 ++ ext1 ++ ext ++ locals) (hiE.map Nat.cast) s1 mv s2 →
          s2 = s1 ∧ mv = .field hi) ∧
      EvalExpr prog (ext1 ++ ext ++ locals) (body.map Nat.cast) s res s' := by
  unfold withU64Limbs' at hw
  simp only [bind, Except.bind, pure, Except.pure] at hw
  cases haw : argWithRep vm a with
  | error err => simp [haw] at hw
  | ok p =>
    rcases p with ⟨src, ae⟩
    rw [haw] at hw
    obtain ⟨mv, henc, heval⟩ := harg src ae haw
    by_cases hsm : src.isSmallNat = true
    · simp only [hsm, ↓reduceIte] at hw
      obtain ⟨n, hnLimb, rfl, rfl⟩ := henc.nat_of_isSmallNat hsm
      refine ⟨n, (n : F), ((0 : Nat) : F), ae, litE 0, expr, [], rfl,
        by simpa using (PrimSpec.U64Val.of_lt_limb (F := F) hnLimb), hw,
        fun _ hm => by simp at hm, ?_, ?_, by simpa using hev⟩
      · intro ext2 s1 s2 mv2 hext2 hev2
        have hall : ∀ p ∈ ext2 ++ ext, p.1.toList.head? = some '_' := by
          intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact (hext2 p h1).1
          · exact hext p h2
        simp only [List.append_nil] at hev2
        exact heval (ext2 ++ ext) s1 s2 mv2 hall hev2
      · intro _ s1 s2 mv2 _ hev2
        simp only [litE, MutExpr.map] at hev2
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hev2
        exact ⟨rfl, rfl⟩
    · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hw
      cases hk : k (varE loNm) (varE hiNm) with
      | error err => simp [hk] at hw
      | ok body =>
        rw [hk] at hw
        simp only [Except.ok.injEq] at hw
        subst hw
        simp only [MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hev
        cases hev with
        | letValue hco hpat hbody =>
          obtain ⟨rfl, henc64⟩ := evalExpr_coerceRep_pure_backward sc rt hco (fun mv0 mid h0 => by
            obtain ⟨rfl, rfl⟩ := heval ext s mid mv0 hext h0
            exact ⟨rfl, henc⟩)
          cases henc64 with
          | @u64 n lo hi hU64 =>
            simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
              List.cons_append, List.nil_append, List.append_nil, Option.some.injEq] at hpat
            subst hpat
            refine ⟨n, lo, hi, varE loNm, varE hiNm, body,
              [(loNm, .field lo), (hiNm, .field hi)], rfl, hU64, hk, ?_, ?_, ?_, by simpa using hbody⟩
            · intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · exact ⟨hlo, Or.inl rfl⟩
              · exact ⟨hhi, Or.inr rfl⟩
            · intro ext2 s1 s2 mv2 hext2 hev2
              have hnot : ∀ p ∈ ext2, p.1 ≠ loNm := fun p hp => (hext2 p hp).2.1
              have hlu : (ext2 ++ [(loNm, MutValue.field lo), (hiNm, MutValue.field hi)] ++
                  ext ++ locals).find? (·.1 == loNm) = some (loNm, MutValue.field lo) := by
                rw [List.append_assoc, List.append_assoc, find?_append_of_not_mem hnot]
                simp
              simp only [varE, MutExpr.map] at hev2
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hev2 hlu
              exact ⟨rfl, rfl⟩
            · intro ext2 s1 s2 mv2 hext2 hev2
              have hnot : ∀ p ∈ ext2, p.1 ≠ hiNm := fun p hp => (hext2 p hp).2.2
              have hlu : (ext2 ++ [(loNm, MutValue.field lo), (hiNm, MutValue.field hi)] ++
                  ext ++ locals).find? (·.1 == hiNm) = some (hiNm, MutValue.field hi) := by
                rw [List.append_assoc, List.append_assoc, find?_append_of_not_mem hnot]
                simp [beq_false_of_ne hne]
              simp only [varE, MutExpr.map] at hev2
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hev2 hlu
              exact ⟨rfl, rfl⟩

/-- 23. Unified backward spec for all 12 `ArrOp`s lowered directly by `arrPrimE` onto `ArrVal`
and unboxed limbs, returning `EncRepVal ... retRep pv' res`. -/
theorem rt_arr_op_spec
    {ctors : List IxCC.Lam.CtorInfo} {listInfo : Option (Nat × Nat)} {prog : MutProgram F}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors listInfo prog)
    (hlistPins : ∀ nilIdx consIdx, listInfo = some (nilIdx, consIdx) →
      ∃ nilC consC, lc = some (nilC, consC) ∧ ListPins ctors nilIdx consIdx nilC consC)
    {vm : VarMap} {locals : MutEnvironment F Nat}
    {op : IxCC.Src.ArrOp} {args : List IxCC.Fir.Arg} {retRep : MutRep} {expr : MutExpr Nat}
    (hlow : arrPrimE vm op args = .ok (retRep, expr))
    {st : PhysState} {cellAddr : Nat → Option Nat} {cellClass : Nat → HeapModel.SizeClass}
    {pvs : List PhysVal}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals (expr.map Nat.cast) (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st cellAddr cellClass ram)
    (hargs : List.Forall₂ (ArgRepOk ctors prog vm locals cellAddr cellClass) args pvs)
    (hcans : ∀ pv ∈ pvs, PhysVal.canonicalCtor ctors pv)
    (hcanonS : PhysState.canonicalCtors ctors st) :
    heap' = heap ∧
      ∃ (pv' : PhysVal) (st' : PhysState)
        (cellAddr' : Nat → Option Nat) (cellClass' : Nat → HeapModel.SizeClass),
        ArrOpStep op pvs lc st pv' st' ∧
        CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
        EncRepVal ctors cellAddr' cellClass' retRep pv' res ∧
        RamRel ctors st' cellAddr' cellClass' ram' := by
  cases op with
  | toLimbs | ofLimbs =>
    simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | empty =>
    rcases args with _ | ⟨cap, _ | _⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons hcap hnil =>
        cases hnil
        rename_i pvCap
        unfold arrPrimE at hlow
        simp only [bind, Except.bind, pure, Except.pure] at hlow
        cases haw : argWithRep vm cap with
        | error err => simp [haw] at hlow
        | ok p =>
          rcases p with ⟨srcCap, capE⟩
          rw [haw] at hlow
          obtain ⟨mvCap, hencCap, hevalCap⟩ := hcap srcCap capE haw
          by_cases hnat : srcCap.isNat = true
          · simp only [hnat, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hlow
            obtain ⟨rfl, rfl⟩ := hlow
            simp only [arrVal0E, MutExpr.map, List.map_nil] at hev
            obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hev
            cases hfin
            obtain ⟨n, _, rfl⟩ := hencCap.nat_of_isNat hnat
            refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass,
              .evalArr 0 ?_, .refl _ _, .arr .arr0, hram⟩
            simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asNat, physPvals,
              PhysState.placeArr, PhysState.placeEmpty, IxCC.Own.Plain.arrSig, physConsumedVals,
              PhysState.rcDecList]
          · by_cases hval : srcCap == .val
            · have hsrcVal : srcCap = .val := beq_iff_eq.mp hval
              subst hsrcVal
              simp only [hnat, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                Except.ok.injEq, Prod.mk.injEq] at hlow
              obtain ⟨rfl, rfl⟩ := hlow
              simp only [MutExpr.map, MutPattern.map, pValN, arrVal0E,
                List.map_cons, List.map_nil] at hev
              cases hev with
              | matchValue hscrut hsel hbr =>
                obtain ⟨rfl, rfl⟩ := hevalCap [] (heap, ram) _ _ (fun _ hm => by simp at hm) hscrut
                cases hencCap with
                | val hV =>
                  cases hV with
                  | @nat n lo hi hU64 =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                      bind, Option.bind, pure, List.append_nil] at hsel
                    obtain ⟨rfl, rfl⟩ := hsel
                    obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbr
                    cases hfin
                    refine ⟨rfl, .imm (.ctor0 (IxCC.Fir.arrInfo 0)), st, cellAddr, cellClass,
                      .evalArr 0 ?_, .refl _ _, .arr .arr0, hram⟩
                    simp [PhysState.evalArr, IxCC.Src.ArrOp.eval, physPModel, PhysPVal.asNat,
                      physPvals, PhysState.placeArr, PhysState.placeEmpty, IxCC.Own.Plain.arrSig,
                      physConsumedVals, PhysState.rcDecList]
                  | erased | ctor0 _ _ _ _ | arr0 | ptrArr _ _ =>
                    simp only [selectArm, MutPattern.bindings] at hsel
                    obtain ⟨rfl, rfl⟩ := hsel
                    exact False.elim (trapArrValE_impossible hbr)
                  | @ptr _ _ scP _ _ =>
                    have hne : "N" ≠ valPtrCtorOf scP := (valPtrCtorOf_ne_N scP).symm
                    simp only [selectArm, MutPattern.bindings, hne, and_false, ↓reduceIte] at hsel
                    obtain ⟨rfl, rfl⟩ := hsel
                    exact False.elim (trapArrValE_impossible hbr)
            · simp only [hnat, hval, Bool.false_eq_true, ↓reduceIte,
                Except.ok.injEq, Prod.mk.injEq] at hlow
              obtain ⟨rfl, rfl⟩ := hlow
              simp only [seqE, MutExpr.map, MutPattern.map] at hev
              obtain ⟨_, _, _, htrap⟩ := evalExpr_seq_inv hev
              exact False.elim (trapArrValE_impossible htrap)
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | replicate =>
    rcases args with _ | ⟨n, _ | ⟨v, _ | _⟩⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons hn h1 =>
        cases h1 with
        | cons hv hnil =>
          cases hnil
          rename_i pvN pvV
          rw [arrPrimE_replicate_eq] at hlow
          simp only [bind, Except.bind, pure, Except.pure] at hlow
          cases hve : argCoerced vm .val v with
          | error err => simp [hve] at hlow
          | ok ve =>
            rw [hve] at hlow
            dsimp only at hlow
            cases hwb : withU64Limbs' vm "_nlo" "_nhi" n (fun lo hi =>
                Except.ok (.call rtArrReplicateName [lo, hi, ve])) with
            | error err => simp [hwb] at hlow
            | ok body =>
              rw [hwb, Except.ok.injEq, Prod.mk.injEq] at hlow
              obtain ⟨rfl, rfl⟩ := hlow
              obtain ⟨nNat, nLo, nHi, loE, hiE, callE, ext1, rfl, hU64, hcallEq, hext1,
                hloEval, hhiEval, hbodyEv⟩ :=
                evalExpr_withU64Limbs'_inv sc rt (by decide) (by decide) (by decide)
                  (ext := []) (fun _ hm => by simp at hm) hn hwb hev
              simp only [Except.ok.injEq] at hcallEq; subst hcallEq
              simp only [MutExpr.map, List.map_cons, List.map_nil] at hbodyEv
              obtain ⟨v1, v2, v3, mid1, mid2, mid3, h1, h2, h3, hfn⟩ := evalExpr_call3_inv hbodyEv
              obtain ⟨rfl, rfl⟩ := hloEval [] (heap, ram) mid1 v1 (fun _ hm => by simp at hm) h1
              obtain ⟨rfl, rfl⟩ := hhiEval [] (heap, ram) mid2 v2 (fun _ hm => by simp at hm) h2
              rw [List.append_nil] at h3
              obtain ⟨rfl, hencV⟩ :=
                evalExpr_argCoerced_inv sc rt hv (fun p hp => (hext1 p hp).1) hve h3
              cases hencV with
              | val hV =>
                obtain ⟨rfl, _, pv', st', cellAddr', cellClass', hext, hencRes, hram', hcases⟩ :=
                  rt_arr_replicate_spec sc rt hfn hram hU64 hV
                rcases hcases with ⟨_, fuel, hphysAll⟩ | ⟨rfl, a, rfl, hal⟩ |
                  ⟨hn2, st₁, a, hinc, rfl, hal⟩
                · exact ⟨rfl, pv', st', cellAddr', cellClass',
                    .evalArr fuel (hphysAll lc), hext, .arr hencRes, hram'⟩
                · exact ⟨rfl, .ptr a, st', cellAddr', cellClass',
                    .replicateOne pvV a rfl rfl rfl hal, hext, .arr hencRes, hram'⟩
                · exact ⟨rfl, .ptr a, st', cellAddr', cellClass',
                    .replicateMany nNat pvV st₁ a rfl rfl hn2 hinc rfl hal,
                    hext, .arr hencRes, hram'⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | size =>
    rcases args with _ | ⟨a, _ | _⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons ha hnil =>
        cases hnil
        rename_i pvA
        unfold arrPrimE at hlow
        simp only [bind, Except.bind, pure, Except.pure] at hlow
        cases hae : argCoerced vm .arr a with
        | error err => simp [hae] at hlow
        | ok ae =>
          rw [hae, Except.ok.injEq, Prod.mk.injEq] at hlow
          obtain ⟨rfl, rfl⟩ := hlow
          simp only [MutExpr.map, List.map_cons, List.map_nil] at hev
          obtain ⟨mvA, mid1, h1, hfn⟩ := evalExpr_call1_inv hev
          obtain ⟨rfl, hencA⟩ :=
            evalExpr_argCoerced_inv sc rt ha (ext := []) (fun _ hm => by simp at hm) hae h1
          cases hencA with
          | arr hA =>
            obtain ⟨rfl, rfl, len, _, hphysAll, _, hencRes⟩ := rt_arr_size_spec rt hfn hram hA
            exact ⟨rfl, .imm (.lit (.nat len)), st, cellAddr, cellClass,
              .evalArr 0 (hphysAll lc), .refl _ _, hencRes, hram⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | get =>
    rcases args with _ | ⟨a, _ | ⟨idx, _ | _⟩⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons ha h1 =>
        cases h1 with
        | cons hi hnil =>
          cases hnil
          rename_i pvA pvI
          unfold arrPrimE at hlow
          simp only [bind, Except.bind, pure, Except.pure] at hlow
          cases hae : argCoerced vm .arr a with
          | error err => simp [hae] at hlow
          | ok ae =>
            rw [hae] at hlow
            cases hie : argWithRep vm idx with
            | error err => simp [hie] at hlow
            | ok pi =>
              rcases pi with ⟨srcI, ie⟩
              rw [hie] at hlow
              obtain ⟨mvI, hencI, hevalI⟩ := hi srcI ie hie
              by_cases hsm : srcI.isSmallNat = true
              · simp only [hsm, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hlow
                obtain ⟨rfl, rfl⟩ := hlow
                obtain ⟨n, hnLimb, rfl, rfl⟩ := hencI.nat_of_isSmallNat hsm
                simp only [MutExpr.map, List.map_cons, List.map_nil] at hev
                obtain ⟨mvA, mvI', mid1, mid2, h1, h2, hfn⟩ := evalExpr_call2_inv hev
                obtain ⟨rfl, hencA⟩ :=
                  evalExpr_argCoerced_inv sc rt ha (ext := []) (fun _ hm => by simp at hm) hae h1
                obtain ⟨rfl, rfl⟩ :=
                  hevalI [] (heap, ram) mid2 mvI' (fun _ hm => by simp at hm) h2
                cases hencA with
                | arr hA =>
                  obtain ⟨rfl, rfl, pv', hphysAll, hencRes⟩ :=
                    rt_arr_get_u32_spec sc rt hfn hram hA hnLimb
                  exact ⟨rfl, pv', st, cellAddr, cellClass,
                    .evalArr 0 (hphysAll lc), .refl _ _, .val hencRes, hram⟩
              · simp only [hsm, Bool.false_eq_true, ↓reduceIte,
                  Except.ok.injEq, Prod.mk.injEq] at hlow
                obtain ⟨rfl, rfl⟩ := hlow
                simp only [MutExpr.map, MutPattern.map, varE, List.map_cons, List.map_nil] at hev
                cases hev with
                | letValue hcoI hpatI hcall =>
                  obtain ⟨rfl, henc64⟩ := evalExpr_coerceRep_pure_backward sc rt hcoI
                    (fun mv0 mid h0 => by
                      obtain ⟨rfl, rfl⟩ := hevalI [] (heap, ram) mid mv0
                        (fun _ hm => by simp at hm) h0
                      exact ⟨rfl, hencI⟩)
                  cases henc64 with
                  | @u64 n iLo iHi hU64 =>
                    simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                      pure, List.cons_append, List.nil_append, List.append_nil,
                      Option.some.injEq] at hpatI
                    subst hpatI
                    obtain ⟨mvA, vLo, vHi, mid1, mid2, mid3, h1, h2, h3, hfn⟩ :=
                      evalExpr_call3_inv hcall
                    have hextI : ∀ p ∈ ([("_ilo", MutValue.field iLo), ("_ihi", .field iHi)] :
                        MutEnvironment F Nat), p.1.toList.head? = some '_' := by
                      intro p hp
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                      rcases hp with rfl | rfl <;> (dsimp only; decide)
                    obtain ⟨rfl, hencA⟩ := evalExpr_argCoerced_inv sc rt ha hextI hae h1
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 rfl
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h3 rfl
                    cases hencA with
                    | arr hA =>
                      obtain ⟨rfl, rfl, pv', hphysAll, hencRes⟩ :=
                        rt_arr_get_spec sc rt hfn hram hA hU64
                      exact ⟨rfl, pv', st, cellAddr, cellClass,
                        .evalArr 0 (hphysAll lc), .refl _ _, .val hencRes, hram⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | set =>
    rcases args with _ | ⟨a, _ | ⟨idx, _ | ⟨v, _ | _⟩⟩⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons ha h1 =>
        cases h1 with
        | cons hi h2 =>
          cases h2 with
          | cons hv hnil =>
            cases hnil
            rename_i pvA pvI pvV
            rw [arrPrimE_set_eq] at hlow
            simp only [bind, Except.bind, pure, Except.pure] at hlow
            cases hae : argCoerced vm .arr a with
            | error err => simp [hae] at hlow
            | ok ae =>
              rw [hae] at hlow
              cases hve : argCoerced vm .val v with
              | error err => simp [hve] at hlow
              | ok ve =>
                rw [hve] at hlow
                dsimp only at hlow
                cases hwb : withU64Limbs' vm "_ilo" "_ihi" idx (fun lo hi =>
                    Except.ok (.call rtArrSetName [ae, lo, hi, ve])) with
                | error err => simp [hwb] at hlow
                | ok body =>
                  rw [hwb, Except.ok.injEq, Prod.mk.injEq] at hlow
                  obtain ⟨rfl, rfl⟩ := hlow
                  obtain ⟨idxNat, iLo, iHi, loE, hiE, callE, ext1, rfl, hU64, hcallEq, hext1,
                    hloEval, hhiEval, hbodyEv⟩ :=
                    evalExpr_withU64Limbs'_inv sc rt (by decide) (by decide) (by decide)
                      (ext := []) (fun _ hm => by simp at hm) hi hwb hev
                  simp only [Except.ok.injEq] at hcallEq; subst hcallEq
                  simp only [MutExpr.map, List.map_cons, List.map_nil] at hbodyEv
                  obtain ⟨v1, v2, v3, v4, mid1, mid2, mid3, mid4, h1, h2, h3, h4, hfn⟩ :=
                    evalExpr_call4_inv hbodyEv
                  rw [List.append_nil] at h1
                  obtain ⟨rfl, hencA⟩ :=
                    evalExpr_argCoerced_inv sc rt ha (fun p hp => (hext1 p hp).1) hae h1
                  obtain ⟨rfl, rfl⟩ :=
                    hloEval [] (heap, ram) mid2 v2 (fun _ hm => by simp at hm) h2
                  obtain ⟨rfl, rfl⟩ :=
                    hhiEval [] (heap, ram) mid3 v3 (fun _ hm => by simp at hm) h3
                  rw [List.append_nil] at h4
                  obtain ⟨rfl, hencV⟩ :=
                    evalExpr_argCoerced_inv sc rt hv (fun p hp => (hext1 p hp).1) hve h4
                  cases hencA with
                  | arr hA =>
                    cases hencV with
                    | val hV =>
                      obtain ⟨rfl, pv', st', cellAddr', cellClass', hext, hencRes, hram', hcases⟩ :=
                        rt_arr_set_spec sc rt hfn hram hA hU64 hV
                      rcases hcases with ⟨fuel, hphysAll⟩ |
                        ⟨aAddr, rc, aNew, pb, st₂, rfl, hcell, hkey, hidx, hinc, hal, rfl⟩
                      · exact ⟨rfl, pv', st', cellAddr', cellClass',
                          .evalArr fuel (hphysAll lc), hext, .arr hencRes, hram'⟩
                      · exact ⟨rfl, .ptr aNew, st', cellAddr', cellClass',
                          .setCowWriteFirst aAddr rc idxNat aNew pb pvV st₂ rfl rfl hcell hkey
                            hidx hinc hal rfl,
                          hext, .arr hencRes, hram'⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | push =>
    rcases args with _ | ⟨a, _ | ⟨v, _ | _⟩⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons ha h1 =>
        cases h1 with
        | cons hv hnil =>
          cases hnil
          rename_i pvA pvV
          unfold arrPrimE at hlow
          simp only [bind, Except.bind, pure, Except.pure] at hlow
          cases hae : argCoerced vm .arr a with
          | error err => simp [hae] at hlow
          | ok ae =>
            rw [hae] at hlow
            cases hve : argCoerced vm .val v with
            | error err => simp [hve] at hlow
            | ok ve =>
              rw [hve, Except.ok.injEq, Prod.mk.injEq] at hlow
              obtain ⟨rfl, rfl⟩ := hlow
              simp only [MutExpr.map, List.map_cons, List.map_nil] at hev
              obtain ⟨mvA, mvV, mid1, mid2, h1, h2, hfn⟩ := evalExpr_call2_inv hev
              obtain ⟨rfl, hencA⟩ :=
                evalExpr_argCoerced_inv sc rt ha (ext := []) (fun _ hm => by simp at hm) hae h1
              obtain ⟨rfl, hencV⟩ :=
                evalExpr_argCoerced_inv sc rt hv (ext := []) (fun _ hm => by simp at hm) hve h2
              cases hencA with
              | arr hA =>
                cases hencV with
                | val hV =>
                  obtain ⟨rfl, pv', st', cellAddr', cellClass', hext, hencRes, hram', hcases⟩ :=
                    rt_arr_push_spec sc rt hfn hram hA hV
                  rcases hcases with ⟨aNew, rfl, rfl, hal⟩ | ⟨fuel, hphysAll⟩ |
                    ⟨aAddr, rc, aNew, pb, st₂, rfl, hcell, hkey, hinc, hal, rfl⟩
                  · exact ⟨rfl, .ptr aNew, st', cellAddr', cellClass',
                      .pushEmpty pvV aNew rfl rfl rfl hal, hext, .arr hencRes, hram'⟩
                  · exact ⟨rfl, pv', st', cellAddr', cellClass',
                      .evalArr fuel (hphysAll lc), hext, .arr hencRes, hram'⟩
                  · exact ⟨rfl, .ptr aNew, st', cellAddr', cellClass',
                      .pushCowWriteFirst aAddr rc aNew pb pvV st₂ rfl rfl hcell hkey hinc hal rfl,
                      hext, .arr hencRes, hram'⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | pop =>
    rcases args with _ | ⟨a, _ | _⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons ha hnil =>
        cases hnil
        rename_i pvA
        unfold arrPrimE at hlow
        simp only [bind, Except.bind, pure, Except.pure] at hlow
        cases hae : argCoerced vm .arr a with
        | error err => simp [hae] at hlow
        | ok ae =>
          rw [hae, Except.ok.injEq, Prod.mk.injEq] at hlow
          obtain ⟨rfl, rfl⟩ := hlow
          simp only [MutExpr.map, List.map_cons, List.map_nil] at hev
          obtain ⟨mvA, mid1, h1, hfn⟩ := evalExpr_call1_inv hev
          obtain ⟨rfl, hencA⟩ :=
            evalExpr_argCoerced_inv sc rt ha (ext := []) (fun _ hm => by simp at hm) hae h1
          cases hencA with
          | arr hA =>
            obtain ⟨rfl, pv', st', cellAddr', cellClass', hext, hencRes, hram', hcases⟩ :=
              rt_arr_pop_spec sc rt hfn hram hA
            rcases hcases with ⟨fuel, hphysAll⟩ |
              ⟨aAddr, rc, aNew, pb, st₂, rfl, hcell, hkey, hlen2, hinc, hal, rfl⟩
            · exact ⟨rfl, pv', st', cellAddr', cellClass',
                .evalArr fuel (hphysAll lc), hext, .arr hencRes, hram'⟩
            · exact ⟨rfl, .ptr aNew, st', cellAddr', cellClass',
                .popCowWriteFirst aAddr rc aNew pb st₂ rfl rfl hcell hkey hlen2 hinc hal rfl,
                hext, .arr hencRes, hram'⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | append =>
    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons ha h1 =>
        cases h1 with
        | cons hb hnil =>
          cases hnil
          rename_i pvA pvB
          unfold arrPrimE at hlow
          simp only [bind, Except.bind, pure, Except.pure] at hlow
          cases hae : argCoerced vm .arr a with
          | error err => simp [hae] at hlow
          | ok ae =>
            rw [hae] at hlow
            cases hbe : argCoerced vm .arr b with
            | error err => simp [hbe] at hlow
            | ok be =>
              rw [hbe, Except.ok.injEq, Prod.mk.injEq] at hlow
              obtain ⟨rfl, rfl⟩ := hlow
              simp only [MutExpr.map, List.map_cons, List.map_nil] at hev
              obtain ⟨mvA, mvB, mid1, mid2, h1, h2, hfn⟩ := evalExpr_call2_inv hev
              obtain ⟨rfl, hencA⟩ :=
                evalExpr_argCoerced_inv sc rt ha (ext := []) (fun _ hm => by simp at hm) hae h1
              obtain ⟨rfl, hencB⟩ :=
                evalExpr_argCoerced_inv sc rt hb (ext := []) (fun _ hm => by simp at hm) hbe h2
              cases hencA with
              | arr hA =>
                cases hencB with
                | arr hB =>
                  obtain ⟨rfl, fuel, pv', st', cellAddr', cellClass', hphysAll, hext, hencRes,
                    hram'⟩ := rt_arr_append_spec sc rt hfn hram hA hB
                  exact ⟨rfl, pv', st', cellAddr', cellClass',
                    .evalArr fuel (hphysAll lc), hext, .arr hencRes, hram'⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | extract =>
    rcases args with _ | ⟨a, _ | ⟨sArg, _ | ⟨eArg, _ | _⟩⟩⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons ha h1 =>
        cases h1 with
        | cons hs h2 =>
          cases h2 with
          | cons he hnil =>
            cases hnil
            rename_i pvA pvS pvE
            rw [arrPrimE_extract_eq] at hlow
            simp only [bind, Except.bind, pure, Except.pure] at hlow
            cases hae : argCoerced vm .arr a with
            | error err => simp [hae] at hlow
            | ok ae =>
              rw [hae] at hlow
              dsimp only at hlow
              cases hwb1 : withU64Limbs' vm "_slo" "_shi" sArg (fun sLo sHi =>
                  withU64Limbs' vm "_elo" "_ehi" eArg (fun eLo eHi =>
                    Except.ok (.call rtArrExtractName [ae, sLo, sHi, eLo, eHi]))) with
              | error err => simp [hwb1] at hlow
              | ok body1 =>
                rw [hwb1, Except.ok.injEq, Prod.mk.injEq] at hlow
                obtain ⟨rfl, rfl⟩ := hlow
                obtain ⟨nS, sLo, sHi, sLoE, sHiE, body2, ext1, rfl, hSU, hwb2, hext1,
                  hsLoEv, hsHiEv, hbody2Ev⟩ :=
                  evalExpr_withU64Limbs'_inv sc rt (by decide) (by decide) (by decide)
                    (ext := []) (fun _ hm => by simp at hm) hs hwb1 hev
                rw [List.append_nil] at hbody2Ev
                obtain ⟨nE, eLo, eHi, eLoE, eHiE, callE, ext2, rfl, hEU, hcallEq, hext2,
                  heLoEv, heHiEv, hcallEv⟩ :=
                  evalExpr_withU64Limbs'_inv sc rt (by decide) (by decide) (by decide)
                    (fun p hp => (hext1 p hp).1) he hwb2 hbody2Ev
                simp only [Except.ok.injEq] at hcallEq; subst hcallEq
                simp only [MutExpr.map, List.map_cons, List.map_nil] at hcallEv
                obtain ⟨v1, v2, v3, v4, v5, mid1, mid2, mid3, mid4, mid5, h1, h2, h3, h4, h5,
                  hfn⟩ := evalExpr_call5_inv hcallEv
                have hext12 : ∀ p ∈ ext2 ++ ext1, p.1.toList.head? = some '_' := fun p hp => by
                  rcases List.mem_append.mp hp with h' | h'
                  · exact (hext2 p h').1
                  · exact (hext1 p h').1
                have hext2NoS : ∀ p ∈ ext2, p.1.toList.head? = some '_' ∧ p.1 ≠ "_slo" ∧ p.1 ≠ "_shi" := by
                  intro p hp
                  obtain ⟨hsP, hnm⟩ := hext2 p hp
                  rcases hnm with hEq | hEq <;> rw [hEq] <;> exact ⟨by decide, by decide, by decide⟩
                obtain ⟨rfl, hencA⟩ := evalExpr_argCoerced_inv sc rt ha hext12 hae h1
                have h2' : EvalExpr prog (ext2 ++ ext1 ++ [] ++ locals) (sLoE.map Nat.cast)
                    (heap, ram) v2 mid2 := by simpa using h2
                obtain ⟨rfl, rfl⟩ := hsLoEv ext2 (heap, ram) mid2 v2 hext2NoS h2'
                have h3' : EvalExpr prog (ext2 ++ ext1 ++ [] ++ locals) (sHiE.map Nat.cast)
                    (heap, ram) v3 mid3 := by simpa using h3
                obtain ⟨rfl, rfl⟩ := hsHiEv ext2 (heap, ram) mid3 v3 hext2NoS h3'
                obtain ⟨rfl, rfl⟩ :=
                  heLoEv [] (heap, ram) mid4 v4 (fun _ hm => by simp at hm) h4
                obtain ⟨rfl, rfl⟩ :=
                  heHiEv [] (heap, ram) mid5 v5 (fun _ hm => by simp at hm) h5
                cases hencA with
                | arr hA =>
                  obtain ⟨rfl, pv', st', cellAddr', cellClass', hphysAll, hext, hencRes, hram'⟩ :=
                    rt_arr_extract_spec sc rt hfn hram hA hSU hEU
                  exact ⟨rfl, pv', st', cellAddr', cellClass',
                    .evalArr 0 (hphysAll lc), hext, .arr hencRes, hram'⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | copySlice =>
    rcases args with _ | ⟨src, _ | ⟨so, _ | ⟨dst, _ | ⟨do_, _ | ⟨len, _ | _⟩⟩⟩⟩⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons hsrc h1 =>
        cases h1 with
        | cons hso h2 =>
          cases h2 with
          | cons hdst h3 =>
            cases h3 with
            | cons hdo h4 =>
              cases h4 with
              | cons hlen hnil =>
                cases hnil
                rename_i pvSrc pvSO pvDst pvDO pvL
                rw [arrPrimE_copySlice_eq] at hlow
                simp only [bind, Except.bind, pure, Except.pure] at hlow
                cases hsrcE : argCoerced vm .arr src with
                | error err => simp [hsrcE] at hlow
                | ok srcE =>
                  rw [hsrcE] at hlow
                  cases hdstE : argCoerced vm .arr dst with
                  | error err => simp [hdstE] at hlow
                  | ok dstE =>
                    rw [hdstE] at hlow
                    dsimp only at hlow
                    cases hwb1 : withU64Limbs' vm "_solo" "_sohi" so (fun soLo soHi =>
                        withU64Limbs' vm "_dolo" "_dohi" do_ (fun doLo doHi =>
                          withU64Limbs' vm "_llo" "_lhi" len (fun lLo lHi =>
                            Except.ok (.call rtArrCopySliceName
                              [srcE, soLo, soHi, dstE, doLo, doHi, lLo, lHi])))) with
                    | error err => simp [hwb1] at hlow
                    | ok body1 =>
                      rw [hwb1, Except.ok.injEq, Prod.mk.injEq] at hlow
                      obtain ⟨rfl, rfl⟩ := hlow
                      obtain ⟨srcOff, soLo, soHi, soLoE, soHiE, body2, ext1, rfl, hSOU, hwb2,
                        hext1, hsoLoEv, hsoHiEv, hbody2Ev⟩ :=
                        evalExpr_withU64Limbs'_inv sc rt (by decide) (by decide) (by decide)
                          (ext := []) (fun _ hm => by simp at hm) hso hwb1 hev
                      rw [List.append_nil] at hbody2Ev
                      obtain ⟨dstOff, doLo, doHi, doLoE, doHiE, body3, ext2, rfl, hDOU, hwb3,
                        hext2, hdoLoEv, hdoHiEv, hbody3Ev⟩ :=
                        evalExpr_withU64Limbs'_inv sc rt (by decide) (by decide) (by decide)
                          (fun p hp => (hext1 p hp).1) hdo hwb2 hbody2Ev
                      have hext12 : ∀ p ∈ ext2 ++ ext1, p.1.toList.head? = some '_' := fun p hp => by
                        rcases List.mem_append.mp hp with h' | h'
                        · exact (hext2 p h').1
                        · exact (hext1 p h').1
                      obtain ⟨copyLen, lLo, lHi, lLoE, lHiE, callE, ext3, rfl, hLU, hcallEq,
                        hext3, hlLoEv, hlHiEv, hcallEv⟩ :=
                        evalExpr_withU64Limbs'_inv sc rt (by decide) (by decide) (by decide)
                          hext12 hlen hwb3 hbody3Ev
                      simp only [Except.ok.injEq] at hcallEq; subst hcallEq
                      simp only [MutExpr.map, List.map_cons, List.map_nil] at hcallEv
                      obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, m1, m2, m3, m4, m5, m6, m7, m8,
                        h1, h2, h3, h4, h5, h6, h7, h8, hfn⟩ := evalExpr_call8_inv hcallEv
                      have hext123 : ∀ p ∈ ext3 ++ (ext2 ++ ext1), p.1.toList.head? = some '_' := fun p hp => by
                        rcases List.mem_append.mp hp with h' | h'
                        · exact (hext3 p h').1
                        · exact hext12 p h'
                      have hext23NoSO : ∀ p ∈ ext3 ++ ext2,
                          p.1.toList.head? = some '_' ∧ p.1 ≠ "_solo" ∧ p.1 ≠ "_sohi" := by
                        intro p hp
                        rcases List.mem_append.mp hp with h' | h'
                        · obtain ⟨_, hnm⟩ := hext3 p h'
                          rcases hnm with hEq | hEq <;> rw [hEq] <;>
                            exact ⟨by decide, by decide, by decide⟩
                        · obtain ⟨_, hnm⟩ := hext2 p h'
                          rcases hnm with hEq | hEq <;> rw [hEq] <;>
                            exact ⟨by decide, by decide, by decide⟩
                      have hext3NoDO : ∀ p ∈ ext3,
                          p.1.toList.head? = some '_' ∧ p.1 ≠ "_dolo" ∧ p.1 ≠ "_dohi" := by
                        intro p hp
                        obtain ⟨_, hnm⟩ := hext3 p hp
                        rcases hnm with hEq | hEq <;> rw [hEq] <;>
                          exact ⟨by decide, by decide, by decide⟩
                      have h1' : EvalExpr prog ((ext3 ++ (ext2 ++ ext1)) ++ locals)
                          (srcE.map Nat.cast) (heap, ram) v1 m1 := by
                        simpa [List.append_assoc] using h1
                      obtain ⟨rfl, hencSrc⟩ := evalExpr_argCoerced_inv sc rt hsrc hext123 hsrcE h1'
                      have h2' : EvalExpr prog ((ext3 ++ ext2) ++ ext1 ++ [] ++ locals)
                          (soLoE.map Nat.cast) (heap, ram) v2 m2 := by
                        simpa [List.append_assoc] using h2
                      obtain ⟨rfl, rfl⟩ := hsoLoEv (ext3 ++ ext2) (heap, ram) m2 v2 hext23NoSO h2'
                      have h3' : EvalExpr prog ((ext3 ++ ext2) ++ ext1 ++ [] ++ locals)
                          (soHiE.map Nat.cast) (heap, ram) v3 m3 := by
                        simpa [List.append_assoc] using h3
                      obtain ⟨rfl, rfl⟩ := hsoHiEv (ext3 ++ ext2) (heap, ram) m3 v3 hext23NoSO h3'
                      have h4' : EvalExpr prog ((ext3 ++ (ext2 ++ ext1)) ++ locals)
                          (dstE.map Nat.cast) (heap, ram) v4 m4 := by
                        simpa [List.append_assoc] using h4
                      obtain ⟨rfl, hencDst⟩ := evalExpr_argCoerced_inv sc rt hdst hext123 hdstE h4'
                      have h5' : EvalExpr prog (ext3 ++ ext2 ++ ext1 ++ locals)
                          (doLoE.map Nat.cast) (heap, ram) v5 m5 := by
                        simpa [List.append_assoc] using h5
                      obtain ⟨rfl, rfl⟩ := hdoLoEv ext3 (heap, ram) m5 v5 hext3NoDO h5'
                      have h6' : EvalExpr prog (ext3 ++ ext2 ++ ext1 ++ locals)
                          (doHiE.map Nat.cast) (heap, ram) v6 m6 := by
                        simpa [List.append_assoc] using h6
                      obtain ⟨rfl, rfl⟩ := hdoHiEv ext3 (heap, ram) m6 v6 hext3NoDO h6'
                      obtain ⟨rfl, rfl⟩ :=
                        hlLoEv [] (heap, ram) m7 v7 (fun _ hm => by simp at hm) h7
                      obtain ⟨rfl, rfl⟩ :=
                        hlHiEv [] (heap, ram) m8 v8 (fun _ hm => by simp at hm) h8
                      cases hencSrc with
                      | arr hSrc =>
                        cases hencDst with
                        | arr hDst =>
                          obtain ⟨rfl, fuel, pv', st', cellAddr', cellClass', hphysAll, hext,
                            hencRes, hram'⟩ :=
                            rt_arr_copy_slice_spec sc rt hfn hram hSrc hSOU hDst hDOU hLU
                          exact ⟨rfl, pv', st', cellAddr', cellClass',
                            .evalArr fuel (hphysAll lc), hext, .arr hencRes, hram'⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | ofList =>
    rcases args with _ | ⟨xs, _ | _⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons hxs hnil =>
        cases hnil
        rename_i pvXs
        unfold arrPrimE at hlow
        simp only [bind, Except.bind, pure, Except.pure] at hlow
        cases hxse : argCoerced vm .val xs with
        | error err => simp [hxse] at hlow
        | ok xse =>
          rw [hxse, Except.ok.injEq, Prod.mk.injEq] at hlow
          obtain ⟨rfl, rfl⟩ := hlow
          simp only [MutExpr.map, List.map_cons, List.map_nil] at hev
          obtain ⟨mvXs, mid1, h1, hfn⟩ := evalExpr_call1_inv hev
          obtain ⟨rfl, hencXs⟩ :=
            evalExpr_argCoerced_inv sc rt hxs (ext := []) (fun _ hm => by simp at hm) hxse h1
          cases hencXs with
          | val hXs =>
            obtain ⟨nilIdx, consIdx, hli⟩ := rt_arr_of_list_listInfo_some rt hfn
            obtain ⟨nilC, consC, hlcEq, hpins⟩ := hlistPins nilIdx consIdx hli
            have rt' : RuntimeEnv ctors (some (nilIdx, consIdx)) prog := hli ▸ rt
            obtain ⟨rfl, pv', st', cellAddr', cellClass', hphys, hext, hencRes, hram'⟩ :=
              rt_arr_of_list_spec sc rt' hpins hfn hram hXs
                (hcans pvXs List.mem_cons_self) hcanonS
            exact ⟨rfl, pv', st', cellAddr', cellClass',
              .evalArr 0 (hlcEq ▸ hphys), hext, .arr hencRes, hram'⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
  | toList =>
    rcases args with _ | ⟨a, _ | _⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow
    · cases hargs with
      | cons ha hnil =>
        cases hnil
        rename_i pvA
        unfold arrPrimE at hlow
        simp only [bind, Except.bind, pure, Except.pure] at hlow
        cases hae : argCoerced vm .arr a with
        | error err => simp [hae] at hlow
        | ok ae =>
          rw [hae, Except.ok.injEq, Prod.mk.injEq] at hlow
          obtain ⟨rfl, rfl⟩ := hlow
          simp only [MutExpr.map, List.map_cons, List.map_nil] at hev
          obtain ⟨mvA, mid1, h1, hfn⟩ := evalExpr_call1_inv hev
          obtain ⟨rfl, hencA⟩ :=
            evalExpr_argCoerced_inv sc rt ha (ext := []) (fun _ hm => by simp at hm) hae h1
          cases hencA with
          | arr hA =>
            obtain ⟨nilIdx, consIdx, hli⟩ := rt_arr_to_list_listInfo_some rt hfn
            obtain ⟨nilC, consC, hlcEq, hpins⟩ := hlistPins nilIdx consIdx hli
            have rt' : RuntimeEnv ctors (some (nilIdx, consIdx)) prog := hli ▸ rt
            obtain ⟨rfl, pv', st', cellAddr', cellClass', hphys, hext, hencRes, hram'⟩ :=
              rt_arr_to_list_spec sc rt' hpins hfn hram hA
            exact ⟨rfl, pv', st', cellAddr', cellClass',
              .evalArr 0 (hlcEq ▸ hphys), hext, .val hencRes, hram'⟩
    · simp [arrPrimE, throw, throwThe, MonadExceptOf.throw] at hlow

end ArrOpSpecs

end ArrOpHelpers

end IxCCAiur.Mutable
