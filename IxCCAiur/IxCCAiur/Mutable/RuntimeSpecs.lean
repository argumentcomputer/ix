import IxCCAiur.Mutable.Lower
import IxCCAiur.Mutable.HeapModel

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Perceus/FBIP Mutable Aiur Runtime Bridge & Big-Step Specs (`IxCCAiur.Mutable.RuntimeSpecs`)

Bridges the abstract physical intrusive free-list RAM (`HeapModel.PhysState`) to concrete
Mutable Aiur values and RAM (`MutSourceValue F` / `MutRam F`) via the deterministic address
layout:
- RAM address `0` stores the root free-list head `fl : &mut OptCell` (`flPtr`).
- Every physical cell `a : Nat` lives at RAM address `a + 1` (`cellPtr a`).

Main components:
1. **Concrete Representation Relations:** `EncVal`, `EncBody`, `EncCell`, and `RamRel`,
   together with typing/well-formedness lemmas (`encOptCell_type`, `encVal_type`,
   `encBody_type`, `encCell_type`, `encOptCell_wellFormed`, `encVal_wellFormed`,
   `encBody_wellFormed`, `encCell_wellFormed`, `encBody_physResetShell`) and RAM update
   lemmas (`ramRel_empty`, `ramRel_length`, `ramRel_get_fl`, `ramRel_get_cell`,
   `ramRel_set_fl`, `ramRel_set_cell`, `ramRel_append_cell`, `ramRel_reuseInPlace`).
2. **Runtime World Predicate (`RuntimeEnv`) & Constructor (`RuntimeEnv.of_lowerOwnPlain`):**
   Bundles constructor-table invariants, `PrimSpec.HasPrims`, and exact lookups for all 6
   Perceus runtime helpers.
3. **Big-Step Inversion, Trap Impossibility, and Strong Induction (`evalFn_strong_ind`):**
   Reusable inversion lemmas for `EvalExpr`/`EvalArgs`/`EvalFn`, impossibility of `trapAssert`
   and its wrappers, and strong induction over `EvalFn` derivations for recursive helpers.
4. **Certified Backward Specs for All 6 Perceus Runtime Helpers + Batch Sequencers:**
   - `rt_free_push_spec`
   - `rt_alloc_cell_spec`
   - `rt_rc_inc_spec` and `rt_rc_inc_list_spec` / `incBodyFieldsExpr_spec`
   - `rt_rc_dec_spec` and `rt_rc_dec_list_spec`
   - `rt_drop_slot_spec`
   - `rt_ensure_unique_spec`
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCCAiur.Mutable.HeapModel

/-! ## 1. Concrete Value & RAM Encoding -/

/-- RAM pointer to the root free-list head cell (`fl : &mut OptCell`) at address `0`. -/
def flPtr {F : Type} : MutSourceValue F := .mutPtr optCellTy 0

/-- RAM pointer to physical heap cell `a` (`p : &mut Cell`) at address `a + 1`. -/
def cellPtr {F : Type} (a : Nat) : MutSourceValue F := .mutPtr cellTy (a + 1)

/-- Concrete `OptCell` encoding of an optional physical cell address. -/
def encOptCell {F : Type} : Option Nat → MutSourceValue F
  | none => .construct optCellEnumName "None" []
  | some a => .construct optCellEnumName "Some" [cellPtr a]

/-- Concrete encoding relation between `HeapModel.PhysVal` and Mutable Aiur `Val` values. -/
inductive EncVal {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo) :
    PhysVal → MutSourceValue F → Prop where
  | nat {n : Nat} (hn : n < natLimit) :
      EncVal ctors (.imm (.lit (.nat n))) (.construct valEnumName "N" [.field (n : F)])
  | erased :
      EncVal ctors (.imm .erased) (.construct valEnumName "E" [])
  | ctor0 {c : IxCC.Fir.CtorInfo} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
      (hEntry : ctorEntry? ctors c.key = some (idx, entry))
      (hArity : entry.arity = 0)
      (hFieldless : c.fieldless = true) :
      EncVal ctors (.imm (.ctor0 c)) (.construct valEnumName "C0" [.field (idx : F)])
  | ptr (a : Nat) :
      EncVal ctors (.ptr a) (.construct valEnumName "P" [cellPtr a])

/-- Concrete encoding relation between `HeapModel.PhysBody` and `ObjBody::B<idx>(...)` values. -/
inductive EncBody {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo) :
    PhysBody → MutSourceValue F → Prop where
  | mk {pb : PhysBody} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
      {fieldVals : List (MutSourceValue F)}
      (hEntry : ctorEntry? ctors pb.ctor.key = some (idx, entry))
      (hArityPos : entry.arity > 0)
      (hCtorArity : pb.ctor.arity = entry.arity)
      (hFieldsLen : pb.fields.length = entry.arity)
      (hFields : List.Forall₂ (EncVal ctors) pb.fields fieldVals) :
      EncBody ctors pb (.construct objBodyEnumName (bodyCtorName idx) fieldVals)

/-- Concrete encoding relation between `HeapModel.PhysCell` and `Cell` values. -/
inductive EncCell {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo) :
    PhysCell → MutSourceValue F → Prop where
  | live {rc : Nat} {pb : PhysBody} {mv : MutSourceValue F}
      (hRcPos : 1 ≤ rc)
      (hRcLt : rc < natLimit)
      (hBody : EncBody ctors pb mv) :
      EncCell ctors (.live rc pb) (.construct cellEnumName "Live" [.field (rc : F), mv])
  | free (next : Option Nat) :
      EncCell ctors (.free next) (.construct cellEnumName "Free" [encOptCell next])

/-- Concrete RAM invariant: RAM cell `0` holds `encOptCell st.flHead`, and RAM cell `a + 1`
holds the concrete `Cell` encoding of `st.cells[a]`. -/
def RamRel {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (st : PhysState) (ram : MutRam F) : Prop :=
  ∃ cellVals : List (MutSourceValue F),
    ram = encOptCell st.flHead :: cellVals ∧
    List.Forall₂ (EncCell ctors) st.cells cellVals

/-! ### Value Type & Well-Formedness Lemmas -/

@[simp] theorem flPtr_type {F : Type} : (flPtr : MutSourceValue F).type = mutOptCellTy := by
  simp [flPtr, MutValue.type, mutOptCellTy]

@[simp] theorem cellPtr_type {F : Type} (a : Nat) :
    (cellPtr a : MutSourceValue F).type = mutCellTy := by
  simp [cellPtr, MutValue.type, mutCellTy]

@[simp] theorem encOptCell_type {F : Type} (o : Option Nat) :
    (encOptCell o : MutSourceValue F).type = optCellTy := by
  cases o <;> simp [encOptCell, MutValue.type, optCellTy]

theorem encVal_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {pv : PhysVal} {mv : MutSourceValue F} (h : EncVal ctors pv mv) :
    mv.type = valTy := by
  cases h <;> simp [MutValue.type, valTy]

theorem encBody_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {pb : PhysBody} {mv : MutSourceValue F} (h : EncBody ctors pb mv) :
    mv.type = objBodyTy := by
  cases h
  simp [MutValue.type, objBodyTy]

theorem encCell_type {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {pc : PhysCell} {cv : MutSourceValue F} (h : EncCell ctors pc cv) :
    cv.type = cellTy := by
  cases h <;> simp [MutValue.type, cellTy]

theorem encOptCell_wellFormed {F : Type} (ctors : List IxCC.Lam.CtorInfo) (o : Option Nat) :
    (encOptCell o : MutSourceValue F).wellFormed (repEnums ctors) = true := by
  cases o <;>
    simp [encOptCell, MutValue.wellFormed, MutDeclarations.findConstructor?,
      repEnums_findEnum_optCell, optCellDecl, cellPtr, MutValue.type, mutCellTy]

theorem encVal_wellFormed {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {pv : PhysVal} {mv : MutSourceValue F} (h : EncVal ctors pv mv) :
    mv.wellFormed (repEnums ctors) = true := by
  cases h <;>
    simp [MutValue.wellFormed, MutDeclarations.findConstructor?,
      repEnums_findEnum_val, valDecl, cellPtr, MutValue.type, mutCellTy]

private theorem encVal_list_types_wf {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {pvs : List PhysVal} {mvs : List (MutSourceValue F)}
    (h : List.Forall₂ (EncVal ctors) pvs mvs) :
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
    {pb : PhysBody} {mv : MutSourceValue F} (h : EncBody ctors pb mv) :
    mv.wellFormed (repEnums ctors) = true := by
  cases h with
  | mk hEntry hArityPos _ hFieldsLen hFields =>
    obtain ⟨hget, _⟩ := ctorEntry?_sound hEntry
    obtain ⟨htys, hwf⟩ := encVal_list_types_wf hFields
    rw [MutValue.wellFormed_construct]
    exact ⟨{ name := bodyCtorName _, fields := List.replicate _ valTy },
      repEnums_findConstructor_body hget hArityPos,
      by rw [htys, hFieldsLen], hwf⟩

theorem encCell_wellFormed {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {pc : PhysCell} {cv : MutSourceValue F} (h : EncCell ctors pc cv) :
    cv.wellFormed (repEnums ctors) = true := by
  cases h with
  | live _ _ hBody =>
    simp [MutValue.wellFormed, MutDeclarations.findConstructor?,
      repEnums_findEnum_cell, cellDecl, MutValue.type, encBody_type hBody,
      encBody_wellFormed hBody]
  | free next =>
    simp [MutValue.wellFormed, MutDeclarations.findConstructor?,
      repEnums_findEnum_cell, cellDecl, encOptCell_type next,
      encOptCell_wellFormed ctors next]

theorem encBody_physResetShell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {ctor : IxCC.Fir.CtorInfo} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (hEntry : ctorEntry? ctors ctor.key = some (idx, entry))
    (hArityPos : entry.arity > 0)
    (hCtorArity : ctor.arity = entry.arity) :
    EncBody ctors (physResetShell ctor)
      (.construct objBodyEnumName (bodyCtorName idx)
        (List.replicate entry.arity (.construct valEnumName "E" [] : MutSourceValue F))) := by
  refine EncBody.mk hEntry hArityPos hCtorArity (by simp [physResetShell, hCtorArity]) ?_
  simp only [physResetShell, hCtorArity]
  induction entry.arity with
  | zero => exact .nil
  | succ k ih => exact .cons .erased ih

theorem ctorEntry?_idx_lt {ctors : List IxCC.Lam.CtorInfo} {k : IxCC.Key.CtorKey}
    {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (h : ctorEntry? ctors k = some (idx, entry)) :
    idx < ctors.length :=
  (List.getElem?_eq_some_iff.mp (ctorEntry?_sound h).1).1

/-! ### `RamRel` Structural Lemmas -/

private theorem forall₂_getElem?_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {i : Nat} {y : β}
    (hy : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hy
  | cons hxy _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy
      exact ⟨_, rfl, hxy⟩
    | succ i => exact ih hy

private theorem forall₂_getElem?_left {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {i : Nat} {x : α}
    (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hx
  | cons hxy _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨_, rfl, hxy⟩
    | succ i => exact ih hx

private theorem forall₂_set {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    {i : Nat} {x : α} {y : β} (hxy : R x y) :
    List.Forall₂ R (xs.set i x) (ys.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h0 hrest ih =>
    cases i with
    | zero => exact .cons hxy hrest
    | succ i => exact .cons h0 (ih (i := i))

theorem ramRel_empty {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo) :
    RamRel ctors PhysState.empty [encOptCell (F := F) none] :=
  ⟨[], rfl, .nil⟩

theorem ramRel_length {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {ram : MutRam F} (h : RamRel ctors st ram) :
    ram.length = st.cells.length + 1 := by
  rcases h with ⟨cvs, rfl, hfor⟩
  simp [hfor.length_eq]

theorem ramRel_get_fl {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {ram : MutRam F} (h : RamRel ctors st ram) :
    ram[0]? = some (encOptCell st.flHead) := by
  rcases h with ⟨cvs, rfl, _⟩
  rfl

theorem ramRel_get_cell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {ram : MutRam F} {a : Nat} {cv : MutSourceValue F}
    (h : RamRel ctors st ram) (hget : ram[a + 1]? = some cv) :
    ∃ pc, st.cells[a]? = some pc ∧ a < st.cells.length ∧ EncCell ctors pc cv := by
  rcases h with ⟨cvs, rfl, hfor⟩
  simp only [List.getElem?_cons_succ] at hget
  obtain ⟨pc, hpc, henc⟩ := forall₂_getElem?_right hfor hget
  exact ⟨pc, hpc, (List.getElem?_eq_some_iff.mp hpc).1, henc⟩

theorem ramRel_get_cell_of_st {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {ram : MutRam F} {a : Nat} {pc : PhysCell}
    (h : RamRel ctors st ram) (hget : st.cells[a]? = some pc) :
    ∃ cv, ram[a + 1]? = some cv ∧ EncCell ctors pc cv := by
  rcases h with ⟨cvs, rfl, hfor⟩
  obtain ⟨cv, hcv, henc⟩ := forall₂_getElem?_left hfor hget
  exact ⟨cv, by simpa using hcv, henc⟩

theorem ramRel_set_fl {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {ram : MutRam F} (h : RamRel ctors st ram) (next : Option Nat) :
    RamRel ctors { st with flHead := next } (ram.set 0 (encOptCell next)) := by
  rcases h with ⟨cvs, rfl, hfor⟩
  exact ⟨cvs, rfl, hfor⟩

theorem ramRel_set_cell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {ram : MutRam F} {a : Nat} {pc : PhysCell} {cv : MutSourceValue F}
    (h : RamRel ctors st ram) (hpc : EncCell ctors pc cv) :
    RamRel ctors { st with cells := st.cells.set a pc } (ram.set (a + 1) cv) := by
  rcases h with ⟨cvs, rfl, hfor⟩
  exact ⟨cvs.set a cv, rfl, forall₂_set hfor hpc⟩

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hxy _ ih => exact .cons hxy ih

theorem ramRel_append_cell {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {ram : MutRam F} {pc : PhysCell} {cv : MutSourceValue F}
    (h : RamRel ctors st ram) (hpc : EncCell ctors pc cv) :
    RamRel ctors { st with cells := st.cells ++ [pc] } (ram ++ [cv]) := by
  rcases h with ⟨cvs, rfl, hfor⟩
  exact ⟨cvs ++ [cv], rfl, forall₂_append hfor (.cons hpc .nil)⟩

theorem ramRel_reuseInPlace {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {ram : MutRam F} {a : Nat} {pb : PhysBody} {mv : MutSourceValue F}
    (h : RamRel ctors st ram) (hbody : EncBody ctors pb mv) :
    RamRel ctors (st.reuseInPlace a pb)
      (ram.set (a + 1) (.construct cellEnumName "Live" [.field ((1 : Nat) : F), mv])) :=
  ramRel_set_cell h (.live (Nat.le_refl 1) (by unfold natLimit; omega) hbody)

/-! ## 2. `RuntimeEnv` World Predicate -/

/-- World predicate bundling constructor-table invariants, `PrimSpec.HasPrims`, and exact
function lookups for all 6 Perceus RC/free-list runtime helpers. -/
structure RuntimeEnv {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (prog : MutProgram F) : Prop where
  ctorsNodup : (ctors.map (·.key)).Nodup
  ctorsSmall : ctors.length < natLimit
  hasPrims : PrimSpec.HasPrims prog
  hasFreePush : prog.findFunction? rtFreePushName = some (fn_free_push.map Nat.cast)
  hasAllocCell : prog.findFunction? rtAllocCellName = some (fn_alloc_cell.map Nat.cast)
  hasRcInc : prog.findFunction? rtRcIncName = some (fn_rc_inc.map Nat.cast)
  hasRcDec : prog.findFunction? rtRcDecName = some ((fn_rc_dec ctors).map Nat.cast)
  hasDropSlot : prog.findFunction? rtDropSlotName = some (fn_drop_slot.map Nat.cast)
  hasEnsureUnique : prog.findFunction? rtEnsureUniqueName = some ((fn_ensure_unique ctors).map Nat.cast)

/-- Any typechecked program lowered via `lowerOwnPlain` satisfies `RuntimeEnv`. -/
theorem RuntimeEnv.of_lowerOwnPlain {F : Type} [NatCast F] [DecidableEq F]
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hlow : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ()) :
    RuntimeEnv P.source.ctors (prog.toField F) where
  ctorsNodup := lowerOwnPlain_ctors_nodup hlow
  ctorsSmall := lowerOwnPlain_ctors_lt_natLimit hlow
  hasPrims := lowerOwnPlain_hasPrims hlow htc
  hasFreePush := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_free_push (by simp [runtimeFunctions]))
  hasAllocCell := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_alloc_cell (by simp [runtimeFunctions]))
  hasRcInc := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_rc_inc (by simp [runtimeFunctions]))
  hasRcDec := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow (fn_rc_dec P.source.ctors) (by simp [runtimeFunctions]))
  hasDropSlot := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow fn_drop_slot (by simp [runtimeFunctions]))
  hasEnsureUnique := findFunction?_toField_of_mem_typecheck htc
    (lowerOwnPlain_runtime_mem hlow (fn_ensure_unique P.source.ctors) (by simp [runtimeFunctions]))

/-! ## 3. SmallCast, List-Lookup, Pattern-Matching, and `rcDecList` Helpers -/

theorem natLimit_lt_castBound : natLimit < PrimSpec.castBound := by
  unfold natLimit PrimSpec.castBound
  omega

theorem smallCast_nat_inj {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {a b : Nat} (ha : a < natLimit) (hb : b < natLimit) (heq : (a : F) = (b : F)) :
    a = b :=
  sc.inj (lt_trans ha natLimit_lt_castBound) (lt_trans hb natLimit_lt_castBound) heq

theorem smallCast_nat_eq_zero {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {n : Nat} (hn : n < natLimit) :
    ((0 : Nat) : F) = (n : F) ↔ n = 0 := by
  constructor
  · intro heq
    exact (smallCast_nat_inj sc (by unfold natLimit; omega) hn heq).symm
  · rintro rfl; rfl

theorem smallCast_nat_eq_one {F : Type} [NatCast F] (sc : PrimSpec.SmallCast F)
    {n : Nat} (hn : n < natLimit) :
    ((1 : Nat) : F) = (n : F) ↔ n = 1 := by
  constructor
  · intro heq
    exact (smallCast_nat_inj sc (by unfold natLimit; omega) hn heq).symm
  · rintro rfl; rfl

theorem filterMap_ite_some_map {α β γ : Type} (xs : List α) (p : α → Bool)
    (f : α → β) (g : β → γ) :
    xs.filterMap (fun a => if p a then some (g (f a)) else none) =
      (xs.filterMap (fun a => if p a then some (f a) else none)).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih]

theorem nat_cast_sub_one {F : Type} [Field F] {n : Nat} (hn : 1 ≤ n) :
    (n : F) - ((1 : Nat) : F) = ((n - 1 : Nat) : F) := by
  have h : ((n - 1 : Nat) : F) + ((1 : Nat) : F) = (n : F) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hn]
  rw [← h]
  ring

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
    {ctors : List IxCC.Lam.CtorInfo} {names : List String}
    {pvs : List PhysVal} {mvs : List (MutSourceValue F)}
    {rest : MutEnvironment F Nat}
    (hnd : names.Nodup)
    (hlen : names.length = mvs.length)
    (hfor : List.Forall₂ (EncVal ctors) pvs mvs) :
    List.Forall₂
      (fun nm pv => ∃ mv, (names.zip mvs ++ rest).find? (·.1 == nm) = some (nm, mv) ∧
        EncVal ctors pv mv)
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
        | free _ => simp at h₁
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

/-! ## 4. Big-Step Inversion, Trap Impossibility, and Strong Induction -/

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
  | tuple hargs =>
    cases hargs
    exact ⟨rfl, rfl⟩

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
      | cons he2 hnil =>
        cases hnil
        exact ⟨_, _, _, he1, he2, rfl⟩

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
  cases hargs
  exact ⟨rfl, rfl⟩

theorem evalExpr_construct1_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {en cn : String} {e : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.construct en cn [e]) s res s') :
    ∃ v, EvalExpr prog locals e s v s' ∧ res = .construct en cn [v] := by
  obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_inv h
  cases hargs with
  | cons he hnil =>
    cases hnil
    exact ⟨_, he, rfl⟩

theorem evalExpr_construct2_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {en cn : String} {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.construct en cn [e1, e2]) s res s') :
    ∃ v1 v2 mid, EvalExpr prog locals e1 s v1 mid ∧ EvalExpr prog locals e2 mid v2 s' ∧
      res = .construct en cn [v1, v2] := by
  obtain ⟨vs, hargs, rfl⟩ := evalExpr_construct_inv h
  cases hargs with
  | cons he1 htail =>
    cases htail with
    | cons he2 hnil =>
      cases hnil
      exact ⟨_, _, _, he1, he2, rfl⟩

theorem evalExpr_letBind_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {x : String} {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue (.bind x) e1 e2) s res s') :
    ∃ v mid, EvalExpr prog locals e1 s v mid ∧
      EvalExpr prog ((x, v) :: locals) e2 mid res s' := by
  cases h with
  | letValue hv hm hb =>
    simp only [MutPattern.bindings, Option.some.injEq] at hm
    subst hm
    exact ⟨_, _, hv, hb⟩

theorem evalExpr_seq_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {e1 e2 : MutExpr F} {s s' : MutStore F} {res : MutSourceValue F}
    (h : EvalExpr prog locals (.letValue .wildcard e1 e2) s res s') :
    ∃ v mid, EvalExpr prog locals e1 s v mid ∧ EvalExpr prog locals e2 mid res s' := by
  cases h with
  | letValue hv hm hb =>
    simp only [MutPattern.bindings, Option.some.injEq] at hm
    subst hm
    exact ⟨_, _, hv, hb⟩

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
    | cons he hnil =>
      cases hnil
      exact ⟨_, _, he, hcallee⟩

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
      | cons he2 hnil =>
        cases hnil
        exact ⟨_, _, _, _, he1, he2, hcallee⟩

theorem evalFn_fn_inv {prog : MutProgram F} {name : String} {func : MutFunction F}
    (hfn : prog.findFunction? name = some func)
    {args : List (MutSourceValue F)} {s s' : MutStore F} {res : MutSourceValue F}
    (hev : EvalFn prog name args s res s') :
    EvalExpr prog ((func.params.map Prod.fst).zip args) func.body s res s' := by
  cases hev with
  | intro hprep hbody =>
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [hfn] at hfn'
      cases hfn'
      exact hbody
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [hfn] at hnone
      cases hnone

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

/-! ### `selectArm` Helpers for Dynamic Body-Field Dispatch -/

private theorem selectArm_decBodyArmsAux
    (base : Nat) (l : List IxCC.Lam.CtorInfo) (flVar : String) (cont : MutExpr Nat)
    {j : Nat} {info : IxCC.Lam.CtorInfo} {fieldVals : List (MutSourceValue F)}
    (hget : l[j]? = some info)
    (hpos : info.arity > 0)
    (hlen : fieldVals.length = info.arity) :
    selectArm (.construct objBodyEnumName (bodyCtorName (base + j)) fieldVals)
      ((decBodyArmsAux base l flVar cont).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames info.arity).zip fieldVals,
      (seqExprs ((fieldPatNames info.arity).map fun nm =>
        .call rtRcDecName [varE flVar, varE nm]) cont).map (Nat.cast : Nat → F)) := by
  induction l generalizing base j with
  | nil => simp at hget
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [Nat.add_zero, decBodyArmsAux, hpos, ↓reduceIte, List.map_cons, selectArm,
        pBodyCtor, fieldPats, MutPattern.map, map_mutPattern_bind, MutPattern.bindings,
        and_self, ↓reduceIte]
      rw [bindingsList_map_bind (by simp [hlen])]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hget
      have hadd : base + (j' + 1) = (base + 1) + j' := by omega
      rw [hadd]
      unfold decBodyArmsAux
      split
      · have hne : bodyCtorName base ≠ bodyCtorName (base + 1 + j') := by
          intro heq
          have := bodyCtorName_inj heq
          omega
        simp only [List.map_cons, selectArm, pBodyCtor, MutPattern.map, MutPattern.bindings,
          hne, and_false, ↓reduceIte]
        exact ih (base + 1) hget
      · exact ih (base + 1) hget

theorem selectArm_decBodyFieldsExpr
    (ctors : List IxCC.Lam.CtorInfo) (flVar : String) (cont : MutExpr Nat)
    {idx : Nat} {info : IxCC.Lam.CtorInfo} {fieldVals : List (MutSourceValue F)}
    (hget : ctors[idx]? = some info)
    (hpos : info.arity > 0)
    (hlen : fieldVals.length = info.arity) :
    selectArm (.construct objBodyEnumName (bodyCtorName idx) fieldVals)
      (((pBodyShell, cont) :: decBodyArmsAux 0 ctors flVar cont).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames info.arity).zip fieldVals,
      (seqExprs ((fieldPatNames info.arity).map fun nm =>
        .call rtRcDecName [varE flVar, varE nm]) cont).map (Nat.cast : Nat → F)) := by
  have hne : "Shell" ≠ bodyCtorName idx := Ne.symm (bodyCtorName_ne_shell idx)
  simp only [List.map_cons, selectArm, pBodyShell, MutPattern.map, MutPattern.bindings,
    hne, and_false, ↓reduceIte]
  simpa using selectArm_decBodyArmsAux (F := F) 0 ctors flVar cont hget hpos hlen

private theorem selectArm_incBodyArmsAux
    (base : Nat) (l : List IxCC.Lam.CtorInfo) (cont : MutExpr Nat)
    {j : Nat} {info : IxCC.Lam.CtorInfo} {fieldVals : List (MutSourceValue F)}
    (hget : l[j]? = some info)
    (hpos : info.arity > 0)
    (hlen : fieldVals.length = info.arity) :
    selectArm (.construct objBodyEnumName (bodyCtorName (base + j)) fieldVals)
      ((incBodyArmsAux base l cont).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames info.arity).zip fieldVals,
      (seqExprs ((fieldPatNames info.arity).map fun nm =>
        .call rtRcIncName [varE nm, litE 1]) cont).map (Nat.cast : Nat → F)) := by
  induction l generalizing base j with
  | nil => simp at hget
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [Nat.add_zero, incBodyArmsAux, hpos, ↓reduceIte, List.map_cons, selectArm,
        pBodyCtor, fieldPats, MutPattern.map, map_mutPattern_bind, MutPattern.bindings,
        and_self, ↓reduceIte]
      rw [bindingsList_map_bind (by simp [hlen])]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hget
      have hadd : base + (j' + 1) = (base + 1) + j' := by omega
      rw [hadd]
      unfold incBodyArmsAux
      split
      · have hne : bodyCtorName base ≠ bodyCtorName (base + 1 + j') := by
          intro heq
          have := bodyCtorName_inj heq
          omega
        simp only [List.map_cons, selectArm, pBodyCtor, MutPattern.map, MutPattern.bindings,
          hne, and_false, ↓reduceIte]
        exact ih (base + 1) hget
      · exact ih (base + 1) hget

theorem selectArm_incBodyFieldsExpr
    (ctors : List IxCC.Lam.CtorInfo) (cont : MutExpr Nat)
    {idx : Nat} {info : IxCC.Lam.CtorInfo} {fieldVals : List (MutSourceValue F)}
    (hget : ctors[idx]? = some info)
    (hpos : info.arity > 0)
    (hlen : fieldVals.length = info.arity) :
    selectArm (.construct objBodyEnumName (bodyCtorName idx) fieldVals)
      (((pBodyShell, cont) :: incBodyArmsAux 0 ctors cont).map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ((fieldPatNames info.arity).zip fieldVals,
      (seqExprs ((fieldPatNames info.arity).map fun nm =>
        .call rtRcIncName [varE nm, litE 1]) cont).map (Nat.cast : Nat → F)) := by
  have hne : "Shell" ≠ bodyCtorName idx := Ne.symm (bodyCtorName_ne_shell idx)
  simp only [List.map_cons, selectArm, pBodyShell, MutPattern.map, MutPattern.bindings,
    hne, and_false, ↓reduceIte]
  simpa using selectArm_incBodyArmsAux (F := F) 0 ctors cont hget hpos hlen

/-! ### Strong Induction Principle on `EvalFn` -/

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
  cases h'
  assumption

/-- Strong induction principle over `EvalFn`: to prove `P` for every `EvalFn` derivation,
it suffices to prove `P` for one function call given that its body evaluates under
`EvalExprWith program P` (providing `P` on every nested call). -/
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

/-! ## 5. Certified Backward Specs for All 6 Perceus Runtime Functions -/

section RuntimeSpecs

variable {F : Type} [Field F] [DecidableEq F]

/-- 1. Backward spec for `rt_free_push(fl, p)`:
pushes cell `a` onto the head of the intrusive free list and proves `a < st.cells.length`. -/
theorem rt_free_push_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (rt : RuntimeEnv ctors prog)
    {st : PhysState} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtFreePushName [flPtr, cellPtr a] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st ram) :
    heap' = heap ∧ res = .tuple [] ∧ a < st.cells.length ∧
      RamRel ctors (st.freePush a) ram' := by
  have hbody := evalFn_fn_inv rt.hasFreePush hev
  simp only [fn_free_push, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE,
    cellFreeE, optSomeE, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
  obtain ⟨vHead, mid0, hreadFl, hrest1⟩ := evalExpr_letBind_inv hbody
  obtain ⟨pFl, hpFl, hreadOk⟩ := evalExpr_read_inv hreadFl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpFl rfl
  obtain ⟨_, _, hpEq, hgetFl, _⟩ := readRam_ok hreadOk
  simp only [flPtr, MutValue.mutPtr.injEq] at hpEq
  obtain ⟨rfl, rfl⟩ := hpEq
  rw [ramRel_get_fl hram, Option.some.injEq] at hgetFl
  subst hgetFl
  obtain ⟨_, mid1, hwriteP, hwriteFl⟩ := evalExpr_seq_inv hrest1
  obtain ⟨pCell, vFree, mid1a, mid1b, ram1, hpCell, hvFree, hwP, _, hmid1⟩ :=
    evalExpr_write_inv hwriteP
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
  obtain ⟨vHead', hvHead', rfl⟩ := evalExpr_construct1_inv hvFree
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHead' rfl
  obtain ⟨_, _, existing, hpCellEq, hgetCell, _, _, rfl⟩ := writeRam_ok hwP
  simp only [cellPtr, MutValue.mutPtr.injEq] at hpCellEq
  obtain ⟨rfl, rfl⟩ := hpCellEq
  obtain ⟨_, _, haLt, _⟩ := ramRel_get_cell hram hgetCell
  have hram1 : RamRel ctors { st with cells := st.cells.set a (.free st.flHead) }
      (ram.set (a + 1) (.construct cellEnumName "Free" [encOptCell st.flHead])) :=
    ramRel_set_cell hram (.free st.flHead)
  rw [hmid1] at hwriteFl
  obtain ⟨pFl2, vSome, mid2a, mid2b, ram2, hpFl2, hvSome, hwFl, rfl, hfin⟩ :=
    evalExpr_write_inv hwriteFl
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpFl2 rfl
  obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hvSome
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
  obtain ⟨_, _, _, hpFl2Eq, _, _, _, rfl⟩ := writeRam_ok hwFl
  simp only [flPtr, MutValue.mutPtr.injEq] at hpFl2Eq
  obtain ⟨rfl, rfl⟩ := hpFl2Eq
  cases hfin
  exact ⟨rfl, rfl, haLt, ramRel_set_fl hram1 (some a)⟩

/-- 2. Backward spec for `rt_alloc_cell(fl, body)`:
pops the intrusive free list when its head cell is `.free next`, otherwise appends a fresh cell. -/
theorem rt_alloc_cell_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (rt : RuntimeEnv ctors prog)
    {st : PhysState} {pb : PhysBody} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtAllocCellName [flPtr, mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st ram)
    (hbody : EncBody ctors pb mv) :
    let (a, st') := st.allocCell pb
    heap' = heap ∧
      res = .construct valEnumName "P" [cellPtr a] ∧
      RamRel ctors st' ram' := by
  have hlive : EncCell ctors (.live 1 pb)
      (.construct cellEnumName "Live" [.field ((1 : Nat) : F), mv]) :=
    .live (Nat.le_refl 1) (by unfold natLimit; omega) hbody
  have hfnBody := evalFn_fn_inv rt.hasAllocCell hev
  simp only [fn_alloc_cell, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE, litE,
    cellLiveE, valPE, pOptSome, pOptNone, pCellFree, pCellLive,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hreadFl hselFl hbrFl =>
    obtain ⟨pFl, hpFl, hreadFlOk⟩ := evalExpr_read_inv hreadFl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpFl rfl
    obtain ⟨_, _, hpEq, hgetFl, _⟩ := readRam_ok hreadFlOk
    simp only [flPtr, MutValue.mutPtr.injEq] at hpEq
    obtain ⟨rfl, rfl⟩ := hpEq
    rw [ramRel_get_fl hram, Option.some.injEq] at hgetFl
    subst hgetFl
    cases hhead : st.flHead with
    | none =>
      simp only [hhead, encOptCell, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hselFl
      obtain ⟨rfl, rfl⟩ := hselFl
      obtain ⟨qVal, midQ, halloc, hret⟩ := evalExpr_letBind_inv hbrFl
      obtain ⟨vCell, hMid, rMid, hvCell, rfl, hmidQ⟩ := evalExpr_alloc_inv halloc
      obtain ⟨v1, vBody, mid1, hv1, hvBody, rfl⟩ := evalExpr_construct2_inv hvCell
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
      obtain ⟨rfl, hstMid⟩ := evalExpr_var_eq hvBody rfl
      cases hstMid
      rw [hmidQ] at hret
      obtain ⟨vQ, hvQ, rfl⟩ := evalExpr_construct1_inv hret
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvQ rfl
      cases hfin
      have hlen : ram.length = st.cells.length + 1 := ramRel_length hram
      have hallocEq : st.allocCell pb =
          (st.cells.length, { cells := st.cells ++ [.live 1 pb], flHead := none }) := by
        simp [PhysState.allocCell, hhead]
      rw [hallocEq]
      exact ⟨rfl, by simp [cellPtr, MutValue.type, cellTy, hlen],
        by simpa [hhead] using ramRel_append_cell hram hlive⟩
    | some a =>
      simp only [hhead, encOptCell, selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hselFl
      obtain ⟨rfl, rfl⟩ := hselFl
      cases hbrFl with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadPOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpCellEq, hgetCell, _⟩ := readRam_ok hreadPOk
        simp only [cellPtr, MutValue.mutPtr.injEq] at hpCellEq
        obtain ⟨rfl, rfl⟩ := hpCellEq
        obtain ⟨pc, hstCell, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell
        cases hpcEnc with
        | free next =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          obtain ⟨_, mid1, hwFl, hrest1⟩ := evalExpr_seq_inv hbrP
          obtain ⟨pFl2, vNext, _, _, ram1, hpFl2, hvNext, hwFlOk, _, hmid1⟩ :=
            evalExpr_write_inv hwFl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpFl2 rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvNext rfl
          obtain ⟨_, _, _, hpFl2Eq, _, _, _, rfl⟩ := writeRam_ok hwFlOk
          simp only [flPtr, MutValue.mutPtr.injEq] at hpFl2Eq
          obtain ⟨rfl, rfl⟩ := hpFl2Eq
          have hram1 : RamRel ctors { st with flHead := next } (ram.set 0 (encOptCell next)) :=
            ramRel_set_fl hram next
          rw [hmid1] at hrest1
          obtain ⟨_, mid2, hwP, hret⟩ := evalExpr_seq_inv hrest1
          obtain ⟨pCell2, vLive, _, _, ram2, hpCell2, hvLive, hwPOk, _, hmid2⟩ :=
            evalExpr_write_inv hwP
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell2 rfl
          obtain ⟨v1, vBody, _, hv1, hvBody, rfl⟩ := evalExpr_construct2_inv hvLive
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvBody rfl
          obtain ⟨_, _, _, hpCell2Eq, _, _, _, rfl⟩ := writeRam_ok hwPOk
          simp only [cellPtr, MutValue.mutPtr.injEq] at hpCell2Eq
          obtain ⟨rfl, rfl⟩ := hpCell2Eq
          have hram2 := ramRel_set_cell (a := a) hram1 hlive
          rw [hmid2] at hret
          obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hret
          obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
          cases hfin
          have hallocEq : st.allocCell pb =
              (a, { cells := st.cells.set a (.live 1 pb), flHead := next }) := by
            simp [PhysState.allocCell, hhead, hstCell]
          rw [hallocEq]
          exact ⟨rfl, rfl, hram2⟩
        | live _ _ _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          obtain ⟨qVal, midQ, halloc, hret⟩ := evalExpr_letBind_inv hbrP
          obtain ⟨vCell, hMid, rMid, hvCell, rfl, hmidQ⟩ := evalExpr_alloc_inv halloc
          obtain ⟨v1, vBody, _, hv1, hvBody, rfl⟩ := evalExpr_construct2_inv hvCell
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
          obtain ⟨rfl, hstMid⟩ := evalExpr_var_eq hvBody rfl
          cases hstMid
          rw [hmidQ] at hret
          obtain ⟨vQ, hvQ, rfl⟩ := evalExpr_construct1_inv hret
          obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvQ rfl
          cases hfin
          have hlen : ram.length = st.cells.length + 1 := ramRel_length hram
          have hallocEq : st.allocCell pb =
              (st.cells.length, { cells := st.cells ++ [.live 1 pb], flHead := some a }) := by
            simp [PhysState.allocCell, hhead, hstCell]
          rw [hallocEq]
          exact ⟨rfl, by simp [cellPtr, MutValue.type, cellTy, hlen],
            by simpa [hhead] using ramRel_append_cell hram hlive⟩

/-- 3. Backward spec for `rt_rc_inc(v, n)`:
no-op on immediates; increments live cell RC via `p_add` (guaranteeing `rc + n < natLimit`
with zero overflow). -/
theorem rt_rc_inc_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors prog)
    {st : PhysState} {pv : PhysVal} {mv : MutSourceValue F} {n : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcIncName [mv, .field (n : F)] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st ram)
    (hv : EncVal ctors pv mv)
    (hn : n < natLimit) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ st', st.rcInc pv n = some st' ∧ RamRel ctors st' ram' := by
  have hfnBody := evalFn_fn_inv rt.hasRcInc hev
  simp only [fn_rc_inc, MutFunction.map, MutExpr.map, MutPattern.map, letE, seqE, varE,
    cellLiveE, unitE, pValP, pCellLive, pCellFree,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutV hselV hbrV =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutV rfl
    cases hv with
    | nat _ | erased | ctor0 _ _ _ =>
      simp only [selectArm, MutPattern.bindings] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbrV
      cases hfin
      exact ⟨rfl, rfl, st, rfl, hram⟩
    | ptr a =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      cases hbrV with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, _⟩ := readRam_ok hreadOk
        simp only [cellPtr, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell
        cases hpcEnc with
        | free next =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrP)
        | @live rc pb mvBody hRcPos hRcLt hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.cons_append, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutRc hselRc hbrRc =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
            have hne0 : ((0 : Nat) : F) ≠ (rc : F) := by
              intro h0
              have := (smallCast_nat_eq_zero sc hRcLt).mp h0
              omega
            simp only [selectArm, MutPattern.bindings, hne0, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hselRc
            obtain ⟨rfl, rfl⟩ := hselRc
            obtain ⟨vRc1, midAdd, hcallAdd, hwriteP⟩ := evalExpr_letBind_inv hbrRc
            obtain ⟨vRc, vN, midA1, midA2, hvRc, hvN, hfnAdd⟩ := evalExpr_call2_inv hcallAdd
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvRc rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvN rfl
            rcases midAdd with ⟨hMid, rMid⟩
            obtain ⟨rfl, rfl, hsumLt, rfl, _⟩ :=
              PrimSpec.p_add_sound rt.hasPrims sc hRcLt hn hfnAdd
            obtain ⟨pCell2, vLive, _, _, ram2, hpCell2, hvLive, hwOk, rfl, hfin⟩ :=
              evalExpr_write_inv hwriteP
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell2 rfl
            obtain ⟨v1, vBody, _, hv1, hvBody, rfl⟩ := evalExpr_construct2_inv hvLive
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvBody rfl
            obtain ⟨_, _, _, hpCell2Eq, _, _, _, rfl⟩ := writeRam_ok hwOk
            simp only [cellPtr, MutValue.mutPtr.injEq] at hpCell2Eq
            obtain ⟨rfl, rfl⟩ := hpCell2Eq
            cases hfin
            have hrcNe0 : rc ≠ 0 := by omega
            have hrc1Pos : 1 ≤ rc + n := by omega
            refine ⟨rfl, rfl, { st with cells := st.cells.set a (.live (rc + n) pb) },
              by simp [PhysState.rcInc, hstCell, hrcNe0],
              ramRel_set_cell hram (.live hrc1Pos hsumLt hBody)⟩

/-- 4. Batch increment sequencer spec (reused by both `fn_ensure_unique` and `resetE`). -/
theorem rt_rc_inc_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors prog)
    {locals : MutEnvironment F Nat} {names : List String} {pvs : List PhysVal}
    {cont : MutExpr Nat} {st : PhysState}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((seqExprs (names.map fun nm => .call rtRcIncName [varE nm, litE 1]) cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st ram)
    (hvals : List.Forall₂
      (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ EncVal ctors pv mv)
      names pvs) :
    ∃ st₁ ram₁,
      st.rcIncList pvs = some st₁ ∧
      RamRel ctors st₁ ram₁ ∧
      EvalExpr prog locals (cont.map Nat.cast) (heap, ram₁) res (heap', ram') := by
  induction hvals generalizing st ram with
  | nil => exact ⟨st, ram, rfl, hram, hev⟩
  | @cons nm pv nms pvs hhead htail ih =>
    obtain ⟨mv, hlu, henc⟩ := hhead
    simp only [List.map_cons, seqExprs, seqE, varE, litE, MutExpr.map, MutPattern.map] at hev
    obtain ⟨vRes, mid, hcall, hrest⟩ := evalExpr_seq_inv hev
    obtain ⟨v1, v2, mid1, mid2, hv1, hv2, hfnInc⟩ := evalExpr_call2_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlu
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv2
    rcases mid with ⟨heap1, ram1⟩
    obtain ⟨rfl, _, st1, hinc1, hram1⟩ :=
      rt_rc_inc_spec sc rt hfnInc hram henc (by unfold natLimit; omega)
    obtain ⟨st2, ram2, hincRest, hram2, hcont⟩ := ih hrest hram1
    exact ⟨st2, ram2, by simp [PhysState.rcIncList, hinc1, hincRest], hram2, hcont⟩

/-- Spec for `incBodyFieldsExpr`: dispatches on an encoded `ObjBody`, increments every field
via `rt_rc_inc_list_spec`, and runs the continuation with the field pattern bindings prepended. -/
theorem incBodyFieldsExpr_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors prog)
    {locals : MutEnvironment F Nat} {bodyVar : String} {cont : MutExpr Nat}
    {st : PhysState} {pb : PhysBody} {mvBody : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((incBodyFieldsExpr ctors bodyVar cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hbodyVar : locals.find? (·.1 == bodyVar) = some (bodyVar, mvBody))
    (hbody : EncBody ctors pb mvBody)
    (hram : RamRel ctors st ram) :
    ∃ (n : Nat) (fieldVals : List (MutSourceValue F)) (st₁ : PhysState) (ram₁ : MutRam F),
      (fieldPatNames n).length = fieldVals.length ∧
      st.rcIncList pb.fields = some st₁ ∧
      RamRel ctors st₁ ram₁ ∧
      EvalExpr prog ((fieldPatNames n).zip fieldVals ++ locals) (cont.map Nat.cast)
        (heap, ram₁) res (heap', ram') := by
  cases hbody with
  | @mk idx entry fieldVals hEntry hArityPos _ hFieldsLen hFields =>
    obtain ⟨hget, _⟩ := ctorEntry?_sound hEntry
    have hfvLen : fieldVals.length = entry.arity := hFields.length_eq.symm.trans hFieldsLen
    simp only [incBodyFieldsExpr, varE, MutExpr.map] at hev
    cases hev with
    | matchValue hscrut hsel hbr =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hbodyVar
      rw [selectArm_incBodyFieldsExpr ctors cont hget hArityPos hfvLen] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hvals := forall₂_lookup_of_zip_append (rest := locals)
        (fieldPatNames_nodup entry.arity) (by simp [hfvLen]) hFields
      obtain ⟨st₁, ram₁, hincL, hram₁, hcont⟩ := rt_rc_inc_list_spec sc rt hbr hram hvals
      exact ⟨entry.arity, fieldVals, st₁, ram₁, by simp [hfvLen], hincL, hram₁, hcont⟩

/-! ### Recursive `rt_rc_dec` Proof via `evalFn_strong_ind` -/

private def RcDecOk (ctors : List IxCC.Lam.CtorInfo)
    (name : String) (args : List (MutSourceValue F))
    (s : MutStore F) (res : MutSourceValue F) (s' : MutStore F) : Prop :=
  name = rtRcDecName →
  ∀ mv pv st, args = [flPtr, mv] → RamRel ctors st s.2 → EncVal ctors pv mv →
    s'.1 = s.1 ∧ res = .tuple [] ∧
    ∃ fuel st', st.rcDecList fuel [pv] = some st' ∧ RamRel ctors st' s'.2

private theorem evalExprWith_rcDecList
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    {locals : MutEnvironment F Nat} {flVar : String} {names : List String} {pvs : List PhysVal}
    {cont : MutExpr Nat} {st : PhysState}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExprWith prog (RcDecOk ctors) locals
      ((seqExprs (names.map fun nm => .call rtRcDecName [varE flVar, varE nm]) cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hfl : locals.find? (·.1 == flVar) = some (flVar, flPtr))
    (hram : RamRel ctors st ram)
    (hvals : List.Forall₂
      (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ EncVal ctors pv mv)
      names pvs) :
    ∃ fuel st₁ ram₁,
      st.rcDecList fuel pvs = some st₁ ∧
      RamRel ctors st₁ ram₁ ∧
      EvalExprWith prog (RcDecOk ctors) locals (cont.map Nat.cast) (heap, ram₁) res (heap', ram') := by
  induction hvals generalizing st ram with
  | nil => exact ⟨0, st, ram, rfl, hram, hev⟩
  | @cons nm pv nms pvs hhead htail ih =>
    obtain ⟨mv, hlu, henc⟩ := hhead
    simp only [List.map_cons, seqExprs, seqE, varE, MutExpr.map, MutPattern.map] at hev
    cases hev with
    | letValue hcall hpat hrest =>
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
            rename_i mid
            rcases mid with ⟨heap1, ram1⟩
            obtain ⟨hheap1, _, f1, st1, hdec1, hram1⟩ :=
              hspec rfl _ pv st rfl hram henc
            dsimp only at hheap1 hram1
            subst hheap1
            obtain ⟨f2, st2, ram2, hdecRest, hram2, hcont⟩ := ih hrest hram1
            exact ⟨f1 + f2, st2, ram2, rcDecList_append hdec1 hdecRest, hram2, hcont⟩

/-- 5. Backward spec for recursive `rt_rc_dec(fl, v)`:
extracts the exact finite fuel directly from the big-step derivation via `evalFn_strong_ind`. -/
theorem rt_rc_dec_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors prog)
    {st : PhysState} {pv : PhysVal} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtRcDecName [flPtr, mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st ram)
    (hv : EncVal ctors pv mv) :
    heap' = heap ∧ res = .tuple [] ∧
      ∃ fuel st', st.rcDecList fuel [pv] = some st' ∧ RamRel ctors st' ram' := by
  have hall : RcDecOk ctors rtRcDecName [flPtr, mv] (heap, ram) res (heap', ram') := by
    refine evalFn_strong_ind (RcDecOk ctors) ?_ hev
    intro name args locals body before result after hprep hbody hname mv' pv' st' hargs hram' hv'
    subst hname hargs
    rcases before with ⟨hBefore, rBefore⟩
    rcases after with ⟨hAfter, rAfter⟩
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfn', _, _, rfl, rfl⟩ := fnCase
      rw [rt.hasRcDec] at hfn'
      cases hfn'
      simp only [fn_rc_dec, MutFunction.map, MutExpr.map, MutPattern.map, seqE, varE, litE, subE,
        cellLiveE, unitE, pValP, pCellLive, pCellFree,
        List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hbody
      cases hbody with
      | matchValue hscrutV hselV hbrV =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutV.toEvalExpr rfl
        cases hv' with
        | nat _ | erased | ctor0 _ _ _ =>
          simp only [selectArm, MutPattern.bindings] at hselV
          obtain ⟨rfl, rfl⟩ := hselV
          obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbrV.toEvalExpr
          cases hfin
          exact ⟨rfl, rfl, 1, st', rfl, hram'⟩
        | ptr a =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselV
          obtain ⟨rfl, rfl⟩ := hselV
          cases hbrV with
          | matchValue hreadP hselP hbrP =>
            obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP.toEvalExpr
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
            obtain ⟨_, _, hpEq, hgetCell, _⟩ := readRam_ok hreadOk
            simp only [cellPtr, MutValue.mutPtr.injEq] at hpEq
            obtain ⟨rfl, rfl⟩ := hpEq
            obtain ⟨pc, hstCell, _, hpcEnc⟩ := ramRel_get_cell hram' hgetCell
            cases hpcEnc with
            | free next =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.append_nil] at hselP
              obtain ⟨rfl, rfl⟩ := hselP
              exact False.elim (evalExpr_letWildcard_trapAssert_impossible hbrP.toEvalExpr)
            | @live rc pb mvBody hRcPos hRcLt hBody =>
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hselP
              obtain ⟨rfl, rfl⟩ := hselP
              cases hbrP with
              | matchValue hscrutRc hselRc hbrRc =>
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc.toEvalExpr rfl
                have hne0 : ((0 : Nat) : F) ≠ (rc : F) := by
                  intro h0
                  have := (smallCast_nat_eq_zero sc hRcLt).mp h0
                  omega
                simp only [selectArm, MutPattern.bindings, hne0, ↓reduceIte] at hselRc
                by_cases h1 : ((1 : Nat) : F) = (rc : F)
                · have hrc1 : rc = 1 := (smallCast_nat_eq_one sc hRcLt).mp h1
                  subst hrc1
                  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc
                  obtain ⟨rfl, rfl⟩ := hselRc
                  cases hBody with
                  | @mk idx entry fieldVals hEntry hArityPos _ hFieldsLen hFields =>
                    obtain ⟨hgetCtor, _⟩ := ctorEntry?_sound hEntry
                    have hfvLen : fieldVals.length = entry.arity :=
                      hFields.length_eq.symm.trans hFieldsLen
                    simp only [decBodyFieldsExpr, varE, MutExpr.map] at hbrRc
                    cases hbrRc with
                    | matchValue hscrutB hselB hbrB =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
                      rw [selectArm_decBodyFieldsExpr ctors flParamName
                        (.call rtFreePushName [.var flParamName, .var "p"])
                        hgetCtor hArityPos hfvLen] at hselB
                      simp only [Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      have hpreFl : ∀ q ∈ (fieldPatNames entry.arity).zip fieldVals,
                          q.1 ≠ flParamName := by
                        intro q hq
                        have hmem := (List.of_mem_zip hq).1
                        simp only [fieldPatNames, List.mem_map] at hmem
                        rcases hmem with ⟨j, _, hj⟩
                        rw [← hj]
                        exact fieldPatName_ne_fl j
                      have hpreP : ∀ q ∈ (fieldPatNames entry.arity).zip fieldVals,
                          q.1 ≠ "p" := by
                        intro q hq
                        have hmem := (List.of_mem_zip hq).1
                        simp only [fieldPatNames, List.mem_map] at hmem
                        rcases hmem with ⟨j, _, hj⟩
                        rw [← hj]
                        exact fieldPatName_ne_p j
                      have hflLu :
                          ((fieldPatNames entry.arity).zip fieldVals ++
                            [("rc", .field ((1 : Nat) : F)),
                             ("body", .construct objBodyEnumName (bodyCtorName idx) fieldVals),
                             ("p", cellPtr a), (flParamName, flPtr),
                             ("v", .construct valEnumName "P" [cellPtr a])]).find?
                              (·.1 == flParamName) = some (flParamName, flPtr) := by
                        rw [find?_append_of_not_mem hpreFl]
                        rfl
                      have hpLu :
                          ((fieldPatNames entry.arity).zip fieldVals ++
                            [("rc", .field ((1 : Nat) : F)),
                             ("body", .construct objBodyEnumName (bodyCtorName idx) fieldVals),
                             ("p", cellPtr a), (flParamName, flPtr),
                             ("v", .construct valEnumName "P" [cellPtr a])]).find?
                              (·.1 == "p") = some ("p", cellPtr a) := by
                        rw [find?_append_of_not_mem hpreP]
                        rfl
                      have hvals := forall₂_lookup_of_zip_append
                        (rest := [("rc", .field ((1 : Nat) : F)),
                          ("body", .construct objBodyEnumName (bodyCtorName idx) fieldVals),
                          ("p", cellPtr a), (flParamName, flPtr),
                          ("v", .construct valEnumName "P" [cellPtr a])])
                        (fieldPatNames_nodup entry.arity) (by simp [hfvLen]) hFields
                      obtain ⟨fFields, st₁, ram₁, hdecFields, hram₁, hcont⟩ :=
                        evalExprWith_rcDecList hbrB hflLu hram' hvals
                      have hcontE := hcont.toEvalExpr
                      simp only [MutExpr.map, List.map_cons, List.map_nil] at hcontE
                      obtain ⟨vFl, vP, mid1, mid2, hvFl, hvP, hfnPush⟩ := evalExpr_call2_inv hcontE
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl hflLu
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP hpLu
                      obtain ⟨rfl, rfl, _, hram₂⟩ := rt_free_push_spec rt hfnPush hram₁
                      refine ⟨rfl, rfl, fFields + 1, st₁.freePush a, ?_, hram₂⟩
                      simp [PhysState.rcDecList, hstCell, hdecFields]
                · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc
                  obtain ⟨rfl, rfl⟩ := hselRc
                  have hrcNe0 : rc ≠ 0 := by omega
                  have hrcNe1 : rc ≠ 1 := fun heq => h1 (by rw [heq])
                  have hrcGe2 : 2 ≤ rc := by omega
                  obtain ⟨pCell2, vLive, _, _, ram2, hpCell2, hvLive, hwOk, rfl, hfin⟩ :=
                    evalExpr_write_inv hbrRc.toEvalExpr
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell2 rfl
                  obtain ⟨vSub, vBody, _, hvSub, hvBody, rfl⟩ := evalExpr_construct2_inv hvLive
                  obtain ⟨xRc, x1, _, hxRc, hx1, hop⟩ := evalExpr_binary_inv hvSub
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxRc rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx1
                  simp only [evalBinOp, Except.ok.injEq] at hop
                  subst hop
                  obtain ⟨hvBodyEq, rfl⟩ := evalExpr_var_eq hvBody rfl
                  subst vBody
                  obtain ⟨_, _, _, hpCell2Eq, _, _, _, rfl⟩ := writeRam_ok hwOk
                  simp only [cellPtr, MutValue.mutPtr.injEq] at hpCell2Eq
                  obtain ⟨rfl, rfl⟩ := hpCell2Eq
                  cases hfin
                  rw [nat_cast_sub_one (by omega)]
                  have hcellNew : EncCell ctors (.live (rc - 1) pb)
                      (.construct cellEnumName "Live" [.field ((rc - 1 : Nat) : F), mvBody]) :=
                    .live (by omega) (by omega) hBody
                  refine ⟨rfl, rfl, 1, { st' with cells := st'.cells.set a (.live (rc - 1) pb) },
                    ?_, ramRel_set_cell hram' hcellNew⟩
                  simp [PhysState.rcDecList, hstCell, hrcNe0, hrcNe1]
    · obtain ⟨_, hnone, _, _, _⟩ := mapCase
      rw [rt.hasRcDec] at hnone
      cases hnone
  exact hall rfl mv pv st rfl hram hv

/-- Batch decrement sequencer spec (reusable by `Backward.lean` for `resetE`'s `deadDecs`). -/
theorem rt_rc_dec_list_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors prog)
    {locals : MutEnvironment F Nat} {flVar : String} {names : List String} {pvs : List PhysVal}
    {cont : MutExpr Nat} {st : PhysState}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((seqExprs (names.map fun nm => .call rtRcDecName [varE flVar, varE nm]) cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hfl : locals.find? (·.1 == flVar) = some (flVar, flPtr))
    (hram : RamRel ctors st ram)
    (hvals : List.Forall₂
      (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ EncVal ctors pv mv)
      names pvs) :
    ∃ fuel st₁ ram₁,
      st.rcDecList fuel pvs = some st₁ ∧
      RamRel ctors st₁ ram₁ ∧
      EvalExpr prog locals (cont.map Nat.cast) (heap, ram₁) res (heap', ram') := by
  induction hvals generalizing st ram with
  | nil => exact ⟨0, st, ram, rfl, hram, hev⟩
  | @cons nm pv nms pvs hhead htail ih =>
    obtain ⟨mv, hlu, henc⟩ := hhead
    simp only [List.map_cons, seqExprs, seqE, varE, MutExpr.map, MutPattern.map] at hev
    obtain ⟨_, mid, hcall, hrest⟩ := evalExpr_seq_inv hev
    obtain ⟨v1, v2, _, _, hv1, hv2, hfnDec⟩ := evalExpr_call2_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hfl
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hlu
    rcases mid with ⟨heap1, ram1⟩
    obtain ⟨rfl, _, f1, st1, hdec1, hram1⟩ := rt_rc_dec_spec sc rt hfnDec hram henc
    obtain ⟨f2, st2, ram2, hdecRest, hram2, hcont⟩ := ih hrest hram1
    exact ⟨f1 + f2, st2, ram2, rcDecList_append hdec1 hdecRest, hram2, hcont⟩

/-- Spec for `decBodyFieldsExpr`: dispatches on an encoded `ObjBody`, decrements every field
via `rt_rc_dec_list_spec`, and runs the continuation with the field pattern bindings prepended. -/
theorem decBodyFieldsExpr_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors prog)
    {locals : MutEnvironment F Nat} {flVar bodyVar : String} {cont : MutExpr Nat}
    {st : PhysState} {pb : PhysBody} {mvBody : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalExpr prog locals
      ((decBodyFieldsExpr ctors flVar bodyVar cont).map Nat.cast)
      (heap, ram) res (heap', ram'))
    (hflNe : ∀ j, fieldPatName j ≠ flVar)
    (hflVar : locals.find? (·.1 == flVar) = some (flVar, flPtr))
    (hbodyVar : locals.find? (·.1 == bodyVar) = some (bodyVar, mvBody))
    (hbody : EncBody ctors pb mvBody)
    (hram : RamRel ctors st ram) :
    ∃ (n : Nat) (fieldVals : List (MutSourceValue F)) (fuel : Nat)
      (st₁ : PhysState) (ram₁ : MutRam F),
      (fieldPatNames n).length = fieldVals.length ∧
      st.rcDecList fuel pb.fields = some st₁ ∧
      RamRel ctors st₁ ram₁ ∧
      EvalExpr prog ((fieldPatNames n).zip fieldVals ++ locals) (cont.map Nat.cast)
        (heap, ram₁) res (heap', ram') := by
  cases hbody with
  | @mk idx entry fieldVals hEntry hArityPos _ hFieldsLen hFields =>
    obtain ⟨hget, _⟩ := ctorEntry?_sound hEntry
    have hfvLen : fieldVals.length = entry.arity := hFields.length_eq.symm.trans hFieldsLen
    simp only [decBodyFieldsExpr, varE, MutExpr.map] at hev
    cases hev with
    | matchValue hscrut hsel hbr =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hbodyVar
      rw [selectArm_decBodyFieldsExpr ctors flVar cont hget hArityPos hfvLen] at hsel
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      have hpreFl : ∀ q ∈ (fieldPatNames entry.arity).zip fieldVals, q.1 ≠ flVar := by
        intro q hq
        have hmem := (List.of_mem_zip hq).1
        simp only [fieldPatNames, List.mem_map] at hmem
        rcases hmem with ⟨j, _, hj⟩
        rw [← hj]
        exact hflNe j
      have hflLu : ((fieldPatNames entry.arity).zip fieldVals ++ locals).find? (·.1 == flVar) =
          some (flVar, flPtr) := by
        rw [find?_append_of_not_mem hpreFl]
        exact hflVar
      have hvals := forall₂_lookup_of_zip_append (rest := locals)
        (fieldPatNames_nodup entry.arity) (by simp [hfvLen]) hFields
      obtain ⟨fuel, st₁, ram₁, hdecL, hram₁, hcont⟩ :=
        rt_rc_dec_list_spec sc rt hbr hflLu hram hvals
      exact ⟨entry.arity, fieldVals, fuel, st₁, ram₁, by simp [hfvLen], hdecL, hram₁, hcont⟩

/-- 6. Backward spec for `rt_drop_slot(fl, s)`:
pushes `some a` onto the intrusive free list (proving `a < st.cells.length`) and is a no-op on `none`. -/
theorem rt_drop_slot_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (rt : RuntimeEnv ctors prog)
    {st : PhysState} {slot : Option Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtDropSlotName [flPtr, encOptCell slot] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st ram) :
    heap' = heap ∧ res = .tuple [] ∧
      (∀ a, slot = some a → a < st.cells.length) ∧
      RamRel ctors (st.dropSlot slot) ram' := by
  have hfnBody := evalFn_fn_inv rt.hasDropSlot hev
  simp only [fn_drop_slot, MutFunction.map, MutExpr.map, MutPattern.map, varE, unitE,
    pOptSome, pOptNone, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut rfl
    cases slot with
    | none =>
      simp only [encOptCell, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨rfl, hfin⟩ := evalExpr_tuple_nil_inv hbr
      cases hfin
      exact ⟨rfl, rfl, (fun _ h => by cases h), hram⟩
    | some a =>
      simp only [encOptCell, selectArm, MutPattern.bindings, MutPattern.bindingsList,
        bind, Option.bind, pure, List.append_nil] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨vFl, vP, _, _, hvFl, hvP, hfnPush⟩ := evalExpr_call2_inv hbr
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl rfl
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP rfl
      obtain ⟨rfl, rfl, haLt, hram'⟩ := rt_free_push_spec rt hfnPush hram
      refine ⟨rfl, rfl, fun a' ha' => ?_, hram'⟩
      cases ha'
      exact haLt

/-- 7. Backward spec for `rt_ensure_unique(fl, v)`:
no-op on immediates and unique cells (`rc = 1`); on shared cells (`rc > 1`), increments all
field RCs, decrements the original cell's RC, and allocates a fresh unique copy via `rt_alloc_cell`. -/
theorem rt_ensure_unique_spec
    {ctors : List IxCC.Lam.CtorInfo} {prog : MutProgram F}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv ctors prog)
    {st : PhysState} {pv : PhysVal} {mv : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {res : MutSourceValue F}
    (hev : EvalFn prog rtEnsureUniqueName [flPtr, mv] (heap, ram) res (heap', ram'))
    (hram : RamRel ctors st ram)
    (hv : EncVal ctors pv mv) :
    heap' = heap ∧
      ∃ pv' st', st.ensureUnique pv = some (pv', st') ∧
        EncVal ctors pv' res ∧ RamRel ctors st' ram' := by
  have hfnBody := evalFn_fn_inv rt.hasEnsureUnique hev
  simp only [fn_ensure_unique, MutFunction.map, MutExpr.map, MutPattern.map, seqE, varE, litE,
    subE, cellLiveE, valPE, pValP, pCellLive, pCellFree,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right] at hfnBody
  cases hfnBody with
  | matchValue hscrutV hselV hbrV =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutV rfl
    cases hv with
    | nat hn =>
      simp only [selectArm, MutPattern.bindings] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrV rfl
      cases hfin
      exact ⟨rfl, .imm (.lit (.nat _)), st, rfl, .nat hn, hram⟩
    | erased =>
      simp only [selectArm, MutPattern.bindings] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrV rfl
      cases hfin
      exact ⟨rfl, .imm .erased, st, rfl, .erased, hram⟩
    | ctor0 hEntry hArity hFieldless =>
      simp only [selectArm, MutPattern.bindings] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrV rfl
      cases hfin
      exact ⟨rfl, .imm (.ctor0 _), st, rfl, .ctor0 hEntry hArity hFieldless, hram⟩
    | ptr a =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hselV
      obtain ⟨rfl, rfl⟩ := hselV
      cases hbrV with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, _⟩ := readRam_ok hreadOk
        simp only [cellPtr, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell
        cases hpcEnc with
        | free next =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (trapValE_impossible hbrP)
        | @live rc pb mvBody hRcPos hRcLt hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.cons_append, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutRc hselRc hbrRc =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
            have hne0 : ((0 : Nat) : F) ≠ (rc : F) := by
              intro h0
              have := (smallCast_nat_eq_zero sc hRcLt).mp h0
              omega
            simp only [selectArm, MutPattern.bindings, hne0, ↓reduceIte] at hselRc
            by_cases h1 : ((1 : Nat) : F) = (rc : F)
            · have hrc1 : rc = 1 := (smallCast_nat_eq_one sc hRcLt).mp h1
              subst hrc1
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc
              obtain ⟨rfl, rfl⟩ := hselRc
              obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hbrRc
              obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
              cases hfin
              exact ⟨rfl, .ptr a, st, by simp [PhysState.ensureUnique, hstCell], .ptr a, hram⟩
            · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc
              obtain ⟨rfl, rfl⟩ := hselRc
              have hrcNe0 : rc ≠ 0 := by omega
              have hrcNe1 : rc ≠ 1 := fun heq => h1 (by rw [heq])
              obtain ⟨nF, fVals, st₁, ram₁, hlenF, hincL, hram₁, hcont⟩ :=
                incBodyFieldsExpr_spec sc rt hbrRc rfl hBody hram
              have hpreFl : ∀ q ∈ (fieldPatNames nF).zip fVals, q.1 ≠ flParamName := by
                intro q hq
                have hmem := (List.of_mem_zip hq).1
                simp only [fieldPatNames, List.mem_map] at hmem
                rcases hmem with ⟨j, _, hj⟩
                rw [← hj]
                exact fieldPatName_ne_fl j
              have hpreP : ∀ q ∈ (fieldPatNames nF).zip fVals, q.1 ≠ "p" := by
                intro q hq
                have hmem := (List.of_mem_zip hq).1
                simp only [fieldPatNames, List.mem_map] at hmem
                rcases hmem with ⟨j, _, hj⟩
                rw [← hj]
                exact fieldPatName_ne_p j
              have hpLu :
                  ((fieldPatNames nF).zip fVals ++
                    [("rc", .field (rc : F)), ("body", mvBody), ("p", cellPtr a),
                     (flParamName, flPtr),
                     ("v", .construct valEnumName "P" [cellPtr a])]).find? (·.1 == "p") =
                    some ("p", cellPtr a) := by
                rw [find?_append_of_not_mem hpreP]
                rfl
              have hflLu :
                  ((fieldPatNames nF).zip fVals ++
                    [("rc", .field (rc : F)), ("body", mvBody), ("p", cellPtr a),
                     (flParamName, flPtr),
                     ("v", .construct valEnumName "P" [cellPtr a])]).find? (·.1 == flParamName) =
                    some (flParamName, flPtr) := by
                rw [find?_append_of_not_mem hpreFl]
                rfl
              simp only [MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hcont
              cases hcont with
              | matchValue hreadP1 hselP1 hbrP1 =>
                obtain ⟨pCell1, hpCell1, hreadOk1⟩ := evalExpr_read_inv hreadP1
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell1 hpLu
                obtain ⟨_, _, hpEq1, hgetCell1, _⟩ := readRam_ok hreadOk1
                simp only [cellPtr, MutValue.mutPtr.injEq] at hpEq1
                obtain ⟨rfl, rfl⟩ := hpEq1
                obtain ⟨pc₁, hstCell₁, _, hpc₁Enc⟩ := ramRel_get_cell hram₁ hgetCell1
                cases hpc₁Enc with
                | free next₁ =>
                  simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                    bind, Option.bind, pure, List.append_nil] at hselP1
                  obtain ⟨rfl, rfl⟩ := hselP1
                  exact False.elim (trapValE_impossible hbrP1)
                | @live rc₁ pb₁ mvBody₁ hRc₁Pos hRc₁Lt hBody₁ =>
                  simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                    bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP1
                  obtain ⟨rfl, rfl⟩ := hselP1
                  cases hbrP1 with
                  | matchValue hscrutRc1 hselRc1 hbrRc1 =>
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc1 rfl
                    have hne10 : ((0 : Nat) : F) ≠ (rc₁ : F) := by
                      intro h0
                      have := (smallCast_nat_eq_zero sc hRc₁Lt).mp h0
                      omega
                    simp only [selectArm, MutPattern.bindings, hne10, ↓reduceIte] at hselRc1
                    by_cases h11 : ((1 : Nat) : F) = (rc₁ : F)
                    · simp only [h11, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc1
                      obtain ⟨rfl, rfl⟩ := hselRc1
                      exact False.elim (trapValE_impossible hbrRc1)
                    · simp only [h11, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc1
                      obtain ⟨rfl, rfl⟩ := hselRc1
                      have hrc₁Gt1 : rc₁ > 1 := by
                        have hne1 : rc₁ ≠ 1 := fun heq => h11 (by rw [heq])
                        omega
                      obtain ⟨_, midW, hwriteP1, hcallAlloc⟩ := evalExpr_seq_inv hbrRc1
                      obtain ⟨pCell2, vLive2, _, _, ram2, hpCell2, hvLive2, hwOk2, _, hmidW⟩ :=
                        evalExpr_write_inv hwriteP1
                      have hpLu2 :
                          (("rc1", .field (rc₁ : F)) :: ("body1", mvBody₁) ::
                            ((fieldPatNames nF).zip fVals ++
                              [("rc", .field (rc : F)), ("body", mvBody), ("p", cellPtr a),
                               (flParamName, flPtr),
                               ("v", .construct valEnumName "P" [cellPtr a])])).find?
                            (·.1 == "p") = some ("p", cellPtr a) := by
                        simp only [List.find?_cons]
                        exact hpLu
                      have hflLu2 :
                          (("rc1", .field (rc₁ : F)) :: ("body1", mvBody₁) ::
                            ((fieldPatNames nF).zip fVals ++
                              [("rc", .field (rc : F)), ("body", mvBody), ("p", cellPtr a),
                               (flParamName, flPtr),
                               ("v", .construct valEnumName "P" [cellPtr a])])).find?
                            (·.1 == flParamName) = some (flParamName, flPtr) := by
                        simp only [List.find?_cons]
                        exact hflLu
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell2 hpLu2
                      obtain ⟨vSub, vB1, _, hvSub, hvB1, rfl⟩ := evalExpr_construct2_inv hvLive2
                      obtain ⟨xRc1, x1, _, hxRc1, hx1, hop⟩ := evalExpr_binary_inv hvSub
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxRc1 rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx1
                      simp only [evalBinOp, Except.ok.injEq] at hop
                      subst hop
                      obtain ⟨hvB1Eq, rfl⟩ := evalExpr_var_eq hvB1 rfl
                      subst vB1
                      obtain ⟨_, _, _, hpCell2Eq, _, _, _, rfl⟩ := writeRam_ok hwOk2
                      simp only [cellPtr, MutValue.mutPtr.injEq] at hpCell2Eq
                      obtain ⟨rfl, rfl⟩ := hpCell2Eq
                      rw [nat_cast_sub_one (by omega)] at hmidW
                      let st₂ : PhysState := { st₁ with cells := st₁.cells.set a (.live (rc₁ - 1) pb₁) }
                      have hram₂ : RamRel ctors st₂
                          (ram₁.set (a + 1)
                            (.construct cellEnumName "Live" [.field ((rc₁ - 1 : Nat) : F), mvBody₁])) :=
                        ramRel_set_cell hram₁ (.live (by omega) (by omega) hBody₁)
                      rw [hmidW] at hcallAlloc
                      obtain ⟨vFl2, vB2, _, _, hvFl2, hvB2, hfnAlloc⟩ := evalExpr_call2_inv hcallAlloc
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl2 hflLu2
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvB2 rfl
                      have hallocSpec := rt_alloc_cell_spec rt hfnAlloc hram₂ hBody₁
                      rcases hallocEq : st₂.allocCell pb₁ with ⟨aNew, st₃⟩
                      simp only [hallocEq] at hallocSpec
                      obtain ⟨rfl, rfl, hram₃⟩ := hallocSpec
                      refine ⟨rfl, .ptr aNew, st₃, ?_, .ptr aNew, hram₃⟩
                      simp only [PhysState.ensureUnique, hstCell, beq_iff_eq, hrcNe0, hrcNe1,
                        ite_false, bind, Option.bind, hincL, hstCell₁, hrc₁Gt1, ite_true]
                      change (let (aNew, st₃) := st₂.allocCell pb₁; some (PhysVal.ptr aNew, st₃)) =
                        some (PhysVal.ptr aNew, st₃)
                      rw [hallocEq]

end RuntimeSpecs

end IxCCAiur.Mutable
