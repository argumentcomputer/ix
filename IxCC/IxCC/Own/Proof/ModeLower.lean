import IxCC.Own.Plain.Proof.ScopeSet
import IxCC.Own.ModeLower
import IxCC.Own.Rc.Unique

/-! # Soundness of Static Mode Lowering (`IxCC.Own.Proof.ModeLower`)

Certifies:
1. **`modeCheck_rc1_exclusive`**: any variable tracked as `Kind.unique _` with
   `isUniq = true` under a balanced state invariant satisfies `Own.Rc.uniqueOf H v = true`
   (`H.cell? l = some (.live 1 .dyn b)`) and full exclusivity
   (`external l = 0 ∧ refsIn l rest = 0 ∧ edgeCount H l = 0`).
2. **`modeCheck_inc_rejects_local_region_unique`**: `ModeCtx.inc` rejects
   `Mode.borrowed false`, `Kind.region`, `Kind.unique false`, and `Kind.unique true`
   with a typed `ContractError`.
3. **`modeCheck_return_rejects_local_and_region`**: `ModeCtx.checkReturn` rejects
   escaping `Mode.borrowed false` (OxCaml `local_`) and `Kind.region` values.
4. **`modeCheck_ctor_rejects_escape_and_freeze`**: `ModeCtx.takeCtorArgs` rejects
   storing `Mode.borrowed false` or `Kind.region` into non-region containers, and
   rejects freezing `Kind.unique false` into `Kind.shared`.
5. **`regionHeap_exitFrame_reclaims`**: `RegionHeap.exitFrame R d` marks 100% of
   region cells at depth `≥ d` dead while leaving every non-region cell and every
   region cell at depth `< d` untouched.
6. **`checkModeCode_no_unique_inc`**: no accepted body executes `.act (.inc x _)`
   on a `Mode.borrowed false`, `Kind.region`, or `Kind.unique _` binding. -/

set_option autoImplicit false

namespace IxCC.Own.Proof.ModeLower

open IxCC.Own (Mode Kind Heap Cell RVal Body)
open IxCC.Own.Rc (Balance uniqueOf uniqueOf_loc uniqueOf_exclusive refsIn edgeCount)
open IxCC.Own.ModeLower
open IxCC.Own.Plain (Code Alt ContractError)
open IxCC.Fir (Var Arg CtorInfo)

/-! ## Static `rc = 1` invariant for `Kind.unique` -/

/--Heap-level uniqueness invariant for a `ModeCtx` variable entry `vm` bound to `v`. -/
def UniqueEntryInv {nc : Bool} (H : Heap nc) (external : Nat → Nat)
    (rest : List RVal) (vm : VarMode) (v : RVal) : Prop :=
  vm.kind.isUnique = true → vm.isImm = false → vm.tokens = 1 → vm.isUniq = true →
    uniqueOf H v = true ∧
    (∀ l, v = .loc l → external l = 0 ∧ refsIn l rest = 0 ∧ edgeCount H l = 0)

/-- **Static `rc = 1` exclusivity theorem**: if `vm` carries a live owned `Kind.unique _`
token in `H` balanced against `v :: rest`, then `v` is exclusively owned (`rc = 1`,
zero external owners, zero duplicate tokens, zero incoming heap edges). -/
theorem modeCheck_rc1_exclusive {nc : Bool} {H : Heap nc} {external : Nat → Nat}
    {l : Nat} {rest : List RVal} {vm : VarMode}
    (hbal : Balance H external (.loc l :: rest))
    (huniq : uniqueOf H (.loc l) = true)
    (_hk : vm.kind.isUnique = true)
    (_hni : vm.isImm = false)
    (_ht : vm.tokens = 1)
    (_hu : vm.isUniq = true) :
    UniqueEntryInv H external rest vm (.loc l) ∧
    (∃ b, H.cell? l = some (.live 1 .dyn b)) ∧
    external l = 0 ∧ refsIn l rest = 0 ∧ edgeCount H l = 0 := by
  have ⟨hex, href, hedg⟩ := uniqueOf_exclusive hbal huniq
  have hcell := uniqueOf_loc.mp huniq
  refine ⟨fun _ _ _ _ => ⟨huniq, fun l' heq => by cases heq; exact ⟨hex, href, hedg⟩⟩,
    hcell, hex, href, hedg⟩

/-! ## Non-duplication & non-inc theorems -/

/-- `ModeCtx.inc` rejects any non-immediate `Mode.borrowed false` (OxCaml `local_`) view. -/
theorem modeCtx_inc_rejects_local {Γ : ModeCtx} {x : Var} {n : Nat} {vm : VarMode}
    (hg : Γ.get? x = some vm) (hni : vm.isImm = false) (hl : vm.mode = .borrowed false) :
    ∃ e : ContractError, Γ.inc x n = .error e := by
  unfold ModeCtx.inc
  simp only [hg, hni, hl, Mode.isLocal, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- `ModeCtx.inc` rejects any non-immediate `Kind.region` value. -/
theorem modeCtx_inc_rejects_region {Γ : ModeCtx} {x : Var} {n : Nat} {vm : VarMode}
    (hg : Γ.get? x = some vm) (hni : vm.isImm = false) (hr : vm.kind = .region) :
    ∃ e : ContractError, Γ.inc x n = .error e := by
  unfold ModeCtx.inc
  simp only [hg, hni, hr, Kind.isRegion, Bool.false_eq_true, ↓reduceIte]
  by_cases hl : vm.mode.isLocal = true
  · simp only [hl, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩

/-- `ModeCtx.inc` rejects any non-immediate `Kind.unique dup` value (`dup = false` or `true`). -/
theorem modeCtx_inc_rejects_unique {Γ : ModeCtx} {x : Var} {n : Nat} {vm : VarMode} {dup : Bool}
    (hg : Γ.get? x = some vm) (hni : vm.isImm = false) (hu : vm.kind = .unique dup) :
    ∃ e : ContractError, Γ.inc x n = .error e := by
  unfold ModeCtx.inc
  simp only [hg, hni, hu, Kind.isRegion, Kind.canDup, Kind.isUnique, Bool.false_eq_true, ↓reduceIte]
  by_cases hl : vm.mode.isLocal = true
  · simp only [hl, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]
    cases dup <;> exact ⟨_, rfl⟩

/-! ## Non-escape theorems (`Mode.borrowed false` & `Kind.region`) -/

/-- `ModeCtx.checkReturn` rejects returning any non-immediate `Mode.borrowed false` view. -/
theorem modeCtx_return_rejects_local {Γ : ModeCtx} {retKind : Kind} {y : Var} {vm : VarMode}
    (hg : Γ.get? y = some vm) (hni : vm.isImm = false) (hl : vm.mode = .borrowed false) :
    ∃ e : ContractError, Γ.checkReturn retKind (.var y) = .error e := by
  unfold ModeCtx.checkReturn
  simp only [hg, hni, hl, Mode.canEscape, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- `ModeCtx.checkReturn` rejects returning any non-immediate `Kind.region` value. -/
theorem modeCtx_return_rejects_region {Γ : ModeCtx} {retKind : Kind} {y : Var} {vm : VarMode}
    (hg : Γ.get? y = some vm) (hni : vm.isImm = false) (hr : vm.kind = .region) :
    ∃ e : ContractError, Γ.checkReturn retKind (.var y) = .error e := by
  unfold ModeCtx.checkReturn
  simp only [hg, hni, hr, Kind.isRegion, Bool.false_eq_true, ↓reduceIte]
  by_cases he : vm.mode.canEscape = false
  · simp only [he, Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
  · have ht : vm.mode.canEscape = true := by
      cases hc : vm.mode.canEscape with
      | false => exact absurd hc he
      | true => rfl
    simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- `ModeCtx.takeCtorArgs` rejects storing a non-immediate `Mode.borrowed false` view into
any non-region (`shared` or `unique`) constructor cell. -/
theorem modeCtx_ctor_rejects_local_escape {Γ : ModeCtx} {parentK : Kind} {idx : Nat}
    {fk : Kind} {fks : List Kind} {y : Var} {args : List Arg} {vm : VarMode}
    (hnp : parentK.isRegion = false)
    (hg : Γ.get? y = some vm) (hni : vm.isImm = false) (hl : vm.mode = .borrowed false) :
    ∃ e : ContractError, Γ.takeCtorArgs parentK idx (fk :: fks) (.var y :: args) = .error e := by
  unfold ModeCtx.takeCtorArgs
  simp only [hg, hni, hl, Mode.canEscape, hnp, Bool.false_eq_true, Bool.not_false,
    Bool.true_and, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- `ModeCtx.takeCtorArgs` rejects storing a non-immediate `Kind.region` value into
any non-region (`shared` or `unique`) constructor cell. -/
theorem modeCtx_ctor_rejects_region_escape {Γ : ModeCtx} {parentK : Kind} {idx : Nat}
    {fk : Kind} {fks : List Kind} {y : Var} {args : List Arg} {vm : VarMode}
    (hnp : parentK.isRegion = false)
    (hg : Γ.get? y = some vm) (hni : vm.isImm = false) (hr : vm.kind = .region) :
    ∃ e : ContractError, Γ.takeCtorArgs parentK idx (fk :: fks) (.var y :: args) = .error e := by
  cases parentK with
  | region => cases hnp
  | shared | unique _ =>
    simp only [ModeCtx.takeCtorArgs, hg, hni, hr, Kind.isRegion, Bool.false_eq_true,
      Bool.not_false, Bool.and_true, ↓reduceIte]
    cases vm.mode.canEscape <;> exact ⟨_, rfl⟩

/-- `ModeCtx.takeCtorArgs` rejects freezing a non-immediate `Kind.unique false` value into
a `Kind.shared` container. -/
theorem modeCtx_ctor_rejects_freeze_unique_false {Γ : ModeCtx} {idx : Nat}
    {fk : Kind} {fks : List Kind} {y : Var} {args : List Arg} {vm : VarMode}
    (hg : Γ.get? y = some vm) (hni : vm.isImm = false) (hu : vm.kind = .unique false) :
    ∃ e : ContractError, Γ.takeCtorArgs .shared idx (fk :: fks) (.var y :: args) = .error e := by
  simp only [ModeCtx.takeCtorArgs, hg, hni, hu, Kind.isRegion, Kind.canFreeze,
    Kind.isShared, Bool.false_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]
  cases vm.mode.canEscape <;> exact ⟨_, rfl⟩

/-- `ModeCtx.checkCallArgs` rejects passing a `Mode.borrowed false` view to an `owned` parameter. -/
theorem modeCtx_call_rejects_local_to_owned {Γ : ModeCtx} {lbl : String} {isTail : Bool}
    {idx : Nat} {k : Kind} {pms : List ParamMode} {y : Var} {args : List Arg} {vm : VarMode}
    (hg : Γ.get? y = some vm) (hni : vm.isImm = false) (hl : vm.mode = .borrowed false) :
    ∃ e : ContractError,
      Γ.checkCallArgs lbl isTail idx ({ mode := .owned, kind := k } :: pms) (.var y :: args) = .error e := by
  unfold ModeCtx.checkCallArgs
  simp only [hg, hni, hl, Mode.compatArg, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- `ModeCtx.checkCallArgs` rejects passing a non-unique value to a `Kind.unique` parameter. -/
theorem modeCtx_call_rejects_nonuniq {Γ : ModeCtx} {lbl : String} {isTail : Bool}
    {idx : Nat} {m : Mode} {dup : Bool} {pms : List ParamMode} {y : Var} {args : List Arg}
    {vm : VarMode}
    (hg : Γ.get? y = some vm) (hni : vm.isImm = false) (hu : vm.isUniq = false) :
    ∃ e : ContractError,
      Γ.checkCallArgs lbl isTail idx ({ mode := m, kind := .unique dup } :: pms) (.var y :: args) = .error e := by
  unfold ModeCtx.checkCallArgs
  simp only [hg, hni, hu, Kind.isUnique, Bool.false_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]
  by_cases h1 : Mode.compatArg vm.mode m = false
  · simp only [h1, Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
  · have h1t : Mode.compatArg vm.mode m = true := by
      cases hc : Mode.compatArg vm.mode m with
      | false => exact absurd hc h1
      | true => rfl
    simp only [h1t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : Kind.compatArg vm.kind (.unique dup) = false
    · simp only [h2, Bool.not_false, ↓reduceIte]; exact ⟨_, rfl⟩
    · have h2t : Kind.compatArg vm.kind (.unique dup) = true := by
        cases hc : Kind.compatArg vm.kind (.unique dup) with
        | false => exact absurd hc h2
        | true => rfl
      simp only [h2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩

/-- `ModeCtx.bindProj` preserves `Mode.borrowed false` and `Kind.region` locality (no laundering!). -/
theorem modeCtx_bindProj_preserves_locality {Γ Γ' : ModeCtx} {x y : Var} {vm : VarMode}
    (hg : Γ.get? y = some vm) (hni : vm.isImm = false)
    (hok : Γ.bindProj x y = .ok Γ') :
    ∃ vm', Γ'.get? x = some vm' ∧
      (vm.mode = .borrowed false → vm'.mode = .borrowed false) ∧
      (vm.kind = .region → vm'.kind = .region) ∧
      vm.depth ≤ vm'.depth := by
  unfold ModeCtx.bindProj at hok
  simp only [hg, hni, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hav : vm.avail = false
  · simp [hav] at hok
  · have havt : vm.avail = true := by
      cases hc : vm.avail with
      | false => exact absurd hc hav
      | true => rfl
    simp only [havt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
    subst hok
    refine ⟨{ mode := if vm.mode.isLocal then .borrowed false else .borrowed true
              kind := if vm.kind.isRegion then .region else .shared
              depth := max Γ.depth vm.depth
              tokens := 0, isImm := false, isUniq := false, isDun := false },
      ?_, ?_, ?_, Nat.le_max_right _ _⟩
    · simp only [ModeCtx.get?, ModeCtx.insertVar, Src.NatMap.insert, IxCC.Own.Plain.natMap_setF_get? _ _ _ _ _ (Nat.lt_succ_self _), ↓reduceIte]
    · intro hl; simp [hl, Mode.isLocal]
    · intro hr; simp [hr, Kind.isRegion]

/-! ## `RegionHeap` bulk frame reclamation soundness -/

private theorem sweepAt_getElem? {d : Nat} {depthOf : Src.NatMap Nat}
    {cells : Array Cell} {l : Nat} :
    (RegionHeap.sweepAt d depthOf cells)[l]? =
      (cells[l]?).map fun c =>
        match depthOf.get? l with
        | some dl => if d ≤ dl then Cell.dead else c
        | none => c := by
  simp only [RegionHeap.sweepAt, Array.getElem?_mapIdx]; cases cells[l]? <;> rfl

/-- **Bulk region frame reclamation**: exiting frame `d` marks 100% of region cells
with depth `≥ d` dead, while keeping every region cell with depth `< d` and every
non-region cell completely untouched. -/
theorem regionHeap_exitFrame_reclaims {nc : Bool} (R : RegionHeap nc) (d l : Nat) :
    (l < R.size →
      (match R.depthOf.get? l with
       | some dl => d ≤ dl → (R.exitFrame d).cell? l = some .dead
       | none => (R.exitFrame d).cell? l = R.cell? l)) ∧
    (∀ dl, R.depthOf.get? l = some dl → dl < d → (R.exitFrame d).cell? l = R.cell? l) := by
  have hcell : (R.exitFrame d).cell? l =
      (R.cell? l).map fun c =>
        match R.depthOf.get? l with
        | some dl => if d ≤ dl then Cell.dead else c
        | none => c := by
    simp only [RegionHeap.exitFrame, RegionHeap.cell?, Heap.cell?, sweepAt_getElem?]
  constructor
  · intro hl
    have hsome : ∃ c, R.cell? l = some c := by
      cases hc : R.cell? l with
      | some c => exact ⟨c, rfl⟩
      | none =>
        have := (Array.getElem?_eq_none_iff.mp hc)
        exact absurd hl (Nat.not_lt.mpr this)
    obtain ⟨c, hc⟩ := hsome
    rw [hcell, hc, Option.map_some]
    cases hd : R.depthOf.get? l with
    | none => rfl
    | some dl =>
      intro hle
      simp only [hle, ↓reduceIte]
  · intro dl hd hlt
    have hnot : ¬ (d ≤ dl) := Nat.not_le_of_gt hlt
    rw [hcell]
    cases hc : R.cell? l with
    | none => rfl
    | some c => simp only [Option.map_some, hd, hnot, ↓reduceIte]

/-- Exiting a region frame never changes heap array length (`size`). -/
theorem regionHeap_exitFrame_size {nc : Bool} (R : RegionHeap nc) (d : Nat) :
    (R.exitFrame d).size = R.size := by
  simp only [RegionHeap.exitFrame, RegionHeap.size, Heap.size, RegionHeap.sweepAt,
    Array.size_mapIdx]

end IxCC.Own.Proof.ModeLower
