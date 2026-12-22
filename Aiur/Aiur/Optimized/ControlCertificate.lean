import Aiur.Optimized.ScopedSemantics
import Aiur.Optimized.BranchFacts
import Aiur.Optimized.EquationIndex
import Mathlib.Algebra.BigOperators.Fin

namespace Aiur.Optimized.Control

variable {F : Type} [Field F] [DecidableEq F]

/-- A polynomial is zero either by simplification or by an actual global
equation. The choice metadata by itself imposes no semantic restrictions. -/
def ZeroEquation (chip : ScopedChip F) (polynomial : Polynomial F) : Prop :=
  Polynomial.Identical polynomial (.const 0) ∨
  ∃ equation ∈ chip.equations.toList, equation.scope = 0 ∧
    Polynomial.Identical equation.polynomial polynomial

instance (chip : ScopedChip F) (polynomial : Polynomial F) : Decidable (ZeroEquation chip polynomial) := by
  unfold ZeroEquation
  infer_instance

def Choice.total (chip : ScopedChip F) (choice : Aiur.Optimized.Choice) : Polynomial F :=
  choice.children.foldl (fun sum child => .add sum (chip.activation child)) (.const 0)

def Choice.prefixTotal (chip : ScopedChip F) (choice : Aiur.Optimized.Choice) (arm : Nat) :
    Polynomial F :=
  (choice.children.take arm).foldl (fun sum child => .add sum (chip.activation child)) (.const 0)

def Choice.Checked (chip : ScopedChip F) (choice : Aiur.Optimized.Choice) : Prop :=
  ZeroEquation chip (.sub (Choice.total chip choice) (chip.activation choice.parent)) ∧
  ((∀ i : Fin choice.children.length,
      ZeroEquation chip (.mul (chip.activation choice.children[i])
        (.sub (chip.activation choice.children[i]) (.const 1))) ∧
      (i.val = 0 ∨ ZeroEquation chip (.mul (chip.activation choice.children[i])
        (Choice.prefixTotal chip choice i.val)))) ∨
   (∀ i j : Fin choice.children.length, j < i →
      ZeroEquation chip (.mul (chip.activation choice.children[i]) (chip.activation choice.children[j]))))

instance (chip : ScopedChip F) (choice : Aiur.Optimized.Choice) : Decidable (Choice.Checked chip choice) := by
  unfold Choice.Checked
  infer_instance

def ParentChecked (chip : ScopedChip F) (id : ScopeId) : Prop :=
  match chip.scopes[id]? with
  | none => False
  | some scope =>
    match scope.path.getLast? with
    | none => True
    | some (choiceId, arm) =>
      match chip.choices[choiceId]? with
      | none => False
      | some choice =>
        match chip.scopes[choice.parent]? with
        | none => False
        | some parent => choice.children[arm]? = some id ∧ choice.parent < id ∧
            scope.path = parent.path ++ [(choiceId, arm)]

instance (chip : ScopedChip F) (id : ScopeId) : Decidable (ParentChecked chip id) := by
  unfold ParentChecked
  split <;> (try infer_instance)
  split <;> (try infer_instance)
  split <;> (try infer_instance)
  split <;> infer_instance

def Certificate (chip : ScopedChip F) : Prop :=
  Polynomial.Identical (chip.activation 0) (.const 1) ∧
  (∀ choice ∈ chip.choices.toList, Choice.Checked chip choice) ∧
  ∀ id ∈ List.range chip.scopes.size, ParentChecked chip id

open EquationIndex (expressionKey)

def globalNormalForms (chip : ScopedChip F) : List (Polynomial F) :=
  (chip.equations.toList.filter (fun eq => eq.scope == 0)).map
    (fun eq => eq.polynomial.normalForm)

theorem zeroEquation_iff_indexed (chip : ScopedChip F) (polynomial : Polynomial F) :
    ZeroEquation chip polynomial ↔
      polynomial.normalForm = (.const 0 : Polynomial F) ∨
      polynomial.normalForm ∈
        (Index.build expressionKey (globalNormalForms chip)).getD
          (expressionKey polynomial.normalForm) [] := by
  rw [Index.mem_build]
  simp only [ZeroEquation, Polynomial.Identical, globalNormalForms,
    Polynomial.normalForm, Polynomial.simplify, List.mem_map, List.mem_filter, beq_iff_eq]
  aesop

set_option synthInstance.maxSize 4096 in
/-- Normalize the actual global equations once, then use indexed membership
to check coverage and exclusion. The proposition being decided is unchanged. -/
instance (chip : ScopedChip F) : Decidable (Certificate chip) := by
  letI : BEq (Polynomial F) := instBEqOfDecidableEq
  let index := Index.build expressionKey (globalNormalForms chip)
  letI (polynomial : Polynomial F) : Decidable (ZeroEquation chip polynomial) :=
    decidable_of_iff
      (polynomial.normalForm = (.const 0 : Polynomial F) ∨
        polynomial.normalForm ∈ index.getD (expressionKey polynomial.normalForm) [])
      (zeroEquation_iff_indexed chip polynomial).symm
  unfold Certificate Choice.Checked
  infer_instance

def ActivePath (chip : ScopedChip F) (assignment : Witness → F) (path : Path) : Prop :=
  ∀ tag ∈ path, ∃ choice, chip.choices[tag.1]? = some choice ∧
    ∃ child, choice.children[tag.2]? = some child ∧ (chip.activation child).denote assignment ≠ 0

namespace Certificate

variable {chip : ScopedChip F} {rom : WireROM F} {assignment : Witness → F}

theorem zero (checked : Certificate chip) (valid : chip.ValidAssignment rom assignment)
    {polynomial : Polynomial F} (equation : ZeroEquation chip polynomial) : polynomial.denote assignment = 0 := by
  rcases equation with zero | ⟨equation, member, scope, same⟩
  · exact zero.denote assignment
  · have satisfied := valid.1 equation member
    rw [scope, checked.1.denote, same.denote] at satisfied
    simpa only [Scalar.Circuit.ArithExpr.denote, one_mul] using satisfied

private theorem prefixTotal_denote (choice : Aiur.Optimized.Choice) :
    ∀ (arm : Nat) (hle : arm ≤ choice.children.length),
      (Choice.prefixTotal chip choice arm).denote assignment =
        ∑ i : Fin arm, (chip.activation (choice.children[i.val]'(lt_of_lt_of_le i.isLt hle))).denote assignment
  | 0, _ => by simp [Choice.prefixTotal, Circuit.ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]
  | arm + 1, hle => by
    have hlt : arm < choice.children.length := hle
    have htake : choice.children.take (arm + 1) = choice.children.take arm ++ [choice.children[arm]] :=
      List.take_succ_eq_append_getElem hlt
    unfold Choice.prefixTotal
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Choice.prefixTotal chip choice arm).denote assignment +
      (chip.activation choice.children[arm]).denote assignment = _
    rw [prefixTotal_denote choice arm (Nat.le_of_lt hlt)]
    symm
    simpa using Fin.sum_univ_castSucc
      (fun i : Fin (arm + 1) =>
        (chip.activation (choice.children[i.val]'(lt_of_lt_of_le i.isLt hle))).denote assignment)

theorem exclusive (checked : Certificate chip) (valid : chip.ValidAssignment rom assignment)
    {choice : Aiur.Optimized.Choice} (member : choice ∈ chip.choices.toList)
    (i j : Fin choice.children.length) (different : i ≠ j) :
    (chip.activation choice.children[i]).denote assignment *
      (chip.activation choice.children[j]).denote assignment = 0 := by
  rcases (checked.2.1 choice member).2 with hpref | hpair
  · have hbool (k : Nat) (hk : k < choice.children.length) :
        (chip.activation choice.children[k]).denote assignment = 0 ∨
        (chip.activation choice.children[k]).denote assignment = 1 := by
      have hz := checked.zero valid (hpref ⟨k, hk⟩).1
      change (chip.activation choice.children[k]).denote assignment *
        ((chip.activation choice.children[k]).denote assignment - 1) = 0 at hz
      rcases mul_eq_zero.mp hz with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hprod (k : Nat) (hk : k < choice.children.length) :
        (chip.activation choice.children[k]).denote assignment *
          ∑ m : Fin k, (chip.activation (choice.children[m.val]'(lt_trans m.isLt hk))).denote assignment = 0 := by
      rcases (hpref ⟨k, hk⟩).2 with hk0 | hpeq
      · subst hk0; simp
      · have hz := checked.zero valid hpeq
        change (chip.activation choice.children[k]).denote assignment *
          (Choice.prefixTotal chip choice k).denote assignment = 0 at hz
        rwa [prefixTotal_denote choice k (Nat.le_of_lt hk)] at hz
    have hind : ∀ n (hle : n ≤ choice.children.length),
        (∑ m : Fin n, (chip.activation (choice.children[m.val]'(lt_of_lt_of_le m.isLt hle))).denote assignment = 0 ∨
         ∑ m : Fin n, (chip.activation (choice.children[m.val]'(lt_of_lt_of_le m.isLt hle))).denote assignment = 1) ∧
        (∀ a b : Fin n, a ≠ b →
          (chip.activation (choice.children[a.val]'(lt_of_lt_of_le a.isLt hle))).denote assignment *
          (chip.activation (choice.children[b.val]'(lt_of_lt_of_le b.isLt hle))).denote assignment = 0) ∧
        (∑ m : Fin n, (chip.activation (choice.children[m.val]'(lt_of_lt_of_le m.isLt hle))).denote assignment = 0 →
          ∀ m : Fin n, (chip.activation (choice.children[m.val]'(lt_of_lt_of_le m.isLt hle))).denote assignment = 0) := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨Or.inl (by simp), fun a => a.elim0, fun _ m => m.elim0⟩
      | succ n ih =>
        intro hle
        obtain ⟨hsumN, hexclN, hzeroN⟩ := ih (Nat.le_of_succ_le hle)
        have hnLt : n < choice.children.length := hle
        have hbn := hbool n hnLt
        have hpn := hprod n hnLt
        have hsumSucc :
            ∑ m : Fin (n + 1), (chip.activation (choice.children[m.val]'(lt_of_lt_of_le m.isLt hle))).denote assignment =
            (∑ m : Fin n, (chip.activation (choice.children[m.val]'(lt_trans m.isLt hnLt))).denote assignment) +
              (chip.activation choice.children[n]).denote assignment := by
          simpa using Fin.sum_univ_castSucc
            (fun m : Fin (n + 1) =>
              (chip.activation (choice.children[m.val]'(lt_of_lt_of_le m.isLt hle))).denote assignment)
        rcases hbn with hn0 | hn1
        · refine ⟨?_, ?_, ?_⟩
          · rw [hsumSucc, hn0, add_zero]; exact hsumN
          · intro a b hne
            by_cases ha : a.val < n
            · by_cases hb : b.val < n
              · exact hexclN ⟨a.val, ha⟩ ⟨b.val, hb⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
              · have hbEq : b.val = n := by omega
                have hget : choice.children[b.val]'(lt_of_lt_of_le b.isLt hle) = choice.children[n]'hnLt := by
                  simp [hbEq]
                rw [hget, hn0, mul_zero]
            · have haEq : a.val = n := by omega
              have hget : choice.children[a.val]'(lt_of_lt_of_le a.isLt hle) = choice.children[n]'hnLt := by
                simp [haEq]
              rw [hget, hn0, zero_mul]
          · intro htot m
            rw [hsumSucc, hn0, add_zero] at htot
            by_cases hm : m.val < n
            · exact hzeroN htot ⟨m.val, hm⟩
            · have hmEq : m.val = n := by omega
              have hget : choice.children[m.val]'(lt_of_lt_of_le m.isLt hle) = choice.children[n]'hnLt := by
                simp [hmEq]
              rw [hget, hn0]
        · have hprevZero :
              ∑ m : Fin n, (chip.activation (choice.children[m.val]'(lt_trans m.isLt hnLt))).denote assignment = 0 := by
            simpa [hn1] using hpn
          have hallPrev := hzeroN hprevZero
          refine ⟨Or.inr (by rw [hsumSucc, hprevZero, zero_add, hn1]), ?_, ?_⟩
          · intro a b hne
            by_cases ha : a.val < n
            · rw [hallPrev ⟨a.val, ha⟩, zero_mul]
            · have hb : b.val < n := by
                have hneV : a.val ≠ b.val := fun h => hne (Fin.ext h)
                omega
              rw [hallPrev ⟨b.val, hb⟩, mul_zero]
          · intro htot
            rw [hsumSucc, hprevZero, zero_add, hn1] at htot
            exact False.elim (one_ne_zero htot)
    exact (hind choice.children.length (le_refl _)).2.1 i j different
  · rcases lt_or_gt_of_ne different with less | greater
    · simpa only [Scalar.Circuit.ArithExpr.denote, mul_comm] using
        checked.zero valid (hpair j i less)
    · exact checked.zero valid (hpair i j greater)

private theorem total_denote (choice : Aiur.Optimized.Choice) :
    (Choice.total chip choice).denote assignment =
      ∑ i : Fin choice.children.length, (chip.activation choice.children[i]).denote assignment := by
  have fold (children : List ScopeId) (start : Polynomial F) :
      (children.foldl (fun sum child => Polynomial.add sum (chip.activation child)) start).denote assignment =
        start.denote assignment + (children.map (fun child => (chip.activation child).denote assignment)).sum := by
    induction children generalizing start with
    | nil => simp
    | cons child children ih => simp [ih, Scalar.Circuit.ArithExpr.denote, add_assoc]
  unfold Choice.total
  change Scalar.Circuit.ArithExpr.denote assignment _ = _
  rw [fold]
  simp only [Scalar.Circuit.ArithExpr.denote, zero_add]
  rw [← List.ofFn_getElem_eq_map]
  exact Fin.sum_ofFn _

theorem parent_active (checked : Certificate chip) (valid : chip.ValidAssignment rom assignment)
    {choice : Aiur.Optimized.Choice} (member : choice ∈ chip.choices.toList)
    (i : Fin choice.children.length) (active : (chip.activation choice.children[i]).denote assignment ≠ 0) :
    (chip.activation choice.parent).denote assignment ≠ 0 := by
  have coverage := checked.zero valid (checked.2.1 choice member).1
  change (Choice.total chip choice).denote assignment - (chip.activation choice.parent).denote assignment = 0 at coverage
  have sum := sub_eq_zero.mp coverage
  rw [total_denote] at sum
  rw [← sum, exclusive_sum _ (checked.exclusive valid member) active]
  exact active

/-- Active descendants force every branch on their recorded path to be active.
This follows from checked coverage/exclusion equations, not from path labels. -/
theorem activePath (checked : Certificate chip) (valid : chip.ValidAssignment rom assignment)
    {id : ScopeId} {scope : Scope F} (found : chip.scopes[id]? = some scope)
    (active : (chip.activation id).denote assignment ≠ 0) : ActivePath chip assignment scope.path := by
  have prove (id : ScopeId) : ∀ scope, chip.scopes[id]? = some scope →
      (chip.activation id).denote assignment ≠ 0 → ActivePath chip assignment scope.path := by
    induction id using Nat.strong_induction_on with
    | ind id ih =>
      intro scope found active
      have step := checked.2.2 id (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1)
      unfold ParentChecked at step
      simp only [found] at step
      cases last : scope.path.getLast? with
      | none => simp [ActivePath, List.getLast?_eq_none_iff.mp last]
      | some tag =>
        simp only [last] at step
        cases choiceFound : chip.choices[tag.1]? with
        | none => simp [choiceFound] at step
        | some choice =>
          simp only [choiceFound] at step
          cases parentFound : chip.scopes[choice.parent]? with
          | none => simp [parentFound] at step
          | some parent =>
            simp only [parentFound] at step
            obtain ⟨child, earlier, path⟩ := step
            obtain ⟨bounded, childEq⟩ := List.getElem?_eq_some_iff.mp child
            have parentActive := checked.parent_active valid
              (by simpa using Array.mem_of_getElem? choiceFound) ⟨tag.2, bounded⟩ (by simpa [childEq] using active)
            have ancestor := ih choice.parent earlier parent parentFound parentActive
            intro item member
            rw [path] at member
            rcases List.mem_append.mp member with previous | lastItem
            · exact ancestor item previous
            · have same := List.mem_singleton.mp lastItem
              subst item
              exact ⟨choice, choiceFound, id, child, active⟩
  exact prove id scope found active

theorem paths_exclusive (checked : Certificate chip) (valid : chip.ValidAssignment rom assignment)
    {left right : Path} (different : left.exclusive right = true)
    (leftActive : ActivePath chip assignment left) (rightActive : ActivePath chip assignment right) : False := by
  obtain ⟨⟨choiceId, arm⟩, leftMem, rest⟩ := List.any_eq_true.mp different
  obtain ⟨⟨other, branch⟩, rightMem, condition⟩ := List.any_eq_true.mp rest
  obtain ⟨same, distinct⟩ := Bool.and_eq_true_iff.mp condition
  have same : choiceId = other := beq_iff_eq.mp same
  have distinct : arm ≠ branch := by simpa using distinct
  subst other
  obtain ⟨choice, found, a, aFound, aActive⟩ := leftActive _ leftMem
  obtain ⟨otherChoice, otherFound, b, bFound, bActive⟩ := rightActive _ rightMem
  have equal : choice = otherChoice := Option.some.inj (found.symm.trans otherFound)
  subst otherChoice
  obtain ⟨aBound, aEq⟩ := List.getElem?_eq_some_iff.mp aFound
  obtain ⟨bBound, bEq⟩ := List.getElem?_eq_some_iff.mp bFound
  have zero := checked.exclusive valid (by simpa using Array.mem_of_getElem? found)
    ⟨arm, aBound⟩ ⟨branch, bBound⟩ (by simpa using distinct)
  simp only [Fin.getElem_fin, aEq, bEq] at zero
  exact (mul_ne_zero aActive bActive) zero

end Certificate
/-- A scope `owner` is guaranteed active whenever `current` is active if `owner`
is root `0`, equals `current`, or is recorded on `current`'s choice path. -/
def available (chip : ScopedChip F) (owner current : ScopeId) : Bool :=
  owner == 0 || owner == current ||
    match chip.scopes[current]? with
    | none => false
    | some scope => scope.path.any fun tag =>
        ((chip.choices[tag.1]?).bind fun choice => choice.children[tag.2]?) == some owner

/-- True when an auxiliary declared in `owner` is both guaranteed active whenever
`current` is active (`available`) and path-owned by `current` (`isPrefixOf`). -/
def ownerAllowed (chip : ScopedChip F) (owner current : ScopeId) : Bool :=
  owner == current ||
    (available chip owner current &&
      match chip.scopes[owner]?, chip.scopes[current]? with
      | some o, some c => o.path.isPrefixOf c.path
      | _, _ => false)

theorem ownerAllowed_available {chip : ScopedChip F} {owner current : ScopeId}
    (h : ownerAllowed chip owner current = true) : available chip owner current = true := by
  unfold ownerAllowed at h
  rcases Bool.or_eq_true_iff.mp h with heq | hrest
  · simp [available, heq]
  · exact (Bool.and_eq_true_iff.mp hrest).1

theorem Certificate.available_active {chip : ScopedChip F} (checked : Certificate chip)
    {rom : WireROM F} {assignment : Witness → F} (valid : chip.ValidAssignment rom assignment)
    {owner current : ScopeId} (found : available chip owner current = true)
    (active : (chip.activation current).denote assignment ≠ 0) :
    (chip.activation owner).denote assignment ≠ 0 := by
  simp only [available, Bool.or_eq_true, beq_iff_eq] at found
  rcases found with (root | same) | inherited
  · subst owner
    rw [checked.1.denote]
    exact one_ne_zero
  · simpa [same] using active
  · cases scopeFound : chip.scopes[current]? with
    | none => simp [scopeFound] at inherited
    | some scope =>
        simp only [scopeFound] at inherited
        obtain ⟨tag, member, selected⟩ := List.any_eq_true.mp inherited
        have selected := beq_iff_eq.mp selected
        obtain ⟨choice, choiceFound, child, childFound, childActive⟩ :=
          checked.activePath valid scopeFound active tag member
        simp only [choiceFound, Option.bind_some, childFound, Option.some.injEq] at selected
        simpa [selected] using childActive

def certify (chip : ScopedChip F) : Option (PLift (Certificate chip)) :=
  if h : Certificate chip then some ⟨h⟩ else none

end Aiur.Optimized.Control
