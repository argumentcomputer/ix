import IxCCGrounding.ArrayFire

/-!
# Theorem-free array entries never fire in the grounding (`IxCCGrounding.ArrayTheoremFree`)

The answer, on this branch, to the array-entry review (`ix-consolidate/notes/array-entry-review.md`,
"Smallest changes", items 3 and 4). A table entry `.array op f` whose theorem is the constant itself
(`thm == f`, the form `Table.Array.checkArrayPrim` admits for the nine pinned Lean constants, whose
meaning is the source evaluator's hand-written rule F6a and nothing else) is refused by the array
family's check `arrayB`: its per-entry test is `arrayStmtOkB … (κ c) (κ thm) op || arrayMkOkB …`, and

* `arrayStmtOk` (the stored-equation reading) always names a stored **theorem** (`arrayStmtOk_thm`),
  and is never satisfied by one key standing for both the operation and its theorem
  (`arrayStmtOk_self`, every operation): one stored type cannot be both the operation's type and its
  equation's;
* `ArrayMkOk` admits `Array.mk` alone, and only as the `Array` structure's constructor key, whose
  meaning is the constructor's own reading (`arrayFires_of_facts`, case `mk`), not a hand-written rule.

So on the array route every admitted operation other than `Array.mk` means what a stored equation
theorem of the program's own closure says, which the kernel checked. -/

namespace IxCC.Grounding

open Ix.Kernel

/-- **An admitted array entry other than `Array.mk` names a stored theorem.** -/
theorem arrayStmtOk_thm {env : KEnv} {ak : ArrayKeys} {lo : ListOpsKeys} {kc kThm : KKey}
    {op : IxCC.Src.ArrayOp} (h : arrayStmtOk env ak lo kc kThm op) :
    ∃ cvT pf, env.find? kThm = some (.thmInfo cvT pf) := by
  obtain ⟨_, _, cvT, pf, _, _, _, _, hT, _⟩ := h
  exact ⟨cvT, pf, hT⟩

set_option linter.unusedSimpArgs false in
/-- **The theorem-free form is refused at every operation**: no key is both an array operation and
its own equation theorem. -/
theorem arrayStmtOk_self {env : KEnv} {ak : ArrayKeys} {lo : ListOpsKeys} {kc : KKey}
    {op : IxCC.Src.ArrayOp} : ¬ arrayStmtOk env ak lo kc kc op := by
  rintro ⟨ci, pC, cvT, pf, pT, hf, _, hty, hT, _, hst⟩
  rw [hf] at hT
  cases hT
  cases op <;> simp only [arrayOpTyOk] at hty <;> simp only at hst
  all_goals first
    | exact hty
    | exact hst
    | (obtain ⟨m1, m2, h1⟩ := hty
       obtain ⟨m1', m2', h2⟩ := hst
       simp only [ConstantInfo.toConstantVal] at h1
       rw [h1] at h2
       simp [arrayAppK, eqE, natK, listAppK, toListAppK, listNilAppK, Expr.mkAppN] at h2)
    | (obtain ⟨m1, m2, m3, h1⟩ := hty
       obtain ⟨m1', m2', m3', h2⟩ := hst
       simp only [ConstantInfo.toConstantVal] at h1
       rw [h1] at h2
       simp [arrayAppK, eqE, natK, listAppK, toListAppK, listNilAppK, Expr.mkAppN] at h2)
    | (obtain ⟨m1, m2, m3, m4, h1⟩ := hty
       obtain ⟨m1', m2', m3', m4', h2⟩ := hst
       simp only [ConstantInfo.toConstantVal] at h1
       rw [h1] at h2
       simp [arrayAppK, eqE, natK, listAppK, toListAppK, listNilAppK, Expr.mkAppN] at h2)
    | (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hty', h2⟩ := hst
       simp only [ConstantInfo.toConstantVal] at hty'
       rw [hty'] at h2
       simp [arrayAppK, eqE, natK, listAppK, toListAppK, listNilAppK, Expr.mkAppN] at h2)
    | (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hty', h2⟩ := hst
       simp only [ConstantInfo.toConstantVal] at hty'
       rw [hty'] at h2
       simp [arrayAppK, eqE, natK, listAppK, toListAppK, listNilAppK, Expr.mkAppN] at h2)

/-- **`arrayB`'s per-entry test refuses a theorem-free entry other than `Array.mk`.** -/
theorem arrayEntryB_theoremFree {env : KEnv} {ak : ArrayKeys} {lo : ListOpsKeys} {kc : KKey}
    {op : IxCC.Src.ArrayOp} (hop : op ≠ .mk) :
    (arrayStmtOkB env ak lo kc kc op || arrayMkOkB ak kc op) = false := by
  cases hs : arrayStmtOkB env ak lo kc kc op
  · cases hm : arrayMkOkB ak kc op
    · rfl
    · exact absurd (arrayMkOk_of_check hm).1 hop
  · exact absurd (arrayStmtOk_of_check hs) arrayStmtOk_self

end IxCC.Grounding

/-- info: 'IxCC.Grounding.arrayStmtOk_thm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayStmtOk_thm

/-- info: 'IxCC.Grounding.arrayStmtOk_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayStmtOk_self

/-- info: 'IxCC.Grounding.arrayEntryB_theoremFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.arrayEntryB_theoremFree
