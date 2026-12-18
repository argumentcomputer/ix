module

public import IxCK.Kernel.Inductives.Gate.MemberFree
public import IxCK.Kernel.Verify.Inductives.NfMemberFree

public section

/-!
# The member-freeness verdict, read

`Gate.memberFree names es = .ok` says no term of `es` names a member of `names`,
annotations included: each has `Expr.occDeep names e = false`, and so no member
occurrence at all (`Expr.nestOcc names 0 0 e = false`).
-/

namespace Ix.Kernel.Inductives.Gate

theorem memKey_eq_contains (names : List (Key md)) (n : Key md) :
    memKey names n = names.contains n := by
  induction names with
  | nil => rfl
  | cons m ms ih =>
    simp only [memKey, ih, List.contains_cons]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hnm : n ≠ m := fun h => hmn h.symm
      rw [beq_false_of_ne hmn, beq_false_of_ne hnm]

/-- The gate's scan is `Expr.occDeep`. -/
theorem occDeep_eq (names : List (Key md)) :
    ∀ e : Expr md, occDeep names e = Ix.Kernel.Expr.occDeep names e
  | .bvar _ | .sort _ | .lit _ => rfl
  | .const n _ => by simp [occDeep, Ix.Kernel.Expr.occDeep, memKey_eq_contains]
  | .fvar _ ty => by simp [occDeep, Ix.Kernel.Expr.occDeep, occDeep_eq names ty]
  | .app f a => by
    simp [occDeep, Ix.Kernel.Expr.occDeep, occDeep_eq names f, occDeep_eq names a]
  | .lam t b _ => by
    simp [occDeep, Ix.Kernel.Expr.occDeep, occDeep_eq names t, occDeep_eq names b]
  | .forallE t b _ => by
    simp [occDeep, Ix.Kernel.Expr.occDeep, occDeep_eq names t, occDeep_eq names b]
  | .letE t v b _ => by
    simp [occDeep, Ix.Kernel.Expr.occDeep, occDeep_eq names t,
      occDeep_eq names v, occDeep_eq names b]
  | .proj _ _ e => by simp [occDeep, Ix.Kernel.Expr.occDeep, occDeep_eq names e]

/-- **An accepted member-freeness scan**: no scanned term names a member,
annotations included. -/
theorem memberFree_occDeep {names : List (Key md)} :
    ∀ {es : List (Expr md)}, memberFree names es = .ok →
      ∀ e ∈ es, Ix.Kernel.Expr.occDeep names e = false
  | [], _, _, he => nomatch he
  | x :: xs, h, e, he => by
    simp only [memberFree] at h
    split at h
    · exact nomatch h
    · rename_i hx
      rcases List.mem_cons.mp he with rfl | he
      · rw [← occDeep_eq]; simpa using hx
      · exact memberFree_occDeep h e he

/-- **An accepted member-freeness scan**: no scanned term has a member occurrence. -/
theorem memberFree_nestOcc {names : List (Key md)} {es : List (Expr md)}
    (h : memberFree names es = .ok) {e : Expr md} (he : e ∈ es) :
    e.nestOcc names 0 0 = false :=
  Ix.Kernel.Expr.nestOcc_zero_of_occDeep e (memberFree_occDeep h e he)

end Ix.Kernel.Inductives.Gate
