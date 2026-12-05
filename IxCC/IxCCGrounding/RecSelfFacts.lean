import IxCCGrounding.RecOrdFacts

/-!
# The decided facts of a `noParamsRec` recursor (`IxCCGrounding.RecSelfFacts`), IxMP lane R, class 1

Denotes-free, like `IxCCGrounding.RecOrdFacts`. A recursor of a recursive inductive without
parameters (`Tree.rec` of a parameterless binary tree, `Expr.rec` of a parameterless expression
type) fires by F2 exactly as at class `ordinary` (W-c) with no parameter: its rules' bodies call the
recursor at its own level variables (`RecBodiesSelf`), its rules do not compare parameters
(`RecOrdRules`). What it adds to `ordinary`'s facts:

* `RecCtorsNoLevels`: the rules' constructors are stored without level parameters, so the
  constructor image at the major domain's levels needs neither level agreement nor canonicity
  (`OrdLevels`' second part is `RecNoLevels`, whose statement this is);
* from `recClassB` itself (`recClassB_noParamsRec`): the inductive is not the pinned `Nat`, so the
  forced major is never a literal (F2 reads a literal only at the pinned `Nat`).

The `Ok` instances' level count (`OrdLevels`' first part) is the fundamental lemma's hypothesis
`FundHypsK.noParamsRec`, discharged at every root as `ordinary`'s is (`Ok` carries the declared
level count, `FaithWithK.lvls` equates it with the stored one).
-/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Term CId Program)

/-- At class `noParamsRec`: the table's kind is `ordinary`, the declaration has no parameter and no
index, its inductive is stored as never a proposition and is not the pinned `Nat`. -/
theorem recClassB_noParamsRec {p : Program} {env : KEnv} {κ : CId → KKey} {r : CId}
    (h : recClassB p env κ r = some .noParamsRec) :
    p.table.recKindOf r = some .ordinary ∧
      ∃ sf kk lvls nmot nmin ind rules ty,
        p.decl? r = some (.recr sf kk lvls 0 nmot nmin 0 ind rules ty) ∧
        neverPropB env (κ ind) = true ∧ some ind ≠ p.known.nat := by
  unfold recClassB at h
  split at h
  · cases h
  · split at h <;> cases h
  · rename_i sf kk lvls np nmot nmin ind rules ty hd hk
    split at h
    · rename_i hn
      split at h
      · cases h
      · split at h
        · rename_i hnp
          simp only [beq_iff_eq] at hnp
          subst hnp
          split at h
          · rename_i hs
            simp only [selfRecB, Bool.and_eq_true, decide_eq_true_eq] at hs
            exact ⟨hk, sf, kk, lvls, nmot, nmin, ind, rules, ty, hd, hn, hs.2⟩
          · cases h
        · cases h
    · cases h
  · cases h

/-- **The rules' constructors are stored without level parameters** (`RecNoLevels`' statement,
stated before the recursor facts so they can carry it). -/
def RecCtorsNoLevels (env : KEnv) (kr : KKey) : Prop :=
  ∃ (cvr : ConstantVal .anon) (mI rP : Nat) (rules : List (RecRule .anon)),
    env.find? kr = some (.recInfo cvr mI rP rules) ∧ ∀ rl ∈ rules,
      ∃ (cvC : ConstantVal .anon) (nP nF : Nat), env.find? rl.ctor = some (.ctorInfo cvC nP nF) ∧
        cvC.levelParams = []

/-- `RecCtorsNoLevels`, decided. -/
def recCtorsNoLevelsB (env : KEnv) (kr : KKey) : Bool :=
  match env.find? kr with
  | some (.recInfo _ _ _ rules) =>
    rules.all fun rl =>
      match env.find? rl.ctor with
      | some (.ctorInfo cvC _ _) => cvC.levelParams.isEmpty
      | _ => false
  | _ => false

theorem recCtorsNoLevels_of_check {env : KEnv} {kr : KKey} (h : recCtorsNoLevelsB env kr = true) :
    RecCtorsNoLevels env kr := by
  unfold recCtorsNoLevelsB at h
  split at h
  · rename_i cvr mI rP rules hf
    refine ⟨cvr, mI, rP, rules, hf, fun rl hrl => ?_⟩
    have h1 := List.all_eq_true.mp h rl hrl
    split at h1
    · rename_i cvC nP nF hc
      exact ⟨cvC, nP, nF, hc, by simpa [List.isEmpty_iff] using h1⟩
    · cases h1
  · cases h

end IxCC.Grounding
