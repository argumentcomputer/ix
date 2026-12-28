import IxCC.Ground.Check
import IxCC.Ground.StrictLetsL

/-!
# The strict `let` check (`IxCC.Ground.StrictCheck`)

The decision behind strict mode (`IxCC.Ground.StrictLets`): at a constant's run pair, every dead
`let` that may be relevant has an inert value (`deadInertB`), and every closure-capture `let` that
may be relevant has a λ domain with a witness (`witnessB`: the stored type of a stored level-free
constructor or definition, so a member exists in every environment). `strictLetsB` decides it on
the TermCorrS walk, `strictLetsLB` on Route M's (`TermCorrL`, through `letTyped` values).

No grounding route asks these checks: strict mode is off by default. `strictLets_of_check` and
`strictLetsL_of_check` give the conditions `runs_of_corrS` and `runs_of_corrLS` ask.
-/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Term CId Program)

section

variable (env : KEnv)

/-- The strict conditions on one run pair, on the TermCorrS walk. -/
def strictPairB (t : Term) (e : KExpr) : Bool :=
  (strictDeads t e).all deadInertB && (strictCloDoms t e).all (witnessB env)

/-- The strict conditions on one run pair, on Route M's walk: each relevant-possible dead `let`
is either inert (`deadInertB`, fast path avoiding `KTab.of env`) or accepted by `deadSiteOkB`
(type-, graded-, and head-regime-checked), and every closure-capture `let` has a witnessed λ
domain. -/
def strictPairLB (κ : CId → KKey) (lps : List Nat) (t : Term) (e : KExpr) : Bool :=
  let sites := strictDeadSitesL [] [] t e
  let deadsOk :=
    if sites.all fun ds => deadInertB ds.val then true
    else
      let tab := KTab.of env
      let strOk := strBasisPB env
      sites.all (deadSiteOkB tab strOk κ lps)
  deadsOk && (strictCloDomsL t e).all (witnessB env)

theorem strictPair_of_check {t : Term} {e : KExpr} (h : strictPairB env t e = true) :
    (∀ v ∈ strictDeads t e, deadInertB v = true) ∧
      ∀ A ∈ strictCloDoms t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A := by
  simp only [strictPairB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, fun A hA => witness_of_check (h.2 A hA)⟩

theorem strictPairL_of_check {κ : CId → KKey} {lps : List Nat} {t : Term} {e : KExpr}
    (h : strictPairLB env κ lps t e = true) :
    (∀ ds ∈ strictDeadSitesL [] [] t e,
      deadSiteOkB (KTab.of env) (strBasisPB env) κ lps ds = true) ∧
      ∀ A ∈ strictCloDomsL t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A := by
  simp only [strictPairLB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hd, hclo⟩ := h
  refine ⟨fun ds hds => ?_, fun A hA => witness_of_check (hclo A hA)⟩
  split at hd
  · rename_i hall
    have hi : deadInertB ds.val = true := hall ds hds
    simp [deadSiteOkB, hi]
  · exact List.all_eq_true.mp hd ds hds

end

section

variable (p : Program) (env : KEnv) (κ : CId → KKey)

/-- Level parameters stored for `c` in `env` (or `[]` when absent). -/
def lpsOfEnv (c : CId) : List Nat :=
  match env.find? (κ c) with
  | some ci => ci.toConstantVal.levelParams
  | none => []

/-- **The strict check at `c`**: its run pair (its value, or its equation body) meets the strict
conditions on the TermCorrS walk. -/
def strictLetsB (c : CId) : Bool :=
  match p.table.resolveOf c with
  | none =>
    match p.decl? c, env.find? (κ c) with
    | some (.defn .defn .safe _ _ v), some (.defnInfo _ val _) => strictPairB env v val
    | _, _ => true
  | some (.eqn thm body) =>
    match eqnData? env (κ c) (κ thm) with
    | some d => strictPairB env body d.body
    | none => true
  | _ => true

/-- **The strict check at `c`** on Route M's walk. -/
def strictLetsLB (c : CId) : Bool :=
  match p.table.resolveOf c with
  | none =>
    match p.decl? c, env.find? (κ c) with
    | some (.defn .defn .safe _ _ v), some (.defnInfo cv val _) =>
      strictPairLB env κ cv.levelParams v val
    | _, _ => true
  | some (.eqn thm body) =>
    match eqnData? env (κ c) (κ thm) with
    | some d => strictPairLB env κ (lpsOfEnv env κ c) body d.body
    | none => true
  | _ => true

variable {p env κ}

theorem strictLets_of_check {c : CId} {t : Term} {e : KExpr} (h : strictLetsB p env κ c = true)
    (hrp : RunPair p env κ c t e)
    (heqn : ∀ thm body, p.table.resolveOf c = some (.eqn thm body) →
      ∃ d, eqnData? env (κ c) (κ thm) = some d ∧ EqnShape env κ c thm d) :
    (∀ v ∈ strictDeads t e, deadInertB v = true) ∧
      ∀ A ∈ strictCloDoms t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A := by
  cases hrp with
  | value hr hd hf =>
    simp only [strictLetsB, hr, hd, hf] at h
    exact strictPair_of_check env h
  | eqn hr hsh =>
    obtain ⟨d, hd, hsh'⟩ := heqn _ _ hr
    simp only [strictLetsB, hr, hd] at h
    rw [eqnShape_body hsh hsh']
    exact strictPair_of_check env h

theorem strictLetsL_of_check {c : CId} {lps : List Nat} {t : Term} {e : KExpr}
    (h : strictLetsLB p env κ c = true) (hrp : RunPair p env κ c t e)
    (hlps : ∀ ci, env.find? (κ c) = some ci → ci.toConstantVal.levelParams = lps)
    (heqn : ∀ thm body, p.table.resolveOf c = some (.eqn thm body) →
      ∃ d, eqnData? env (κ c) (κ thm) = some d ∧ EqnShape env κ c thm d) :
    (∀ ds ∈ strictDeadSitesL [] [] t e,
      deadSiteOkB (KTab.of env) (strBasisPB env) κ lps ds = true) ∧
      ∀ A ∈ strictCloDomsL t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A := by
  cases hrp with
  | value hr hd hf =>
    simp only [strictLetsLB, hr, hd, hf] at h
    have hlp : (ConstantInfo.defnInfo _ _ _).toConstantVal.levelParams = lps := hlps _ hf
    simp only [ConstantInfo.toConstantVal] at hlp
    rw [hlp] at h
    exact strictPairL_of_check env h
  | eqn hr hsh =>
    obtain ⟨d, hd, hsh'⟩ := heqn _ _ hr
    simp only [strictLetsLB, hr, hd] at h
    have ⟨_, ciF, _, _, hfF, _⟩ := hsh'
    have hlp : lpsOfEnv env κ c = lps := by simp [lpsOfEnv, hfF, hlps ciF hfF]
    rw [hlp] at h
    rw [eqnShape_body hsh hsh']
    exact strictPairL_of_check env h

end

end IxCC.Grounding
