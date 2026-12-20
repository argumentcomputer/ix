import IxCK.Kernel.Rules.Rel
import IxCK.Kernel.Verify.InstLevels
import IxCK.Kernel.Verify.Inductives.PosDerivFun
import IxCK.Kernel.Model.JudgeRules

/-! # Reduction at the rules tier: a member it introduces, two reducts of one input

A concrete environment `env₀`: axioms `N T : Sort 1` and `c : N`, and the
abbreviation `K := fun (_ : Sort 1) => c : Sort 1 → N`.

* `red_introduces_member`: the constant `c`, which mentions no other
  constant, reduces by `Rules.Red` to `K T`, which mentions `T`. Read `T` as
  a member of the block being checked: during the positivity walk the
  block's formers are stored, so they are typed in the environment the walk
  reduces in. The step is `Red.defEqClosed`: `c` and `K T` are closed, typed
  at the full grade and definitionally equal (`K T` unfolds to
  `(fun _ => c) T`, which β-reduces to `c`). δ and β alone cannot produce `T`
  from `c`; the conversion rule can. So "reduction introduces no member" is
  not a property of the rules tier, and the installer checks each normalised
  constructor for member occurrences instead.
* `red_not_functional`, `not_whnfFun_rulesJ`: one input, `K T`, has two
  distinct reducts (`K T` and `c`), so the rules tier's `whnf` is not
  functional (`WhnfFun`) and the positivity derivation's functionality
  (`posD_fun`) is not available there; the derivation carries the run's
  constructor table instead.
-/

open Ix.Kernel Ix.Kernel.Rules

namespace Tests.Ix.Kernel.RulesTierRed



abbrev nm (s : String) : Key .source := .id (Name.str .anonymous s)

abbrev N : Expr .source := .const (nm "N") []
abbrev c : Expr .source := .const (nm "c") []
abbrev T : Expr .source := .const (nm "T") []
abbrev K : Expr .source := .const (nm "K") []

/-- `K := fun (_ : Sort 1) => c : Sort 1 → N`. -/
abbrev Kval : Expr .source := .lam (.sort (.succ .zero)) c default
abbrev Kty : Expr .source := .forallE (.sort (.succ .zero)) N default

abbrev env₀ : Env .source :=
  ⟨[.defnInfo ⟨nm "K", [], Kty⟩ Kval .abbrev,
    .axiomInfo ⟨nm "T", [], .sort (.succ .zero)⟩,
    .axiomInfo ⟨nm "c", [], N⟩,
    .axiomInfo ⟨nm "N", [], .sort (.succ .zero)⟩]⟩

theorem find_T : env₀.find? (nm "T") = some (.axiomInfo ⟨nm "T", [], .sort (.succ .zero)⟩) :=
  rfl

theorem find_c : env₀.find? (nm "c") = some (.axiomInfo ⟨nm "c", [], N⟩) :=
  rfl

theorem find_K : env₀.find? (nm "K") = some (.defnInfo ⟨nm "K", [], Kty⟩ Kval .abbrev) :=
  rfl

theorem infer_c (d : Nat) : Infer env₀ .full d c N := by
  have h := Infer.const (g := .full) (d := d) (us := []) find_c rfl rfl
  exact h

theorem infer_T {g : Grade} (d : Nat) : Infer env₀ g d T (.sort (.succ .zero)) := by
  have h := Infer.const (g := g) (d := d) (us := []) find_T rfl rfl
  exact h

theorem inst_nil (e : Expr .source) : e.instantiateLevelParams [] [] = e :=
  Expr.instantiateLevelParams_self [] e

theorem infer_K (d : Nat) : Infer env₀ .full d K Kty := by
  have h := Infer.const (g := .full) (d := d) (us := []) find_K rfl rfl
  change Infer env₀ .full d K (Kty.instantiateLevelParams [] []) at h
  rwa [inst_nil] at h

/-- `K T : N`. -/
theorem infer_KT : Infer env₀ .full 0 (.app K T) N := by
  have h := Infer.app (env := env₀) (g := .full) (d := 0) (f := K) (a := T) (tf := Kty)
    (ty := .sort (.succ .zero)) (body := N) (ta := .sort (.succ .zero)) (mt := default)
    (infer_K 0) Red.refl (infer_T 0) DefEq.refl
  exact h

theorem unfold_KT : unfoldDefinition env₀ (.app K T) = some (.app Kval T) := by
  have h : unfoldDefinition env₀ (.app K T)
      = some (Expr.mkAppN (Kval.instantiateLevelParams [] []) [T]) := by
    unfold unfoldDefinition
    rw [show (Expr.app K T).getAppFn = .const (nm "K") [] from rfl]
    simp only [find_K]
    rfl
  rw [h, inst_nil]
  rfl

/-- `K T` reduces to `c`: δ, then β certified by `T : Sort 1`. -/
theorem red_KT_c : Red env₀ 0 (.app K T) c := by
  refine Red.trans (Red.delta unfold_KT) ?_
  have h := Red.beta (env := env₀) (d := 0) (ty := .sort (.succ .zero)) (body := c) (a := T)
    (ta := .sort (.succ .zero)) (mb := default) (infer_T 0) DefEq.refl
  exact h

/-- **The counterexample.** The member-free constant `c` reduces to `K T`, which
mentions `T`, at every depth. -/
theorem red_introduces_member (d : Nat) : Red env₀ d c (.app K T) :=
  Red.defEqClosed (a' := c) (b' := .app K T) (ta := N) (tb := N)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (infer_c 0) Red.refl infer_KT Red.refl
    (DefEq.symm (DefEq.redL red_KT_c DefEq.refl))

/-- The reduct is not the input and mentions `T`, which the input does not. -/
example : c ≠ .app K T := by decide

/-- **Rules-tier reduction is not functional**: one input, two distinct
reducts (`K T` itself, and `c`). -/
theorem red_not_functional :
    ∃ (env : Env .source) (e w w' : Expr .source), Red env 0 e w ∧ Red env 0 e w' ∧ w ≠ w' :=
  ⟨env₀, .app K T, .app K T, c, Red.refl, red_KT_c, by decide⟩

theorem not_whnfFun_rulesJ : ¬ WhnfFun (Model.rulesJ (md := .source)) := by
  intro h
  obtain ⟨env, e, w, w', h1, h2, hne⟩ := red_not_functional
  exact hne (h (env := env) (d := 0) (e := e) h1 h2)

end Tests.Ix.Kernel.RulesTierRed
