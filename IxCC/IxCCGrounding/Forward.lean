import IxCCGrounding.PcProp
import IxCCGrounding.RecRun
import IxCCGrounding.RootCheckExt
import IxCCGrounding.StrLit
import IxCC.Shape.Src.Hook
import IxCC.Src.Proof.Lazify
import IxCK.Kernel.Rules.Derived
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Model.Rules.Reads
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Model.Denotes
import IxCK.Kernel.Ixon.Values
import IxCK.Kernel.Verify.Rules.Bridge

/-!
# Forward Simulation `Ix → IxCC.Src` and `DefEq → SameDenotation` Bridge (`IxCCGrounding.Forward`)

This module closes two complementary gaps in the grounding chain:

1. **`DefEq → SameDenotation` bridge (S1-09)**:
   * Over every strong model `sm : Ix.Kernel.Cached.StrongModel V env` (which exists for every
     `checkDecls`-accepted environment via `checkDecls_strongModel`), a closed well-typed kernel
     conversion `Ix.Kernel.Rules.DefEq env 0 e₁ e₂` — or an executable `isDefEqCore .verified`
     certificate via `isDefEqCore_bridge` — implies `e₁` and `e₂` denote the same set
     (`defEq_denotes_exists`, `defEq_denotes_iff`, `defEq_implies_sameDenotation`,
     `isDefEqCore_denotes_iff`). The same holds for reduction `Red env 0 e₁ e₂`
     (`red_denotes_iff`).
   * Over **every** public `Ix.Kernel.Model V env` (matching `IxCCCorrect.Tiers.SameDenotation`
     verbatim without importing `IxCCCorrect`), a stored propositional equality proof
     `c : @Eq.{u} T e₁ e₂` in `env.consts` implies `∀ X, Denotes ... e₁ X ↔ Denotes ... e₂ X`
     (`eqProof_denotes_iff`, `eqProof_implies_sameDenotation`).

2. **Forward simulation `Ix → IxCC.Src` on the terminating CBV fragment (S1-02)**:
   * **CBV-vs-CBN impossibility boundary**: Ix's kernel conversion `DefEq` / `whnf` is
     call-by-name / normal-order (for instance, `(fun _ => 0) loop` is definitionally equal to `0`
     in Ix even when `loop` diverges), whereas strict CBV `Src.eval` evaluates strict arguments
     eagerly and therefore diverges on `(fun _ => 0) loop`. Consequently, an *unconditional*
     forward simulation `DefEq env 0 (f xs) n → ∃ k, Src.run p k f xs = .ok n` is mathematically
     false without either a CBV termination witness (`ReturnsNat` / `ReturnsEnum`) or a
     normalization restriction. Mode lazification (`IxCC.Src.Lazify.run`) strictly enlarges the
     terminating set while preserving every `.ok` evaluation (`Lazify.run_lazify_forward_readbackAll`).
   * **Classical / opaque / quotient impossibility boundary**: Classical axioms (`Classical.choice`,
     `propext`, `Quot.sound`), non-whitelisted `opaque` constants, and arbitrary theorems have
     denotations in every set model `Ix.Kernel.Model V env` and participate in `DefEq` /
     propositional equality, whereas `Src.eval` intentionally evaluates axioms, theorems, and
     non-allowlisted opaques to `.stuck` (non-computational terms cannot be executed). Thus forward
     simulation necessarily ranges over programs on the terminating computational CBV fragment.
   * **Forward simulation theorems**: Given a `groundCheckWPP`-checked program, a non-vacuous
     set-theoretic model `(V : Type w) [SetTheory V] (M : Model V env)`, a CBV termination witness
     (`ReturnsNat` / `ReturnsEnum`), and either a kernel denotation witness or a closed well-typed
     `DefEq` witness (`DefEq env 0 (mkAppN (κ root) es) (litE n)` or `.const (κ c) []`),
     `Src.run` evaluates to the exact canonical result (`src_forward_of_denotes_nat`,
     `src_forward_of_defEq_nat`, `src_forward_of_denotes_enum`, `src_forward_of_defEq_enum`),
     and the same holds after `Lazify.run` (`src_forward_lazify_of_defEq_nat`,
     `src_forward_lazify_of_defEq_enum`).

   * **Decidable CBV grounding fragment (`cbvGroundFragmentB`, `cbvGroundFragmentStructB`)**:
     Combines `groundCheckWPP`, `SrcShape.certOk`, `SrcShape.natRootOk` / `structRootOk`, and
     an explicit check that no constant in `Sl` is `isOpaqueByValue`, extracting grounding,
     `NeverStuck` / `NeverWrong`, and non-opacity in `cbvGroundFragmentB_spec` and
     `cbvGroundFragmentStructB_spec`.
   * **Extended `FoValExt` and `StrLit` forward simulation (S1-02 + S1-07)**:
     Extends denotation injectivity and `Ix → IxCC.Src` forward simulation from `Nat`/`Enum`
     to all 7 `FoTyExt` shapes (`nat`, `enum`, `word`, `option`, `pair`, `list`, `byteArray`:
     `foValExt_denotes_inj`, `src_forward_of_denotes_ext`, `src_forward_of_defEq_ext`,
     `src_forward_of_isDefEqCore_ext`) and `String` literals (`str_denotes_inj`,
     `src_forward_of_denotes_str`, `src_forward_of_defEq_str`,
     `src_forward_of_isDefEqCore_str`, `src_forward_lazify_of_defEq_str`).

3. **Direct syntactic `Src.eval → Ix.Kernel.Rules.Red` / `DefEq` simulation (S1-09 #2)**:
   * On the pure classical-free computational fragment (`PureSynTerm`, `PureSynProgram`,
     with decidable checkers `pureSynTermB`, `pureSynProgramB` — covering variables, `Nat`
     literals, lambdas, strict applications, strict `let` bindings, safe non-opaque δ-definitions,
     constructors, and unconditional `Nat` primitives; excluding axioms, opaques, `Quot`, and
     universe polymorphism), `Src.eval` and `Src.run` compile directly to syntactic kernel
     derivations `Ix.Kernel.Rules.Red` / `DefEq` (`pureSrc_eval_to_red`, `pureSrc_eval_to_defEq`,
     `pureSrc_eval_closed_to_defEq`, `pureSrc_run_to_red`, `pureSrc_run_to_defEq`,
     `pureSrc_run_to_defEq_of_check`) with **ZERO `SetTheory V`**, **ZERO `Model V env`**,
     and **ZERO `OmegaUniverses`** hypotheses.

`IxCCGrounding` does NOT import `IxCCCorrect`; `Nat`, `Enum`, `FoValExt`, and `String`
denotation injectivity are proved directly here without crossing the `IxCCCorrect` boundary.
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open Ix.Kernel.Semantics (AnnotTerm Sat Sat_nil interp)
open Ix.Kernel.Model (EnvModel EnvModelM denoteMeta cvalOf Denotes_of_denoteMeta infer_reads)
open Ix.Kernel.Model.Rules (Frame Graded defeq_sound infer_sound red_sound RulesInputs)
open Ix.Kernel.Cached (StrongModel)
open IxCC.Src (Value Slot Term CId Program Levels)

universe w

/-! ## Part A: `DefEq → Denotes / SameDenotation` Bridge (S1-09) -/

section DefEqBridge

/-- A kernel expression is closed (no free variables and no loose bound variables at depth `0`). -/
def ClosedExpr {md : Mode} (e : Expr md) : Prop :=
  e.hasFvar = false ∧ e.looseBVarsBounded 0 = true

/-- Two expressions have the same denotation in every strong model of `env` (at universe `w`),
and do denote. -/
def SameDenotationStrong.{u} {md : Mode} (env : Env md) (e₁ e₂ : Expr md) : Prop :=
  ∀ (V : Type u) [SetTheory V] (sm : StrongModel V env)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V),
    ∃ X, Denotes sm.model.cval env φ ρ e₁ X ∧ Denotes sm.model.cval env φ ρ e₂ X

/-- Two expressions have the same denotation in **every** public `Model V env` (matching
`IxCCCorrect.Tiers.SameDenotation` verbatim, without importing `IxCCCorrect`). -/
def SameDenotationAll.{u} {md : Mode} (env : Env md) (e₁ e₂ : Expr md) : Prop :=
  ∀ (V : Type u) [SetTheory V] (M : Model V env)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V),
    ∃ X, Denotes M.cval env φ ρ e₁ X ∧ Denotes M.cval env φ ρ e₂ X

private theorem closedExpr_frame {md : Mode} {e : Expr md} (hcl : ClosedExpr e) :
    Frame 0 e := by
  refine ⟨Expr.WScoped.of_not_hasFvar hcl.1, hcl.2, fun l hl => ?_⟩
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl.1] at hl
  cases hl

private theorem closedExpr_ctxOk {V : Type w} [SetTheory V] {md : Mode} {env : Env md}
    (m : EnvModel V env) (φ : LevelParam → Nat) {e : Expr md} (hcl : ClosedExpr e) :
    Ix.Kernel.Model.CtxOk m φ 0 [] e := by
  refine ⟨rfl, fun l hl => ?_⟩
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl.1] at hl
  cases hl

private theorem closedExpr_denotes_of_denoteMeta {V : Type w} [SetTheory V] {md : Mode}
    {env : Env md} (sm : StrongModel V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    {e : Expr md} {ea : AnnotTerm} (hcl : ClosedExpr e)
    (hread : denoteMeta sm.internal.base2.acval env φ 0 e = some ea)
    (hgr : Graded V [] ea) :
    Denotes sm.model.cval env φ ρ e (interp V ρ ea) := by
  have hfb : Expr.fvarsBelow 0 e := (Expr.WScoped.of_not_hasFvar hcl.1).fvarsBelow
  have hden := Denotes_of_denoteMeta (V := V) sm.internal.base2.cval_closedL 0 e hread hfb hcl.2
    ρ (hgr ρ (Sat_nil V ρ))
  rwa [Expr.closeN_of_hasFvar e 0 0 hcl.1] at hden

/-- **Reduction soundness in `Denotes`**: if `e₁` is closed and well-typed (`Infer env .full 0 e₁ t`)
and `Red env 0 e₁ e₂`, then in every `StrongModel V env`, `e₁` and `e₂` denote the same set. -/
theorem red_denotes_exists {V : Type w} [SetTheory V] {md : Mode} {env : Env md}
    (sm : StrongModel V env) {e₁ e₂ t : Expr md}
    (hcl₁ : ClosedExpr e₁)
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 e₁ t)
    (hred : Ix.Kernel.Rules.Red env 0 e₁ e₂)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes sm.model.cval env φ ρ e₁ X ∧ Denotes sm.model.cval env φ ρ e₂ X := by
  have hF₁ := closedExpr_frame hcl₁
  have hC₁ := closedExpr_ctxOk sm.internal.base2 φ hcl₁
  obtain ⟨ea₁, hr₁⟩ := infer_reads sm.internal.base2 φ hi₁ rfl hF₁.1 hF₁.2.1 hF₁.2.2
  have hin : ∀ ψ, RulesInputs V sm.internal.base2 ψ :=
    fun ψ => RulesInputs.ofSem sm.internal ψ
  have ⟨_, _, _, _, hgr₁, _, _⟩ := infer_sound hin (φ := φ) hi₁ hF₁ hC₁ hr₁
  have ⟨hF₂, hsub, ea₂, hr₂, hgr₂, heq⟩ := red_sound hin (φ := φ) hred hF₁ hC₁ hr₁ hgr₁
  have hnf₂ : e₂.hasFvar = false := by
    cases hf₂ : e₂.hasFvar with
    | false => rfl
    | true =>
      have hnnil : ∀ e : Expr md, e.fvarLeaves = [] → e.hasFvar = false := by
        intro e
        induction e with
        | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
        | fvar _ _ => intro h; simp [Expr.fvarLeaves] at h
        | app f a ihf iha =>
          intro h
          simp only [Expr.fvarLeaves, List.append_eq_nil_iff] at h
          simp [Expr.hasFvar, ihf h.1, iha h.2]
        | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
          intro h
          simp only [Expr.fvarLeaves, List.append_eq_nil_iff] at h
          simp [Expr.hasFvar, iht h.1, ihb h.2]
        | letE ty v b _ iht ihv ihb =>
          intro h
          simp only [Expr.fvarLeaves, List.append_eq_nil_iff] at h
          simp [Expr.hasFvar, iht h.1.1, ihv h.1.2, ihb h.2]
        | proj _ _ e ihe =>
          intro h
          simp only [Expr.fvarLeaves] at h
          simp [Expr.hasFvar, ihe h]
      cases hl : e₂.fvarLeaves with
      | nil =>
        rw [hnnil e₂ hl] at hf₂
        cases hf₂
      | cons x xs =>
        have hx : x ∈ e₁.fvarLeaves := hsub x (by simp [hl])
        rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl₁.1] at hx
        cases hx
  have hcl₂ : ClosedExpr e₂ := ⟨hnf₂, hF₂.2.1⟩
  have hden₁ := closedExpr_denotes_of_denoteMeta sm φ ρ hcl₁ hr₁ hgr₁
  have hden₂ := closedExpr_denotes_of_denoteMeta sm φ ρ hcl₂ hr₂ hgr₂
  rw [← heq ρ (Sat_nil V ρ)] at hden₂
  exact ⟨interp V ρ ea₁, hden₁, hden₂⟩

/-- `Red` preserves `Denotes` as a biconditional at every `X : V`. -/
theorem red_denotes_iff {V : Type w} [SetTheory V] {md : Mode} {env : Env md}
    (sm : StrongModel V env) {e₁ e₂ t : Expr md}
    (hcl₁ : ClosedExpr e₁)
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 e₁ t)
    (hred : Ix.Kernel.Rules.Red env 0 e₁ e₂)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V) :
    Denotes sm.model.cval env φ ρ e₁ X ↔ Denotes sm.model.cval env φ ρ e₂ X := by
  obtain ⟨Y, hY₁, hY₂⟩ := red_denotes_exists sm hcl₁ hi₁ hred φ ρ
  exact ⟨fun h => Denotes_functional h hY₁ ▸ hY₂, fun h => Denotes_functional h hY₂ ▸ hY₁⟩

/-- **`DefEq` soundness in `Denotes` (existence form, S1-09)**: if `e₁` and `e₂` are closed,
well-typed (`Infer env .full 0`), and `DefEq env 0 e₁ e₂`, then in every `StrongModel V env`
there is a set `X` denoted by both `e₁` and `e₂`. -/
theorem defEq_denotes_exists {V : Type w} [SetTheory V] {md : Mode} {env : Env md}
    (sm : StrongModel V env) {e₁ e₂ t₁ t₂ : Expr md}
    (hcl₁ : ClosedExpr e₁) (hcl₂ : ClosedExpr e₂)
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 e₁ t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 e₂ t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 e₁ e₂)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes sm.model.cval env φ ρ e₁ X ∧ Denotes sm.model.cval env φ ρ e₂ X := by
  have hF₁ := closedExpr_frame hcl₁
  have hF₂ := closedExpr_frame hcl₂
  have hC₁ := closedExpr_ctxOk sm.internal.base2 φ hcl₁
  have hC₂ := closedExpr_ctxOk sm.internal.base2 φ hcl₂
  obtain ⟨ea₁, hr₁⟩ := infer_reads sm.internal.base2 φ hi₁ rfl hF₁.1 hF₁.2.1 hF₁.2.2
  obtain ⟨ea₂, hr₂⟩ := infer_reads sm.internal.base2 φ hi₂ rfl hF₂.1 hF₂.2.1 hF₂.2.2
  have hin : ∀ ψ, RulesInputs V sm.internal.base2 ψ :=
    fun ψ => RulesInputs.ofSem sm.internal ψ
  have ⟨_, _, _, _, hgr₁, _, _⟩ := infer_sound hin (φ := φ) hi₁ hF₁ hC₁ hr₁
  have ⟨_, _, _, _, hgr₂, _, _⟩ := infer_sound hin (φ := φ) hi₂ hF₂ hC₂ hr₂
  have heq := defeq_sound hin (φ := φ) hde hF₁ hF₂ hC₁ hC₂ hr₁ hr₂ hgr₁ hgr₂ ρ (Sat_nil V ρ)
  have hden₁ := closedExpr_denotes_of_denoteMeta sm φ ρ hcl₁ hr₁ hgr₁
  have hden₂ := closedExpr_denotes_of_denoteMeta sm φ ρ hcl₂ hr₂ hgr₂
  rw [← heq] at hden₂
  exact ⟨interp V ρ ea₁, hden₁, hden₂⟩

/-- **`DefEq → Denotes` biconditional (S1-09)**: closed well-typed definitionally equal kernel
terms have identical denotation predicates in every `StrongModel V env`. -/
theorem defEq_denotes_iff {V : Type w} [SetTheory V] {md : Mode} {env : Env md}
    (sm : StrongModel V env) {e₁ e₂ t₁ t₂ : Expr md}
    (hcl₁ : ClosedExpr e₁) (hcl₂ : ClosedExpr e₂)
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 e₁ t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 e₂ t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 e₁ e₂)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V) :
    Denotes sm.model.cval env φ ρ e₁ X ↔ Denotes sm.model.cval env φ ρ e₂ X := by
  obtain ⟨Y, hY₁, hY₂⟩ := defEq_denotes_exists sm hcl₁ hcl₂ hi₁ hi₂ hde φ ρ
  exact ⟨fun h => Denotes_functional h hY₁ ▸ hY₂, fun h => Denotes_functional h hY₂ ▸ hY₁⟩

/-- **`DefEq → SameDenotationStrong` (S1-09)**: universally quantified across all set theories `V`
and all `StrongModel V env`. -/
theorem defEq_implies_sameDenotation {md : Mode} {env : Env md} {e₁ e₂ t₁ t₂ : Expr md}
    (hcl₁ : ClosedExpr e₁) (hcl₂ : ClosedExpr e₂)
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 e₁ t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 e₂ t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 e₁ e₂) :
    SameDenotationStrong.{w} env e₁ e₂ :=
  fun _ _ sm φ ρ => defEq_denotes_exists sm hcl₁ hcl₂ hi₁ hi₂ hde φ ρ

/-- **Executable `isDefEqCore` → `Denotes` biconditional (S1-09)**: bridges the executable
`.verified` kernel conversion checker (`Ix.Kernel.isDefEqCore`) directly to `Denotes`. -/
theorem isDefEqCore_denotes_iff {V : Type w} [SetTheory V] {md : Mode} {env : Env md}
    (sm : StrongModel V env) {fuel₁ fuel₂ fuel : Nat} {e₁ e₂ t₁ t₂ : Expr md}
    (hcl₁ : ClosedExpr e₁) (hcl₂ : ClosedExpr e₂)
    (hi₁ : Ix.Kernel.inferTypeCore .verified env fuel₁ 0 e₁ = .ok t₁)
    (hi₂ : Ix.Kernel.inferTypeCore .verified env fuel₂ 0 e₂ = .ok t₂)
    (hde : Ix.Kernel.isDefEqCore .verified env fuel 0 e₁ e₂ = .ok true)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V) :
    Denotes sm.model.cval env φ ρ e₁ X ↔ Denotes sm.model.cval env φ ρ e₂ X :=
  defEq_denotes_iff sm hcl₁ hcl₂
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₁)
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₂)
    (Ix.Kernel.Rules.isDefEqCore_bridge hde) φ ρ X

/-- **Executable `isDefEqCore` → `SameDenotationStrong` (S1-09)**. -/
theorem isDefEqCore_implies_sameDenotation {md : Mode} {env : Env md}
    {fuel₁ fuel₂ fuel : Nat} {e₁ e₂ t₁ t₂ : Expr md}
    (hcl₁ : ClosedExpr e₁) (hcl₂ : ClosedExpr e₂)
    (hi₁ : Ix.Kernel.inferTypeCore .verified env fuel₁ 0 e₁ = .ok t₁)
    (hi₂ : Ix.Kernel.inferTypeCore .verified env fuel₂ 0 e₂ = .ok t₂)
    (hde : Ix.Kernel.isDefEqCore .verified env fuel 0 e₁ e₂ = .ok true) :
    SameDenotationStrong.{w} env e₁ e₂ :=
  defEq_implies_sameDenotation hcl₁ hcl₂
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₁)
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₂)
    (Ix.Kernel.Rules.isDefEqCore_bridge hde)

/-- **Stored propositional equality proof → `Denotes` equality in EVERY `Model V env` (S1-09)**:
if `env` stores a constant `c : @Eq.{u} T e₁ e₂`, then in any `M : Model V env` where `T` denotes
a set `TA ∈ˢ univ (Level.eval φ u)` containing the denotations of `e₁` and `e₂`, those two
denotations are equal. -/
theorem eqProof_denotes_exists {V : Type w} [SetTheory V] {md : Mode} {env : Env md}
    (M : Model V env) {c : ConstantInfo md} (hc : c ∈ env.consts)
    {u : Level} {T e₁ e₂ : Expr md}
    (hty : c.toConstantVal.type =
      .app (.app (.app (.const eqName [u]) T) e₁) e₂)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    {TA X₁ X₂ : V}
    (hT : Denotes M.cval env φ ρ T TA) (hTU : TA ∈ˢ univ (Level.eval φ u))
    (h₁ : Denotes M.cval env φ ρ e₁ X₁) (h₁m : X₁ ∈ˢ TA)
    (h₂ : Denotes M.cval env φ ρ e₂ X₂) (h₂m : X₂ ∈ˢ TA) :
    ∃ X, Denotes M.cval env φ ρ e₁ X ∧ Denotes M.cval env φ ρ e₂ X := by
  obtain ⟨ETy, hETy, hmem⟩ := M.mem c hc φ ρ
  rw [hty] at hETy
  obtain ⟨F3, A2, hF3, hA2, rfl⟩ := den_app.mp hETy
  obtain ⟨F2, A1, hF2, hA1, rfl⟩ := den_app.mp hF3
  obtain ⟨EqS, AT, hEqS, hAT, rfl⟩ := den_app.mp hF2
  obtain rfl := Denotes_functional hT hAT
  obtain rfl := Denotes_functional h₁ hA1
  obtain rfl := Denotes_functional h₂ hA2
  rw [M.eq_equality u φ ρ EqS TA X₁ X₂ hEqS hTU h₁m h₂m] at hmem
  have hEq : X₁ = X₂ := eq_of_mem_eqv hmem
  subst hEq
  exact ⟨X₁, h₁, h₂⟩

/-- Biconditional form of `eqProof_denotes_exists`, valid in every `Model V env`. -/
theorem eqProof_denotes_iff {V : Type w} [SetTheory V] {md : Mode} {env : Env md}
    (M : Model V env) {c : ConstantInfo md} (hc : c ∈ env.consts)
    {u : Level} {T e₁ e₂ : Expr md}
    (hty : c.toConstantVal.type =
      .app (.app (.app (.const eqName [u]) T) e₁) e₂)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    {TA X₁ X₂ : V}
    (hT : Denotes M.cval env φ ρ T TA) (hTU : TA ∈ˢ univ (Level.eval φ u))
    (h₁ : Denotes M.cval env φ ρ e₁ X₁) (h₁m : X₁ ∈ˢ TA)
    (h₂ : Denotes M.cval env φ ρ e₂ X₂) (h₂m : X₂ ∈ˢ TA) (X : V) :
    Denotes M.cval env φ ρ e₁ X ↔ Denotes M.cval env φ ρ e₂ X := by
  obtain ⟨Y, hY₁, hY₂⟩ := eqProof_denotes_exists M hc hty φ ρ hT hTU h₁ h₁m h₂ h₂m
  exact ⟨fun h => Denotes_functional h hY₁ ▸ hY₂, fun h => Denotes_functional h hY₂ ▸ hY₁⟩

/-- Stored propositional equality proof implies `SameDenotationAll` across every `Model V env`. -/
theorem eqProof_implies_sameDenotation {md : Mode} {env : Env md}
    {c : ConstantInfo md} (hc : c ∈ env.consts)
    {u : Level} {T e₁ e₂ : Expr md}
    (hty : c.toConstantVal.type =
      .app (.app (.app (.const eqName [u]) T) e₁) e₂)
    (hdom : ∀ (V : Type w) [SetTheory V] (M : Model V env)
      (φ : LevelParam → Nat) (ρ : BVarIdx → V),
      ∃ TA X₁ X₂, Denotes M.cval env φ ρ T TA ∧ TA ∈ˢ univ (Level.eval φ u) ∧
        Denotes M.cval env φ ρ e₁ X₁ ∧ X₁ ∈ˢ TA ∧
        Denotes M.cval env φ ρ e₂ X₂ ∧ X₂ ∈ˢ TA) :
    SameDenotationAll.{w} env e₁ e₂ := by
  intro V _ M φ ρ
  obtain ⟨TA, X₁, X₂, hT, hTU, h₁, h₁m, h₂, h₂m⟩ := hdom V M φ ρ
  exact eqProof_denotes_exists M hc hty φ ρ hT hTU h₁ h₁m h₂ h₂m

end DefEqBridge

/-! ## Part B: Self-Contained `Nat` and `Enum` Denotation Injectivity

Proved directly in `IxCCGrounding` (without importing `IxCCCorrect`) from `IxCCGrounding.RecRun`'s
`flatIota_noLevels` and `noParamsIota`. -/

section Injectivity

/-- The constant level assignment `1` used to instantiate recursor motives at `Sort 1` (`Type 0`). -/
def oneLvG : LevelParam → Nat := fun _ => 1

/-- Peel `n` leading λs and return their domains and body. -/
def lamDomsG : Nat → KExpr → Option (List KExpr × KExpr)
  | 0, e => some ([], e)
  | n + 1, .lam d b _ => (lamDomsG n b).map fun r => (d :: r.1, r.2)
  | _ + 1, _ => none

private theorem lamDomsG_sound : ∀ (n : Nat) {e body : KExpr} {ds : List KExpr},
    lamDomsG n e = some (ds, body) →
    ∃ bs : List (KExpr × BinderMeta), e = lamTele bs body ∧ bs.map (·.1) = ds
  | 0, e, body, ds, h => by
    simp only [lamDomsG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl⟩
  | n + 1, e, body, ds, h => by
    cases e with
    | lam d b m =>
      cases hr : lamDomsG n b with
      | none => simp [lamDomsG, hr] at h
      | some r =>
        obtain ⟨ds', body'⟩ := r
        simp [lamDomsG, hr] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨bs, hb, hbm⟩ := lamDomsG_sound n hr
        exact ⟨(d, m) :: bs, by simp [lamTele, hb], by simp [hbm]⟩
    | _ => simp [lamDomsG] at h

/-- The role key for `Nat.rec`. -/
abbrev natRecKeyG : KKey := roleKey .natRec

/-- The successor minor premise's type in the `motive`/`zero` context. -/
def natSuccMinorG (mN mI : BinderMeta) : KExpr :=
  .forallE natK (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app succK (.bvar 1))) mI) mN

/-- The successor rule's body under its four λs. -/
def natSuccBodyG (p : LevelParam) : KExpr :=
  .app (.app (.bvar 1) (.bvar 0))
    (.app (.app (.app (.app (.const natRecKeyG [.param p]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))

/-- **The stored `Nat` recursor** in `env`, used to separate numerals without `Nat.beq`. -/
structure NatRecStoredG (env : KEnv) : Prop where
  natSort : ∃ (cv : ConstantVal .anon) (caps : IndCaps .anon),
    env.find? natName = some (.indInfo cv caps) ∧ cv.levelParams = [] ∧
    cv.type = .sort (.succ .zero)
  stored : ∃ (cvr : ConstantVal .anon) (r0 r1 : RecRule .anon) (p : LevelParam)
      (m0 m1 m2 m3 m4 mN mI : BinderMeta) (b0 b1 : List (KExpr × BinderMeta)),
    env.find? natRecKeyG = some (.recInfo cvr 3 3 [r0, r1]) ∧ cvr.levelParams = [p] ∧
    cvr.type = .forallE (.forallE natK (.sort (.param p)) m1)
      (.forallE (.app (.bvar 0) zeroK)
        (.forallE (natSuccMinorG mN mI)
          (.forallE natK (.app (.bvar 3) (.bvar 0)) m4) m3) m2) m0 ∧
    m1.pw.holds oneLvG = false ∧ mN.pw.holds oneLvG = false ∧ mI.pw.holds oneLvG = false ∧
    r0.ctor = natZeroName ∧ r1.ctor = natSuccName ∧
    r0.rhs = lamTele b0 (.bvar 1) ∧
    b0.map (·.1) = [.forallE natK (.sort (.param p)) m1, .app (.bvar 0) zeroK, natSuccMinorG mN mI] ∧
    r1.rhs = lamTele b1 (natSuccBodyG p) ∧
    b1.map (·.1) = [.forallE natK (.sort (.param p)) m1, .app (.bvar 0) zeroK, natSuccMinorG mN mI,
      natK]

/-- Boolean checker for `NatRecStoredG`. -/
def natRecBG (env : KEnv) : Bool :=
  (match env.find? natName with
    | some (.indInfo cv _) => cv.levelParams.isEmpty && decide (cv.type = .sort (.succ .zero))
    | _ => false) &&
  match env.find? natRecKeyG with
  | some (.recInfo cvr 3 3 [r0, r1]) =>
    match cvr.levelParams with
    | [p] =>
      match cvr.type with
      | .forallE (.forallE e0 e1 m1) (.forallE d1
          (.forallE (.forallE n0 (.forallE i0 i1 mI) mN) (.forallE d3 b _) _) _) _ =>
        decide (e0 = natK) && decide (e1 = .sort (.param p)) && !(m1.pw.holds oneLvG) &&
          !(mN.pw.holds oneLvG) && !(mI.pw.holds oneLvG) &&
          decide (d1 = .app (.bvar 0) zeroK) && decide (n0 = natK) &&
          decide (i0 = .app (.bvar 2) (.bvar 0)) &&
          decide (i1 = .app (.bvar 3) (.app succK (.bvar 1))) &&
          decide (d3 = natK) && decide (b = .app (.bvar 3) (.bvar 0)) &&
          decide (r0.ctor = natZeroName) && decide (r1.ctor = natSuccName) &&
          decide (lamDomsG 3 r0.rhs = some ([.forallE e0 e1 m1, d1,
            .forallE n0 (.forallE i0 i1 mI) mN], .bvar 1)) &&
          decide (lamDomsG 4 r1.rhs = some ([.forallE e0 e1 m1, d1,
            .forallE n0 (.forallE i0 i1 mI) mN, natK], natSuccBodyG p))
      | _ => false
    | _ => false
  | _ => false

theorem natRecStoredG_of_check {env : KEnv} (h : natRecBG env = true) : NatRecStoredG env := by
  unfold natRecBG at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hN, h⟩ := h
  refine ⟨?_, ?_⟩
  · split at hN
    · rename_i cv caps hf
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hN
      exact ⟨cv, caps, hf, hN.1, hN.2⟩
    · cases hN
  · split at h
    · rename_i cvr r0 r1 hf
      split at h
      · rename_i p hlp
        split at h
        · rename_i e0 e1 m1 d1 n0 i0 i1 mI mN d3 b m4 m3 m2 m0 hty
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he0, he1⟩, hp1⟩, hpN⟩, hpI⟩, hd1⟩, hn0⟩, hi0⟩, hi1⟩, hd3⟩, hb⟩,
            hc0⟩, hc1⟩, hr0⟩, hr1⟩ := h
          subst he0 he1 hd1 hn0 hi0 hi1 hd3 hb
          obtain ⟨b0, hb0, hbs0⟩ := lamDomsG_sound 3 hr0
          obtain ⟨b1, hb1, hbs1⟩ := lamDomsG_sound 4 hr1
          exact ⟨cvr, r0, r1, p, m0, m1, m2, m3, m4, mN, mI, b0, b1, hf, hlp, hty, hp1, hpN, hpI,
            hc0, hc1, hb0, hbs0, hb1, hbs1⟩
        · cases h
      · cases h
    · cases h

/-- Zero is not a successor, and successor is injective, in every model storing `Nat` and `Nat.rec`. -/
theorem natRec_sep_g {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hN : NatBasis env) (hR : NatRecStoredG env) :
    (∀ x, x ∈ˢ M.cval natName oneLvG →
      M.cval natZeroName oneLvG ≠ app (M.cval natSuccName oneLvG) x) ∧
    (∀ x y, x ∈ˢ M.cval natName oneLvG → y ∈ˢ M.cval natName oneLvG →
      app (M.cval natSuccName oneLvG) x = app (M.cval natSuccName oneLvG) y → x = y) := by
  obtain ⟨cvN, capsN, hfN, hlN, htN⟩ := hR.natSort
  obtain ⟨cvr, r0, r1, p, m0, m1, m2, m3, m4, mN, mI, b0, b1, hf, hlp, hty, hp1, hpN, hpI, hc0,
    hc1, hrhs0, hbs0, hrhs1, hbs1⟩ := hR.stored
  obtain ⟨cvZ, hfZ, -, htZ, hlZ⟩ := hN.zero
  obtain ⟨cvS, hfS, -, htS, hlS⟩ := hN.succ
  have hcv : CvalParams M := M.cval_params
  have hF := natFacts M hN oneLvG
  let ρ : BVarIdx → V := fun _ => empty
  let NatS : V := M.cval natName oneLvG
  have hNatU : NatS ∈ˢ (univ 1 : V) := by
    obtain ⟨T, hT, hm⟩ := mem_key M hfN oneLvG ρ
    simp only [ConstantInfo.toConstantVal, htN] at hT
    rw [den_sort.mp hT] at hm
    exact hm
  have hr1 : regime oneLvG m1.pw = 1 := by simp [regime, hp1]
  have hrN : regime oneLvG mN.pw = 1 := by simp [regime, hpN]
  have hrI : regime oneLvG mI.pw = 1 := by simp [regime, hpI]
  have hlv : Level.eval oneLvG (.param p) = 1 := rfl
  have hfitG : ∀ (Mot Z S K : V),
      Mot ∈ˢ piR 1 NatS (fun _ => univ 1) → Z ∈ˢ app Mot (M.cval natZeroName oneLvG) →
      S ∈ˢ piR 1 NatS (fun n => piR 1 (app Mot n) (fun _ => app Mot (app (M.cval natSuccName oneLvG) n))) →
      K ∈ˢ NatS →
      Fits M.cval env oneLvG ρ cvr.type [Mot, Z, S, K]
        (push K (push S (push Z (push Mot ρ)))) (.app (.bvar 3) (.bvar 0)) := by
    intro Mot Z S K hMot hZ hS hK
    rw [hty]
    refine .cons (Denotes.pi (A := NatS) (B := fun _ => univ (Level.eval oneLvG (.param p)))
      ((hF.natD _ _).mpr rfl) (fun _ _ => .sort) (fun h => absurd h (by rw [hr1]; decide)))
      (by rw [hr1, hlv]; exact hMot) ?_
    refine .cons (.app .bvar ((hF.zeroD _ _).mpr rfl)) hZ ?_
    refine .cons (Denotes.pi (A := NatS)
      (B := fun n => piR (regime oneLvG mI.pw) (app Mot n)
        (fun _ => app Mot (app (M.cval natSuccName oneLvG) n)))
      ((hF.natD _ _).mpr rfl)
      (fun n _ => Denotes.pi (A := app Mot n)
        (B := fun _ => app Mot (app (M.cval natSuccName oneLvG) n))
        (.app .bvar .bvar) (fun _ _ => .app .bvar (.app ((hF.succD _ _).mpr rfl) .bvar))
        (fun h => absurd h (by rw [hrI]; decide)))
      (fun h => absurd h (by rw [hrN]; decide))) (by rw [hrN, hrI]; exact hS) ?_
    exact .cons ((hF.natD _ _).mpr rfl) hK .nil
  have htyT : cvr.type = piTele [(.forallE natK (.sort (.param p)) m1, m0),
      (.app (.bvar 0) zeroK, m2), (natSuccMinorG mN mI, m3)]
      (.forallE natK (.app (.bvar 3) (.bvar 0)) m4) := by rw [hty]; rfl
  have hpb : piBody 3 cvr.type = .forallE natK (.app (.bvar 3) (.bvar 0)) m4 := by rw [hty]; rfl
  have hRcD : ∀ ρ' : BVarIdx → V,
      Denotes M.cval env oneLvG ρ' (.const natRecKeyG [.param p]) (M.cval natRecKeyG oneLvG) := by
    intro ρ'
    have h1 := Denotes.const (cval := M.cval) (env := env) (φ := oneLvG) (ρ := ρ')
      (us := [.param p]) hf (by simp [ConstantInfo.toConstantVal, hlp])
    simp only [ConstantInfo.toConstantVal, hlp] at h1
    rwa [show Level.substFn oneLvG [p] [.param p] = oneLvG from substFn_self oneLvG [p]] at h1
  have hrules : ∀ (Mot Z S : V),
      Mot ∈ˢ piR 1 NatS (fun _ => univ 1) → Z ∈ˢ app Mot (M.cval natZeroName oneLvG) →
      S ∈ˢ piR 1 NatS (fun n => piR 1 (app Mot n) (fun _ => app Mot (app (M.cval natSuccName oneLvG) n))) →
      [Mot, Z, S, M.cval natZeroName oneLvG].foldl app (M.cval natRecKeyG oneLvG) = Z ∧
      ∀ x, x ∈ˢ NatS →
        [Mot, Z, S, app (M.cval natSuccName oneLvG) x].foldl app (M.cval natRecKeyG oneLvG) =
          app (app S x) ([Mot, Z, S, x].foldl app (M.cval natRecKeyG oneLvG)) ∧
        [Mot, Z, S, x].foldl app (M.cval natRecKeyG oneLvG) ∈ˢ app Mot x := by
    intro Mot Z S hMot hZ hS
    refine ⟨?_, fun x hx => ⟨?_, ?_⟩⟩
    · obtain ⟨X, hX, hfold⟩ := flatIota_noLevels (ψ := oneLvG) M M.iota_rule hcv hf htyT rfl
        (krl := r0) (by simp) (by rw [hc0]; exact hfZ) hlZ (by rw [htZ]; rfl) hrhs0
        (by rw [hbs0]; rfl) (by decide : 1 < 3) (hfitG Mot Z S _ hMot hZ hS hF.zeroMem) rfl hpb
        rfl (by rw [hlZ]; rfl) (by rw [hc0]; rfl)
      have hX' : X = Z := by simpa using hX.symm
      rw [hfold, hX']
    · have hbsl : b1.length = 3 + 1 := by
        have := congrArg List.length hbs1
        simpa using this
      obtain ⟨_, Y, -, hY, hfold, -⟩ := noParamsIota M M.iota_rule hf htyT rfl (krl := r1)
        (by simp) (by rw [hc1]; exact hfS) hrhs1 hbsl
        (by simp only [List.map_take, hbs1]; rfl) (ls := [])
        (fbs := [(natK, { pw := PropWhen.never })]) (Cc := natK)
        (by rw [hlS, htS]; exact inst_self [] _) rfl rfl
        (by simp only [List.map_drop, hbs1]; rfl)
        (hfitG Mot Z S _ hMot hZ hS (hF.succMem x hx)) rfl hpb rfl
        (K := M.cval natSuccName oneLvG) (Fs := [x]) (by rw [hc1]; exact (hF.succD _ _).mpr rfl)
        (.cons ((hF.natD _ _).mpr rfl) hx .nil) rfl rfl
      have e0 : pushAll ([Mot, Z, S] ++ [x]) ρ 0 = x := by simp [pushAll]
      have e1 : pushAll ([Mot, Z, S] ++ [x]) ρ 1 = S := by simp [pushAll]
      have e2 : pushAll ([Mot, Z, S] ++ [x]) ρ 2 = Z := by simp [pushAll]
      have e3 : pushAll ([Mot, Z, S] ++ [x]) ρ 3 = Mot := by simp [pushAll]
      have hY' : Denotes M.cval env oneLvG (pushAll ([Mot, Z, S] ++ [x]) ρ) (natSuccBodyG p)
          (app (app S x) ([Mot, Z, S, x].foldl app (M.cval natRecKeyG oneLvG))) := by
        have h := Denotes.app (Denotes.app (cval := M.cval) (env := env) (φ := oneLvG)
          (ρ := pushAll ([Mot, Z, S] ++ [x]) ρ) (f := .bvar 1) (a := .bvar 0) .bvar .bvar)
          (Denotes.app (Denotes.app (Denotes.app (Denotes.app (hRcD _) (.bvar (i := 3)))
            (.bvar (i := 2))) (.bvar (i := 1))) (.bvar (i := 0)))
        rw [e0, e1, e2, e3] at h
        exact h
      rw [hfold, Denotes_functional hY hY']
    · obtain ⟨T, hT, hm⟩ := mem_key M hf oneLvG ρ
      obtain ⟨RR, hRR, hmR⟩ := fits_app_mem (hfitG Mot Z S x hMot hZ hS hx) hT hm
      have hRR' : Denotes M.cval env oneLvG (push x (push S (push Z (push Mot ρ))))
          (.app (.bvar 3) (.bvar 0)) (app Mot x) := .app .bvar .bvar
      rwa [Denotes_functional hRR hRR'] at hmR
  have hAppConst : ∀ {A : V → V} {D : V} {x : V}, x ∈ˢ D →
      app (lamR 1 D A) x = A x := fun hx => app_lamR_pos (by decide) hx
  refine ⟨fun x hx heq => ?_, fun x y hx hy heq => ?_⟩
  · let Mot : V := lamR 1 NatS (fun _ => univ 0)
    let B : V := eqv (empty : V) empty
    let S : V := lamR 1 NatS (fun _ => lamR 1 (univ 0) (fun _ => B))
    have hMa : ∀ {n : V}, n ∈ˢ NatS → app Mot n = univ 0 := fun hn => hAppConst hn
    have hMot : Mot ∈ˢ piR 1 NatS (fun _ => univ 1) := lamR_mem fun _ _ => univ_mem_univ 0
    have hZ : (empty : V) ∈ˢ app Mot (M.cval natZeroName oneLvG) := by
      rw [hMa hF.zeroMem]; exact empty_mem_univ 0
    have hS : S ∈ˢ piR 1 NatS (fun n => piR 1 (app Mot n)
        (fun _ => app Mot (app (M.cval natSuccName oneLvG) n))) := by
      refine lamR_mem fun n hn => ?_
      have e : piR 1 (app Mot n) (fun _ => app Mot (app (M.cval natSuccName oneLvG) n)) =
          piR 1 (univ 0) (fun _ => (univ 0 : V)) := by
        rw [hMa hn, hMa (hF.succMem n hn)]
      rw [e]
      exact lamR_mem fun _ _ => eqv_mem_univ _ _
    obtain ⟨hz, hs⟩ := hrules Mot empty S hMot hZ hS
    obtain ⟨hsx, hRx⟩ := hs x hx
    rw [hMa hx] at hRx
    have hv : app (app S x) ([Mot, empty, S, x].foldl app (M.cval natRecKeyG oneLvG)) = B := by
      rw [show app S x = lamR 1 (univ 0) (fun _ => B) from hAppConst hx]
      exact hAppConst hRx
    have hEB : (empty : V) = B := by rw [← hz, heq, hsx, hv]
    have hpt : (pt : V) ∈ˢ B := pt_mem_eqv_self _
    rw [← hEB] at hpt
    exact not_mem_empty _ hpt
  · let Mot : V := lamR 1 NatS (fun _ => NatS)
    let S : V := lamR 1 NatS (fun n => lamR 1 NatS (fun _ => n))
    have hMa : ∀ {n : V}, n ∈ˢ NatS → app Mot n = NatS := fun hn => hAppConst hn
    have hMot : Mot ∈ˢ piR 1 NatS (fun _ => univ 1) := lamR_mem fun _ _ => hNatU
    have hZ : M.cval natZeroName oneLvG ∈ˢ app Mot (M.cval natZeroName oneLvG) := by
      rw [hMa hF.zeroMem]; exact hF.zeroMem
    have hS : S ∈ˢ piR 1 NatS (fun n => piR 1 (app Mot n)
        (fun _ => app Mot (app (M.cval natSuccName oneLvG) n))) := by
      refine lamR_mem fun n hn => ?_
      have e : piR 1 (app Mot n) (fun _ => app Mot (app (M.cval natSuccName oneLvG) n)) =
          piR 1 NatS (fun _ => NatS) := by
        rw [hMa hn, hMa (hF.succMem n hn)]
      rw [e]
      exact lamR_mem fun _ _ => hn
    obtain ⟨-, hs⟩ := hrules Mot _ S hMot hZ hS
    have hpred : ∀ z, z ∈ˢ NatS →
        [Mot, M.cval natZeroName oneLvG, S, app (M.cval natSuccName oneLvG) z].foldl app
          (M.cval natRecKeyG oneLvG) = z := by
      intro z hz
      obtain ⟨hsz, hRz⟩ := hs z hz
      rw [hMa hz] at hRz
      rw [hsz, show app S z = lamR 1 NatS (fun _ => z) from hAppConst hz]
      exact hAppConst hRz
    rw [← hpred x hx, ← hpred y hy, heq]

/-- `litSet` is injective at every level assignment `φ`. -/
theorem litSet_inj_rec_g {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hN : NatBasis env) (hR : NatRecStoredG env) (φ : LevelParam → Nat) :
    ∀ {n m : Nat}, litSet M φ n = litSet M φ m → n = m := by
  have hF := natFacts M hN oneLvG
  obtain ⟨hzs, hsi⟩ := natRec_sep_g M hN hR
  have go : ∀ n m, litSet M oneLvG n = litSet M oneLvG m → n = m := by
    intro n
    induction n with
    | zero =>
      intro m h
      cases m with
      | zero => rfl
      | succ m => exact absurd h (hzs _ (lit_mem M hF m))
    | succ n ih =>
      intro m h
      cases m with
      | zero => exact absurd h.symm (hzs _ (lit_mem M hF n))
      | succ m => exact congrArg Nat.succ (ih m (hsi _ _ (lit_mem M hF n) (lit_mem M hF m) h))
  intro n m h
  rw [litSet_indep_cv M M.cval_params hN φ oneLvG n,
    litSet_indep_cv M M.cval_params hN φ oneLvG m] at h
  exact go n m h

/-- **Natural-literal denotation injectivity**: if `litE n` and `litE m` denote the same set `X`
in a model `M : Model V env`, then `n = m`. -/
theorem nat_denotes_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hN : NatBasis env) (hR : NatRecStoredG env)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {n m : Nat} {X : V}
    (hn : Denotes M.cval env φ ρ (litE n) X) (hm : Denotes M.cval env φ ρ (litE m) X) :
    n = m := by
  have hF := natFacts M hN φ
  have e1 := (lit_den M hF ρ n X).mp hn
  have e2 := (lit_den M hF ρ m X).mp hm
  exact litSet_inj_rec_g M hN hR φ (e1.symm.trans e2)

/-- Domain of minor premise `j` for enumeration constructor `k`. -/
def enumMinorDomG (j : Nat) (k : KKey) : KExpr := .app (.bvar j) (.const k [])

/-- Minor-premise domains from binder depth `j`. -/
def minorDomsG : Nat → List KKey → List KExpr
  | _, [] => []
  | j, k :: ks => enumMinorDomG j k :: minorDomsG (j + 1) ks

private theorem minorDomsG_length : ∀ (j : Nat) (ks : List KKey), (minorDomsG j ks).length = ks.length
  | _, [] => rfl
  | j, _ :: ks => by simp [minorDomsG, minorDomsG_length (j + 1) ks]

/-- Peel `n` leading `∀` domains and return the remainder. -/
def piDomsG : Nat → KExpr → Option (List (KExpr × BinderMeta) × KExpr)
  | 0, e => some ([], e)
  | n + 1, .forallE d b m => (piDomsG n b).map fun r => ((d, m) :: r.1, r.2)
  | _ + 1, _ => none

private theorem piDomsG_sound : ∀ (n : Nat) {e body : KExpr} {bs : List (KExpr × BinderMeta)},
    piDomsG n e = some (bs, body) → e = piTele bs body ∧ bs.length = n
  | 0, e, body, bs, h => by
    simp only [piDomsG, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, e, body, bs, h => by
    cases e with
    | forallE d b m =>
      cases hr : piDomsG n b with
      | none => simp [piDomsG, hr] at h
      | some r =>
        obtain ⟨bs', body'⟩ := r
        simp [piDomsG, hr] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, hl⟩ := piDomsG_sound n hr
        exact ⟨rfl, by simp [hl]⟩
    | _ => simp [piDomsG] at h

/-- **Stored enumeration recursor** `kr` for inductive `D` with constructors `ks` in rule order. -/
structure EnumRecStoredG (env : KEnv) (D : KKey) (ks : List KKey) (kr : KKey) : Prop where
  ind : ∃ (cv : ConstantVal .anon) (caps : IndCaps .anon),
    env.find? D = some (.indInfo cv caps) ∧ cv.levelParams = []
  ctors : ∀ k ∈ ks, ∃ cv : ConstantVal .anon,
    env.find? k = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [] ∧ cv.type = .const D []
  stored : ∃ (cvr : ConstantVal .anon) (rules : List (RecRule .anon)) (p : LevelParam)
      (m0 m1 m4 : BinderMeta) (tbs : List (KExpr × BinderMeta)),
    env.find? kr = some (.recInfo cvr (ks.length + 1) (ks.length + 1) rules) ∧
    cvr.levelParams = [p] ∧
    cvr.type = .forallE (.forallE (.const D []) (.sort (.param p)) m1)
      (piTele tbs (.forallE (.const D []) (.app (.bvar (ks.length + 1)) (.bvar 0)) m4)) m0 ∧
    tbs.map (·.1) = minorDomsG 0 ks ∧ m1.pw.holds oneLvG = false ∧
    ∀ (j : Nat) (k : KKey), ks[j]? = some k → ∃ rl, rules[j]? = some rl ∧ rl.ctor = k ∧
      ∃ bs : List (KExpr × BinderMeta), rl.rhs = lamTele bs (.bvar (ks.length - 1 - j)) ∧
        bs.map (·.1) = .forallE (.const D []) (.sort (.param p)) m1 :: minorDomsG 0 ks

/-- Boolean checker for `EnumRecStoredG`. -/
def enumRecBG (env : KEnv) (D : KKey) (ks : List KKey) (kr : KKey) : Bool :=
  (match env.find? D with
    | some (.indInfo cv _) => cv.levelParams.isEmpty
    | _ => false) &&
  ks.all (fun k => match env.find? k with
    | some (.ctorInfo cv 0 0) => cv.levelParams.isEmpty && decide (cv.type = .const D [])
    | _ => false) &&
  match env.find? kr with
  | some (.recInfo cvr mI rP rules) =>
    match cvr.levelParams, cvr.type with
    | [p], .forallE (.forallE e0 e1 m1) rest _ =>
      decide (mI = ks.length + 1) && decide (rP = ks.length + 1) &&
      decide (e0 = .const D []) && decide (e1 = .sort (.param p)) && !(m1.pw.holds oneLvG) &&
      (match piDomsG ks.length rest with
        | some (tbs, .forallE d b _) =>
          decide (tbs.map (·.1) = minorDomsG 0 ks) && decide (d = .const D []) &&
            decide (b = .app (.bvar (ks.length + 1)) (.bvar 0))
        | _ => false) &&
      (List.range ks.length).all fun j =>
        match ks[j]?, rules[j]? with
        | some k, some rl => decide (rl.ctor = k) &&
            decide (lamDomsG (ks.length + 1) rl.rhs =
              some (.forallE e0 e1 m1 :: minorDomsG 0 ks, .bvar (ks.length - 1 - j)))
        | _, _ => false
    | _, _ => false
  | _ => false

theorem enumRecStoredG_of_check {env : KEnv} {D : KKey} {ks : List KKey} {kr : KKey}
    (h : enumRecBG env D ks kr = true) : EnumRecStoredG env D ks kr := by
  unfold enumRecBG at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hD, hC⟩, h⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · split at hD
    · rename_i cv caps hf
      exact ⟨cv, caps, hf, List.isEmpty_iff.mp hD⟩
    · cases hD
  · intro k hk
    have := List.all_eq_true.mp hC k hk
    split at this
    · rename_i cv hf
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at this
      exact ⟨cv, hf, this.1, this.2⟩
    · cases this
  · split at h
    · rename_i cvr mI rP rules hf
      split at h
      · rename_i p e0 e1 m1 rest m0 hlp hty
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨⟨⟨hmI, hrP⟩, he0⟩, he1⟩, hpw⟩, hT⟩, hR⟩ := h
        subst hmI hrP he0 he1
        split at hT
        · rename_i tbs d b m4 hpd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
          obtain ⟨⟨htbs, hd⟩, hb⟩ := hT
          subst hd hb
          obtain ⟨hrest, -⟩ := piDomsG_sound ks.length hpd
          subst hrest
          refine ⟨cvr, rules, p, m0, m1, m4, tbs, hf, hlp, hty, htbs, hpw, ?_⟩
          intro j k hj
          have hjl : j < ks.length := (List.getElem?_eq_some_iff.mp hj).1
          have hr := List.all_eq_true.mp hR j (List.mem_range.mpr hjl)
          cases hrj : rules[j]? with
          | none => simp [hj, hrj] at hr
          | some rl =>
            simp only [hj, hrj, Bool.and_eq_true, decide_eq_true_eq] at hr
            obtain ⟨hc, hl⟩ := hr
            obtain ⟨bs, hbs, hbsm⟩ := lamDomsG_sound (ks.length + 1) hl
            exact ⟨rl, rfl, hc, bs, hbs, hbsm⟩
        · cases hT
      · cases h
    · cases h

private theorem fits_minors_g {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) {φ : LevelParam → Nat} {ρ : BVarIdx → V} {D : KKey}
    {Mot : V} (hMot : ∀ k, (∃ cv : ConstantVal .anon, env.find? k = some (.ctorInfo cv 0 0) ∧
      cv.levelParams = [] ∧ cv.type = .const D []) → app Mot (M.cval k φ) = univ 0) :
    ∀ (ks : List KKey) (j : Nat) (tbs : List (KExpr × BinderMeta)) (pre As : List V) (C : KExpr),
      (∀ k ∈ ks, ∃ cv : ConstantVal .anon, env.find? k = some (.ctorInfo cv 0 0) ∧
        cv.levelParams = [] ∧ cv.type = .const D []) →
      tbs.map (·.1) = minorDomsG j ks → pre.length = j → As.length = ks.length →
      (∀ A ∈ As, A ∈ˢ (univ 0 : V)) →
      Fits M.cval env φ (pushAll (Mot :: pre) ρ) (piTele tbs C) As
        (pushAll (Mot :: pre ++ As) ρ) C
  | [], j, tbs, pre, As, C, _, htbs, _, hAl, _ => by
    have h1 : tbs = [] := by simpa [minorDomsG] using htbs
    have h2 : As = [] := List.eq_nil_of_length_eq_zero hAl
    subst h1 h2
    rw [List.append_nil]; exact .nil
  | k :: ks, j, tbs, pre, As, C, hks, htbs, hpl, hAl, hAs => by
    cases tbs with
    | nil => simp [minorDomsG] at htbs
    | cons t tbs =>
      cases As with
      | nil => simp at hAl
      | cons A As =>
        obtain ⟨d, m⟩ := t
        simp only [List.map_cons, minorDomsG, List.cons.injEq] at htbs
        obtain ⟨rfl, htbs⟩ := htbs
        have hk := hks k (List.mem_cons_self ..)
        rcases hk with ⟨cv, hfk, hlk, htk⟩
        have hvar : pushAll (Mot :: pre) ρ j = Mot := by
          have := pushAll_rev (Mot :: pre) ρ 0 (by simp)
          simpa [hpl] using this
        have hden : Denotes M.cval env φ (pushAll (Mot :: pre) ρ) (enumMinorDomG j k)
            (app Mot (M.cval k φ)) := by
          have h := Denotes.app (cval := M.cval) (env := env) (φ := φ)
            (ρ := pushAll (Mot :: pre) ρ) (f := .bvar j) (a := .const k []) .bvar
            ((den_const0 hfk (by simp [ConstantInfo.toConstantVal, hlk])).mpr rfl)
          rwa [hvar] at h
        have hA : A ∈ˢ app Mot (M.cval k φ) := by
          rw [hMot k ⟨cv, hfk, hlk, htk⟩]; exact hAs A (List.mem_cons_self ..)
        have ih := fits_minors_g (φ := φ) (ρ := ρ) M hMot ks (j + 1) tbs (pre ++ [A]) As C
          (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) htbs (by simp [hpl])
          (by simpa using hAl) (fun A' hA' => hAs A' (List.mem_cons_of_mem _ hA'))
        have e1 : pushAll (Mot :: (pre ++ [A])) ρ = push A (pushAll (Mot :: pre) ρ) := by
          rw [← List.cons_append, pushAll_snoc]
        have e2 : Mot :: (pre ++ [A]) ++ As = Mot :: pre ++ A :: As := by simp
        rw [e1, e2] at ih
        exact .cons hden hA ih

/-- Distinct constructors of a stored enumeration denote distinct sets in every model. -/
theorem enum_ctor_ne_g {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) {D : KKey} {ks : List KKey} {kr : KKey}
    (hE : EnumRecStoredG env D ks kr) {j₁ j₂ : Nat} {k₁ k₂ : KKey} (hne : j₁ ≠ j₂)
    (h₁ : ks[j₁]? = some k₁) (h₂ : ks[j₂]? = some k₂) (φ : LevelParam → Nat) :
    M.cval k₁ φ ≠ M.cval k₂ φ := by
  intro heq
  obtain ⟨cvD, capsD, hfD, hlD⟩ := hE.ind
  obtain ⟨cvr, rules, p, m0, m1, m4, tbs, hf, hlp, hty, htbs, hpw, hrules⟩ := hE.stored
  have hcv : CvalParams M := M.cval_params
  obtain ⟨cv1, hf1, hl1, ht1⟩ := hE.ctors k₁ (List.mem_of_getElem? h₁)
  obtain ⟨cv2, hf2, hl2, ht2⟩ := hE.ctors k₂ (List.mem_of_getElem? h₂)
  have heq1 : M.cval k₁ oneLvG = M.cval k₂ oneLvG := by
    rw [hcv _ _ hf1 oneLvG φ (by simp [ConstantInfo.toConstantVal, hl1]),
      hcv _ _ hf2 oneLvG φ (by simp [ConstantInfo.toConstantVal, hl2]), heq]
  have hDl : (ConstantInfo.indInfo cvD capsD).toConstantVal.levelParams = [] := by
    simp [ConstantInfo.toConstantVal, hlD]
  let DS : V := M.cval D oneLvG
  have hDD : ∀ ρ : BVarIdx → V, Denotes M.cval env oneLvG ρ (.const D []) DS :=
    fun ρ => (den_const0 hfD hDl).mpr rfl
  have hctorMem : ∀ k, (∃ cv : ConstantVal .anon, env.find? k = some (.ctorInfo cv 0 0) ∧
      cv.levelParams = [] ∧ cv.type = .const D []) → M.cval k oneLvG ∈ˢ DS := by
    rintro k ⟨cv, hfk, -, htk⟩
    obtain ⟨T, hT, hm⟩ := mem_key M hfk oneLvG (fun _ => empty)
    simp only [ConstantInfo.toConstantVal, htk] at hT
    rwa [(den_const0 hfD hDl).mp hT] at hm
  let n := ks.length
  have hn : n = ks.length := rfl
  let Mot : V := lamR 1 DS (fun _ => univ 0)
  let B : V := eqv (empty : V) empty
  let Amin : List V := (List.range n).map fun j => if j = j₁ then B else empty
  have hAl : Amin.length = n := by simp [Amin]
  have hreg : regime oneLvG m1.pw = 1 := by simp [regime, hpw]
  have hMot : Mot ∈ˢ piR (regime oneLvG m1.pw) DS
      (fun _ => univ (Level.eval oneLvG (.param p))) := by
    rw [hreg]; exact lamR_mem fun _ _ => univ_mem_univ 0
  have hMotA : ∀ k, (∃ cv : ConstantVal .anon, env.find? k = some (.ctorInfo cv 0 0) ∧
      cv.levelParams = [] ∧ cv.type = .const D []) → app Mot (M.cval k oneLvG) = univ 0 :=
    fun k hk => app_lamR_pos (by decide) (hctorMem k hk)
  have hAm : ∀ A ∈ Amin, A ∈ˢ (univ 0 : V) := by
    intro A hA
    simp only [Amin, List.mem_map] at hA
    obtain ⟨j, -, rfl⟩ := hA
    split
    · exact eqv_mem_univ _ _
    · exact empty_mem_univ 0
  let C : KExpr := .forallE (.const D []) (.app (.bvar (n + 1)) (.bvar 0)) m4
  have hfit : ∀ K, K ∈ˢ DS →
      Fits M.cval env oneLvG (fun _ => empty) cvr.type (Mot :: Amin ++ [K])
        (push K (pushAll (Mot :: Amin) (fun _ => empty))) (.app (.bvar (n + 1)) (.bvar 0)) := by
    intro K hK
    have hmin := fits_minors_g (φ := oneLvG) (ρ := fun _ => empty) M hMotA ks 0 tbs [] Amin C
      hE.ctors htbs rfl hAl hAm
    have hsnoc := fits_snoc hmin (D := .const D []) (Bk := .app (.bvar (n + 1)) (.bvar 0))
      (m := m4) rfl (hDD _) hK
    have e : pushAll [Mot] (fun _ => (empty : V)) = push Mot (fun _ => empty) := by
      rw [show [Mot] = ([] : List V) ++ [Mot] from rfl, pushAll_snoc, pushAll_nil]
    rw [e] at hsnoc
    rw [hty]
    exact .cons (Denotes.pi (A := DS) (B := fun _ => univ (Level.eval oneLvG (.param p)))
      (hDD _) (fun _ _ => .sort) (fun h => absurd h (by rw [hreg]; decide))) hMot hsnoc
  have htyT : cvr.type = piTele ((.forallE (.const D []) (.sort (.param p)) m1, m0) :: tbs) C := by
    rw [hty]; rfl
  have htbl : tbs.length = n := by
    have := congrArg List.length htbs
    simpa [minorDomsG_length] using this
  have hpb : piBody (n + 1) cvr.type = C := by
    rw [htyT]
    have := piBody_piTele ((.forallE (.const D []) (.sort (.param p)) m1, m0) :: tbs) C
    simpa [htbl] using this
  have hrule : ∀ (j : Nat) (k : KKey), ks[j]? = some k →
      (Mot :: Amin ++ [M.cval k oneLvG]).foldl app (M.cval kr oneLvG) =
        if j = j₁ then B else empty := by
    intro j k hj
    have hjl : j < n := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨rl, hrl, hc, bs, hbs, hbsm⟩ := hrules j k hj
    obtain ⟨cv, hfk, hlk, htk⟩ := hE.ctors k (List.mem_of_getElem? hj)
    have hF := hfit _ (hctorMem k ⟨cv, hfk, hlk, htk⟩)
    obtain ⟨X, hX, hfold⟩ := flatIota_noLevels (ψ := oneLvG) M M.iota_rule hcv hf htyT
      (by simp [htbl, hn]) (krl := rl) (List.mem_of_getElem? hrl) (by rw [hc]; exact hfk) hlk
      (by rw [htk]; rfl) hbs (by rw [hbsm, List.map_cons, htbs]) (by omega : n - 1 - j < n + 1)
      hF (by simp [hAl, hn]) hpb rfl (by rw [hlk]; rfl) (by rw [hc]; simp [hAl, hn])
    rw [hfold]
    have htake : (Mot :: Amin ++ [M.cval k oneLvG]).take (ks.length + 1) = Mot :: Amin := by
      rw [show (Mot :: Amin ++ [M.cval k oneLvG]) = (Mot :: Amin) ++ [M.cval k oneLvG] from rfl]
      rw [List.take_left' (by simp [hAl, hn])]
    rw [htake, List.getElem?_reverse (by simp [hAl, hn]; omega)] at hX
    have hi : (Mot :: Amin).length - 1 - (ks.length - 1 - j) = j + 1 := by
      simp [hAl, hn]; omega
    rw [hi] at hX
    have hget : (Mot :: Amin)[j + 1]? = some (if j = j₁ then B else empty) := by
      simp [Amin, hjl]
    rw [hget, Option.some.injEq] at hX
    exact hX.symm
  have hr1 := hrule j₁ k₁ h₁
  have hr2 := hrule j₂ k₂ h₂
  simp only [↓reduceIte] at hr1
  have hne' : ¬ (j₂ = j₁) := fun h => hne h.symm
  simp only [hne', ↓reduceIte] at hr2
  have hBe : B = empty := by rw [← hr1, heq1, hr2]
  have hpt : (pt : V) ∈ˢ B := pt_mem_eqv_self _
  rw [hBe] at hpt
  exact not_mem_empty _ hpt

/-- **Enumeration denotation injectivity**: if `ks[j₁]? = some k₁` and `ks[j₂]? = some k₂` denote
the same set `X` in `M : Model V env`, then `j₁ = j₂`. -/
theorem enum_denotes_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) {D : KKey} {ks : List KKey} {kr : KKey}
    (hE : EnumRecStoredG env D ks kr)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {j₁ j₂ : Nat} {k₁ k₂ : KKey} {X : V}
    (h₁ : ks[j₁]? = some k₁) (h₂ : ks[j₂]? = some k₂)
    (hd₁ : Denotes M.cval env φ ρ (.const k₁ []) X)
    (hd₂ : Denotes M.cval env φ ρ (.const k₂ []) X) :
    j₁ = j₂ := by
  by_cases hEq : j₁ = j₂
  · exact hEq
  · obtain ⟨cv1, hf1, hl1, _⟩ := hE.ctors k₁ (List.mem_of_getElem? h₁)
    obtain ⟨cv2, hf2, hl2, _⟩ := hE.ctors k₂ (List.mem_of_getElem? h₂)
    have e1 := (den_const0 hf1 (by simp [ConstantInfo.toConstantVal, hl1])).mp hd₁
    have e2 := (den_const0 hf2 (by simp [ConstantInfo.toConstantVal, hl2])).mp hd₂
    exact absurd (e1.symm.trans e2) (enum_ctor_ne_g M hE hEq h₁ h₂ φ)

end Injectivity

/-! ## Part C: Forward Simulation `Ix → IxCC.Src` on the Terminating CBV Fragment (S1-02) -/

section ForwardSim

/-- CBV termination witness at a `Nat` result: `Src.run p k root xs` terminates with a value whose
readback is some canonical natural number. -/
def ReturnsNat (p : Program) (root : CId) (xs : List Value) : Prop :=
  ∃ (k : Nat) (v : Value) (m : Nat),
    IxCC.Src.run p k root xs = .ok v ∧ IxCC.Src.readbackAll p v = some (.nat m)

/-- CBV termination witness at an enumeration result `D`: `Src.run p k root xs` terminates with a
canonical field-less constructor whose tag passes `ResultTag` and names a listed constructor of `D`. -/
def ReturnsEnum (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId)
    (D root : CId) (xs : List Value) : Prop :=
  ∃ (k : Nat) (v : Value) (j : Nat) (eo : KExpr),
    IxCC.Src.run p k root xs = .ok v ∧
    IxCC.Src.readbackAll p v = some (.ctor j []) ∧
    ResultTag p env κ (· ∈ Sl) (.enum D) (.ctor j []) ∧
    FoObs p κ (.enum D) (.ctor j []) eo

/-- **Forward simulation `Ix → IxCC.Src` (`Nat`, from `Denotes`)**: if `p` passes `groundCheckWPP`
on `selEnv`, terminates on `xs` returning some canonical `Nat` (`ReturnsNat`), and in a non-vacuous
model `M : Model V env` the kernel application `mkAppN (κ root) es` denotes the same set as `litE n`,
then `Src.run` evaluates to `some (.nat n)`. -/
theorem src_forward_of_denotes_nat {V : Type w} [SetTheory V] {env : KEnv} (M : Model V env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root : CId} {args : List FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args .nat)
    (hN : NatBasis env) (hRec : NatRecStoredG env)
    {xs : List Value} {es : List KExpr} (hA : FoArgs p κ args xs es)
    (hterm : ReturnsNat p root xs)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {n : Nat} {X : V}
    (hApp : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X)
    (hLit : Denotes M.cval env φ ρ (litE n) X) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧ IxCC.Src.readbackAll p v = some (.nat n) := by
  obtain ⟨k, v, m, hrun, hrb⟩ := hterm
  have hden_m : Denotes M.cval env φ ρ (litE m) X :=
    rootSound_678AGpWPP_of_check (M := M) hchk hnc hld hinst hhr hR hA hrun hrb trivial
      (.nat m) φ ρ X hApp
  have hmn : m = n := nat_denotes_inj M hN hRec hden_m hLit
  subst hmn
  exact ⟨k, v, hrun, hrb⟩

/-- **Forward simulation `Ix → IxCC.Src` (`Nat`, from `DefEq`, S1-02 + S1-09)**: if `p` passes
`groundCheckWPP`, terminates with a canonical `Nat` (`ReturnsNat`), `env` has a strong model
`sm : StrongModel V env`, and the closed well-typed kernel term `mkAppN (κ root) es` is
definitionally equal to `litE n`, then `Src.run` produces `some (.nat n)`. -/
theorem src_forward_of_defEq_nat {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root : CId} {args : List FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args .nat)
    (hN : NatBasis env) (hRec : NatRecStoredG env)
    {xs : List Value} {es : List KExpr} (hA : FoArgs p κ args xs es)
    (hterm : ReturnsNat p root xs)
    {n : Nat} {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 (Expr.mkAppN (.const (κ root) []) es) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 (litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 (Expr.mkAppN (.const (κ root) []) es) (litE n)) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧ IxCC.Src.readbackAll p v = some (.nat n) := by
  have hcl₂ : ClosedExpr (litE n : KExpr) := ⟨rfl, rfl⟩
  obtain ⟨X, hApp, hLit⟩ :=
    defEq_denotes_exists sm hcl₁ hcl₂ hi₁ hi₂ hde (fun _ => 0) (fun _ => empty)
  exact src_forward_of_denotes_nat sm.model hchk hnc hld hinst hhr hR hN hRec hA hterm hApp hLit

/-- Executable `isDefEqCore` variant of `src_forward_of_defEq_nat`. -/
theorem src_forward_of_isDefEqCore_nat {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root : CId} {args : List FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args .nat)
    (hN : NatBasis env) (hRec : NatRecStoredG env)
    {xs : List Value} {es : List KExpr} (hA : FoArgs p κ args xs es)
    (hterm : ReturnsNat p root xs)
    {n fuel₁ fuel₂ fuel : Nat} {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.inferTypeCore .verified env fuel₁ 0
      (Expr.mkAppN (.const (κ root) []) es) = .ok t₁)
    (hi₂ : Ix.Kernel.inferTypeCore .verified env fuel₂ 0 (litE n) = .ok t₂)
    (hde : Ix.Kernel.isDefEqCore .verified env fuel 0
      (Expr.mkAppN (.const (κ root) []) es) (litE n) = .ok true) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧ IxCC.Src.readbackAll p v = some (.nat n) :=
  src_forward_of_defEq_nat sm hchk hnc hld hinst hhr hR hN hRec hA hterm hcl₁
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₁)
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₂)
    (Ix.Kernel.Rules.isDefEqCore_bridge hde)

/-- **Forward simulation `Ix → Lazify(IxCC.Src)` (`Nat`)**: composes `src_forward_of_defEq_nat`
with `IxCC.Src.Lazify.run_lazify_forward_readbackAll`. -/
theorem src_forward_lazify_of_defEq_nat {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} (keys : List IxCC.Src.TermKey)
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root : CId} {args : List FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args .nat)
    (hN : NatBasis env) (hRec : NatRecStoredG env)
    {xs : List Value} {es : List KExpr} (hA : FoArgs p κ args xs es)
    (hterm : ReturnsNat p root xs)
    {n : Nat} {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 (Expr.mkAppN (.const (κ root) []) es) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 (litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 (Expr.mkAppN (.const (κ root) []) es) (litE n)) :
    ∃ k v, IxCC.Src.run (IxCC.Src.Lazify.run p keys) k root xs = .ok v ∧
      IxCC.Src.readbackAll (IxCC.Src.Lazify.run p keys) v = some (.nat n) := by
  obtain ⟨k, v, hrun, hrb⟩ :=
    src_forward_of_defEq_nat sm hchk hnc hld hinst hhr hR hN hRec hA hterm hcl₁ hi₁ hi₂ hde
  exact IxCC.Src.Lazify.run_lazify_forward_readbackAll p keys hrun hrb

/-- **Forward simulation `Ix → IxCC.Src` (canonical enumeration, from `Denotes`)**: if `p` passes
`groundCheckWPP`, terminates returning a canonical constructor of enumeration `D` (`ReturnsEnum`),
`env` stores `D`'s recursor `kr` over constructor keys `cs.map κ`, and in `M : Model V env` the
kernel term `mkAppN (κ root) es` denotes the same set as constructor `cs[j]? = some c`, then
`Src.run` evaluates to `some (.ctor j [])`. -/
theorem src_forward_of_denotes_enum {V : Type w} [SetTheory V] {env : KEnv} (M : Model V env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root D : CId} {args : List FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args (.enum D))
    {safe : Bool} {ty : Term} {cs : List CId} {kr : KKey}
    (hdD : p.decl? D = some (.induct safe 0 0 0 ty cs))
    (hERec : EnumRecStoredG env (κ D) (cs.map κ) kr)
    {xs : List Value} {es : List KExpr} (hA : FoArgs p κ args xs es)
    (hterm : ReturnsEnum p (selEnv p env κ Sl) κ Sl D root xs)
    {j : Nat} {c : CId} (hj : cs[j]? = some c)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {X : V}
    (hApp : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X)
    (hCtor : Denotes M.cval env φ ρ (.const (κ c) []) X) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧ IxCC.Src.readbackAll p v = some (.ctor j []) := by
  obtain ⟨k, v, j', eo, hrun, hrb, hRT, hO⟩ := hterm
  have hden_eo : Denotes M.cval env φ ρ eo X :=
    rootSound_678AGpWPP_of_check (M := M) hchk hnc hld hinst hhr hR hA hrun hrb hRT hO φ ρ X hApp
  cases hO with
  | @enum _ c' _ safe' cs' ty' hdD' hcs' =>
    rw [hdD] at hdD'
    injection hdD' with hdD''
    injection hdD'' with _ _ _ _ _ hcsEq
    subst hcsEq
    have h1 : (cs.map κ)[j']? = some (κ c') := by simp [List.getElem?_map, hcs']
    have h2 : (cs.map κ)[j]? = some (κ c) := by simp [List.getElem?_map, hj]
    have hjeq : j' = j := enum_denotes_inj M hERec h1 h2 hden_eo hCtor
    subst hjeq
    exact ⟨k, v, hrun, hrb⟩

/-- **Forward simulation `Ix → IxCC.Src` (canonical enumeration, from `DefEq`, S1-02 + S1-09)**. -/
theorem src_forward_of_defEq_enum {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root D : CId} {args : List FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args (.enum D))
    {safe : Bool} {ty : Term} {cs : List CId} {kr : KKey}
    (hdD : p.decl? D = some (.induct safe 0 0 0 ty cs))
    (hERec : EnumRecStoredG env (κ D) (cs.map κ) kr)
    {xs : List Value} {es : List KExpr} (hA : FoArgs p κ args xs es)
    (hterm : ReturnsEnum p (selEnv p env κ Sl) κ Sl D root xs)
    {j : Nat} {c : CId} (hj : cs[j]? = some c) {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 (Expr.mkAppN (.const (κ root) []) es) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 (.const (κ c) []) t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 (Expr.mkAppN (.const (κ root) []) es) (.const (κ c) [])) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧ IxCC.Src.readbackAll p v = some (.ctor j []) := by
  have hcl₂ : ClosedExpr (.const (κ c) []) := ⟨rfl, rfl⟩
  obtain ⟨X, hApp, hCtor⟩ :=
    defEq_denotes_exists sm hcl₁ hcl₂ hi₁ hi₂ hde (fun _ => 0) (fun _ => empty)
  exact src_forward_of_denotes_enum sm.model hchk hnc hld hinst hhr hR hdD hERec hA hterm hj
    hApp hCtor

/-- **Forward simulation `Ix → Lazify(IxCC.Src)` (canonical enumeration)**. -/
theorem src_forward_lazify_of_defEq_enum {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} (keys : List IxCC.Src.TermKey)
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root D : CId} {args : List FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args (.enum D))
    {safe : Bool} {ty : Term} {cs : List CId} {kr : KKey}
    (hdD : p.decl? D = some (.induct safe 0 0 0 ty cs))
    (hERec : EnumRecStoredG env (κ D) (cs.map κ) kr)
    {xs : List Value} {es : List KExpr} (hA : FoArgs p κ args xs es)
    (hterm : ReturnsEnum p (selEnv p env κ Sl) κ Sl D root xs)
    {j : Nat} {c : CId} (hj : cs[j]? = some c) {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 (Expr.mkAppN (.const (κ root) []) es) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 (.const (κ c) []) t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 (Expr.mkAppN (.const (κ root) []) es) (.const (κ c) [])) :
    ∃ k v, IxCC.Src.run (IxCC.Src.Lazify.run p keys) k root xs = .ok v ∧
      IxCC.Src.readbackAll (IxCC.Src.Lazify.run p keys) v = some (.ctor j []) := by
  obtain ⟨k, v, hrun, hrb⟩ :=
    src_forward_of_defEq_enum sm hchk hnc hld hinst hhr hR hdD hERec hA hterm hj hcl₁ hi₁ hi₂ hde
  exact IxCC.Src.Lazify.run_lazify_forward_readbackAll p keys hrun hrb

end ForwardSim

/-! ## Part E: Decidable Total-CBV Grounding Fragment (`cbvGroundFragmentB`, S1-02)

Packages the decidable checks that isolate the safe, opaque-free, shape-certified CBV grounding
fragment: `groundCheckWPP` (grounding soundness over every `Ix.Kernel.Model`), `SrcShape.certOk`
+ `SrcShape.natRootOk` / `SrcShape.structRootOk` (progress: never stuck and never trapping at any
clock), and absence of `opaqueByValue` allowlisted opaques on `Sl`. -/

section CbvGroundFragment

/-- Decidable check for the `Nat`-root CBV grounding fragment (`S1-02`): checks `groundCheckWPP`
on `(p, env, κ, lpsOf, ann, Sl)`, shape certificate validity (`IxCC.SrcShape.certOk p sc`),
`Nat` root arity/result (`IxCC.SrcShape.natRootOk p sc r n`), and that no constant in `Sl` is
evaluated as an allowlisted `opaqueByValue`. -/
def cbvGroundFragmentB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (sc : IxCC.SrcShape.Cert) (r n : Nat) : Bool :=
  groundCheckWPP p env κ lpsOf ann Sl &&
  IxCC.SrcShape.certOk p sc &&
  IxCC.SrcShape.natRootOk p sc r n &&
  Sl.all (fun c => !p.table.isOpaqueByValue c)

/-- General structured-root version of `cbvGroundFragmentB` (`S1-02`): replaces `natRootOk` with
`IxCC.SrcShape.structRootOk p sc r argTys retTy` for arbitrary structured argument/result shapes. -/
def cbvGroundFragmentStructB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (sc : IxCC.SrcShape.Cert) (r : Nat)
    (argTys : List IxCC.Shape.Shape) (retTy : IxCC.Shape.Shape) : Bool :=
  groundCheckWPP p env κ lpsOf ann Sl &&
  IxCC.SrcShape.certOk p sc &&
  IxCC.SrcShape.structRootOk p sc r argTys retTy &&
  Sl.all (fun c => !p.table.isOpaqueByValue c)

/-- `cbvGroundFragmentB` implies `cbvGroundFragmentStructB` at `List.replicate n .nat → .nat`. -/
theorem cbvGroundFragmentB_imp_struct {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {sc : IxCC.SrcShape.Cert} {r n : Nat}
    (h : cbvGroundFragmentB p env κ lpsOf ann Sl sc r n = true) :
    cbvGroundFragmentStructB p env κ lpsOf ann Sl sc r (List.replicate n .nat) .nat = true := by
  unfold cbvGroundFragmentB at h
  unfold cbvGroundFragmentStructB
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, IxCC.SrcShape.natRootOk_imp_structRootOk h.1.2⟩, h.2⟩

/-- Specification of `cbvGroundFragmentStructB`: extracts `groundCheckWPP = true`, `certOk = true`,
`structRootOk = true`, absence of `opaqueByValue` on `Sl`, and progress (never stuck / never trap)
at every clock `k` for every shape-valid structured argument tuple `args`. -/
theorem cbvGroundFragmentStructB_spec {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {sc : IxCC.SrcShape.Cert} {r : Nat} {argTys : List IxCC.Shape.Shape} {retTy : IxCC.Shape.Shape}
    (h : cbvGroundFragmentStructB p env κ lpsOf ann Sl sc r argTys retTy = true) :
    groundCheckWPP p env κ lpsOf ann Sl = true ∧
    IxCC.SrcShape.certOk p sc = true ∧
    IxCC.SrcShape.structRootOk p sc r argTys retTy = true ∧
    (∀ c ∈ Sl, p.table.isOpaqueByValue c = false) ∧
    (∃ addr c, p.roots[r]? = some (addr, c) ∧
      ∀ (args : List Value), IxCC.SrcShape.argsOk p sc args argTys →
        ∀ k, IxCC.Src.run p k c args ≠ .stuck ∧ IxCC.Src.run p k c args ≠ .trap) := by
  unfold cbvGroundFragmentStructB at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hchk, hcert⟩, hroot⟩, hopaq⟩ := h
  obtain ⟨addr, c, hrc, hinst⟩ := IxCC.SrcShape.structRootOk_spec hroot
  exact ⟨hchk, hcert, hroot, hopaq,
    ⟨addr, c, hrc, fun args hargs k =>
      IxCC.SrcShape.neverStuck_structured_checked hcert hinst hargs k⟩⟩

/-- Specification of `cbvGroundFragmentB` (`S1-02`): extracts `groundCheckWPP = true`,
`certOk = true`, `natRootOk = true`, absence of `opaqueByValue` on `Sl`, unviewed `Src.run`
never-stuck / never-trap at every clock for every `n`-tuple of `Nat` literals, AND viewed
`IxCC.Progress.NeverStuck` / `NeverWrong` on any `Recheck.Front` whose source program is `p`. -/
theorem cbvGroundFragmentB_spec {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {sc : IxCC.SrcShape.Cert} {r n : Nat}
    (h : cbvGroundFragmentB p env κ lpsOf ann Sl sc r n = true) :
    groundCheckWPP p env κ lpsOf ann Sl = true ∧
    IxCC.SrcShape.certOk p sc = true ∧
    IxCC.SrcShape.natRootOk p sc r n = true ∧
    (∀ c ∈ Sl, p.table.isOpaqueByValue c = false) ∧
    (∃ addr c, p.roots[r]? = some (addr, c) ∧
      ∀ (ns : List Nat), ns.length = n →
        ∀ k, IxCC.Src.run p k c (ns.map Value.lit) ≠ .stuck ∧
          IxCC.Src.run p k c (ns.map Value.lit) ≠ .trap) ∧
    (∀ (f : IxCC.Recheck.Front), f.src = p →
      ∀ (ns : List Nat), ns.length = n →
        IxCC.Progress.NeverStuck f.source (r, ns) ∧ IxCC.Progress.NeverWrong f.source (r, ns)) := by
  have hs := cbvGroundFragmentStructB_spec (cbvGroundFragmentB_imp_struct h)
  unfold cbvGroundFragmentB at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hchk, hcert⟩, hnat⟩, hopaq⟩ := h
  obtain ⟨_, _, _, _, addr, c, hrc, hrun⟩ := hs
  refine ⟨hchk, hcert, hnat, hopaq, ?_, ?_⟩
  · refine ⟨addr, c, hrc, fun ns hlen k => ?_⟩
    have hargs : IxCC.SrcShape.argsOk p sc (ns.map Value.lit) (List.replicate n .nat) := by
      rw [← hlen]
      exact IxCC.SrcShape.argsOk_lits ns
    exact hrun (ns.map Value.lit) hargs k
  · intro f hf ns hlen
    subst hf
    rw [← hlen] at hnat
    have hnw := IxCC.SrcShape.neverWrong_of_check hcert ns hnat
    exact ⟨hnw.neverStuck, hnw⟩

end CbvGroundFragment

/-! ## Part F: Extended `FoValExt` and `StrLit` Injectivity & Forward Simulation (S1-02 + S1-07)

Extends `nat_denotes_inj`, `enum_denotes_inj`, and the `Nat`/`Enum` forward simulation theorems
to all 7 `FoTyExt` shapes (`nat`, `enum`, `word`, `option`, `pair`, `list`, `byteArray`) via
`RootCheckExt.rootSoundExt_of_check` and to `String` literals via
`StrLit.rootSound_678AGpStrWPP_of_check`. -/

section ExtAndStrForward

/-! ### Closedness helpers for `FoTyExt` / `FoValExt` -/

theorem foTyExt_closed (sch : ExtSchema) (κ : CId → KKey) :
    ∀ t : FoTyExt, ClosedExpr (t.kexpr sch κ)
  | .nat | .enum _ | .word _ | .byteArray => ⟨rfl, rfl⟩
  | .option t => by
    have ht := foTyExt_closed sch κ t
    exact ⟨by simp [FoTyExt.kexpr, Expr.hasFvar, ht.1],
      by simp [FoTyExt.kexpr, Expr.looseBVarsBounded, ht.2]⟩
  | .pair a b => by
    have ha := foTyExt_closed sch κ a
    have hb := foTyExt_closed sch κ b
    exact ⟨by simp [FoTyExt.kexpr, Expr.hasFvar, ha.1, hb.1],
      by simp [FoTyExt.kexpr, Expr.looseBVarsBounded, ha.2, hb.2]⟩
  | .list t => by
    have ht := foTyExt_closed sch κ t
    exact ⟨by simp [FoTyExt.kexpr, Expr.hasFvar, ht.1],
      by simp [FoTyExt.kexpr, Expr.looseBVarsBounded, ht.2]⟩
  | .array t => by
    have ht := foTyExt_closed sch κ t
    exact ⟨by simp [FoTyExt.kexpr, Expr.hasFvar, ht.1],
      by simp [FoTyExt.kexpr, Expr.looseBVarsBounded, ht.2]⟩

theorem foValExt_closed {p : Program} {sch : ExtSchema} {κ : CId → KKey} :
    ∀ {t : FoTyExt} {v : Value} {e : KExpr},
      FoValExt p sch κ t v e → ClosedExpr e
  | _, _, _, .nat _ => ⟨rfl, rfl⟩
  | _, _, _, .enum _ _ => ⟨rfl, rfl⟩
  | _, _, _, .word _ _ => ⟨rfl, rfl⟩
  | _, _, _, .optionNone (t := t) _ => by
    have ht := foTyExt_closed sch κ t
    exact ⟨by simp [Expr.hasFvar, ht.1], by simp [Expr.looseBVarsBounded, ht.2]⟩
  | _, _, _, .optionSome (t := t) _ hv => by
    have ht := foTyExt_closed sch κ t
    have he := foValExt_closed hv
    exact ⟨by simp [Expr.hasFvar, ht.1, he.1], by simp [Expr.looseBVarsBounded, ht.2, he.2]⟩
  | _, _, _, .pair (a := a) (b := b) _ _ hva hvb => by
    have ha := foTyExt_closed sch κ a
    have hb := foTyExt_closed sch κ b
    have hea := foValExt_closed hva
    have heb := foValExt_closed hvb
    exact ⟨by simp [Expr.hasFvar, ha.1, hb.1, hea.1, heb.1],
      by simp [Expr.looseBVarsBounded, ha.2, hb.2, hea.2, heb.2]⟩
  | _, _, _, .listNil (t := t) _ => by
    have ht := foTyExt_closed sch κ t
    exact ⟨by simp [Expr.hasFvar, ht.1], by simp [Expr.looseBVarsBounded, ht.2]⟩
  | _, _, _, .listCons (t := t) _ hvh hvt => by
    have ht := foTyExt_closed sch κ t
    have heh := foValExt_closed hvh
    have het := foValExt_closed hvt
    exact ⟨by simp [Expr.hasFvar, ht.1, heh.1, het.1],
      by simp [Expr.looseBVarsBounded, ht.2, heh.2, het.2]⟩
  | _, _, _, .byteArray _ hL => by
    have heL := foValExt_closed hL
    exact ⟨by simp [Expr.hasFvar, heL.1], by simp [Expr.looseBVarsBounded, heL.2]⟩

/-! ### Constructor separation and injectivity for `Word`, `Option`, `Prod`, `List`, `ByteArray` -/

/-- Projection-table entry for a 1-field monomorphic structure (`UIntN` / `ByteArray`). -/
structure MonoStructProjStored (env : KEnv) (kTy kCtor : KKey) : Prop where
  ind : ∃ (cv : ConstantVal .anon) (caps : IndCaps .anon),
    env.find? kTy = some (.indInfo cv caps)
  ctor : ∃ cv : ConstantVal .anon,
    env.find? kCtor = some (.ctorInfo cv 0 1)
  proj0 : ∃ e : ProjEntry .anon,
    env.findProj? kTy 0 = some e ∧ e.ctor = kCtor ∧
    e.numParams = 0 ∧ e.numFields = 1 ∧ ∀ ψ, Level.eval ψ e.structSort ≠ 0

/-- Stored word injectivity bundle for width `w`. -/
structure WordInjStored (env : KEnv) (sch : ExtSchema) (κ : CId → KKey) (w : WordWidth) : Prop where
  natRec : NatRecStoredG env
  eqBasis : EqBasis env
  stored : ∃ (tk : TowKeys) (ta : TowAux) (kThm kR kS : KKey),
    BridgeStored env tk w.bits w.size kThm kR kS ∧
    TowerStored env tk ta ∧
    tk.ofNat = κ (sch.word w).ofNat ∧
    MonoStructProjStored env (κ (sch.word w).ind) tk.u

/-- **Word tower injectivity**: `towV` is injective on `[0, w.size)` in every `Model V env`
with `NatRecStoredG`, `BridgeStored`, `TowerStored`, and the `UIntN` projection entry. -/
theorem word_towV_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env) (hRec : NatRecStoredG env)
    {kTy : KKey} {tk : TowKeys} {ta : TowAux} {W S : Nat} {kThm kR kS : KKey}
    (hB : BridgeStored env tk W S kThm kR kS) (hT : TowerStored env tk ta)
    (hU : MonoStructProjStored env kTy tk.u)
    (φ : LevelParam → Nat) {n₁ n₂ : Nat} (hn₁ : n₁ < S) (hn₂ : n₂ < S)
    (heq : towV M tk W S φ n₁ = towV M tk W S φ n₂) :
    n₁ = n₂ := by
  have hPC : ProjCtor M := projCtor_of_projLaw M.proj_law
  obtain ⟨cvUI, capsUI, hfUI⟩ := hU.ind
  obtain ⟨eU, hpU, hcU, hnpU, hnfU, hssU⟩ := hU.proj0
  obtain ⟨cvBV, capsBV, _, _, hfBV, _, _, _, _⟩ := hT.bv
  obtain ⟨eBV, hpBV, hcBV, hnpBV, hnfBV, _, hssBV⟩ := hT.bvProj
  obtain ⟨cvFin, capsFin, _, _, hfFin, _, _, _, _⟩ := hT.fin
  obtain ⟨_, _, hpFinAll⟩ := hT.finProj
  obtain ⟨eFin, hpFin, hcFin, hnpFin, hnfFin, _, hssFin⟩ := hpFinAll 0 (by decide)
  have hExtract : ∀ {n : Nat}, n < S →
      projVal M.cval ta.fin 0 eFin
        (projVal M.cval ta.bv 0 eBV
          (projVal M.cval kTy 0 eU (towV M tk W S φ n))) = litSet M φ n := by
    intro n hn
    obtain ⟨cvU, cvB, cvF, hfU, hfB, hfF, ⟨σF, RF, hFitF⟩, ⟨σB, RB, hFitB⟩, ⟨σU, RU, hFitU⟩⟩ :=
      tow_fits M hacc hN M.graded hB hT φ hn
    have h1 : projVal M.cval kTy 0 eU (towV M tk W S φ n) = towB M tk W S φ n := by
      have h := hPC kTy 0 eU cvU 0 1 cvUI capsUI φ (fun _ => empty) σU RU [] [towB M tk W S φ n]
        (towB M tk W S φ n) hpU (by rw [hcU]; exact hfU) hfUI (hssU φ) rfl rfl hFitU rfl
      simpa [towV_eq, hcU] using h
    have h2 : projVal M.cval ta.bv 0 eBV (towB M tk W S φ n) = towF M tk S φ n := by
      have h := hPC ta.bv 0 eBV cvB 1 1 cvBV capsBV φ (fun _ => empty) σB RB [litSet M φ W]
        [towF M tk S φ n] (towF M tk S φ n) hpBV (by rw [hcBV]; exact hfB) hfBV (hssBV φ)
        rfl rfl hFitB rfl
      simpa [towB, hcBV] using h
    have h3 : projVal M.cval ta.fin 0 eFin (towF M tk S φ n) = litSet M φ n := by
      have h := hPC ta.fin 0 eFin cvF 1 2 cvFin capsFin φ (fun _ => empty) σF RF [litSet M φ S]
        [litSet M φ n, pt] (litSet M φ n) hpFin (by rw [hcFin]; exact hfF) hfFin (hssFin φ)
        rfl rfl hFitF rfl
      simpa [towF, hcFin] using h
    rw [h1, h2, h3]
  have hLitEq : litSet M φ n₁ = litSet M φ n₂ := by
    rw [← hExtract hn₁, ← hExtract hn₂, heq]
  exact litSet_inj_rec_g M hN hRec φ hLitEq

/-- Stored injectivity bundle for `Option`. -/
structure OptionInjStored (env : KEnv) (os : OptionSchema) (κ : CId → KKey) : Prop where
  noneCtorInfo : ∃ (cv : ConstantVal .anon) (u : LevelParam),
    env.find? (κ os.noneCtor) = some (.ctorInfo cv 1 0) ∧ cv.levelParams = [u]
  someCtorInfo : ∃ (cv : ConstantVal .anon) (u : LevelParam),
    env.find? (κ os.someCtor) = some (.ctorInfo cv 1 1) ∧ cv.levelParams = [u]
  canon : ∃ oc : OptionCanonKeys, OptionCanonStored env os κ oc

theorem optionInjStored_of_resFacts {env : KEnv} {os : OptionSchema} {κ : CId → KKey}
    {lpsOf : CId → List Nat} (h : OptionResFacts env os κ lpsOf) :
    OptionInjStored env os κ :=
  ⟨let ⟨cv, u, hf, hl, _⟩ := h.noneCtorInfo; ⟨cv, u, hf, hl⟩,
   let ⟨cv, u, hf, hl, _⟩ := h.someCtorInfo; ⟨cv, u, hf, hl⟩,
   h.canon⟩

/-- **`Option` constructor separation and injectivity**: in every `Model V env` storing
`OptionTypeStored` and `OptionInjStored`, `Option.none A ≠ Option.some A x` and
`Option.some A x = Option.some A y → x = y` for every `A ∈ˢ univ 1`. -/
theorem option_ctor_sep {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) {os : OptionSchema} {κ : CId → KKey}
    (hOT : OptionTypeStored env κ os) (hOI : OptionInjStored env os κ)
    {A : V} (hA1 : A ∈ˢ (univ 1 : V)) :
    (∀ x, x ∈ˢ A →
      app (M.cval (κ os.noneCtor) (fun _ => 0)) A ≠
        app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) x) ∧
    (∀ x y, x ∈ˢ A → y ∈ˢ A →
      app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) x =
        app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) y → x = y) := by
  have hcv : CvalParams M := M.cval_params
  obtain ⟨ciI, uI, _, hfI, hlpI, htyI⟩ := hOT.ind
  obtain ⟨ciN, uN, _, hfN', hlpN', htyN⟩ := hOT.noneCtor
  obtain ⟨ciS, uS, _, _, hfS', hlpS', htyS⟩ := hOT.someCtor
  obtain ⟨cvN, uN0, hfN, hlN0⟩ := hOI.noneCtorInfo
  obtain ⟨cvS, uS0, hfS, hlS0⟩ := hOI.someCtorInfo
  rw [hfN] at hfN'; cases hfN'
  rw [hfS] at hfS'; cases hfS'
  simp only [ConstantInfo.toConstantVal, hlN0, List.cons.injEq, and_true] at hlpN'
  simp only [ConstantInfo.toConstantVal, hlS0, List.cons.injEq, and_true] at hlpS'
  subst hlpN'; subst hlpS'
  obtain ⟨oc, hOC⟩ := hOI.canon
  obtain ⟨cvr, uM, uA, krlNone, krlSome, m1, m2, m3, m4, m5, mm, ms1, bsNone, bsSome,
    hfRec, hlpRec, hneMA, htyRec, hNoneCtor, hNoneNf, hNoneCmp, hNoneRhs, hNoneLen, hNoneReg,
    hSomeCtor, hSomeNf, hSomeCmp, hSomeRhs, hSomeLen, _, hSomeReg, hmmR, hms1R⟩ := hOC.recStored
  let φR : LevelParam → Nat := fun q => if q == uM then 1 else 0
  have hφRM : φR uM = 1 := by simp [φR]
  have hφRA : φR uA = 0 := by simp [φR, hneMA.symm]
  have hreg_of : ∀ pw : PropWhen, pw.holds φR = false → regime φR pw = 1 := fun pw hp => by
    simp [regime, hp]
  let OptA : V := app (M.cval (κ os.ind) (fun _ => 0)) A
  let NoneV : V := app (M.cval (κ os.noneCtor) (fun _ => 0)) A
  have hNoneMem : NoneV ∈ˢ OptA := by
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfN (fun _ => 0) (fun _ => empty)
    rw [htyN] at hTpi
    obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi (by rw [den_sort]; simp [Level.eval]) hm hA1
    have hB' : Denotes M.cval env (fun _ => 0) (push A (fun _ => empty))
        (.app (.const (κ os.ind) [.param uN0]) (.bvar 0)) OptA :=
      .app (den_const_p0 hcv hfI hlpI) .bvar
    rwa [Denotes_functional hB hB'] at hmem
  have hSomeMem : ∀ {a : V}, a ∈ˢ A →
      app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a ∈ˢ OptA := by
    intro a ha
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfS (fun _ => 0) (fun _ => empty)
    rw [htyS] at hTpi
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi (by rw [den_sort]; simp [Level.eval]) hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 ha
    have hB2' : Denotes M.cval env (fun _ => 0) (push a (push A (fun _ => empty)))
        (.app (.const (κ os.ind) [.param uS0]) (.bvar 1)) OptA :=
      .app (den_const_p0 hcv hfI hlpI) (den_bvar.mpr rfl)
    rwa [Denotes_functional hB2 hB2'] at hm2
  have hpbRec : piBody 4 cvr.type =
      .forallE (optAppK os κ (.param uA) 3) (.app (.bvar 3) (.bvar 0)) m5 := by
    rw [htyRec]; rfl
  have hdomRec : (optAppK os κ (.param uA) 3).getAppFn = .const (κ os.ind) [.param uA] := rfl
  have hOA : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = A →
      Denotes M.cval env φR ρ' (optAppK os κ (.param uA) i) OptA := fun i ρ' hi =>
    .app (den_const_paramA hcv hneMA hfI hlpI) (den_bvar.mpr hi.symm)
  have hRules : ∀ (MotV ZV SV : V),
      MotV ∈ˢ piR 1 OptA (fun _ => univ 1) →
      ZV ∈ˢ app MotV NoneV →
      SV ∈ˢ piR 1 A (fun a => app MotV (app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a)) →
      [A, MotV, ZV, SV, NoneV].foldl app (M.cval oc.optRec φR) = ZV ∧
      ∀ a, a ∈ˢ A →
        [A, MotV, ZV, SV, app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a].foldl app
          (M.cval oc.optRec φR) = app SV a := by
    intro MotV ZV SV hMotV hZV hSV
    have hFitR : ∀ {X : V}, X ∈ˢ OptA →
        Fits M.cval env φR (fun _ => empty) cvr.type [A, MotV, ZV, SV, X]
          (push X (push SV (push ZV (push MotV (push A (fun _ => empty))))))
          (.app (.bvar 3) (.bvar 0)) := by
      intro X hX
      have hD1 : Denotes M.cval env φR (push A (fun _ => empty))
          (.forallE (optAppK os κ (.param uA) 0) (.sort (.param uM)) mm)
          (piR 1 OptA (fun _ => univ 1)) := by
        have hr := hreg_of mm.pw hmmR
        refine den_pi.mpr ⟨OptA, fun _ => univ 1, hOA 0 _ rfl,
          fun _ _ => by rw [den_sort]; simp [Level.eval, hφRM],
          (fun h => by rw [hr] at h; cases h), by rw [hr]⟩
      have hD2 : Denotes M.cval env φR (push MotV (push A (fun _ => empty)))
          (.app (.bvar 0) (optNoneAppK os κ (.param uA) 1)) (app MotV NoneV) :=
        .app .bvar (.app (den_const_paramA hcv hneMA hfN
          (show (ConstantInfo.ctorInfo cvN 1 0).toConstantVal.levelParams = [uN0] from hlN0)) .bvar)
      have hD3 : Denotes M.cval env φR (push ZV (push MotV (push A (fun _ => empty))))
          (.forallE (.bvar 2) (.app (.bvar 2) (optSomeAppK os κ (.param uA) 3 (.bvar 0))) ms1)
          (piR 1 A fun a => app MotV (app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a)) := by
        have hr := hreg_of ms1.pw hms1R
        refine den_pi.mpr ⟨A, _, .bvar, fun a _ =>
          .app .bvar (.app (.app (den_const_paramA hcv hneMA hfS
            (show (ConstantInfo.ctorInfo cvS 1 1).toConstantVal.levelParams = [uS0] from hlS0)) .bvar)
            .bvar),
          (fun h => by rw [hr] at h; cases h), by rw [hr]; rfl⟩
      rw [htyRec]
      exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA1
        (.cons hD1 hMotV (.cons hD2 hZV (.cons hD3 hSV (.cons (hOA 3 _ rfl) hX .nil))))
    refine ⟨?_, fun a ha => ?_⟩
    · have hFitK : Fits M.cval env φR (fun _ => empty)
          (cvN.type.instantiateLevelParams cvN.levelParams [.param uA]) [A]
          (push A (fun _ => empty)) (optAppK os κ (.param uA) 0) := by
        simp only [ConstantInfo.toConstantVal] at htyN
        rw [htyN, hlN0]
        have hsub : Level.subst [uN0] [.param uA] (.param uN0) = .param uA := by
          simp [Level.subst, Level.subst.go]
        have hsub1 : Level.subst [uN0] [.param uA] (.succ (.param uN0)) = .succ (.param uA) := by
          simp [Level.subst, Level.subst.go]
        simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil, hsub, hsub1]
        exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA1 .nil
      have hKK : Denotes M.cval env φR (fun _ => empty) (.const krlNone.ctor [.param uA])
          (M.cval (κ os.noneCtor) (fun _ => 0)) := by
        rw [hNoneCtor]
        exact den_const_paramA hcv hneMA hfN
          (show (ConstantInfo.ctorInfo cvN 1 0).toConstantVal.levelParams = [uN0] from hlN0)
      obtain ⟨_, Y, _, hY, hEqY, _⟩ := paramsBlindIotaG (nP := 1) (nF := 0) M M.iota_rule
        hfRec (List.mem_cons_self ..) hNoneCmp
        (by rw [hNoneCtor]; exact hfN) hNoneRhs (by omega)
        (fun bm hbm => by rw [hreg_of _ (hNoneReg bm hbm)]; decide)
        (hFitR hNoneMem) rfl hpbRec hdomRec hKK hFitK rfl (by simp [NoneV])
      have hYe : Y = ZV := by simpa [pushAll, push] using den_bvar.mp hY
      rw [hEqY, hYe]
    · have hFitK : Fits M.cval env φR (fun _ => empty)
          (cvS.type.instantiateLevelParams cvS.levelParams [.param uA]) [A, a]
          (push a (push A (fun _ => empty))) (optAppK os κ (.param uA) 1) := by
        simp only [ConstantInfo.toConstantVal] at htyS
        rw [htyS, hlS0]
        have hsub : Level.subst [uS0] [.param uA] (.param uS0) = .param uA := by
          simp [Level.subst, Level.subst.go]
        have hsub1 : Level.subst [uS0] [.param uA] (.succ (.param uS0)) = .succ (.param uA) := by
          simp [Level.subst, Level.subst.go]
        simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil, hsub, hsub1]
        exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA1 (.cons .bvar ha .nil)
      have hKK : Denotes M.cval env φR (fun _ => empty) (.const krlSome.ctor [.param uA])
          (M.cval (κ os.someCtor) (fun _ => 0)) := by
        rw [hSomeCtor]
        exact den_const_paramA hcv hneMA hfS
          (show (ConstantInfo.ctorInfo cvS 1 1).toConstantVal.levelParams = [uS0] from hlS0)
      obtain ⟨_, Y, _, hY, hEqY, _⟩ := paramsBlindIotaG (nP := 1) (nF := 1) M M.iota_rule
        hfRec (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hSomeCmp
        (by rw [hSomeCtor]; exact hfS) hSomeRhs (by omega)
        (fun bm hbm => by rw [hreg_of _ (hSomeReg bm hbm)]; decide)
        (hFitR (hSomeMem ha)) rfl hpbRec hdomRec hKK hFitK rfl (by simp)
      have hBodyD : Denotes M.cval env φR (pushAll [A, MotV, ZV, SV, a] (fun _ => empty))
          (.app (.bvar 1) (.bvar 0)) (app SV a) := by
        simp only [pushAll_cons, pushAll_nil]
        exact .app .bvar .bvar
      have hYe : Y = app SV a := Denotes_functional hY hBodyD
      rw [hEqY, hYe]
  refine ⟨fun x hx heq => ?_, fun x y hx hy heq => ?_⟩
  · let MotV : V := lamR 1 OptA (fun _ => univ 0)
    let B : V := eqv (empty : V) empty
    let SV : V := lamR 1 A (fun _ => B)
    have hMa : ∀ {z : V}, z ∈ˢ OptA → app MotV z = univ 0 :=
      fun hz => app_lamR_pos (by decide) hz
    have hMotM : MotV ∈ˢ piR 1 OptA (fun _ => univ 1) := lamR_mem fun _ _ => univ_mem_univ 0
    have hZM : (empty : V) ∈ˢ app MotV NoneV := by rw [hMa hNoneMem]; exact empty_mem_univ 0
    have hSM : SV ∈ˢ piR 1 A (fun a => app MotV (app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a)) :=
      lamR_mem fun a ha => by rw [hMa (hSomeMem ha)]; exact eqv_mem_univ _ _
    obtain ⟨hN_eq, hS_eq⟩ := hRules MotV empty SV hMotM hZM hSM
    have hSx := hS_eq x hx
    rw [app_lamR_pos (by decide) hx] at hSx
    have hEB : (empty : V) = B := by
      rw [← hN_eq]
      change [A, MotV, empty, SV, app (M.cval (κ os.noneCtor) (fun _ => 0)) A].foldl app
        (M.cval oc.optRec φR) = B
      rw [heq, hSx]
    have hpt : (pt : V) ∈ˢ B := pt_mem_eqv_self _
    rw [← hEB] at hpt
    exact not_mem_empty _ hpt
  · let MotV : V := lamR 1 OptA (fun _ => A)
    let SV : V := lamR 1 A (fun a => a)
    have hMa : ∀ {z : V}, z ∈ˢ OptA → app MotV z = A :=
      fun hz => app_lamR_pos (by decide) hz
    have hMotM : MotV ∈ˢ piR 1 OptA (fun _ => univ 1) := lamR_mem fun _ _ => hA1
    have hZM : x ∈ˢ app MotV NoneV := by rw [hMa hNoneMem]; exact hx
    have hSM : SV ∈ˢ piR 1 A (fun a => app MotV (app (app (M.cval (κ os.someCtor) (fun _ => 0)) A) a)) :=
      lamR_mem fun a ha => by rw [hMa (hSomeMem ha)]; exact ha
    obtain ⟨-, hS_eq⟩ := hRules MotV x SV hMotM hZM hSM
    have h1 := hS_eq x hx
    have h2 := hS_eq y hy
    rw [app_lamR_pos (by decide) hx] at h1
    rw [app_lamR_pos (by decide) hy] at h2
    rw [← h1, heq, h2]

/-- Stored injectivity bundle for `Prod` (directly extractable from `PairResFacts`). -/
structure PairInjStored (env : KEnv) (ps : PairSchema) (κ : CId → KKey) : Prop where
  indInfo : ∃ (cvI : ConstantVal .anon) (capsI : IndCaps .anon),
    env.find? (κ ps.ind) = some (.indInfo cvI capsI)
  mkCtorInfo : ∃ (cvM : ConstantVal .anon) (u v : LevelParam),
    env.find? (κ ps.mkCtor) = some (.ctorInfo cvM 2 2) ∧ cvM.levelParams = [u, v]
  proj0 : ∃ e0 : ProjEntry .anon,
    env.findProj? (κ ps.ind) 0 = some e0 ∧
    e0.ctor = κ ps.mkCtor ∧ e0.numParams = 2 ∧ e0.numFields = 2 ∧
    Level.eval (Level.substFn (fun _ => 0) e0.levelParams [.zero, .zero]) e0.structSort ≠ 0
  proj1 : ∃ e1 : ProjEntry .anon,
    env.findProj? (κ ps.ind) 1 = some e1 ∧
    e1.ctor = κ ps.mkCtor ∧ e1.numParams = 2 ∧ e1.numFields = 2 ∧
    Level.eval (Level.substFn (fun _ => 0) e1.levelParams [.zero, .zero]) e1.structSort ≠ 0

theorem pairInjStored_of_resFacts {env : KEnv} {ps : PairSchema} {κ : CId → KKey}
    {lpsOf : CId → List Nat} (h : PairResFacts env ps κ lpsOf) :
    PairInjStored env ps κ :=
  ⟨h.indInfo,
   let ⟨cvM, u, v, hf, hl, _⟩ := h.mkCtorInfo; ⟨cvM, u, v, hf, hl⟩,
   let ⟨e0, hp, hc, hnp, hnf, _, hss, _⟩ := h.proj0; ⟨e0, hp, hc, hnp, hnf, hss⟩,
   let ⟨e1, hp, hc, hnp, hnf, _, hss, _⟩ := h.proj1; ⟨e1, hp, hc, hnp, hnf, hss⟩⟩

/-- **`Prod.mk` injectivity**: in every `Model V env` storing `PairTypeStored` and `PairInjStored`,
`Prod.mk Ta Tb Xa₁ Xb₁ = Prod.mk Ta Tb Xa₂ Xb₂ → Xa₁ = Xa₂ ∧ Xb₁ = Xb₂`. -/
theorem pair_ctor_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) {ps : PairSchema} {κ : CId → KKey}
    (hPT : PairTypeStored env κ ps) (hPI : PairInjStored env ps κ)
    {Ta Tb Xa₁ Xb₁ Xa₂ Xb₂ : V}
    (hTaU : Ta ∈ˢ (univ 1 : V)) (hTbU : Tb ∈ˢ (univ 1 : V))
    (hXa₁ : Xa₁ ∈ˢ Ta) (hXb₁ : Xb₁ ∈ˢ Tb) (hXa₂ : Xa₂ ∈ˢ Ta) (hXb₂ : Xb₂ ∈ˢ Tb)
    (heq : app (app (app (app (M.cval (κ ps.mkCtor) (fun _ => 0)) Ta) Tb) Xa₁) Xb₁ =
      app (app (app (app (M.cval (κ ps.mkCtor) (fun _ => 0)) Ta) Tb) Xa₂) Xb₂) :
    Xa₁ = Xa₂ ∧ Xb₁ = Xb₂ := by
  have hcv : CvalParams M := M.cval_params
  obtain ⟨ciI, uI, vI, _, _, _, hfI, hlI, _, _⟩ := hPT.ind
  obtain ⟨ciM, uM, vM, _, _, _, _, hfM, hlM, htyM⟩ := hPT.mkCtor
  obtain ⟨cvI, capsI, hfI'⟩ := hPI.indInfo
  obtain ⟨cvM, uM', vM', hfM', hlM'⟩ := hPI.mkCtorInfo
  obtain ⟨e0, hp0, hc0, hnp0, hnf0, hss0⟩ := hPI.proj0
  obtain ⟨e1, hp1, hc1, hnp1, hnf1, hss1⟩ := hPI.proj1
  rw [hfI] at hfI'; cases hfI'
  rw [hfM] at hfM'; cases hfM'
  simp only [ConstantInfo.toConstantVal] at hlI hlM htyM
  rw [hlM'] at hlM
  simp only [List.cons.injEq, and_true] at hlM
  obtain ⟨rfl, rfl⟩ := hlM
  obtain ⟨hlp0, cvC0, hfC0, _, -, hlaw0⟩ := M.proj_law (κ ps.ind) 0 e0 cvI capsI hp0 hfI
  obtain ⟨hlp1, cvC1, hfC1, _, -, hlaw1⟩ := M.proj_law (κ ps.ind) 1 e1 cvI capsI hp1 hfI
  rw [hc0, hnp0, hnf0, hfM] at hfC0; cases hfC0
  rw [hc1, hnp1, hnf1, hfM] at hfC1; cases hfC1
  have hFT : Denotes M.cval env (fun _ => 0) (fun _ => empty)
      (.const (κ ps.ind) [.zero, .zero]) (M.cval (κ ps.ind) (fun _ => 0)) :=
    (den_const_zero2 (u := uI) (v := vI) hcv hfI
      (by simpa [ConstantInfo.toConstantVal] using hlI)).mpr rfl
  have hKC : Denotes M.cval env (fun _ => 0) (fun _ => empty)
      (.const (κ ps.mkCtor) [.zero, .zero]) (M.cval (κ ps.mkCtor) (fun _ => 0)) :=
    (den_const_zero2 (u := uM') (v := vM') hcv hfM
      (by simpa [ConstantInfo.toConstantVal] using hlM')).mpr rfl
  have hlen0 : ([Level.zero, Level.zero] : List Level).length = e0.levelParams.length := by
    rw [← hlp0, hlI]; rfl
  have hlen1 : ([Level.zero, Level.zero] : List Level).length = e1.levelParams.length := by
    rw [← hlp1, hlI]; rfl
  obtain ⟨hproj0, _⟩ := hlaw0 [.zero, .zero] (fun _ => 0) (fun _ => empty)
    (M.cval (κ ps.ind) (fun _ => 0)) (M.cval (κ ps.mkCtor) (fun _ => 0))
    hlen0 hFT (by rw [hc0]; exact hKC)
  obtain ⟨hproj1, _⟩ := hlaw1 [.zero, .zero] (fun _ => 0) (fun _ => empty)
    (M.cval (κ ps.ind) (fun _ => 0)) (M.cval (κ ps.mkCtor) (fun _ => 0))
    hlen1 hFT (by rw [hc1]; exact hKC)
  have hmkFit : ∀ {Xa Xb : V}, Xa ∈ˢ Ta → Xb ∈ˢ Tb →
      Fits M.cval env (fun _ => 0) (fun _ => empty)
        (cvM.type.instantiateLevelParams cvM.levelParams [.zero, .zero])
        [Ta, Tb, Xa, Xb]
        (push Xb (push Xa (push Tb (push Ta (fun _ => empty)))))
        (.app (.app (.const (κ ps.ind) [.zero, .zero]) (.bvar 3)) (.bvar 2)) := by
    intro Xa Xb hXa hXb
    rw [htyM, hlM']
    have hu : Level.subst [uM', vM'] [.zero, .zero] (.param uM') = .zero := by
      simp [Level.subst, Level.subst.go]
    have hv : Level.subst [uM', vM'] [.zero, .zero] (.param vM') = .zero := by
      by_cases hne : uM' = vM'
      · subst hne; simp [Level.subst, Level.subst.go]
      · simp [Level.subst, Level.subst.go, hne]
    have hu1 : Level.subst [uM', vM'] [.zero, .zero] (.succ (.param uM')) = .succ .zero := by
      simp [Level.subst, Level.subst.go]
    have hv1 : Level.subst [uM', vM'] [.zero, .zero] (.succ (.param vM')) = .succ .zero := by
      by_cases hne : uM' = vM'
      · subst hne; simp [Level.subst, Level.subst.go]
      · simp [Level.subst, Level.subst.go, hne]
    simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil, hu, hv, hu1, hv1]
    exact .cons (by rw [den_sort]; rfl) hTaU
      (.cons (by rw [den_sort]; rfl) hTbU
        (.cons (den_bvar.mpr rfl) hXa (.cons (den_bvar.mpr rfl) hXb .nil)))
  have hp0_1 : projVal M.cval (κ ps.ind) 0 e0
      (app (app (app (app (M.cval (κ ps.mkCtor) (fun _ => 0)) Ta) Tb) Xa₁) Xb₁) = Xa₁ := by
    have h := hproj0 (fun h => absurd h hss0) _ _ [Ta, Tb, Xa₁, Xb₁] (by rw [hnp0, hnf0]; rfl)
      (hmkFit hXa₁ hXb₁)
    simpa [hnp0] using h
  have hp0_2 : projVal M.cval (κ ps.ind) 0 e0
      (app (app (app (app (M.cval (κ ps.mkCtor) (fun _ => 0)) Ta) Tb) Xa₂) Xb₂) = Xa₂ := by
    have h := hproj0 (fun h => absurd h hss0) _ _ [Ta, Tb, Xa₂, Xb₂] (by rw [hnp0, hnf0]; rfl)
      (hmkFit hXa₂ hXb₂)
    simpa [hnp0] using h
  have hp1_1 : projVal M.cval (κ ps.ind) 1 e1
      (app (app (app (app (M.cval (κ ps.mkCtor) (fun _ => 0)) Ta) Tb) Xa₁) Xb₁) = Xb₁ := by
    have h := hproj1 (fun h => absurd h hss1) _ _ [Ta, Tb, Xa₁, Xb₁] (by rw [hnp1, hnf1]; rfl)
      (hmkFit hXa₁ hXb₁)
    simpa [hnp1] using h
  have hp1_2 : projVal M.cval (κ ps.ind) 1 e1
      (app (app (app (app (M.cval (κ ps.mkCtor) (fun _ => 0)) Ta) Tb) Xa₂) Xb₂) = Xb₂ := by
    have h := hproj1 (fun h => absurd h hss1) _ _ [Ta, Tb, Xa₂, Xb₂] (by rw [hnp1, hnf1]; rfl)
      (hmkFit hXa₂ hXb₂)
    simpa [hnp1] using h
  exact ⟨by rw [← hp0_1, ← hp0_2, heq], by rw [← hp1_1, ← hp1_2, heq]⟩

/-- Stored injectivity bundle for `List` (at canonical role keys `listName`/`listNilName`/`listConsName`). -/
structure ListInjStored (env : KEnv) : Prop where
  listBasis : ListBasis env
  listNilCtor : ∃ (cv : ConstantVal .anon) (u : LevelParam),
    env.find? listNilName = some (.ctorInfo cv 1 0) ∧ cv.levelParams = [u]
  listConsCtor : ∃ (cv : ConstantVal .anon) (u : LevelParam),
    env.find? listConsName = some (.ctorInfo cv 1 2) ∧ cv.levelParams = [u]
  canon : ∃ lc : ListCanonKeys, ListCanonStored env lc

/-- **`List` constructor separation and injectivity**: in every `Model V env` storing
`ListInjStored`, `List.nil A ≠ List.cons A h t` and
`List.cons A h₁ t₁ = List.cons A h₂ t₂ → h₁ = h₂ ∧ t₁ = t₂` for every `A ∈ˢ univ 1`. -/
theorem list_ctor_sep {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hLI : ListInjStored env)
    {A : V} (hA1 : A ∈ˢ (univ 1 : V)) :
    (∀ h t, h ∈ˢ A → t ∈ˢ app (M.cval listName (fun _ => 0)) A →
      app (M.cval listNilName (fun _ => 0)) A ≠
        app (app (app (M.cval listConsName (fun _ => 0)) A) h) t) ∧
    (∀ h₁ t₁ h₂ t₂, h₁ ∈ˢ A → t₁ ∈ˢ app (M.cval listName (fun _ => 0)) A →
      h₂ ∈ˢ A → t₂ ∈ˢ app (M.cval listName (fun _ => 0)) A →
      app (app (app (M.cval listConsName (fun _ => 0)) A) h₁) t₁ =
        app (app (app (M.cval listConsName (fun _ => 0)) A) h₂) t₂ → h₁ = h₂ ∧ t₁ = t₂) := by
  have hcv : CvalParams M := M.cval_params
  obtain ⟨ciL, pL, _, hfL, hlpL, _⟩ := hLI.listBasis.list
  obtain ⟨ciN, pN, _, hfN', hlpN', htyN⟩ := hLI.listBasis.listNil
  obtain ⟨ciK, pK, _, _, _, hfK', hlpK', htyK⟩ := hLI.listBasis.listCons
  obtain ⟨cvN, uN0, hfN, hlN0⟩ := hLI.listNilCtor
  obtain ⟨cvK, uK0, hfK, hlK0⟩ := hLI.listConsCtor
  rw [hfN] at hfN'; cases hfN'
  rw [hfK] at hfK'; cases hfK'
  simp only [ConstantInfo.toConstantVal, hlN0, List.cons.injEq, and_true] at hlpN'
  simp only [ConstantInfo.toConstantVal, hlK0, List.cons.injEq, and_true] at hlpK'
  subst hlpN'; subst hlpK'
  obtain ⟨lc, hLC⟩ := hLI.canon
  obtain ⟨cvr, uM, uA, krlNil, krlCons, m1, m2, m3, m4, m5, mm, mc1, mc2, mc3, bsNil, bsCons,
    hfRec, hlpRec, hneMA, htyRec, hNilCtor, hNilNf, hNilCmp, hNilRhs, hNilLen, hNilReg,
    hConsCtor, hConsNf, hConsCmp, hConsRhs, hConsLen, _, _, hConsReg,
    hmmR, hmc1R, hmc2R, hmc3R⟩ := hLC.recStored
  let φR : LevelParam → Nat := fun q => if q == uM then 1 else 0
  have hφRM : φR uM = 1 := by simp [φR]
  have hφRA : φR uA = 0 := by simp [φR, hneMA.symm]
  have hreg_of : ∀ pw : PropWhen, pw.holds φR = false → regime φR pw = 1 := fun pw hp => by
    simp [regime, hp]
  let ListA : V := app (M.cval listName (fun _ => 0)) A
  have hListA1 : ListA ∈ˢ (univ 1 : V) := listA_mem_univ1 M hLI.listBasis hA1
  let NilV : V := app (M.cval listNilName (fun _ => 0)) A
  have hNilMem : NilV ∈ˢ ListA := listSet_mem M hcv hLI.listBasis hA1 (xs := []) (by simp)
  have hConsMem : ∀ {h t : V}, h ∈ˢ A → t ∈ˢ ListA →
      app (app (app (M.cval listConsName (fun _ => 0)) A) h) t ∈ˢ ListA := by
    intro h t hh ht
    obtain ⟨T, hT, hm⟩ := mem_key M hfK (fun _ => 0) (fun _ => empty)
    rw [htyK] at hT
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
        (.sort (.succ (.param uK0))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT hU hm hA1
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hh
    have hLD1 : Denotes M.cval env (fun _ => 0) (push h (push A (fun _ => empty)))
        (.app (.const listName [.param uK0]) (.bvar 1)) ListA :=
      .app (den_const_p0 hcv hfL hlpL) .bvar
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 hLD1 hm2 ht
    have hLD2 : Denotes M.cval env (fun _ => 0) (push t (push h (push A (fun _ => empty))))
        (.app (.const listName [.param uK0]) (.bvar 2)) ListA :=
      .app (den_const_p0 hcv hfL hlpL) .bvar
    rwa [Denotes_functional hB3 hLD2] at hm3
  have hRecSelf : ∀ ρ', Denotes M.cval env φR ρ'
      (.const lc.listRec [.param uM, .param uA]) (M.cval lc.listRec φR) := fun ρ' => by
    have hc := Denotes.const (cval := M.cval) (env := env) (φ := φR) (ρ := ρ')
      (us := [.param uM, .param uA]) hfRec (by simp [ConstantInfo.toConstantVal, hlpRec])
    have heq : M.cval lc.listRec (Level.substFn φR cvr.levelParams [.param uM, .param uA]) =
        M.cval lc.listRec φR :=
      hcv lc.listRec (.recInfo cvr 4 4 [krlNil, krlCons]) hfRec _ _ fun q hq => by
        simp only [ConstantInfo.toConstantVal, hlpRec, List.mem_cons, List.mem_nil_iff,
          or_false] at hq
        rw [hlpRec]
        rcases hq with rfl | rfl
        · simp [Level.substFn, Level.eval]
        · simp [Level.substFn, Level.eval, hneMA]
    simpa [ConstantInfo.toConstantVal, heq] using hc
  have hpbRec : piBody 4 cvr.type =
      .forallE (listAppK (.param uA) 3) (.app (.bvar 3) (.bvar 0)) m5 := by
    rw [htyRec]; rfl
  have hdomRec : (listAppK (.param uA) 3).getAppFn = .const listName [.param uA] := rfl
  have hLA : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = A →
      Denotes M.cval env φR ρ' (listAppK (.param uA) i) ListA := fun i ρ' hi =>
    .app (den_const_paramA hcv hneMA hfL hlpL) (den_bvar.mpr hi.symm)
  have hRules : ∀ (MotV ZV CV : V),
      MotV ∈ˢ piR 1 ListA (fun _ => univ 1) →
      ZV ∈ˢ app MotV NilV →
      CV ∈ˢ (piR 1 A fun h => piR 1 ListA fun t => piR 1 (app MotV t) fun _ =>
        app MotV (app (app (app (M.cval listConsName (fun _ => 0)) A) h) t)) →
      [A, MotV, ZV, CV, NilV].foldl app (M.cval lc.listRec φR) = ZV ∧
      (∀ t, t ∈ˢ ListA → [A, MotV, ZV, CV, t].foldl app (M.cval lc.listRec φR) ∈ˢ app MotV t) ∧
      (∀ h t, h ∈ˢ A → t ∈ˢ ListA →
        [A, MotV, ZV, CV, app (app (app (M.cval listConsName (fun _ => 0)) A) h) t].foldl app
          (M.cval lc.listRec φR) =
          app (app (app CV h) t) ([A, MotV, ZV, CV, t].foldl app (M.cval lc.listRec φR))) := by
    intro MotV ZV CV hMotV hZV hCV
    have hFitR : ∀ {X : V}, X ∈ˢ ListA →
        Fits M.cval env φR (fun _ => empty) cvr.type [A, MotV, ZV, CV, X]
          (push X (push CV (push ZV (push MotV (push A (fun _ => empty))))))
          (.app (.bvar 3) (.bvar 0)) := by
      intro X hX
      have hD1 : Denotes M.cval env φR (push A (fun _ => empty))
          (.forallE (listAppK (.param uA) 0) (.sort (.param uM)) mm)
          (piR 1 ListA (fun _ => univ 1)) := by
        have hr := hreg_of mm.pw hmmR
        refine den_pi.mpr ⟨ListA, fun _ => univ 1, hLA 0 _ rfl,
          fun _ _ => by rw [den_sort]; simp [Level.eval, hφRM],
          (fun h => by rw [hr] at h; cases h), by rw [hr]⟩
      have hD2 : Denotes M.cval env φR (push MotV (push A (fun _ => empty)))
          (.app (.bvar 0) (listNilAppK (.param uA) 1)) (app MotV NilV) :=
        .app .bvar (.app (den_const_paramA hcv hneMA hfN
          (show (ConstantInfo.ctorInfo cvN 1 0).toConstantVal.levelParams = [uN0] from hlN0)) .bvar)
      let ρ3 : BVarIdx → V := push ZV (push MotV (push A (fun _ => empty)))
      have hD3 : Denotes M.cval env φR ρ3
          (.forallE (.bvar 2) (.forallE (listAppK (.param uA) 3)
            (.forallE (.app (.bvar 3) (.bvar 0))
              (.app (.bvar 4) (listConsAppK (.param uA) 5 (.bvar 2) (.bvar 1)))
              mc3) mc2) mc1)
          (piR 1 A fun h => piR 1 ListA fun t => piR 1 (app MotV t) fun _ =>
            app MotV (app (app (app (M.cval listConsName (fun _ => 0)) A) h) t)) := by
        have hr1 := hreg_of mc1.pw hmc1R
        have hr2 := hreg_of mc2.pw hmc2R
        have hr3 := hreg_of mc3.pw hmc3R
        refine den_pi.mpr ⟨A, _, .bvar, fun h _ => ?_,
          (fun h => by rw [hr1] at h; cases h), by rw [hr1]⟩
        refine den_pi.mpr ⟨ListA, _, hLA 3 _ rfl, fun t _ => ?_,
          (fun h => by rw [hr2] at h; cases h), by rw [hr2]⟩
        refine den_pi.mpr ⟨app MotV t, _, .app .bvar .bvar, fun _ _ => ?_,
          (fun h => by rw [hr3] at h; cases h), by rw [hr3]⟩
        exact .app .bvar (.app (.app (.app (den_const_paramA hcv hneMA hfK
          (show (ConstantInfo.ctorInfo cvK 1 2).toConstantVal.levelParams = [uK0] from hlK0))
          .bvar) .bvar) .bvar)
      rw [htyRec]
      exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA1
        (.cons hD1 hMotV (.cons hD2 hZV (.cons hD3 hCV (.cons (hLA 3 _ rfl) hX .nil))))
    refine ⟨?_, ?_, ?_⟩
    · have hFitK : Fits M.cval env φR (fun _ => empty)
          (cvN.type.instantiateLevelParams cvN.levelParams [.param uA]) [A]
          (push A (fun _ => empty)) (listAppK (.param uA) 0) := by
        simp only [ConstantInfo.toConstantVal] at htyN
        rw [htyN, hlN0]
        have hsub : Level.subst [uN0] [.param uA] (.param uN0) = .param uA := by
          simp [Level.subst, Level.subst.go]
        have hsub1 : Level.subst [uN0] [.param uA] (.succ (.param uN0)) = .succ (.param uA) := by
          simp [Level.subst, Level.subst.go]
        simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil, hsub, hsub1]
        exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA1 .nil
      have hKK : Denotes M.cval env φR (fun _ => empty) (.const krlNil.ctor [.param uA])
          (M.cval listNilName (fun _ => 0)) := by
        rw [hNilCtor]
        exact den_const_paramA hcv hneMA hfN
          (show (ConstantInfo.ctorInfo cvN 1 0).toConstantVal.levelParams = [uN0] from hlN0)
      obtain ⟨_, Y, _, hY, hEqY, _⟩ := paramsBlindIotaG (nP := 1) (nF := 0) M M.iota_rule
        hfRec (List.mem_cons_self ..) hNilCmp
        (by rw [hNilCtor]; exact hfN) hNilRhs (by omega)
        (fun bm hbm => by rw [hreg_of _ (hNilReg bm hbm)]; decide)
        (hFitR hNilMem) rfl hpbRec hdomRec hKK hFitK rfl (by simp [NilV])
      have hYe : Y = ZV := by simpa [pushAll, push] using den_bvar.mp hY
      rw [hEqY, hYe]
    · intro t ht
      obtain ⟨T, hT, hm⟩ := mem_key M hfRec φR (fun _ => empty)
      obtain ⟨RR, hRR, hmR⟩ := fits_app_mem (hFitR ht) hT hm
      have hRR' : Denotes M.cval env φR
          (push t (push CV (push ZV (push MotV (push A (fun _ => empty))))))
          (.app (.bvar 3) (.bvar 0)) (app MotV t) := .app .bvar .bvar
      rwa [Denotes_functional hRR hRR'] at hmR
    · intro h t hh ht
      have hFitK : Fits M.cval env φR (fun _ => empty)
          (cvK.type.instantiateLevelParams cvK.levelParams [.param uA]) [A, h, t]
          (push t (push h (push A (fun _ => empty)))) (listAppK (.param uA) 2) := by
        simp only [ConstantInfo.toConstantVal] at htyK
        rw [htyK, hlK0]
        have hsub : Level.subst [uK0] [.param uA] (.param uK0) = .param uA := by
          simp [Level.subst, Level.subst.go]
        have hsub1 : Level.subst [uK0] [.param uA] (.succ (.param uK0)) = .succ (.param uA) := by
          simp [Level.subst, Level.subst.go]
        simp only [Expr.instantiateLevelParams, List.map_cons, List.map_nil, hsub, hsub1]
        exact .cons (by rw [den_sort]; simp [Level.eval, hφRA]) hA1
          (.cons .bvar hh (.cons (hLA 1 _ rfl) ht .nil))
      have hKK : Denotes M.cval env φR (fun _ => empty) (.const krlCons.ctor [.param uA])
          (M.cval listConsName (fun _ => 0)) := by
        rw [hConsCtor]
        exact den_const_paramA hcv hneMA hfK
          (show (ConstantInfo.ctorInfo cvK 1 2).toConstantVal.levelParams = [uK0] from hlK0)
      obtain ⟨_, Y, _, hY, hEqY, _⟩ := paramsBlindIotaG (nP := 1) (nF := 2) M M.iota_rule
        hfRec (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hConsCmp
        (by rw [hConsCtor]; exact hfK) hConsRhs (by omega)
        (fun bm hbm => by rw [hreg_of _ (hConsReg bm hbm)]; decide)
        (hFitR (hConsMem hh ht)) rfl hpbRec hdomRec hKK hFitK rfl (by simp)
      have hBodyD : Denotes M.cval env φR (pushAll [A, MotV, ZV, CV, h, t] (fun _ => empty))
          (Expr.mkAppN (.bvar 2)
            [.bvar 1, .bvar 0,
             Expr.mkAppN (.const lc.listRec [.param uM, .param uA])
               [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 0]])
          (app (app (app CV h) t) ([A, MotV, ZV, CV, t].foldl app (M.cval lc.listRec φR))) := by
        simp only [Expr.mkAppN, List.foldl_cons, List.foldl_nil, pushAll_cons, pushAll_nil]
        exact .app (.app (.app .bvar .bvar) .bvar)
          (.app (.app (.app (.app (.app (hRecSelf _) .bvar) .bvar) .bvar) .bvar) .bvar)
      have hYe := Denotes_functional hY hBodyD
      rw [hEqY, hYe]
  have hAppConst : ∀ {F : V → V} {D : V} {x : V}, x ∈ˢ D → app (lamR 1 D F) x = F x :=
    fun hx => app_lamR_pos (by decide) hx
  refine ⟨fun h t hh ht heq => ?_, fun h₁ t₁ h₂ t₂ hh₁ ht₁ hh₂ ht₂ heq => ⟨?_, ?_⟩⟩
  · let MotV : V := lamR 1 ListA (fun _ => univ 0)
    let B : V := eqv (empty : V) empty
    let CV : V := lamR 1 A fun _ => lamR 1 ListA fun _ => lamR 1 (univ 0) fun _ => B
    have hMa : ∀ {z : V}, z ∈ˢ ListA → app MotV z = univ 0 := fun hz => hAppConst hz
    have hMotM : MotV ∈ˢ piR 1 ListA (fun _ => univ 1) := lamR_mem fun _ _ => univ_mem_univ 0
    have hZM : (empty : V) ∈ˢ app MotV NilV := by rw [hMa hNilMem]; exact empty_mem_univ 0
    have hCM : CV ∈ˢ (piR 1 A fun h' => piR 1 ListA fun t' => piR 1 (app MotV t') fun _ =>
        app MotV (app (app (app (M.cval listConsName (fun _ => 0)) A) h') t')) := by
      refine lamR_mem fun h' hh' => lamR_mem fun t' ht' => ?_
      rw [hMa ht']
      refine lamR_mem fun _ _ => ?_
      rw [hMa (hConsMem hh' ht')]
      exact eqv_mem_univ _ _
    obtain ⟨hN_eq, hMem, hC_eq⟩ := hRules MotV empty CV hMotM hZM hCM
    have hCt := hC_eq h t hh ht
    have hRecMem : [A, MotV, empty, CV, t].foldl app (M.cval lc.listRec φR) ∈ˢ (univ 0 : V) := by
      have := hMem t ht; rwa [hMa ht] at this
    rw [hAppConst hh, hAppConst ht, hAppConst hRecMem] at hCt
    have hEB : (empty : V) = B := by
      rw [← hN_eq]
      change [A, MotV, empty, CV, app (M.cval listNilName (fun _ => 0)) A].foldl app
        (M.cval lc.listRec φR) = B
      rw [heq, hCt]
    have hpt : (pt : V) ∈ˢ B := pt_mem_eqv_self _
    rw [← hEB] at hpt
    exact not_mem_empty _ hpt
  · let MotV : V := lamR 1 ListA (fun _ => A)
    let CV : V := lamR 1 A fun h => lamR 1 ListA fun _ => lamR 1 A fun _ => h
    have hMa : ∀ {z : V}, z ∈ˢ ListA → app MotV z = A := fun hz => hAppConst hz
    have hMotM : MotV ∈ˢ piR 1 ListA (fun _ => univ 1) := lamR_mem fun _ _ => hA1
    have hZM : h₁ ∈ˢ app MotV NilV := by rw [hMa hNilMem]; exact hh₁
    have hCM : CV ∈ˢ (piR 1 A fun h' => piR 1 ListA fun t' => piR 1 (app MotV t') fun _ =>
        app MotV (app (app (app (M.cval listConsName (fun _ => 0)) A) h') t')) := by
      refine lamR_mem fun h' hh' => lamR_mem fun t' ht' => ?_
      rw [hMa ht']
      refine lamR_mem fun _ _ => ?_
      rw [hMa (hConsMem hh' ht')]
      exact hh'
    obtain ⟨-, hMem, hC_eq⟩ := hRules MotV h₁ CV hMotM hZM hCM
    have h1 := hC_eq h₁ t₁ hh₁ ht₁
    have h2 := hC_eq h₂ t₂ hh₂ ht₂
    have hm1 : [A, MotV, h₁, CV, t₁].foldl app (M.cval lc.listRec φR) ∈ˢ A := by
      have := hMem t₁ ht₁; rwa [hMa ht₁] at this
    have hm2 : [A, MotV, h₁, CV, t₂].foldl app (M.cval lc.listRec φR) ∈ˢ A := by
      have := hMem t₂ ht₂; rwa [hMa ht₂] at this
    rw [hAppConst hh₁, hAppConst ht₁, hAppConst hm1] at h1
    rw [hAppConst hh₂, hAppConst ht₂, hAppConst hm2] at h2
    rw [← h1, heq, h2]
  · let MotV : V := lamR 1 ListA (fun _ => ListA)
    let CV : V := lamR 1 A fun _ => lamR 1 ListA fun t => lamR 1 ListA fun _ => t
    have hMa : ∀ {z : V}, z ∈ˢ ListA → app MotV z = ListA := fun hz => hAppConst hz
    have hMotM : MotV ∈ˢ piR 1 ListA (fun _ => univ 1) := lamR_mem fun _ _ => hListA1
    have hZM : t₁ ∈ˢ app MotV NilV := by rw [hMa hNilMem]; exact ht₁
    have hCM : CV ∈ˢ (piR 1 A fun h' => piR 1 ListA fun t' => piR 1 (app MotV t') fun _ =>
        app MotV (app (app (app (M.cval listConsName (fun _ => 0)) A) h') t')) := by
      refine lamR_mem fun h' hh' => lamR_mem fun t' ht' => ?_
      rw [hMa ht']
      refine lamR_mem fun _ _ => ?_
      rw [hMa (hConsMem hh' ht')]
      exact ht'
    obtain ⟨-, hMem, hC_eq⟩ := hRules MotV t₁ CV hMotM hZM hCM
    have h1 := hC_eq h₁ t₁ hh₁ ht₁
    have h2 := hC_eq h₂ t₂ hh₂ ht₂
    have hm1 : [A, MotV, t₁, CV, t₁].foldl app (M.cval lc.listRec φR) ∈ˢ ListA := by
      have := hMem t₁ ht₁; rwa [hMa ht₁] at this
    have hm2 : [A, MotV, t₁, CV, t₂].foldl app (M.cval lc.listRec φR) ∈ˢ ListA := by
      have := hMem t₂ ht₂; rwa [hMa ht₂] at this
    rw [hAppConst hh₁, hAppConst ht₁, hAppConst hm1] at h1
    rw [hAppConst hh₂, hAppConst ht₂, hAppConst hm2] at h2
    rw [← h1, heq, h2]

/-- **`ByteArray.mk (Array.mk UInt8 L)` injectivity** in every `Model V env` storing
`ByteArrayTypeStored`, `ArrayBasis`, `ListBasis`, and `ByteArray`'s projection entry. -/
theorem byteArray_mk_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) {sch : ExtSchema} {κ : CId → KKey} {ak : ArrayKeys}
    (hBA : ByteArrayTypeStored env κ sch.list (sch.word .w8) sch.byteArray)
    (hLB : ListBasis env) (hAB : ArrayBasis env ak)
    (hBP : MonoStructProjStored env (κ sch.byteArray.ind) (κ sch.byteArray.mkCtor))
    (hkL : κ sch.list.ind = listName)
    (hkAM : κ sch.byteArray.arrayMkCtor = ak.arrayMk)
    (φ : LevelParam → Nat) {XL₁ XL₂ : V}
    (hXL₁ : XL₁ ∈ˢ app (M.cval listName (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ))
    (hXL₂ : XL₂ ∈ˢ app (M.cval listName (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ))
    (heq :
      app (M.cval (κ sch.byteArray.mkCtor) φ)
        (app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0))
          (M.cval (κ (sch.word .w8).ind) φ)) XL₁) =
      app (M.cval (κ sch.byteArray.mkCtor) φ)
        (app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0))
          (M.cval (κ (sch.word .w8).ind) φ)) XL₂)) :
    XL₁ = XL₂ := by
  have hcv : CvalParams M := M.cval_params
  have hPC : ProjCtor M := projCtor_of_projLaw M.proj_law
  obtain ⟨ciU8, hfU8, hlU8, htyU8⟩ := hBA.u8.ty
  obtain ⟨ciAI, uAI, _, hfAI, hlAI, _⟩ := hBA.arrayInd
  obtain ⟨ciAM, uAM, _, _, hfAM, hlAM, htyAM⟩ := hBA.arrayMk
  obtain ⟨ciBM, _, hfBM, hlBM, htyBM⟩ := hBA.baMk
  obtain ⟨cvBI, capsBI, hfBI⟩ := hBP.ind
  obtain ⟨cvBM, hfBM'⟩ := hBP.ctor
  obtain ⟨eB, hpB, hcB, hnpB, hnfB, hssB⟩ := hBP.proj0
  rw [hfBM] at hfBM'; cases hfBM'
  let U8S : V := M.cval (κ (sch.word .w8).ind) φ
  have hU8U : U8S ∈ˢ (univ 1 : V) := by
    obtain ⟨T, hT, hm⟩ := mem_key M hfU8 φ (fun _ => empty)
    rw [htyU8] at hT
    simpa [Level.eval] using den_sort.mp hT ▸ hm
  have hArrMem : ∀ {XL : V}, XL ∈ˢ app (M.cval listName (fun _ => 0)) U8S →
      app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0)) U8S) XL ∈ˢ
        app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) U8S := by
    intro XL hXL
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfAM (fun _ => 0) (fun _ => empty)
    rw [htyAM] at hTpi
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
        (.sort (.succ (.param uAM))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi hU hm hU8U
    obtain ⟨ciLI, pLI, _, hfLI, hlLI, _⟩ := hLB.list
    have hDomL : Denotes M.cval env (fun _ => 0) (push U8S (fun _ => empty))
        (.app (.const (κ sch.list.ind) [.param uAM]) (.bvar 0))
        (app (M.cval listName (fun _ => 0)) U8S) := by
      rw [hkL]; exact .app (den_const_p0 hcv hfLI hlLI) .bvar
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hDomL hm1 hXL
    have hCodA : Denotes M.cval env (fun _ => 0) (push XL (push U8S (fun _ => empty)))
        (.app (.const (κ sch.byteArray.arrayInd) [.param uAM]) (.bvar 1))
        (app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) U8S) :=
      .app (den_const_p0 hcv hfAI hlAI) (den_bvar.mpr rfl)
    rwa [Denotes_functional hB2 hCodA] at hm2
  have hProjBA : ∀ {XL : V}, XL ∈ˢ app (M.cval listName (fun _ => 0)) U8S →
      projVal M.cval (κ sch.byteArray.ind) 0 eB
        (app (M.cval (κ sch.byteArray.mkCtor) φ)
          (app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0)) U8S) XL)) =
        app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0)) U8S) XL := by
    intro XL hXL
    have hFit : Fits M.cval env φ (fun _ => empty) cvBM.type
        [app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0)) U8S) XL]
        (push (app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0)) U8S) XL) (fun _ => empty))
        (.const (κ sch.byteArray.ind) []) := by
      simp only [ConstantInfo.toConstantVal] at htyBM
      rw [htyBM]
      exact .cons (.app ((den_const_zero1 hcv hfAI hlAI).mpr rfl)
        ((den_const0 hfU8 hlU8).mpr rfl)) (hArrMem hXL) .nil
    have h := hPC (κ sch.byteArray.ind) 0 eB cvBM 0 1 cvBI capsBI φ (fun _ => empty) _ _
      [] [app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0)) U8S) XL]
      (app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0)) U8S) XL)
      hpB (by rw [hcB]; exact hfBM) hfBI (hssB φ) rfl rfl hFit rfl
    simpa [hcB] using h
  have hArrEq :
      app (app (M.cval ak.arrayMk (fun _ => 0)) U8S) XL₁ =
      app (app (M.cval ak.arrayMk (fun _ => 0)) U8S) XL₂ := by
    rw [← hkAM, ← hProjBA hXL₁, ← hProjBA hXL₂, heq]
  have h1 := toList_mk M hcv hLB hAB hU8U hXL₁
  have h2 := toList_mk M hcv hLB hAB hU8U hXL₂
  rw [← h1, hArrEq, h2]

/-! ### Recursive `ExtInjStored` and `foValExt_denotes_inj` -/

/-- Recursive stored-environment injectivity witness across all 7 `FoTyExt` shapes. -/
def ExtInjStored (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey) : FoTyExt → Prop
  | .nat => NatRecStoredG env
  | .enum D =>
      ∃ (safe : Bool) (ty : Term) (cs : List CId) (kr : KKey),
        p.decl? D = some (.induct safe 0 0 0 ty cs) ∧ EnumRecStoredG env (κ D) (cs.map κ) kr
  | .word w => WordInjStored env sch κ w
  | .option t => OptionInjStored env sch.opt κ ∧ ExtInjStored p env sch κ t
  | .pair a b => PairInjStored env sch.pair κ ∧
      ExtInjStored p env sch κ a ∧ ExtInjStored p env sch κ b
  | .list t =>
      ListInjStored env ∧
      κ sch.list.ind = listName ∧ κ sch.list.nilCtor = listNilName ∧ κ sch.list.consCtor = listConsName ∧
      ExtInjStored p env sch κ t
  | .byteArray =>
      MonoStructProjStored env (κ sch.byteArray.ind) (κ sch.byteArray.mkCtor) ∧
      (∃ ak : ArrayKeys, ArrayBasis env ak ∧ κ sch.byteArray.arrayMkCtor = ak.arrayMk) ∧
      ListInjStored env ∧
      κ sch.list.ind = listName ∧ κ sch.list.nilCtor = listNilName ∧ κ sch.list.consCtor = listConsName ∧
      WordInjStored env sch κ .w8
  | .array _ => False

/-- **Extended first-order denotation injectivity (`foValExt_denotes_inj`, S1-02 + S1-07)**:
in any `Model V env` (with `NatAccel M`), two `FoValExt` values of the same `FoTyExt` that denote
the same set `X` have identical canonical kernel expressions (`e₁ = e₂`) AND identical readback
observations under every relevance predicate `keep` (and identical `Src.Value` on `.nat`, `.enum`,
`.word`). -/
theorem foValExt_denotes_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hacc : NatAccel M)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {S : CId → Prop}
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} :
    ∀ {t : FoTyExt} {v₁ v₂ : Value} {e₁ e₂ : KExpr} {X : V},
      ExtTypeStored p env sch κ S t →
      ExtInjStored p env sch κ t →
      FoValExt p sch κ t v₁ e₁ →
      FoValExt p sch κ t v₂ e₂ →
      Denotes M.cval env φ ρ e₁ X →
      Denotes M.cval env φ ρ e₂ X →
      e₁ = e₂ ∧ ∀ keep, IxCC.Src.readback p keep v₁ = IxCC.Src.readback p keep v₂
  | .nat, _, _, _, _, _, hSt, hRec, .nat n₁, .nat n₂, hd₁, hd₂ => by
    have hmn : n₁ = n₂ := nat_denotes_inj M hSt.1 hRec hd₁ hd₂
    subst hmn
    exact ⟨rfl, fun _ => rfl⟩
  | .enum D, _, _, _, _, _, _, hInj, .enum (i := i₁) (c := c₁) hd₁ hcs₁,
      .enum (i := i₂) (c := c₂) hd₂ hcs₂, hdE₁, hdE₂ => by
    obtain ⟨safe, ty, cs, kr, hdD, hERec⟩ := hInj
    rw [hdD] at hd₁ hd₂
    injection hd₁ with hd₁'; injection hd₁' with _ _ _ _ _ hcsEq₁
    injection hd₂ with hd₂'; injection hd₂' with _ _ _ _ _ hcsEq₂
    subst hcsEq₁; subst hcsEq₂
    have h1 : (cs.map κ)[i₁]? = some (κ c₁) := by simp [List.getElem?_map, hcs₁]
    have h2 : (cs.map κ)[i₂]? = some (κ c₂) := by simp [List.getElem?_map, hcs₂]
    have hij : i₁ = i₂ := enum_denotes_inj M hERec h1 h2 hdE₁ hdE₂
    subst hij
    rw [hcs₁] at hcs₂; cases hcs₂
    exact ⟨rfl, fun _ => rfl⟩
  | .word w, _, _, _, _, _, hSt, hWI, .word (n := n₁) hn₁ hmk₁, .word (n := n₂) hn₂ hmk₂, hd₁, hd₂ => by
    obtain ⟨tk, ta, kThm, kR, kS, hB, hT, hof, hUP⟩ := hWI.stored
    have ht1 := foValExt_word_tow M hacc hWI.eqBasis hSt hB hof hn₁ hmk₁ φ ρ
    have ht2 := foValExt_word_tow M hacc hWI.eqBasis hSt hB hof hn₂ hmk₂ φ ρ
    have heq : towV M tk w.bits w.size φ n₁ = towV M tk w.bits w.size φ n₂ :=
      (Denotes_functional ht1 hd₁).trans (Denotes_functional hd₂ ht2)
    have hn : n₁ = n₂ := word_towV_inj M hacc hSt.1.1 hWI.natRec hB hT hUP φ hn₁ hn₂ heq
    subst hn
    rw [hmk₁] at hmk₂; cases hmk₂
    exact ⟨rfl, fun _ => rfl⟩
  | .option t, _, _, _, _, X, hSt, hInj, hv₁, hv₂, hd₁, hd₂ => by
    obtain ⟨hOT, htSt⟩ := hSt
    obtain ⟨hOI, htInj⟩ := hInj
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M M.cval_params φ htSt
    obtain ⟨hNoneNe, hSomeInj⟩ := option_ctor_sep M hOT hOI hTU
    obtain ⟨ciN, _, _, hfN, hlN, _⟩ := hOT.noneCtor
    obtain ⟨ciS, _, _, _, hfS, hlS, _⟩ := hOT.someCtor
    cases hv₁ with
    | optionNone pα₁ =>
      cases hv₂ with
      | optionNone pα₂ =>
        exact ⟨rfl, fun keep => by simp [IxCC.Src.readback, IxCC.Src.readbackFields]⟩
      | optionSome pα₂ hvb₂ =>
        obtain ⟨Xb, Tb, hXbD, hTbD, hXbMem⟩ := foValExt_denotes M M.cval_params φ ρ htSt hvb₂
        rw [Denotes_functional hTbD (hTD ρ)] at hXbMem
        have h1 : Denotes M.cval env φ ρ (.app (.const (κ sch.opt.noneCtor) [.zero]) (t.kexpr sch κ))
            (app (M.cval (κ sch.opt.noneCtor) (fun _ => 0)) T) :=
          .app ((den_const_zero1 M.cval_params hfN hlN).mpr rfl) (hTD ρ)
        have h2 : Denotes M.cval env φ ρ (.app (.app (.const (κ sch.opt.someCtor) [.zero]) (t.kexpr sch κ)) _)
            (app (app (M.cval (κ sch.opt.someCtor) (fun _ => 0)) T) Xb) :=
          .app (.app ((den_const_zero1 M.cval_params hfS hlS).mpr rfl) (hTD ρ)) hXbD
        have heq := (Denotes_functional h1 hd₁).trans (Denotes_functional hd₂ h2)
        exact absurd heq (hNoneNe Xb hXbMem)
    | optionSome pα₁ hvb₁ =>
      cases hv₂ with
      | optionNone pα₂ =>
        obtain ⟨Xb, Tb, hXbD, hTbD, hXbMem⟩ := foValExt_denotes M M.cval_params φ ρ htSt hvb₁
        rw [Denotes_functional hTbD (hTD ρ)] at hXbMem
        have h1 : Denotes M.cval env φ ρ (.app (.app (.const (κ sch.opt.someCtor) [.zero]) (t.kexpr sch κ)) _)
            (app (app (M.cval (κ sch.opt.someCtor) (fun _ => 0)) T) Xb) :=
          .app (.app ((den_const_zero1 M.cval_params hfS hlS).mpr rfl) (hTD ρ)) hXbD
        have h2 : Denotes M.cval env φ ρ (.app (.const (κ sch.opt.noneCtor) [.zero]) (t.kexpr sch κ))
            (app (M.cval (κ sch.opt.noneCtor) (fun _ => 0)) T) :=
          .app ((den_const_zero1 M.cval_params hfN hlN).mpr rfl) (hTD ρ)
        have heq := (Denotes_functional h2 hd₂).trans (Denotes_functional hd₁ h1)
        exact absurd heq (hNoneNe Xb hXbMem)
      | optionSome pα₂ hvb₂ =>
        obtain ⟨X₁, T₁, hX₁D, hT₁D, hX₁Mem⟩ := foValExt_denotes M M.cval_params φ ρ htSt hvb₁
        obtain ⟨X₂, T₂, hX₂D, hT₂D, hX₂Mem⟩ := foValExt_denotes M M.cval_params φ ρ htSt hvb₂
        rw [Denotes_functional hT₁D (hTD ρ)] at hX₁Mem
        rw [Denotes_functional hT₂D (hTD ρ)] at hX₂Mem
        have h1 : Denotes M.cval env φ ρ (.app (.app (.const (κ sch.opt.someCtor) [.zero]) (t.kexpr sch κ)) _)
            (app (app (M.cval (κ sch.opt.someCtor) (fun _ => 0)) T) X₁) :=
          .app (.app ((den_const_zero1 M.cval_params hfS hlS).mpr rfl) (hTD ρ)) hX₁D
        have h2 : Denotes M.cval env φ ρ (.app (.app (.const (κ sch.opt.someCtor) [.zero]) (t.kexpr sch κ)) _)
            (app (app (M.cval (κ sch.opt.someCtor) (fun _ => 0)) T) X₂) :=
          .app (.app ((den_const_zero1 M.cval_params hfS hlS).mpr rfl) (hTD ρ)) hX₂D
        have hXeq : X₁ = X₂ :=
          hSomeInj X₁ X₂ hX₁Mem hX₂Mem ((Denotes_functional h1 hd₁).trans (Denotes_functional hd₂ h2))
        subst hXeq
        obtain ⟨heq, hrb⟩ := foValExt_denotes_inj M hacc htSt htInj hvb₁ hvb₂ hX₁D hX₂D
        subst heq
        exact ⟨rfl, fun keep => by simp [IxCC.Src.readback, IxCC.Src.readbackFields, hrb keep]⟩
  | .pair a b, _, _, _, _, _, hSt, hInj, .pair _ _ hva₁ hvb₁, .pair _ _ hva₂ hvb₂, hd₁, hd₂ => by
    obtain ⟨hPT, haSt, hbSt⟩ := hSt
    obtain ⟨hPI, haInj, hbInj⟩ := hInj
    obtain ⟨Ta, hTaD, hTaU⟩ := foTyExt_denotes M M.cval_params φ haSt
    obtain ⟨Tb, hTbD, hTbU⟩ := foTyExt_denotes M M.cval_params φ hbSt
    obtain ⟨Xa₁, Ta₁, hXa₁D, hTa₁D, hXa₁Mem⟩ := foValExt_denotes M M.cval_params φ ρ haSt hva₁
    obtain ⟨Xb₁, Tb₁, hXb₁D, hTb₁D, hXb₁Mem⟩ := foValExt_denotes M M.cval_params φ ρ hbSt hvb₁
    obtain ⟨Xa₂, Ta₂, hXa₂D, hTa₂D, hXa₂Mem⟩ := foValExt_denotes M M.cval_params φ ρ haSt hva₂
    obtain ⟨Xb₂, Tb₂, hXb₂D, hTb₂D, hXb₂Mem⟩ := foValExt_denotes M M.cval_params φ ρ hbSt hvb₂
    rw [Denotes_functional hTa₁D (hTaD ρ)] at hXa₁Mem
    rw [Denotes_functional hTb₁D (hTbD ρ)] at hXb₁Mem
    rw [Denotes_functional hTa₂D (hTaD ρ)] at hXa₂Mem
    rw [Denotes_functional hTb₂D (hTbD ρ)] at hXb₂Mem
    obtain ⟨ciM, _, _, _, _, _, _, hfM, hlM, _⟩ := hPT.mkCtor
    have h1 : Denotes M.cval env φ ρ
        (.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) _) _)
        (app (app (app (app (M.cval (κ sch.pair.mkCtor) (fun _ => 0)) Ta) Tb) Xa₁) Xb₁) :=
      .app (.app (.app (.app ((den_const_zero2 M.cval_params hfM hlM).mpr rfl)
        (hTaD ρ)) (hTbD ρ)) hXa₁D) hXb₁D
    have h2 : Denotes M.cval env φ ρ
        (.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) _) _)
        (app (app (app (app (M.cval (κ sch.pair.mkCtor) (fun _ => 0)) Ta) Tb) Xa₂) Xb₂) :=
      .app (.app (.app (.app ((den_const_zero2 M.cval_params hfM hlM).mpr rfl)
        (hTaD ρ)) (hTbD ρ)) hXa₂D) hXb₂D
    obtain ⟨hXaeq, hXbeq⟩ := pair_ctor_inj M hPT hPI hTaU hTbU hXa₁Mem hXb₁Mem hXa₂Mem hXb₂Mem
      ((Denotes_functional h1 hd₁).trans (Denotes_functional hd₂ h2))
    subst hXaeq; subst hXbeq
    obtain ⟨hea, hrba⟩ := foValExt_denotes_inj M hacc haSt haInj hva₁ hva₂ hXa₁D hXa₂D
    obtain ⟨heb, hrbb⟩ := foValExt_denotes_inj M hacc hbSt hbInj hvb₁ hvb₂ hXb₁D hXb₂D
    subst hea; subst heb
    exact ⟨rfl, fun keep => by simp [IxCC.Src.readback, IxCC.Src.readbackFields, hrba keep, hrbb keep]⟩
  | .list t, _, _, _, _, _, hSt, hInj, hv₁, hv₂, hd₁, hd₂ => by
    obtain ⟨hLT, htSt⟩ := hSt
    obtain ⟨hLI, hkI, hkN, hkC, htInj⟩ := hInj
    have hListSt : ExtTypeStored p env sch κ S (.list t) := ⟨hLT, htSt⟩
    have hListInj : ExtInjStored p env sch κ (.list t) := ⟨hLI, hkI, hkN, hkC, htInj⟩
    obtain ⟨T, hTD, hTU⟩ := foTyExt_denotes M M.cval_params φ htSt
    obtain ⟨hNilNe, hConsInj⟩ := list_ctor_sep M hLI hTU
    obtain ⟨ciI, _, _, hfI, hlI, _⟩ := hLT.ind
    obtain ⟨ciN, _, _, hfN, hlN, _⟩ := hLT.nilCtor
    obtain ⟨ciK, _, _, _, _, hfK, hlK, _⟩ := hLT.consCtor
    have hListTD : Denotes M.cval env φ ρ (.app (.const (κ sch.list.ind) [.zero]) (t.kexpr sch κ))
        (app (M.cval listName (fun _ => 0)) T) := by
      rw [← hkI]
      exact .app ((den_const_zero1 M.cval_params hfI hlI).mpr rfl) (hTD ρ)
    cases hv₁ with
    | listNil _ =>
      cases hv₂ with
      | listNil _ =>
        exact ⟨rfl, fun keep => by simp [IxCC.Src.readback, IxCC.Src.readbackFields]⟩
      | @listCons _ _ _ _ eh₂ et₂ hvh₂ hvt₂ =>
        obtain ⟨Xh, Th, hXhD, hThD, hXhMem⟩ := foValExt_denotes M M.cval_params φ ρ htSt hvh₂
        obtain ⟨Xt, TL, hXtD, hTLD, hXtMem⟩ := foValExt_denotes M M.cval_params φ ρ hListSt hvt₂
        rw [Denotes_functional hThD (hTD ρ)] at hXhMem
        rw [Denotes_functional hTLD hListTD] at hXtMem
        have h1 : Denotes M.cval env φ ρ (.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ))
            (app (M.cval listNilName (fun _ => 0)) T) := by
          rw [← hkN]
          exact .app ((den_const_zero1 M.cval_params hfN hlN).mpr rfl) (hTD ρ)
        have h2 : Denotes M.cval env φ ρ
            (.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh₂) et₂)
            (app (app (app (M.cval listConsName (fun _ => 0)) T) Xh) Xt) := by
          rw [← hkC]
          exact .app (.app (.app ((den_const_zero1 M.cval_params hfK hlK).mpr rfl) (hTD ρ)) hXhD) hXtD
        have heq := (Denotes_functional h1 hd₁).trans (Denotes_functional hd₂ h2)
        exact absurd heq (hNilNe Xh Xt hXhMem hXtMem)
    | @listCons _ _ _ _ eh₁ et₁ hvh₁ hvt₁ =>
      cases hv₂ with
      | listNil _ =>
        obtain ⟨Xh, Th, hXhD, hThD, hXhMem⟩ := foValExt_denotes M M.cval_params φ ρ htSt hvh₁
        obtain ⟨Xt, TL, hXtD, hTLD, hXtMem⟩ := foValExt_denotes M M.cval_params φ ρ hListSt hvt₁
        rw [Denotes_functional hThD (hTD ρ)] at hXhMem
        rw [Denotes_functional hTLD hListTD] at hXtMem
        have h1 : Denotes M.cval env φ ρ
            (.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh₁) et₁)
            (app (app (app (M.cval listConsName (fun _ => 0)) T) Xh) Xt) := by
          rw [← hkC]
          exact .app (.app (.app ((den_const_zero1 M.cval_params hfK hlK).mpr rfl) (hTD ρ)) hXhD) hXtD
        have h2 : Denotes M.cval env φ ρ (.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ))
            (app (M.cval listNilName (fun _ => 0)) T) := by
          rw [← hkN]
          exact .app ((den_const_zero1 M.cval_params hfN hlN).mpr rfl) (hTD ρ)
        have heq := (Denotes_functional h2 hd₂).trans (Denotes_functional hd₁ h1)
        exact absurd heq (hNilNe Xh Xt hXhMem hXtMem)
      | @listCons _ _ _ _ eh₂ et₂ hvh₂ hvt₂ =>
        obtain ⟨Xh₁, Th₁, hXh₁D, hTh₁D, hXh₁Mem⟩ := foValExt_denotes M M.cval_params φ ρ htSt hvh₁
        obtain ⟨Xt₁, TL₁, hXt₁D, hTL₁D, hXt₁Mem⟩ := foValExt_denotes M M.cval_params φ ρ hListSt hvt₁
        obtain ⟨Xh₂, Th₂, hXh₂D, hTh₂D, hXh₂Mem⟩ := foValExt_denotes M M.cval_params φ ρ htSt hvh₂
        obtain ⟨Xt₂, TL₂, hXt₂D, hTL₂D, hXt₂Mem⟩ := foValExt_denotes M M.cval_params φ ρ hListSt hvt₂
        rw [Denotes_functional hTh₁D (hTD ρ)] at hXh₁Mem
        rw [Denotes_functional hTL₁D hListTD] at hXt₁Mem
        rw [Denotes_functional hTh₂D (hTD ρ)] at hXh₂Mem
        rw [Denotes_functional hTL₂D hListTD] at hXt₂Mem
        have h1 : Denotes M.cval env φ ρ
            (.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh₁) et₁)
            (app (app (app (M.cval listConsName (fun _ => 0)) T) Xh₁) Xt₁) := by
          rw [← hkC]
          exact .app (.app (.app ((den_const_zero1 M.cval_params hfK hlK).mpr rfl) (hTD ρ)) hXh₁D) hXt₁D
        have h2 : Denotes M.cval env φ ρ
            (.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh₂) et₂)
            (app (app (app (M.cval listConsName (fun _ => 0)) T) Xh₂) Xt₂) := by
          rw [← hkC]
          exact .app (.app (.app ((den_const_zero1 M.cval_params hfK hlK).mpr rfl) (hTD ρ)) hXh₂D) hXt₂D
        obtain ⟨hXhEq, hXtEq⟩ := hConsInj Xh₁ Xt₁ Xh₂ Xt₂ hXh₁Mem hXt₁Mem hXh₂Mem hXt₂Mem
          ((Denotes_functional h1 hd₁).trans (Denotes_functional hd₂ h2))
        subst hXhEq; subst hXtEq
        obtain ⟨heh, hrbh⟩ := foValExt_denotes_inj M hacc htSt htInj hvh₁ hvh₂ hXh₁D hXh₂D
        obtain ⟨het, hrbt⟩ := foValExt_denotes_inj M hacc hListSt hListInj hvt₁ hvt₂ hXt₁D hXt₂D
        subst heh; subst het
        exact ⟨rfl, fun keep => by simp [IxCC.Src.readback, IxCC.Src.readbackFields, hrbh keep, hrbt keep]⟩
  | .byteArray, _, _, _, _, _, hSt, hInj, .byteArray _ hL₁, .byteArray _ hL₂, hd₁, hd₂ => by
    obtain ⟨hNat, hBA⟩ := hSt
    obtain ⟨hBP, ⟨ak, hAB, hkAM⟩, hLI, hkI, hkN, hkC, hWI⟩ := hInj
    have hListSt : ExtTypeStored p env sch κ S (.list (.word .w8)) := ⟨hBA.list, ⟨hNat, hBA.u8⟩⟩
    have hListInj : ExtInjStored p env sch κ (.list (.word .w8)) := ⟨hLI, hkI, hkN, hkC, hWI⟩
    obtain ⟨XL₁, TL₁, hXL₁D, hTL₁D, hXL₁Mem⟩ := foValExt_denotes M M.cval_params φ ρ hListSt hL₁
    obtain ⟨XL₂, TL₂, hXL₂D, hTL₂D, hXL₂Mem⟩ := foValExt_denotes M M.cval_params φ ρ hListSt hL₂
    obtain ⟨ciU8, hfU8, hlU8, _⟩ := hBA.u8.ty
    obtain ⟨ciLI, _, _, hfLI, hlLI, _⟩ := hBA.list.ind
    obtain ⟨ciAM, _, _, _, hfAM, hlAM, _⟩ := hBA.arrayMk
    obtain ⟨ciBM, _, hfBM, hlBM, _⟩ := hBA.baMk
    have hListTD : Denotes M.cval env φ ρ
        (.app (.const (κ sch.list.ind) [.zero]) (.const (κ (sch.word .w8).ind) []))
        (app (M.cval listName (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)) := by
      rw [← hkI]
      exact .app ((den_const_zero1 M.cval_params hfLI hlLI).mpr rfl) ((den_const0 hfU8 hlU8).mpr rfl)
    rw [Denotes_functional hTL₁D hListTD] at hXL₁Mem
    rw [Denotes_functional hTL₂D hListTD] at hXL₂Mem
    have h1 : Denotes M.cval env φ ρ
        (.app (.const (κ sch.byteArray.mkCtor) [])
          (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (.const (κ (sch.word .w8).ind) [])) _))
        (app (M.cval (κ sch.byteArray.mkCtor) φ)
          (app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0))
            (M.cval (κ (sch.word .w8).ind) φ)) XL₁)) :=
      .app ((den_const0 hfBM hlBM).mpr rfl)
        (.app (.app ((den_const_zero1 M.cval_params hfAM hlAM).mpr rfl) ((den_const0 hfU8 hlU8).mpr rfl))
          hXL₁D)
    have h2 : Denotes M.cval env φ ρ
        (.app (.const (κ sch.byteArray.mkCtor) [])
          (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (.const (κ (sch.word .w8).ind) [])) _))
        (app (M.cval (κ sch.byteArray.mkCtor) φ)
          (app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0))
            (M.cval (κ (sch.word .w8).ind) φ)) XL₂)) :=
      .app ((den_const0 hfBM hlBM).mpr rfl)
        (.app (.app ((den_const_zero1 M.cval_params hfAM hlAM).mpr rfl) ((den_const0 hfU8 hlU8).mpr rfl))
          hXL₂D)
    have hXLeq : XL₁ = XL₂ :=
      byteArray_mk_inj M hBA hLI.listBasis hAB hBP hkI hkAM φ hXL₁Mem hXL₂Mem
        ((Denotes_functional h1 hd₁).trans (Denotes_functional hd₂ h2))
    subst hXLeq
    obtain ⟨heL, hrbL⟩ := foValExt_denotes_inj M hacc hListSt hListInj hL₁ hL₂ hXL₁D hXL₂D
    subst heL
    exact ⟨rfl, fun keep => by simp [IxCC.Src.readback, IxCC.Src.readbackFields, hrbL keep]⟩
  | .array _, _, _, _, _, _, _, _, h, _, _, _ => nomatch h
termination_by _ v₁ => sizeOf v₁

/-! ### Forward Simulation `Ix → IxCC.Src` for `FoValExt` (`src_forward_of_denotes_ext`, `src_forward_of_defEq_ext`) -/

/-- CBV termination witness at an extended first-order result type `res : FoTyExt`:
`Src.run p k root xs` terminates with a value matching `foValExtB p sch κ res v eo = true`. -/
def ReturnsExt (p : Program) (sch : ExtSchema) (κ : CId → KKey)
    (res : FoTyExt) (root : CId) (xs : List Value) : Prop :=
  ∃ (k : Nat) (v : Value) (eo : KExpr),
    IxCC.Src.run p k root xs = .ok v ∧ foValExtB p sch κ res v eo = true

/-- **Forward simulation `Ix → IxCC.Src` (`FoValExt`, from `Denotes`, S1-02 + S1-07)**:
generalizes `src_forward_of_denotes_nat` / `_enum` to all 7 `FoTyExt` shapes (`nat`, `enum`,
`word`, `option`, `pair`, `list`, `byteArray`). -/
theorem src_forward_of_denotes_ext {V : Type w} [SetTheory V] {env : KEnv} (M : Model V env)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hrc : rootCheckExt p (selEnv p env κ Sl) sch κ Sl ann root args res = true)
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl)
      (fun c ls => Ok p ann c ls ∧ (c, ls) ∈ Inst) t)
    (hResC : ExtResCanon p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) res)
    (hInj : ExtInjStored p (selEnv p env κ Sl) sch κ res)
    {xs : List Value} {es : List KExpr}
    (hA : foArgsExtB p sch κ args xs es = true)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hterm : ReturnsExt p sch κ res root xs)
    {vTgt : Value} {eTgt : KExpr} (hTgt : FoValExt p sch κ res vTgt eTgt)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {X : V}
    (hApp : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X)
    (hVal : Denotes M.cval env φ ρ eTgt X) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧
      FoValExt p sch κ res v eTgt ∧
      foValExtB p sch κ res v eTgt = true ∧
      ∀ keep, IxCC.Src.readback p keep v = IxCC.Src.readback p keep vTgt := by
  obtain ⟨k, v, eo, hrun, hOB⟩ := hterm
  have hden_eo : Denotes M.cval env φ ρ eo X :=
    rootSoundExt_of_check (M := M) hchk hnc hld hinst hhr hrc hArgC hResC hA hPS hrun hOB φ ρ X hApp
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  have hden_eo' : Denotes M'.cval (selEnv p env κ Sl) φ ρ eo X := by
    rw [hc, hden]; exact hden_eo
  have hVal' : Denotes M'.cval (selEnv p env κ Sl) φ ρ eTgt X := by
    rw [hc, hden]; exact hVal
  have hacc' : NatAccel M' := (lawsNoCanon_of_model M' (litDefs_of_check hld)).nat_accel
  have hResSt := (rootFactsExt_of_check hrc).resType
  have hO := foValExt_of_check hOB
  obtain ⟨heq, hrb⟩ := foValExt_denotes_inj M' hacc' hResSt hInj hO hTgt hden_eo' hVal'
  subst heq
  exact ⟨k, v, hrun, hO, hOB, hrb⟩

/-- **Forward simulation `Ix → IxCC.Src` (`FoValExt`, from `DefEq`, S1-02 + S1-07 + S1-09)**:
combines `defEq_denotes_exists` on `sm : StrongModel V env` with `src_forward_of_denotes_ext`. -/
theorem src_forward_of_defEq_ext {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hrc : rootCheckExt p (selEnv p env κ Sl) sch κ Sl ann root args res = true)
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl)
      (fun c ls => Ok p ann c ls ∧ (c, ls) ∈ Inst) t)
    (hResC : ExtResCanon p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) res)
    (hInj : ExtInjStored p (selEnv p env κ Sl) sch κ res)
    {xs : List Value} {es : List KExpr}
    (hA : foArgsExtB p sch κ args xs es = true)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hterm : ReturnsExt p sch κ res root xs)
    {vTgt : Value} {eTgt : KExpr} (hTgt : FoValExt p sch κ res vTgt eTgt)
    {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 (Expr.mkAppN (.const (κ root) []) es) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 eTgt t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 (Expr.mkAppN (.const (κ root) []) es) eTgt) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧
      FoValExt p sch κ res v eTgt ∧
      foValExtB p sch κ res v eTgt = true ∧
      ∀ keep, IxCC.Src.readback p keep v = IxCC.Src.readback p keep vTgt := by
  obtain ⟨X, hApp, hVal⟩ :=
    defEq_denotes_exists sm hcl₁ (foValExt_closed hTgt) hi₁ hi₂ hde (fun _ => 0) (fun _ => empty)
  exact src_forward_of_denotes_ext sm.model hchk hnc hld hinst hhr hrc hArgC hResC hInj
    hA hPS hterm hTgt hApp hVal

/-- Executable `isDefEqCore` variant of `src_forward_of_defEq_ext`. -/
theorem src_forward_of_isDefEqCore_ext {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hrc : rootCheckExt p (selEnv p env κ Sl) sch κ Sl ann root args res = true)
    (hArgC : ∀ t ∈ args, ExtArgCtorOk p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl)
      (fun c ls => Ok p ann c ls ∧ (c, ls) ∈ Inst) t)
    (hResC : ExtResCanon p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) res)
    (hInj : ExtInjStored p (selEnv p env κ Sl) sch κ res)
    {xs : List Value} {es : List KExpr}
    (hA : foArgsExtB p sch κ args xs es = true)
    (hPS : ExtArgsSlotsOk sch κ args xs)
    (hterm : ReturnsExt p sch κ res root xs)
    {vTgt : Value} {eTgt : KExpr} (hTgt : FoValExt p sch κ res vTgt eTgt)
    {fuel₁ fuel₂ fuel : Nat} {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.inferTypeCore .verified env fuel₁ 0
      (Expr.mkAppN (.const (κ root) []) es) = .ok t₁)
    (hi₂ : Ix.Kernel.inferTypeCore .verified env fuel₂ 0 eTgt = .ok t₂)
    (hde : Ix.Kernel.isDefEqCore .verified env fuel 0
      (Expr.mkAppN (.const (κ root) []) es) eTgt = .ok true) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧
      FoValExt p sch κ res v eTgt ∧
      foValExtB p sch κ res v eTgt = true ∧
      ∀ keep, IxCC.Src.readback p keep v = IxCC.Src.readback p keep vTgt :=
  src_forward_of_defEq_ext sm hchk hnc hld hinst hhr hrc hArgC hResC hInj hA hPS hterm hTgt hcl₁
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₁)
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₂)
    (Ix.Kernel.Rules.isDefEqCore_bridge hde)

/-! ### `String` Denotation Injectivity (`str_denotes_inj`) & Forward Simulation (`StrLit`) -/

/-- Keys for `String.toList`, `Char.toNat`, and their left-inverse theorems. -/
structure StrInjKeys where
  strToList : KKey
  thmStrToListOfList : KKey
  charToNat : KKey
  thmCharLo : KKey
  thmCharHi : KKey
  deriving DecidableEq

/-- Stored environment witness establishing `strSet` injectivity in every `Model V env`:
left-inverse of `String.ofList`, `List` constructor separation (`ListInjStored`), left-inverse of
`Char.ofNat` on valid Unicode scalar values (`< 0xD800` or `[0xE000, 0x110000)`), and `NatRecStoredG`. -/
structure StrInjStored (env : KEnv) (sk : StrInjKeys) : Prop where
  eqBasis : EqBasis env
  boolBasis : BoolBasis env
  boolSort : ∃ (ci : ConstantInfo .anon), env.find? boolKey = some ci ∧
    ci.toConstantVal.levelParams = [] ∧ ci.toConstantVal.type = .sort (.succ .zero)
  natRec : NatRecStoredG env
  listInj : ListInjStored env
  natBle : ∃ ci : ConstantInfo .anon, env.find? natBleName = some ci ∧
    ci.toConstantVal.levelParams = []
  strToList : ∃ ci : ConstantInfo .anon, env.find? sk.strToList = some ci ∧
    ci.toConstantVal.levelParams = []
  thmStrToListOfList : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 : BinderMeta),
    env.find? sk.thmStrToListOfList = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE (.app (.const listName [.zero]) (.const charName []))
      (eqE (.succ .zero) (.app (.const listName [.zero]) (.const charName []))
        (.app (.const sk.strToList []) (.app (.const stringOfListName []) (.bvar 0)))
        (.bvar 0)) m1
  charToNat : ∃ ci : ConstantInfo .anon, env.find? sk.charToNat = some ci ∧
    ci.toConstantVal.levelParams = []
  thmCharLo : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 : BinderMeta),
    env.find? sk.thmCharLo = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE natK
      (.forallE
        (eqE (.succ .zero) (.const boolKey [])
          (.app (.app (.const natBleName []) (.app (.const natSuccName []) (.bvar 0))) (litE 0xD800))
          (.const boolTrueName []))
        (eqE (.succ .zero) natK
          (.app (.const sk.charToNat []) (.app (.const charOfNatName []) (.bvar 1)))
          (.bvar 1)) m2) m1
  thmCharHi : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 : BinderMeta),
    env.find? sk.thmCharHi = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
    cv.type = .forallE natK
      (.forallE
        (eqE (.succ .zero) (.const boolKey [])
          (.app (.app (.const natBleName []) (litE 0xE000)) (.bvar 0))
          (.const boolTrueName []))
        (.forallE
          (eqE (.succ .zero) (.const boolKey [])
            (.app (.app (.const natBleName []) (.app (.const natSuccName []) (.bvar 1))) (litE 0x110000))
            (.const boolTrueName []))
          (eqE (.succ .zero) natK
            (.app (.const sk.charToNat []) (.app (.const charOfNatName []) (.bvar 2)))
            (.bvar 2)) m3) m2) m1

/-- `charSet` is injective on valid Unicode scalar values `Char`. -/
theorem charSet_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hacc : NatAccel M) (hSB : StrBasis env)
    {sk : StrInjKeys} (hSI : StrInjStored env sk) (φ : LevelParam → Nat)
    {c₁ c₂ : Char} (heq : charSet M φ c₁ = charSet M φ c₂) :
    c₁ = c₂ := by
  have hF := natFacts M hSB.nat φ
  obtain ⟨ciEq, hfEq, hlEq, _⟩ := hSI.eqBasis
  obtain ⟨ciB, hfB, hlB, htB⟩ := hSI.boolSort
  obtain ⟨cvT, hfT, hlT, htT⟩ := hSI.boolBasis.bTrue
  obtain ⟨ciBle, hfBle, hlBle⟩ := hSI.natBle
  obtain ⟨ciC2N, hfC2N, hlC2N⟩ := hSI.charToNat
  obtain ⟨ciCON, _, hfCON, hlCON, _⟩ := hSB.charOfNat
  have hB1 : M.cval boolKey φ ∈ˢ (univ 1 : V) := by
    obtain ⟨TB, hTB, hmB⟩ := mem_key M hfB φ (fun _ => empty)
    rw [htB] at hTB
    simpa [Level.eval] using den_sort.mp hTB ▸ hmB
  have hTm : M.cval boolTrueName φ ∈ˢ M.cval boolKey φ := by
    obtain ⟨TT, hTT, hmT⟩ := mem_key M hfT φ (fun _ => empty)
    simp only [ConstantInfo.toConstantVal, htT, boolK] at hTT
    rwa [(den_const0 hfB hlB).mp hTT] at hmT
  have hEqD : ∀ ρ : BVarIdx → V, Denotes M.cval env φ ρ (.const eqName [.succ .zero])
      (M.cval eqName (Level.substFn φ [0] [.succ .zero])) := fun ρ => by
    have h1 := Denotes.const (cval := M.cval) (env := env) (φ := φ) (ρ := ρ)
      (us := [.succ .zero]) hfEq (by rw [hlEq]; rfl)
    rwa [hlEq] at h1
  have hBleTrue : ∀ (ρ : BVarIdx → V) (a b : Nat) (ea eb : KExpr),
      a ≤ b →
      Denotes M.cval env φ ρ ea (litSet M φ a) →
      Denotes M.cval env φ ρ eb (litSet M φ b) →
      Denotes M.cval env φ ρ
        (eqE (.succ .zero) (.const boolKey [])
          (.app (.app (.const natBleName []) ea) eb) (.const boolTrueName []))
        (eqv (M.cval boolTrueName φ) (M.cval boolTrueName φ)) := by
    intro ρ a b ea eb hab hea heb
    have hble : app (app (M.cval natBleName φ) (litSet M φ a)) (litSet M φ b) =
        M.cval boolTrueName φ := by
      have h := natPrimCmp_accel M hacc hSB.nat hSI.boolBasis (op := .ble) rfl hfBle hlBle φ
        (a := a) (b := b) (res := true) (by simp [IxCC.Src.PrimOp.eval2, hab])
      simpa [boolSet, primKey] using h
    have hLhs : Denotes M.cval env φ ρ (.app (.app (.const natBleName []) ea) eb)
        (M.cval boolTrueName φ) := by
      rw [← hble]
      exact .app (.app ((den_const0 hfBle hlBle).mpr rfl) hea) heb
    have h1 := M.eq_equality (.succ .zero) φ ρ _ _ _ _ (hEqD ρ) hB1 hTm hTm
    rw [← h1]
    exact .app (.app (.app (hEqD ρ) ((den_const0 hfB hlB).mpr rfl)) hLhs)
      ((den_const0 hfT hlT).mpr rfl)
  have hRoundtrip : ∀ c : Char,
      app (M.cval sk.charToNat φ) (charSet M φ c) = litSet M φ c.toNat := by
    intro c
    have hval : c.toNat < 0xD800 ∨ (0xE000 ≤ c.toNat ∧ c.toNat < 0x110000) := by
      have hv := c.valid
      unfold UInt32.isValidChar Nat.isValidChar at hv
      have hto : c.val.toNat = c.toNat := rfl
      rw [hto] at hv
      rcases hv with hlo | ⟨hhi1, hhi2⟩
      · exact .inl hlo
      · exact .inr ⟨by omega, hhi2⟩
    rcases hval with hlo | ⟨hhi1, hhi2⟩
    · obtain ⟨cv, pf, m1, m2, hfThm, _, htyThm⟩ := hSI.thmCharLo
      obtain ⟨T0, hT0, hm0⟩ := mem_key M hfThm φ (fun _ => empty)
      simp only [ConstantInfo.toConstantVal, htyThm] at hT0
      obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT0 ((hF.natD _ _).mpr rfl) hm0 (lit_mem M hF c.toNat)
      let ρ1 : BVarIdx → V := push (litSet M φ c.toNat) (fun _ => empty)
      have hSuccD : Denotes M.cval env φ ρ1 (.app (.const natSuccName []) (.bvar 0))
          (litSet M φ (c.toNat + 1)) :=
        .app ((hF.succD _ _).mpr rfl) .bvar
      have hDom2 := hBleTrue ρ1 (c.toNat + 1) 0xD800 _ _ (by omega) hSuccD
        ((lit_den M hF ρ1 0xD800 _).mpr rfl)
      obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hDom2 hm1 (pt_mem_eqv_self _)
      obtain ⟨x, hx1, hx2⟩ := eq_of_inhabited M hSI.eqBasis hB2 hm2
      let ρ2 : BVarIdx → V := push (pt : V) ρ1
      have hLhs : Denotes M.cval env φ ρ2
          (.app (.const sk.charToNat []) (.app (.const charOfNatName []) (.bvar 1)))
          (app (M.cval sk.charToNat φ) (charSet M φ c)) :=
        .app ((den_const0 hfC2N hlC2N).mpr rfl) (.app ((den_const0 hfCON hlCON).mpr rfl) .bvar)
      exact (Denotes_functional hx1 hLhs).symm.trans (Denotes_functional hx2 .bvar)
    · obtain ⟨cv, pf, m1, m2, m3, hfThm, _, htyThm⟩ := hSI.thmCharHi
      obtain ⟨T0, hT0, hm0⟩ := mem_key M hfThm φ (fun _ => empty)
      simp only [ConstantInfo.toConstantVal, htyThm] at hT0
      obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT0 ((hF.natD _ _).mpr rfl) hm0 (lit_mem M hF c.toNat)
      let ρ1 : BVarIdx → V := push (litSet M φ c.toNat) (fun _ => empty)
      have hDom2 := hBleTrue ρ1 0xE000 c.toNat (litE 0xE000) (.bvar 0) hhi1
        ((lit_den M hF ρ1 0xE000 _).mpr rfl) .bvar
      obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hDom2 hm1 (pt_mem_eqv_self _)
      let ρ2 : BVarIdx → V := push (pt : V) ρ1
      have hSuccD : Denotes M.cval env φ ρ2 (.app (.const natSuccName []) (.bvar 1))
          (litSet M φ (c.toNat + 1)) :=
        .app ((hF.succD _ _).mpr rfl) .bvar
      have hDom3 := hBleTrue ρ2 (c.toNat + 1) 0x110000 _ _ (by omega) hSuccD
        ((lit_den M hF ρ2 0x110000 _).mpr rfl)
      obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 hDom3 hm2 (pt_mem_eqv_self _)
      obtain ⟨x, hx1, hx2⟩ := eq_of_inhabited M hSI.eqBasis hB3 hm3
      let ρ3 : BVarIdx → V := push (pt : V) ρ2
      have hLhs : Denotes M.cval env φ ρ3
          (.app (.const sk.charToNat []) (.app (.const charOfNatName []) (.bvar 2)))
          (app (M.cval sk.charToNat φ) (charSet M φ c)) :=
        .app ((den_const0 hfC2N hlC2N).mpr rfl) (.app ((den_const0 hfCON hlCON).mpr rfl) .bvar)
      exact (Denotes_functional hx1 hLhs).symm.trans (Denotes_functional hx2 .bvar)
  have hLitEq : litSet M φ c₁.toNat = litSet M φ c₂.toNat := by
    rw [← hRoundtrip c₁, ← hRoundtrip c₂, heq]
  have hNatEq : c₁.toNat = c₂.toNat := litSet_inj_rec_g M hSB.nat hSI.natRec φ hLitEq
  exact Char.ext (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hNatEq))

/-- `strListSet` is injective on `List Char`. -/
theorem strListSet_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hacc : NatAccel M) (hSB : StrBasis env)
    {sk : StrInjKeys} (hSI : StrInjStored env sk) (φ : LevelParam → Nat) :
    ∀ {cs₁ cs₂ : List Char}, strListSet M φ cs₁ = strListSet M φ cs₂ → cs₁ = cs₂
  | [], [], _ => rfl
  | [], c₂ :: cs₂, heq => by
    obtain ⟨hNilNe, _⟩ := list_ctor_sep M hSI.listInj (char_mem_univ1 M hSB φ)
    exact absurd heq (hNilNe (charSet M φ c₂) (strListSet M φ cs₂)
      (char_mem M hSB φ c₂) (strList_mem M M.cval_params hSB φ cs₂))
  | c₁ :: cs₁, [], heq => by
    obtain ⟨hNilNe, _⟩ := list_ctor_sep M hSI.listInj (char_mem_univ1 M hSB φ)
    exact absurd heq.symm (hNilNe (charSet M φ c₁) (strListSet M φ cs₁)
      (char_mem M hSB φ c₁) (strList_mem M M.cval_params hSB φ cs₁))
  | c₁ :: cs₁, c₂ :: cs₂, heq => by
    obtain ⟨_, hConsInj⟩ := list_ctor_sep M hSI.listInj (char_mem_univ1 M hSB φ)
    obtain ⟨hc, hcs⟩ := hConsInj (charSet M φ c₁) (strListSet M φ cs₁)
      (charSet M φ c₂) (strListSet M φ cs₂)
      (char_mem M hSB φ c₁) (strList_mem M M.cval_params hSB φ cs₁)
      (char_mem M hSB φ c₂) (strList_mem M M.cval_params hSB φ cs₂) heq
    rw [charSet_inj M hacc hSB hSI φ hc, strListSet_inj M hacc hSB hSI φ hcs]

/-- `strSet` is injective on `String`. -/
theorem strSet_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hacc : NatAccel M) (hSB : StrBasis env)
    {sk : StrInjKeys} (hSI : StrInjStored env sk) (φ : LevelParam → Nat)
    {s₁ s₂ : String} (heq : strSet M φ s₁ = strSet M φ s₂) :
    s₁ = s₂ := by
  have hcv : CvalParams M := M.cval_params
  obtain ⟨ciL, _, _, hfL, hlL, _⟩ := hSB.list
  obtain ⟨ciC, hfC, hlC, _⟩ := hSB.char
  obtain ⟨ciSOL, _, hfSOL, hlSOL, _⟩ := hSB.stringOfList
  obtain ⟨ciSTL, hfSTL, hlSTL⟩ := hSI.strToList
  obtain ⟨cv, pf, m1, hfThm, _, htyThm⟩ := hSI.thmStrToListOfList
  have hRoundtrip : ∀ cs : List Char,
      app (M.cval sk.strToList φ) (app (M.cval stringOfListName φ) (strListSet M φ cs)) =
        strListSet M φ cs := by
    intro cs
    obtain ⟨T0, hT0, hm0⟩ := mem_key M hfThm φ (fun _ => empty)
    simp only [ConstantInfo.toConstantVal, htyThm] at hT0
    have hDom : Denotes M.cval env φ (fun _ => empty)
        (.app (.const listName [.zero]) (.const charName []))
        (app (M.cval listName (fun _ => 0)) (M.cval charName φ)) :=
      .app ((den_const_zero1 hcv hfL hlL).mpr rfl) ((den_const0 hfC hlC).mpr rfl)
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT0 hDom hm0 (strList_mem M hcv hSB φ cs)
    obtain ⟨x, hx1, hx2⟩ := eq_of_inhabited M hSI.eqBasis hB1 hm1
    have hLhs : Denotes M.cval env φ (push (strListSet M φ cs) (fun _ => empty))
        (.app (.const sk.strToList []) (.app (.const stringOfListName []) (.bvar 0)))
        (app (M.cval sk.strToList φ) (app (M.cval stringOfListName φ) (strListSet M φ cs))) :=
      .app ((den_const0 hfSTL hlSTL).mpr rfl) (.app ((den_const0 hfSOL hlSOL).mpr rfl) .bvar)
    exact (Denotes_functional hx1 hLhs).symm.trans (Denotes_functional hx2 .bvar)
  have hListEq : strListSet M φ s₁.toList = strListSet M φ s₂.toList := by
    rw [← hRoundtrip s₁.toList, ← hRoundtrip s₂.toList]
    exact congrArg (app (M.cval sk.strToList φ)) heq
  have hCharsEq : s₁.toList = s₂.toList := strListSet_inj M hacc hSB hSI φ hListEq
  have hOf : String.ofList s₁.toList = String.ofList s₂.toList := congrArg String.ofList hCharsEq
  simpa [String.ofList_toList] using hOf

/-- **String-literal denotation injectivity (`str_denotes_inj`)**: if `.lit (.strVal s₁)` and
`.lit (.strVal s₂)` denote the same set `X` in `M : Model V env`, then `s₁ = s₂`. -/
theorem str_denotes_inj {V : Type w} [SetTheory V] {env : KEnv}
    (M : Model V env) (hacc : NatAccel M) (hSB : StrBasis env)
    {sk : StrInjKeys} (hSI : StrInjStored env sk)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {s₁ s₂ : String} {X : V}
    (h₁ : Denotes M.cval env φ ρ (.lit (.strVal s₁)) X)
    (h₂ : Denotes M.cval env φ ρ (.lit (.strVal s₂)) X) :
    s₁ = s₂ := by
  have e1 := (str_den M M.cval_params hSB φ ρ s₁ X).mp h₁
  have e2 := (str_den M M.cval_params hSB φ ρ s₂ X).mp h₂
  exact strSet_inj M hacc hSB hSI φ (e1.symm.trans e2)

/-- CBV termination witness at a `String` result: `Src.run p k root xs` terminates with a value
whose readback is the UTF-8 byte sequence of some `String`. -/
def ReturnsStr (p : Program) (root : CId) (xs : List Value) : Prop :=
  ∃ (k : Nat) (v : Value) (s : String),
    IxCC.Src.run p k root xs = .ok v ∧ IxCC.Src.readbackAll p v = some (.bytes s.toUTF8.toList)

/-- **Forward simulation `Ix → IxCC.Src` (`String`, from `Denotes`, S1-02)**: if `p` passes
`groundCheckStrWPP` on `selEnv`, terminates returning some canonical `String` (`ReturnsStr`), and
in `M : Model V env` the kernel application `mkAppN (κ root) es` denotes the same set as
`.lit (.strVal s)`, then `Src.run` evaluates to `.str s` (read back as `some (.bytes s.toUTF8.toList)`). -/
theorem src_forward_of_denotes_str {V : Type w} [SetTheory V] {env : KEnv} (M : Model V env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root : CId} {args : List FoTyStr} {Inst : List (CId × Levels)}
    {sk : StrInjKeys}
    (hchk : groundCheckStrWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hsb : strBasisB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFactsStr p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args .str)
    (hSI : StrInjStored (selEnv p env κ Sl) sk)
    {xs : List Value} {es : List KExpr} (hA : FoArgsStr p κ args xs es)
    (hterm : ReturnsStr p root xs)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {s : String} {X : V}
    (hApp : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X)
    (hStr : Denotes M.cval env φ ρ (.lit (.strVal s)) X) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧
      IxCC.Src.readbackAll p v = some (.bytes s.toUTF8.toList) := by
  obtain ⟨k, v, s', hrun, hrb⟩ := hterm
  have hden_s' : Denotes M.cval env φ ρ (.lit (.strVal s')) X :=
    rootSound_678AGpStrWPP_of_check (M := M) hchk hnc hld hsb hinst hhr hR hA hrun hrb trivial
      (.str s') φ ρ X hApp
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  have hden_s'' : Denotes M'.cval (selEnv p env κ Sl) φ ρ (.lit (.strVal s')) X := by
    rw [hc, hden]; exact hden_s'
  have hStr' : Denotes M'.cval (selEnv p env κ Sl) φ ρ (.lit (.strVal s)) X := by
    rw [hc, hden]; exact hStr
  have hacc' : NatAccel M' := (lawsNoCanon_of_model M' (litDefs_of_check hld)).nat_accel
  have hseq : s' = s := str_denotes_inj M' hacc' (strBasis_of_check hsb) hSI hden_s'' hStr'
  subst hseq
  exact ⟨k, v, hrun, hrb⟩

/-- **Forward simulation `Ix → IxCC.Src` (`String`, from `DefEq`, S1-02 + S1-09)**. -/
theorem src_forward_of_defEq_str {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root : CId} {args : List FoTyStr} {Inst : List (CId × Levels)}
    {sk : StrInjKeys}
    (hchk : groundCheckStrWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hsb : strBasisB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFactsStr p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args .str)
    (hSI : StrInjStored (selEnv p env κ Sl) sk)
    {xs : List Value} {es : List KExpr} (hA : FoArgsStr p κ args xs es)
    (hterm : ReturnsStr p root xs)
    {s : String} {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 (Expr.mkAppN (.const (κ root) []) es) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 (.lit (.strVal s)) t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 (Expr.mkAppN (.const (κ root) []) es) (.lit (.strVal s))) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧
      IxCC.Src.readbackAll p v = some (.bytes s.toUTF8.toList) := by
  have hcl₂ : ClosedExpr (.lit (.strVal s) : KExpr) := ⟨rfl, rfl⟩
  obtain ⟨X, hApp, hStr⟩ :=
    defEq_denotes_exists sm hcl₁ hcl₂ hi₁ hi₂ hde (fun _ => 0) (fun _ => empty)
  exact src_forward_of_denotes_str sm.model hchk hnc hld hsb hinst hhr hR hSI hA hterm hApp hStr

/-- Executable `isDefEqCore` variant of `src_forward_of_defEq_str`. -/
theorem src_forward_of_isDefEqCore_str {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root : CId} {args : List FoTyStr} {Inst : List (CId × Levels)}
    {sk : StrInjKeys}
    (hchk : groundCheckStrWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hsb : strBasisB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFactsStr p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args .str)
    (hSI : StrInjStored (selEnv p env κ Sl) sk)
    {xs : List Value} {es : List KExpr} (hA : FoArgsStr p κ args xs es)
    (hterm : ReturnsStr p root xs)
    {s : String} {fuel₁ fuel₂ fuel : Nat} {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.inferTypeCore .verified env fuel₁ 0
      (Expr.mkAppN (.const (κ root) []) es) = .ok t₁)
    (hi₂ : Ix.Kernel.inferTypeCore .verified env fuel₂ 0 (.lit (.strVal s)) = .ok t₂)
    (hde : Ix.Kernel.isDefEqCore .verified env fuel 0
      (Expr.mkAppN (.const (κ root) []) es) (.lit (.strVal s)) = .ok true) :
    ∃ k v, IxCC.Src.run p k root xs = .ok v ∧
      IxCC.Src.readbackAll p v = some (.bytes s.toUTF8.toList) :=
  src_forward_of_defEq_str sm hchk hnc hld hsb hinst hhr hR hSI hA hterm hcl₁
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₁)
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₂)
    (Ix.Kernel.Rules.isDefEqCore_bridge hde)

/-- **Forward simulation `Ix → Lazify(IxCC.Src)` (`String`)**. -/
theorem src_forward_lazify_of_defEq_str {V : Type w} [SetTheory V] {env : KEnv}
    (sm : StrongModel V env)
    {p : Program} (keys : List IxCC.Src.TermKey)
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {root : CId} {args : List FoTyStr} {Inst : List (CId × Levels)}
    {sk : StrInjKeys}
    (hchk : groundCheckStrWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hsb : strBasisB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFactsStr p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args .str)
    (hSI : StrInjStored (selEnv p env κ Sl) sk)
    {xs : List Value} {es : List KExpr} (hA : FoArgsStr p κ args xs es)
    (hterm : ReturnsStr p root xs)
    {s : String} {t₁ t₂ : KExpr}
    (hcl₁ : ClosedExpr (Expr.mkAppN (.const (κ root) []) es))
    (hi₁ : Ix.Kernel.Rules.Infer env .full 0 (Expr.mkAppN (.const (κ root) []) es) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer env .full 0 (.lit (.strVal s)) t₂)
    (hde : Ix.Kernel.Rules.DefEq env 0 (Expr.mkAppN (.const (κ root) []) es) (.lit (.strVal s))) :
    ∃ k v, IxCC.Src.run (IxCC.Src.Lazify.run p keys) k root xs = .ok v ∧
      IxCC.Src.readbackAll (IxCC.Src.Lazify.run p keys) v = some (.bytes s.toUTF8.toList) := by
  obtain ⟨k, v, hrun, hrb⟩ :=
    src_forward_of_defEq_str sm hchk hnc hld hsb hinst hhr hR hSI hA hterm hcl₁ hi₁ hi₂ hde
  exact IxCC.Src.Lazify.run_lazify_forward_readbackAll p keys hrun hrb

end ExtAndStrForward

/-! ## Part G: Direct Syntactic `Src.eval → Ix.Kernel.Rules.Red` / `DefEq` Simulation (S1-09 #2)

On the pure classical-free computational fragment (variables, `Nat` literals, computational
lambdas, strict applications, `let` bindings, safe non-opaque monomorphic δ-definitions,
constructors, and supported `Nat` primitives — NO classical axioms, NO `opaque`, NO `Quot`,
NO universe-polymorphic `Sort` elimination), `Src.eval` and `Src.run` directly induce syntactic
kernel reduction and definitional-equality derivations (`Ix.Kernel.Rules.Red env 0` and
`Ix.Kernel.Rules.DefEq env 0`) with **ZERO `SetTheory V`**, **ZERO `Model V env`**, and
**ZERO `OmegaUniverses`** hypotheses! -/

section PureSynSim

/-! ### Simultaneous closed de Bruijn substitution on `KExpr` -/

/-- Substitute a list of closed kernel expressions `ρK` (index 0 = innermost binder) into `e`
above binder depth `d`. -/
def substEnvAt (d : Nat) (ρK : List KExpr) : KExpr → KExpr
  | .bvar i =>
    if i < d then .bvar i
    else match ρK[i - d]? with
      | some e => e
      | none => .bvar (i - ρK.length)
  | .fvar idx ty => .fvar idx ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (substEnvAt d ρK f) (substEnvAt d ρK a)
  | .lam ty body m => .lam (substEnvAt d ρK ty) (substEnvAt (d + 1) ρK body) m
  | .forallE ty body m => .forallE (substEnvAt d ρK ty) (substEnvAt (d + 1) ρK body) m
  | .letE ty val body lm =>
    .letE (substEnvAt d ρK ty) (substEnvAt d ρK val) (substEnvAt (d + 1) ρK body) lm
  | .lit l => .lit l
  | .proj s i e => .proj s i (substEnvAt d ρK e)

theorem substEnvAt_nil : ∀ (d : Nat) (e : KExpr), substEnvAt d [] e = e
  | d, .bvar i => by
    simp only [substEnvAt]
    split
    · rfl
    · simp
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | d, .app f a => by simp [substEnvAt, substEnvAt_nil d f, substEnvAt_nil d a]
  | d, .lam ty body _ => by simp [substEnvAt, substEnvAt_nil d ty, substEnvAt_nil (d + 1) body]
  | d, .forallE ty body _ => by simp [substEnvAt, substEnvAt_nil d ty, substEnvAt_nil (d + 1) body]
  | d, .letE ty val body _ => by
    simp [substEnvAt, substEnvAt_nil d ty, substEnvAt_nil d val, substEnvAt_nil (d + 1) body]
  | d, .proj _ _ e => by simp [substEnvAt, substEnvAt_nil d e]

theorem bvarBound_substEnvAt : ∀ (e : KExpr) (d : Nat) (ρK : List KExpr),
    (∀ v ∈ ρK, v.bvarBound = 0) → e.bvarBound ≤ d + ρK.length →
    (substEnvAt d ρK e).bvarBound ≤ d
  | .bvar i, d, ρK, hcl, hbd => by
    simp only [Expr.bvarBound] at hbd
    simp only [substEnvAt]
    split
    · rename_i hlt; simp [Expr.bvarBound]; omega
    · rename_i hge
      have hidx : i - d < ρK.length := by omega
      cases hget : ρK[i - d]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
      | some v =>
        have hv := hcl v (List.mem_of_getElem? hget)
        dsimp only
        omega
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => by
    simp [substEnvAt, Expr.bvarBound]
  | .app f a, d, ρK, hcl, hbd => by
    simp only [Expr.bvarBound, Nat.max_le] at hbd
    simp only [substEnvAt, Expr.bvarBound, Nat.max_le]
    exact ⟨bvarBound_substEnvAt f d ρK hcl hbd.1, bvarBound_substEnvAt a d ρK hcl hbd.2⟩
  | .lam ty body _, d, ρK, hcl, hbd => by
    simp only [Expr.bvarBound, Nat.max_le] at hbd
    simp only [substEnvAt, Expr.bvarBound, Nat.max_le]
    have h1 := bvarBound_substEnvAt ty d ρK hcl hbd.1
    have h2 := bvarBound_substEnvAt body (d + 1) ρK hcl (by omega)
    exact ⟨h1, by omega⟩
  | .forallE ty body _, d, ρK, hcl, hbd => by
    simp only [Expr.bvarBound, Nat.max_le] at hbd
    simp only [substEnvAt, Expr.bvarBound, Nat.max_le]
    have h1 := bvarBound_substEnvAt ty d ρK hcl hbd.1
    have h2 := bvarBound_substEnvAt body (d + 1) ρK hcl (by omega)
    exact ⟨h1, by omega⟩
  | .letE ty val body _, d, ρK, hcl, hbd => by
    simp only [Expr.bvarBound, Nat.max_le] at hbd
    simp only [substEnvAt, Expr.bvarBound, Nat.max_le]
    have h1 := bvarBound_substEnvAt ty d ρK hcl hbd.1.1
    have h2 := bvarBound_substEnvAt val d ρK hcl hbd.1.2
    have h3 := bvarBound_substEnvAt body (d + 1) ρK hcl (by omega)
    exact ⟨⟨h1, h2⟩, by omega⟩
  | .proj _ _ e, d, ρK, hcl, hbd => by
    simp only [Expr.bvarBound] at hbd
    simp only [substEnvAt, Expr.bvarBound]
    exact bvarBound_substEnvAt e d ρK hcl hbd

theorem instantiate1_substEnvAt : ∀ (e x : KExpr) (d : Nat) (ρK : List KExpr),
    (∀ v ∈ ρK, v.bvarBound = 0) → x.bvarBound = 0 →
    (substEnvAt (d + 1) ρK e).instantiate1 x d = substEnvAt d (x :: ρK) e
  | .bvar i, x, d, ρK, hcl, hx => by
    simp only [substEnvAt]
    by_cases hlt : i < d
    · have hlt1 : i < d + 1 := by omega
      simp only [hlt, hlt1, ↓reduceIte, Expr.instantiate1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · by_cases heq : i = d
      · subst heq
        have hlt1 : i < i + 1 := by omega
        simp [hlt, hlt1]
      · have hgt : i > d := by omega
        have hge1 : ¬ i < d + 1 := by omega
        have hsub : i - d = (i - (d + 1)) + 1 := by omega
        simp only [hlt, hge1, ↓reduceIte, hsub, List.getElem?_cons_succ]
        cases hget : ρK[i - (d + 1)]? with
        | some v =>
          have hv : v.bvarBound ≤ d := by
            have := hcl v (List.mem_of_getElem? hget)
            omega
          exact Expr.instantiate1_of_bvarBound_le v x d hv
        | none =>
          have hlen : ρK.length ≤ i - (d + 1) := List.getElem?_eq_none_iff.mp hget
          simp only [Expr.instantiate1, List.length_cons]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rfl
  | .fvar _ _, _, _, _, _, _ | .sort _, _, _, _, _, _ | .const _ _, _, _, _, _, _
  | .lit _, _, _, _, _, _ => by
    simp [substEnvAt, Expr.instantiate1]
  | .app f a, x, d, ρK, hcl, hx => by
    simp only [substEnvAt, Expr.instantiate1,
      instantiate1_substEnvAt f x d ρK hcl hx, instantiate1_substEnvAt a x d ρK hcl hx]
  | .lam ty body _, x, d, ρK, hcl, hx => by
    simp only [substEnvAt, Expr.instantiate1,
      instantiate1_substEnvAt ty x d ρK hcl hx, instantiate1_substEnvAt body x (d + 1) ρK hcl hx]
  | .forallE ty body _, x, d, ρK, hcl, hx => by
    simp only [substEnvAt, Expr.instantiate1,
      instantiate1_substEnvAt ty x d ρK hcl hx, instantiate1_substEnvAt body x (d + 1) ρK hcl hx]
  | .letE ty val body _, x, d, ρK, hcl, hx => by
    simp only [substEnvAt, Expr.instantiate1,
      instantiate1_substEnvAt ty x d ρK hcl hx, instantiate1_substEnvAt val x d ρK hcl hx,
      instantiate1_substEnvAt body x (d + 1) ρK hcl hx]
  | .proj _ _ e, x, d, ρK, hcl, hx => by
    simp only [substEnvAt, Expr.instantiate1, instantiate1_substEnvAt e x d ρK hcl hx]

theorem bvarBound_mkAppN : ∀ (es : List KExpr) (f : KExpr),
    f.bvarBound = 0 → (∀ e ∈ es, e.bvarBound = 0) → (Expr.mkAppN f es).bvarBound = 0
  | [], f, hf, _ => hf
  | e :: es, f, hf, hes => by
    simp only [Expr.mkAppN]
    refine bvarBound_mkAppN es (.app f e) ?_ (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
    simp [Expr.bvarBound, hf, hes e (List.mem_cons_self ..)]

/-! ### Direct syntactic translation `srcTermToKExpr` / `srcValToKExpr` -/

/-- Direct syntactic translation of a `Src.Term` into a kernel `KExpr` (using `Red.betaGate`
encoding `(.app (.lam ty body { pw := .never }) v)` for `letE`). -/
def srcTermToKExpr (κ : CId → KKey) : Term → KExpr
  | .var i => .bvar i
  | .sort _ => .sort .zero
  | .const c _ => .const (κ c) []
  | .app f a _ _ => .app (srcTermToKExpr κ f) (srcTermToKExpr κ a)
  | .lam _ d body => .lam (srcTermToKExpr κ d) (srcTermToKExpr κ body) { pw := .never }
  | .pi _ d c => .forallE (srcTermToKExpr κ d) (srcTermToKExpr κ c) { pw := .never }
  | .letE _ _ _ ty v body =>
    .app (.lam (srcTermToKExpr κ ty) (srcTermToKExpr κ body) { pw := .never }) (srcTermToKExpr κ v)
  | .proj s i e => .proj (κ s) i (srcTermToKExpr κ e)
  | .natLit n => .lit (.natVal n)
  | .strLit s => .lit (.strVal s)

/-- Direct syntactic translation of a `Src.Head` into its kernel head expression. -/
def headToKExpr (κ : CId → KKey) : IxCC.Src.Head → KExpr
  | .ctor c => .const (κ c) []
  | .prim op => .const (primKey op) []
  | .quotMk c | .quotLift c | .recr c | .cases c => .const (κ c) []
  | .word _ _ | .array _ | .limb _ => .sort .zero

mutual
/-- Direct syntactic translation of a `Src.Value` into a closed kernel `KExpr`. -/
def srcValToKExpr (κ : CId → KKey) : Value → KExpr
  | .lit n => .lit (.natVal n)
  | .str s => .lit (.strVal s)
  | .con c _ params fields =>
    Expr.mkAppN (.const (κ c) []) (srcSlotsToKExpr κ params ++ srcValsToKExpr κ fields)
  | .clo _ d body ρ _ =>
    substEnvAt 0 (srcSlotsToKExpr κ ρ)
      (.lam (srcTermToKExpr κ d) (srcTermToKExpr κ body) { pw := .never })
  | .pap h _ args =>
    Expr.mkAppN (headToKExpr κ h) (srcSlotsToKExpr κ args)
  | .irr _ _ _ => .sort .zero

def srcSlotToKExpr (κ : CId → KKey) : Slot → KExpr
  | .val v => srcValToKExpr κ v
  | .name t ρ _ => substEnvAt 0 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ t)

def srcSlotsToKExpr (κ : CId → KKey) : List Slot → List KExpr
  | [] => []
  | s :: ss => srcSlotToKExpr κ s :: srcSlotsToKExpr κ ss

def srcValsToKExpr (κ : CId → KKey) : List Value → List KExpr
  | [] => []
  | v :: vs => srcValToKExpr κ v :: srcValsToKExpr κ vs
end

theorem srcSlotsToKExpr_length (κ : CId → KKey) :
    ∀ ss : List Slot, (srcSlotsToKExpr κ ss).length = ss.length
  | [] => rfl
  | _ :: ss => by simp [srcSlotsToKExpr, srcSlotsToKExpr_length κ ss]

theorem srcSlotsToKExpr_append (κ : CId → KKey) :
    ∀ ss₁ ss₂ : List Slot,
      srcSlotsToKExpr κ (ss₁ ++ ss₂) = srcSlotsToKExpr κ ss₁ ++ srcSlotsToKExpr κ ss₂
  | [], _ => rfl
  | _ :: ss₁, ss₂ => by simp [srcSlotsToKExpr, srcSlotsToKExpr_append κ ss₁ ss₂]

theorem srcSlotsToKExpr_map_val (κ : CId → KKey) :
    ∀ vs : List Value, srcSlotsToKExpr κ (vs.map Slot.val) = srcValsToKExpr κ vs
  | [] => rfl
  | _ :: vs => by simp [srcSlotsToKExpr, srcSlotToKExpr, srcValsToKExpr, srcSlotsToKExpr_map_val κ vs]

theorem srcSlotsToKExpr_getElem? (κ : CId → KKey) {ss : List Slot} {i : Nat} {s : Slot}
    (h : ss[i]? = some s) : (srcSlotsToKExpr κ ss)[i]? = some (srcSlotToKExpr κ s) := by
  induction ss generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      exact ih h

/-! ### Pure classical-free computational fragment (`PureSynTerm`, `PureSynProgram`) -/

/-- Decidable check that all bound variables in a `Src.Term` are strictly below `depth`. -/
def termBvarsLt (depth : Nat) : Term → Bool
  | .var i => decide (i < depth)
  | .sort _ | .const _ _ | .natLit _ | .strLit _ => true
  | .app f a _ _ => termBvarsLt depth f && termBvarsLt depth a
  | .lam _ d body | .pi _ d body => termBvarsLt depth d && termBvarsLt (depth + 1) body
  | .letE _ _ _ ty v body =>
    termBvarsLt depth ty && termBvarsLt depth v && termBvarsLt (depth + 1) body
  | .proj _ _ e => termBvarsLt depth e

theorem bvarBound_srcTermToKExpr_le (κ : CId → KKey) :
    ∀ {depth : Nat} {t : Term},
      termBvarsLt depth t = true → (srcTermToKExpr κ t).bvarBound ≤ depth
  | _, .var i, h => by
    simp only [termBvarsLt, decide_eq_true_eq] at h
    simp [srcTermToKExpr, Expr.bvarBound]; omega
  | _, .sort _, _ | _, .const _ _, _ | _, .natLit _, _ | _, .strLit _, _ => by
    simp [srcTermToKExpr, Expr.bvarBound]
  | _, .app f a _ _, h => by
    simp only [termBvarsLt, Bool.and_eq_true] at h
    simp only [srcTermToKExpr, Expr.bvarBound, Nat.max_le]
    exact ⟨bvarBound_srcTermToKExpr_le κ h.1, bvarBound_srcTermToKExpr_le κ h.2⟩
  | _, .lam _ d body, h => by
    simp only [termBvarsLt, Bool.and_eq_true] at h
    simp only [srcTermToKExpr, Expr.bvarBound, Nat.max_le]
    have h1 := bvarBound_srcTermToKExpr_le κ h.1
    have h2 := bvarBound_srcTermToKExpr_le κ h.2
    exact ⟨h1, by omega⟩
  | _, .pi _ d c, h => by
    simp only [termBvarsLt, Bool.and_eq_true] at h
    simp only [srcTermToKExpr, Expr.bvarBound, Nat.max_le]
    have h1 := bvarBound_srcTermToKExpr_le κ h.1
    have h2 := bvarBound_srcTermToKExpr_le κ h.2
    exact ⟨h1, by omega⟩
  | _, .letE _ _ _ ty v body, h => by
    simp only [termBvarsLt, Bool.and_eq_true] at h
    simp only [srcTermToKExpr, Expr.bvarBound, Nat.max_le]
    have h1 := bvarBound_srcTermToKExpr_le κ h.1.1
    have h2 := bvarBound_srcTermToKExpr_le κ h.1.2
    have h3 := bvarBound_srcTermToKExpr_le κ h.2
    exact ⟨⟨h1, by omega⟩, h2⟩
  | _, .proj _ _ e, h => by
    simp only [termBvarsLt] at h
    simp only [srcTermToKExpr, Expr.bvarBound]
    exact bvarBound_srcTermToKExpr_le κ h

/-- `Nat` primitives whose kernel acceleration (`Red.natPred` / `Red.natOp`) agrees
unconditionally with `Src.PrimOp.evalLits` (no exponent cap). -/
def pureSynPrimOp : IxCC.Src.PrimOp → Bool
  | .add | .sub | .mul | .div | .mod | .gcd | .beq | .ble | .land | .lor | .xor | .pred => true
  | .pow | .shiftLeft | .shiftRight => false

/-- Inductive characterization of the pure classical-free computational fragment:
variables `< depth`, `Nat` literals, computational lambdas (`propWhen = .never`), strict
relevant applications (`.strict`, `.rel`), relevant `let` bindings (`.rel`), safe monomorphic
non-opaque δ-definitions, monomorphic constructors, and supported `Nat` primitives — excluding
axioms, theorems, opaques, quotients, recursors, and universe-polymorphic `Sort` elimination. -/
inductive PureSynTerm (p : Program) (S : CId → Prop) : Nat → Term → Prop where
  | var {depth i : Nat} : i < depth → PureSynTerm p S depth (.var i)
  | natLit {depth : Nat} (n : Nat) : PureSynTerm p S depth (.natLit n)
  | lam {depth : Nat} {b : IxCC.Src.Binder} {d body : Term} :
      b.propWhen = .never → termBvarsLt depth d = true → PureSynTerm p S (depth + 1) body →
      PureSynTerm p S depth (.lam b d body)
  | app {depth : Nat} {f a : Term} :
      PureSynTerm p S depth f → PureSynTerm p S depth a →
      PureSynTerm p S depth (.app f a .strict .rel)
  | letE {depth : Nat} {nonDep : Bool} {lm : IxCC.Ixon.V3.LetMode} {ty v body : Term} :
      termBvarsLt depth ty = true → PureSynTerm p S depth v → PureSynTerm p S (depth + 1) body →
      PureSynTerm p S depth (.letE nonDep lm .rel ty v body)
  | constDefn {depth : Nat} {c : CId} {ty v : Term} :
      S c → p.table.resolveOf c = none → p.decl? c = some (.defn .defn .safe 0 ty v) →
      PureSynTerm p S depth (.const c [])
  | constCtor {depth : Nat} {c : CId} {safe : Bool} {ind cidx np nf : Nat} {ty : Term} :
      S c → p.table.resolveOf c = none → p.decl? c = some (.ctor safe 0 ind cidx np nf ty) →
      PureSynTerm p S depth (.const c [])
  | constPrim {depth : Nat} {c : CId} {op : IxCC.Src.PrimOp} :
      S c → p.table.resolveOf c = some (.prim op) → pureSynPrimOp op = true →
      PureSynTerm p S depth (.const c [])

/-- Decidable Boolean checker for `PureSynTerm p (· ∈ Sl) depth t`. -/
def pureSynTermB (p : Program) (Sl : List CId) (depth : Nat) : Term → Bool
  | .var i => decide (i < depth)
  | .natLit _ => true
  | .lam b d body =>
    decide (b.propWhen = .never) && termBvarsLt depth d && pureSynTermB p Sl (depth + 1) body
  | .app f a m r =>
    decide (m = .strict) && decide (r = .rel) &&
      pureSynTermB p Sl depth f && pureSynTermB p Sl depth a
  | .letE _ _ r ty v body =>
    decide (r = .rel) && termBvarsLt depth ty &&
      pureSynTermB p Sl depth v && pureSynTermB p Sl (depth + 1) body
  | .const c us =>
    us.isEmpty && decide (c ∈ Sl) &&
    match p.table.resolveOf c with
    | none =>
      match p.decl? c with
      | some (.defn .defn .safe 0 _ _) => true
      | some (.ctor _ 0 _ _ _ _ _) => true
      | _ => false
    | some (.prim op) => pureSynPrimOp op
    | _ => false
  | _ => false

theorem pureSynTerm_of_check {p : Program} {Sl : List CId} :
    ∀ {depth : Nat} {t : Term}, pureSynTermB p Sl depth t = true → PureSynTerm p (· ∈ Sl) depth t
  | _, .var i, h => by
    simp only [pureSynTermB, decide_eq_true_eq] at h
    exact .var h
  | _, .natLit n, _ => .natLit n
  | _, .lam b d body, h => by
    simp only [pureSynTermB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .lam h.1.1 h.1.2 (pureSynTerm_of_check h.2)
  | _, .app f a m r, h => by
    simp only [pureSynTermB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hf⟩, ha⟩ := h
    exact .app (pureSynTerm_of_check hf) (pureSynTerm_of_check ha)
  | _, .letE nonDep lm r ty v body, h => by
    simp only [pureSynTermB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hty⟩, hv⟩, hb⟩ := h
    exact .letE hty (pureSynTerm_of_check hv) (pureSynTerm_of_check hb)
  | _, .const c us, h => by
    simp only [pureSynTermB, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hc⟩, hres⟩ := h
    cases hr : p.table.resolveOf c with
    | none =>
      simp only [hr] at hres
      cases hd : p.decl? c with
      | none => simp [hd] at hres
      | some d =>
        simp only [hd] at hres
        cases d with
        | defn kd sf lvls ty v =>
          cases kd <;> cases sf <;> cases lvls <;> simp at hres
          exact .constDefn hc hr hd
        | ctor safe lvls ind cidx np nf ty =>
          cases lvls <;> simp at hres
          exact .constCtor hc hr hd
        | _ => simp at hres
    | some r =>
      simp only [hr] at hres
      cases r with
      | prim op => exact .constPrim hc hr hres
      | _ => cases hres
  | _, .sort _, h | _, .pi _ _ _, h | _, .proj _ _ _, h | _, .strLit _, h => by
    simp [pureSynTermB] at h

theorem pureSynTerm_bvarsLt {p : Program} {S : CId → Prop} :
    ∀ {depth : Nat} {t : Term}, PureSynTerm p S depth t → termBvarsLt depth t = true
  | _, _, .var h => by simp [termBvarsLt, h]
  | _, _, .natLit _ => rfl
  | _, _, .lam _ hd hb => by simp [termBvarsLt, hd, pureSynTerm_bvarsLt hb]
  | _, _, .app hf ha => by simp [termBvarsLt, pureSynTerm_bvarsLt hf, pureSynTerm_bvarsLt ha]
  | _, _, .letE hty hv hb => by
    simp [termBvarsLt, hty, pureSynTerm_bvarsLt hv, pureSynTerm_bvarsLt hb]
  | _, _, .constDefn _ _ _ | _, _, .constCtor _ _ _ | _, _, .constPrim _ _ _ => rfl

mutual
/-- Runtime value invariant for the pure classical-free computational fragment. -/
inductive PureSynVal (p : Program) (env : KEnv) (S : CId → Prop) : Value → Prop where
  | lit (n : Nat) : PureSynVal p env S (.lit n)
  | con {c : CId} {params : List Slot} {fields : List Value} :
      PureSynSlots p env S params → PureSynVals p env S fields →
      PureSynVal p env S (.con c [] params fields)
  | clo {b : IxCC.Src.Binder} {d body : Term} {ρ : List Slot} :
      b.propWhen = .never →
      termBvarsLt ρ.length d = true →
      PureSynTerm p S (ρ.length + 1) body →
      PureSynSlots p env S ρ →
      PureSynVal p env S (.clo b d body ρ [])
  | papCtor {c : CId} {args : List Slot} :
      S c →
      (∃ safe ind cidx np nf ty, p.decl? c = some (.ctor safe 0 ind cidx np nf ty)) →
      args.length < p.headArity (.ctor c) →
      PureSynSlots p env S args →
      PureSynVal p env S (.pap (.ctor c) [] args)
  | papPrim {op : IxCC.Src.PrimOp} {args : List Slot} :
      pureSynPrimOp op = true →
      natOpStored env (primKey op) = true →
      args.length < p.headArity (.prim op) →
      PureSynSlots p env S args →
      PureSynVal p env S (.pap (.prim op) [] args)

inductive PureSynSlots (p : Program) (env : KEnv) (S : CId → Prop) : List Slot → Prop where
  | nil : PureSynSlots p env S []
  | cons {v : Value} {ss : List Slot} :
      PureSynVal p env S v → PureSynSlots p env S ss → PureSynSlots p env S (.val v :: ss)

inductive PureSynVals (p : Program) (env : KEnv) (S : CId → Prop) : List Value → Prop where
  | nil : PureSynVals p env S []
  | cons {v : Value} {vs : List Value} :
      PureSynVal p env S v → PureSynVals p env S vs → PureSynVals p env S (v :: vs)
end

private theorem pureSynSlots_append {p : Program} {env : KEnv} {S : CId → Prop} :
    ∀ {ss₁ ss₂ : List Slot},
      PureSynSlots p env S ss₁ → PureSynSlots p env S ss₂ → PureSynSlots p env S (ss₁ ++ ss₂)
  | _, _, .nil, h₂ => h₂
  | _, _, .cons hv h₁, h₂ => .cons hv (pureSynSlots_append h₁ h₂)

private theorem pureSynSlots_take {p : Program} {env : KEnv} {S : CId → Prop} :
    ∀ (n : Nat) {ss : List Slot}, PureSynSlots p env S ss → PureSynSlots p env S (ss.take n)
  | 0, _, _ => .nil
  | _ + 1, [], .nil => .nil
  | n + 1, _ :: _, .cons hv h => .cons hv (pureSynSlots_take n h)

private theorem pureSynSlots_drop {p : Program} {env : KEnv} {S : CId → Prop} :
    ∀ (n : Nat) {ss : List Slot}, PureSynSlots p env S ss → PureSynSlots p env S (ss.drop n)
  | 0, _, h => h
  | _ + 1, [], .nil => .nil
  | n + 1, _ :: _, .cons _ h => pureSynSlots_drop n h

private theorem pureSynSlots_getElem? {p : Program} {env : KEnv} {S : CId → Prop} :
    ∀ {ss : List Slot} {i : Nat} {s : Slot},
      PureSynSlots p env S ss → ss[i]? = some s → ∃ v, s = .val v ∧ PureSynVal p env S v
  | [], _, _, .nil, h => by simp at h
  | _ :: _, 0, _, .cons hv _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨_, h.symm, hv⟩
  | _ :: _, i + 1, _, .cons _ hs, h => by
    simp only [List.getElem?_cons_succ] at h
    exact pureSynSlots_getElem? hs h

private theorem forceAll_pureSynSlots {p : Program} {env : KEnv} {S : CId → Prop} {k : Nat} :
    ∀ {ss : List Slot}, PureSynSlots p env S ss →
      ∃ vs, IxCC.Src.forceAll p k ss = .ok vs ∧ ss = vs.map Slot.val ∧ PureSynVals p env S vs
  | _, .nil => ⟨[], IxCC.Src.forceAll_nil p k, rfl, .nil⟩
  | _, .cons hv hs => by
    obtain ⟨vs, hfa, hmap, hvs⟩ := forceAll_pureSynSlots (k := k) hs
    refine ⟨_ :: vs, ?_, by simp [hmap], .cons hv hvs⟩
    rw [IxCC.Src.forceAll_cons, IxCC.Src.force_val]
    simp [hfa]

private theorem bvarBound_pureSyn_aux {p : Program} {env : KEnv} {S : CId → Prop} (κ : CId → KKey) :
    (∀ v, PureSynVal p env S v → (srcValToKExpr κ v).bvarBound = 0) ∧
    (∀ ss, PureSynSlots p env S ss → ∀ e ∈ srcSlotsToKExpr κ ss, e.bvarBound = 0) ∧
    (∀ vs, PureSynVals p env S vs → ∀ e ∈ srcValsToKExpr κ vs, e.bvarBound = 0) := by
  have go : ∀ n,
      (∀ v, sizeOf v < n → PureSynVal p env S v → (srcValToKExpr κ v).bvarBound = 0) ∧
      (∀ ss, sizeOf ss < n → PureSynSlots p env S ss → ∀ e ∈ srcSlotsToKExpr κ ss, e.bvarBound = 0) ∧
      (∀ vs, sizeOf vs < n → PureSynVals p env S vs → ∀ e ∈ srcValsToKExpr κ vs, e.bvarBound = 0) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun _ h => absurd h (Nat.not_lt_zero _),
             fun _ h => absurd h (Nat.not_lt_zero _),
             fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨ihV, ihS, ihVs⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro v hsz hv
        cases hv with
        | lit _ => rfl
        | con hps hfs =>
          simp only [srcValToKExpr]
          refine bvarBound_mkAppN _ _ rfl fun e he => ?_
          rcases List.mem_append.mp he with he | he
          · exact ihS _ (by simp only [Value.con.sizeOf_spec] at hsz; omega) hps e he
          · exact ihVs _ (by simp only [Value.con.sizeOf_spec] at hsz; omega) hfs e he
        | @clo _ d body ρ _ hd hb hρ =>
          simp only [srcValToKExpr]
          have hρcl : ∀ e ∈ srcSlotsToKExpr κ ρ, e.bvarBound = 0 :=
            ihS ρ (by simp only [Value.clo.sizeOf_spec] at hsz; omega) hρ
          have hlam : (Expr.lam (srcTermToKExpr κ d) (srcTermToKExpr κ body) { pw := .never }).bvarBound ≤
              0 + (srcSlotsToKExpr κ ρ).length := by
            rw [srcSlotsToKExpr_length, Nat.zero_add]
            simp only [Expr.bvarBound, Nat.max_le]
            have h1 := bvarBound_srcTermToKExpr_le κ hd
            have h2 := bvarBound_srcTermToKExpr_le κ (pureSynTerm_bvarsLt hb)
            exact ⟨h1, by omega⟩
          exact Nat.le_zero.mp (bvarBound_substEnvAt _ 0 _ hρcl hlam)
        | papCtor _ _ _ hargs =>
          simp only [srcValToKExpr, headToKExpr]
          exact bvarBound_mkAppN _ _ rfl
            (ihS _ (by simp only [Value.pap.sizeOf_spec] at hsz; omega) hargs)
        | papPrim _ _ _ hargs =>
          simp only [srcValToKExpr, headToKExpr]
          exact bvarBound_mkAppN _ _ rfl
            (ihS _ (by simp only [Value.pap.sizeOf_spec] at hsz; omega) hargs)
      · intro ss hsz hss e he
        cases hss with
        | nil => simp [srcSlotsToKExpr] at he
        | cons hv hs =>
          simp only [srcSlotsToKExpr, srcSlotToKExpr, List.mem_cons] at he
          rcases he with rfl | he
          · exact ihV _ (by simp only [List.cons.sizeOf_spec, Slot.val.sizeOf_spec] at hsz; omega) hv
          · exact ihS _ (by simp only [List.cons.sizeOf_spec] at hsz; omega) hs e he
      · intro vs hsz hvs e he
        cases hvs with
        | nil => simp [srcValsToKExpr] at he
        | cons hv hs =>
          simp only [srcValsToKExpr, List.mem_cons] at he
          rcases he with rfl | he
          · exact ihV _ (by simp only [List.cons.sizeOf_spec] at hsz; omega) hv
          · exact ihVs _ (by simp only [List.cons.sizeOf_spec] at hsz; omega) hs e he
  exact ⟨fun v hv => (go (sizeOf v + 1)).1 v (Nat.lt_succ_self _) hv,
         fun ss hss => (go (sizeOf ss + 1)).2.1 ss (Nat.lt_succ_self _) hss,
         fun vs hvs => (go (sizeOf vs + 1)).2.2 vs (Nat.lt_succ_self _) hvs⟩

/-- Pure classical-free program correspondence between `Src.Program` and `KEnv` (ZERO model /
set-theory hypotheses). -/
structure PureSynProgram (p : Program) (env : KEnv) (κ : CId → KKey) (S : CId → Prop) : Prop where
  defns : ∀ c ty v, S c → p.table.resolveOf c = none →
    p.decl? c = some (.defn .defn .safe 0 ty v) →
    PureSynTerm p S 0 v ∧
    ∃ (cv : ConstantVal .anon) (val : KExpr) (hint : ReducibilityHint),
      env.find? (κ c) = some (.defnInfo cv val hint) ∧
      cv.levelParams = [] ∧
      Ix.Kernel.Rules.Red env 0 val (srcTermToKExpr κ v)
  natZero : ∀ c, p.known.natZero = some c →
    κ c = natZeroName ∧ natLitSupported env = true ∧
    ∃ safe ind cidx ty, p.decl? c = some (.ctor safe 0 ind cidx 0 0 ty)
  natSucc : ∀ c, p.known.natSucc = some c →
    κ c = natSuccName ∧ natLitSupported env = true ∧
    ∃ safe ind cidx ty, p.decl? c = some (.ctor safe 0 ind cidx 0 1 ty)
  prims : ∀ c op, S c → p.table.resolveOf c = some (.prim op) → pureSynPrimOp op = true →
    κ c = primKey op ∧ natOpStored env (primKey op) = true
  boolTrue : ∀ c, p.known.boolTrue = some c → κ c = boolTrueName
  boolFalse : ∀ c, p.known.boolFalse = some c → κ c = boolFalseName

/-- Decidable Boolean checker for `PureSynProgram p env κ (· ∈ Sl)`. -/
def pureSynProgramB (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId) : Bool :=
  Sl.all (fun c =>
    match p.table.resolveOf c with
    | none =>
      match p.decl? c with
      | some (.defn .defn .safe 0 _ v) =>
        pureSynTermB p Sl 0 v &&
        match env.find? (κ c) with
        | some (.defnInfo cv val _) =>
          cv.levelParams.isEmpty && decide (val = srcTermToKExpr κ v)
        | _ => false
      | _ => true
    | some (.prim op) =>
      if pureSynPrimOp op then
        decide (κ c = primKey op) && natOpStored env (primKey op)
      else true
    | _ => true) &&
  (match p.known.natZero with
   | none => true
   | some c =>
     decide (κ c = natZeroName) && natLitSupported env &&
     match p.decl? c with
     | some (.ctor _ 0 _ _ 0 0 _) => true
     | _ => false) &&
  (match p.known.natSucc with
   | none => true
   | some c =>
     decide (κ c = natSuccName) && natLitSupported env &&
     match p.decl? c with
     | some (.ctor _ 0 _ _ 0 1 _) => true
     | _ => false) &&
  (match p.known.boolTrue with
   | none => true
   | some c => decide (κ c = boolTrueName)) &&
  (match p.known.boolFalse with
   | none => true
   | some c => decide (κ c = boolFalseName))

theorem pureSynProgram_of_check {p : Program} {env : KEnv} {κ : CId → KKey} {Sl : List CId}
    (h : pureSynProgramB p env κ Sl = true) :
    PureSynProgram p env κ (· ∈ Sl) := by
  unfold pureSynProgramB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hSl, hZ⟩, hS⟩, hT⟩, hF⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c ty v hc hr hd
    have hc' := hSl c hc
    simp only [hr, hd, Bool.and_eq_true] at hc'
    refine ⟨pureSynTerm_of_check hc'.1, ?_⟩
    cases hf : env.find? (κ c) with
    | none => simp [hf] at hc'
    | some ci =>
      simp only [hf] at hc'
      cases ci with
      | defnInfo cv val hint =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hc'
        exact ⟨cv, val, hint, rfl, hc'.2.1, hc'.2.2 ▸ .refl⟩
      | _ => simp at hc'
  · intro c hc
    simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hZ
    refine ⟨hZ.1.1, hZ.1.2, ?_⟩
    cases hd : p.decl? c with
    | none => simp [hd] at hZ
    | some d =>
      simp only [hd] at hZ
      cases d with
      | ctor safe lvls ind cidx np nf ty =>
        cases lvls <;> cases np <;> cases nf <;> simp at hZ
        exact ⟨safe, ind, cidx, ty, rfl⟩
      | _ => simp at hZ
  · intro c hc
    simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hS
    refine ⟨hS.1.1, hS.1.2, ?_⟩
    cases hd : p.decl? c with
    | none => simp [hd] at hS
    | some d =>
      simp only [hd] at hS
      cases d with
      | ctor safe lvls ind cidx np nf ty =>
        cases lvls <;> cases np <;> cases nf <;> try simp at hS
        rename_i nf'
        cases nf' with
        | zero => exact ⟨safe, ind, cidx, ty, rfl⟩
        | succ _ => simp at hS
      | _ => simp at hS
  · intro c op hc hr hop
    have hc' := hSl c hc
    simp only [hr, hop, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc'
    exact hc'
  · intro c hc
    simp only [hc, decide_eq_true_eq] at hT
    exact hT
  · intro c hc
    simp only [hc, decide_eq_true_eq] at hF
    exact hF

/-! ### Direct syntactic `Red` and `DefEq` simulation theorems -/

private theorem litArgs_eq_some :
    ∀ {vs : List Value} {ns : List Nat},
      IxCC.Src.litArgs vs = some ns → vs = ns.map Value.lit
  | [], ns, h => by
    simp only [IxCC.Src.litArgs, Option.some.injEq] at h
    subst h; rfl
  | .lit n :: vs, ns, h => by
    simp only [IxCC.Src.litArgs] at h
    cases hl : IxCC.Src.litArgs vs with
    | none => simp [hl] at h
    | some ns' =>
      simp only [hl, Option.map_some, Option.some.injEq] at h
      subst h
      simp [litArgs_eq_some hl]
  | .str _ :: _, _, h | .con _ _ _ _ :: _, _, h | .clo _ _ _ _ _ :: _, _, h
  | .pap _ _ _ :: _, _, h | .irr _ _ _ :: _, _, h => by simp [IxCC.Src.litArgs] at h

private theorem pureSyn_prim_natOpResult {op : IxCC.Src.PrimOp} (hop : pureSynPrimOp op = true)
    (har : op.arity = 2) (a b : Nat) :
    (primKey op : KKey) ∈ (Ix.Kernel.Rules.natBinOpNames : List KKey) ∧
    match op.eval2 a b with
    | .nat r => natOpResult (md := .anon) (primKey op) a b = some (.lit (.natVal r))
    | .bool r => natOpResult (md := .anon) (primKey op) a b =
        some (.const (if r then boolTrueName else boolFalseName) []) := by
  cases op with
  | add =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
  | sub =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
  | mul =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
  | div =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames, natDivModNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
    by_cases hb : b = 0 <;> simp [hb]
  | mod =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames, natDivModNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
    by_cases hb : b = 0 <;> simp [hb]
  | gcd =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames, natDivModNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
  | land =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames, natDivModNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
    rfl
  | lor =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames, natDivModNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
    rfl
  | xor =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames, natDivModNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
    rfl
  | beq =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
    by_cases hab : a = b <;> simp [hab]
  | ble =>
    refine ⟨by simp [primKey, Ix.Kernel.Rules.natBinOpNames], ?_⟩
    simp only [IxCC.Src.PrimOp.eval2, primKey, natOpResult]
    repeat rw [ite_eq_right (by decide)]
    simp only [↓reduceIte]
    by_cases hab : a ≤ b <;> simp [hab]
  | pred => simp [IxCC.Src.PrimOp.arity] at har
  | pow | shiftLeft | shiftRight => simp [pureSynPrimOp] at hop

private theorem pureSrc_fire_ctor_to_red {p : Program} {env : KEnv} {κ : CId → KKey}
    {S : CId → Prop} (hP : PureSynProgram p env κ S) {k : Nat} {c : CId}
    {safe : Bool} {ind cidx np nf : Nat} {ty : Term}
    (hd : p.decl? c = some (.ctor safe 0 ind cidx np nf ty))
    {args : List Slot} {v : Value}
    (hlen : args.length = np + nf) (hargs : PureSynSlots p env S args)
    (hfire : IxCC.Src.fire p k (.ctor c) [] args = .ok v) :
    Ix.Kernel.Rules.Red env 0 (Expr.mkAppN (.const (κ c) []) (srcSlotsToKExpr κ args))
      (srcValToKExpr κ v) ∧ PureSynVal p env S v := by
  simp only [IxCC.Src.fire_ctor, hd] at hfire
  obtain ⟨fields, hfa, hdrop, hfields⟩ := forceAll_pureSynSlots (k := k) (pureSynSlots_drop np hargs)
  rw [hfa] at hfire
  simp only [IxCC.Sem.Result.bind, IxCC.Src.ctorResult] at hfire
  cases hZ : (some c == p.known.natZero) with
  | true =>
    simp only [hZ, ↓reduceIte, IxCC.Sem.Result.ok.injEq] at hfire
    subst hfire
    obtain ⟨hkZ, hsup, safe', ind', cidx', ty', hd'⟩ := hP.natZero c (beq_iff_eq.mp hZ).symm
    rw [hd] at hd'; injection hd' with hd''; injection hd'' with _ _ _ _ hnp0 hnf0 _
    subst hnp0 hnf0
    have hnil : args = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact ⟨by simp [Expr.mkAppN, srcSlotsToKExpr, srcValToKExpr, hkZ]; exact .natZeroLit hsup, .lit 0⟩
  | false =>
    simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hfire
    cases hS : (some c == p.known.natSucc) with
    | true =>
      simp only [hS, ↓reduceIte] at hfire
      obtain ⟨hkS, hsup, safe', ind', cidx', ty', hd'⟩ := hP.natSucc c (beq_iff_eq.mp hS).symm
      rw [hd] at hd'; injection hd' with hd''; injection hd'' with _ _ _ _ hnp0 hnf1 _
      subst hnp0 hnf1
      cases fields with
      | nil => simp at hfire
      | cons f0 rest =>
        cases rest with
        | cons _ _ => simp at hfire
        | nil =>
          cases f0 with
          | lit n =>
            simp only [IxCC.Sem.Result.ok.injEq] at hfire
            subst hfire
            simp only [List.drop_zero, List.map_cons, List.map_nil] at hdrop
            rw [hdrop]
            refine ⟨?_, .lit (n + 1)⟩
            simp only [srcSlotsToKExpr, srcSlotToKExpr, srcValToKExpr, Expr.mkAppN, hkS]
            exact .natSucc hsup .refl rfl
          | _ => simp at hfire
    | false =>
      simp only [hS, Bool.false_eq_true, ↓reduceIte, IxCC.Sem.Result.ok.injEq] at hfire
      subst hfire
      refine ⟨?_, .con (pureSynSlots_take np hargs) hfields⟩
      simp only [srcValToKExpr]
      rw [← srcSlotsToKExpr_map_val κ fields, ← hdrop, ← srcSlotsToKExpr_append,
        List.take_append_drop]
      exact .refl

private theorem pureSrc_fire_prim_to_red {p : Program} {env : KEnv} {κ : CId → KKey}
    {S : CId → Prop} (hP : PureSynProgram p env κ S) {k : Nat} {op : IxCC.Src.PrimOp}
    (hop : pureSynPrimOp op = true)
    (hstored : natOpStored env (primKey op) = true)
    {args : List Slot} {v : Value}
    (hargs : PureSynSlots p env S args)
    (hfire : IxCC.Src.fire p k (.prim op) [] args = .ok v) :
    Ix.Kernel.Rules.Red env 0 (Expr.mkAppN (.const (primKey op) []) (srcSlotsToKExpr κ args))
      (srcValToKExpr κ v) ∧ PureSynVal p env S v := by
  rw [IxCC.Src.fire_prim] at hfire
  obtain ⟨vs, hfa, hmap, _⟩ := forceAll_pureSynSlots (k := k) hargs
  rw [hfa, IxCC.Sem.Result.bind] at hfire
  unfold IxCC.Src.primValue at hfire
  cases hl : IxCC.Src.litArgs vs with
  | none => simp [hl] at hfire
  | some ns =>
    simp only [hl] at hfire
    have hvs : vs = ns.map Value.lit := litArgs_eq_some hl
    cases hev : op.evalLits ns with
    | none => simp [hev] at hfire
    | some r =>
      simp only [hev] at hfire
      cases ns with
      | nil => simp [IxCC.Src.PrimOp.evalLits] at hev
      | cons a ns1 =>
        cases ns1 with
        | nil =>
          simp only [IxCC.Src.PrimOp.evalLits] at hev
          split at hev
          · rename_i har1
            cases op with
            | pred =>
              simp only [IxCC.Src.PrimOp.eval2, Option.some.injEq] at hev
              subst hev
              simp only [IxCC.Sem.Result.ok.injEq] at hfire
              subst hfire
              rw [hmap, hvs]
              refine ⟨?_, .lit (a - 1)⟩
              simp only [List.map_cons, List.map_nil, srcSlotsToKExpr, srcSlotToKExpr,
                srcValToKExpr, Expr.mkAppN, primKey]
              exact .natPred hstored .refl rfl
            | _ => simp [IxCC.Src.PrimOp.arity] at har1
          · cases hev
        | cons b ns2 =>
          cases ns2 with
          | cons _ _ => simp [IxCC.Src.PrimOp.evalLits] at hev
          | nil =>
            simp only [IxCC.Src.PrimOp.evalLits] at hev
            split at hev
            · rename_i har2
              have har2' : op.arity = 2 := by simpa using har2
              simp only [Option.some.injEq] at hev
              subst hev
              obtain ⟨hmem, hres⟩ := pureSyn_prim_natOpResult hop har2' a b
              rw [hmap, hvs]
              simp only [List.map_cons, List.map_nil, srcSlotsToKExpr, srcSlotToKExpr,
                srcValToKExpr, Expr.mkAppN]
              cases hE : op.eval2 a b with
              | nat n =>
                rw [hE] at hfire hres
                simp only [IxCC.Sem.Result.ok.injEq] at hfire
                subst hfire
                exact ⟨.natOp hmem hstored .refl rfl .refl rfl hres, .lit n⟩
              | bool bres =>
                rw [hE] at hfire hres
                unfold IxCC.Src.Program.boolValue at hfire
                cases bres with
                | true =>
                  simp only [↓reduceIte] at hfire hres
                  cases hbt : p.known.boolTrue with
                  | none => simp [hbt] at hfire
                  | some cT =>
                    simp only [hbt, IxCC.Sem.Result.ok.injEq] at hfire
                    subst hfire
                    have hkT := hP.boolTrue cT hbt
                    refine ⟨?_, .con .nil .nil⟩
                    simp only [srcValToKExpr, srcSlotsToKExpr, srcValsToKExpr, List.append_nil,
                      Expr.mkAppN, hkT]
                    exact .natOp hmem hstored .refl rfl .refl rfl hres
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hfire hres
                  cases hbf : p.known.boolFalse with
                  | none => simp [hbf] at hfire
                  | some cF =>
                    simp only [hbf, IxCC.Sem.Result.ok.injEq] at hfire
                    subst hfire
                    have hkF := hP.boolFalse cF hbf
                    refine ⟨?_, .con .nil .nil⟩
                    simp only [srcValToKExpr, srcSlotsToKExpr, srcValsToKExpr, List.append_nil,
                      Expr.mkAppN, hkF]
                    exact .natOp hmem hstored .refl rfl .refl rfl hres
            · cases hev

private theorem pureSrc_eval_apply_to_red {p : Program} {env : KEnv} {κ : CId → KKey}
    {S : CId → Prop} (hP : PureSynProgram p env κ S) :
    ∀ k : Nat,
      (∀ {f a v : Value},
        PureSynVal p env S f → PureSynVal p env S a →
        IxCC.Src.apply p k f (.val a) = .ok v →
        Ix.Kernel.Rules.Red env 0 (.app (srcValToKExpr κ f) (srcValToKExpr κ a))
          (srcValToKExpr κ v) ∧ PureSynVal p env S v) ∧
      (∀ {ρ : List Slot} {t : Term} {v : Value},
        PureSynTerm p S ρ.length t → PureSynSlots p env S ρ →
        IxCC.Src.eval p k [] ρ t = .ok v →
        Ix.Kernel.Rules.Red env 0 (substEnvAt 0 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ t))
          (srcValToKExpr κ v) ∧ PureSynVal p env S v) := by
  intro k
  induction k with
  | zero =>
    have hApply0 : ∀ {f a v : Value},
        PureSynVal p env S f → PureSynVal p env S a →
        IxCC.Src.apply p 0 f (.val a) = .ok v →
        Ix.Kernel.Rules.Red env 0 (.app (srcValToKExpr κ f) (srcValToKExpr κ a))
          (srcValToKExpr κ v) ∧ PureSynVal p env S v := by
      intro f a v hf ha happ
      cases hf with
      | lit _ | con _ _ =>
        rw [IxCC.Src.apply_other _ _ _ _ (by intro _ _ _ _ _ h; cases h)
          (by intro _ _ _ h; cases h)] at happ
        cases happ
      | clo hpw _ _ _ =>
        rw [IxCC.Src.apply_clo, hpw] at happ
        simp [IxCC.Src.PropWhen.allowsBeta, IxCC.Src.PropWhen.holds, IxCC.Sem.later_zero] at happ
      | @papCtor c args hc hd hlt hargs =>
        rw [IxCC.Src.apply_pap] at happ
        obtain ⟨safe, ind, cidx, np, nf, ty, hdecl⟩ := hd
        have har : p.headArity (.ctor c) = np + nf := by simp [IxCC.Src.Program.headArity, hdecl]
        have hargs' : PureSynSlots p env S (args ++ [.val a]) :=
          pureSynSlots_append hargs (.cons ha .nil)
        have hEqApp : Expr.mkAppN (.const (κ c) []) (srcSlotsToKExpr κ (args ++ [.val a])) =
            .app (srcValToKExpr κ (.pap (.ctor c) [] args)) (srcValToKExpr κ a) := by
          simp only [srcValToKExpr, headToKExpr, srcSlotsToKExpr_append, srcSlotsToKExpr,
            srcSlotToKExpr, Ix.Kernel.Rules.Expr.mkAppN_append_one']
        split at happ
        · rename_i heq
          have hlen : (args ++ [Slot.val a]).length = np + nf := by simpa [har] using heq
          obtain ⟨hred, hval⟩ := pureSrc_fire_ctor_to_red hP hdecl hlen hargs' happ
          rw [hEqApp] at hred
          exact ⟨hred, hval⟩
        · split at happ
          · rename_i hlt'
            simp only [IxCC.Sem.Result.ok.injEq] at happ
            subst happ
            refine ⟨?_, .papCtor hc ⟨safe, ind, cidx, np, nf, ty, hdecl⟩ hlt' hargs'⟩
            simp only [srcValToKExpr, headToKExpr, srcSlotsToKExpr_append, srcSlotsToKExpr,
              srcSlotToKExpr, Ix.Kernel.Rules.Expr.mkAppN_append_one']
            exact .refl
          · cases happ
      | @papPrim op args hop hstored hlt hargs =>
        rw [IxCC.Src.apply_pap] at happ
        have hargs' : PureSynSlots p env S (args ++ [.val a]) :=
          pureSynSlots_append hargs (.cons ha .nil)
        have hEqApp : Expr.mkAppN (.const (primKey op) []) (srcSlotsToKExpr κ (args ++ [.val a])) =
            .app (srcValToKExpr κ (.pap (.prim op) [] args)) (srcValToKExpr κ a) := by
          simp only [srcValToKExpr, headToKExpr, srcSlotsToKExpr_append, srcSlotsToKExpr,
            srcSlotToKExpr, Ix.Kernel.Rules.Expr.mkAppN_append_one']
        split at happ
        · obtain ⟨hred, hval⟩ := pureSrc_fire_prim_to_red hP hop hstored hargs' happ
          rw [hEqApp] at hred
          exact ⟨hred, hval⟩
        · split at happ
          · rename_i hlt'
            simp only [IxCC.Sem.Result.ok.injEq] at happ
            subst happ
            refine ⟨?_, .papPrim hop hstored hlt' hargs'⟩
            simp only [srcValToKExpr, headToKExpr, srcSlotsToKExpr_append, srcSlotsToKExpr,
              srcSlotToKExpr, Ix.Kernel.Rules.Expr.mkAppN_append_one']
            exact .refl
          · cases happ
    refine ⟨hApply0, ?_⟩
    intro ρ t v ht
    generalize hdep : ρ.length = dep at ht
    induction ht generalizing ρ v with
    | @var _ i hi =>
      intro hρ hev
      rw [IxCC.Src.eval_var] at hev
      cases hget : ρ[i]? with
      | none => simp [hget] at hev
      | some s =>
        obtain ⟨v', rfl, hv'⟩ := pureSynSlots_getElem? hρ hget
        simp only [hget, IxCC.Src.force_val, IxCC.Sem.Result.ok.injEq] at hev
        subst hev
        have hgetK := srcSlotsToKExpr_getElem? κ hget
        simp only [srcTermToKExpr, substEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetK,
          srcSlotToKExpr]
        exact ⟨.refl, hv'⟩
    | natLit n =>
      intro _ hev
      rw [IxCC.Src.eval_natLit, IxCC.Sem.Result.ok.injEq] at hev
      subst hev
      exact ⟨.refl, .lit n⟩
    | lam hpw hd hb =>
      intro hρ hev
      rw [IxCC.Src.eval_lam, IxCC.Sem.Result.ok.injEq] at hev
      subst hev
      subst hdep
      exact ⟨.refl, .clo hpw hd hb hρ⟩
    | app hf ha ihf iha =>
      intro hρ hev
      rw [IxCC.Src.eval_app] at hev
      obtain ⟨fv, hfv, hrest⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hev
      simp only [IxCC.Src.Rel.irrAt, IxCC.Src.Rel.irrWhen, IxCC.Src.PropWhen.holds,
        Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨av, hav, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrest
      obtain ⟨hredF, hvF⟩ := ihf hdep hρ hfv
      obtain ⟨hredA, hvA⟩ := iha hdep hρ hav
      obtain ⟨hredApp, hvR⟩ := hApply0 hvF hvA happ
      simp only [srcTermToKExpr, substEnvAt]
      exact ⟨.trans (.appFn hredF) (.trans (.appArg hredA) hredApp), hvR⟩
    | @letE _ _ _ ty _ body hty hv hb ihv ihb =>
      intro hρ hev
      rw [IxCC.Src.eval_letE] at hev
      simp only [IxCC.Src.Rel.irrAt, IxCC.Src.Rel.irrWhen, IxCC.Src.PropWhen.holds,
        Bool.false_eq_true, ↓reduceIte] at hev
      obtain ⟨xv, hxv, hbody⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hev
      obtain ⟨hredV, hvX⟩ := ihv hdep hρ hxv
      obtain ⟨hredB, hvR⟩ := ihb (by simp [hdep]) (.cons hvX hρ) hbody
      simp only [srcTermToKExpr, substEnvAt]
      have hρcl := (bvarBound_pureSyn_aux κ).2.1 _ hρ
      have hxvcl := (bvarBound_pureSyn_aux κ).1 _ hvX
      have hβ : Ix.Kernel.Rules.Red env 0
          (.app (.lam (substEnvAt 0 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ ty))
            (substEnvAt 1 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ body)) { pw := .never })
            (srcValToKExpr κ xv))
          (substEnvAt 0 (srcSlotsToKExpr κ (.val xv :: ρ)) (srcTermToKExpr κ body)) := by
        have h := Ix.Kernel.Rules.Red.betaGate (env := env) (d := 0)
          (ty := substEnvAt 0 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ ty))
          (body := substEnvAt 1 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ body))
          (a := srcValToKExpr κ xv) (mb := { pw := .never }) rfl
        rwa [instantiate1_substEnvAt _ _ 0 _ hρcl hxvcl] at h
      exact ⟨.trans (.appArg hredV) (.trans hβ hredB), hvR⟩
    | constDefn hc hres hdecl =>
      intro _ hev
      simp only [IxCC.Src.eval_const, List.map_nil, IxCC.Src.evalConst_eq, hres, hdecl,
        IxCC.Sem.later_zero] at hev
      cases hev
    | @constCtor _ c safe ind cidx np nf ty hc hres hdecl =>
      intro _ hev
      simp only [IxCC.Src.eval_const, List.map_nil, IxCC.Src.evalConst_eq, hres, hdecl,
        IxCC.Src.headValue_eq] at hev
      simp only [srcTermToKExpr, substEnvAt]
      split at hev
      · rename_i har0
        have har : p.headArity (.ctor c) = np + nf := by simp [IxCC.Src.Program.headArity, hdecl]
        have h0 : ([] : List Slot).length = np + nf := by
          simp only [List.length_nil, har, beq_iff_eq] at har0 ⊢; omega
        obtain ⟨hred, hval⟩ := pureSrc_fire_ctor_to_red hP hdecl h0 .nil hev
        simpa [srcSlotsToKExpr, Expr.mkAppN] using And.intro hred hval
      · rename_i hne0
        simp only [IxCC.Sem.Result.ok.injEq] at hev
        subst hev
        have hpos : 0 < p.headArity (.ctor c) := by
          have : p.headArity (.ctor c) ≠ 0 := by simpa using hne0
          omega
        refine ⟨.refl, .papCtor hc ⟨safe, ind, cidx, np, nf, ty, hdecl⟩ hpos .nil⟩
    | @constPrim _ c op hc hres hop =>
      intro _ hev
      obtain ⟨hkOp, hstored⟩ := hP.prims c op hc hres hop
      simp only [IxCC.Src.eval_const, List.map_nil, IxCC.Src.evalConst_eq, hres,
        IxCC.Src.headValue_eq] at hev
      simp only [srcTermToKExpr, substEnvAt, hkOp]
      split at hev
      · obtain ⟨hred, hval⟩ := pureSrc_fire_prim_to_red hP hop hstored .nil hev
        simpa [srcSlotsToKExpr, Expr.mkAppN] using And.intro hred hval
      · rename_i hne0
        simp only [IxCC.Sem.Result.ok.injEq] at hev
        subst hev
        have hpos : 0 < p.headArity (.prim op) := by
          have : p.headArity (.prim op) ≠ 0 := by simpa using hne0
          omega
        refine ⟨.refl, .papPrim hop hstored hpos .nil⟩
  | succ k ih =>
    obtain ⟨_, ihEval⟩ := ih
    have hApplyS : ∀ {f a v : Value},
        PureSynVal p env S f → PureSynVal p env S a →
        IxCC.Src.apply p (k + 1) f (.val a) = .ok v →
        Ix.Kernel.Rules.Red env 0 (.app (srcValToKExpr κ f) (srcValToKExpr κ a))
          (srcValToKExpr κ v) ∧ PureSynVal p env S v := by
      intro f a v hf ha happ
      cases hf with
      | lit _ | con _ _ =>
        rw [IxCC.Src.apply_other _ _ _ _ (by intro _ _ _ _ _ h; cases h)
          (by intro _ _ _ h; cases h)] at happ
        cases happ
      | @clo b d body ρ' hpw _ hb hρ =>
        rw [IxCC.Src.apply_clo, hpw] at happ
        simp only [IxCC.Src.PropWhen.allowsBeta, IxCC.Src.PropWhen.holds, Bool.not_false,
          ↓reduceIte, IxCC.Sem.later_succ] at happ
        obtain ⟨hredB, hvR⟩ := ihEval (ρ := .val a :: ρ') hb (.cons ha hρ) happ
        have hρcl := (bvarBound_pureSyn_aux κ).2.1 ρ' hρ
        have hacl := (bvarBound_pureSyn_aux κ).1 a ha
        simp only [srcValToKExpr, substEnvAt]
        have hβ : Ix.Kernel.Rules.Red env 0
            (.app (.lam (substEnvAt 0 (srcSlotsToKExpr κ ρ') (srcTermToKExpr κ d))
              (substEnvAt 1 (srcSlotsToKExpr κ ρ') (srcTermToKExpr κ body)) { pw := .never })
              (srcValToKExpr κ a))
            (substEnvAt 0 (srcSlotsToKExpr κ (.val a :: ρ')) (srcTermToKExpr κ body)) := by
          have h := Ix.Kernel.Rules.Red.betaGate (env := env) (d := 0)
            (ty := substEnvAt 0 (srcSlotsToKExpr κ ρ') (srcTermToKExpr κ d))
            (body := substEnvAt 1 (srcSlotsToKExpr κ ρ') (srcTermToKExpr κ body))
            (a := srcValToKExpr κ a) (mb := { pw := .never }) rfl
          rwa [instantiate1_substEnvAt _ _ 0 _ hρcl hacl] at h
        exact ⟨.trans hβ hredB, hvR⟩
      | @papCtor c args hc hd hlt hargs =>
        rw [IxCC.Src.apply_pap] at happ
        obtain ⟨safe, ind, cidx, np, nf, ty, hdecl⟩ := hd
        have har : p.headArity (.ctor c) = np + nf := by simp [IxCC.Src.Program.headArity, hdecl]
        have hargs' : PureSynSlots p env S (args ++ [.val a]) :=
          pureSynSlots_append hargs (.cons ha .nil)
        have hEqApp : Expr.mkAppN (.const (κ c) []) (srcSlotsToKExpr κ (args ++ [.val a])) =
            .app (srcValToKExpr κ (.pap (.ctor c) [] args)) (srcValToKExpr κ a) := by
          simp only [srcValToKExpr, headToKExpr, srcSlotsToKExpr_append, srcSlotsToKExpr,
            srcSlotToKExpr, Ix.Kernel.Rules.Expr.mkAppN_append_one']
        split at happ
        · rename_i heq
          have hlen : (args ++ [Slot.val a]).length = np + nf := by simpa [har] using heq
          obtain ⟨hred, hval⟩ := pureSrc_fire_ctor_to_red hP hdecl hlen hargs' happ
          rw [hEqApp] at hred
          exact ⟨hred, hval⟩
        · split at happ
          · rename_i hlt'
            simp only [IxCC.Sem.Result.ok.injEq] at happ
            subst happ
            refine ⟨?_, .papCtor hc ⟨safe, ind, cidx, np, nf, ty, hdecl⟩ hlt' hargs'⟩
            simp only [srcValToKExpr, headToKExpr, srcSlotsToKExpr_append, srcSlotsToKExpr,
              srcSlotToKExpr, Ix.Kernel.Rules.Expr.mkAppN_append_one']
            exact .refl
          · cases happ
      | @papPrim op args hop hstored hlt hargs =>
        rw [IxCC.Src.apply_pap] at happ
        have hargs' : PureSynSlots p env S (args ++ [.val a]) :=
          pureSynSlots_append hargs (.cons ha .nil)
        have hEqApp : Expr.mkAppN (.const (primKey op) []) (srcSlotsToKExpr κ (args ++ [.val a])) =
            .app (srcValToKExpr κ (.pap (.prim op) [] args)) (srcValToKExpr κ a) := by
          simp only [srcValToKExpr, headToKExpr, srcSlotsToKExpr_append, srcSlotsToKExpr,
            srcSlotToKExpr, Ix.Kernel.Rules.Expr.mkAppN_append_one']
        split at happ
        · obtain ⟨hred, hval⟩ := pureSrc_fire_prim_to_red hP hop hstored hargs' happ
          rw [hEqApp] at hred
          exact ⟨hred, hval⟩
        · split at happ
          · rename_i hlt'
            simp only [IxCC.Sem.Result.ok.injEq] at happ
            subst happ
            refine ⟨?_, .papPrim hop hstored hlt' hargs'⟩
            simp only [srcValToKExpr, headToKExpr, srcSlotsToKExpr_append, srcSlotsToKExpr,
              srcSlotToKExpr, Ix.Kernel.Rules.Expr.mkAppN_append_one']
            exact .refl
          · cases happ
    refine ⟨hApplyS, ?_⟩
    intro ρ t v ht
    generalize hdep : ρ.length = dep at ht
    induction ht generalizing ρ v with
    | @var _ i hi =>
      intro hρ hev
      rw [IxCC.Src.eval_var] at hev
      cases hget : ρ[i]? with
      | none => simp [hget] at hev
      | some s =>
        obtain ⟨v', rfl, hv'⟩ := pureSynSlots_getElem? hρ hget
        simp only [hget, IxCC.Src.force_val, IxCC.Sem.Result.ok.injEq] at hev
        subst hev
        have hgetK := srcSlotsToKExpr_getElem? κ hget
        simp only [srcTermToKExpr, substEnvAt, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetK,
          srcSlotToKExpr]
        exact ⟨.refl, hv'⟩
    | natLit n =>
      intro _ hev
      rw [IxCC.Src.eval_natLit, IxCC.Sem.Result.ok.injEq] at hev
      subst hev
      exact ⟨.refl, .lit n⟩
    | lam hpw hd hb =>
      intro hρ hev
      rw [IxCC.Src.eval_lam, IxCC.Sem.Result.ok.injEq] at hev
      subst hev
      subst hdep
      exact ⟨.refl, .clo hpw hd hb hρ⟩
    | app hf ha ihf iha =>
      intro hρ hev
      rw [IxCC.Src.eval_app] at hev
      obtain ⟨fv, hfv, hrest⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hev
      simp only [IxCC.Src.Rel.irrAt, IxCC.Src.Rel.irrWhen, IxCC.Src.PropWhen.holds,
        Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨av, hav, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrest
      obtain ⟨hredF, hvF⟩ := ihf hdep hρ hfv
      obtain ⟨hredA, hvA⟩ := iha hdep hρ hav
      obtain ⟨hredApp, hvR⟩ := hApplyS hvF hvA happ
      simp only [srcTermToKExpr, substEnvAt]
      exact ⟨.trans (.appFn hredF) (.trans (.appArg hredA) hredApp), hvR⟩
    | @letE _ _ _ ty _ body hty hv hb ihv ihb =>
      intro hρ hev
      rw [IxCC.Src.eval_letE] at hev
      simp only [IxCC.Src.Rel.irrAt, IxCC.Src.Rel.irrWhen, IxCC.Src.PropWhen.holds,
        Bool.false_eq_true, ↓reduceIte] at hev
      obtain ⟨xv, hxv, hbody⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hev
      obtain ⟨hredV, hvX⟩ := ihv hdep hρ hxv
      obtain ⟨hredB, hvR⟩ := ihb (by simp [hdep]) (.cons hvX hρ) hbody
      simp only [srcTermToKExpr, substEnvAt]
      have hρcl := (bvarBound_pureSyn_aux κ).2.1 _ hρ
      have hxvcl := (bvarBound_pureSyn_aux κ).1 _ hvX
      have hβ : Ix.Kernel.Rules.Red env 0
          (.app (.lam (substEnvAt 0 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ ty))
            (substEnvAt 1 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ body)) { pw := .never })
            (srcValToKExpr κ xv))
          (substEnvAt 0 (srcSlotsToKExpr κ (.val xv :: ρ)) (srcTermToKExpr κ body)) := by
        have h := Ix.Kernel.Rules.Red.betaGate (env := env) (d := 0)
          (ty := substEnvAt 0 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ ty))
          (body := substEnvAt 1 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ body))
          (a := srcValToKExpr κ xv) (mb := { pw := .never }) rfl
        rwa [instantiate1_substEnvAt _ _ 0 _ hρcl hxvcl] at h
      exact ⟨.trans (.appArg hredV) (.trans hβ hredB), hvR⟩
    | @constDefn _ c ty vbody hc hres hdecl =>
      intro _ hev
      simp only [IxCC.Src.eval_const, List.map_nil, IxCC.Src.evalConst_eq, hres, hdecl,
        IxCC.Sem.later_succ] at hev
      obtain ⟨htBody, cv, val, hint, hfind, hlp, hredVal⟩ := hP.defns c ty vbody hc hres hdecl
      obtain ⟨hredBody, hvR⟩ := ihEval (ρ := []) htBody .nil hev
      simp only [srcSlotsToKExpr, substEnvAt_nil] at hredBody
      have hunf : unfoldDefinition env (.const (κ c) []) = some val := by
        unfold unfoldDefinition
        simp only [Expr.getAppFn, Expr.getAppArgs, hfind, hlp, List.length_nil, ↓reduceIte,
          Expr.mkAppN]
        congr 1
        exact inst_self [] val
      simp only [srcTermToKExpr, substEnvAt]
      exact ⟨.trans (.delta hunf) (.trans hredVal hredBody), hvR⟩
    | @constCtor _ c safe ind cidx np nf ty hc hres hdecl =>
      intro _ hev
      simp only [IxCC.Src.eval_const, List.map_nil, IxCC.Src.evalConst_eq, hres, hdecl,
        IxCC.Src.headValue_eq] at hev
      simp only [srcTermToKExpr, substEnvAt]
      split at hev
      · rename_i har0
        have har : p.headArity (.ctor c) = np + nf := by simp [IxCC.Src.Program.headArity, hdecl]
        have h0 : ([] : List Slot).length = np + nf := by
          simp only [List.length_nil, har, beq_iff_eq] at har0 ⊢; omega
        obtain ⟨hred, hval⟩ := pureSrc_fire_ctor_to_red hP hdecl h0 .nil hev
        simpa [srcSlotsToKExpr, Expr.mkAppN] using And.intro hred hval
      · rename_i hne0
        simp only [IxCC.Sem.Result.ok.injEq] at hev
        subst hev
        have hpos : 0 < p.headArity (.ctor c) := by
          have : p.headArity (.ctor c) ≠ 0 := by simpa using hne0
          omega
        refine ⟨.refl, .papCtor hc ⟨safe, ind, cidx, np, nf, ty, hdecl⟩ hpos .nil⟩
    | @constPrim _ c op hc hres hop =>
      intro _ hev
      obtain ⟨hkOp, hstored⟩ := hP.prims c op hc hres hop
      simp only [IxCC.Src.eval_const, List.map_nil, IxCC.Src.evalConst_eq, hres,
        IxCC.Src.headValue_eq] at hev
      simp only [srcTermToKExpr, substEnvAt, hkOp]
      split at hev
      · obtain ⟨hred, hval⟩ := pureSrc_fire_prim_to_red hP hop hstored .nil hev
        simpa [srcSlotsToKExpr, Expr.mkAppN] using And.intro hred hval
      · rename_i hne0
        simp only [IxCC.Sem.Result.ok.injEq] at hev
        subst hev
        have hpos : 0 < p.headArity (.prim op) := by
          have : p.headArity (.prim op) ≠ 0 := by simpa using hne0
          omega
        refine ⟨.refl, .papPrim hop hstored hpos .nil⟩

private theorem red_mkAppN_fn_pure {env : KEnv} :
    ∀ (es : List KExpr) {f f' : KExpr},
      Ix.Kernel.Rules.Red env 0 f f' →
      Ix.Kernel.Rules.Red env 0 (Expr.mkAppN f es) (Expr.mkAppN f' es)
  | [], _, _, h => h
  | _ :: es, _, _, h => red_mkAppN_fn_pure es (.appFn h)

private theorem pureSrc_applyAll_to_red {p : Program} {env : KEnv} {κ : CId → KKey}
    {S : CId → Prop} (hP : PureSynProgram p env κ S) {k : Nat} :
    ∀ {xs : List Value} {f v : Value},
      PureSynVal p env S f → PureSynVals p env S xs →
      IxCC.Src.applyAll p k f (xs.map Slot.val) = .ok v →
      Ix.Kernel.Rules.Red env 0 (Expr.mkAppN (srcValToKExpr κ f) (srcValsToKExpr κ xs))
        (srcValToKExpr κ v) ∧ PureSynVal p env S v
  | [], f, v, hf, .nil, happ => by
    rw [List.map_nil, IxCC.Src.applyAll_nil, IxCC.Sem.Result.ok.injEq] at happ
    subst happ
    exact ⟨.refl, hf⟩
  | x :: xs, f, v, hf, .cons hx hxs, happ => by
    rw [List.map_cons, IxCC.Src.applyAll_cons] at happ
    obtain ⟨f', hstep, hrest⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp happ
    obtain ⟨hred1, hf'⟩ := (pureSrc_eval_apply_to_red hP k).1 hf hx hstep
    obtain ⟨hred2, hv⟩ := pureSrc_applyAll_to_red hP hf' hxs hrest
    simp only [srcValsToKExpr, Expr.mkAppN]
    exact ⟨.trans (red_mkAppN_fn_pure (srcValsToKExpr κ xs) hred1) hred2, hv⟩

/-- **Direct syntactic `Src.eval → Ix.Kernel.Rules.Red` simulation on the pure classical-free
fragment (S1-09 #2)**: ZERO `SetTheory V`, ZERO `Model V env`, ZERO `OmegaUniverses`! -/
theorem pureSrc_eval_to_red {p : Program} {env : KEnv} {κ : CId → KKey} {S : CId → Prop}
    (hP : PureSynProgram p env κ S) {k : Nat} {ρ : List Slot} {t : Term} {v : Value}
    (ht : PureSynTerm p S ρ.length t) (hρ : PureSynSlots p env S ρ)
    (hev : IxCC.Src.eval p k [] ρ t = .ok v) :
    Ix.Kernel.Rules.Red env 0 (substEnvAt 0 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ t))
      (srcValToKExpr κ v) ∧ PureSynVal p env S v :=
  (pureSrc_eval_apply_to_red hP k).2 ht hρ hev

/-- **Direct syntactic `Src.eval → Ix.Kernel.Rules.DefEq` simulation on the pure classical-free
fragment (S1-09 #2)**: ZERO `SetTheory V`, ZERO `Model V env`, ZERO `OmegaUniverses`! -/
theorem pureSrc_eval_to_defEq {p : Program} {env : KEnv} {κ : CId → KKey} {S : CId → Prop}
    (hP : PureSynProgram p env κ S) {k : Nat} {ρ : List Slot} {t : Term} {v : Value}
    (ht : PureSynTerm p S ρ.length t) (hρ : PureSynSlots p env S ρ)
    (hev : IxCC.Src.eval p k [] ρ t = .ok v) :
    Ix.Kernel.Rules.DefEq env 0 (substEnvAt 0 (srcSlotsToKExpr κ ρ) (srcTermToKExpr κ t))
      (srcValToKExpr κ v) :=
  Ix.Kernel.Rules.DefEq.ofRed (pureSrc_eval_to_red hP ht hρ hev).1

/-- Closed-term specialization of `pureSrc_eval_to_defEq` (empty environment `ρ = []`). -/
theorem pureSrc_eval_closed_to_defEq {p : Program} {env : KEnv} {κ : CId → KKey} {S : CId → Prop}
    (hP : PureSynProgram p env κ S) {k : Nat} {t : Term} {v : Value}
    (ht : PureSynTerm p S 0 t) (hev : IxCC.Src.eval p k [] [] t = .ok v) :
    Ix.Kernel.Rules.DefEq env 0 (srcTermToKExpr κ t) (srcValToKExpr κ v) := by
  have h := pureSrc_eval_to_defEq hP (ρ := []) ht .nil hev
  simpa [srcSlotsToKExpr, substEnvAt_nil] using h

/-- **Direct syntactic `Src.run → Ix.Kernel.Rules.Red` simulation on the pure classical-free
fragment (S1-09 #2)**: ZERO `SetTheory V`, ZERO `Model V env`, ZERO `OmegaUniverses`! -/
theorem pureSrc_run_to_red {p : Program} {env : KEnv} {κ : CId → KKey} {S : CId → Prop}
    (hP : PureSynProgram p env κ S) {k : Nat} {root : CId} {xs : List Value} {v : Value}
    (hroot : PureSynTerm p S 0 (.const root []))
    (hxs : PureSynVals p env S xs)
    (hrun : IxCC.Src.run p k root xs = .ok v) :
    Ix.Kernel.Rules.Red env 0 (Expr.mkAppN (.const (κ root) []) (srcValsToKExpr κ xs))
      (srcValToKExpr κ v) ∧ PureSynVal p env S v := by
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrun
  have hevC : IxCC.Src.eval p k [] [] (.const root []) = .ok f := by
    rw [IxCC.Src.eval_const, List.map_nil]; exact hf
  obtain ⟨hredF, hvF⟩ := pureSrc_eval_to_red hP (ρ := []) hroot .nil hevC
  simp only [srcTermToKExpr, srcSlotsToKExpr, substEnvAt_nil] at hredF
  obtain ⟨hredApp, hvR⟩ := pureSrc_applyAll_to_red hP hvF hxs happ
  exact ⟨.trans (red_mkAppN_fn_pure (srcValsToKExpr κ xs) hredF) hredApp, hvR⟩

/-- **Direct syntactic `Src.run → Ix.Kernel.Rules.DefEq` simulation on the pure classical-free
fragment (S1-09 #2)**: ZERO `SetTheory V`, ZERO `Model V env`, ZERO `OmegaUniverses`! -/
theorem pureSrc_run_to_defEq {p : Program} {env : KEnv} {κ : CId → KKey} {S : CId → Prop}
    (hP : PureSynProgram p env κ S) {k : Nat} {root : CId} {xs : List Value} {v : Value}
    (hroot : PureSynTerm p S 0 (.const root []))
    (hxs : PureSynVals p env S xs)
    (hrun : IxCC.Src.run p k root xs = .ok v) :
    Ix.Kernel.Rules.DefEq env 0 (Expr.mkAppN (.const (κ root) []) (srcValsToKExpr κ xs))
      (srcValToKExpr κ v) :=
  Ix.Kernel.Rules.DefEq.ofRed (pureSrc_run_to_red hP hroot hxs hrun).1

/-- Checked variant of `pureSrc_run_to_defEq` directly from the decidable Boolean checkers
`pureSynProgramB` and `pureSynTermB`. -/
theorem pureSrc_run_to_defEq_of_check {p : Program} {env : KEnv} {κ : CId → KKey} {Sl : List CId}
    (hP : pureSynProgramB p env κ Sl = true) {k : Nat} {root : CId} {xs : List Value} {v : Value}
    (hroot : pureSynTermB p Sl 0 (.const root []) = true)
    (hxs : PureSynVals p env (· ∈ Sl) xs)
    (hrun : IxCC.Src.run p k root xs = .ok v) :
    Ix.Kernel.Rules.DefEq env 0 (Expr.mkAppN (.const (κ root) []) (srcValsToKExpr κ xs))
      (srcValToKExpr κ v) :=
  pureSrc_run_to_defEq (pureSynProgram_of_check hP) (pureSynTerm_of_check hroot) hxs hrun

end PureSynSim

/-! ## Part D: Axiom Footprint Pins -/

/-- info: 'IxCC.Grounding.defEq_denotes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms defEq_denotes_iff

/-- info: 'IxCC.Grounding.defEq_implies_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms defEq_implies_sameDenotation

/-- info: 'IxCC.Grounding.isDefEqCore_denotes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isDefEqCore_denotes_iff

/-- info: 'IxCC.Grounding.eqProof_implies_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eqProof_implies_sameDenotation

/-- info: 'IxCC.Grounding.nat_denotes_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nat_denotes_inj

/-- info: 'IxCC.Grounding.enum_denotes_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enum_denotes_inj

/-- info: 'IxCC.Grounding.src_forward_of_denotes_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_denotes_nat

/-- info: 'IxCC.Grounding.src_forward_of_defEq_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_defEq_nat

/-- info: 'IxCC.Grounding.src_forward_lazify_of_defEq_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_lazify_of_defEq_nat

/-- info: 'IxCC.Grounding.src_forward_of_denotes_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_denotes_enum

/-- info: 'IxCC.Grounding.src_forward_of_defEq_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_defEq_enum

/-- info: 'IxCC.Grounding.src_forward_lazify_of_defEq_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_lazify_of_defEq_enum

-- Part E: Decidable CBV grounding fragment (S1-02)

/-- info: 'IxCC.Grounding.cbvGroundFragmentB_imp_struct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cbvGroundFragmentB_imp_struct

/-- info: 'IxCC.Grounding.cbvGroundFragmentStructB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cbvGroundFragmentStructB_spec

/-- info: 'IxCC.Grounding.cbvGroundFragmentB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cbvGroundFragmentB_spec

-- Part F: FoValExt and StrLit denotation injectivity & forward simulation (S1-02 + S1-07)

/-- info: 'IxCC.Grounding.word_towV_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms word_towV_inj

/-- info: 'IxCC.Grounding.option_ctor_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms option_ctor_sep

/-- info: 'IxCC.Grounding.pair_ctor_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_ctor_inj

/-- info: 'IxCC.Grounding.list_ctor_sep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms list_ctor_sep

/-- info: 'IxCC.Grounding.byteArray_mk_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms byteArray_mk_inj

/-- info: 'IxCC.Grounding.foValExt_denotes_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms foValExt_denotes_inj

/-- info: 'IxCC.Grounding.src_forward_of_denotes_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_denotes_ext

/-- info: 'IxCC.Grounding.src_forward_of_defEq_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_defEq_ext

/-- info: 'IxCC.Grounding.src_forward_of_isDefEqCore_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_isDefEqCore_ext

/-- info: 'IxCC.Grounding.str_denotes_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms str_denotes_inj

/-- info: 'IxCC.Grounding.src_forward_of_denotes_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_denotes_str

/-- info: 'IxCC.Grounding.src_forward_of_defEq_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_defEq_str

/-- info: 'IxCC.Grounding.src_forward_of_isDefEqCore_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_of_isDefEqCore_str

/-- info: 'IxCC.Grounding.src_forward_lazify_of_defEq_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms src_forward_lazify_of_defEq_str

-- Part G: Direct syntactic Src → Red / DefEq simulation (S1-09 #2; ZERO SetTheory/Model/OmegaUniverses)

/-- info: 'IxCC.Grounding.pureSynTerm_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pureSynTerm_of_check

/-- info: 'IxCC.Grounding.pureSynProgram_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pureSynProgram_of_check

/-- info: 'IxCC.Grounding.pureSrc_eval_to_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pureSrc_eval_to_red

/-- info: 'IxCC.Grounding.pureSrc_eval_to_defEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pureSrc_eval_to_defEq

/-- info: 'IxCC.Grounding.pureSrc_eval_closed_to_defEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pureSrc_eval_closed_to_defEq

/-- info: 'IxCC.Grounding.pureSrc_run_to_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pureSrc_run_to_red

/-- info: 'IxCC.Grounding.pureSrc_run_to_defEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pureSrc_run_to_defEq

/-- info: 'IxCC.Grounding.pureSrc_run_to_defEq_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pureSrc_run_to_defEq_of_check

end IxCC.Grounding
