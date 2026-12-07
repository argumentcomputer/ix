import IxCK.Kernel.Denotes
import IxCK.Kernel.Cached.Installed
import IxCK.Kernel.Cached.Policy
import IxCK.Kernel.Verify.Cached.AgreeFloor
import IxCK.Kernel.Verify.Cached.StreamConsts
import IxCK.Kernel.Verify.Cached.Reference
import IxCK.Kernel.Verify.Cached.PerBlock
import IxCK.Kernel.Ixon.Installed
import IxCK.Kernel.Ixon.Values

/-!
# IxCK Main Theorems — Core Kernel Fold (`Ix.Kernel.Cached.checkDecls`)

This module collects the main theorems about the verified declaration fold
`Ix.Kernel.Cached.checkDecls` (at `.verified`), with all proof bodies replaced
by `sorry` so you can navigate the exact statements and jump directly to every
underlying definition.

## Key definitions to jump to
* `Ix.Kernel.Cached.checkDecls` — the executed cached declaration fold (`IxCK/Kernel/Cached/Installed.lean`)
* `Ix.Kernel.checkDeclsPure` — the pure fueled declaration fold (`IxCK/Kernel/Checker.lean`)
* `Ix.Kernel.SetTheory` — ZF⁻ + ω-chain of Grothendieck universes (`IxCK/Kernel/SetTheory/Core.lean`)
* `Ix.Kernel.Denotes` & `Ix.Kernel.Model` — 14-law set-theoretic model (`IxCK/Kernel/Denotes.lean`)
* `Ix.Kernel.Consistent` — no constant of type `False` in `env.consts` (`IxCK/Kernel/Denotes.lean`)
* `Ix.Kernel.AnnotOf` & `Ix.Kernel.Cached.Declaration.Declares` (`IxCK/Kernel/Verify/Cached/StreamConsts.lean`)
* `Ix.Kernel.Cached.AcceptsRef` — reference acceptance (`IxCK/Kernel/Verify/Cached/Reference.lean`)
* `Ix.Kernel.Cached.checkDeclsPB` — per-block fold (`IxCK/Kernel/Verify/Cached/PerBlock.lean`)
* `Ix.Kernel.Cached.ValueClauses` — δ + level-parameter irrelevance (`IxCK/Kernel/Ixon/Values.lean`)
* `Ix.Kernel.Cached.InstallSkel`, `envSkels`, `streamSkels`, `declSkel` (`IxCK/Kernel/Verify/Cached/AgreeFloor.lean`, `IxCK/Kernel/Ixon/Installed.lean`)

Original proof files in `ix`:
* `IxCK/Kernel/MainTheorem.lean`
* `IxCK/Kernel/Verify/Cached/{MainC,StreamThm,StreamConsts,AgreeFloor,Reference,PerBlock,PolicyC}.lean`
* `IxCK/Kernel/Ixon/{Installed,Values}.lean`
-/

namespace Ix.Kernel

open Ix.Kernel.Cached (checkDecls)

universe w

/-! ## Soundness: model existence & consistency -/

/-- **The main theorem at any `FoldConfig`.** Every environment the checker
accepts under any fold configuration (`workers`, `core.levelBudget`, …) has a
model in every set theory.
(Source: `IxCK/Kernel/MainTheorem.lean`) -/
theorem model_exists_cfg {md : Mode} [md.Certified] (V : Type w) [SetTheory V]
    (ev : Evidences md) (ds : Array (Declaration md)) (cfg : Cached.FoldConfig)
    (env : Env md) (accepted : checkDecls .verified ev ds cfg = .ok env) :
    Nonempty (Model V env) :=
  sorry

/-- **The main theorem.** Every environment the checker accepts has a model in
every set theory `SetTheory V`, at every role-table evidence `ev`.
(Source: `IxCK/Kernel/MainTheorem.lean`) -/
theorem model_exists {md : Mode} [md.Certified] (V : Type w) [SetTheory V]
    (ev : Evidences md) (ds : Array (Declaration md)) (env : Env md)
    (accepted : checkDecls .verified ev ds = .ok env) :
    Nonempty (Model V env) :=
  sorry

/-- **Consistency of accepted environments**: every environment accepted by
`checkDecls` is semantically consistent (`Consistent env`: no constant of type
`False`).
(Source: `IxCK/Kernel/MainTheorem.lean`) -/
theorem checkDecls_consistent {md : Mode} [md.Certified] (V : Type w) [SetTheory V]
    (ev : Evidences md) (ds : Array (Declaration md)) (env : Env md)
    (accepted : checkDecls .verified ev ds = .ok env) :
    Consistent env :=
  sorry

/-- **No theorem of `False` accepted (at any `FoldConfig`)**: a declaration array
containing a `thmDecl` whose declared type is `.const falseName []` is never
accepted by `checkDecls .verified`.
(Source: `IxCK/Kernel/Verify/Cached/StreamThm.lean`) -/
theorem no_False_theorem_accepted_cfg {ev : Evidences md} (V : Type w) [SetTheory V]
    (ds : Array (Declaration md)) (cv : ConstantVal md) (v : Expr md)
    (hmem : Declaration.thmDecl cv v ∈ ds) (hty : cv.type = .const falseName [])
    (cfg : Cached.FoldConfig) :
    ∀ env, Cached.checkDecls .verified ev ds cfg ≠ .ok env :=
  sorry

/-- **No theorem of `False` accepted**: a stream declaring a theorem of type
`False` is never accepted.
(Source: `IxCK/Kernel/Verify/Cached/StreamThm.lean`) -/
theorem no_False_theorem_accepted {ev : Evidences md} (V : Type w) [SetTheory V]
    (ds : Array (Declaration md)) (cv : ConstantVal md) (v : Expr md)
    (hmem : Declaration.thmDecl cv v ∈ ds) (hty : cv.type = .const falseName []) :
    ∀ env, Cached.checkDecls .verified ev ds ≠ .ok env :=
  sorry

/-! ## User-axiom fold without user axioms -/

/-- **Model existence for `checkDeclsWithUserAxioms` without user axioms** (at any `FoldConfig`).
(Source: `IxCK/Kernel/MainTheorem.lean`) -/
theorem model_exists_of_no_user_axioms_cfg {md : Mode} [md.Certified] (V : Type w) [SetTheory V]
    (ev : Evidences md) (ds : Array (Declaration md)) (cfg : Cached.FoldConfig)
    (env : Env md)
    (accepted : Cached.checkDeclsWithUserAxioms .verified ev ds cfg = .ok env)
    (hnone : userAxiomsOfDecls ds.toList = []) :
    Nonempty (Model V env) :=
  sorry

/-- **Model existence for `checkDeclsWithUserAxioms` without user axioms.**
(Source: `IxCK/Kernel/MainTheorem.lean`) -/
theorem model_exists_of_no_user_axioms {md : Mode} [md.Certified] (V : Type w) [SetTheory V]
    (ev : Evidences md) (ds : Array (Declaration md)) (env : Env md)
    (accepted : Cached.checkDeclsWithUserAxioms .verified ev ds = .ok env)
    (hnone : userAxiomsOfDecls ds.toList = []) :
    Nonempty (Model V env) :=
  sorry

/-! ## Pure checker monotonicity & determinism -/

/-- **The pure declaration checker is monotone in its fuel.**
(Source: `IxCK/Kernel/Verify/Cached/Reference.lean`) -/
theorem checkDecl_mono {mode : CheckMode} {ev : Evidences md}
    {F F' : Nat} (hle : F ≤ F') {env env' : Env md} {d : Declaration md}
    (h : checkDecl mode (fueledOps mode F) ev env d = .ok env') :
    checkDecl mode (fueledOps mode F') ev env d = .ok env' :=
  sorry

/-- **Two accepting runs of the pure fold, at any two fuels, install the same environment.**
(Source: `IxCK/Kernel/Verify/Cached/Reference.lean`) -/
theorem checkDeclsFrom_deterministic {mode : CheckMode} {ev : Evidences md}
    {F₁ F₂ : Nat} {ds : List (Declaration md)}
    {env e₁ e₂ : Env md}
    (h₁ : ds.foldlM (checkDecl mode (fueledOps mode F₁) ev) env = .ok e₁)
    (h₂ : ds.foldlM (checkDecl mode (fueledOps mode F₂) ev) env = .ok e₂) : e₁ = e₂ :=
  sorry

end Ix.Kernel

namespace Ix.Kernel.Cached

open Ix.Kernel

universe w

/-! ## No proof of `False` & value clauses for `checkDecls` -/

/-- **No constant of type `False` in an accepted environment** (at any `FoldConfig`).
(Source: `IxCK/Kernel/Verify/Cached/MainC.lean`) -/
theorem no_proof_of_False_cached_cfg {ev : Evidences md} (V : Type w) [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true)
    {ds : Array (Declaration md)} {cfg : FoldConfig} {env' : Env md}
    (h : checkDecls μ ev ds cfg = .ok env') :
    ∀ c ∈ env'.consts, c.toConstantVal.type = .const falseName [] → False :=
  sorry

/-- **No constant of type `False` in an accepted environment.**
(Source: `IxCK/Kernel/Verify/Cached/MainC.lean`) -/
theorem no_proof_of_False_cached {ev : Evidences md} (V : Type w) [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true)
    {ds : Array (Declaration md)} {env' : Env md}
    (h : checkDecls μ ev ds = .ok env') :
    ∀ c ∈ env'.consts, c.toConstantVal.type = .const falseName [] → False :=
  sorry

/-- **No constant of type `False` for `checkDeclsWithUserAxioms` without user axioms.**
(Source: `IxCK/Kernel/Verify/Cached/MainC.lean`) -/
theorem no_proof_of_False_cached_userAxioms {ev : Evidences md} (V : Type w) [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true)
    {ds : Array (Declaration md)} {env' : Env md}
    (h : checkDeclsWithUserAxioms μ ev ds = .ok env')
    (hnone : userAxiomsOfDecls ds.toList = []) :
    ∀ c ∈ env'.consts, c.toConstantVal.type = .const falseName [] → False :=
  sorry

/-- **Model existence with definition values** (at any `FoldConfig`).
(Source: `IxCK/Kernel/Ixon/Values.lean`) -/
theorem checkDecls_model_defn_values_cfg (V : Type w) [SetTheory V] (ev : Evidences md)
    (ds : Array (Declaration md)) (cfg : FoldConfig) (env : Env md)
    (accepted : checkDecls .verified ev ds cfg = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ∀ (cv : ConstantVal md) (value : Expr md) (hint : ReducibilityHint),
      ConstantInfo.defnInfo cv value hint ∈ env.consts →
      ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), Denotes M.cval env φ ρ value (M.cval cv.name φ) :=
  sorry

/-- **Model existence with definition values.**
(Source: `IxCK/Kernel/Ixon/Values.lean`) -/
theorem checkDecls_model_defn_values (V : Type w) [SetTheory V] (ev : Evidences md)
    (ds : Array (Declaration md)) (env : Env md)
    (accepted : checkDecls .verified ev ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ∀ (cv : ConstantVal md) (value : Expr md) (hint : ReducibilityHint),
      ConstantInfo.defnInfo cv value hint ∈ env.consts →
      ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), Denotes M.cval env φ ρ value (M.cval cv.name φ) :=
  sorry

/-- **Model existence with full `ValueClauses`** (definitions denote their values
and constants read only their own level parameters).
(Source: `IxCK/Kernel/Ixon/Values.lean`) -/
theorem checkDecls_model_values {ev : Evidences md} {env : Env md} (V : Type w) [SetTheory V]
    {ds : Array (Declaration md)} (h : checkDecls .verified ev ds = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M :=
  sorry

/-! ## Installation & type fidelity -/

/-- **The skeleton spec, at every mode**: the installed environment has exactly
the install skeletons declared by `ds`.
(Source: `IxCK/Kernel/Verify/Cached/AgreeFloor.lean`) -/
theorem checkDecls_skels {ev : Evidences md} {mode : CheckMode} {ds : Array (Declaration md)}
    {cfg : FoldConfig} {env : Env md} (h : checkDecls mode ev ds cfg = .ok env) :
    envSkels env = streamSkels ds.toList :=
  sorry

/-- **Installation by name and kind** (at any `FoldConfig`).
(Source: `IxCK/Kernel/Ixon/Installed.lean`) -/
theorem checkDecls_installs_cfg {ev : Evidences md} {mode : CheckMode}
    {ds : Array (Declaration md)} {cfg : FoldConfig}
    {env : Env md} (h : checkDecls mode ev ds cfg = .ok env) {d : Declaration md} (hd : d ∈ ds)
    {s : InstallSkel md} (hs : declSkel d = some s) : ∃ ci ∈ env.consts, ciSkel ci = s :=
  sorry

/-- **Installation by name and kind**: every non-inert definition, theorem,
opaque, or axiom in `ds` is installed in `env` under its name with its kind.
(Source: `IxCK/Kernel/Ixon/Installed.lean`) -/
theorem checkDecls_installs {ev : Evidences md} {mode : CheckMode} {ds : Array (Declaration md)}
    {env : Env md} (h : checkDecls mode ev ds = .ok env) {d : Declaration md} (hd : d ∈ ds)
    {s : InstallSkel md} (hs : declSkel d = some s) : ∃ ci ∈ env.consts, ciSkel ci = s :=
  sorry

/-- **Per-declaration type fidelity** (at any `FoldConfig`): every record that
declares a constant (`Declaration.Declares`) is stored in `env` under its own
name, with its own level parameters, and with `AnnotOf` of its declared type.
(Source: `IxCK/Kernel/Verify/Cached/StreamConsts.lean`) -/
theorem checkDecls_consts_cfg {ev : Evidences md} (V : Type w) [SetTheory V]
    {ds : Array (Declaration md)} {cfg : FoldConfig} {env : Env md}
    (accepted : checkDecls .verified ev ds cfg = .ok env)
    {pd : Declaration md} (hmem : pd ∈ ds) {cv : ConstantVal md} (hcv : Declaration.Declares pd cv) :
    ∃ c, env.find? cv.name = some c ∧
      c.toConstantVal.levelParams = cv.levelParams ∧
      AnnotOf cv.type c.toConstantVal.type :=
  sorry

/-- **Per-declaration type fidelity.**
(Source: `IxCK/Kernel/Verify/Cached/StreamConsts.lean`) -/
theorem checkDecls_consts {ev : Evidences md} (V : Type w) [SetTheory V]
    {ds : Array (Declaration md)} {env : Env md} (accepted : checkDecls .verified ev ds = .ok env)
    {pd : Declaration md} (hmem : pd ∈ ds) {cv : ConstantVal md} (hcv : Declaration.Declares pd cv) :
    ∃ c, env.find? cv.name = some c ∧
      c.toConstantVal.levelParams = cv.levelParams ∧
      AnnotOf cv.type c.toConstantVal.type :=
  sorry

/-! ## Reference level & per-block equivalence -/

/-- **A reference accept determines its environment.**
(Source: `IxCK/Kernel/Verify/Cached/Reference.lean`) -/
theorem AcceptsRef.unique {μ : CheckMode} {ev : Evidences md}
    {ds : List (Declaration md)} {env₁ env₂ : Env md}
    (h₁ : AcceptsRef μ ev ds env₁) (h₂ : AcceptsRef μ ev ds env₂) : env₁ = env₂ :=
  sorry

/-- **The executed fold refines the reference fold**: an accept of `checkDecls`
is a reference accept (`AcceptsRef`) of the same environment.
(Source: `IxCK/Kernel/Verify/Cached/Reference.lean`) -/
theorem checkDecls_refines_ref {μ : CheckMode} {ev : Evidences md} (V : Type w) [SetTheory V]
    (hμ : μ.verifiedChecks = true)
    {ds : Array (Declaration md)} {cfg : FoldConfig} {env : Env md}
    (h : checkDecls μ ev ds cfg = .ok env) :
    AcceptsRef μ ev ds.toList env :=
  sorry

/-- **Model existence with `ValueClauses` at the reference level.**
(Source: `IxCK/Kernel/Ixon/Values.lean`) -/
theorem AcceptsRef.model_values {ev : Evidences md} {env : Env md} (V : Type w) [SetTheory V]
    {ds : List (Declaration md)} (h : AcceptsRef .verified ev ds env) :
    ∃ M : Ix.Kernel.Model V env, ValueClauses M :=
  sorry

/-- **No proof of `False` at the reference level.**
(Source: `IxCK/Kernel/Ixon/Values.lean`) -/
theorem AcceptsRef.no_proof_of_False {ev : Evidences md} {env : Env md} (V : Type w) [SetTheory V]
    {ds : List (Declaration md)} (h : AcceptsRef .verified ev ds env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False :=
  sorry

/-- **Deferring value checks to phase B changes no accepted environment**:
`checkDecls` accepts iff the per-block fold `checkDeclsPB` accepts with the same
environment.
(Source: `IxCK/Kernel/Verify/Cached/PerBlock.lean`) -/
theorem checkDecls_ok_iff_PB {mode : CheckMode} {ev : Evidences md}
    {ds : Array (Declaration md)} {env : Env md} :
    checkDecls mode ev ds = .ok env ↔ checkDeclsPB mode ev ds = .ok env :=
  sorry

/-! ## Axiom policy equivalence -/

/-- **The certified fold accepts no user axiom.**
(Source: `IxCK/Kernel/Verify/Cached/PolicyC.lean`) -/
theorem checkDecls_userAxioms_nil {ev : Evidences md} {mode : CheckMode}
    {ds : Array (Declaration md)} {cfg : FoldConfig} {env : Env md}
    (h : checkDecls mode ev ds cfg = .ok env) : userAxiomsOfDecls ds.toList = [] :=
  sorry

/-- **The certified fold is the user-axiom fold without user axioms** (at any `FoldConfig`).
(Source: `IxCK/Kernel/Verify/Cached/PolicyC.lean`) -/
theorem checkDecls_iff_userAxioms_cfg {ev : Evidences md} (mode : CheckMode)
    (ds : Array (Declaration md)) (env : Env md) (cfg : FoldConfig := {}) :
    checkDecls mode ev ds cfg = .ok env ↔
      checkDeclsWithUserAxioms mode ev ds cfg = .ok env ∧ userAxiomsOfDecls ds.toList = [] :=
  sorry

/-- **The certified fold is the user-axiom fold without user axioms.**
(Source: `IxCK/Kernel/Verify/Cached/PolicyC.lean`) -/
theorem checkDecls_iff_userAxioms {ev : Evidences md} (mode : CheckMode)
    (ds : Array (Declaration md)) (env : Env md) :
    checkDecls mode ev ds = .ok env ↔
      checkDeclsWithUserAxioms mode ev ds = .ok env ∧ userAxiomsOfDecls ds.toList = [] :=
  sorry

end Ix.Kernel.Cached
