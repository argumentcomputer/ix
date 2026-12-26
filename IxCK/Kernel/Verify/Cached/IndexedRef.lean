module

public import IxCK.Kernel.Verify.Indexed
public import IxCK.Kernel.Verify.Cached.SilentRef
public import IxCK.Kernel.Verify.Cached.ReferenceUnder
public import IxCK.Kernel.Model.JudgeRulesCore
public import IxCK.Kernel.Model.Fold
public import IxCK.Kernel.Model.FoldU
public import IxCK.Kernel.MainTheorem
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Model.Denotes
import IxCK.Kernel.Model.Iota
import IxCK.Kernel.Model.Inductives.Uniform.BlockSound

public section

/-!
# Model, consistency, and compositional frontier capstones for the indexed kernel (`3.2`, `3.3`, `3.6`)

Connects the single-`FinalTrie` indexed checker (`IxCK/Kernel/Checker/Indexed.lean`)
and the pure assumption-frontier folds (`checkDeclsFrom`, `checkDeclsFromUnder`)
directly to:
* `Model.EnvModelT` (preserving `EnvAgree final limit env` across declarations
  and across sharded frontier splits);
* `Model.EnvModelOk`, `Cached.AcceptsRef`, and `Cached.AcceptsRefUnder`
  (compositional frontier chaining without re-checking assumed bodies);
* public `Ix.Kernel.Model`, `no_proof_of_False`, and `no_proof_of_Empty`.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics Ix.Kernel.Model

universe w

/-! ## Single-`FinalTrie` indexed checker (`3.2`, `3.3`, `3.6`) → `EnvModelTU` -/

/-- Rules-tier ZFC model-extension obligation for an accepted uniform inductive block
(discharged by `Model.Uniform.declUniformRunJ_rulesJ`). -/
abbrev UniformStepOk (V : Type w) [SetTheory V] (md : Mode) : Prop :=
  ∀ {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (u : Uniform.EnvModelU V .verified env),
    ThmValOk u.mp → EtaFamiliesClosed env →
    DeclUniformRunJ (rulesJ (md := md)) Rules.Red env block nP env₂ →
    EtaFamiliesClosed env₂ ∧ ∃ u₂ : Uniform.EnvModelU V .verified env₂, ModelExt u.mp u₂.mp

/-- Concrete `UniformStepOk` discharged by `Model.Uniform.declUniformRunJ_rulesJ`. -/
theorem uniformStepOk (V : Type w) [SetTheory V] (md : Mode) : UniformStepOk V md :=
  fun u hT hE h => Uniform.declUniformRunJ_rulesJ u hT hE h

/-- Single-declaration preservation of `EnvAgree ∧ EnvModelTU` for `checkDeclIndexed`
(at any `fuel : Nat` and any `pre : Bool`), parameterized by the uniform block step. -/
theorem checkDeclIndexed_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {final : FinalTrie md} (hinv : FinalTrieInv final)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md}
    (hag : EnvAgree final limit env)
    (h0 : EnvModelTU V .verified env)
    (h : checkDeclIndexed fuel pre ev final (limit, env) d = .ok (limit', env')) :
    EnvAgree final limit' env' ∧ EnvModelTU V .verified env' := by
  obtain ⟨⟨u, hT⟩, hE⟩ := h0
  have hSC : StoreClosed env := StoreClosed.of_envWF u.mp.base2.wf
  obtain ⟨hag', hstep⟩ := checkDeclIndexed_step rulesPack_rulesJ hinv hag hSC h
  refine ⟨hag', ?_⟩
  rcases hstep with rfl | hrun
  · exact ⟨⟨u, hT⟩, hE⟩
  · exact declStep_preservesTU rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ env) hE (fun hI => hU u hT hE hI) hrun

/-- Fold preservation of `EnvAgree ∧ EnvModelTU` for `checkDeclsIndexedLoop`
over ONE immutable `final` trie. -/
theorem checkDeclsIndexedLoop_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {final : FinalTrie md} (hinv : FinalTrieInv final)
    {fuel : Nat} {pre : Bool} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {limit limit' : Nat} {env env' : Env md},
      EnvAgree final limit env →
      EnvModelTU V .verified env →
      checkDeclsIndexedLoop fuel pre ev final (limit, env) ds = .ok (limit', env') →
      EnvAgree final limit' env' ∧ EnvModelTU V .verified env'
  | [], _, _, _, _, hag, h0, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨hag, h0⟩
  | d :: ds, limit, limit', env, env', hag, h0, h => by
    simp only [checkDeclsIndexedLoop] at h
    cases hd : checkDeclIndexed fuel pre ev final (limit, env) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨limit1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨hag1, h1⟩ := checkDeclIndexed_envModelTU_of hU hinv hag h0 hd
      exact checkDeclsIndexedLoop_envModelTU_of hU hinv hag1 h1 h

/-- Zero-rebuild compositional frontier preservation for `checkDeclsIndexedFromFinal`. -/
theorem checkDeclsIndexedFromFinal_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {final : FinalTrie md} (hinv : FinalTrieInv final)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env₀ env' : Env md} {ds : List (Declaration md)}
    (hag : EnvAgree final limit env₀)
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsIndexedFromFinal fuel pre ev final limit env₀ ds = .ok (limit', env')) :
    EnvAgree final limit' env' ∧ EnvModelTU V .verified env' :=
  checkDeclsIndexedLoop_envModelTU_of hU hinv hag h0 h

/-- **Compositional assumption-frontier preservation (`3.2` + `3.6`)**:
given ANY authenticated frontier environment `env₀` with `EnvModelTU V .verified env₀`,
`checkDeclsIndexedFrom` installs `env₀` into slots `1 .. env₀.consts.length` without
re-checking assumed bodies and produces `EnvModelTU V .verified env'`. -/
theorem checkDeclsIndexedFrom_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsIndexedFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    EnvModelTU V .verified env' := by
  unfold checkDeclsIndexedFrom at h
  dsimp only at h
  cases hl : checkDeclsIndexedLoop fuel pre ev (mkFinalTrieFrom env₀ plannedNew)
      (env₀.consts.length, env₀) ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨limit', envOut⟩ := st
    simp only [hl] at h
    obtain rfl := SilentM.ok.inj h
    exact (checkDeclsIndexedLoop_envModelTU_of hU (mkFinalTrieFrom_inv env₀ plannedNew)
      (mkFinalTrieFrom_agree env₀ plannedNew) h0 hl).2

/-- Policy-parameterized frontier preservation when `ds` carries no user-declared constants. -/
theorem checkDeclsIndexedUnderFrom_envModelTU_of_nil_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {policy : Cached.AxiomPolicy} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (hnil : userAxiomsOfDecls ds = [])
    (h : checkDeclsIndexedUnderFrom policy fuel pre ev env₀ plannedNew ds = .ok env') :
    EnvModelTU V .verified env' := by
  unfold checkDeclsIndexedUnderFrom at h
  dsimp only at h
  rw [checkDeclsIndexedUnderLoop_of_nil policy fuel pre ev _ _ hnil] at h
  exact checkDeclsIndexedFrom_envModelTU_of hU h0 h

/-- Model existence (`EnvModelM`) for `checkDeclsIndexed` (parameterized by `hU`). -/
theorem checkDeclsIndexed_sound_of (V : Type w) [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    Nonempty (EnvModelM V .verified env) := by
  obtain ⟨⟨u, _⟩, _⟩ := checkDeclsIndexedFrom_envModelTU_of (V := V) hU EnvModelTU.empty h
  exact ⟨u.mp⟩

/-- Public `Ix.Kernel.Model` existence for `checkDeclsIndexed` (parameterized by `hU`). -/
theorem checkDeclsIndexed_model_of (V : Type w) [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨mp⟩ := checkDeclsIndexed_sound_of V hU h
  exact ⟨Model.Model.ofEnvModelM mp⟩

/-- Consistency (`False`) for `checkDeclsIndexed` (parameterized by `hU`). -/
theorem checkDeclsIndexed_no_proof_of_False_of (V : Type w) [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨mp⟩ := checkDeclsIndexed_sound_of V hU h
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- Consistency (`Empty`) for `checkDeclsIndexed` (parameterized by `hU`). -/
theorem checkDeclsIndexed_no_proof_of_Empty_of (V : Type w) [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨mp⟩ := checkDeclsIndexed_sound_of V hU h
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

/-- Single-declaration preservation of `EnvAgree ∧ EnvModelTU` for `checkDeclIndexed`. -/
theorem checkDeclIndexed_envModelTU {V : Type w} [SetTheory V]
    {final : FinalTrie md} (hinv : FinalTrieInv final)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md}
    (hag : EnvAgree final limit env)
    (h0 : EnvModelTU V .verified env)
    (h : checkDeclIndexed fuel pre ev final (limit, env) d = .ok (limit', env')) :
    EnvAgree final limit' env' ∧ EnvModelTU V .verified env' :=
  checkDeclIndexed_envModelTU_of (uniformStepOk V md) hinv hag h0 h

/-- Fold preservation of `EnvAgree ∧ EnvModelTU` for `checkDeclsIndexedLoop`. -/
theorem checkDeclsIndexedLoop_envModelTU {V : Type w} [SetTheory V]
    {final : FinalTrie md} (hinv : FinalTrieInv final)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {limit limit' : Nat} {env env' : Env md}
    (hag : EnvAgree final limit env)
    (h0 : EnvModelTU V .verified env)
    (h : checkDeclsIndexedLoop fuel pre ev final (limit, env) ds = .ok (limit', env')) :
    EnvAgree final limit' env' ∧ EnvModelTU V .verified env' :=
  checkDeclsIndexedLoop_envModelTU_of (uniformStepOk V md) hinv hag h0 h

/-- Zero-rebuild compositional frontier preservation for `checkDeclsIndexedFromFinal`. -/
theorem checkDeclsIndexedFromFinal_envModelTU {V : Type w} [SetTheory V]
    {final : FinalTrie md} (hinv : FinalTrieInv final)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env₀ env' : Env md} {ds : List (Declaration md)}
    (hag : EnvAgree final limit env₀)
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsIndexedFromFinal fuel pre ev final limit env₀ ds = .ok (limit', env')) :
    EnvAgree final limit' env' ∧ EnvModelTU V .verified env' :=
  checkDeclsIndexedFromFinal_envModelTU_of (uniformStepOk V md) hinv hag h0 h

/-- Compositional assumption-frontier preservation for `checkDeclsIndexedFrom`. -/
theorem checkDeclsIndexedFrom_envModelTU {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsIndexedFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    EnvModelTU V .verified env' :=
  checkDeclsIndexedFrom_envModelTU_of (uniformStepOk V md) h0 h

/-- Policy-parameterized frontier preservation when `ds` carries no user-declared constants. -/
theorem checkDeclsIndexedUnderFrom_envModelTU_of_nil {V : Type w} [SetTheory V]
    {policy : Cached.AxiomPolicy} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (hnil : userAxiomsOfDecls ds = [])
    (h : checkDeclsIndexedUnderFrom policy fuel pre ev env₀ plannedNew ds = .ok env') :
    EnvModelTU V .verified env' :=
  checkDeclsIndexedUnderFrom_envModelTU_of_nil_of (uniformStepOk V md) h0 hnil h

/-- Model existence (`EnvModelM`) for `checkDeclsIndexed`. -/
theorem checkDeclsIndexed_sound (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    Nonempty (EnvModelM V .verified env) :=
  checkDeclsIndexed_sound_of V (uniformStepOk V md) h

/-- Public `Ix.Kernel.Model` existence for `checkDeclsIndexed`. -/
theorem checkDeclsIndexed_model (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  checkDeclsIndexed_model_of V (uniformStepOk V md) h

/-- Consistency (`False`) for `checkDeclsIndexed`. -/
theorem checkDeclsIndexed_no_proof_of_False (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False :=
  checkDeclsIndexed_no_proof_of_False_of V (uniformStepOk V md) h

/-- Consistency (`Empty`) for `checkDeclsIndexed`. -/
theorem checkDeclsIndexed_no_proof_of_Empty (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsIndexed fuel pre ev planned ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False :=
  checkDeclsIndexed_no_proof_of_Empty_of V (uniformStepOk V md) h

/-! ## Pure compositional assumption-frontier entrypoints (`3.6`) -/

/-- Compositional `EnvModelOkU` preservation for `checkDeclsFrom` (via `Model.foldPMU`). -/
theorem checkDeclsFrom_envModelOk {V : Type w} [SetTheory V]
    {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {ev : Evidences md}
    {ds : List (Declaration md)} {env₀ env' : Env md}
    (h0 : EnvModelOkU V μ env₀)
    (h : checkDeclsFrom μ F ev env₀ ds = .ok env') :
    EnvModelOkU V μ env' :=
  foldPMU hμ ds env₀ h0 h

/-- Composing an `AcceptsRef` prefix with a `checkDeclsFrom` suffix yields
`AcceptsRef` on `ds₁ ++ ds₂` (zero re-checking of assumed prefix bodies). -/
theorem checkDeclsFrom_acceptsRef_of_prefix {μ : CheckMode} {ev : Evidences md}
    {F₂ : Nat} {ds₁ ds₂ : List (Declaration md)} {env₁ env₂ : Env md}
    (h₁ : Cached.AcceptsRef μ ev ds₁ env₁)
    (h₂ : checkDeclsFrom μ F₂ ev env₁ ds₂ = .ok env₂) :
    Cached.AcceptsRef μ ev (ds₁ ++ ds₂) env₂ := by
  obtain ⟨F₁, hF₁⟩ := Cached.AcceptsRef.iff.mp h₁
  refine Cached.AcceptsRef.iff.mpr ⟨max F₁ F₂, ?_⟩
  unfold checkDeclsPure
  rw [List.foldlM_append, checkDeclsFrom_mono (Nat.le_max_left F₁ F₂) hF₁]
  exact checkDeclsFrom_mono (Nat.le_max_right F₁ F₂) h₂

/-- **Policy-parameterized pure compositional assumption-frontier checker (`3.6`)**:
folds `checkDeclUnder` from an authenticated frontier `env₀` without re-checking `env₀`. -/
def checkDeclsFromUnder (mode : CheckMode) (policy : Cached.AxiomPolicy)
    (F : Nat) (ev : Evidences md) (env₀ : Env md)
    (ds : List (Declaration md)) : CheckM md (Env md) :=
  ds.foldlM (checkDeclUnder mode policy (fueledOps mode F) ev) env₀

/-- Composing an `AcceptsRefUnder` prefix with a `checkDeclsFromUnder` suffix
yields `AcceptsRefUnder` on `ds₁ ++ ds₂` (`3.6` sharded assumption frontier). -/
theorem checkDeclsFromUnder_acceptsRefUnder_of_prefix
    {policy : Cached.AxiomPolicy} {μ : CheckMode} {ev : Evidences md}
    {F₂ : Nat} {ds₁ ds₂ : List (Declaration md)} {env₁ env₂ : Env md}
    (h₁ : Cached.AcceptsRefUnder policy μ ev ds₁ env₁)
    (h₂ : checkDeclsFromUnder μ policy F₂ ev env₁ ds₂ = .ok env₂) :
    Cached.AcceptsRefUnder policy μ ev (ds₁ ++ ds₂) env₂ := by
  obtain ⟨F₁, hF₁⟩ := h₁
  exact ⟨max F₁ F₂, checkDeclsFromUnder_append hF₁ h₂⟩

/-- Policy-parameterized `EnvModelOkU` preservation when `ds` carries no user-declared constants. -/
theorem checkDeclsFromUnder_envModelOk_of_nil {V : Type w} [SetTheory V]
    {policy : Cached.AxiomPolicy} {μ : CheckMode} (hμ : μ.verifiedChecks = true)
    {F : Nat} {ev : Evidences md} {ds : List (Declaration md)} {env₀ env' : Env md}
    (h0 : EnvModelOkU V μ env₀)
    (hnil : userAxiomsOfDecls ds = [])
    (h : checkDeclsFromUnder μ policy F ev env₀ ds = .ok env') :
    EnvModelOkU V μ env' := by
  unfold checkDeclsFromUnder at h
  rw [foldlM_checkDeclUnder_of_nil μ policy (fueledOps μ F) ev ds env₀ hnil] at h
  exact foldPMU hμ ds env₀ h0 h

end Ix.Kernel
