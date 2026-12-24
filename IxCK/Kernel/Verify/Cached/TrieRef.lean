module

public import IxCK.Kernel.Verify.TrieCheck
public import IxCK.Kernel.Verify.Cached.IndexedRef
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Model.Denotes
import IxCK.Kernel.Model.Iota

public section

/-!
# Model and consistency capstones for the zero-oracle growing-trie kernel (`TrieCheck`)

Connects `checkDeclsTrie`, `checkDeclsTrieWithFinal`, `checkDeclsTrieFrom`,
`checkDeclsTrieFromWithFinal`, `checkDeclsTrieFromTrie`, and
`checkDeclsTrieUnderFrom` directly to `EnvAgree trie 0 env ∧ EnvModelT V .verified env`,
public `Ix.Kernel.Model`, `no_proof_of_False`, and `no_proof_of_Empty`.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics Ix.Kernel.Model

universe w

/-- Single-declaration preservation of `trie.WF ∧ EnvAgree trie 0 env ∧ EnvModelTU V .verified env`. -/
theorem checkDeclTrie_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {trie trie' : FinalTrie md} {env env' : Env md} {d : Declaration md}
    (hwf : trie.WF) (hag : EnvAgree trie 0 env)
    (h0 : EnvModelTU V .verified env)
    (h : checkDeclTrie fuel pre ev (trie, env) d = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env' := by
  obtain ⟨⟨u, hT⟩, hE⟩ := h0
  have hSC : StoreClosed env := StoreClosed.of_envWF u.mp.base2.wf
  obtain ⟨hwf', hag', hstep⟩ := checkDeclTrie_step rulesPack_rulesJ hwf hag hSC h
  refine ⟨hwf', hag', ?_⟩
  rcases hstep with rfl | hrun
  · exact ⟨⟨u, hT⟩, hE⟩
  · exact declStep_preservesTU rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ env) hE (fun hI => hU u hT hE hI) hrun

/-- Fold preservation of `trie.WF ∧ EnvAgree trie 0 env ∧ EnvModelTU V .verified env`. -/
theorem checkDeclsTrieLoop_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {trie trie' : FinalTrie md} {env env' : Env md},
      trie.WF → EnvAgree trie 0 env →
      EnvModelTU V .verified env →
      checkDeclsTrieLoop fuel pre ev (trie, env) ds = .ok (trie', env') →
      trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env'
  | [], _, _, _, _, hwf, hag, h0, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨hwf, hag, h0⟩
  | d :: ds, trie, trie', env, env', hwf, hag, h0, h => by
    simp only [checkDeclsTrieLoop] at h
    cases hd : checkDeclTrie fuel pre ev (trie, env) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨trie1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨hwf1, hag1, h1⟩ := checkDeclTrie_envModelTU_of hU hwf hag h0 hd
      exact checkDeclsTrieLoop_envModelTU_of hU hwf1 hag1 h1 h

/-- Zero-rebuild compositional frontier preservation for `checkDeclsTrieFromTrie`. -/
theorem checkDeclsTrieFromTrie_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {trie₀ trie' : FinalTrie md} {env₀ env' : Env md} {ds : List (Declaration md)}
    (hwf : trie₀.WF) (hag : EnvAgree trie₀ 0 env₀)
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFromTrie fuel pre ev trie₀ env₀ ds = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env' :=
  checkDeclsTrieLoop_envModelTU_of hU hwf hag h0 h

/-- Compositional assumption-frontier preservation returning `trie'.WF`,
`EnvAgree trie' 0 env'` (ready for `whnfFast`/`isDefEqFast`/`inferFast`/
`annotateFast`/`ensureSortFast`), and `EnvModelTU V .verified env'`. -/
theorem checkDeclsTrieFromWithFinal_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {trie' : FinalTrie md} {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFromWithFinal fuel pre ev env₀ ds = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env' :=
  checkDeclsTrieLoop_envModelTU_of hU (mkTrieOfEnv_wf env₀) (mkTrieOfEnv_agree env₀) h0 h

/-- Compositional assumption-frontier preservation for `checkDeclsTrieFrom`. -/
theorem checkDeclsTrieFrom_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFrom fuel pre ev env₀ ds = .ok env') :
    EnvModelTU V .verified env' := by
  unfold checkDeclsTrieFrom at h
  cases hl : checkDeclsTrieFromWithFinal fuel pre ev env₀ ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨trie', envOut⟩ := st
    simp only [hl] at h
    obtain rfl := SilentM.ok.inj h
    exact (checkDeclsTrieFromWithFinal_envModelTU_of hU h0 hl).2.2

/-- Full-proof preservation for `checkDeclsTrieWithFinal`, returning `trie'.WF`,
`EnvAgree trie' 0 env'`, and `EnvModelTU V .verified env'`. -/
theorem checkDeclsTrieWithFinal_envModelTU_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {trie' : FinalTrie md} {env' : Env md}
    (h : checkDeclsTrieWithFinal fuel pre ev ds = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env' :=
  checkDeclsTrieLoop_envModelTU_of hU KeyTrie.WF_empty envAgree_empty EnvModelTU.empty h

/-- Full-proof preservation for `checkDeclsTrieWithFinal` projected to `EnvModelT`. -/
theorem checkDeclsTrieWithFinal_envModelT_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {trie' : FinalTrie md} {env' : Env md}
    (h : checkDeclsTrieWithFinal fuel pre ev ds = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelT V .verified env' :=
  let ⟨h1, h2, h3⟩ := checkDeclsTrieWithFinal_envModelTU_of hU h
  ⟨h1, h2, h3.toT⟩

/-- Policy-parameterized growing-trie frontier preservation when `ds` carries
no user-declared constants. -/
theorem checkDeclsTrieUnderFrom_envModelTU_of_nil_of {V : Type w} [SetTheory V]
    (hU : UniformStepOk V md)
    {policy : Cached.AxiomPolicy} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (hnil : userAxiomsOfDecls ds = [])
    (h : checkDeclsTrieUnderFrom policy fuel pre ev env₀ ds = .ok env') :
    EnvModelTU V .verified env' := by
  unfold checkDeclsTrieUnderFrom checkDeclsTrieUnderFromWithFinal at h
  rw [checkDeclsTrieUnderLoop_of_nil policy fuel pre ev _ hnil] at h
  exact checkDeclsTrieFrom_envModelTU_of hU h0 h

/-- Model existence (`EnvModelM`) for `checkDeclsTrie` (parameterized by `hU`). -/
theorem checkDeclsTrie_sound_of (V : Type w) [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    Nonempty (EnvModelM V .verified env) := by
  unfold checkDeclsTrie at h
  cases hl : checkDeclsTrieWithFinal fuel pre ev ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨trie', envOut⟩ := st
    simp only [hl] at h
    obtain rfl := SilentM.ok.inj h
    obtain ⟨_, _, ⟨⟨u, _⟩, _⟩⟩ := checkDeclsTrieWithFinal_envModelTU_of (V := V) hU hl
    exact ⟨u.mp⟩

/-- Public `Ix.Kernel.Model` existence for `checkDeclsTrie` (parameterized by `hU`). -/
theorem checkDeclsTrie_model_of (V : Type w) [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨mp⟩ := checkDeclsTrie_sound_of V hU h
  exact ⟨Model.Model.ofEnvModelM mp⟩

/-- Consistency (`False`) for `checkDeclsTrie` (parameterized by `hU`). -/
theorem checkDeclsTrie_no_proof_of_False_of (V : Type w) [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨mp⟩ := checkDeclsTrie_sound_of V hU h
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- Consistency (`Empty`) for `checkDeclsTrie` (parameterized by `hU`). -/
theorem checkDeclsTrie_no_proof_of_Empty_of (V : Type w) [SetTheory V]
    (hU : UniformStepOk V md)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨mp⟩ := checkDeclsTrie_sound_of V hU h
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

/-- Single-declaration preservation of `trie.WF ∧ EnvAgree trie 0 env ∧ EnvModelTU`. -/
theorem checkDeclTrie_envModelTU {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {trie trie' : FinalTrie md} {env env' : Env md} {d : Declaration md}
    (hwf : trie.WF) (hag : EnvAgree trie 0 env)
    (h0 : EnvModelTU V .verified env)
    (h : checkDeclTrie fuel pre ev (trie, env) d = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env' :=
  checkDeclTrie_envModelTU_of (uniformStepOk V md) hwf hag h0 h

/-- Fold preservation of `trie.WF ∧ EnvAgree trie 0 env ∧ EnvModelTU`. -/
theorem checkDeclsTrieLoop_envModelTU {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {trie trie' : FinalTrie md} {env env' : Env md}
    (hwf : trie.WF) (hag : EnvAgree trie 0 env)
    (h0 : EnvModelTU V .verified env)
    (h : checkDeclsTrieLoop fuel pre ev (trie, env) ds = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env' :=
  checkDeclsTrieLoop_envModelTU_of (uniformStepOk V md) hwf hag h0 h

/-- Zero-rebuild compositional frontier preservation for `checkDeclsTrieFromTrie`. -/
theorem checkDeclsTrieFromTrie_envModelTU {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {trie₀ trie' : FinalTrie md} {env₀ env' : Env md} {ds : List (Declaration md)}
    (hwf : trie₀.WF) (hag : EnvAgree trie₀ 0 env₀)
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFromTrie fuel pre ev trie₀ env₀ ds = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env' :=
  checkDeclsTrieFromTrie_envModelTU_of (uniformStepOk V md) hwf hag h0 h

/-- Compositional assumption-frontier preservation returning `(trie', env')`. -/
theorem checkDeclsTrieFromWithFinal_envModelTU {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {trie' : FinalTrie md} {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFromWithFinal fuel pre ev env₀ ds = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env' :=
  checkDeclsTrieFromWithFinal_envModelTU_of (uniformStepOk V md) h0 h

/-- Compositional assumption-frontier preservation for `checkDeclsTrieFrom`. -/
theorem checkDeclsTrieFrom_envModelTU {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFrom fuel pre ev env₀ ds = .ok env') :
    EnvModelTU V .verified env' :=
  checkDeclsTrieFrom_envModelTU_of (uniformStepOk V md) h0 h

/-- Full-proof preservation for `checkDeclsTrieWithFinal` (`EnvModelTU`). -/
theorem checkDeclsTrieWithFinal_envModelTU {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {trie' : FinalTrie md} {env' : Env md}
    (h : checkDeclsTrieWithFinal fuel pre ev ds = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelTU V .verified env' :=
  checkDeclsTrieWithFinal_envModelTU_of (uniformStepOk V md) h

/-- Full-proof preservation for `checkDeclsTrieWithFinal` (`EnvModelT`). -/
theorem checkDeclsTrieWithFinal_envModelT {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {trie' : FinalTrie md} {env' : Env md}
    (h : checkDeclsTrieWithFinal fuel pre ev ds = .ok (trie', env')) :
    trie'.WF ∧ EnvAgree trie' 0 env' ∧ EnvModelT V .verified env' :=
  checkDeclsTrieWithFinal_envModelT_of (uniformStepOk V md) h

/-- Policy-parameterized growing-trie frontier preservation when `ds` carries no user axioms. -/
theorem checkDeclsTrieUnderFrom_envModelTU_of_nil {V : Type w} [SetTheory V]
    {policy : Cached.AxiomPolicy} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {ds : List (Declaration md)}
    (h0 : EnvModelTU V .verified env₀)
    (hnil : userAxiomsOfDecls ds = [])
    (h : checkDeclsTrieUnderFrom policy fuel pre ev env₀ ds = .ok env') :
    EnvModelTU V .verified env' :=
  checkDeclsTrieUnderFrom_envModelTU_of_nil_of (uniformStepOk V md) h0 hnil h

/-- Model existence (`EnvModelM`) for `checkDeclsTrie`. -/
theorem checkDeclsTrie_sound (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    Nonempty (EnvModelM V .verified env) :=
  checkDeclsTrie_sound_of V (uniformStepOk V md) h

/-- Public `Ix.Kernel.Model` existence for `checkDeclsTrie`. -/
theorem checkDeclsTrie_model (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  checkDeclsTrie_model_of V (uniformStepOk V md) h

/-- Consistency (`False`) for `checkDeclsTrie`. -/
theorem checkDeclsTrie_no_proof_of_False (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False :=
  checkDeclsTrie_no_proof_of_False_of V (uniformStepOk V md) h

/-- Consistency (`Empty`) for `checkDeclsTrie`. -/
theorem checkDeclsTrie_no_proof_of_Empty (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsTrie fuel pre ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False :=
  checkDeclsTrie_no_proof_of_Empty_of V (uniformStepOk V md) h

end Ix.Kernel
