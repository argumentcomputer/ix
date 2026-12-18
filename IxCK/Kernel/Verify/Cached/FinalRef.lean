module

public import IxCK.Kernel.Verify.FinalCheck
public import IxCK.Kernel.Verify.Cached.IndexedRef
public import IxCK.Kernel.Model.JudgeRules
public import IxCK.Kernel.Model.Fold
public import IxCK.Kernel.MainTheorem
public import IxCK.Kernel.Model.FoldUJ
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Model.Denotes
import IxCK.Kernel.Model.Iota
import IxCK.Kernel.Model.StoreCompanions
import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute

public section

/-!
# Model, consistency, and compositional frontier capstones for the shard-immutable `FinalEnv` kernel

Connects `IxCK/Kernel/Checker/FinalCheck.lean` directly to:
* `Model.EnvModelUT` (preserving `FinalTrieInv`, `EnvAgree`, `FinalCapsMatch`,
  `RecCtorsResolved`, and `FinalEnvAgree` across declarations and interleaved
  shard loops);
* `Ix.Kernel.Model`, `no_proof_of_False`, and `no_proof_of_Empty`.

Every non-basis inductive block goes to the uniform installer, so the invariant is
`EnvModelUT` (a model with its stored inductives covered), and each theorem takes the
uniform installer's model step `BlockStepJ V .verified rulesJ` as a hypothesis.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics Ix.Kernel.Model

universe w

/-! ## Single-declaration and loop preservation into `EnvModelUT` -/

/-- Single-declaration preservation of `EnvAgree ∧ FinalCapsMatch ∧ RecCtorsResolved ∧ PrimEnableValid ∧ EnvModelUT`
for `checkDeclTrieFinal`. -/
theorem checkDeclTrieFinal_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {ctx ctx' : FinalEnv md} (hinv : FinalTrieInv ctx.trie)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md} {recs? : Option (BlockRecords md)}
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hrc : RecCtorsResolved env)
    (hprim : PrimEnableValid ctx.prim env)
    (h0 : EnvModelUT V .verified env)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d recs? = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    PrimEnableValid ctx'.prim env' ∧
    EnvModelUT V .verified env' := by
  obtain ⟨⟨mp, hT, hcov⟩, hE⟩ := h0
  have hwf : EnvWF env := mp.base2.wf
  have hnop : NatOpGuardInv env := mp.toEnvFacts.nat_op_guard
  obtain ⟨htrie', hprim', hle', hag', hcaps', hrc', hpres', hstep⟩ :=
    checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps hwf hrc hnop hprim h
  rcases hstep with rfl | hrun
  · exact ⟨htrie', hprim', hle', hag', hcaps', hrc', hprim'.symm ▸ hprim, ⟨⟨mp, hT, hcov⟩, hE⟩⟩
  · have hext : EnvExt env env' :=
      declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => blockRouteJ_envExt hI) hrun
    have hprimNext : PrimEnableValid ctx'.prim env' :=
      hprim'.symm ▸ hprim.weaken hext hpres'.1 hpres'.2.1 hpres'.2.2
    refine ⟨htrie', hprim', hle', hag', hcaps', hrc', hprimNext, ?_⟩
    exact declStep_preservesUJ rulesJ_thmValue hblock mp hT hcov (judgeSound_rulesJ_of mp)
      (axiomBits_rulesJ env) hE hrun

/-- Fold preservation of `EnvModelUT`, `FinalEnvAgree`, and `PrimEnableValid` for
`checkDeclsTrieFinalLoop`, requiring `NoLateAux` ONLY at the ending ceiling `limit'`
(propagated backwards along `ds` via `checkDeclsTrieFinalLoop_noLateAux`). -/
theorem checkDeclsTrieFinalLoop_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md} :
    ∀ {ds : List (Declaration md × Option (BlockRecords md))} {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {env env' : Env md},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      PrimEnableValid ctx.prim env →
      EnvModelUT V .verified env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧
      FinalCapsMatch ctx' env' ∧
      RecCtorsResolved env' ∧
      FinalEnvAgree env' ctx' ∧
      PrimEnableValid ctx'.prim env' ∧
      EnvModelUT V .verified env'
  | [], ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, h => by
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hprim, h0⟩
  | (d, recs?) :: ds, ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim,
      h0, h => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d recs? with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hd
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
      obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, hprim1, hm1⟩ :=
        checkDeclTrieFinal_envModelT hblock hinv hag hnlaLim0 hcaps hrc hprim h0 hd
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprim2, hm2⟩ :=
        checkDeclsTrieFinalLoop_envModelT hblock hinv1 hag1' hnlaEnd1 hcaps1 hrc1 hprim1 hm1 h
      exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2, hrc2, hfa2, hprim2, hm2⟩

/-- Zero-rebuild compositional frontier preservation for `checkDeclsTrieFinalFromFinal`. -/
theorem checkDeclsTrieFinalFromFinal_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {ctx ctx' : FinalEnv md} (hinv : FinalTrieInv ctx.trie)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env₀ env' : Env md} {ds : List (Declaration md × Option (BlockRecords md))}
    (hag : EnvAgree ctx.trie limit env₀) (hnlaEnd : NoLateAux ctx.trie limit')
    (hcaps : FinalCapsMatch ctx env₀) (hrc : RecCtorsResolved env₀)
    (hprim : PrimEnableValid ctx.prim env₀)
    (h0 : EnvModelUT V .verified env₀)
    (h : checkDeclsTrieFinalFromFinal fuel pre ev ctx limit env₀ ds = .ok (ctx', limit', env')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' env' ∧
    FinalCapsMatch ctx' env' ∧
    RecCtorsResolved env' ∧
    FinalEnvAgree env' ctx' ∧
    PrimEnableValid ctx'.prim env' ∧
    EnvModelUT V .verified env' :=
  checkDeclsTrieFinalLoop_envModelT hblock hinv hag hnlaEnd hcaps hrc hprim h0 h

/-! ## Compositional frontier and full-proof capstones -/

/-- Compositional assumption-frontier preservation returning `(ctx', env')`:
given any authenticated frontier `env₀` with `EnvModelUT V .verified env₀`,
`checkDeclsTrieFinalFromWithFinal` yields `FinalTrieInv`, `FinalEnvAgree`,
`RecCtorsResolved`, and `EnvModelUT V .verified env'`. -/
theorem checkDeclsTrieFinalFromWithFinal_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md × Option (BlockRecords md))} {ctx' : FinalEnv md}
    (h0 : EnvModelUT V .verified env₀)
    (h : checkDeclsTrieFinalFromWithFinal fuel pre ev env₀ plannedNew ds = .ok (ctx', env')) :
    FinalTrieInv ctx'.trie ∧
    FinalEnvAgree env' ctx' ∧
    RecCtorsResolved env' ∧
    EnvModelUT V .verified env' := by
  unfold checkDeclsTrieFinalFromWithFinal at h
  dsimp only at h
  by_cases hrcOk : addedRecCtorsOkIdx (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length env₀.consts = true
  case neg => simp [hrcOk] at h
  simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hl : checkDeclsTrieFinalLoop fuel pre ev
      (mkFinalEnvWith (!listHasNatOpRoleFO env₀.consts) (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length,
        env₀.consts.length, env₀) ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨ctx1, limit1, env1⟩ := st
    simp only [hl] at h
    by_cases hlim : Nat.beq limit1 (env₀.consts.length + plannedNew.length) = true
    · rw [if_pos hlim] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have hlimEq : limit1 = env₀.consts.length + plannedNew.length :=
        Nat.eq_of_beq_eq_true hlim
      have hinv := mkFinalTrieFrom_inv env₀ plannedNew
      have hag0 := mkFinalTrieFrom_agree env₀ plannedNew
      have hcaps0 := FinalCapsMatch.mkFinalEnvWith (natOps := !listHasNatOpRoleFO env₀.consts) hag0
      have hrc0 : RecCtorsResolved env₀ :=
        RecCtorsResolved.of_added hag0 RecCtorsResolved.empty (List.append_nil _).symm
          (fun _ hk => nomatch hk) hrcOk
      have hnlaEnd : NoLateAux (mkFinalTrieFrom env₀ plannedNew) limit1 :=
        NoLateAux.of_bound (fun _ _ _ hf =>
          hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hf)
      obtain ⟨htrie', _, _, _, _, hrc', hfa', _, hm'⟩ :=
        checkDeclsTrieFinalLoop_envModelT hblock hinv hag0 hnlaEnd hcaps0 hrc0 (PrimEnableValid.none env₀) h0 hl
      exact ⟨htrie'.symm ▸ hinv, hfa', hrc', hm'⟩
    · rw [if_neg hlim] at h; exact nomatch h

/-- Compositional assumption-frontier preservation for `checkDeclsTrieFinalFrom`. -/
theorem checkDeclsTrieFinalFrom_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md × Option (BlockRecords md))}
    (h0 : EnvModelUT V .verified env₀)
    (h : checkDeclsTrieFinalFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    EnvModelUT V .verified env' := by
  unfold checkDeclsTrieFinalFrom at h
  cases hl : checkDeclsTrieFinalFromWithFinal fuel pre ev env₀ plannedNew ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok res =>
    obtain ⟨ctx', envOut⟩ := res
    simp only [hl] at h
    obtain rfl := SilentM.ok.inj h
    exact (checkDeclsTrieFinalFromWithFinal_envModelT hblock h0 hl).2.2.2

/-- Full-proof preservation for `checkDeclsTrieFinalWithFinal` from `Env.empty`. -/
theorem checkDeclsTrieFinalWithFinal_envModelT {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md × Option (BlockRecords md))}
    {ctx' : FinalEnv md} {env' : Env md}
    (h : checkDeclsTrieFinalWithFinal fuel pre ev planned ds = .ok (ctx', env')) :
    FinalTrieInv ctx'.trie ∧
    FinalEnvAgree env' ctx' ∧
    RecCtorsResolved env' ∧
    EnvModelUT V .verified env' :=
  checkDeclsTrieFinalFromWithFinal_envModelT hblock EnvModelUT.empty h

/-- Policy-parameterized frontier preservation when `ds` carries no user-declared constants. -/
theorem checkDeclsTrieFinalUnderFromWithFinal_envModelT_of_nil {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {policy : Cached.AxiomPolicy} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md × Option (BlockRecords md))} {ctx' : FinalEnv md}
    (h0 : EnvModelUT V .verified env₀)
    (hnil : userAxiomsOfDecls (ds.map Prod.fst) = [])
    (h : checkDeclsTrieFinalUnderFromWithFinal policy fuel pre ev env₀ plannedNew ds = .ok (ctx', env')) :
    FinalTrieInv ctx'.trie ∧
    FinalEnvAgree env' ctx' ∧
    RecCtorsResolved env' ∧
    EnvModelUT V .verified env' := by
  unfold checkDeclsTrieFinalUnderFromWithFinal at h
  dsimp only at h
  rw [checkDeclsTrieFinalUnderLoop_of_nil policy fuel pre ev _ hnil] at h
  exact checkDeclsTrieFinalFromWithFinal_envModelT hblock h0 h

/-- Policy-parameterized frontier preservation for `checkDeclsTrieFinalUnderFrom`. -/
theorem checkDeclsTrieFinalUnderFrom_envModelT_of_nil {V : Type w} [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {policy : Cached.AxiomPolicy} {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md × Option (BlockRecords md))}
    (h0 : EnvModelUT V .verified env₀)
    (hnil : userAxiomsOfDecls (ds.map Prod.fst) = [])
    (h : checkDeclsTrieFinalUnderFrom policy fuel pre ev env₀ plannedNew ds = .ok env') :
    EnvModelUT V .verified env' := by
  unfold checkDeclsTrieFinalUnderFrom at h
  cases hl : checkDeclsTrieFinalUnderFromWithFinal policy fuel pre ev env₀ plannedNew ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok res =>
    obtain ⟨_, envOut⟩ := res
    simp only [hl] at h
    obtain rfl := SilentM.ok.inj h
    exact (checkDeclsTrieFinalUnderFromWithFinal_envModelT_of_nil hblock h0 hnil hl).2.2.2

/-- Model existence (`EnvModelM`) for `checkDeclsTrieFinal`. -/
theorem checkDeclsTrieFinal_sound (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md × Option (BlockRecords md))} {env : Env md}
    (h : checkDeclsTrieFinal fuel pre ev planned ds = .ok env) :
    Nonempty (EnvModelM V .verified env) := by
  unfold checkDeclsTrieFinal at h
  cases hl : checkDeclsTrieFinalWithFinal fuel pre ev planned ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok res =>
    obtain ⟨_, envOut⟩ := res
    simp only [hl] at h
    obtain rfl := SilentM.ok.inj h
    obtain ⟨_, _, _, ⟨⟨mp, _⟩, _⟩⟩ := checkDeclsTrieFinalWithFinal_envModelT (V := V) hblock hl
    exact ⟨mp⟩

/-- Public `Ix.Kernel.Model` existence for `checkDeclsTrieFinal`. -/
theorem checkDeclsTrieFinal_model (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md × Option (BlockRecords md))} {env : Env md}
    (h : checkDeclsTrieFinal fuel pre ev planned ds = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨mp⟩ := checkDeclsTrieFinal_sound V hblock h
  exact ⟨Model.Model.ofEnvModelM mp⟩

/-- Consistency (`False`) for `checkDeclsTrieFinal`. -/
theorem checkDeclsTrieFinal_no_proof_of_False (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md × Option (BlockRecords md))} {env : Env md}
    (h : checkDeclsTrieFinal fuel pre ev planned ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨mp⟩ := checkDeclsTrieFinal_sound V hblock h
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- Consistency (`Empty`) for `checkDeclsTrieFinal`. -/
theorem checkDeclsTrieFinal_no_proof_of_Empty (V : Type w) [SetTheory V]
    (hblock : BlockStepJ V .verified (rulesJ (md := md)))
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md × Option (BlockRecords md))} {env : Env md}
    (h : checkDeclsTrieFinal fuel pre ev planned ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨mp⟩ := checkDeclsTrieFinal_sound V hblock h
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

end Ix.Kernel
