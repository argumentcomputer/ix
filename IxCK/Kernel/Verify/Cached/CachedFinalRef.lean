module

public import IxCK.Kernel.Verify.CachedFinal
public import IxCK.Kernel.Verify.Cached.IndexedRef
public import IxCK.Kernel.Model.JudgeRules
public import IxCK.Kernel.Model.Fold
public import IxCK.Kernel.MainTheorem
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Model.Denotes
import IxCK.Kernel.Model.Iota
import IxCK.Kernel.Model.StoreCompanions

public section

/-!
# Model, consistency, and compositional frontier capstones for the pure-`Array` cached `CachedFinal` kernel

Connects `IxCK/Kernel/Checker/CachedFinal.lean` (both Mode 1 immortal Phase-A `FinalHEnv` +
warm-cache Phase-B `checkDeclsCachedFinal{,From,Batch}` and Mode 2 sequential incremental
`checkDeclsCachedFinalSeq`) directly to:
* `Model.EnvModelT` (preserving `FinalHEnvInv`, `HEnvAgree`, `FinalHCapsMatch`,
  `RecCtorsResolved`, `FinalHEnvAgree`, and `CheckCache.Ok` across declarations with zero
  cache resets via `CheckCache.Ok.weaken`);
* `Ix.Kernel.Model`, `no_proof_of_False`, and `no_proof_of_Empty`.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics Ix.Kernel.Model

universe w

/-! ## Mode 1: Immortal `FinalHEnv` + warm-cache batch preservation into `EnvModelT` -/

/-- Single-declaration preservation of `HEnvAgree ∧ FinalHCapsMatch ∧ RecCtorsResolved ∧
CheckCache.Ok ∧ LiftCache.Sound ∧ UnliftCache.Sound ∧ EnvModelT` for `checkDeclCachedFinal`. -/
theorem checkDeclCachedFinal_envModelT {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {st st' : CachedCheckState md} {d : Declaration md}
    (hinv : FinalHEnvInv st.ctx)
    (hag : HEnvAgree st.ctx st.limit st.env) (hnla : HNoLateAux st.ctx st.limit)
    (htrie : st.indTrie = mkTrieOfEnv st.env) (hcaps : FinalHCapsMatch st.ctx st.env)
    (hrc : RecCtorsResolved st.env)
    (hc : st.cache.Ok st.env) (hlc : st.lc.Sound) (huc : st.uc.Sound)
    (h0 : EnvModelT V .verified st.env)
    (h : checkDeclCachedFinal fuel pre ev st d = .ok st') :
    st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧ HEnvAgree st.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    EnvModelT V .verified st'.env := by
  obtain ⟨⟨mp, hT⟩, hE⟩ := h0
  have hwf : EnvWF st.env := mp.base2.wf
  have hnop : NatOpGuardInv st.env := mp.toEnvFacts.nat_op_guard
  obtain ⟨hr', ht', hno', hle', hag', htr', hcaps', hrc', hc', hlc', huc', hstep⟩ :=
    checkDeclCachedFinal_step rulesPack_rulesJ hinv hag hnla htrie hcaps hwf hrc (fun _ => hnop)
      hc hlc huc h
  rcases hstep with heq | hrun
  · exact ⟨hr', ht', hno', hle', hag', htr', hcaps', hrc', heq ▸ hc', hlc', huc', heq ▸ ⟨⟨mp, hT⟩, hE⟩⟩
  · have hext : EnvExt st.env st'.env :=
      declRunJ_envExt (fun hb => basisRun_envExt hb)
        (fun hI => by
          rcases hI with ⟨_, _, hN⟩ | hM
          · exact declNativeRunJ_envExt hN
          · exact declIndRunJ_envExt hM)
        hrun
    refine ⟨hr', ht', hno', hle', hag', htr', hcaps', hrc', hc'.weaken hext, hlc', huc', ?_⟩
    exact declStep_preservesT rulesJ_thmValue mp hT (judgeSound_rulesJ_of mp)
      (axiomBits_rulesJ st.env) hE
      (fun hI => by
        rcases hI with ⟨p₀, hdp, hN⟩ | hM
        · exact nativeStep_rulesJ mp hT hE hdp hN
        · exact modeledStep_rulesJ mp hE hM)
      hrun

/-- Fold preservation of `EnvModelT`, `FinalHEnvAgree`, and warm `CheckCache.Ok` across
`checkDeclsCachedFinalBatch`, requiring `HNoLateAux` ONLY at the ending ceiling `st'.limit`
(propagated backwards along `ds` via `checkDeclsCachedFinalBatch_noLateAux`). -/
theorem checkDeclsCachedFinalBatch_envModelT {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {st st' : CachedCheckState md},
      FinalHEnvInv st.ctx →
      HEnvAgree st.ctx st.limit st.env →
      HNoLateAux st.ctx st'.limit →
      st.indTrie = mkTrieOfEnv st.env →
      FinalHCapsMatch st.ctx st.env →
      RecCtorsResolved st.env →
      st.cache.Ok st.env → st.lc.Sound → st.uc.Sound →
      EnvModelT V .verified st.env →
      checkDeclsCachedFinalBatch fuel pre ev st ds = .ok st' →
      st'.ctx.roles = st.ctx.roles ∧ st'.ctx.table = st.ctx.table ∧ st'.ctx.natOps = st.ctx.natOps ∧
      st.limit ≤ st'.limit ∧ HEnvAgree st.ctx st'.limit st'.env ∧
      st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
      RecCtorsResolved st'.env ∧ FinalHEnvAgree st'.env st'.ctx ∧
      st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
      EnvModelT V .verified st'.env
  | [], st, st', hinv, hag, hnlaEnd, htr, hcaps, hrc, hc, hlc, huc, h0, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, htr, hcaps, hrc,
      FinalHEnvAgree.of_caps hag hnlaEnd hcaps, hc, hlc, huc, h0⟩
  | d :: ds, st, st', hinv, hag, hnlaEnd, htr, hcaps, hrc, hc, hlc, huc, h0, h => by
    unfold checkDeclsCachedFinalBatch at h
    cases hd : checkDeclCachedFinal fuel pre ev st d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      simp only [hd] at h
      obtain ⟨hr1, ht1, _, hnla1⟩ := checkDeclCachedFinal_noLateAux hinv hd
      have hinv1 : FinalHEnvInv st1.ctx := FinalHEnv.inv_of_eq hinv hr1 ht1
      obtain ⟨_, _, _, hnlaRest⟩ := checkDeclsCachedFinalBatch_noLateAux hinv1 h
      have hnlaEnd1 : HNoLateAux st1.ctx st'.limit := HNoLateAux.of_eq hnlaEnd hr1 ht1
      have hnlaLim1 : HNoLateAux st.ctx st1.limit :=
        HNoLateAux.of_eq (hnlaRest hnlaEnd1) hr1.symm ht1.symm
      have hnlaLim0 : HNoLateAux st.ctx st.limit := hnla1 hnlaLim1
      obtain ⟨_, _, hno1, hle1, hag1, htr1, hcaps1, hrc1, hc1, hlc1, huc1, hm1⟩ :=
        checkDeclCachedFinal_envModelT hinv hag hnlaLim0 htr hcaps hrc hc hlc huc h0 hd
      have hag1' : HEnvAgree st1.ctx st1.limit st1.env := HEnvAgree.of_eq hag1 hr1 ht1
      obtain ⟨hr2, ht2, hno2, hle2, hag2, htr2, hcaps2, hrc2, hfa2, hc2, hlc2, huc2, hm2⟩ :=
        checkDeclsCachedFinalBatch_envModelT hinv1 hag1' hnlaEnd1 htr1 hcaps1 hrc1 hc1 hlc1 huc1 hm1 h
      exact ⟨hr2.trans hr1, ht2.trans ht1, hno2.trans hno1, Nat.le_trans hle1 hle2,
        HEnvAgree.of_eq hag2 hr1.symm ht1.symm, htr2, hcaps2, hrc2, hfa2, hc2, hlc2, huc2, hm2⟩

/-- Compositional assumption-frontier preservation for `checkDeclsCachedFinalFrom`. -/
theorem checkDeclsCachedFinalFrom_envModelT {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)}
    (h0 : EnvModelT V .verified env₀)
    (h : checkDeclsCachedFinalFrom fuel pre ev env₀ plannedNew ds = .ok env') :
    EnvModelT V .verified env' := by
  unfold checkDeclsCachedFinalFrom at h
  dsimp only at h
  by_cases hlim : Nat.ble 1073741800 (env₀.consts.length + plannedNew.length) = true
  · simp only [hlim, ↓reduceIte] at h; exact nomatch h
  simp only [hlim] at h
  have hlimLt : env₀.consts.length + plannedNew.length < 1073741800 := by
    cases hb : Nat.ble 1073741800 (env₀.consts.length + plannedNew.length) with
    | true => exact absurd hb hlim
    | false =>
      have : ¬ (1073741800 ≤ env₀.consts.length + plannedNew.length) :=
        fun h1 => by rw [Nat.ble_eq_true_of_le h1] at hb; exact nomatch hb
      omega
  obtain ⟨hinv0, _, hbd0, hag0, hcaps0, hlc0⟩ :=
    hOfEnvAndPlanned_spec (!listHasNatOpRoleFO env₀.consts) env₀ plannedNew hlimLt
  rcases hof : hOfEnvAndPlanned (!listHasNatOpRoleFO env₀.consts) env₀ plannedNew with ⟨ctx0, lc0⟩
  simp only [hof] at hinv0 hbd0 hag0 hcaps0 hlc0 h
  by_cases hrcOk : hAddedRecCtorsOk ctx0 env₀.consts.length env₀.consts = true
  case neg => simp [hrcOk] at h
  simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hrc0 : RecCtorsResolved env₀ :=
    RecCtorsResolved.of_hAdded hag0 RecCtorsResolved.empty (List.append_nil _).symm
      (fun _ hk => nomatch hk) hrcOk
  cases hb : checkDeclsCachedFinalBatch fuel pre ev
      ⟨ctx0, env₀.consts.length, env₀, mkTrieOfEnv env₀, CheckCache.empty, lc0, UnliftCache.empty⟩ ds with
  | error _ => simp only [hb] at h; exact nomatch h
  | ok st' =>
    simp only [hb] at h
    by_cases hlimEq : Nat.beq st'.limit (env₀.consts.length + plannedNew.length) = true
    · simp only [hlimEq, ↓reduceIte] at h
      obtain rfl := SilentM.ok.inj h
      have hlimVal : st'.limit = env₀.consts.length + plannedNew.length :=
        Nat.eq_of_beq_eq_true hlimEq
      have hnlaEnd : HNoLateAux ctx0 st'.limit :=
        HNoLateAux.of_bound (fun k p hp => hlimVal ▸ hbd0 k p hp)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm'⟩ :=
        checkDeclsCachedFinalBatch_envModelT
          (st := ⟨ctx0, env₀.consts.length, env₀, mkTrieOfEnv env₀, CheckCache.empty, lc0, UnliftCache.empty⟩)
          hinv0 hag0 hnlaEnd rfl hcaps0 hrc0
          (CheckCache.Ok.empty env₀) hlc0 (UnliftCache.empty_sound 65536) h0 hb
      exact hm'
    · simp only [hlimEq] at h; exact nomatch h

/-- Model existence (`EnvModelM`) for Mode-1 `checkDeclsCachedFinal`. -/
theorem checkDeclsCachedFinal_sound (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsCachedFinal fuel pre ev planned ds = .ok env) :
    Nonempty (EnvModelM V .verified env) := by
  obtain ⟨⟨mp, _⟩, _⟩ := checkDeclsCachedFinalFrom_envModelT (V := V) EnvModelT.empty h
  exact ⟨mp⟩

/-- Public `Ix.Kernel.Model` existence for Mode-1 `checkDeclsCachedFinal`. -/
theorem checkDeclsCachedFinal_model (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsCachedFinal fuel pre ev planned ds = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨mp⟩ := checkDeclsCachedFinal_sound V h
  exact ⟨Model.Model.ofEnvModelM mp⟩

/-- Consistency (`False`) for Mode-1 `checkDeclsCachedFinal`. -/
theorem checkDeclsCachedFinal_no_proof_of_False (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsCachedFinal fuel pre ev planned ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨mp⟩ := checkDeclsCachedFinal_sound V h
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- Consistency (`Empty`) for Mode-1 `checkDeclsCachedFinal`. -/
theorem checkDeclsCachedFinal_no_proof_of_Empty (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {planned : List (ConstantInfo md)} {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsCachedFinal fuel pre ev planned ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨mp⟩ := checkDeclsCachedFinal_sound V h
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

/-! ## Mode 2: Sequential incremental `FinalHEnv` preservation into `EnvModelT` (no `planned`!) -/

/-- Single-declaration preservation of `FinalHEnvInv ∧ HEnvAgree ∧ FinalHCapsMatch ∧
RecCtorsResolved ∧ CheckCache.Ok ∧ LiftCache.Sound ∧ UnliftCache.Sound ∧ EnvModelT`
for Mode-2 sequential `checkDeclCachedFinalSeq`. -/
theorem checkDeclCachedFinalSeq_envModelT {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {st st' : CachedCheckState md} {d : Declaration md}
    (hinv : FinalHEnvInv st.ctx)
    (hbd : ∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit)
    (hlen : st.ctx.table.len.toNat ≤ st.limit)
    (hag : HEnvAgree st.ctx st.limit st.env)
    (htrie : st.indTrie = mkTrieOfEnv st.env) (hcaps : FinalHCapsMatch st.ctx st.env)
    (hrc : RecCtorsResolved st.env)
    (hc : st.cache.Ok st.env) (hlc : st.lc.Sound) (huc : st.uc.Sound)
    (h0 : EnvModelT V .verified st.env)
    (h : checkDeclCachedFinalSeq fuel pre ev st d = .ok st') :
    FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = st.ctx.natOps ∧
    st.limit ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    HEnvAgree st'.ctx st'.limit st'.env ∧
    st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
    RecCtorsResolved st'.env ∧ st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
    EnvModelT V .verified st'.env := by
  obtain ⟨⟨mp, hT⟩, hE⟩ := h0
  have hwf : EnvWF st.env := mp.base2.wf
  have hnop : NatOpGuardInv st.env := mp.toEnvFacts.nat_op_guard
  obtain ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc', hc', hlc', huc', hstep⟩ :=
    checkDeclCachedFinalSeq_step rulesPack_rulesJ hinv hbd hlen hag htrie hcaps hwf hrc
      (fun _ => hnop) hc hlc huc h
  rcases hstep with heq | hrun
  · exact ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc',
      heq ▸ hc', hlc', huc', heq ▸ ⟨⟨mp, hT⟩, hE⟩⟩
  · have hext : EnvExt st.env st'.env :=
      declRunJ_envExt (fun hb => basisRun_envExt hb)
        (fun hI => by
          rcases hI with ⟨_, _, hN⟩ | hM
          · exact declNativeRunJ_envExt hN
          · exact declIndRunJ_envExt hM)
        hrun
    refine ⟨hinv', hno', hle', hbd', hlen', hag', htr', hcaps', hrc',
      hc'.weaken hext, hlc', huc', ?_⟩
    exact declStep_preservesT rulesJ_thmValue mp hT (judgeSound_rulesJ_of mp)
      (axiomBits_rulesJ st.env) hE
      (fun hI => by
        rcases hI with ⟨p₀, hdp, hN⟩ | hM
        · exact nativeStep_rulesJ mp hT hE hdp hN
        · exact modeledStep_rulesJ mp hE hM)
      hrun

/-- Fold preservation of `EnvModelT`, `FinalHEnvAgree`, and warm `CheckCache.Ok` across
Mode-2 `checkDeclsCachedFinalSeqLoop`. -/
theorem checkDeclsCachedFinalSeqLoop_envModelT {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {st st' : CachedCheckState md},
      FinalHEnvInv st.ctx →
      (∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit) →
      st.ctx.table.len.toNat ≤ st.limit →
      HEnvAgree st.ctx st.limit st.env →
      st.indTrie = mkTrieOfEnv st.env →
      FinalHCapsMatch st.ctx st.env →
      RecCtorsResolved st.env →
      st.cache.Ok st.env → st.lc.Sound → st.uc.Sound →
      EnvModelT V .verified st.env →
      checkDeclsCachedFinalSeqLoop fuel pre ev st ds = .ok st' →
      FinalHEnvInv st'.ctx ∧ st'.ctx.natOps = st.ctx.natOps ∧
      st.limit ≤ st'.limit ∧
      (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
      st'.ctx.table.len.toNat ≤ st'.limit ∧
      HEnvAgree st'.ctx st'.limit st'.env ∧
      st'.indTrie = mkTrieOfEnv st'.env ∧ FinalHCapsMatch st'.ctx st'.env ∧
      RecCtorsResolved st'.env ∧ FinalHEnvAgree st'.env st'.ctx ∧
      st'.cache.Ok st'.env ∧ st'.lc.Sound ∧ st'.uc.Sound ∧
      EnvModelT V .verified st'.env
  | [], st, st', hinv, hbd, hlen, hag, htr, hcaps, hrc, hc, hlc, huc, h0, h => by
    obtain rfl := SilentM.ok.inj h
    exact ⟨hinv, rfl, Nat.le_refl _, hbd, hlen, hag, htr, hcaps, hrc,
      FinalHEnvAgree.of_caps hag (HNoLateAux.of_bound hbd) hcaps, hc, hlc, huc, h0⟩
  | d :: ds, st, st', hinv, hbd, hlen, hag, htr, hcaps, hrc, hc, hlc, huc, h0, h => by
    unfold checkDeclsCachedFinalSeqLoop at h
    cases hd : checkDeclCachedFinalSeq fuel pre ev st d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      simp only [hd] at h
      obtain ⟨hinv1, hno1, hle1, hbd1, hlen1, hag1, htr1, hcaps1, hrc1, hc1, hlc1, huc1, hm1⟩ :=
        checkDeclCachedFinalSeq_envModelT hinv hbd hlen hag htr hcaps hrc hc hlc huc h0 hd
      obtain ⟨hinv2, hno2, hle2, hbd2, hlen2, hag2, htr2, hcaps2, hrc2, hfa2, hc2, hlc2, huc2, hm2⟩ :=
        checkDeclsCachedFinalSeqLoop_envModelT hinv1 hbd1 hlen1 hag1 htr1 hcaps1 hrc1 hc1 hlc1 huc1 hm1 h
      exact ⟨hinv2, hno2.trans hno1, Nat.le_trans hle1 hle2, hbd2, hlen2,
        hag2, htr2, hcaps2, hrc2, hfa2, hc2, hlc2, huc2, hm2⟩

/-- Full-proof preservation for Mode-2 sequential `checkDeclsCachedFinalSeq` from `Env.empty`. -/
theorem checkDeclsCachedFinalSeq_envModelT {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsCachedFinalSeq fuel pre ev ds = .ok env) :
    EnvModelT V .verified env := by
  unfold checkDeclsCachedFinalSeq at h
  cases hl : checkDeclsCachedFinalSeqLoop fuel pre ev
      ⟨FinalHEnv.empty 256 true, 0, Env.empty, KeyTrie.empty, CheckCache.empty,
       LiftCache.empty 65536, UnliftCache.empty 65536⟩ ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st' =>
    simp only [hl] at h
    obtain rfl := SilentM.ok.inj h
    obtain ⟨hinv0, hlen0, hnone0⟩ := FinalHEnv.empty_inv (md := md) (capHint := 256) (m := 8) (by decide) (by decide) true
    have hbd0 : ∀ k p, (FinalHEnv.empty (md := md) 256 true).findSlot? k = some p → p.1.toNat ≤ 0 :=
      fun k p hp => by rw [hnone0 k] at hp; exact nomatch hp
    have hag0 : HEnvAgree (FinalHEnv.empty (md := md) 256 true) 0 Env.empty := by
      refine ⟨fun k => ?_, fun k hci hf => by
        rw [FinalHEnv.find?_eq, hnone0 k] at hf; exact nomatch hf⟩
      unfold FinalHEnv.indexedFind?; rw [hnone0 k]; rfl
    have hcaps0 : FinalHCapsMatch (FinalHEnv.empty (md := md) 256 true) Env.empty :=
      ⟨rfl, rfl, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hm'⟩ :=
      checkDeclsCachedFinalSeqLoop_envModelT (V := V)
        (st := ⟨FinalHEnv.empty 256 true, 0, Env.empty, KeyTrie.empty, CheckCache.empty,
          LiftCache.empty 65536, UnliftCache.empty 65536⟩)
        hinv0 hbd0 (by rw [hlen0]; exact Nat.le_refl 0)
        hag0 rfl hcaps0 RecCtorsResolved.empty (CheckCache.Ok.empty Env.empty)
        (LiftCache.empty_sound 65536) (UnliftCache.empty_sound 65536) EnvModelT.empty hl
    exact hm'

/-- Model existence (`EnvModelM`) for Mode-2 `checkDeclsCachedFinalSeq`. -/
theorem checkDeclsCachedFinalSeq_sound (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsCachedFinalSeq fuel pre ev ds = .ok env) :
    Nonempty (EnvModelM V .verified env) := by
  obtain ⟨⟨mp, _⟩, _⟩ := checkDeclsCachedFinalSeq_envModelT (V := V) h
  exact ⟨mp⟩

/-- Public `Ix.Kernel.Model` existence for Mode-2 `checkDeclsCachedFinalSeq`. -/
theorem checkDeclsCachedFinalSeq_model (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsCachedFinalSeq fuel pre ev ds = .ok env) :
    Nonempty (Ix.Kernel.Model V env) := by
  obtain ⟨mp⟩ := checkDeclsCachedFinalSeq_sound V h
  exact ⟨Model.Model.ofEnvModelM mp⟩

/-- Consistency (`False`) for Mode-2 `checkDeclsCachedFinalSeq`. -/
theorem checkDeclsCachedFinalSeq_no_proof_of_False (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsCachedFinalSeq fuel pre ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨mp⟩ := checkDeclsCachedFinalSeq_sound V h
  exact fun c hc hty => no_constant_of_False mp c hc hty

/-- Consistency (`Empty`) for Mode-2 `checkDeclsCachedFinalSeq`. -/
theorem checkDeclsCachedFinalSeq_no_proof_of_Empty (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {ds : List (Declaration md)} {env : Env md}
    (h : checkDeclsCachedFinalSeq fuel pre ev ds = .ok env) :
    ∀ c ∈ env.consts, c.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨mp⟩ := checkDeclsCachedFinalSeq_sound V h
  exact fun c hc hty => no_constant_of_Empty mp c hc hty

end Ix.Kernel
