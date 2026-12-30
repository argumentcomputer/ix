module

public import IxCK.ConIx.NbERed
public import IxCK.ConIx.Verify.NbEBase
public import IxCK.Kernel.Verify.NativeCore
import all IxCK.Kernel.Verify.NativeTypes
import all IxCK.Kernel.Verify.Level

@[expose] public section

/-!
# Reduction Helpers, `nbeExpH` Lifting, & `NbERedCoreSound` (`IxCK.ConIx.Verify.NbERedHelpers`)

Layer 3a of the formal soundness proof for `IxCK.ConIx.NbERed`:
1. **`NbERedStep`** (exact `lets` equality across all `NbERed` operations) and **`NbEExprOk`**.
2. **`Infer.full_to_io`**, **`fvarBoundDeep`** preservation lemmas, and **`nbeExpH`**
   (`HExpr.ofExpr (expandLets lts e.toExpr)`) homomorphic lifting of `NativeCore.lean` helpers!
3. Soundness specs for every non-mutual helper in `NbERed.lean` (`nbeIsEquivLvl`,
   `nbeConstTyAt`, `nbeConstValAt`, `nbeUnfoldInfo`, `nbeLetHead?`, `nbeApplyHeadVal`,
   `nbeUnfoldDefinition`, `nbeUnfoldConstHead`, `nbeStrLitWhnfStep`, `nbeStrLitDefEqStepL/R`,
   `nbeProjEntryTypeAtClosedRevS`, `nbeFlushWhnfPend`).
4. Master mutual soundness bundle **`NbERedCoreSound`** (covering all 29 mutual functions
   in `NbERed.lean`, certifying BOTH `.ok` semantics AND `.err` worker-state invariant
   preservation!) plus base case `nbeRedCore_zero`.

Strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.Kernel (Mode Key Role Level LevelParam Literal BinderMeta PropWhen ReducibilityHint
  Expr ConstantVal ConstantInfo Env EnvExt StoreClosed EnvWF
  HExpr HConstantVal HConstInfo HRecRule HProjEntry FinalHEnv
  HIotaRecHead HIotaMajorRule HIotaMajorHit HStructEtaHead HStructUnitHead HRescuePlan
  FinalHEnvAgree HEnvAgree RecCtorsResolved NatOpGuardInv
  hexprEqFO keyEqArr levelEqFO levelListEqFO fvarBoundDeep
  hGetAppFn hGetAppArgs hNumArgs hCollectAppSpineAcc hCollectAppSpineRev hCollectAppSpineArr
  hMkAppN hAllBVarClosed hPeelBetaNever hPeelBetaNeverArr hEqInstListClosed
  hClassifyNatRed hMatchNatOffsetPair hNatAddSuccStep hSameHeadMatch hClassifyStuck
  hClassifyProjHead hRecHead hRecHeadArr hIotaMajorRule hRescuePlan
  hStructEtaHead hStructUnitHead hIsUnitLikeTy hEtaProjs hEtaFabArgsE
  hProofFastPair hTypeSortPW hSlotsNever hPiResidual hLamPw
  hStrLitToCtor hStrLitToCtorListNat hMatchStringOfList
  hexprEqFO_toExpr keyEqArr_sound levelEqFO_eq levelListEqFO_eq
  hCollectAppSpineAcc_spec hCollectAppSpineRev_spec hCollectAppSpineArr_spec
  hMkAppN_spec hAllBVarClosed_iff hPeelBetaNever_spec hPeelBetaNeverArr_eq
  hEqInstListClosed_sound
  hClassifyNatRed_spec hMatchNatOffsetPair_spec hNatAddSuccStep_sound
  hSameHeadMatch_spec hClassifyStuck_spec hClassifyProjHead_spec
  hRecHead_sound hRecHeadArr_sound hIotaMajorRule_sound hRescuePlan_sound
  hStructEtaHead_sound hStructUnitHead_sound hIsUnitLikeTy_sound hEtaProjs_spec
  hNatOpStored_sound hNatAddTyOk_sound hTowerSlotsAll_eq hAndRescueSlots_sound
  hProofFastPair_yes hTypeSortPW_sound certs_of_hSlotsNever certs_of_hSlotsNever_instLevelParams
  hPiResidual_spec hLamPw_eq hNatAddLit_spec
  constsResolve_getAppFn constsResolve_getAppArgs constsResolve_mkAppN
  constsResolve_instantiateList constsResolve_abstract1 constsResolve_abstractRange
  constsResolve_piResidual constsResolve_natLitToConstructor constsResolve_litToCtorIfNat
  constsResolve_strLitToConstructor constsResolve_natOpResult_wf
  constsResolve_const_type constsResolve_unfoldDefinition constsResolve_projEntry_typeAt
  constsResolve_etaProjs)
open Ix.Kernel.Rules (Grade Red DefEq Infer Certs DefEqList EtaProjCerts FireSem)
open Ix.ConIx

local instance (priority := high) instBEqU8NbERH : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbERH : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbERH : BEq UInt64 := ⟨beqU64⟩

/-! ## Section 1: `NbERedStep`, `NbEExprOk`, `Infer.full_to_io`, & `fvarBoundDeep` Helpers -/

/-- Reduction-only state evolution: `NbERed` never pushes lazy `let`s, so `lets` is EXACTLY equal! -/
structure NbERedStep (st₁ st₂ : NbEWorkerState) : Prop where
  curEpEq  : st₂.curEpoch = st₁.curEpoch
  taskEpEq : st₂.taskEpoch = st₁.taskEpoch
  limEq    : st₂.taskLimit = st₁.taskLimit
  capsEq   : st₂.taskCaps = st₁.taskCaps
  letsEq   : st₂.lets = st₁.lets

theorem NbERedStep.refl (st : NbEWorkerState) : NbERedStep st st :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem NbERedStep.trans {a b c : NbEWorkerState}
    (h1 : NbERedStep a b) (h2 : NbERedStep b c) : NbERedStep a c :=
  ⟨h2.curEpEq.trans h1.curEpEq, h2.taskEpEq.trans h1.taskEpEq,
   h2.limEq.trans h1.limEq, h2.capsEq.trans h1.capsEq, h2.letsEq.trans h1.letsEq⟩

theorem NbERedStep.toStateStep {a b : NbEWorkerState} (h : NbERedStep a b) : NbEStateStep a b :=
  ⟨h.curEpEq, h.taskEpEq, h.limEq, h.capsEq, h.letsEq ▸ NbELetExt.refl a.lets⟩

theorem NbERedStep.ofLetsEq {a b : NbEWorkerState} (h : NbEStateStep a b)
    (hl : b.lets = a.lets) : NbERedStep a b :=
  ⟨h.curEpEq, h.taskEpEq, h.limEq, h.capsEq, hl⟩

/-- Well-formedness + lazy-`let` range + resolved constants under `expandLets lts`. -/
abbrev NbEExprOk (env : Env .anon) (lts : NbELetStore) (e : HExpr .anon) : Prop :=
  e.Wf ∧ e.toExpr.letsBelow lts.count.toNat ∧ (expandLets lts e.toExpr).constsResolve env = true

theorem NbEExprOk.of_noLet {env : Env .anon} {lts : NbELetStore} {e : HExpr .anon}
    (he : e.Wf) (hno : hHasNoLetFVar e = true) (hcr : e.toExpr.constsResolve env = true) :
    NbEExprOk env lts e :=
  ⟨he, (letsBelow_zero_of_hHasNoLetFVar he hno).mono (Nat.zero_le _),
   by rw [expandLets_of_hHasNoLetFVar lts he hno]; exact hcr⟩

theorem NbEExprOk.inv_app {env : Env .anon} {lts : NbELetStore} {h m} {f a : HExpr .anon}
    (he : NbEExprOk env lts (.app h m f a)) :
    NbEExprOk env lts f ∧ NbEExprOk env lts a := by
  obtain ⟨hw, hb, hc⟩ := he
  obtain ⟨hf, ha⟩ := hw.inv_app
  simp only [HExpr.toExpr, Expr.letsBelow] at hb
  simp only [HExpr.toExpr, expandLets_app, Expr.constsResolve, Bool.and_eq_true] at hc
  exact ⟨⟨hf, hb.1, hc.1⟩, ⟨ha, hb.2, hc.2⟩⟩

theorem NbEExprOk.inv_lam {env : Env .anon} {lts : NbELetStore} {h m} {ty b : HExpr .anon} {bm}
    (he : NbEExprOk env lts (.lam h m ty b bm)) :
    NbEExprOk env lts ty ∧ NbEExprOk env lts b := by
  obtain ⟨hw, hb, hc⟩ := he
  obtain ⟨ht, hbw⟩ := hw.inv_lam
  simp only [HExpr.toExpr, Expr.letsBelow] at hb
  simp only [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at hc
  exact ⟨⟨ht, hb.1, hc.1⟩, ⟨hbw, hb.2, hc.2⟩⟩

theorem NbEExprOk.inv_forallE {env : Env .anon} {lts : NbELetStore} {h m} {ty b : HExpr .anon} {bm}
    (he : NbEExprOk env lts (.forallE h m ty b bm)) :
    NbEExprOk env lts ty ∧ NbEExprOk env lts b := by
  obtain ⟨hw, hb, hc⟩ := he
  obtain ⟨ht, hbw⟩ := hw.inv_forallE
  simp only [HExpr.toExpr, Expr.letsBelow] at hb
  simp only [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at hc
  exact ⟨⟨ht, hb.1, hc.1⟩, ⟨hbw, hb.2, hc.2⟩⟩

theorem NbEExprOk.inv_proj {env : Env .anon} {lts : NbELetStore} {h m} {s : Key .anon} {i : Nat}
    {sub : HExpr .anon} (he : NbEExprOk env lts (.proj h m s i sub)) :
    (env.find? s).isSome = true ∧ NbEExprOk env lts sub := by
  obtain ⟨hw, hb, hc⟩ := he
  have hs := hw.inv_proj
  simp only [HExpr.toExpr, Expr.letsBelow] at hb
  simp only [HExpr.toExpr, expandLets_proj, Expr.constsResolve, Bool.and_eq_true] at hc
  exact ⟨hc.1, ⟨hs, hb, hc.2⟩⟩

/-- `NbERed` never touches `lets`: fast 1-step `lets` preservation lemmas for `NbEWorkerState` helpers. -/
theorem _root_.Ix.ConIx.NbEWorkerState.expandLetsS_letsEq (st : NbEWorkerState) (e : HExpr .anon) :
    (st.expandLetsS e).st.lets = st.lets := by
  unfold NbEWorkerState.expandLetsS
  by_cases h : hHasNoLetFVar e = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

theorem _root_.Ix.ConIx.NbEWorkerState.expandLetsListS_letsEq :
    ∀ (st : NbEWorkerState) (es : List (HExpr .anon)), (st.expandLetsListS es).2.lets = st.lets
  | _, [] => rfl
  | st, e :: rest => by
    unfold NbEWorkerState.expandLetsListS; dsimp only
    exact (NbEWorkerState.expandLetsListS_letsEq (st.expandLetsS e).st rest).trans (st.expandLetsS_letsEq e)

theorem _root_.Ix.ConIx.NbEWorkerState.internAppS_letsEq (st : NbEWorkerState) (f a : HExpr .anon) :
    (st.internAppS f a).st.lets = st.lets := rfl

theorem _root_.Ix.ConIx.NbEWorkerState.internLamS_letsEq (st : NbEWorkerState) (ty b : HExpr .anon) (bm : BinderMeta) :
    (st.internLamS ty b bm).st.lets = st.lets := rfl

theorem _root_.Ix.ConIx.NbEWorkerState.internForallES_letsEq (st : NbEWorkerState) (ty b : HExpr .anon) (bm : BinderMeta) :
    (st.internForallES ty b bm).st.lets = st.lets := rfl

theorem _root_.Ix.ConIx.NbEWorkerState.internProjS_letsEq (st : NbEWorkerState) (s : Key .anon) (i : Nat) (sub : HExpr .anon) :
    (st.internProjS s i sub).st.lets = st.lets := rfl

theorem _root_.Ix.ConIx.NbEWorkerState.internFVarS_letsEq (st : NbEWorkerState) (idx : Nat) (ty : HExpr .anon) :
    (st.internFVarS idx ty).st.lets = st.lets := rfl

theorem _root_.Ix.ConIx.NbEWorkerState.mkAppNS_letsEq (st : NbEWorkerState) (f : HExpr .anon) (args : List (HExpr .anon)) :
    (st.mkAppNS f args).st.lets = st.lets := by
  unfold NbEWorkerState.mkAppNS; cases args <;> rfl

theorem _root_.Ix.ConIx.NbEWorkerState.mkAppNArrRevS_letsEq (st : NbEWorkerState) (f : HExpr .anon)
    (argsRev : Array (HExpr .anon)) : (st.mkAppNArrRevS f argsRev).st.lets = st.lets := by
  unfold NbEWorkerState.mkAppNArrRevS
  by_cases h : Nat.beq argsRev.size 0 = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

theorem _root_.Ix.ConIx.NbEWorkerState.mkAppNArrRevDropS_letsEq (st : NbEWorkerState) (f : HExpr .anon)
    (argsRev : Array (HExpr .anon)) (need : Nat) :
    (st.mkAppNArrRevDropS f argsRev need).st.lets = st.lets := by
  unfold NbEWorkerState.mkAppNArrRevDropS; dsimp only
  by_cases h : Nat.beq (argsRev.size - need) 0 = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

theorem _root_.Ix.ConIx.NbEWorkerState.inst1S_letsEq (st : NbEWorkerState) (e v : HExpr .anon) (d : Nat) :
    (st.inst1S e v d).st.lets = st.lets := by
  unfold NbEWorkerState.inst1S
  by_cases h1 : Nat.ble (HExpr.bvarBound e) d = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : Ix.Kernel.hIsSmallMeta e.metaW = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      cases e with
      | bvar _ _ i =>
        dsimp only
        by_cases h3 : Nat.beq i d = true
        · rw [ite_eq_left h3]
        · rw [ite_eq_right h3]
          by_cases h4 : Nat.blt d i = true
          · rw [ite_eq_left h4]
          · rw [ite_eq_right h4]
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _
      | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ => rfl

theorem _root_.Ix.ConIx.NbEWorkerState.instListClosedS_letsEq (st : NbEWorkerState) (e : HExpr .anon)
    (vs : List (HExpr .anon)) (d : Nat) : (st.instListClosedS e vs d).st.lets = st.lets := by
  unfold NbEWorkerState.instListClosedS
  cases vs with
  | nil => rfl
  | cons v rest =>
    dsimp only
    by_cases h1 : Nat.ble (HExpr.bvarBound e) d = true
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : Ix.Kernel.hIsSmallMeta e.metaW = true
      · rw [ite_eq_left h2]; cases rest <;> rfl
      · rw [ite_eq_right h2]
        cases e with
        | bvar _ _ i =>
          dsimp only
          by_cases h3 : Nat.blt i d = true
          · rw [ite_eq_left h3]
          · rw [ite_eq_right h3]
        | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ => rfl
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
          dsimp only
          cases rest with
          | nil => rfl
          | cons hd tl =>
            dsimp only
            by_cases h3 : Ix.Kernel.CheckCache.hListLongerThan 16 (hd :: tl) = true
            · rw [ite_eq_left h3]
            · rw [ite_eq_right h3]

theorem _root_.Ix.ConIx.NbEWorkerState.instArrRevRangeS_letsEq (st : NbEWorkerState) (e : HExpr .anon)
    (argsRev : Array (HExpr .anon)) (base count d : Nat) :
    (st.instArrRevRangeS e argsRev base count d).st.lets = st.lets := by
  unfold NbEWorkerState.instArrRevRangeS
  by_cases h1 : (Nat.beq count 0 || Nat.ble (HExpr.bvarBound e) d) = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : Nat.beq count 1 = true
    · rw [ite_eq_left h2]; exact st.inst1S_letsEq e _ d
    · rw [ite_eq_right h2]
      by_cases h3 : Ix.Kernel.hIsSmallMeta e.metaW = true
      · rw [ite_eq_left h3]
      · rw [ite_eq_right h3]
        cases e with
        | bvar _ _ i =>
          dsimp only
          by_cases h4 : Nat.blt i d = true
          · rw [ite_eq_left h4]
          · rw [ite_eq_right h4]
            by_cases h5 : Nat.blt (i - d) count = true
            · rw [ite_eq_left h5]
            · rw [ite_eq_right h5]
        | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ => rfl

theorem _root_.Ix.ConIx.NbEWorkerState.abstract1S_letsEq (st : NbEWorkerState) (e : HExpr .anon) (d k : Nat) :
    (st.abstract1S e d k).st.lets = st.lets := by
  unfold NbEWorkerState.abstract1S
  have h0 : (if hHasNoLetFVar e = true then (⟨e, st⟩ : NbESubstRes) else st.expandLetsS e).st.lets = st.lets := by
    by_cases h : hHasNoLetFVar e = true
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact st.expandLetsS_letsEq e
  cases h : (if hHasNoLetFVar e = true then (⟨e, st⟩ : NbESubstRes) else st.expandLetsS e) with
  | mk e0 st0 =>
    rw [h] at h0; dsimp only at h0 ⊢
    by_cases h1 : Nat.ble (HExpr.fvarBound e0) d = true
    · rw [ite_eq_left h1]; exact h0
    · rw [ite_eq_right h1]
      by_cases h2 : Ix.Kernel.hIsSmallMeta e0.metaW = true
      · rw [ite_eq_left h2]; exact h0
      · rw [ite_eq_right h2]
        cases e0 with
        | fvar _ _ idx _ =>
          dsimp only
          by_cases h3 : Nat.beq idx d = true
          · rw [ite_eq_left h3]; exact h0
          · rw [ite_eq_right h3]; exact h0
        | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ => exact h0

theorem _root_.Ix.ConIx.NbEWorkerState.abstractRangeS_letsEq (st : NbEWorkerState) (e : HExpr .anon) (d k ch : Nat) :
    (st.abstractRangeS e d k ch).st.lets = st.lets := by
  unfold NbEWorkerState.abstractRangeS
  by_cases hk0 : Nat.beq k 0 = true
  · rw [ite_eq_left hk0]
  · rw [ite_eq_right hk0]
    have h0 : (if hHasNoLetFVar e = true then (⟨e, st⟩ : NbESubstRes) else st.expandLetsS e).st.lets = st.lets := by
      by_cases h : hHasNoLetFVar e = true
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact st.expandLetsS_letsEq e
    cases h : (if hHasNoLetFVar e = true then (⟨e, st⟩ : NbESubstRes) else st.expandLetsS e) with
    | mk e0 st0 =>
      rw [h] at h0; dsimp only at h0 ⊢
      by_cases h1 : Nat.ble (HExpr.fvarBound e0) d = true
      · rw [ite_eq_left h1]; exact h0
      · rw [ite_eq_right h1]
        by_cases hk1 : Nat.beq k 1 = true
        · rw [ite_eq_left hk1]; exact (st0.abstract1S_letsEq e0 d ch).trans h0
        · rw [ite_eq_right hk1]
          by_cases h2 : Ix.Kernel.hIsSmallMeta e0.metaW = true
          · rw [ite_eq_left h2]; exact h0
          · rw [ite_eq_right h2]
            cases e0 with
            | fvar _ _ idx _ =>
              dsimp only
              by_cases h3 : (Nat.ble d idx && Nat.blt idx (d + k)) = true
              · rw [ite_eq_left h3]; exact h0
              · rw [ite_eq_right h3]; exact h0
            | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _
            | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ => exact h0

theorem _root_.Ix.ConIx.NbEWorkerState.instLevelParamsS_letsEq (st : NbEWorkerState) (ks : List LevelParam)
    (us : List Level) (e : HExpr .anon) :
    (st.instLevelParamsS ks us e).st.lets = st.lets := by
  unfold NbEWorkerState.instLevelParamsS
  cases ks with
  | nil => rfl
  | cons _ _ =>
    dsimp only
    by_cases h1 : Nat.beq (HExpr.maxLP e) 0 = true
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : Ix.Kernel.hIsSmallMeta e.metaW = true
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        cases e <;> rfl

theorem _root_.Ix.ConIx.NbEWorkerState.wscopedS_letsEq (st : NbEWorkerState) (d : Nat) (e : HExpr .anon) :
    (st.wscopedS d e).st.lets = st.lets := by
  unfold NbEWorkerState.wscopedS
  by_cases h1 : Nat.beq (HExpr.fvarBound e) 0 = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : hHasNoLetFVar e = true
    · rw [ite_eq_left h2]
      by_cases h3 : (!Nat.ble (HExpr.fvarBound e) d) = true
      · rw [ite_eq_left h3]
      · rw [ite_eq_right h3]
    · rw [ite_eq_right h2]

theorem _root_.Ix.ConIx.NbEWorkerState.exprListWscopedS_letsEq (st : NbEWorkerState) (d : Nat) (es : List (HExpr .anon)) :
    (st.exprListWscopedS d es).st.lets = st.lets := by
  unfold NbEWorkerState.exprListWscopedS
  by_cases h1 : Ix.Kernel.hExprListAllFvarClosed es = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
    dsimp only
    by_cases h2 : Nat.beq lts.count.toNat 0 = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]

theorem _root_.Ix.ConIx.NbEWorkerState.exprListFvarLeavesSubS_letsEq (st : NbEWorkerState)
    (target : HExpr .anon) (es : List (HExpr .anon)) :
    (st.exprListFvarLeavesSubS target es).st.lets = st.lets := by
  unfold NbEWorkerState.exprListFvarLeavesSubS
  by_cases h1 : Ix.Kernel.hExprListAllFvarClosed es = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : Nat.beq (HExpr.fvarBound target) 0 = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      have h0 : (if hHasNoLetFVar target = true then (⟨target, st⟩ : NbESubstRes) else st.expandLetsS target).st.lets = st.lets := by
        by_cases h : hHasNoLetFVar target = true
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact st.expandLetsS_letsEq target
      cases h : (if hHasNoLetFVar target = true then (⟨target, st⟩ : NbESubstRes) else st.expandLetsS target) with
      | mk t0 st0 =>
        rw [h] at h0; dsimp only at h0 ⊢
        have h3 : (if Nat.beq st0.lets.count.toNat 0 = true then (es, st0) else st0.expandLetsListS es).2.lets = st0.lets := by
          by_cases hc : Nat.beq st0.lets.count.toNat 0 = true
          · rw [ite_eq_left hc]
          · rw [ite_eq_right hc]; exact st0.expandLetsListS_letsEq es
        cases h4 : (if Nat.beq st0.lets.count.toNat 0 = true then (es, st0) else st0.expandLetsListS es) with
        | mk es0 st1 =>
          rw [h4] at h3; dsimp only at h3 ⊢
          rcases st1 with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
          dsimp only [NbEBoolMemoRes.st]
          exact h3.trans h0

theorem _root_.Ix.ConIx.NbEWorkerState.getOrComputeNpMask_letsEq (st : NbEWorkerState) (ctx : FinalHEnv .anon)
    (slot : UInt32) (ty : HExpr .anon) :
    (st.getOrComputeNpMask ctx slot ty).1.lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setWhnf_letsEq (st : NbEWorkerState) (k v : HExpr .anon) (d : Nat) :
    (st.setWhnf k v d).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setWhnfCore_letsEq (st : NbEWorkerState) (k v : HExpr .anon) (d : Nat) :
    (st.setWhnfCore k v d).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setWhnfCoreCheap_letsEq (st : NbEWorkerState) (k v : HExpr .anon) (d : Nat) :
    (st.setWhnfCoreCheap k v d).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setInfer_letsEq (st : NbEWorkerState) (k v : HExpr .anon) (d : Nat) :
    (st.setInfer k v d).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setInferIO_letsEq (st : NbEWorkerState) (k v : HExpr .anon) (d : Nat) :
    (st.setInferIO k v d).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setDefEqPos_letsEq (st : NbEWorkerState) (a b : HExpr .anon) (d : Nat) :
    (st.setDefEqPos a b d).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setDefEqFail_letsEq (st : NbEWorkerState) (a b : HExpr .anon) :
    (st.setDefEqFail a b).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setLvlEquiv_letsEq (st : NbEWorkerState) (u v : Level) (res : Bool) :
    (st.setLvlEquiv u v res).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setConstTy_letsEq (st : NbEWorkerState) (slot : UInt32) (us : List Level) (ty : HExpr .anon) :
    (st.setConstTy slot us ty).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.setConstVal_letsEq (st : NbEWorkerState) (slot : UInt32) (us : List Level) (v : HExpr .anon) :
    (st.setConstVal slot us v).lets = st.lets := by
  rcases st; rfl

theorem _root_.Ix.ConIx.NbEWorkerState.storeWhnfChain_letsEq (st : NbEWorkerState) (pend : List (HExpr .anon))
    (v : HExpr .anon) (d : Nat) : (st.storeWhnfChain pend v d).lets = st.lets := by
  rcases st; rfl

/-! ### `fvarBoundDeep` Preservation Lemmas -/

theorem fvarBoundDeep_mkAppN_le {md : Mode} {d : Nat} :
    ∀ {f : Expr md} {args : List (Expr md)},
      fvarBoundDeep f ≤ d → (∀ a ∈ args, fvarBoundDeep a ≤ d) →
      fvarBoundDeep (Expr.mkAppN f args) ≤ d
  | _, [], hf, _ => hf
  | f, a :: rest, hf, hargs =>
    fvarBoundDeep_mkAppN_le (f := .app f a) (args := rest)
      (Nat.max_le.mpr ⟨hf, hargs a (List.mem_cons_self ..)⟩)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem fvarBoundDeep_getAppFn_le {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, fvarBoundDeep e ≤ d → fvarBoundDeep e.getAppFn ≤ d
  | .app f _, h => fvarBoundDeep_getAppFn_le (e := f) (Nat.le_trans (Nat.le_max_left _ _) h)
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h
  | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

theorem fvarBoundDeep_getAppArgs_le {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, fvarBoundDeep e ≤ d → ∀ a ∈ e.getAppArgs, fvarBoundDeep a ≤ d := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hm | rfl
    · exact ihf (Nat.le_trans (Nat.le_max_left _ _) h) x hm
    · exact Nat.le_trans (Nat.le_max_right _ _) h
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    intro _ _ hx; exact nomatch hx

theorem fvarBoundDeep_instantiate1_le {md : Mode} {d : Nat} {v : Expr md}
    (hv : fvarBoundDeep v ≤ d) :
    ∀ {e : Expr md} (k : Nat), fvarBoundDeep e ≤ d → fvarBoundDeep (e.instantiate1 v k) ≤ d := by
  intro e
  induction e with
  | bvar i =>
    intro k _
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> exact Nat.zero_le _
  | fvar idx ty _ =>
    intro k h
    exact h
  | sort _ | const _ _ | lit _ => intro _ _; exact Nat.zero_le _
  | app f a ihf iha =>
    intro k h
    exact Nat.max_le.mpr ⟨ihf k (Nat.le_trans (Nat.le_max_left _ _) h),
      iha k (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | lam ty b _ iht ihb =>
    intro k h
    exact Nat.max_le.mpr ⟨iht k (Nat.le_trans (Nat.le_max_left _ _) h),
      ihb (k + 1) (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | forallE ty b _ iht ihb =>
    intro k h
    exact Nat.max_le.mpr ⟨iht k (Nat.le_trans (Nat.le_max_left _ _) h),
      ihb (k + 1) (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  | letE ty val b _ iht ihv ihb =>
    intro k h
    dsimp only [Expr.instantiate1, fvarBoundDeep] at h ⊢
    have h1 := Nat.max_le.mp h
    have h2 := Nat.max_le.mp h1.1
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨iht k h2.1, ihv k h2.2⟩, ihb (k + 1) h1.2⟩
  | proj _ _ sub ihs => intro k h; exact ihs k h

theorem fvarBoundDeep_instantiateList_le {md : Mode} {d : Nat} :
    ∀ {e : Expr md} {vs : List (Expr md)} (k : Nat),
      fvarBoundDeep e ≤ d → (∀ v ∈ vs, fvarBoundDeep v ≤ d) →
      fvarBoundDeep (e.instantiateList vs k) ≤ d := by
  intro e vs
  induction vs generalizing e with
  | nil => intro k he _; rw [Expr.instantiateList_nil]; exact he
  | cons v rest ih =>
    intro k he hvs
    rw [Ix.Kernel.Expr.instantiateList_cons]
    exact fvarBoundDeep_instantiate1_le (hvs v (List.mem_cons_self ..)) k
      (ih (k + 1) he (fun x hx => hvs x (List.mem_cons_of_mem _ hx)))

theorem fvarBoundDeep_le_of_wscopedB {md : Mode} :
    ∀ {e : Expr md} {d : Nat}, e.wscopedB d = true → fvarBoundDeep e ≤ d := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; exact Nat.zero_le _
  | fvar i _ ihty =>
    intro d h
    simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq] at h
    have hty := ihty h.2
    dsimp only [fvarBoundDeep]; omega
  | app _ _ ihf iha =>
    intro d h; simp only [Expr.wscopedB, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb =>
    intro d h; simp only [Expr.wscopedB, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨iht h.1, ihb h.2⟩
  | forallE _ _ _ iht ihb =>
    intro d h; simp only [Expr.wscopedB, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro d h; simp only [Expr.wscopedB, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ _ ihe => intro d h; simp only [Expr.wscopedB] at h; exact ihe h

theorem wscopedB_of_fvarBoundDeep_le {md : Mode} {d₁ d₂ : Nat} :
    ∀ {e : Expr md}, e.wscopedB d₁ = true → fvarBoundDeep e ≤ d₂ → e.wscopedB d₂ = true := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; simp only [Expr.wscopedB]
  | fvar idx ty _ =>
    intro hw hf
    simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
    dsimp only [fvarBoundDeep] at hf
    exact ⟨by omega, hw.2⟩
  | app f a ihf iha =>
    intro hw hf; simp only [Expr.wscopedB, Bool.and_eq_true] at hw ⊢
    dsimp only [fvarBoundDeep] at hf
    exact ⟨ihf hw.1 (Nat.le_trans (Nat.le_max_left _ _) hf),
           iha hw.2 (Nat.le_trans (Nat.le_max_right _ _) hf)⟩
  | lam ty b _ iht ihb =>
    intro hw hf; simp only [Expr.wscopedB, Bool.and_eq_true] at hw ⊢
    dsimp only [fvarBoundDeep] at hf
    exact ⟨iht hw.1 (Nat.le_trans (Nat.le_max_left _ _) hf),
           ihb hw.2 (Nat.le_trans (Nat.le_max_right _ _) hf)⟩
  | forallE ty b _ iht ihb =>
    intro hw hf; simp only [Expr.wscopedB, Bool.and_eq_true] at hw ⊢
    dsimp only [fvarBoundDeep] at hf
    exact ⟨iht hw.1 (Nat.le_trans (Nat.le_max_left _ _) hf),
           ihb hw.2 (Nat.le_trans (Nat.le_max_right _ _) hf)⟩
  | letE ty v b _ iht ihv ihb =>
    intro hw hf; simp only [Expr.wscopedB, Bool.and_eq_true] at hw ⊢
    dsimp only [fvarBoundDeep] at hf
    have h1 := Nat.max_le.mp hf; have h2 := Nat.max_le.mp h1.1
    exact ⟨⟨iht hw.1.1 h2.1, ihv hw.1.2 h2.2⟩, ihb hw.2 h1.2⟩
  | proj _ _ sub ihs => intro hw hf; simp only [Expr.wscopedB] at hw ⊢; exact ihs hw hf

theorem wscopedB_mkAppN {md : Mode} {d : Nat} :
    ∀ {f : Expr md} {args : List (Expr md)},
      f.wscopedB d = true → (∀ a ∈ args, a.wscopedB d = true) →
      (Expr.mkAppN f args).wscopedB d = true
  | _, [], hf, _ => hf
  | f, a :: rest, hf, hargs =>
    wscopedB_mkAppN (f := .app f a) (args := rest)
      (by simp [Expr.wscopedB, hf, hargs a (List.mem_cons_self ..)])
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem wscopedB_mkAppN_inv {md : Mode} {d : Nat} :
    ∀ {f : Expr md} {args : List (Expr md)},
      (Expr.mkAppN f args).wscopedB d = true →
      f.wscopedB d = true ∧ ∀ a ∈ args, a.wscopedB d = true
  | _, [], h => ⟨h, fun _ hm => nomatch hm⟩
  | f, a :: rest, h => by
    obtain ⟨hfa, hrest⟩ := wscopedB_mkAppN_inv (f := .app f a) (args := rest) h
    simp only [Expr.wscopedB, Bool.and_eq_true] at hfa
    exact ⟨hfa.1, fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hfa.2; exact hrest x hm⟩

theorem wscopedB_getAppFn {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, e.wscopedB d = true → e.getAppFn.wscopedB d = true := by
  intro e
  induction e with
  | app f _ ihf _ =>
    intro h; simp only [Expr.wscopedB, Bool.and_eq_true] at h; exact ihf h.1
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    intro h; exact h

theorem wscopedB_getAppArgs {md : Mode} {d : Nat} :
    ∀ {e : Expr md}, e.wscopedB d = true → ∀ a ∈ e.getAppArgs, a.wscopedB d = true := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h x hx
    simp only [Expr.wscopedB, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hm | rfl
    · exact ihf h.1 x hm
    · exact h.2
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    intro _ _ hx; exact nomatch hx

theorem wscopedB_instantiate1 {md : Mode} {d : Nat} {v : Expr md}
    (hv : v.wscopedB d = true) :
    ∀ {e : Expr md} (k : Nat), e.wscopedB d = true → (e.instantiate1 v k).wscopedB d = true := by
  intro e
  induction e with
  | bvar i =>
    intro k _; unfold Expr.instantiate1
    split
    · exact hv
    · split <;> simp only [Expr.wscopedB]
  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ h; exact h
  | app _ _ ihf iha =>
    intro k h; simp only [Expr.instantiate1, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam _ _ _ iht ihb =>
    intro k h; simp only [Expr.instantiate1, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE _ _ _ iht ihb =>
    intro k h; simp only [Expr.instantiate1, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro k h; simp only [Expr.instantiate1, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj _ _ _ ihs => intro k h; simp only [Expr.instantiate1, Expr.wscopedB] at h ⊢; exact ihs k h

theorem wscopedB_instantiateList {md : Mode} {d : Nat} :
    ∀ {e : Expr md} {vs : List (Expr md)} (k : Nat),
      e.wscopedB d = true → (∀ v ∈ vs, v.wscopedB d = true) →
      (e.instantiateList vs k).wscopedB d = true := by
  intro e vs
  induction vs generalizing e with
  | nil => intro k he _; rw [Expr.instantiateList_nil]; exact he
  | cons v rest ih =>
    intro k he hvs
    rw [Ix.Kernel.Expr.instantiateList_cons]
    exact wscopedB_instantiate1 (hvs v (List.mem_cons_self ..)) k
      (ih (k + 1) he (fun x hx => hvs x (List.mem_cons_of_mem _ hx)))

theorem wscopedB_abstract1 {md : Mode} {d : Nat} :
    ∀ {e : Expr md} (k : Nat), e.wscopedB (d + 1) = true →
      (e.abstract1 d k).wscopedB d = true := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; simp only [Expr.abstract1, Expr.wscopedB]
  | fvar idx ty _ =>
    intro k h
    simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold Expr.abstract1
    split
    · simp only [Expr.wscopedB]
    · rename_i hne
      simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, h.2⟩
  | app _ _ ihf iha =>
    intro k h; simp only [Expr.abstract1, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam _ _ _ iht ihb =>
    intro k h; simp only [Expr.abstract1, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE _ _ _ iht ihb =>
    intro k h; simp only [Expr.abstract1, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro k h; simp only [Expr.abstract1, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj _ _ _ ihs => intro k h; simp only [Expr.abstract1, Expr.wscopedB] at h ⊢; exact ihs k h

theorem wscopedB_abstractRange {md : Mode} {d n : Nat} :
    ∀ {e : Expr md} (c : Nat), e.wscopedB (d + n) = true →
      (e.abstractRange d n c).wscopedB d = true := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; simp only [Expr.abstractRange, Expr.wscopedB]
  | fvar idx ty _ =>
    intro c h
    simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold Expr.abstractRange
    split
    · simp only [Expr.wscopedB]
    · rename_i hnot
      simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, h.2⟩
  | app _ _ ihf iha =>
    intro c h; simp only [Expr.abstractRange, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨ihf c h.1, iha c h.2⟩
  | lam _ _ _ iht ihb =>
    intro c h; simp only [Expr.abstractRange, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨iht c h.1, ihb (c + 1) h.2⟩
  | forallE _ _ _ iht ihb =>
    intro c h; simp only [Expr.abstractRange, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨iht c h.1, ihb (c + 1) h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro c h; simp only [Expr.abstractRange, Expr.wscopedB, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht c h.1.1, ihv c h.1.2⟩, ihb (c + 1) h.2⟩
  | proj _ _ _ ihs => intro c h; simp only [Expr.abstractRange, Expr.wscopedB] at h ⊢; exact ihs c h

theorem wscopedB_instLevelParams {md : Mode} (ks : List LevelParam) (us : List Level) (d : Nat) :
    ∀ (e : Expr md), (e.instantiateLevelParams ks us).wscopedB d = e.wscopedB d
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by simp only [Expr.instantiateLevelParams, Expr.wscopedB]
  | .fvar idx ty => by
    simp [Expr.instantiateLevelParams, Expr.wscopedB, wscopedB_instLevelParams ks us idx ty]
  | .app f a | .lam f a _ | .forallE f a _ => by
    simp [Expr.instantiateLevelParams, Expr.wscopedB,
          wscopedB_instLevelParams ks us d f, wscopedB_instLevelParams ks us d a]
  | .letE ty v b _ => by
    simp [Expr.instantiateLevelParams, Expr.wscopedB,
          wscopedB_instLevelParams ks us d ty, wscopedB_instLevelParams ks us d v,
          wscopedB_instLevelParams ks us d b]
  | .proj _ _ sub => by
    simp only [Expr.instantiateLevelParams, Expr.wscopedB]
    exact wscopedB_instLevelParams ks us d sub

theorem NbELetStore.checkLetFVar_wscopedB {env : Env .anon} {lps : List LevelParam}
    {lets : NbELetStore} (hinv : NbELetInv env lps lets)
    {idx depth : Nat} {ty : HExpr .anon}
    (hchk : lets.checkLetFVar idx depth ty = true) :
    (expandLets lets ty.toExpr).wscopedB depth = true := by
  unfold NbELetStore.checkLetFVar at hchk
  by_cases hlt : Nat.blt idx nbeLetFVarBase = true
  · rw [ite_eq_left hlt] at hchk; exact nomatch hchk
  · rw [ite_eq_right hlt] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨hkc, _⟩, _⟩, hdle⟩, htyEq⟩ := hchk
    have hkc' : idx - nbeLetFVarBase < lets.count.toNat := nat_lt_of_blt_eq_true hkc
    have hdle' : lets.getDepth (idx - nbeLetFVarBase) ≤ depth := Nat.le_of_ble_eq_true hdle
    have htyTo : ty.toExpr = (lets.tys.getD (idx - nbeLetFVarBase) HExpr.dummy).toExpr :=
      hexprEqFO_toExpr htyEq
    rw [htyTo]
    exact wscopedB_mono hdle' (hinv.sem _ hkc').2.2.2.2.1

theorem fvarBoundDeep_instLevelParams {md : Mode} (ks : List LevelParam) (us : List Level) :
    ∀ (e : Expr md), fvarBoundDeep (e.instantiateLevelParams ks us) = fvarBoundDeep e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => by simp [Expr.instantiateLevelParams, fvarBoundDeep, fvarBoundDeep_instLevelParams ks us ty]
  | .app f a | .lam f a _ | .forallE f a _ => by
    simp [Expr.instantiateLevelParams, fvarBoundDeep,
          fvarBoundDeep_instLevelParams ks us f, fvarBoundDeep_instLevelParams ks us a]
  | .letE ty v b _ => by
    simp [Expr.instantiateLevelParams, fvarBoundDeep,
          fvarBoundDeep_instLevelParams ks us ty, fvarBoundDeep_instLevelParams ks us v,
          fvarBoundDeep_instLevelParams ks us b]
  | .proj _ _ sub => by
    simp [Expr.instantiateLevelParams, fvarBoundDeep, fvarBoundDeep_instLevelParams ks us sub]

theorem fvarBoundDeep_of_hasFvar_false {md : Mode} :
    ∀ (e : Expr md), e.hasFvar = false → fvarBoundDeep e = 0
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h => nomatch h
  | .app f a, h | .lam f a _, h | .forallE f a _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [fvarBoundDeep, fvarBoundDeep_of_hasFvar_false f h.1, fvarBoundDeep_of_hasFvar_false a h.2]
  | .letE ty v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [fvarBoundDeep, fvarBoundDeep_of_hasFvar_false ty h.1.1,
          fvarBoundDeep_of_hasFvar_false v h.1.2, fvarBoundDeep_of_hasFvar_false b h.2]
  | .proj _ _ sub, h => fvarBoundDeep_of_hasFvar_false sub h

/-! ## Section 2: `expandLets` Extras & `nbeExpH` Homomorphic Lifting -/

/-- Pure `HExpr`-level lazy-`let` expansion: always `Wf`, with `.toExpr = expandLets lts e.toExpr`! -/
def nbeExpH (lts : NbELetStore) (e : HExpr .anon) : HExpr .anon :=
  HExpr.ofExpr (expandLets lts e.toExpr)

theorem nbeExpH_wf (lts : NbELetStore) (e : HExpr .anon) : (nbeExpH lts e).Wf :=
  HExpr.Wf.ofExpr _

@[simp] theorem nbeExpH_toExpr (lts : NbELetStore) (e : HExpr .anon) :
    (nbeExpH lts e).toExpr = expandLets lts e.toExpr :=
  HExpr.toExpr_ofExpr _

theorem nbeExpH_of_noLet (lts : NbELetStore) {e : HExpr .anon}
    (he : e.Wf) (hno : hHasNoLetFVar e = true) :
    nbeExpH lts e = e := by
  unfold nbeExpH
  rw [expandLets_of_hHasNoLetFVar lts he hno]
  exact he.eq_ofExpr_toExpr.symm

theorem expandLets_fvar_of_getVal_some {lts : NbELetStore} (hwf : lts.Wf)
    {idx : Nat} {ty : Expr .anon} {v : HExpr .anon}
    (hg : lts.getVal? idx = some v) :
    expandLets lts (.fvar idx ty) = expandLets lts v.toExpr :=
  expandLets_letFVar hwf hg

theorem expandLets_fvar_of_getVal_none (lts : NbELetStore) {idx : Nat} {ty : Expr .anon}
    (hg : lts.getVal? idx = none) :
    expandLets lts (.fvar idx ty) = .fvar idx (expandLets lts ty) :=
  expandLets_fvar_none lts hg

theorem expandLets_getVal_none_of_lt_base (lts : NbELetStore) {idx : Nat}
    (hlt : idx < nbeLetFVarBase) : lts.getVal? idx = none := by
  unfold NbELetStore.getVal?
  rw [ite_eq_left (nbe_nat_blt_eq_true hlt)]

theorem expandLets_lt_base_of_getVal_none {lts : NbELetStore} (hwf : lts.Wf)
    {idx : Nat} {ty : Expr .anon}
    (hbel : (Expr.fvar idx ty).letsBelow lts.count.toNat)
    (hg : lts.getVal? idx = none) : idx < nbeLetFVarBase := by
  cases Nat.lt_or_ge idx nbeLetFVarBase with
  | inl hlt => exact hlt
  | inr hge =>
    have hklt : idx - nbeLetFVarBase < lts.count.toNat := hbel.1 hge
    have hsome : lts.getVal? idx = some (lts.vals.getD (idx - nbeLetFVarBase) HExpr.dummy) :=
      (NbELetStore.getVal?_eq_some_iff hwf).mpr ⟨hge, hklt, rfl⟩
    rw [hg] at hsome; exact nomatch hsome

theorem expandLets_bvarBound_le {env : Env .anon} {lps : List LevelParam} {lts : NbELetStore}
    (hinv : NbELetInv env lps lts) :
    ∀ (e : Expr .anon), e.letsBelow lts.count.toNat →
      (expandLets lts e).bvarBound ≤ e.bvarBound := by
  intro e hbel
  induction e with
  | bvar _ => rw [expandLets_bvar]; exact Nat.le_refl _
  | sort _ | const _ _ | lit _ =>
    simp [expandLets, expandLetsFuel, expandLetsStep, Expr.bvarBound]
  | fvar idx ty _ =>
    cases hg : lts.getVal? idx with
    | some v =>
      rw [expandLets_letFVar hinv.wf hg]
      obtain ⟨_, hklt, hvEq⟩ := (NbELetStore.getVal?_eq_some_iff hinv.wf).mp hg
      rw [← hvEq, (hinv.sem _ hklt).1]; exact Nat.zero_le _
    | none =>
      rw [expandLets_fvar_none lts hg]; exact Nat.le_refl _
  | app f a ihf iha =>
    rw [expandLets_app]; dsimp only [Expr.bvarBound]
    have h1 := ihf hbel.1; have h2 := iha hbel.2
    exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩
  | lam ty b _ iht ihb =>
    rw [expandLets_lam]; dsimp only [Expr.bvarBound]
    have h1 := iht hbel.1; have h2 := ihb hbel.2
    exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
      Nat.le_trans (Nat.sub_le_sub_right h2 1) (Nat.le_max_right _ _)⟩
  | forallE ty b _ iht ihb =>
    rw [expandLets_forallE]; dsimp only [Expr.bvarBound]
    have h1 := iht hbel.1; have h2 := ihb hbel.2
    exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _),
      Nat.le_trans (Nat.sub_le_sub_right h2 1) (Nat.le_max_right _ _)⟩
  | letE ty v b _ iht ihv ihb =>
    rw [expandLets_letE]; dsimp only [Expr.bvarBound]
    have h1 := iht hbel.1; have h2 := ihv hbel.2.1; have h3 := ihb hbel.2.2
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨
        Nat.le_trans h1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
        Nat.le_trans h2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))⟩,
      Nat.le_trans (Nat.sub_le_sub_right h3 1) (Nat.le_max_right _ _)⟩
  | proj _ _ sub ihs =>
    rw [expandLets_proj]; exact ihs hbel

theorem expandLets_bvarBound_zero {env : Env .anon} {lps : List LevelParam} {lts : NbELetStore}
    (hinv : NbELetInv env lps lts) {e : Expr .anon}
    (hbel : e.letsBelow lts.count.toNat) (hbb : e.bvarBound = 0) :
    (expandLets lts e).bvarBound = 0 :=
  Nat.eq_zero_of_le_zero (hbb ▸ expandLets_bvarBound_le hinv e hbel)

theorem hGetAppFn_toExpr : ∀ (e : HExpr .anon), (hGetAppFn e).toExpr = e.toExpr.getAppFn
  | .app _ _ f _ => hGetAppFn_toExpr f
  | .bvar _ _ _ | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _
  | .lam _ _ _ _ _ | .forallE _ _ _ _ _ | .letE _ _ _ _ _ _ | .lit _ _ _ | .proj _ _ _ _ _ => rfl

theorem hGetAppFn_wf : ∀ {e : HExpr .anon}, e.Wf → (hGetAppFn e).Wf
  | .app _ _ f _, he => hGetAppFn_wf (e := f) he.inv_app.1
  | .bvar _ _ _, he | .fvar _ _ _ _, he | .sort _ _ _, he | .const _ _ _ _, he
  | .lam _ _ _ _ _, he | .forallE _ _ _ _ _, he | .letE _ _ _ _ _ _, he
  | .lit _ _ _, he | .proj _ _ _ _ _, he => he

theorem hGetAppFn_letsBelow : ∀ {e : HExpr .anon} {n : Nat},
    e.toExpr.letsBelow n → (hGetAppFn e).toExpr.letsBelow n
  | .app _ _ f _, _, h => hGetAppFn_letsBelow (e := f) h.1
  | .bvar _ _ _, _, h | .fvar _ _ _ _, _, h | .sort _ _ _, _, h | .const _ _ _ _, _, h
  | .lam _ _ _ _ _, _, h | .forallE _ _ _ _ _, _, h | .letE _ _ _ _ _ _, _, h
  | .lit _ _ _, _, h | .proj _ _ _ _ _, _, h => h

theorem hCollectAppSpineAcc_letsBelow :
    ∀ {e : HExpr .anon} {acc : List (HExpr .anon)} {n : Nat},
      e.toExpr.letsBelow n → (∀ a ∈ acc, a.toExpr.letsBelow n) →
      let sp := hCollectAppSpineAcc e acc
      sp.fn.toExpr.letsBelow n ∧ ∀ a ∈ sp.args, a.toExpr.letsBelow n
  | .app _ _ f a, acc, n, he, hacc => by
    dsimp only [HExpr.toExpr, Expr.letsBelow] at he
    exact hCollectAppSpineAcc_letsBelow (e := f) (acc := a :: acc) he.1 (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm; exact he.2; exact hacc x hm)
  | .bvar _ _ _, _, _, he, hacc | .fvar _ _ _ _, _, _, he, hacc | .sort _ _ _, _, _, he, hacc
  | .const _ _ _ _, _, _, he, hacc | .lam _ _ _ _ _, _, _, he, hacc | .forallE _ _ _ _ _, _, _, he, hacc
  | .letE _ _ _ _ _ _, _, _, he, hacc | .lit _ _ _, _, _, he, hacc | .proj _ _ _ _ _, _, _, he, hacc =>
    ⟨he, hacc⟩

theorem hCollectAppSpineRev_letsBelow :
    ∀ {e : HExpr .anon} {n : Nat}, e.toExpr.letsBelow n →
      let sp := hCollectAppSpineRev e
      sp.fn.toExpr.letsBelow n ∧ ∀ a ∈ sp.argsRev, a.toExpr.letsBelow n
  | .app _ _ f a, n, he => by
    dsimp only [HExpr.toExpr, Expr.letsBelow] at he
    obtain ⟨hf, ha⟩ := hCollectAppSpineRev_letsBelow (e := f) he.1
    refine ⟨hf, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hm; exact he.2; exact ha x hm
  | .bvar _ _ _, _, he | .fvar _ _ _ _, _, he | .sort _ _ _, _, he | .const _ _ _ _, _, he
  | .lam _ _ _ _ _, _, he | .forallE _ _ _ _ _, _, he | .letE _ _ _ _ _ _, _, he
  | .lit _ _ _, _, he | .proj _ _ _ _ _, _, he => ⟨he, fun _ h => nomatch h⟩

theorem hCollectAppSpineArr_letsBelow {e : HExpr .anon} {n : Nat}
    (he : e.Wf) (hbel : e.toExpr.letsBelow n) :
    let sp := hCollectAppSpineArr e
    sp.fn.toExpr.letsBelow n ∧ ∀ a ∈ sp.argsRev.toList, a.toExpr.letsBelow n := by
  have hsp := hCollectAppSpineArr_spec he
  have hrev := hCollectAppSpineRev_spec he
  have hbelRev := hCollectAppSpineRev_letsBelow hbel
  have hfnEq : (hCollectAppSpineArr e).fn.toExpr = (hCollectAppSpineRev e).fn.toExpr :=
    hsp.2.2.1.trans hrev.2.2.1.symm
  have hargsEq : (hCollectAppSpineArr e).argsRev.toList.map HExpr.toExpr =
      (hCollectAppSpineRev e).argsRev.map HExpr.toExpr :=
    hsp.2.2.2.trans hrev.2.2.2.symm
  refine ⟨hfnEq ▸ hbelRev.1, fun a ha => ?_⟩
  have hmem : a.toExpr ∈ (hCollectAppSpineRev e).argsRev.map HExpr.toExpr := by
    rw [← hargsEq]; exact List.mem_map_of_mem ha
  obtain ⟨b, hbMem, hbEq⟩ := List.mem_map.mp hmem
  exact hbEq ▸ hbelRev.2 b hbMem

theorem hCollectAppSpineAcc_exprOk {env : Env .anon} {lts : NbELetStore}
    {e : HExpr .anon} {acc : List (HExpr .anon)}
    (he : NbEExprOk env lts e) (hacc : ∀ a ∈ acc, NbEExprOk env lts a) :
    let sp := hCollectAppSpineAcc e acc
    NbEExprOk env lts sp.fn ∧ ∀ a ∈ sp.args, NbEExprOk env lts a := by
  induction e generalizing acc with
  | app _ _ f a ihf _ =>
    obtain ⟨hf, ha⟩ := he.inv_app
    exact ihf hf (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm; exact ha; exact hacc x hm)
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
  | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact ⟨he, hacc⟩

theorem hCollectAppSpineRev_exprOk {env : Env .anon} {lts : NbELetStore}
    {e : HExpr .anon} (he : NbEExprOk env lts e) :
    let sp := hCollectAppSpineRev e
    NbEExprOk env lts sp.fn ∧ ∀ a ∈ sp.argsRev, NbEExprOk env lts a := by
  induction e with
  | app _ _ f a ihf _ =>
    obtain ⟨hf, ha⟩ := he.inv_app
    obtain ⟨h1, h2⟩ := ihf hf
    exact ⟨h1, fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ha; exact h2 x hm⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
  | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact ⟨he, fun _ h => nomatch h⟩

theorem hCollectAppSpineArr_exprOk {env : Env .anon} {lts : NbELetStore}
    {e : HExpr .anon} (he : NbEExprOk env lts e) :
    let sp := hCollectAppSpineArr e
    NbEExprOk env lts sp.fn ∧ ∀ a ∈ sp.argsRev.toList, NbEExprOk env lts a := by
  have hsp := hCollectAppSpineArr_spec he.1
  have hrev := hCollectAppSpineRev_spec he.1
  have hokRev := hCollectAppSpineRev_exprOk he
  have hfnEq : (hCollectAppSpineArr e).fn.toExpr = (hCollectAppSpineRev e).fn.toExpr :=
    hsp.2.2.1.trans hrev.2.2.1.symm
  have hargsEq : (hCollectAppSpineArr e).argsRev.toList.map HExpr.toExpr =
      (hCollectAppSpineRev e).argsRev.map HExpr.toExpr :=
    hsp.2.2.2.trans hrev.2.2.2.symm
  refine ⟨⟨hsp.1, hfnEq ▸ hokRev.1.2.1, hfnEq ▸ hokRev.1.2.2⟩, fun a ha => ?_⟩
  have hmem : a.toExpr ∈ (hCollectAppSpineRev e).argsRev.map HExpr.toExpr := by
    rw [← hargsEq]; exact List.mem_map_of_mem ha
  obtain ⟨b, hbMem, hbEq⟩ := List.mem_map.mp hmem
  exact ⟨hsp.2.1 a ha, hbEq ▸ (hokRev.2 b hbMem).2.1, hbEq ▸ (hokRev.2 b hbMem).2.2⟩

theorem expandLets_mkAppN_eq (lts : NbELetStore) (f : Expr .anon) (args : List (Expr .anon)) :
    expandLets lts (Expr.mkAppN f args) = Expr.mkAppN (expandLets lts f) (args.map (expandLets lts)) :=
  expandLets_mkAppN lts f args

theorem expr_mkAppN_append {md : Mode} (f : Expr md) (xs ys : List (Expr md)) :
    Expr.mkAppN f (xs ++ ys) = Expr.mkAppN (Expr.mkAppN f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem expr_mkAppN_getApp (e : Expr .anon) :
    Expr.mkAppN e.getAppFn e.getAppArgs = e := by
  induction e with
  | app f a ihf _ =>
    simp only [Expr.getAppFn, Expr.getAppArgs, expr_mkAppN_append, ihf, Expr.mkAppN]
  | _ => rfl

theorem expandLets_eq_mkAppN_spine (lts : NbELetStore) {e : HExpr .anon} (he : e.Wf) :
    expandLets lts e.toExpr =
      Expr.mkAppN (expandLets lts (hGetAppFn e).toExpr)
        ((hCollectAppSpineAcc e []).args.map (fun a => expandLets lts a.toExpr)) := by
  have hsp := hCollectAppSpineAcc_spec (acc := []) he (fun _ h => nomatch h)
  have hargs : (hCollectAppSpineAcc e []).args.map (fun a => expandLets lts a.toExpr) =
      e.toExpr.getAppArgs.map (expandLets lts) := by
    change ((hCollectAppSpineAcc e []).args.map (expandLets lts ∘ HExpr.toExpr)) = _
    rw [← List.map_map, hsp.2.2.2, List.map_nil, List.append_nil]
  rw [hargs, hGetAppFn_toExpr, ← expandLets_mkAppN_eq, expr_mkAppN_getApp]

theorem expandLets_eq_mkAppN_spineArr (lts : NbELetStore) {e : HExpr .anon} (he : e.Wf) :
    expandLets lts e.toExpr =
      Expr.mkAppN (expandLets lts (hCollectAppSpineArr e).fn.toExpr)
        ((hCollectAppSpineArr e).argsRev.toList.reverse.map (fun a => expandLets lts a.toExpr)) := by
  have hsp := hCollectAppSpineArr_spec he
  have hargs : (hCollectAppSpineArr e).argsRev.toList.reverse.map (fun a => expandLets lts a.toExpr) =
      e.toExpr.getAppArgs.map (expandLets lts) := by
    change ((hCollectAppSpineArr e).argsRev.toList.reverse.map (expandLets lts ∘ HExpr.toExpr)) = _
    rw [← List.map_map, List.map_reverse, hsp.2.2.2, List.reverse_reverse]
  rw [hargs, hsp.2.2.1, ← expandLets_mkAppN_eq, expr_mkAppN_getApp]

theorem expandLets_eq_mkAppN_spineRev (lts : NbELetStore) {e : HExpr .anon} (he : e.Wf) :
    expandLets lts e.toExpr =
      Expr.mkAppN (expandLets lts (hCollectAppSpineRev e).fn.toExpr)
        ((hCollectAppSpineRev e).argsRev.reverse.map (fun a => expandLets lts a.toExpr)) := by
  have hsp := hCollectAppSpineRev_spec he
  have hargs : (hCollectAppSpineRev e).argsRev.reverse.map (fun a => expandLets lts a.toExpr) =
      e.toExpr.getAppArgs.map (expandLets lts) := by
    change ((hCollectAppSpineRev e).argsRev.reverse.map (expandLets lts ∘ HExpr.toExpr)) = _
    rw [← List.map_map, List.map_reverse, hsp.2.2.2, List.reverse_reverse]
  rw [hargs, hsp.2.2.1, ← expandLets_mkAppN_eq, expr_mkAppN_getApp]

/-- `nbeLetHead?` specification: both hit (`some lh`) and miss (`none`)! -/
theorem nbeLetHead?_spec {lts : NbELetStore} (hwf : lts.Wf) {e : HExpr .anon}
    (he : e.Wf) (_hbel : e.toExpr.letsBelow lts.count.toNat) :
    (∀ lh, nbeLetHead? lts e = some lh →
      lts.getVal? lh.idx = some lh.val ∧
      lh.val.Wf ∧ lh.val.toExpr.letsBelow lts.count.toNat ∧
      expandLets lts (hGetAppFn e).toExpr = expandLets lts lh.val.toExpr ∧
      expandLets lts e.toExpr =
        Expr.mkAppN (expandLets lts lh.val.toExpr)
          ((hCollectAppSpineArr e).argsRev.toList.reverse.map (fun a => expandLets lts a.toExpr))) ∧
    (nbeLetHead? lts e = none →
      ∀ idx ty, (hGetAppFn e).toExpr = .fvar idx ty → lts.getVal? idx = none) := by
  constructor
  · intro lh hlh
    unfold nbeLetHead? at hlh
    by_cases hlt : Nat.blt (HExpr.fvarBound e) nbeLetFVarBase = true
    · rw [ite_eq_left hlt] at hlh; exact nomatch hlh
    · rw [ite_eq_right hlt] at hlh
      cases hfn : hGetAppFn e with
      | fvar hh mm idx ty =>
        rw [hfn] at hlh; dsimp only at hlh
        cases hgv : lts.getVal? idx with
        | none => rw [hgv] at hlh; exact nomatch hlh
        | some v =>
          rw [hgv] at hlh; cases hlh
          obtain ⟨_, hklt, hvEq⟩ := (NbELetStore.getVal?_eq_some_iff hwf).mp hgv
          have hent := hwf.entryWf _ hklt
          have hvWf : v.Wf := hvEq ▸ hent.1
          have hvBel : v.toExpr.letsBelow lts.count.toNat :=
            (hvEq ▸ hent.2.2.2.1).mono (Nat.le_of_lt hklt)
          have hfnExp : expandLets lts (HExpr.fvar (md := .anon) hh mm idx ty).toExpr = expandLets lts v.toExpr :=
            expandLets_letFVar hwf hgv
          have hsp := hCollectAppSpineArr_spec he
          have hspFn : (hCollectAppSpineArr e).fn.toExpr = (HExpr.fvar (md := .anon) hh mm idx ty).toExpr := by
            rw [hsp.2.2.1, ← hGetAppFn_toExpr, hfn]
          refine ⟨hgv, hvWf, hvBel, hfnExp, ?_⟩
          rw [expandLets_eq_mkAppN_spineArr lts he, hspFn, hfnExp]
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
      | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
        rw [hfn] at hlh; exact nomatch hlh
  · intro hnone idx ty hfn
    unfold nbeLetHead? at hnone
    by_cases hlt : Nat.blt (HExpr.fvarBound e) nbeLetFVarBase = true
    · have hfb : fvarBoundDeep e.toExpr < nbeLetFVarBase := he.fvarBound_eq ▸ nat_lt_of_blt_eq_true hlt
      have hfnFb : fvarBoundDeep (hGetAppFn e).toExpr < nbeLetFVarBase := by
        rw [hGetAppFn_toExpr]; exact Nat.lt_of_le_of_lt (fvarBoundDeep_getAppFn_le (Nat.le_refl _)) hfb
      rw [hfn] at hfnFb
      have hidxLt : idx < nbeLetFVarBase := by dsimp only [fvarBoundDeep] at hfnFb; omega
      exact expandLets_getVal_none_of_lt_base lts hidxLt
    · rw [ite_eq_right hlt] at hnone
      cases hgf : hGetAppFn e with
      | fvar _ _ i t =>
        rw [hgf] at hnone hfn; dsimp only [HExpr.toExpr] at hfn; cases hfn
        dsimp only at hnone
        cases hgv : lts.getVal? idx with
        | none => rfl
        | some _ => rw [hgv] at hnone; exact nomatch hnone
      | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
      | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
        rw [hgf] at hfn; exact nomatch hfn

/-- `nbeExpH` β-peeling soundness: peeling `.never`-`PropWhen` lambdas reduces under `expandLets`! -/
theorem nbePeelBetaNever_red {env : Env .anon} {lps : List LevelParam} {lts : NbELetStore}
    (_hinv : NbELetInv env lps lts) {d : Nat} :
    ∀ (e : HExpr .anon) (subsRev args : List (HExpr .anon)),
      e.Wf → e.toExpr.letsBelow lts.count.toNat →
      (∀ s ∈ subsRev, s.Wf ∧ s.toExpr.letsBelow lts.count.toNat ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, a.Wf ∧ a.toExpr.letsBelow lts.count.toNat ∧ a.toExpr.bvarBound = 0) →
      let bp := hPeelBetaNever e subsRev args
      bp.expr.Wf ∧ bp.expr.toExpr.letsBelow lts.count.toNat ∧
      (∀ s ∈ bp.subsRev, s.Wf ∧ s.toExpr.letsBelow lts.count.toNat ∧ s.toExpr.bvarBound = 0) ∧
      (∀ a ∈ bp.rest, a.Wf ∧ a.toExpr.letsBelow lts.count.toNat ∧ a.toExpr.bvarBound = 0) ∧
      Red env d
        (Expr.mkAppN ((expandLets lts e.toExpr).instantiateList (subsRev.map (fun s => expandLets lts s.toExpr)) 0)
                     (args.map (fun a => expandLets lts a.toExpr)))
        (Expr.mkAppN ((expandLets lts bp.expr.toExpr).instantiateList (bp.subsRev.map (fun s => expandLets lts s.toExpr)) 0)
                     (bp.rest.map (fun a => expandLets lts a.toExpr))) := by
  intro e subsRev args
  induction args generalizing e subsRev with
  | nil =>
    intro he hbel hsubs _
    unfold hPeelBetaNever
    exact ⟨he, hbel, hsubs, (fun _ h => nomatch h), .refl⟩
  | cons arg rest ih =>
    intro he hbel hsubs hargs
    cases e with
    | lam _ _ ty body mb =>
      unfold hPeelBetaNever; dsimp only
      by_cases hnev : mb.pw.isNever = true
      · rw [ite_eq_left hnev]
        have harg := hargs arg (List.mem_cons_self ..)
        have hrest := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
        have hsubs' : ∀ s ∈ arg :: subsRev, s.Wf ∧ s.toExpr.letsBelow lts.count.toNat ∧ s.toExpr.bvarBound = 0 := by
          intro s hs; rcases List.mem_cons.mp hs with rfl | hm; exact harg; exact hsubs s hm
        dsimp only [HExpr.toExpr, Expr.letsBelow] at hbel
        have hstep : Red env d
            (.app ((expandLets lts (.lam ty.toExpr body.toExpr mb)).instantiateList
                    (subsRev.map (fun s => expandLets lts s.toExpr)) 0)
                  (expandLets lts arg.toExpr))
            ((expandLets lts body.toExpr).instantiateList
              ((arg :: subsRev).map (fun s => expandLets lts s.toExpr)) 0) := by
          rw [expandLets_lam, Expr.instantiateList.eq_def]
          have hinst : ((expandLets lts body.toExpr).instantiateList
                (subsRev.map (fun s => expandLets lts s.toExpr)) 1).instantiate1
                (expandLets lts arg.toExpr) 0 =
              (expandLets lts body.toExpr).instantiateList
                (expandLets lts arg.toExpr :: subsRev.map (fun s => expandLets lts s.toExpr)) 0 :=
            (Ix.Kernel.Expr.instantiateList_cons (subsRev.map (fun s => expandLets lts s.toExpr))
              (expandLets lts body.toExpr) (expandLets lts arg.toExpr) 0).symm
          rw [List.map_cons, ← hinst]
          exact Red.betaGate hnev
        have hlift : ∀ (f₁ f₂ : Expr .anon) (xs : List (Expr .anon)),
            Red env d f₁ f₂ → Red env d (Expr.mkAppN f₁ xs) (Expr.mkAppN f₂ xs) := by
          intro f₁ f₂ xs; induction xs generalizing f₁ f₂ with
          | nil => intro hr; exact hr
          | cons x xs ihxs => intro hr; exact ihxs _ _ (.appFn hr)
        cases rest with
        | nil =>
          dsimp only [List.map_cons, List.map_nil, Expr.mkAppN]
          exact ⟨he.inv_lam.2, hbel.2, hsubs', (fun _ h => nomatch h), hstep⟩
        | cons r0 rs =>
          dsimp only
          have hrec := ih body (arg :: subsRev) he.inv_lam.2 hbel.2 hsubs' hrest
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, Red.trans ?_ hrec.2.2.2.2⟩
          simp only [List.map_cons, Expr.mkAppN]
          exact hlift _ _ _ (.appFn hstep)
      · rw [ite_eq_right hnev]; exact ⟨he, hbel, hsubs, hargs, .refl⟩
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      unfold hPeelBetaNever; dsimp only
      exact ⟨he, hbel, hsubs, hargs, .refl⟩

/-! ## Section 3: Non-Mutual `NbERed.lean` Helper Specs -/

theorem nbeIsEquivLvl_sound {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState} {fuel : Nat} {u v : Level}
    (hinv : NbEWorkerInv ctxF envAt lps st) :
    (∀ b st', nbeIsEquivLvl fuel u v st = .ok b st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (b = true → ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v)) ∧
    (∀ st', nbeIsEquivLvl fuel u v st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  unfold nbeIsEquivLvl
  by_cases heq : levelEqFO u v = true
  · rw [ite_eq_left heq]
    have hlv : u = v := eq_of_beq (by simpa [levelEqFO_eq] using heq)
    exact ⟨fun b st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, NbERedStep.refl _, fun _ _ => hlv ▸ rfl⟩,
           fun _ h => nomatch h⟩
  · rw [ite_eq_right heq]
    dsimp only
    by_cases h2 : (st.lvlEquivC.getRaw u v == (2 : UInt8)) = true
    · rw [ite_eq_left h2]
      have hraw : st.lvlEquivC.getRaw u v = (2 : UInt8) := (beqU8_iff _ _).mp h2
      have hsem := NbELvlEquivMap.getRaw_eq2_sound hinv.lvlEquivOk hraw
      exact ⟨fun b st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, NbERedStep.refl _, fun _ => hsem⟩,
             fun _ h => nomatch h⟩
    · rw [ite_eq_right h2]
      by_cases h1 : (st.lvlEquivC.getRaw u v == (1 : UInt8)) = true
      · rw [ite_eq_left h1]
        exact ⟨fun b st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, NbERedStep.refl _, fun hf => nomatch hf⟩,
               fun _ h => nomatch h⟩
      · rw [ite_eq_right h1]
        cases hpu : Level.isEquivPure fuel u v with
        | none =>
          dsimp only
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hinv, NbERedStep.refl _⟩⟩
        | some b =>
          dsimp only
          have hsem : b = true → ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v := by
            intro hb; subst hb; exact Ix.Kernel.Level.isEquivPure_sound hpu
          obtain ⟨hi', hst'⟩ := NbEWorkerInv.setLvlEquiv hinv hsem
          have hred : NbERedStep st (st.setLvlEquiv u v b) :=
            NbERedStep.ofLetsEq hst' (st.setLvlEquiv_letsEq u v b)
          exact ⟨fun b' st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi', hred, hsem⟩,
                 fun _ h => nomatch h⟩

theorem nbeIsEquivLvlList_sound {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {fuel : Nat} :
    ∀ {us vs : List Level} {st : NbEWorkerState},
      NbEWorkerInv ctxF envAt lps st →
      (∀ b st', nbeIsEquivLvlList fuel us vs st = .ok b st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (b = true → ∀ φ : LevelParam → Nat, Level.EvalEqList φ us vs)) ∧
      (∀ st', nbeIsEquivLvlList fuel us vs st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  | [], [], st, hinv =>
    ⟨fun b st' h => by
       obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm
       exact ⟨hinv, NbERedStep.refl _, fun _ _ => trivial⟩,
     fun _ h => nomatch h⟩
  | l :: ls, r :: rs, st, hinv => by
    unfold nbeIsEquivLvlList
    have h1 := nbeIsEquivLvl_sound (fuel := fuel) (u := l) (v := r) hinv
    cases hr1 : nbeIsEquivLvl fuel l r st with
    | err st1 =>
      obtain ⟨hi1, hs1⟩ := h1.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok b1 st1 =>
      obtain ⟨hi1, hs1, hsem1⟩ := h1.1 b1 st1 hr1
      cases b1 with
      | false =>
        dsimp only
        exact ⟨fun b st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hi1, hs1, fun hf => nomatch hf⟩,
               fun _ h => nomatch h⟩
      | true =>
        dsimp only
        have h2 := nbeIsEquivLvlList_sound (fuel := fuel) (us := ls) (vs := rs) hi1
        refine ⟨fun b st' h => ?_, fun st' h => ?_⟩
        · obtain ⟨hi2, hs2, hsem2⟩ := h2.1 b st' h
          exact ⟨hi2, hs1.trans hs2, fun hb φ => ⟨hsem1 rfl φ, hsem2 hb φ⟩⟩
        · obtain ⟨hi2, hs2⟩ := h2.2 st' h
          exact ⟨hi2, hs1.trans hs2⟩
  | [], _ :: _, st, hinv | _ :: _, [], st, hinv =>
    ⟨fun b st' h => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h.symm; exact ⟨hinv, NbERedStep.refl _, fun hf => nomatch hf⟩,
     fun _ h => nomatch h⟩

private theorem level_subst_nil_nbe (ks : List LevelParam) : ∀ (u : Level), Level.subst ks [] u = u
  | .zero => rfl
  | .succ u => by simp [Level.subst, level_subst_nil_nbe ks u]
  | .max u v => by simp [Level.subst, level_subst_nil_nbe ks u, level_subst_nil_nbe ks v]
  | .imax u v => by simp [Level.subst, level_subst_nil_nbe ks u, level_subst_nil_nbe ks v]
  | .param _ => by unfold Level.subst; cases ks <;> rfl

private theorem level_substPW_nil_nbe (ks : List LevelParam) (pw : PropWhen) :
    Level.substPW ks [] pw = pw := by
  cases pw with
  | never => exact Level.substPW_never ks []
  | ifAllZero ps =>
    simp only [Level.substPW, PropWhen.bindZ_ifAllZero]
    apply PropWhen.eq_of_holds
    intro φ
    rw [PropWhen.holds_bindZ_go, PropWhen.holds_ifAllZero]
    have h1 : ∀ p : LevelParam,
        (Level.zeronessOf (Level.subst.go ks [] p)).holds φ = (φ p == 0) := by
      intro p
      have hgo : Level.subst.go ks [] p = .param p := by cases ks <;> rfl
      simp [hgo, Level.zeronessOf, PropWhen.holds_ifAllZero]
    simp only [h1]

private theorem expr_instLP_nil_nbe {md : Mode} (ks : List LevelParam) :
    ∀ (e : Expr md), e.instantiateLevelParams ks [] = e
  | .bvar _ | .lit _ => rfl
  | .sort u => by simp [Expr.instantiateLevelParams, level_subst_nil_nbe]
  | .const _ us => by
    simp only [Expr.instantiateLevelParams, Expr.const.injEq, true_and]
    induction us with
    | nil => rfl
    | cons u ur ih => simp [level_subst_nil_nbe, ih]
  | .fvar _ ty => by simp [Expr.instantiateLevelParams, expr_instLP_nil_nbe ks ty]
  | .app f a => by simp [Expr.instantiateLevelParams, expr_instLP_nil_nbe ks f, expr_instLP_nil_nbe ks a]
  | .lam t b bm => by
    cases bm; simp [Expr.instantiateLevelParams, expr_instLP_nil_nbe ks t, expr_instLP_nil_nbe ks b, level_substPW_nil_nbe]
  | .forallE t b bm => by
    cases bm; simp [Expr.instantiateLevelParams, expr_instLP_nil_nbe ks t, expr_instLP_nil_nbe ks b, level_substPW_nil_nbe]
  | .letE t v b lm => by
    simp [Expr.instantiateLevelParams, expr_instLP_nil_nbe ks t, expr_instLP_nil_nbe ks v, expr_instLP_nil_nbe ks b]
  | .proj _ _ sub => by simp [Expr.instantiateLevelParams, expr_instLP_nil_nbe ks sub]

theorem nbeConstTyAt_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim : Nat} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {k : Key .anon} {slot : UInt32} {hci : HConstInfo .anon} {us : List Level}
    (hfs : taskCtx.findSlot? k = some (slot, hci))
    (hnt : hci.isTowerEntry = false)
    (hcrK : (envAt st.taskLimit).find? k = some hci.toConstInfo)
    (hciWf : hci.Wf) :
    let r := nbeConstTyAt slot hci.toConstantVal us st
    r.val.Wf ∧ hHasNoLetFVar r.val = true ∧
    r.val.toExpr = hci.toConstantVal.type.toExpr.instantiateLevelParams hci.toConstantVal.levelParams us ∧
    r.val.toExpr.constsResolve (envAt st.taskLimit) = true ∧
    fvarBoundDeep r.val.toExpr = 0 ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbERedStep st r.st := by
  have htyWf : hci.toConstantVal.type.Wf := hciWf.toConstantVal
  have hcvEq : hci.toConstantVal.toConstantVal = hci.toConstInfo.toConstantVal :=
    hci.toConstInfo_toConstantVal
  have hmem : hci.toConstInfo ∈ (envAt st.taskLimit).consts :=
    List.mem_of_find?_eq_some (by simpa [Ix.Kernel.Env.find?] using hcrK)
  have hwfE := htc.envWF _ hmem
  have htyCr : hci.toConstantVal.type.toExpr.constsResolve (envAt st.taskLimit) = true := by
    have := hwfE.2.2.1; rw [← hcvEq] at this; exact this
  have htyFv0 : fvarBoundDeep hci.toConstantVal.type.toExpr = 0 := by
    have : hci.toConstantVal.type.toExpr.hasFvar = false := by
      have := hwfE.1; rw [← hcvEq] at this; exact this
    exact fvarBoundDeep_of_hasFvar_false _ this
  have htyNoLet : hHasNoLetFVar hci.toConstantVal.type = true := by
    unfold hHasNoLetFVar; rw [htyWf.fvarBound_eq, htyFv0]; decide
  have hfsF : ctxF.findSlot? k = some (slot, hci) := (htc.slotEq k).symm.trans hfs
  have hcrInst : (hci.toConstantVal.type.toExpr.instantiateLevelParams
      hci.toConstantVal.levelParams us).constsResolve (envAt st.taskLimit) = true := by
    rw [Expr.constsResolve_instantiateLevelParams]; exact htyCr
  have hfvInst : fvarBoundDeep (hci.toConstantVal.type.toExpr.instantiateLevelParams
      hci.toConstantVal.levelParams us) = 0 := by
    rw [fvarBoundDeep_instLevelParams]; exact htyFv0
  unfold nbeConstTyAt
  cases us with
  | nil =>
    exact ⟨htyWf, htyNoLet, (expr_instLP_nil_nbe _ _).symm, htyCr, htyFv0, hinv, NbERedStep.refl st⟩
  | cons u0 ur =>
    by_cases hm0 : Nat.beq (HExpr.maxLP hci.toConstantVal.type) 0 = true
    · rw [ite_eq_left hm0]
      have hmax0 : Ix.Kernel.exprMaxLevelParamFO hci.toConstantVal.type.toExpr = 0 :=
        htyWf.maxLP_eq ▸ Nat.eq_of_beq_eq_true hm0
      exact ⟨htyWf, htyNoLet,
             (Ix.Kernel.expr_instLevelParams_of_maxLP_zero _ _ hmax0).symm,
             htyCr, htyFv0, hinv, NbERedStep.refl st⟩
    · rw [ite_eq_right hm0]
      cases hg : st.constTyC.get? slot (u0 :: ur) with
      | some ty =>
        obtain ⟨_, hrel⟩ := NbEConstInstMap.get?_sound hinv.constTyOk hg
        obtain ⟨h1, h2, h3⟩ := hrel k hci hfsF hnt
        exact ⟨h1, h2, h3, h3 ▸ hcrInst, h3 ▸ hfvInst, hinv, NbERedStep.refl st⟩
      | none =>
        have hsp := NbEWorkerState.instLevelParamsS_spec hinv hci.toConstantVal.levelParams (u0 :: ur) htyWf
        have hlets1 := st.instLevelParamsS_letsEq hci.toConstantVal.levelParams (u0 :: ur) hci.toConstantVal.type
        cases hsp0 : st.instLevelParamsS hci.toConstantVal.levelParams (u0 :: ur) hci.toConstantVal.type with
        | mk ty1 st1 =>
          rw [hsp0] at hsp hlets1; dsimp only at hsp hlets1 ⊢
          have hred1 : NbERedStep st st1 := NbERedStep.ofLetsEq hsp.2.2.2 hlets1
          have hfvR : fvarBoundDeep ty1.toExpr = 0 := hsp.2.1 ▸ hfvInst
          have hnoR : hHasNoLetFVar ty1 = true := by
            unfold hHasNoLetFVar; rw [hsp.1.fvarBound_eq, hfvR]; decide
          have hP : slot ≠ (0 : UInt32) → NbEConstTyRel ctxF slot (u0 :: ur) ty1 := by
            intro _ k2 hci2 hfs2 _
            have hkEq := htl.slotUnique k k2 (slot, hci) (slot, hci2) hfsF hfs2 rfl
            subst hkEq; rw [hfsF] at hfs2
            obtain rfl := congrArg Prod.snd (Option.some.inj hfs2)
            exact ⟨hsp.1, hnoR, hsp.2.1⟩
          obtain ⟨hi2, hst2⟩ := NbEWorkerInv.setConstTy hsp.2.2.1 hP
          have hred2 : NbERedStep st1 (st1.setConstTy slot (u0 :: ur) ty1) :=
            NbERedStep.ofLetsEq hst2 (st1.setConstTy_letsEq _ _ _)
          exact ⟨hsp.1, hnoR, hsp.2.1, hsp.2.1 ▸ hcrInst, hfvR, hi2, hred1.trans hred2⟩

theorem nbeConstTyAtCtx_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim : Nat} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {cv : HConstantVal .anon} {us : List Level}
    (hcvWf : cv.type.Wf)
    (hcr : cv.type.toExpr.constsResolve (envAt st.taskLimit) = true)
    (hfv0 : fvarBoundDeep cv.type.toExpr = 0)
    (hmatch : ∀ slot hci, taskCtx.findSlot? cv.name = some (slot, hci) →
      hci.isTowerEntry = false ∧
      (envAt st.taskLimit).find? cv.name = some hci.toConstInfo ∧ hci.Wf ∧
      hci.toConstantVal.levelParams = cv.levelParams ∧
      hci.toConstantVal.type.toExpr = cv.type.toExpr) :
    let r := nbeConstTyAtCtx taskCtx cv us st
    r.val.Wf ∧ hHasNoLetFVar r.val = true ∧
    r.val.toExpr = cv.type.toExpr.instantiateLevelParams cv.levelParams us ∧
    r.val.toExpr.constsResolve (envAt st.taskLimit) = true ∧
    fvarBoundDeep r.val.toExpr = 0 ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbERedStep st r.st := by
  have hno0 : hHasNoLetFVar cv.type = true := by
    unfold hHasNoLetFVar; rw [hcvWf.fvarBound_eq, hfv0]; decide
  have hcrI : (cv.type.toExpr.instantiateLevelParams cv.levelParams us).constsResolve (envAt st.taskLimit) = true := by
    rw [Expr.constsResolve_instantiateLevelParams]; exact hcr
  have hfvI : fvarBoundDeep (cv.type.toExpr.instantiateLevelParams cv.levelParams us) = 0 := by
    rw [fvarBoundDeep_instLevelParams]; exact hfv0
  unfold nbeConstTyAtCtx
  cases us with
  | nil =>
    exact ⟨hcvWf, hno0, (expr_instLP_nil_nbe _ _).symm, hcr, hfv0, hinv, NbERedStep.refl st⟩
  | cons u0 ur =>
    by_cases hm0 : Nat.beq (HExpr.maxLP cv.type) 0 = true
    · rw [ite_eq_left hm0]
      have hmax0 : Ix.Kernel.exprMaxLevelParamFO cv.type.toExpr = 0 :=
        hcvWf.maxLP_eq ▸ Nat.eq_of_beq_eq_true hm0
      exact ⟨hcvWf, hno0, (Ix.Kernel.expr_instLevelParams_of_maxLP_zero _ _ hmax0).symm,
             hcr, hfv0, hinv, NbERedStep.refl st⟩
    · rw [ite_eq_right hm0]
      cases hfs : taskCtx.findSlot? cv.name with
      | none =>
        have hsp := NbEWorkerState.instLevelParamsS_spec hinv cv.levelParams (u0 :: ur) hcvWf
        have hfvR : fvarBoundDeep (st.instLevelParamsS cv.levelParams (u0 :: ur) cv.type).val.toExpr = 0 :=
          hsp.2.1 ▸ hfvI
        have hnoR : hHasNoLetFVar (st.instLevelParamsS cv.levelParams (u0 :: ur) cv.type).val = true := by
          unfold hHasNoLetFVar; rw [hsp.1.fvarBound_eq, hfvR]; decide
        exact ⟨hsp.1, hnoR, hsp.2.1, hsp.2.1 ▸ hcrI, hfvR, hsp.2.2.1,
               NbERedStep.ofLetsEq hsp.2.2.2 (st.instLevelParamsS_letsEq _ _ _)⟩
      | some p =>
        rcases p with ⟨slot, hci⟩
        obtain ⟨hnt, hfe, hciWf, hlpsEq, htyEq⟩ := hmatch slot hci hfs
        have hfsF : ctxF.findSlot? cv.name = some (slot, hci) := (htc.slotEq _).symm.trans hfs
        unfold nbeConstTyAt; dsimp only
        rw [ite_eq_right hm0]
        cases hg : st.constTyC.get? slot (u0 :: ur) with
        | some ty =>
          obtain ⟨_, hrel⟩ := NbEConstInstMap.get?_sound hinv.constTyOk hg
          obtain ⟨h1, h2, h3⟩ := hrel cv.name hci hfsF hnt
          rw [hlpsEq, htyEq] at h3
          exact ⟨h1, h2, h3, h3 ▸ hcrI, h3 ▸ hfvI, hinv, NbERedStep.refl st⟩
        | none =>
          have hsp := NbEWorkerState.instLevelParamsS_spec hinv cv.levelParams (u0 :: ur) hcvWf
          have hlets1 := st.instLevelParamsS_letsEq cv.levelParams (u0 :: ur) cv.type
          cases hsp0 : st.instLevelParamsS cv.levelParams (u0 :: ur) cv.type with
          | mk ty1 st1 =>
            rw [hsp0] at hsp hlets1; dsimp only at hsp hlets1 ⊢
            have hfvR : fvarBoundDeep ty1.toExpr = 0 := hsp.2.1 ▸ hfvI
            have hnoR : hHasNoLetFVar ty1 = true := by
              unfold hHasNoLetFVar; rw [hsp.1.fvarBound_eq, hfvR]; decide
            have hP : slot ≠ (0 : UInt32) → NbEConstTyRel ctxF slot (u0 :: ur) ty1 := by
              intro _ k2 hci2 hfs2 _
              have hkEq := htl.slotUnique cv.name k2 (slot, hci) (slot, hci2) hfsF hfs2 rfl
              subst hkEq; rw [hfsF] at hfs2
              obtain rfl := congrArg Prod.snd (Option.some.inj hfs2)
              exact ⟨hsp.1, hnoR, by rw [hlpsEq, htyEq]; exact hsp.2.1⟩
            obtain ⟨hi2, hst2⟩ := NbEWorkerInv.setConstTy hsp.2.2.1 hP
            have hred1 := NbERedStep.ofLetsEq hsp.2.2.2 hlets1
            have hred2 : NbERedStep st1 (st1.setConstTy slot (u0 :: ur) ty1) :=
              NbERedStep.ofLetsEq hst2 (st1.setConstTy_letsEq _ _ _)
            exact ⟨hsp.1, hnoR, hsp.2.1, hsp.2.1 ▸ hcrI, hfvR, hi2, hred1.trans hred2⟩

theorem nbeConstValAt_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim : Nat} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {k : Key .anon} {slot : UInt32} {cv : HConstantVal .anon} {val : HExpr .anon}
    {hint : ReducibilityHint} {us : List Level}
    (hfs : taskCtx.findSlot? k = some (slot, .defnInfo cv val hint))
    (hfe : (envAt st.taskLimit).find? k = some (.defnInfo cv.toConstantVal val.toExpr hint))
    (hvalWf : val.Wf)
    (hlen : us.length = cv.levelParams.length) :
    let r := nbeConstValAt slot cv.levelParams us val st
    r.val.Wf ∧ hHasNoLetFVar r.val = true ∧
    r.val.toExpr = val.toExpr.instantiateLevelParams cv.levelParams us ∧
    r.val.toExpr.constsResolve (envAt st.taskLimit) = true ∧
    fvarBoundDeep r.val.toExpr = 0 ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbERedStep st r.st := by
  have hmem : ConstantInfo.defnInfo cv.toConstantVal val.toExpr hint ∈ (envAt st.taskLimit).consts :=
    List.mem_of_find?_eq_some (by simpa [Ix.Kernel.Env.find?] using hfe)
  have hdefWf := (htc.envWF _ hmem).2.2.2.2.1 cv.toConstantVal val.toExpr hint rfl
  have hvalCr : val.toExpr.constsResolve (envAt st.taskLimit) = true := hdefWf.2.2.1
  have hvalFv0 : fvarBoundDeep val.toExpr = 0 :=
    fvarBoundDeep_of_hasFvar_false _ hdefWf.1
  have hno0 : hHasNoLetFVar val = true := by
    unfold hHasNoLetFVar; rw [hvalWf.fvarBound_eq, hvalFv0]; decide
  have hfsF : ctxF.findSlot? k = some (slot, .defnInfo cv val hint) := (htc.slotEq k).symm.trans hfs
  have hcrI : (val.toExpr.instantiateLevelParams cv.levelParams us).constsResolve (envAt st.taskLimit) = true := by
    rw [Expr.constsResolve_instantiateLevelParams]; exact hvalCr
  have hfvI : fvarBoundDeep (val.toExpr.instantiateLevelParams cv.levelParams us) = 0 := by
    rw [fvarBoundDeep_instLevelParams]; exact hvalFv0
  unfold nbeConstValAt
  cases us with
  | nil =>
    have hlp0 : cv.levelParams = [] := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨hvalWf, hno0, by rw [hlp0]; exact (Ix.Kernel.exprInstLevelParams_nil [] _).symm,
           hvalCr, hvalFv0, hinv, NbERedStep.refl st⟩
  | cons u0 ur =>
    by_cases hm0 : Nat.beq (HExpr.maxLP val) 0 = true
    · rw [ite_eq_left hm0]
      have hmax0 : Ix.Kernel.exprMaxLevelParamFO val.toExpr = 0 :=
        hvalWf.maxLP_eq ▸ Nat.eq_of_beq_eq_true hm0
      exact ⟨hvalWf, hno0, (Ix.Kernel.expr_instLevelParams_of_maxLP_zero _ _ hmax0).symm,
             hvalCr, hvalFv0, hinv, NbERedStep.refl st⟩
    · rw [ite_eq_right hm0]
      cases hg : st.constValC.get? slot (u0 :: ur) with
      | some v =>
        obtain ⟨_, hrel⟩ := NbEConstInstMap.get?_sound hinv.constValOk hg
        obtain ⟨h1, h2, h3⟩ := hrel k cv val hint hfsF hlen
        exact ⟨h1, h2, h3, h3 ▸ hcrI, h3 ▸ hfvI, hinv, NbERedStep.refl st⟩
      | none =>
        have hsp := NbEWorkerState.instLevelParamsS_spec hinv cv.levelParams (u0 :: ur) hvalWf
        have hlets1 := st.instLevelParamsS_letsEq cv.levelParams (u0 :: ur) val
        cases hsp0 : st.instLevelParamsS cv.levelParams (u0 :: ur) val with
        | mk v1 st1 =>
          rw [hsp0] at hsp hlets1; dsimp only at hsp hlets1 ⊢
          have hfvR : fvarBoundDeep v1.toExpr = 0 := hsp.2.1 ▸ hfvI
          have hnoR : hHasNoLetFVar v1 = true := by
            unfold hHasNoLetFVar; rw [hsp.1.fvarBound_eq, hfvR]; decide
          have hP : slot ≠ (0 : UInt32) → NbEConstValRel ctxF slot (u0 :: ur) v1 := by
            intro _ k2 cv2 val2 hint2 hfs2 _
            have hkEq := htl.slotUnique k k2 (slot, .defnInfo cv val hint) (slot, .defnInfo cv2 val2 hint2) hfsF hfs2 rfl
            subst hkEq; rw [hfsF] at hfs2
            have hciEq := congrArg Prod.snd (Option.some.inj hfs2)
            cases hciEq
            exact ⟨hsp.1, hnoR, hsp.2.1⟩
          obtain ⟨hi2, hst2⟩ := NbEWorkerInv.setConstVal hsp.2.2.1 hP
          have hred1 := NbERedStep.ofLetsEq hsp.2.2.2 hlets1
          have hred2 : NbERedStep st1 (st1.setConstVal slot (u0 :: ur) v1) :=
            NbERedStep.ofLetsEq hst2 (st1.setConstVal_letsEq _ _ _)
          exact ⟨hsp.1, hnoR, hsp.2.1, hsp.2.1 ▸ hcrI, hfvR, hi2, hred1.trans hred2⟩

theorem nbeUnfoldInfo_spec {ctxF taskCtx : FinalHEnv .anon} {env : Env .anon} {tLim : Nat}
    {lts : NbELetStore} (htc : NbETaskCtx ctxF taskCtx env tLim)
    {e : HExpr .anon} {info : NbEUnfoldInfo}
    (he : NbEExprOk env lts e) (hu : nbeUnfoldInfo taskCtx e = some info) :
    ∃ (cv : HConstantVal .anon),
      (hGetAppFn e).toExpr = .const info.key info.us ∧
      taskCtx.findSlot? info.key = some (info.slot, .defnInfo cv info.value info.hint) ∧
      env.find? info.key = some (.defnInfo cv.toConstantVal info.value.toExpr info.hint) ∧
      info.value.Wf ∧ info.levelParams = cv.levelParams ∧
      info.us.length = cv.levelParams.length := by
  unfold nbeUnfoldInfo at hu
  cases hfn : hGetAppFn e with
  | const _ _ n us =>
    rw [hfn] at hu; simp only at hu
    cases hfs : taskCtx.findSlot? n with
    | none => rw [hfs] at hu; exact nomatch hu
    | some p =>
      rcases p with ⟨slot, hci⟩
      rw [hfs] at hu
      cases hci with
      | defnInfo cv value hint =>
        simp only at hu
        by_cases hlen : Nat.beq us.length cv.levelParams.length = true
        · rw [ite_eq_left hlen] at hu; cases hu
          have hfnOk : NbEExprOk env lts (hGetAppFn e) := by
            have := (hCollectAppSpineAcc_exprOk (acc := []) he (fun _ h => nomatch h)).1
            have hsp := hCollectAppSpineAcc_spec (acc := []) he.1 (fun _ h => nomatch h)
            have hEq : (hCollectAppSpineAcc e []).fn.toExpr = (hGetAppFn e).toExpr := by
              rw [hsp.2.2.1, hGetAppFn_toExpr]
            exact ⟨hGetAppFn_wf he.1, hGetAppFn_letsBelow he.2.1, hEq ▸ this.2.2⟩
          have his : (env.find? n).isSome = true := by
            have hcr := hfnOk.2.2
            rw [hfn] at hcr; simp [HExpr.toExpr, expandLets_const, Expr.constsResolve] at hcr
            exact hcr
          obtain ⟨hfe, hciWf⟩ := htc.findSlot_of_isSome hfs his
          exact ⟨cv, rfl, hfs, hfe, hciWf.2, rfl, Nat.eq_of_beq_eq_true hlen⟩
        · rw [ite_eq_right hlen] at hu; exact nomatch hu
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        exact nomatch hu
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    rw [hfn] at hu; exact nomatch hu

theorem nbeApplyHeadVal_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState} {d : Nat}
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {v e : HExpr .anon}
    (hv : NbEExprOk (envAt st.taskLimit) st.lets v)
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hwsV : (expandLets st.lets v.toExpr).wscopedB d = true)
    (hwsE : (expandLets st.lets e.toExpr).wscopedB d = true)
    (hheadRed : Red (envAt st.taskLimit) d
      (expandLets st.lets (hGetAppFn e).toExpr) (expandLets st.lets v.toExpr)) :
    let r := nbeApplyHeadVal v e st
    NbEExprOk (envAt st.taskLimit) st.lets r.val ∧
    (expandLets st.lets r.val.toExpr).wscopedB d = true ∧
    Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets r.val.toExpr) ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbERedStep st r.st := by
  have hlift : ∀ (f₁ f₂ : Expr .anon) (xs : List (Expr .anon)),
      Red (envAt st.taskLimit) d f₁ f₂ →
      Red (envAt st.taskLimit) d (Expr.mkAppN f₁ xs) (Expr.mkAppN f₂ xs) := by
    intro f₁ f₂ xs; induction xs generalizing f₁ f₂ with
    | nil => intro hr; exact hr
    | cons x xs ih => intro hr; exact ih _ _ (.appFn hr)
  unfold nbeApplyHeadVal
  cases e with
  | app h m f a =>
    dsimp only
    let e0 := HExpr.app h m f a
    have hsp := hCollectAppSpineArr_spec he.1
    have hspOk := hCollectAppSpineArr_exprOk he
    have hspArgsWf : ∀ x ∈ (hCollectAppSpineArr e0).argsRev.toList, x.Wf := hsp.2.1
    have hspArgsBel : ∀ x ∈ (hCollectAppSpineArr e0).argsRev.toList, x.toExpr.letsBelow st.lets.count.toNat :=
      fun x hx => (hspOk.2 x hx).2.1
    have hspArgsCr : ∀ x ∈ (hCollectAppSpineArr e0).argsRev.toList,
        (expandLets st.lets x.toExpr).constsResolve (envAt st.taskLimit) = true :=
      fun x hx => (hspOk.2 x hx).2.2
    have hspArgsWs : ∀ x ∈ (hCollectAppSpineArr e0).argsRev.toList,
        (expandLets st.lets x.toExpr).wscopedB d = true := by
      intro x hx
      have hmem : expandLets st.lets x.toExpr ∈
          ((hCollectAppSpineArr e0).argsRev.toList.reverse.map (fun y => expandLets st.lets y.toExpr)) :=
        List.mem_map_of_mem (List.mem_reverse.mpr hx)
      have heq := expandLets_eq_mkAppN_spineArr st.lets he.1
      exact (wscopedB_mkAppN_inv (heq ▸ hwsE)).2 _ hmem
    have hspFnEq : (hCollectAppSpineArr e0).fn.toExpr = (hGetAppFn e0).toExpr := by
      rw [hsp.2.2.1, hGetAppFn_toExpr]
    have hredMk : Red (envAt st.taskLimit) d (expandLets st.lets e0.toExpr)
        (Expr.mkAppN (expandLets st.lets v.toExpr)
          ((hCollectAppSpineArr e0).argsRev.toList.reverse.map (fun x => expandLets st.lets x.toExpr))) := by
      rw [expandLets_eq_mkAppN_spineArr st.lets he.1, hspFnEq]
      exact hlift _ _ _ hheadRed
    by_cases hcond : (Ix.Kernel.hExprIsLam v && Nat.beq (HExpr.bvarBound e0) 0) = true
    · rw [ite_eq_left hcond]
      simp only [Bool.and_eq_true] at hcond
      have heBb : e0.toExpr.bvarBound = 0 := he.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hcond.2
      have hargsBb : ∀ x ∈ (hCollectAppSpineArr e0).argsRev.toList, x.toExpr.bvarBound = 0 := by
        intro x hx
        have hmem : x.toExpr ∈ e0.toExpr.getAppArgs := by
          rw [← List.mem_reverse, ← hsp.2.2.2]; exact List.mem_map_of_mem hx
        have hle : ∀ (g : Expr .anon), ∀ y ∈ g.getAppArgs, y.bvarBound ≤ g.bvarBound := by
          intro g; induction g with
          | app g1 g2 ih1 _ =>
            intro y hy; simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hy
            rcases hy with hm | rfl
            · exact Nat.le_trans (ih1 y hm) (Nat.le_max_left _ _)
            · exact Nat.le_max_right _ _
          | _ => intro _ hy; exact nomatch hy
        exact Nat.eq_zero_of_le_zero (heBb ▸ hle e0.toExpr x.toExpr hmem)
      let bpArr := hPeelBetaNeverArr v (hCollectAppSpineArr e0).argsRev.size
      by_cases hc0 : Nat.beq bpArr.consumed 0 = true
      · rw [ite_eq_left hc0]
        have hmk := NbEWorkerState.mkAppNArrRevS_spec hinv hv.1 hspArgsWf
        have hto : expandLets st.lets (st.mkAppNArrRevS v (hCollectAppSpineArr e0).argsRev).val.toExpr =
            Expr.mkAppN (expandLets st.lets v.toExpr)
              ((hCollectAppSpineArr e0).argsRev.toList.reverse.map (fun x => expandLets st.lets x.toExpr)) := by
          rw [hmk.2.1, expandLets_mkAppN_eq, List.map_map]; rfl
        have hbelR : (st.mkAppNArrRevS v (hCollectAppSpineArr e0).argsRev).val.toExpr.letsBelow st.lets.count.toNat := by
          rw [hmk.2.1]
          have hmkBel : ∀ (fn : Expr .anon) (xs : List (Expr .anon)),
              fn.letsBelow st.lets.count.toNat → (∀ x ∈ xs, x.letsBelow st.lets.count.toNat) →
              (Expr.mkAppN fn xs).letsBelow st.lets.count.toNat := by
            intro fn xs; induction xs generalizing fn with
            | nil => intro h _; exact h
            | cons u us ih =>
              intro h1 h2; exact ih (.app fn u) ⟨h1, h2 u (List.mem_cons_self ..)⟩
                (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
          exact hmkBel _ _ hv.2.1 (fun y hy => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact hspArgsBel x (List.mem_reverse.mp hx))
        have hcrR : (expandLets st.lets (st.mkAppNArrRevS v (hCollectAppSpineArr e0).argsRev).val.toExpr).constsResolve
            (envAt st.taskLimit) = true := by
          rw [hto]; exact constsResolve_mkAppN _ _ hv.2.2 (fun y hy => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact hspArgsCr x (List.mem_reverse.mp hx))
        have hwsR : (expandLets st.lets (st.mkAppNArrRevS v (hCollectAppSpineArr e0).argsRev).val.toExpr).wscopedB d = true := by
          rw [hto]; exact wscopedB_mkAppN hwsV (fun y hy => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact hspArgsWs x (List.mem_reverse.mp hx))
        exact ⟨⟨hmk.1, hbelR, hcrR⟩, hwsR, hto ▸ hredMk, hmk.2.2.1,
               NbERedStep.ofLetsEq hmk.2.2.2 (st.mkAppNArrRevS_letsEq _ _)⟩
      · rw [ite_eq_right hc0]
        have hpeelEq := hPeelBetaNeverArr_eq v (hCollectAppSpineArr e0).argsRev
        have hpeelRed := nbePeelBetaNever_red hinv.letsInv (d := d) v []
          (hCollectAppSpineArr e0).argsRev.toList.reverse hv.1 hv.2.1 (fun _ h => nomatch h)
          (fun x hx => ⟨hspArgsWf x (List.mem_reverse.mp hx), hspArgsBel x (List.mem_reverse.mp hx),
                        hargsBb x (List.mem_reverse.mp hx)⟩)
        have hleCons : bpArr.consumed ≤ (hCollectAppSpineArr e0).argsRev.size := hpeelEq.2.2.1
        have hremBound : ((hCollectAppSpineArr e0).argsRev.size - bpArr.consumed) + bpArr.consumed ≤
            (hCollectAppSpineArr e0).argsRev.size := by omega
        have hbpExprWf : bpArr.expr.Wf := hpeelEq.1 ▸ hpeelRed.1
        have hbpExprBel : bpArr.expr.toExpr.letsBelow st.lets.count.toNat := hpeelEq.1 ▸ hpeelRed.2.1
        have hinst := NbEWorkerState.instArrRevRangeS_spec (d := 0) hinv hremBound hbpExprWf hspArgsWf hargsBb
        have hlets1 := st.instArrRevRangeS_letsEq bpArr.expr (hCollectAppSpineArr e0).argsRev
            ((hCollectAppSpineArr e0).argsRev.size - bpArr.consumed) bpArr.consumed 0
        cases hinst0 : st.instArrRevRangeS bpArr.expr (hCollectAppSpineArr e0).argsRev
            ((hCollectAppSpineArr e0).argsRev.size - bpArr.consumed) bpArr.consumed 0 with
        | mk body1 st1 =>
          rw [hinst0] at hinst hlets1; dsimp only at hinst hlets1 ⊢
          have hred1 : NbERedStep st st1 := NbERedStep.ofLetsEq hinst.2.2.2 hlets1
          have hsliceEq : ((hCollectAppSpineArr e0).argsRev.toList.drop
                ((hCollectAppSpineArr e0).argsRev.size - bpArr.consumed)).take bpArr.consumed =
              (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).subsRev :=
            hpeelEq.2.2.2.1.symm
          have hsubsClExp : ∀ y ∈ (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).subsRev.map HExpr.toExpr,
              (expandLets st.lets y).bvarBound = 0 ∧ y.bvarBound = 0 := by
            intro y hy; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
            have hs' := hpeelRed.2.2.1 s hs
            exact ⟨expandLets_bvarBound_zero hinv.letsInv hs'.2.1 hs'.2.2, hs'.2.2⟩
          have hbodyExp : expandLets st.lets body1.toExpr =
              (expandLets st.lets (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).expr.toExpr).instantiateList
                ((hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).subsRev.map
                  (fun s => expandLets st.lets s.toExpr)) 0 := by
            rw [hinst.2.1, hsliceEq, expandLets_instantiateList hinv.letsInv hsubsClExp, List.map_map, hpeelEq.1]
            rfl
          have hbodyBel : body1.toExpr.letsBelow st.lets.count.toNat := by
            rw [hinst.2.1, hsliceEq]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hpeelRed.2.2.1 s hs).2.1)
              (fun y hy => (hsubsClExp y hy).2) 0 hbpExprBel
          have hpeelExprCr : (expandLets st.lets (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).expr.toExpr).constsResolve
              (envAt st.taskLimit) = true := by
            have hsub : ∀ (x : HExpr .anon) (sr as : List (HExpr .anon)),
                (expandLets st.lets x.toExpr).constsResolve (envAt st.taskLimit) = true →
                (expandLets st.lets (hPeelBetaNever x sr as).expr.toExpr).constsResolve (envAt st.taskLimit) = true := by
              intro x sr as; induction as generalizing x sr with
              | nil => intro hx; unfold hPeelBetaNever; exact hx
              | cons a ar iha =>
                intro hx; cases x with
                | lam _ _ ty bd mb =>
                  unfold hPeelBetaNever; dsimp only
                  by_cases hnev : mb.pw.isNever = true
                  · rw [ite_eq_left hnev]
                    rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at hx
                    cases ar with
                    | nil => exact hx.2
                    | cons _ _ => exact iha bd (a :: sr) hx.2
                  · rw [ite_eq_right hnev]; exact hx
                | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
                | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
                  unfold hPeelBetaNever; exact hx
            exact hsub v [] _ hv.2.2
          have hpeelExprWs : (expandLets st.lets (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).expr.toExpr).wscopedB d = true := by
            have hsub : ∀ (x : HExpr .anon) (sr as : List (HExpr .anon)),
                (expandLets st.lets x.toExpr).wscopedB d = true →
                (expandLets st.lets (hPeelBetaNever x sr as).expr.toExpr).wscopedB d = true := by
              intro x sr as; induction as generalizing x sr with
              | nil => intro hx; unfold hPeelBetaNever; exact hx
              | cons a ar iha =>
                intro hx; cases x with
                | lam _ _ ty bd mb =>
                  unfold hPeelBetaNever; dsimp only
                  by_cases hnev : mb.pw.isNever = true
                  · rw [ite_eq_left hnev]
                    rw [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hx
                    cases ar with
                    | nil => exact hx.2
                    | cons _ _ => exact iha bd (a :: sr) hx.2
                  · rw [ite_eq_right hnev]; exact hx
                | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
                | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
                  unfold hPeelBetaNever; exact hx
            exact hsub v [] _ hwsV
          have hsubsCr : ∀ x ∈ (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).subsRev,
              (expandLets st.lets x.toExpr).constsResolve (envAt st.taskLimit) = true := by
            intro x hx; rw [← hsliceEq] at hx
            exact hspArgsCr x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          have hsubsWs : ∀ x ∈ (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).subsRev,
              (expandLets st.lets x.toExpr).wscopedB d = true := by
            intro x hx; rw [← hsliceEq] at hx
            exact hspArgsWs x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          have hbodyCr : (expandLets st.lets body1.toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [hbodyExp]
            exact constsResolve_instantiateList _ _ 0 hpeelExprCr (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact hsubsCr s hs)
          have hbodyWs : (expandLets st.lets body1.toExpr).wscopedB d = true := by
            rw [hbodyExp]
            exact wscopedB_instantiateList 0 hpeelExprWs (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact hsubsWs s hs)
          have hpeelRed' := hpeelRed.2.2.2.2
          rw [List.map_nil, Expr.instantiateList_nil] at hpeelRed'
          have hrestEq : (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).rest =
              (hCollectAppSpineArr e0).argsRev.toList.reverse.drop bpArr.consumed :=
            hpeelEq.2.2.2.2
          by_cases hrem0 : Nat.beq ((hCollectAppSpineArr e0).argsRev.size - bpArr.consumed) 0 = true
          · rw [ite_eq_left hrem0]
            have hrestNil : (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).rest = [] := by
              rw [hrestEq]; apply List.drop_of_length_le
              rw [List.length_reverse, Array.length_toList]; have := Nat.eq_of_beq_eq_true hrem0; omega
            rw [hrestNil, List.map_nil] at hpeelRed'
            exact ⟨⟨hinst.1, hbodyBel, hbodyCr⟩, hbodyWs,
                   hredMk.trans (hbodyExp.symm ▸ hpeelRed'), hinst.2.2.1, hred1⟩
          · rw [ite_eq_right hrem0]
            have hmk2 := NbEWorkerState.mkAppNArrRevDropS_spec hinst.2.2.1 bpArr.consumed hinst.1 hspArgsWf
            have hred2 := NbERedStep.ofLetsEq hmk2.2.2.2 (st1.mkAppNArrRevDropS_letsEq _ _ _)
            have hto2 : expandLets st.lets (st1.mkAppNArrRevDropS body1 (hCollectAppSpineArr e0).argsRev bpArr.consumed).val.toExpr =
                Expr.mkAppN
                  ((expandLets st.lets (hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).expr.toExpr).instantiateList
                    ((hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).subsRev.map
                      (fun s => expandLets st.lets s.toExpr)) 0)
                  ((hPeelBetaNever v [] (hCollectAppSpineArr e0).argsRev.toList.reverse).rest.map
                    (fun a => expandLets st.lets a.toExpr)) := by
              rw [hmk2.2.1, expandLets_mkAppN_eq, hbodyExp, List.map_map, hrestEq]; rfl
            have hbel2 : (st1.mkAppNArrRevDropS body1 (hCollectAppSpineArr e0).argsRev bpArr.consumed).val.toExpr.letsBelow st.lets.count.toNat := by
              rw [hmk2.2.1]
              have hmkBel : ∀ (fn : Expr .anon) (xs : List (Expr .anon)),
                  fn.letsBelow st.lets.count.toNat → (∀ x ∈ xs, x.letsBelow st.lets.count.toNat) →
                  (Expr.mkAppN fn xs).letsBelow st.lets.count.toNat := by
                intro fn xs; induction xs generalizing fn with
                | nil => intro h _; exact h
                | cons u us ih =>
                  intro h1 h2; exact ih (.app fn u) ⟨h1, h2 u (List.mem_cons_self ..)⟩
                    (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
              exact hmkBel _ _ hbodyBel (fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                exact hspArgsBel x (List.mem_reverse.mp (List.mem_of_mem_drop hx)))
            have hcr2 : (expandLets st.lets (st1.mkAppNArrRevDropS body1 (hCollectAppSpineArr e0).argsRev bpArr.consumed).val.toExpr).constsResolve
                (envAt st.taskLimit) = true := by
              rw [hto2, ← hbodyExp]
              exact constsResolve_mkAppN _ _ hbodyCr (fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                rw [hrestEq] at hx
                exact hspArgsCr x (List.mem_reverse.mp (List.mem_of_mem_drop hx)))
            have hws2 : (expandLets st.lets (st1.mkAppNArrRevDropS body1 (hCollectAppSpineArr e0).argsRev bpArr.consumed).val.toExpr).wscopedB d = true := by
              rw [hto2, ← hbodyExp]
              exact wscopedB_mkAppN hbodyWs (fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                rw [hrestEq] at hx
                exact hspArgsWs x (List.mem_reverse.mp (List.mem_of_mem_drop hx)))
            exact ⟨⟨hmk2.1, hbel2, hcr2⟩, hws2, hredMk.trans (hto2.symm ▸ hpeelRed'),
                   hmk2.2.2.1, hred1.trans hred2⟩
    · rw [ite_eq_right hcond]
      have hmk := NbEWorkerState.mkAppNArrRevS_spec hinv hv.1 hspArgsWf
      have hto : expandLets st.lets (st.mkAppNArrRevS v (hCollectAppSpineArr e0).argsRev).val.toExpr =
          Expr.mkAppN (expandLets st.lets v.toExpr)
            ((hCollectAppSpineArr e0).argsRev.toList.reverse.map (fun x => expandLets st.lets x.toExpr)) := by
        rw [hmk.2.1, expandLets_mkAppN_eq, List.map_map]; rfl
      have hbelR : (st.mkAppNArrRevS v (hCollectAppSpineArr e0).argsRev).val.toExpr.letsBelow st.lets.count.toNat := by
        rw [hmk.2.1]
        have hmkBel : ∀ (fn : Expr .anon) (xs : List (Expr .anon)),
            fn.letsBelow st.lets.count.toNat → (∀ x ∈ xs, x.letsBelow st.lets.count.toNat) →
            (Expr.mkAppN fn xs).letsBelow st.lets.count.toNat := by
          intro fn xs; induction xs generalizing fn with
          | nil => intro h _; exact h
          | cons u us ih =>
            intro h1 h2; exact ih (.app fn u) ⟨h1, h2 u (List.mem_cons_self ..)⟩
              (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
        exact hmkBel _ _ hv.2.1 (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact hspArgsBel x (List.mem_reverse.mp hx))
      have hcrR : (expandLets st.lets (st.mkAppNArrRevS v (hCollectAppSpineArr e0).argsRev).val.toExpr).constsResolve
          (envAt st.taskLimit) = true := by
        rw [hto]; exact constsResolve_mkAppN _ _ hv.2.2 (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact hspArgsCr x (List.mem_reverse.mp hx))
      have hwsR : (expandLets st.lets (st.mkAppNArrRevS v (hCollectAppSpineArr e0).argsRev).val.toExpr).wscopedB d = true := by
        rw [hto]; exact wscopedB_mkAppN hwsV (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact hspArgsWs x (List.mem_reverse.mp hx))
      exact ⟨⟨hmk.1, hbelR, hcrR⟩, hwsR, hto ▸ hredMk, hmk.2.2.1,
             NbERedStep.ofLetsEq hmk.2.2.2 (st.mkAppNArrRevS_letsEq _ _)⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact ⟨hv, hwsV, hheadRed, hinv, NbERedStep.refl st⟩

theorem nbeApplyUnfoldInfo_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim d : Nat} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {e : HExpr .anon} {info : NbEUnfoldInfo}
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hwsE : (expandLets st.lets e.toExpr).wscopedB d = true)
    (hu : nbeUnfoldInfo taskCtx e = some info) :
    let r := nbeApplyUnfoldInfo info e st
    NbEExprOk (envAt st.taskLimit) st.lets r.val ∧
    (expandLets st.lets r.val.toExpr).wscopedB d = true ∧
    Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets r.val.toExpr) ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbERedStep st r.st := by
  obtain ⟨cv, hfn, hfs, hfe, hvalWf, hlpEq, hlen⟩ := nbeUnfoldInfo_spec htc he hu
  unfold nbeApplyUnfoldInfo
  rw [hlpEq]
  have hcv := nbeConstValAt_spec htl htc hinv hfs hfe hvalWf hlen
  cases hr1 : nbeConstValAt info.slot cv.levelParams info.us info.value st with
  | mk v1 st1 =>
    rw [hr1] at hcv; dsimp only at hcv ⊢
    have hr1Ok : NbEExprOk (envAt st1.taskLimit) st1.lets v1 :=
      hcv.2.2.2.2.2.2.limEq ▸ hcv.2.2.2.2.2.2.letsEq ▸ NbEExprOk.of_noLet hcv.1 hcv.2.1 hcv.2.2.2.1
    have hr1Ws : (expandLets st1.lets v1.toExpr).wscopedB d = true := by
      rw [hcv.2.2.2.2.2.2.letsEq, expandLets_of_hHasNoLetFVar _ hcv.1 hcv.2.1]
      exact wscopedB_of_fvarBoundDeep_zero d hcv.2.2.2.2.1
    have hheadRed : Red (envAt st1.taskLimit) d
        (expandLets st1.lets (hGetAppFn e).toExpr) (expandLets st1.lets v1.toExpr) := by
      rw [hcv.2.2.2.2.2.2.limEq, hcv.2.2.2.2.2.2.letsEq, hfn, expandLets_const,
          expandLets_of_hHasNoLetFVar _ hcv.1 hcv.2.1, hcv.2.2.1]
      exact Red.delta (by
        unfold Ix.Kernel.unfoldDefinition
        simp only [Expr.getAppFn, Expr.getAppArgs, hfe, hlen, HConstantVal.toConstantVal, Expr.mkAppN, ↓reduceIte])
    have hap := nbeApplyHeadVal_spec hcv.2.2.2.2.2.1 hr1Ok
      (hcv.2.2.2.2.2.2.limEq ▸ hcv.2.2.2.2.2.2.letsEq ▸ he) hr1Ws
      (hcv.2.2.2.2.2.2.letsEq ▸ hwsE) hheadRed
    exact ⟨hcv.2.2.2.2.2.2.limEq ▸ hcv.2.2.2.2.2.2.letsEq ▸ hap.1,
           hcv.2.2.2.2.2.2.letsEq ▸ hap.2.1,
           hcv.2.2.2.2.2.2.limEq ▸ hcv.2.2.2.2.2.2.letsEq ▸ hap.2.2.1,
           hap.2.2.2.1, hcv.2.2.2.2.2.2.trans hap.2.2.2.2⟩

theorem nbeUnfoldDefinition_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim d : Nat} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {e : HExpr .anon}
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hwsE : (expandLets st.lets e.toExpr).wscopedB d = true) :
    (∀ opt st', nbeUnfoldDefinition taskCtx e st = .ok opt st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      ∀ out, opt = some out →
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeUnfoldDefinition taskCtx e st = .err st' → False) := by
  unfold nbeUnfoldDefinition
  cases hu : nbeUnfoldInfo taskCtx e with
  | none =>
    dsimp only
    exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hinv, NbERedStep.refl _, fun _ ho => nomatch ho⟩,
           fun _ h => nomatch h⟩
  | some info =>
    dsimp only
    have hap := nbeApplyUnfoldInfo_spec htl htc hinv he hwsE hu
    cases hr : nbeApplyUnfoldInfo info e st with
    | mk v1 st1 =>
      rw [hr] at hap; dsimp only at hap ⊢
      exact ⟨fun opt st' h => by
               obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm
               exact ⟨hap.2.2.2.1, hap.2.2.2.2, fun out ho => by
                 obtain rfl := Option.some.inj ho.symm; exact ⟨hap.1, hap.2.1, hap.2.2.1⟩⟩,
             fun _ h => nomatch h⟩

theorem nbeUnfoldConstHead_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim d : Nat} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {e : HExpr .anon}
    (he : NbEExprOk (envAt st.taskLimit) st.lets e) :
    (∀ opt st', nbeUnfoldConstHead taskCtx e st = .ok opt st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      ∀ out, opt = some out →
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        hHasNoLetFVar out = true ∧
        fvarBoundDeep out.toExpr = 0 ∧
        Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeUnfoldConstHead taskCtx e st = .err st' → False) := by
  unfold nbeUnfoldConstHead
  cases e with
  | const _ _ n us =>
    dsimp only
    cases hfs : taskCtx.findSlot? n with
    | none =>
      exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hinv, NbERedStep.refl _, fun _ ho => nomatch ho⟩,
             fun _ h => nomatch h⟩
    | some p =>
      rcases p with ⟨slot, hci⟩
      cases hci with
      | defnInfo cv value hint =>
        dsimp only
        by_cases hlen : Nat.beq us.length cv.levelParams.length = true
        · rw [ite_eq_left hlen]
          have his : ((envAt st.taskLimit).find? n).isSome = true := by
            have hcr := he.2.2
            simp [HExpr.toExpr, expandLets_const, Expr.constsResolve] at hcr; exact hcr
          obtain ⟨hfe, hciWf⟩ := htc.findSlot_of_isSome hfs his
          have hcv := nbeConstValAt_spec htl htc hinv hfs hfe hciWf.2 (Nat.eq_of_beq_eq_true hlen)
          cases hr1 : nbeConstValAt slot cv.levelParams us value st with
          | mk v1 st1 =>
            rw [hr1] at hcv; dsimp only at hcv ⊢
            refine ⟨fun opt st' h => by
              obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm
              refine ⟨hcv.2.2.2.2.2.1, hcv.2.2.2.2.2.2, fun out ho => ?_⟩
              obtain rfl := Option.some.inj ho.symm
              refine ⟨NbEExprOk.of_noLet hcv.1 hcv.2.1 hcv.2.2.2.1, hcv.2.1, hcv.2.2.2.2.1, ?_⟩
              rw [HExpr.toExpr, expandLets_const, expandLets_of_hHasNoLetFVar _ hcv.1 hcv.2.1, hcv.2.2.1]
              exact Red.delta (by
                unfold Ix.Kernel.unfoldDefinition
                simp only [Expr.getAppFn, Expr.getAppArgs, hfe, HConstInfo.toConstInfo,
                  Nat.eq_of_beq_eq_true hlen, HConstantVal.toConstantVal, Expr.mkAppN, ↓reduceIte]),
              fun _ h => nomatch h⟩
        · rw [ite_eq_right hlen]
          exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hinv, NbERedStep.refl _, fun _ ho => nomatch ho⟩,
                 fun _ h => nomatch h⟩
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
        dsimp only
        exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hinv, NbERedStep.refl _, fun _ ho => nomatch ho⟩,
               fun _ h => nomatch h⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hinv, NbERedStep.refl _, fun _ ho => nomatch ho⟩,
           fun _ h => nomatch h⟩

private theorem fvarBoundDeep_strLitList_zero {md : Mode} :
    ∀ (cs : List Char), fvarBoundDeep (Ix.Kernel.strLitList (md := md) cs) = 0
  | [] => rfl
  | _ :: cs => by
    simp [Ix.Kernel.strLitList, fvarBoundDeep, fvarBoundDeep_strLitList_zero cs]

private theorem fvarBoundDeep_strLitToCtor_zero {md : Mode} (s : String) :
    fvarBoundDeep (Ix.Kernel.strLitToConstructor (md := md) s) = 0 := by
  have hstc : Ix.Kernel.strLitToConstructor (md := md) s =
      .app (.const Ix.Kernel.stringOfListName []) (Ix.Kernel.strLitList s.toList) := by
    rw [← Ix.Kernel.strLitToConstructorFO_eq]; unfold Ix.Kernel.strLitToConstructorFO
    rw [Ix.Kernel.strLitToConstructorListNatFO_eq_strLitList]
  rw [hstc]; simp [fvarBoundDeep, fvarBoundDeep_strLitList_zero]

theorem nbeStrLitWhnfStep_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim d : Nat} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st) (s : String)
    (hcrLit : (Expr.lit (.strVal s)).constsResolve (envAt st.taskLimit) = true) :
    let r := nbeStrLitWhnfStep taskCtx s st
    NbEWorkerInv ctxF envAt lps r.2 ∧ NbERedStep st r.2 ∧
    match r.1 with
    | .cont out =>
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (.lit (.strVal s)) (expandLets st.lets out.toExpr)
    | .done out =>
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (.lit (.strVal s)) (expandLets st.lets out.toExpr) := by
  unfold nbeStrLitWhnfStep
  by_cases hs : taskCtx.hasStr = true
  · rw [ite_eq_left hs]
    have hsup : Ix.Kernel.strLitSupported (envAt st.taskLimit) = true := htc.agree.caps.2.1 ▸ hs
    have heW : (hStrLitToCtor (md := .anon) s).Wf := HExpr.Wf.ofExpr _
    have heE : (hStrLitToCtor (md := .anon) s).toExpr = Ix.Kernel.strLitToConstructor s := by
      unfold hStrLitToCtor; rw [HExpr.toExpr_ofExpr, Ix.Kernel.strLitToConstructorFO_eq]
    have hcrS : (hStrLitToCtor (md := .anon) s).toExpr.constsResolve (envAt st.taskLimit) = true := by
      rw [heE]; exact constsResolve_strLitToConstructor hsup s
    have hfvS : fvarBoundDeep (hStrLitToCtor (md := .anon) s).toExpr = 0 := by
      rw [heE]; exact fvarBoundDeep_strLitToCtor_zero s
    have hnoS : hHasNoLetFVar (hStrLitToCtor (md := .anon) s) = true := by
      unfold hHasNoLetFVar; rw [heW.fvarBound_eq, hfvS]; decide
    have hokS : NbEExprOk (envAt st.taskLimit) st.lets (hStrLitToCtor s) :=
      NbEExprOk.of_noLet heW hnoS hcrS
    have hred0 : Red (envAt st.taskLimit) d (.lit (.strVal s))
        (expandLets st.lets (hStrLitToCtor (md := .anon) s).toExpr) := by
      rw [expandLets_of_hHasNoLetFVar _ heW hnoS, heE]
      exact Red.strLit hsup
    have hws0 : (expandLets st.lets (hStrLitToCtor (md := .anon) s).toExpr).wscopedB d = true := by
      rw [expandLets_of_hHasNoLetFVar _ heW hnoS]
      exact wscopedB_of_fvarBoundDeep_zero d hfvS
    have hunf := nbeUnfoldDefinition_spec htl htc hinv hokS hws0
    dsimp only
    cases hres : nbeUnfoldDefinition taskCtx (hStrLitToCtor s) st with
    | err st1 => exact absurd hres (hunf.2 st1)
    | ok opt st1 =>
      obtain ⟨hi1, hr1, hopt⟩ := hunf.1 opt st1 hres
      cases opt with
      | none => exact ⟨hi1, hr1, hokS, hws0, hred0⟩
      | some eStr' =>
        obtain ⟨hok', hws', hred'⟩ := hopt eStr' rfl
        exact ⟨hi1, hr1, hok', hws', hred0.trans hred'⟩
  · rw [ite_eq_right hs]
    refine ⟨hinv, NbERedStep.refl st, ?_, ?_, .refl⟩
    · exact NbEExprOk.of_noLet (HExpr.Wf.lit _)
        (by unfold hHasNoLetFVar; rw [(HExpr.Wf.lit _).fvarBound_eq, HExpr.toExpr_mkLit]; simp only [fvarBoundDeep]; decide)
        (by rw [HExpr.toExpr_mkLit]; exact hcrLit)
    · rw [HExpr.toExpr_mkLit, expandLets_lit]; simp only [Expr.wscopedB]

theorem nbeStrLitDefEqStepL_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim d : Nat} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (stLit : String) {b' : HExpr .anon}
    (hb : NbEExprOk (envAt st.taskLimit) st.lets b')
    (hwsB : (expandLets st.lets b'.toExpr).wscopedB d = true) :
    let r := nbeStrLitDefEqStepL taskCtx stLit b' st
    NbEWorkerInv ctxF envAt lps r.2 ∧ NbERedStep st r.2 ∧
    ∀ p, r.1 = some p →
      NbEExprOk (envAt st.taskLimit) st.lets p.lhs ∧
      NbEExprOk (envAt st.taskLimit) st.lets p.rhs ∧
      (expandLets st.lets p.lhs.toExpr).wscopedB d = true ∧
      (expandLets st.lets p.rhs.toExpr).wscopedB d = true ∧
      (DefEq (envAt st.taskLimit) d (expandLets st.lets p.lhs.toExpr) (expandLets st.lets p.rhs.toExpr) →
       DefEq (envAt st.taskLimit) d (.lit (.strVal stLit)) (expandLets st.lets b'.toExpr)) := by
  unfold nbeStrLitDefEqStepL
  by_cases hs : taskCtx.hasStr = true
  · rw [ite_eq_left hs]
    have hsup : Ix.Kernel.strLitSupported (envAt st.taskLimit) = true := htc.agree.caps.2.1 ▸ hs
    have heW : (hStrLitToCtor (md := .anon) stLit).Wf := HExpr.Wf.ofExpr _
    have heE : (hStrLitToCtor (md := .anon) stLit).toExpr = Ix.Kernel.strLitToConstructor stLit := by
      unfold hStrLitToCtor; rw [HExpr.toExpr_ofExpr, Ix.Kernel.strLitToConstructorFO_eq]
    have hcrS : (hStrLitToCtor (md := .anon) stLit).toExpr.constsResolve (envAt st.taskLimit) = true := by
      rw [heE]; exact constsResolve_strLitToConstructor hsup stLit
    have hfvS : fvarBoundDeep (hStrLitToCtor (md := .anon) stLit).toExpr = 0 := by
      rw [heE]; exact fvarBoundDeep_strLitToCtor_zero stLit
    have hnoS : hHasNoLetFVar (hStrLitToCtor (md := .anon) stLit) = true := by
      unfold hHasNoLetFVar; rw [heW.fvarBound_eq, hfvS]; decide
    have hokS : NbEExprOk (envAt st.taskLimit) st.lets (hStrLitToCtor stLit) :=
      NbEExprOk.of_noLet heW hnoS hcrS
    have hws0 : (expandLets st.lets (hStrLitToCtor (md := .anon) stLit).toExpr).wscopedB d = true := by
      rw [expandLets_of_hHasNoLetFVar _ heW hnoS]; exact wscopedB_of_fvarBoundDeep_zero d hfvS
    have hred0 : Red (envAt st.taskLimit) d (.lit (.strVal stLit))
        (expandLets st.lets (hStrLitToCtor (md := .anon) stLit).toExpr) := by
      rw [expandLets_of_hHasNoLetFVar _ heW hnoS, heE]; exact Red.strLit hsup
    have hunf := nbeUnfoldDefinition_spec htl htc hinv hokS hws0
    cases hres : nbeUnfoldDefinition taskCtx (hStrLitToCtor stLit) st with
    | err st1 => exact absurd hres (hunf.2 st1)
    | ok opt st1 =>
      obtain ⟨hi1, hr1, hopt⟩ := hunf.1 opt st1 hres
      cases opt with
      | some eStr' =>
        obtain ⟨hok', hws', hred'⟩ := hopt eStr' rfl
        refine ⟨hi1, hr1, fun p hp => ?_⟩
        obtain rfl := Option.some.inj hp
        exact ⟨hok', hb, hws', hwsB, fun hde => DefEq.redL (hred0.trans hred') hde⟩
      | none =>
        refine ⟨?_, ?_, fun p hp => ?_⟩
        · cases hMatchStringOfList b' <;> exact hi1
        · cases hMatchStringOfList b' <;> exact hr1
        cases b' with
        | app _ _ f x =>
          cases f with
          | const _ _ cn us =>
            cases us with
            | nil =>
              dsimp only [hMatchStringOfList] at hp
              by_cases hcn : Ix.Kernel.keyEqFO cn Ix.Kernel.stringOfListName = true
              · rw [ite_eq_left hcn] at hp; dsimp only at hp
                obtain rfl := Option.some.inj hp
                have hceq : cn = Ix.Kernel.stringOfListName := eq_of_beq (by simpa [Ix.Kernel.keyEqFO_eq] using hcn)
                subst hceq
                have hlW : (hStrLitToCtorListNat (md := .anon) stLit).Wf := HExpr.Wf.ofExpr _
                have hlE : (hStrLitToCtorListNat (md := .anon) stLit).toExpr =
                    Ix.Kernel.strLitList stLit.toList := by
                  unfold hStrLitToCtorListNat
                  rw [HExpr.toExpr_ofExpr, Ix.Kernel.strLitToConstructorListNatFO_eq_strLitList]
                have hstc : Ix.Kernel.strLitToConstructor (md := .anon) stLit =
                    .app (.const Ix.Kernel.stringOfListName []) (Ix.Kernel.strLitList stLit.toList) := by
                  rw [← Ix.Kernel.strLitToConstructorFO_eq]; unfold Ix.Kernel.strLitToConstructorFO
                  rw [Ix.Kernel.strLitToConstructorListNatFO_eq_strLitList]
                have hcrL : (hStrLitToCtorListNat (md := .anon) stLit).toExpr.constsResolve (envAt st.taskLimit) = true := by
                  have h0 := constsResolve_strLitToConstructor hsup stLit
                  rw [hstc] at h0; rw [hlE]; exact (Bool.and_eq_true _ _ |>.mp h0).2
                have hfvL : fvarBoundDeep (hStrLitToCtorListNat (md := .anon) stLit).toExpr = 0 := by
                  rw [hlE]; exact fvarBoundDeep_strLitList_zero _
                have hnoL : hHasNoLetFVar (hStrLitToCtorListNat (md := .anon) stLit) = true := by
                  unfold hHasNoLetFVar; rw [hlW.fvarBound_eq, hfvL]; decide
                obtain ⟨_, hxOk⟩ := hb.inv_app
                have hxWs : (expandLets st.lets x.toExpr).wscopedB d = true := by
                  dsimp only [HExpr.toExpr] at hwsB
                  rw [expandLets_app, Expr.wscopedB, Bool.and_eq_true] at hwsB; exact hwsB.2
                refine ⟨NbEExprOk.of_noLet hlW hnoL hcrL, hxOk,
                        by rw [expandLets_of_hHasNoLetFVar _ hlW hnoL]; exact wscopedB_of_fvarBoundDeep_zero d hfvL,
                        hxWs, fun hde => ?_⟩
                rw [expandLets_of_hHasNoLetFVar _ hlW hnoL, hlE] at hde
                dsimp only [HExpr.toExpr]; rw [expandLets_app, expandLets_const]
                exact .strLitL hsup (by rw [hstc]; exact .app .refl hde)
              · rw [ite_eq_right hcn] at hp; exact nomatch hp
            | cons _ _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
          | _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
        | _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
  · rw [ite_eq_right hs]
    exact ⟨hinv, NbERedStep.refl st, fun _ hp => nomatch hp⟩

theorem nbeStrLitDefEqStepR_spec {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim d : Nat} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {a' : HExpr .anon} (stLit : String)
    (ha : NbEExprOk (envAt st.taskLimit) st.lets a')
    (hwsA : (expandLets st.lets a'.toExpr).wscopedB d = true) :
    let r := nbeStrLitDefEqStepR taskCtx a' stLit st
    NbEWorkerInv ctxF envAt lps r.2 ∧ NbERedStep st r.2 ∧
    ∀ p, r.1 = some p →
      NbEExprOk (envAt st.taskLimit) st.lets p.lhs ∧
      NbEExprOk (envAt st.taskLimit) st.lets p.rhs ∧
      (expandLets st.lets p.lhs.toExpr).wscopedB d = true ∧
      (expandLets st.lets p.rhs.toExpr).wscopedB d = true ∧
      (DefEq (envAt st.taskLimit) d (expandLets st.lets p.lhs.toExpr) (expandLets st.lets p.rhs.toExpr) →
       DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (.lit (.strVal stLit))) := by
  unfold nbeStrLitDefEqStepR
  by_cases hs : taskCtx.hasStr = true
  · rw [ite_eq_left hs]
    have hsup : Ix.Kernel.strLitSupported (envAt st.taskLimit) = true := htc.agree.caps.2.1 ▸ hs
    have heW : (hStrLitToCtor (md := .anon) stLit).Wf := HExpr.Wf.ofExpr _
    have heE : (hStrLitToCtor (md := .anon) stLit).toExpr = Ix.Kernel.strLitToConstructor stLit := by
      unfold hStrLitToCtor; rw [HExpr.toExpr_ofExpr, Ix.Kernel.strLitToConstructorFO_eq]
    have hcrS : (hStrLitToCtor (md := .anon) stLit).toExpr.constsResolve (envAt st.taskLimit) = true := by
      rw [heE]; exact constsResolve_strLitToConstructor hsup stLit
    have hfvS : fvarBoundDeep (hStrLitToCtor (md := .anon) stLit).toExpr = 0 := by
      rw [heE]; exact fvarBoundDeep_strLitToCtor_zero stLit
    have hnoS : hHasNoLetFVar (hStrLitToCtor (md := .anon) stLit) = true := by
      unfold hHasNoLetFVar; rw [heW.fvarBound_eq, hfvS]; decide
    have hokS : NbEExprOk (envAt st.taskLimit) st.lets (hStrLitToCtor stLit) :=
      NbEExprOk.of_noLet heW hnoS hcrS
    have hws0 : (expandLets st.lets (hStrLitToCtor (md := .anon) stLit).toExpr).wscopedB d = true := by
      rw [expandLets_of_hHasNoLetFVar _ heW hnoS]; exact wscopedB_of_fvarBoundDeep_zero d hfvS
    have hred0 : Red (envAt st.taskLimit) d (.lit (.strVal stLit))
        (expandLets st.lets (hStrLitToCtor (md := .anon) stLit).toExpr) := by
      rw [expandLets_of_hHasNoLetFVar _ heW hnoS, heE]; exact Red.strLit hsup
    have hunf := nbeUnfoldDefinition_spec htl htc hinv hokS hws0
    cases hres : nbeUnfoldDefinition taskCtx (hStrLitToCtor stLit) st with
    | err st1 => exact absurd hres (hunf.2 st1)
    | ok opt st1 =>
      obtain ⟨hi1, hr1, hopt⟩ := hunf.1 opt st1 hres
      cases opt with
      | some eStr' =>
        obtain ⟨hok', hws', hred'⟩ := hopt eStr' rfl
        refine ⟨hi1, hr1, fun p hp => ?_⟩
        obtain rfl := Option.some.inj hp
        exact ⟨ha, hok', hwsA, hws', fun hde => DefEq.redR (hred0.trans hred') hde⟩
      | none =>
        refine ⟨?_, ?_, fun p hp => ?_⟩
        · cases hMatchStringOfList a' <;> exact hi1
        · cases hMatchStringOfList a' <;> exact hr1
        cases a' with
        | app _ _ f x =>
          cases f with
          | const _ _ cn us =>
            cases us with
            | nil =>
              dsimp only [hMatchStringOfList] at hp
              by_cases hcn : Ix.Kernel.keyEqFO cn Ix.Kernel.stringOfListName = true
              · rw [ite_eq_left hcn] at hp; dsimp only at hp
                obtain rfl := Option.some.inj hp
                have hceq : cn = Ix.Kernel.stringOfListName := eq_of_beq (by simpa [Ix.Kernel.keyEqFO_eq] using hcn)
                subst hceq
                have hlW : (hStrLitToCtorListNat (md := .anon) stLit).Wf := HExpr.Wf.ofExpr _
                have hlE : (hStrLitToCtorListNat (md := .anon) stLit).toExpr =
                    Ix.Kernel.strLitList stLit.toList := by
                  unfold hStrLitToCtorListNat
                  rw [HExpr.toExpr_ofExpr, Ix.Kernel.strLitToConstructorListNatFO_eq_strLitList]
                have hstc : Ix.Kernel.strLitToConstructor (md := .anon) stLit =
                    .app (.const Ix.Kernel.stringOfListName []) (Ix.Kernel.strLitList stLit.toList) := by
                  rw [← Ix.Kernel.strLitToConstructorFO_eq]; unfold Ix.Kernel.strLitToConstructorFO
                  rw [Ix.Kernel.strLitToConstructorListNatFO_eq_strLitList]
                have hcrL : (hStrLitToCtorListNat (md := .anon) stLit).toExpr.constsResolve (envAt st.taskLimit) = true := by
                  have h0 := constsResolve_strLitToConstructor hsup stLit
                  rw [hstc] at h0; rw [hlE]; exact (Bool.and_eq_true _ _ |>.mp h0).2
                have hfvL : fvarBoundDeep (hStrLitToCtorListNat (md := .anon) stLit).toExpr = 0 := by
                  rw [hlE]; exact fvarBoundDeep_strLitList_zero _
                have hnoL : hHasNoLetFVar (hStrLitToCtorListNat (md := .anon) stLit) = true := by
                  unfold hHasNoLetFVar; rw [hlW.fvarBound_eq, hfvL]; decide
                obtain ⟨_, hxOk⟩ := ha.inv_app
                have hxWs : (expandLets st.lets x.toExpr).wscopedB d = true := by
                  dsimp only [HExpr.toExpr] at hwsA
                  rw [expandLets_app, Expr.wscopedB, Bool.and_eq_true] at hwsA; exact hwsA.2
                refine ⟨hxOk, NbEExprOk.of_noLet hlW hnoL hcrL, hxWs,
                        by rw [expandLets_of_hHasNoLetFVar _ hlW hnoL]; exact wscopedB_of_fvarBoundDeep_zero d hfvL,
                        fun hde => ?_⟩
                rw [expandLets_of_hHasNoLetFVar _ hlW hnoL, hlE] at hde
                dsimp only [HExpr.toExpr]; rw [expandLets_app, expandLets_const]
                exact .strLitR hsup (by rw [hstc]; exact .app .refl hde)
              · rw [ite_eq_right hcn] at hp; exact nomatch hp
            | cons _ _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
          | _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
        | _ => dsimp only [hMatchStringOfList] at hp; exact nomatch hp
  · rw [ite_eq_right hs]
    exact ⟨hinv, NbERedStep.refl st, fun _ hp => nomatch hp⟩

theorem nbeProjEntryTypeAtClosedRevS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {d : Nat} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {entry : HProjEntry .anon} {us : List Level}
    {targsRev : List (HExpr .anon)} {pe : HExpr .anon}
    (hbodyWf : entry.body.Wf)
    (hbodyCr : entry.body.toExpr.constsResolve (envAt st.taskLimit) = true)
    (hbodyFv : fvarBoundDeep entry.body.toExpr = 0)
    (hpe : NbEExprOk (envAt st.taskLimit) st.lets pe)
    (hpeWs : (expandLets st.lets pe.toExpr).wscopedB d = true)
    (htargs : ∀ a ∈ targsRev, NbEExprOk (envAt st.taskLimit) st.lets a ∧
      (expandLets st.lets a.toExpr).wscopedB d = true) :
    (∀ out st', nbeProjEntryTypeAtClosedRevS entry us targsRev pe st = .ok out st' →
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      expandLets st.lets out.toExpr =
        entry.toProjEntry.typeAt us (targsRev.reverse.map (fun a => expandLets st.lets a.toExpr))
          (expandLets st.lets pe.toExpr) ∧
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') ∧
    (∀ st', nbeProjEntryTypeAtClosedRevS entry us targsRev pe st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  unfold nbeProjEntryTypeAtClosedRevS
  dsimp only
  by_cases hcl : hAllBVarClosed (pe :: targsRev) = true
  · rw [ite_eq_left hcl]
    have hsubsWf : ∀ x ∈ pe :: targsRev, x.Wf := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hpe.1; exact (htargs x hm).1.1
    have hsubsCl := (hAllBVarClosed_iff hsubsWf).mp hcl
    have hsp1 := NbEWorkerState.instLevelParamsS_spec hinv entry.levelParams us hbodyWf
    have hlets1 := st.instLevelParamsS_letsEq entry.levelParams us entry.body
    cases hr1 : st.instLevelParamsS entry.levelParams us entry.body with
    | mk b1 st1 =>
      rw [hr1] at hsp1 hlets1; dsimp only at hsp1 hlets1 ⊢
      have hred1 := NbERedStep.ofLetsEq hsp1.2.2.2 hlets1
      have hsp2 := NbEWorkerState.instListClosedS_spec (d := 0) hsp1.2.2.1 hsp1.1
        (fun x hx => ⟨hsubsWf x hx, hsubsCl x hx⟩)
      have hlets2 := st1.instListClosedS_letsEq b1 (pe :: targsRev) 0
      cases hr2 : st1.instListClosedS b1 (pe :: targsRev) 0 with
      | mk b2 st2 =>
        rw [hr2] at hsp2 hlets2; dsimp only at hsp2 hlets2 ⊢
        have hred2 := NbERedStep.ofLetsEq hsp2.2.2.2 hlets2
        have hfv1 : fvarBoundDeep b1.toExpr = 0 := by
          rw [hsp1.2.1, fvarBoundDeep_instLevelParams, hbodyFv]
        have hno1 : hHasNoLetFVar b1 = true := by
          unfold hHasNoLetFVar; rw [hsp1.1.fvarBound_eq, hfv1]; decide
        have hbel1 : b1.toExpr.letsBelow st.lets.count.toNat :=
          (letsBelow_zero_of_hHasNoLetFVar hsp1.1 hno1).mono (Nat.zero_le _)
        have hsubsBel : ∀ x ∈ pe :: targsRev, x.toExpr.letsBelow st.lets.count.toNat := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact hpe.2.1; exact (htargs x hm).1.2.1
        have hsubsClExp : ∀ y ∈ (pe :: targsRev).map HExpr.toExpr,
            (expandLets st.lets y).bvarBound = 0 ∧ y.bvarBound = 0 := by
          intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact ⟨expandLets_bvarBound_zero hinv.letsInv (hsubsBel x hx) (hsubsCl x hx), hsubsCl x hx⟩
        have hbel2 : b2.toExpr.letsBelow st.lets.count.toNat := by
          rw [hsp2.2.1]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hsubsBel x hx)
            (fun y hy => (hsubsClExp y hy).2) 0 hbel1
        have hto : expandLets st.lets b2.toExpr =
            entry.toProjEntry.typeAt us (targsRev.reverse.map (fun a => expandLets st.lets a.toExpr))
              (expandLets st.lets pe.toExpr) := by
          rw [hsp2.2.1, expandLets_instantiateList hinv.letsInv hsubsClExp,
              expandLets_of_hHasNoLetFVar _ hsp1.1 hno1, hsp1.2.1]
          unfold Ix.Kernel.ProjEntry.typeAt HProjEntry.toProjEntry
          simp only [List.map_cons, List.map_map]
          rw [List.map_reverse, List.reverse_reverse]; rfl
        have hcr1 : (entry.body.toExpr.instantiateLevelParams entry.levelParams us).constsResolve (envAt st.taskLimit) = true := by
          rw [Expr.constsResolve_instantiateLevelParams]; exact hbodyCr
        have hcr2 : (expandLets st.lets b2.toExpr).constsResolve (envAt st.taskLimit) = true := by
          rw [hto]; unfold Ix.Kernel.ProjEntry.typeAt HProjEntry.toProjEntry
          apply constsResolve_instantiateList _ _ 0 hcr1
          intro y hy; simp only [List.mem_cons] at hy
          rcases hy with rfl | hm
          · exact hpe.2.2
          · rw [List.mem_reverse] at hm
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
            exact (htargs a (List.mem_reverse.mp ha)).1.2.2
        have hws2 : (expandLets st.lets b2.toExpr).wscopedB d = true := by
          rw [hto]; unfold Ix.Kernel.ProjEntry.typeAt HProjEntry.toProjEntry
          apply wscopedB_instantiateList 0 (by rw [wscopedB_instLevelParams]; exact wscopedB_of_fvarBoundDeep_zero d hbodyFv)
          intro y hy; simp only [List.mem_cons] at hy
          rcases hy with rfl | hm
          · exact hpeWs
          · rw [List.mem_reverse] at hm
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
            exact (htargs a (List.mem_reverse.mp ha)).2
        exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨⟨hsp2.1, hbel2, hcr2⟩, hws2, hto, hsp2.2.2.1, hred1.trans hred2⟩,
               fun _ h => nomatch h⟩
  · rw [ite_eq_right hcl]
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, NbERedStep.refl _⟩⟩

theorem nbeFlushWhnfPend_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {d : Nat} {pend : List (HExpr .anon)}
    {out : HExpr .anon} {st : NbEWorkerState}
    (_htl : NbETimeline ctxF envAt)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hdLe : d ≤ nbeLetFVarBase)
    (hout : NbEExprOk (envAt st.taskLimit) st.lets out)
    (hwsOut : (expandLets st.lets out.toExpr).wscopedB d = true)
    (hpend : ∀ p ∈ pend, p.Wf ∧ hHasNoLetFVar p = true ∧ d ≤ fvarBoundDeep p.toExpr ∧
      Red (envAt st.taskLimit) (fvarBoundDeep p.toExpr) p.toExpr (expandLets st.lets out.toExpr)) :
    (∀ v st', nbeFlushWhnfPend d pend out st = .ok v st' →
      v = out ∧ NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') ∧
    (∀ st', nbeFlushWhnfPend d pend out st = .err st' → False) := by
  have hfvOut : fvarBoundDeep (expandLets st.lets out.toExpr) ≤ d := fvarBoundDeep_le_of_wscopedB hwsOut
  unfold nbeFlushWhnfPend
  cases pend with
  | nil =>
    exact ⟨fun v st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨rfl, hinv, NbERedStep.refl _⟩, fun _ h => nomatch h⟩
  | cons p0 ps =>
    by_cases hcan : (hHasNoLetFVar out && HExpr.fvarBoundLe d out) = true
    · rw [ite_eq_left hcan]
      simp only [Bool.and_eq_true] at hcan
      have hnoOut := hcan.1
      have hfvO : fvarBoundDeep out.toExpr ≤ d := by
        have hle := hcan.2; unfold HExpr.fvarBoundLe at hle; dsimp only at hle
        rw [← hout.1.fvarBound_eq]
        by_cases h0 : Nat.beq out.fvarBound 0 = true
        · have := Nat.eq_of_beq_eq_true h0; omega
        · rw [ite_eq_right h0] at hle; exact Nat.le_of_ble_eq_true hle
      have hexpOut : expandLets st.lets out.toExpr = out.toExpr :=
        expandLets_of_hHasNoLetFVar st.lets hout.1 hnoOut
      have hwsO : out.toExpr.wscopedB d = true := hexpOut ▸ hwsOut
      have hcrOut : out.toExpr.constsResolve (envAt st.taskLimit) = true := hexpOut ▸ hout.2.2
      have hdl : ∀ k ∈ p0 :: ps, natMax (HExpr.fvarBound k) d < 2 ^ 64 := by
        intro k hk
        obtain ⟨_, hnoK, _, _⟩ := hpend k hk
        have hkb : k.fvarBound ≤ nbeLetFVarBase := Nat.le_of_ble_eq_true hnoK
        unfold natMax; split <;> (unfold nbeLetFVarBase at *; omega)
      have hpC : ∀ k ∈ p0 :: ps, (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true →
          NbERedCrossRel envAt st.taskLimit st.taskCaps k out := by
        intro k hk _
        obtain ⟨hkWf, hnoK, hdleK, hredK⟩ := hpend k hk
        exact ⟨hkWf, hout.1, hnoK, hnoOut, hexpOut ▸ hredK, Nat.le_trans hfvO hdleK,
               wscopedB_mono hdleK hwsO, hcrOut⟩
      have hpT : ∀ k ∈ p0 :: ps, (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false →
          NbERedTaskRel (envAt st.taskLimit) st.lets (natMax (HExpr.fvarBound k) d) k out := by
        intro k hk _
        obtain ⟨hkWf, hnoK, hdleK, hredK⟩ := hpend k hk
        have hmaxEq : natMax (HExpr.fvarBound k) d = fvarBoundDeep k.toExpr := by
          unfold natMax; rw [hkWf.fvarBound_eq]
          by_cases hle : Nat.ble (fvarBoundDeep k.toExpr) d = true
          · rw [ite_eq_left hle]; have := Nat.le_of_ble_eq_true hle; omega
          · rw [ite_eq_right hle]
        rw [hmaxEq]; unfold NbERedTaskRel
        rw [expandLets_of_hHasNoLetFVar _ hkWf hnoK]
        exact ⟨hkWf, hout.1, (letsBelow_zero_of_hHasNoLetFVar hkWf hnoK).mono (Nat.zero_le _),
               hout.2.1, hredK, Nat.le_refl _, Nat.le_trans hfvOut hdleK,
               wscopedB_mono hdleK hwsOut, hout.2.2⟩
      obtain ⟨hi', hst'⟩ := NbEWorkerInv.storeWhnfChain hinv hdl hpC hpT
      have hred : NbERedStep st (st.storeWhnfChain (p0 :: ps) out d) :=
        NbERedStep.ofLetsEq hst' (st.storeWhnfChain_letsEq _ _ _)
      exact ⟨fun v st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨rfl, hi', hred⟩, fun _ h => nomatch h⟩
    · rw [ite_eq_right hcan]
      exact ⟨fun v st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨rfl, hinv, NbERedStep.refl _⟩, fun _ h => nomatch h⟩

/-! ## Section 4: `NbEIotaRecHeadOk` & Master Mutual Soundness `NbERedCoreSound` -/

/-- Well-formed ι-recursor head bundle under `expandLets lts`. -/
def NbEIotaRecHeadOk (env : Env .anon) (lts : NbELetStore) (h : HIotaRecHead .anon) : Prop :=
  env.find? h.recName = some (.recInfo h.cv.toConstantVal h.majorIdx h.ruleParams
    (h.rules.map HRecRule.toRecRule)) ∧
  h.cv.type.Wf ∧ (∀ rl ∈ h.rules, rl.Wf) ∧
  h.args.length = h.majorIdx + 1 ∧
  h.us.length = h.cv.levelParams.length ∧
  (∀ a ∈ h.args, NbEExprOk env lts a)

/-- **Master Mutual Soundness Bundle (`NbERedCoreSound`)** covering all 29 mutual functions of
`IxCK.ConIx.NbERed` at step index `fuel`, proving BOTH `.ok` kernel soundness (under `expandLets`)
AND unconditional `.err` worker-state invariant + `NbERedStep` preservation! -/
structure NbERedCoreSound (ctxF taskCtx : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (lps : List LevelParam) (tLim : Nat) (fuel : Nat) : Prop where
  reduceNat : ∀ d e st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    (expandLets st.lets e.toExpr).wscopedB d = true →
    (∀ opt st', nbeReduceNat fuel taskCtx d e st = .ok opt st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      ∀ out, opt = some out →
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeReduceNat fuel taskCtx d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  iotaRec : ∀ d (h : HIotaRecHead .anon) st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEIotaRecHeadOk (envAt st.taskLimit) st.lets h →
    (∀ a ∈ h.args, (expandLets st.lets a.toExpr).wscopedB d = true) →
    (∀ opt st', nbeIotaRec fuel taskCtx d h st = .ok opt st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      ∀ out, opt = some out →
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d
          (Expr.mkAppN (.const h.recName h.us) (h.args.map (fun a => expandLets st.lets a.toExpr)))
          (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeIotaRec fuel taskCtx d h st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  majorToCtor : ∀ d recName cv mI rP rules major st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    (envAt st.taskLimit).find? recName = some (.recInfo cv mI rP (rules.map HRecRule.toRecRule)) →
    NbEExprOk (envAt st.taskLimit) st.lets major →
    (expandLets st.lets major.toExpr).wscopedB d = true →
    (∀ out st', nbeMajorToCtor fuel taskCtx d rules major st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (expandLets st.lets major.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeMajorToCtor fuel taskCtx d rules major st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  structEtaCertWith : ∀ d a b tb wtb st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    NbEExprOk (envAt st.taskLimit) st.lets wtb →
    (expandLets st.lets a.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (expandLets st.lets wtb.toExpr).wscopedB d = true →
    Infer (envAt st.taskLimit) .io d (expandLets st.lets b.toExpr) tb →
    Red (envAt st.taskLimit) d tb (expandLets st.lets wtb.toExpr) →
    (∀ res st', nbeStructEtaCertWith fuel taskCtx d a b wtb st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
    (∀ st', nbeStructEtaCertWith fuel taskCtx d a b wtb st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  structEtaCertWith_proj : ∀ d a b wtb T us' cvT caps st st', d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    NbEExprOk (envAt st.taskLimit) st.lets wtb →
    (expandLets st.lets a.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (expandLets st.lets wtb.toExpr).wscopedB d = true →
    (expandLets st.lets wtb.toExpr).getAppFn = .const T us' →
    (envAt st.taskLimit).find? T = some (.indInfo cvT caps) →
    Ix.Kernel.towerSlotsAll (envAt st.taskLimit) T caps.etaFields = false →
    nbeStructEtaCertWith fuel taskCtx d a b wtb st = .ok true st' →
    EtaProjCerts (envAt st.taskLimit) d T us' (expandLets st.lets wtb.toExpr).getAppArgs
      (expandLets st.lets b.toExpr) cvT.levelParams (List.range caps.etaFields)
  defEqMaskedNonProof : ∀ d npLo npHi argIdx asRev bsRev st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    (∀ a ∈ asRev, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
    (∀ b ∈ bsRev, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true) →
    (∀ res st', nbeDefEqMaskedNonProof fuel taskCtx d npLo npHi argIdx asRev bsRev st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → asRev.length = bsRev.length ∧
        ∀ (k : Nat) (hka : k < asRev.length) (hkb : k < bsRev.length),
          npMaskShouldCompare npLo npHi (argIdx - k) = true →
          DefEq (envAt st.taskLimit) d
            (expandLets st.lets (asRev[k]'hka).toExpr) (expandLets st.lets (bsRev[k]'hkb).toExpr))) ∧
    (∀ st', nbeDefEqMaskedNonProof fuel taskCtx d npLo npHi argIdx asRev bsRev st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  defEqMaskedProofs : ∀ d npLo npHi argIdx asRev bsRev st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    (∀ a ∈ asRev, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
    (∀ b ∈ bsRev, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true) →
    (∀ res st', nbeDefEqMaskedProofs fuel taskCtx d npLo npHi argIdx asRev bsRev st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → asRev.length = bsRev.length ∧
        ∀ (k : Nat) (hka : k < asRev.length) (hkb : k < bsRev.length),
          npMaskShouldCompare npLo npHi (argIdx - k) = false →
          DefEq (envAt st.taskLimit) d
            (expandLets st.lets (asRev[k]'hka).toExpr) (expandLets st.lets (bsRev[k]'hkb).toExpr))) ∧
    (∀ st', nbeDefEqMaskedProofs fuel taskCtx d npLo npHi argIdx asRev bsRev st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  defEqConstSpineMasked : ∀ d headKey us asRev bsRev st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    (∀ a ∈ asRev, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
    (∀ b ∈ bsRev, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true) →
    (∀ res st', nbeDefEqConstSpineMasked fuel taskCtx d headKey us asRev bsRev st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEqList (envAt st.taskLimit) d
        (asRev.map (fun a => expandLets st.lets a.toExpr))
        (bsRev.map (fun b => expandLets st.lets b.toExpr)))) ∧
    (∀ st', nbeDefEqConstSpineMasked fuel taskCtx d headKey us asRev bsRev st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  defeqCore : ∀ d pi a b st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    (expandLets st.lets a.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (∀ res st', nbeDefEqCore fuel taskCtx d pi a b st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
    (∀ st', nbeDefEqCore fuel taskCtx d pi a b st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  whnfCoreStep : ∀ cheap d e st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    (expandLets st.lets e.toExpr).wscopedB d = true →
    (∀ out st', nbeWhnfCoreStep fuel taskCtx cheap d e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeWhnfCoreStep fuel taskCtx cheap d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  whnfCore : ∀ cheap d e st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    (expandLets st.lets e.toExpr).wscopedB d = true →
    (∀ out st', nbeWhnfCore fuel taskCtx cheap d e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeWhnfCore fuel taskCtx cheap d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferIO : ∀ d e st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    (expandLets st.lets e.toExpr).wscopedB d = true →
    (∀ out st', nbeInferIO fuel taskCtx d e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Infer (envAt st.taskLimit) .io d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeInferIO fuel taskCtx d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferIOStep : ∀ d e st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    (expandLets st.lets e.toExpr).wscopedB d = true →
    (∀ out st', nbeInferIOStep fuel taskCtx d e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Infer (envAt st.taskLimit) .io d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeInferIOStep fuel taskCtx d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  structUnitCert : ∀ d a b st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    (expandLets st.lets a.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (∀ res st', nbeStructUnitCert fuel taskCtx d a b st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
    (∀ st', nbeStructUnitCert fuel taskCtx d a b st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  proofIrrel : ∀ d a b st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    (expandLets st.lets a.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (∀ res st', nbeProofIrrel fuel taskCtx d a b st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
    (∀ st', nbeProofIrrel fuel taskCtx d a b st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  propIrrel : ∀ d a b st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    (expandLets st.lets a.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (∀ res st', nbePropIrrel fuel taskCtx d a b st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
    (∀ st', nbePropIrrel fuel taskCtx d a b st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  stuckIrrel : ∀ d a b st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    (expandLets st.lets a.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (∀ res st', nbeStuckIrrel fuel taskCtx d a b st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
    (∀ st', nbeStuckIrrel fuel taskCtx d a b st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  defeqStuck : ∀ d a' b' st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a' →
    NbEExprOk (envAt st.taskLimit) st.lets b' →
    (expandLets st.lets a'.toExpr).wscopedB d = true →
    (expandLets st.lets b'.toExpr).wscopedB d = true →
    nbeLetHead? st.lets a' = none →
    nbeLetHead? st.lets b' = none →
    (∀ res st', nbeDefEqStuck fuel taskCtx d a' b' st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a'.toExpr) (expandLets st.lets b'.toExpr))) ∧
    (∀ st', nbeDefEqStuck fuel taskCtx d a' b' st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  whnfLoop : ∀ d pend e st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    (expandLets st.lets e.toExpr).wscopedB d = true →
    (∀ p ∈ pend, p.Wf ∧ hHasNoLetFVar p = true ∧ d ≤ fvarBoundDeep p.toExpr ∧
      Red (envAt st.taskLimit) (fvarBoundDeep p.toExpr) p.toExpr (expandLets st.lets e.toExpr)) →
    (∀ out st', nbeWhnfLoop fuel taskCtx d pend e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeWhnfLoop fuel taskCtx d pend e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  whnf : ∀ d e st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    (expandLets st.lets e.toExpr).wscopedB d = true →
    (∀ out st', nbeWhnf fuel taskCtx d e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeWhnf fuel taskCtx d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  iotaCertsSpine : ∀ d lic tySpine subsRev args st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets tySpine →
    (expandLets st.lets tySpine.toExpr).wscopedB d = true →
    (∀ s ∈ subsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
    (∀ a ∈ args, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
    hAllBVarClosed subsRev = true →
    (∀ res st', nbeIotaCertsSpine fuel taskCtx d lic tySpine subsRev args st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → Certs (envAt st.taskLimit) d lic
        ((expandLets st.lets tySpine.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
        (args.map (fun a => expandLets st.lets a.toExpr)))) ∧
    (∀ st', nbeIotaCertsSpine fuel taskCtx d lic tySpine subsRev args st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  structEtaProjCerts : ∀ d T us' targs b lpsT idxs st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    ((envAt st.taskLimit).find? T).isSome = true →
    (∀ a ∈ targs, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (∀ res st', nbeStructEtaProjCerts fuel taskCtx d T us' targs b lpsT idxs st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → EtaProjCerts (envAt st.taskLimit) d T us'
        (targs.map (fun a => expandLets st.lets a.toExpr)) (expandLets st.lets b.toExpr) lpsT idxs)) ∧
    (∀ st', nbeStructEtaProjCerts fuel taskCtx d T us' targs b lpsT idxs st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  etaCert : ∀ d ty₁ body₁ m₁ b st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets ty₁ →
    NbEExprOk (envAt st.taskLimit) st.lets body₁ →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    (expandLets st.lets ty₁.toExpr).wscopedB d = true →
    (expandLets st.lets body₁.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (∀ res st', nbeEtaCert fuel taskCtx d ty₁ body₁ m₁ b st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d
        (.lam (expandLets st.lets ty₁.toExpr) (expandLets st.lets body₁.toExpr) m₁)
        (expandLets st.lets b.toExpr))) ∧
    (∀ st', nbeEtaCert fuel taskCtx d ty₁ body₁ m₁ b st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  defEqList : ∀ d as bs st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    (∀ a ∈ as, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
    (∀ b ∈ bs, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true) →
    (∀ res st', nbeDefEqList fuel taskCtx d as bs st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEqList (envAt st.taskLimit) d
        (as.map (fun a => expandLets st.lets a.toExpr))
        (bs.map (fun b => expandLets st.lets b.toExpr)))) ∧
    (∀ st', nbeDefEqList fuel taskCtx d as bs st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  defeq : ∀ d pi a b st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    (expandLets st.lets a.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (∀ res st', nbeDefEq fuel taskCtx d pi a b st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
    (∀ st', nbeDefEq fuel taskCtx d pi a b st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  whnfBetaSpine : ∀ cheap d e subsRev args st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    (expandLets st.lets e.toExpr).wscopedB d = true →
    (∀ s ∈ subsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
    (∀ a ∈ args, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
    hAllBVarClosed subsRev = true →
    (∀ out st', nbeWhnfBetaSpine fuel taskCtx cheap d e subsRev args st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d
        (Expr.mkAppN ((expandLets st.lets e.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                     (args.map (fun a => expandLets st.lets a.toExpr)))
        (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeWhnfBetaSpine fuel taskCtx cheap d e subsRev args st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferIOAppSpine : ∀ d f tySpine subsRev args st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets tySpine →
    (expandLets st.lets tySpine.toExpr).wscopedB d = true →
    (∀ s ∈ subsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
    (∀ a ∈ args, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
    hAllBVarClosed subsRev = true →
    Infer (envAt st.taskLimit) .io d f
      ((expandLets st.lets tySpine.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0) →
    (∀ out st', nbeInferIOAppSpine fuel taskCtx d tySpine subsRev args st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Infer (envAt st.taskLimit) .io d
        (Expr.mkAppN f (args.map (fun a => expandLets st.lets a.toExpr)))
        (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeInferIOAppSpine fuel taskCtx d tySpine subsRev args st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferIOForallTele : ∀ d e fvsRev st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    (expandLets st.lets e.toExpr).wscopedB d = true →
    (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
    hAllBVarClosed fvsRev = true →
    (∀ u pw st', nbeInferIOForallTele fuel taskCtx d e fvsRev st = .ok u pw st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      pw = Level.zeronessOf u ∧
      ∃ sb, Infer (envAt st.taskLimit) .io d
        ((expandLets st.lets e.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0) sb ∧
        Red (envAt st.taskLimit) d sb (.sort u)) ∧
    (∀ st', nbeInferIOForallTele fuel taskCtx d e fvsRev st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferIOLamTele : ∀ baseDepth k e fvsRev st, baseDepth + k ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets e →
    hHasNoLetFVar e = true →
    (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
      (expandLets st.lets s.toExpr).wscopedB (baseDepth + k) = true) →
    fvsRev.length = k →
    Ix.Kernel.IsFvarChain baseDepth (fvsRev.map (fun s => expandLets st.lets s.toExpr)) →
    e.toExpr.wscopedB baseDepth = true → e.toExpr.bvarBound ≤ k →
    (∀ res st', nbeInferIOLamTele fuel taskCtx baseDepth k e fvsRev st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets res ∧
      (expandLets st.lets res.toExpr).wscopedB baseDepth = true ∧
      ∃ rawTy, Infer (envAt st.taskLimit) .io (baseDepth + k)
        (e.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0) rawTy ∧
        expandLets st.lets res.toExpr = rawTy.abstractRange baseDepth k 0) ∧
    (∀ st', nbeInferIOLamTele fuel taskCtx baseDepth k e fvsRev st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  defeqTele : ∀ d isForall a b fvsRev st, d ≤ nbeLetFVarBase →
    NbEWorkerInv ctxF envAt lps st →
    st.taskLimit = UInt32.ofNat tLim →
    NbEExprOk (envAt st.taskLimit) st.lets a →
    NbEExprOk (envAt st.taskLimit) st.lets b →
    (expandLets st.lets a.toExpr).wscopedB d = true →
    (expandLets st.lets b.toExpr).wscopedB d = true →
    (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
    hAllBVarClosed fvsRev = true →
    (∀ res st', nbeDefEqTele fuel taskCtx d isForall a b fvsRev st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d
        ((expandLets st.lets a.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
        ((expandLets st.lets b.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0))) ∧
    (∀ st', nbeDefEqTele fuel taskCtx d isForall a b fvsRev st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')

theorem nbeRedCore_zero (ctxF taskCtx : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (lps : List LevelParam) (tLim : Nat) :
    NbERedCoreSound ctxF taskCtx envAt lps tLim 0 where
  reduceNat _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  iotaRec _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  majorToCtor _ _ _ _ _ _ _ st _ hi _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  structEtaCertWith _ _ _ _ _ st _ hi _ _ _ _ _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  structEtaCertWith_proj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := nomatch h
  defEqMaskedNonProof _ _ _ _ _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  defEqMaskedProofs _ _ _ _ _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  defEqConstSpineMasked _ _ _ _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  defeqCore _ _ _ _ st _ hi _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  whnfCoreStep _ _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  whnfCore _ _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  inferIO _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  inferIOStep _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  structUnitCert _ _ _ st _ hi _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  proofIrrel _ _ _ st _ hi _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  propIrrel _ _ _ st _ hi _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  stuckIrrel _ _ _ st _ hi _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  defeqStuck _ _ _ st _ hi _ _ _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  whnfLoop _ _ _ st _ hi _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  whnf _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  iotaCertsSpine _ _ _ _ _ st _ hi _ _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  structEtaProjCerts _ _ _ _ _ _ _ st _ hi _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  etaCert _ _ _ _ _ st _ hi _ _ _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  defEqList _ _ _ st _ hi _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  defeq _ _ _ _ st _ hi _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  whnfBetaSpine _ _ _ _ _ st _ hi _ _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  inferIOAppSpine _ _ _ _ _ st _ hi _ _ _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  inferIOForallTele _ _ _ st _ hi _ _ _ _ _ := ⟨(fun _ _ _ h => nomatch h), fun _ h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  inferIOLamTele _ _ _ _ st _ hi _ _ _ _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩
  defeqTele _ _ _ _ _ st _ hi _ _ _ _ _ _ _ := ⟨(fun _ _ h => nomatch h), fun _ h => by obtain rfl := NbEBoolRes.err.inj h.symm; exact ⟨hi, .refl _⟩⟩

end Ix.ConIx.Verify
