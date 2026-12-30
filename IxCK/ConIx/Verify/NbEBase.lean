module

public import IxCK.ConIx.Verify.NbELets
public import IxCK.Kernel.Verify.Native
import all IxCK.Kernel.Verify.NativeTypes

@[expose] public section

/-!
# Per-Cache Soundness Invariants & Master `NbEWorkerInv` (`IxCK.ConIx.Verify.NbEBase`)

Layer 2 of the formal ZFC model soundness proof for the zero-translation `Ix 0.7`
NbE + Proof-Blanking engine (`NbECache.lean`, `NbERed.lean`, `NbE.lean`):
1. `NbETimeline` (fixed environment timeline `envAt : UInt32 → Env .anon` over final `ctxF`)
   and `NbETaskCtx` (per-task `FinalHEnvAgree` + `HEnvAgree` + `EnvWF` + `RecCtorsResolved` +
   `NatOpGuardInv` bundle matching `cfTaskCtx`).
2. Soundness invariants for all 6 cache map types (`NbEExprMap`, `NbEPosDefEqMap`,
   `NbEUnannInferMap`, `NbEAnnotInferMap`, `NbELvlEquivMap`, `NbEConstInstMap`)
   proving the disjoint 2-epoch split (`curEpoch ∈ [1, 0x7FFFFFFF]` cross-task vs
   `taskEpoch ∈ [0x80000001, 0xFFFFFFFF]` task-local) sound!
3. Persistent cross-task `NbECrossOnlyInv` (completely independent of per-task `lps`/`tLim`)
   and active per-task `NbEWorkerInv`, with `init`, `beginTask` (O(1) task-local invalidation),
   `toCrossOnly`, `pushLet_inv`, all cache setter preservation lemmas, and high-level hit-lifting
   lemmas (`redCache_hit`, `inferCache_hit`, `defeqCache_hit`, `inferUnann_hit`, `annotInfer_hit`).
4. Complete specs for all linear `SubstMemo` / `InternCache` wrappers on `NbEWorkerState`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.Kernel (Key Role Level LevelParam Literal BinderMeta PropWhen ReducibilityHint
  Expr ConstantVal ConstantInfo Env EnvExt StoreClosed EnvWF
  HExpr HConstantVal HConstInfo HRecRule HProjTable HProjEntry FinalHEnv
  SubstMemo InternCache CheckCache FinalHEnvAgree HEnvAgree
  RecCtorsResolved NatOpGuardInv
  hexprEqFO levelEqFO levelListEqFO fvarBoundDeep exprMaxLevelParamFO
  hIsSmallMeta hInst1 hInstListClosed hInst1MemoGo hInstListClosedMemoGo
  hInstLevelParamsGo hInstLevelParamsMemoGo hAbstract1Go hAbstract1MemoGo
  hAbstractRangeGo hAbstractRangeMemoGo
  hFvarTypesWscopedMemoGo hFvarTypesWscopedListMemoGo
  hCollectFvarLeavesMemoGo hCheckFvarLeavesInMemoGo hCheckFvarLeavesListMemoGo
  hInstBVarList hListNthOpt
  hInst1_spec hInst1MemoGo_spec hInstListClosed_spec hInstListClosedMemoGo_spec
  hInstArrClosedMemoGo_spec hInstArrRevRangeGo_spec hInstArrRevRangeMemoGo_spec
  hInstLevelParamsGo_spec hInstLevelParamsMemoGo_spec
  hAbstract1Go_spec hAbstract1MemoGo_spec hAbstractRangeGo_spec hAbstractRangeMemoGo_spec
  hFvarTypesWscopedMemoGo_sound hCollectFvarLeavesMemoGo_sound hCheckFvarLeavesInMemoGo_sound
  hInstBVarList_eq_nthOpt hListNthOpt_wf instantiateList_bvar_closed
  instantiateList_bvar_arr_range_closed array_getD_range_eq
  expr_instantiateList_singleton expr_instLevelParams_of_maxLP_zero
  wscopedB_of_fvarBoundDeep_and_types fvarLeaves_empty_of_zero
  hexprEqFO_toExpr levelEqFO_eq levelListEqFO_eq
  fvarsBelow_of_fvarRange_le)
open Ix.Kernel.Rules (Grade Red DefEq Infer Annot)
open Ix.ConIx

local instance (priority := high) instBEqU8NbEB : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbEB : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbEB : BEq UInt64 := ⟨beqU64⟩

/-! ## Section 1: `NbETimeline` & Per-Task `NbETaskCtx` -/

/-- Fixed monotone environment timeline `envAt : UInt32 → Env .anon` over final `ctxF`
(instantiated in `CfkFastSound.lean` directly with `ctxF = gFinal.ctx` and
`envAt = cfkEnvAtOfCtx gFinal.ctx`!). -/
structure NbETimeline (ctxF : FinalHEnv .anon) (envAt : UInt32 → Env .anon) : Prop where
  slotUnique  : ∀ k₁ k₂ p₁ p₂,
    ctxF.findSlot? k₁ = some p₁ → ctxF.findSlot? k₂ = some p₂ → p₁.1 = p₂.1 → k₁ = k₂
  mono        : ∀ {a b : UInt32}, a.toNat ≤ b.toNat → EnvExt (envAt a) (envAt b)
  storeClosed : ∀ lim : UInt32, StoreClosed (envAt lim)

/-- Per-task environment agreement bundle for `taskCtx = cfTaskCtx ctxF envNatOpCount t`
at `env = envAt (UInt32.ofNat tLim)`. Bridges directly into `NativeCore.lean`! -/
structure NbETaskCtx (ctxF taskCtx : FinalHEnv .anon) (env : Env .anon) (tLim : Nat) : Prop where
  slotEq     : ∀ k, taskCtx.findSlot? k = ctxF.findSlot? k
  agree      : FinalHEnvAgree env taskCtx
  idxAgree   : ∀ k, (taskCtx.indexedFind? tLim k).map HConstInfo.toConstInfo = env.find? k
  envWF      : EnvWF env
  recCtors   : RecCtorsResolved env
  natOpGuard : taskCtx.natOps = true → NatOpGuardInv env

theorem NbETaskCtx.find?_eq_findSlot? {taskCtx : FinalHEnv .anon}
    {k : Key .anon} {slot : UInt32} {hci : HConstInfo .anon}
    (hfs : taskCtx.findSlot? k = some (slot, hci)) :
    taskCtx.find? k = some hci := by
  rw [FinalHEnv.find?_eq, hfs]; rfl

theorem NbETaskCtx.findSlot_of_le_limit {ctxF taskCtx : FinalHEnv .anon} {env : Env .anon}
    {tLim : Nat} (htc : NbETaskCtx ctxF taskCtx env tLim)
    {k : Key .anon} {slot : UInt32} {hci : HConstInfo .anon}
    (hfs : taskCtx.findSlot? k = some (slot, hci)) (hle : slot.toNat ≤ tLim) :
    env.find? k = some hci.toConstInfo ∧ hci.Wf := by
  have hag := htc.idxAgree k
  unfold FinalHEnv.indexedFind? at hag
  rw [hfs] at hag; dsimp only at hag
  rw [ite_eq_left (Nat.ble_eq_true_of_le hle)] at hag
  have hf : env.find? k = some hci.toConstInfo := hag.symm
  have hwf := htc.agree.find_wf (by rw [hf]; rfl) (NbETaskCtx.find?_eq_findSlot? hfs)
  exact ⟨hf, hwf⟩

theorem NbETaskCtx.findSlot_of_isSome {ctxF taskCtx : FinalHEnv .anon} {env : Env .anon}
    {tLim : Nat} (htc : NbETaskCtx ctxF taskCtx env tLim)
    {k : Key .anon} {slot : UInt32} {hci : HConstInfo .anon}
    (hfs : taskCtx.findSlot? k = some (slot, hci))
    (his : (env.find? k).isSome = true) :
    env.find? k = some hci.toConstInfo ∧ hci.Wf := by
  obtain ⟨hci0, hcf0, hwf0, hto0⟩ := htc.agree.find_of_isSome his
  have hcf := NbETaskCtx.find?_eq_findSlot? hfs
  rw [hcf] at hcf0
  obtain rfl := Option.some.inj hcf0
  cases hfe : env.find? k with
  | none => rw [hfe] at his; exact nomatch his
  | some ci => rw [hfe] at hto0; exact ⟨by simp [hto0], hwf0⟩

theorem NbETaskCtx.hasAt_isSome {ctxF taskCtx : FinalHEnv .anon} {env : Env .anon}
    {tLim : Nat} (htc : NbETaskCtx ctxF taskCtx env tLim)
    {k : Key .anon} (h : taskCtx.hasAt tLim k = true) :
    (env.find? k).isSome = true := by
  rw [← htc.idxAgree k]
  unfold FinalHEnv.hasAt at h
  unfold FinalHEnv.indexedFind? FinalHEnv.findSlot?
  cases k with
  | role r =>
    dsimp only at h ⊢
    cases hg : taskCtx.roles.getD r.toIdx none with
    | none => rw [hg] at h; exact nomatch h
    | some p => rw [hg] at h; dsimp only at h ⊢; rw [ite_eq_left h]; rfl
  | id _ | aux _ =>
    dsimp only at h ⊢
    rw [Ix.Kernel.KeyTable.hasWithin_eq] at h
    cases hfs : taskCtx.table.findSlot? _ with
    | none => rw [hfs] at h; exact nomatch h
    | some p =>
      rw [hfs] at h; dsimp only at h ⊢
      rw [ite_eq_left h]; rfl

/-! ## Section 2: Per-Cache Soundness Invariants (2-Epoch Split!) -/

/-- Disjoint 2-epoch invariant for `NbEExprMap` (`whnfC`, `whnfCoreC`, `whnfCoreCheapC`,
`inferC`, `inferIOC`). Cross-task entries live at `curEpoch ∈ [1, 0x7FFFFFFF]` and task-local
entries live at `taskEpoch ∈ [0x80000001, 0xFFFFFFFF]`! -/
def _root_.Ix.ConIx.NbEExprMap.Sound (curEpoch taskEpoch : UInt32)
    (PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop)
    (PTask  : Nat → HExpr .anon → HExpr .anon → Prop)
    (m : NbEExprMap) : Prop :=
  m.tags.size = m.metas.size ∧ m.metas.size = m.keys.size ∧ m.keys.size = m.vals.size ∧
  ∀ i, let tag := m.tags.getD i (0 : UInt64)
       let ep := (tag >>> (32 : UInt64)).toUInt32
       let mt := m.metas.getD i (0 : UInt64)
       let k  := m.keys.getD i HExpr.dummy
       let v  := m.vals.getD i HExpr.dummy
       (ep = curEpoch → PCross (mt >>> (32 : UInt64)).toUInt32 mt.toUInt32 k v) ∧
       (ep = taskEpoch → PTask mt.toNat k v) ∧
       (ep.toNat ≤ curEpoch.toNat ∨ (0x80000001 ≤ ep.toNat ∧ ep.toNat ≤ taskEpoch.toNat))

theorem NbEExprMap.empty_sound (cap : Nat) (curEpoch taskEpoch : UInt32)
    (hc : ValidCrossEpoch curEpoch) (ht : ValidTaskEpoch taskEpoch)
    (PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop)
    (PTask  : Nat → HExpr .anon → HExpr .anon → Prop) :
    (NbEExprMap.empty cap).Sound curEpoch taskEpoch PCross PTask := by
  unfold NbEExprMap.empty NbEExprMap.Sound
  dsimp only
  refine ⟨by rw [nbe_mkFill64_size], by rw [nbe_mkFill64_size, nbeMkFillHExpr_size],
          by rw [nbeMkFillHExpr_size], fun i => ?_⟩
  rw [mkFill64_getD_zero]
  have h0 : (((0 : UInt64) >>> (32 : UInt64)).toUInt32) = (0 : UInt32) := by decide
  rw [h0]
  exact ⟨fun he => absurd he.symm (validCrossEpoch_ne_zero hc),
         fun he => absurd he.symm (validTaskEpoch_ne_zero ht),
         Or.inl (Nat.zero_le _)⟩

theorem NbEExprMap.clearStamps_sound {m : NbEExprMap} {curEp te curEp' te' : UInt32}
    {PCross PCross' : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask PTask' : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    (hc' : ValidCrossEpoch curEp') (ht' : ValidTaskEpoch te') :
    m.clearStamps.Sound curEp' te' PCross' PTask' := by
  rcases m with ⟨ts, ms, ks, vs, msk, clk⟩
  obtain ⟨h1, h2, h3, _⟩ := hs
  unfold NbEExprMap.clearStamps NbEExprMap.Sound
  dsimp only at h1 h2 h3 ⊢
  refine ⟨by rw [nbe_mkFill64_size, h1], h2, h3, fun i => ?_⟩
  rw [mkFill64_getD_zero]
  have h0 : (((0 : UInt64) >>> (32 : UInt64)).toUInt32) = (0 : UInt32) := by decide
  rw [h0]
  exact ⟨fun he => absurd he.symm (validCrossEpoch_ne_zero hc'),
         fun he => absurd he.symm (validTaskEpoch_ne_zero ht'),
         Or.inl (Nat.zero_le _)⟩

theorem NbEExprMap.advanceTask_sound {m : NbEExprMap} {curEp te te' : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask PTask' : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    (hc : ValidCrossEpoch curEp) (ht : ValidTaskEpoch te) (hlt : te.toNat < te'.toNat) :
    m.Sound curEp te' PCross PTask' := by
  obtain ⟨h1, h2, h3, hall⟩ := hs
  refine ⟨h1, h2, h3, fun i => ?_⟩
  obtain ⟨hC, _, hB⟩ := hall i
  refine ⟨hC, fun hEq => ?_, ?_⟩
  · exfalso
    unfold ValidCrossEpoch at hc; unfold ValidTaskEpoch at ht
    obtain ⟨_, hc2⟩ := hc; obtain ⟨ht1, _⟩ := ht
    rcases hB with hle1 | ⟨_, hle2⟩
    · have := congrArg UInt32.toNat hEq; omega
    · have := congrArg UInt32.toNat hEq; omega
  · rcases hB with hle1 | ⟨hge, hle2⟩
    · exact Or.inl hle1
    · exact Or.inr ⟨hge, Nat.le_trans hle2 (Nat.le_of_lt hlt)⟩

theorem NbEExprMap.monoTask {m : NbEExprMap} {curEp te : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask PTask' : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    (himp : ∀ d k v, PTask d k v → PTask' d k v) :
    m.Sound curEp te PCross PTask' :=
  ⟨hs.1, hs.2.1, hs.2.2.1, fun i => ⟨(hs.2.2.2 i).1, fun h => himp _ _ _ ((hs.2.2.2 i).2.1 h), (hs.2.2.2 i).2.2⟩⟩

private theorem nbe_isCrossSizeM_eq (m : UInt64) :
    ((m &&& (0x0800000000000000 : UInt64)) == (0 : UInt64)) = hIsCrossCacheSize m := rfl

private theorem nbe_packEpochHashM_eq (ep : UInt32) (h : UInt64) :
    ((ep.toUInt64 <<< (32 : UInt64)) |||
      ((h >>> (32 : UInt64)) ^^^ (h &&& (0xFFFFFFFF : UInt64)))) =
    packEpochHash ep h := rfl

private theorem nbe_packLimCapsM_eq (lim caps : UInt32) :
    ((lim.toUInt64 <<< (32 : UInt64)) ||| caps.toUInt64) =
    packLimCaps lim caps := rfl

private theorem nbe_limCapsOkM_eq (meta64 : UInt64) (tl tc : UInt32) :
    (Nat.ble ((meta64 >>> (32 : UInt64)).toUInt32.toNat) tl.toNat &&
      ((meta64.toUInt32 &&& tc) == meta64.toUInt32)) =
    limCapsOk meta64 tl tc := rfl

private theorem nbe_setBase2M_eq (h : UInt64) (msk : UInt32) :
    (((h.toUInt32 &&& msk) &&& (0xFFFFFFFE : UInt32)).toNat) =
    setBase2 h msk := rfl

private theorem nbe_u64LeM_eq (a b : UInt64) :
    Nat.ble a.toNat b.toNat = u64Le a b := rfl

theorem NbEExprMap.get?_sound {m : NbEExprMap} {curEp te taskLim taskCaps : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    {k v : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hget : m.get? k depth curEp te taskLim taskCaps = some v) :
    if hIsCrossCacheSize k.metaW && hHasNoLetFVar k then
      ∃ k0 rl ec, k0.toExpr = k.toExpr ∧ rl.toNat ≤ taskLim.toNat ∧
        nbeCapsOk ec taskCaps = true ∧ PCross rl ec k0 v
    else
      ∃ k0 reqD, k0.toExpr = k.toExpr ∧ reqD ≤ depth ∧ PTask reqD k0 v := by
  unfold NbEExprMap.get? at hget
  simp only [nbe_isCrossSizeM_eq, nbe_packEpochHashM_eq, nbe_limCapsOkM_eq, nbe_setBase2M_eq, nbe_u64LeM_eq,
    nbe_u64_or_zero, nbe_u32_or_zero] at hget
  by_cases hcr : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true
  · simp only [hcr, ↓reduceIte] at hget ⊢
    have hlane : ∀ idx,
        (m.tags.getD idx (0 : UInt64) == packEpochHash curEp k.hash) = true →
        limCapsOk (m.metas.getD idx (0 : UInt64)) taskLim taskCaps = true →
        hexprEqFO (m.keys.getD idx HExpr.dummy) k = true →
        ∃ k0 rl ec, k0.toExpr = k.toExpr ∧ rl.toNat ≤ taskLim.toNat ∧
          nbeCapsOk ec taskCaps = true ∧ PCross rl ec k0 (m.vals.getD idx HExpr.dummy) := by
      intro idx htag hmeta hkeq
      have hepEq : ((m.tags.getD idx (0 : UInt64)) >>> (32 : UInt64)).toUInt32 = curEp := by
        rw [(beqU64_iff _ _).mp htag, packEpochHash_hi]
      unfold limCapsOk at hmeta; rw [Bool.and_eq_true] at hmeta
      exact ⟨m.keys.getD idx HExpr.dummy,
             ((m.metas.getD idx (0 : UInt64)) >>> (32 : UInt64)).toUInt32,
             (m.metas.getD idx (0 : UInt64)).toUInt32,
             hexprEqFO_toExpr hkeq, (u32Le_iff _ _).mp hmeta.1, hmeta.2, (hs.2.2.2 idx).1 hepEq⟩
    let base := setBase2 k.hash m.mask
    by_cases hc0 : ((m.tags.getD base (0 : UInt64) == packEpochHash curEp k.hash &&
        limCapsOk (m.metas.getD base (0 : UInt64)) taskLim taskCaps) &&
        hexprEqFO (m.keys.getD base HExpr.dummy) k) = true
    · rw [ite_eq_left hc0] at hget; cases hget
      simp only [Bool.and_eq_true] at hc0; exact hlane base hc0.1.1 hc0.1.2 hc0.2
    · rw [ite_eq_right hc0] at hget
      by_cases hc1 : ((m.tags.getD (base + 1) (0 : UInt64) == packEpochHash curEp k.hash &&
          limCapsOk (m.metas.getD (base + 1) (0 : UInt64)) taskLim taskCaps) &&
          hexprEqFO (m.keys.getD (base + 1) HExpr.dummy) k) = true
      · rw [ite_eq_left hc1] at hget; cases hget
        simp only [Bool.and_eq_true] at hc1; exact hlane (base + 1) hc1.1.1 hc1.1.2 hc1.2
      · rw [ite_eq_right hc1] at hget; exact nomatch hget
  · have hcrf : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false := Bool.eq_false_iff.mpr hcr
    simp only [hcrf, Bool.false_eq_true, ↓reduceIte] at hget ⊢
    have hlane : ∀ idx,
        (m.tags.getD idx (0 : UInt64) == packEpochHash te k.hash) = true →
        u64Le (m.metas.getD idx (0 : UInt64)) depth.toUInt64 = true →
        hexprEqFO (m.keys.getD idx HExpr.dummy) k = true →
        ∃ k0 reqD, k0.toExpr = k.toExpr ∧ reqD ≤ depth ∧ PTask reqD k0 (m.vals.getD idx HExpr.dummy) := by
      intro idx htag hmeta hkeq
      have hepEq : ((m.tags.getD idx (0 : UInt64)) >>> (32 : UInt64)).toUInt32 = te := by
        rw [(beqU64_iff _ _).mp htag, packEpochHash_hi]
      have hle := (u64Le_iff _ _).mp hmeta
      have hdEq : depth.toUInt64.toNat = depth := by simp [Nat.mod_eq_of_lt hdLt]
      rw [hdEq] at hle
      exact ⟨m.keys.getD idx HExpr.dummy, (m.metas.getD idx (0 : UInt64)).toNat,
             hexprEqFO_toExpr hkeq, hle, (hs.2.2.2 idx).2.1 hepEq⟩
    let base := setBase2 k.hash m.mask
    by_cases hc0 : ((m.tags.getD base (0 : UInt64) == packEpochHash te k.hash &&
        u64Le (m.metas.getD base (0 : UInt64)) depth.toUInt64) &&
        hexprEqFO (m.keys.getD base HExpr.dummy) k) = true
    · rw [ite_eq_left hc0] at hget; cases hget
      simp only [Bool.and_eq_true] at hc0; exact hlane base hc0.1.1 hc0.1.2 hc0.2
    · rw [ite_eq_right hc0] at hget
      by_cases hc1 : ((m.tags.getD (base + 1) (0 : UInt64) == packEpochHash te k.hash &&
          u64Le (m.metas.getD (base + 1) (0 : UInt64)) depth.toUInt64) &&
          hexprEqFO (m.keys.getD (base + 1) HExpr.dummy) k) = true
      · rw [ite_eq_left hc1] at hget; cases hget
        simp only [Bool.and_eq_true] at hc1; exact hlane (base + 1) hc1.1.1 hc1.1.2 hc1.2
      · rw [ite_eq_right hc1] at hget; exact nomatch hget

private theorem NbEExprMap.setSlot_sound
    {ts ms : Array UInt64} {ks vs : Array (HExpr .anon)} {msk clk clk' : UInt32}
    {curEp te : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : NbEExprMap.Sound curEp te PCross PTask ⟨ts, ms, ks, vs, msk, clk⟩)
    (idx : Nat) (want meta64 : UInt64) (k v : HExpr .anon)
    (hEntry :
      let ep' := (want >>> (32 : UInt64)).toUInt32
      (ep' = curEp → PCross (meta64 >>> (32 : UInt64)).toUInt32 meta64.toUInt32 k v) ∧
      (ep' = te → PTask meta64.toNat k v) ∧
      (ep'.toNat ≤ curEp.toNat ∨ (0x80000001 ≤ ep'.toNat ∧ ep'.toNat ≤ te.toNat))) :
    NbEExprMap.Sound curEp te PCross PTask
      ⟨ts.setIfInBounds idx want, ms.setIfInBounds idx meta64,
       ks.setIfInBounds idx k, vs.setIfInBounds idx v, msk, clk'⟩ := by
  obtain ⟨h1, h2, h3, hall⟩ := hs
  refine ⟨by simp [h1], by simp [h2], by simp [h3], fun i => ?_⟩
  by_cases hlt : idx < ts.size
  · by_cases hi : i = idx
    · subst hi
      rw [Ix.Kernel.array_getD_setIfInBounds_eq ts hlt,
          Ix.Kernel.array_getD_setIfInBounds_eq ms (h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq ks (h2 ▸ h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq vs (h3 ▸ h2 ▸ h1 ▸ hlt)]
      exact hEntry
    · rw [Ix.Kernel.array_getD_setIfInBounds_ne ts hi,
          Ix.Kernel.array_getD_setIfInBounds_ne ms hi,
          Ix.Kernel.array_getD_setIfInBounds_ne ks hi,
          Ix.Kernel.array_getD_setIfInBounds_ne vs hi]
      exact hall i
  · have hge : ts.size ≤ idx := Nat.le_of_not_lt hlt
    rw [Ix.Kernel.array_getD_setIfInBounds_of_ge ts hge,
        Ix.Kernel.array_getD_setIfInBounds_of_ge ms (h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge ks (h2 ▸ h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge vs (h3 ▸ h2 ▸ h1 ▸ hge)]
    exact hall i

theorem NbEExprMap.insert_sound {m : NbEExprMap} {curEp te reqLim taskCaps : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    (hc : ValidCrossEpoch curEp) (ht : ValidTaskEpoch te)
    {k v : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hPC : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true → PCross reqLim taskCaps k v)
    (hPT : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false → PTask depth k v) :
    (m.insert k v depth reqLim taskCaps curEp te).Sound curEp te PCross PTask := by
  rcases m with ⟨ts, ms, ks, vs, msk, clk⟩
  unfold NbEExprMap.insert
  simp only [nbe_isCrossSizeM_eq, nbe_packEpochHashM_eq, nbe_packLimCapsM_eq, nbe_setBase2M_eq,
    nbe_u64_or_zero, nbe_u32_or_zero]
  apply NbEExprMap.setSlot_sound hs
  dsimp only
  rw [packEpochHash_hi]
  by_cases hcr : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true
  · rw [ite_eq_left hcr, ite_eq_left hcr]
    have hne : curEp ≠ te := crossEpoch_ne_taskEpoch hc ht
    rw [packLimCaps_hi, packLimCaps_lo]
    exact ⟨fun _ => hPC hcr, fun heq => absurd heq hne, Or.inl (Nat.le_refl _)⟩
  · have hcrf : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false := Bool.eq_false_iff.mpr hcr
    rw [ite_eq_right hcr, ite_eq_right hcr]
    have hne : te ≠ curEp := (crossEpoch_ne_taskEpoch hc ht).symm
    have hdEq : depth.toUInt64.toNat = depth := by simp [Nat.mod_eq_of_lt hdLt]
    unfold ValidTaskEpoch at ht; obtain ⟨ht1, _⟩ := ht
    rw [hdEq]
    exact ⟨fun heq => absurd heq hne, fun _ => hPT hcrf, Or.inr ⟨ht1, Nat.le_refl _⟩⟩

/-- Disjoint 2-epoch invariant for `NbEPosDefEqMap` (`defeqC`). -/
def _root_.Ix.ConIx.NbEPosDefEqMap.Sound (curEpoch taskEpoch : UInt32)
    (PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop)
    (PTask  : Nat → HExpr .anon → HExpr .anon → Prop)
    (m : NbEPosDefEqMap) : Prop :=
  m.tags.size = m.metas.size ∧ m.metas.size = m.lhs.size ∧ m.lhs.size = m.rhs.size ∧
  ∀ i, let tag := m.tags.getD i (0 : UInt64)
       let ep := (tag >>> (32 : UInt64)).toUInt32
       let mt := m.metas.getD i (0 : UInt64)
       let l  := m.lhs.getD i HExpr.dummy
       let r  := m.rhs.getD i HExpr.dummy
       (ep = curEpoch → PCross (mt >>> (32 : UInt64)).toUInt32 mt.toUInt32 l r) ∧
       (ep = taskEpoch → PTask mt.toNat l r) ∧
       (ep.toNat ≤ curEpoch.toNat ∨ (0x80000001 ≤ ep.toNat ∧ ep.toNat ≤ taskEpoch.toNat))

theorem NbEPosDefEqMap.empty_sound (cap : Nat) (curEp te : UInt32)
    (hc : ValidCrossEpoch curEp) (ht : ValidTaskEpoch te)
    (PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop)
    (PTask  : Nat → HExpr .anon → HExpr .anon → Prop) :
    (NbEPosDefEqMap.empty cap).Sound curEp te PCross PTask := by
  unfold NbEPosDefEqMap.empty NbEPosDefEqMap.Sound
  dsimp only
  refine ⟨by rw [nbe_mkFill64_size], by rw [nbe_mkFill64_size, nbeMkFillHExpr_size],
          by rw [nbeMkFillHExpr_size], fun i => ?_⟩
  rw [mkFill64_getD_zero]
  have h0 : (((0 : UInt64) >>> (32 : UInt64)).toUInt32) = (0 : UInt32) := by decide
  rw [h0]
  exact ⟨fun he => absurd he.symm (validCrossEpoch_ne_zero hc),
         fun he => absurd he.symm (validTaskEpoch_ne_zero ht),
         Or.inl (Nat.zero_le _)⟩

theorem NbEPosDefEqMap.clearStamps_sound {m : NbEPosDefEqMap} {curEp te curEp' te' : UInt32}
    {PCross PCross' : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask PTask' : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    (hc' : ValidCrossEpoch curEp') (ht' : ValidTaskEpoch te') :
    m.clearStamps.Sound curEp' te' PCross' PTask' := by
  rcases m with ⟨ts, ms, ls, rs, msk, clk⟩
  obtain ⟨h1, h2, h3, _⟩ := hs
  unfold NbEPosDefEqMap.clearStamps NbEPosDefEqMap.Sound
  dsimp only at h1 h2 h3 ⊢
  refine ⟨by rw [nbe_mkFill64_size, h1], h2, h3, fun i => ?_⟩
  rw [mkFill64_getD_zero]
  have h0 : (((0 : UInt64) >>> (32 : UInt64)).toUInt32) = (0 : UInt32) := by decide
  rw [h0]
  exact ⟨fun he => absurd he.symm (validCrossEpoch_ne_zero hc'),
         fun he => absurd he.symm (validTaskEpoch_ne_zero ht'),
         Or.inl (Nat.zero_le _)⟩

theorem NbEPosDefEqMap.advanceTask_sound {m : NbEPosDefEqMap} {curEp te te' : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask PTask' : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    (hc : ValidCrossEpoch curEp) (ht : ValidTaskEpoch te) (hlt : te.toNat < te'.toNat) :
    m.Sound curEp te' PCross PTask' := by
  obtain ⟨h1, h2, h3, hall⟩ := hs
  refine ⟨h1, h2, h3, fun i => ?_⟩
  obtain ⟨hC, _, hB⟩ := hall i
  refine ⟨hC, fun hEq => ?_, ?_⟩
  · exfalso
    unfold ValidCrossEpoch at hc; unfold ValidTaskEpoch at ht
    obtain ⟨_, hc2⟩ := hc; obtain ⟨ht1, _⟩ := ht
    rcases hB with hle1 | ⟨_, hle2⟩
    · have := congrArg UInt32.toNat hEq; omega
    · have := congrArg UInt32.toNat hEq; omega
  · rcases hB with hle1 | ⟨hge, hle2⟩
    · exact Or.inl hle1
    · exact Or.inr ⟨hge, Nat.le_trans hle2 (Nat.le_of_lt hlt)⟩

theorem NbEPosDefEqMap.monoTask {m : NbEPosDefEqMap} {curEp te : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask PTask' : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    (himp : ∀ d a b, PTask d a b → PTask' d a b) :
    m.Sound curEp te PCross PTask' :=
  ⟨hs.1, hs.2.1, hs.2.2.1, fun i => ⟨(hs.2.2.2 i).1, fun h => himp _ _ _ ((hs.2.2.2 i).2.1 h), (hs.2.2.2 i).2.2⟩⟩

theorem NbEPosDefEqMap.contains_sound {m : NbEPosDefEqMap} {curEp te taskLim taskCaps : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    (hSymC : ∀ rl ec x y, PCross rl ec x y → PCross rl ec y x)
    (hSymT : ∀ d x y, PTask d x y → PTask d y x)
    {a b : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hcont : m.contains a b depth curEp te taskLim taskCaps = true) :
    if hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b then
      ∃ a0 b0 rl ec, a0.toExpr = a.toExpr ∧ b0.toExpr = b.toExpr ∧
        rl.toNat ≤ taskLim.toNat ∧ nbeCapsOk ec taskCaps = true ∧ PCross rl ec a0 b0
    else
      ∃ a0 b0 reqD, a0.toExpr = a.toExpr ∧ b0.toExpr = b.toExpr ∧ reqD ≤ depth ∧ PTask reqD a0 b0 := by
  unfold NbEPosDefEqMap.contains at hcont
  simp only [nbe_isCrossSizeM_eq, nbe_packEpochHashM_eq, nbe_limCapsOkM_eq, nbe_setBase2M_eq, nbe_u64LeM_eq,
    nbe_u64_or_zero, nbe_u32_or_zero] at hcont
  let h := if u64Le a.hash b.hash = true then Ix.Kernel.hMixHash a.hash b.hash else Ix.Kernel.hMixHash b.hash a.hash
  by_cases hcr : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = true
  · simp only [hcr, ↓reduceIte] at hcont ⊢
    have hlane : ∀ idx,
        (m.tags.getD idx (0 : UInt64) == packEpochHash curEp h) = true →
        limCapsOk (m.metas.getD idx (0 : UInt64)) taskLim taskCaps = true →
        m.matchPair idx a b = true →
        ∃ a0 b0 rl ec, a0.toExpr = a.toExpr ∧ b0.toExpr = b.toExpr ∧
          rl.toNat ≤ taskLim.toNat ∧ nbeCapsOk ec taskCaps = true ∧ PCross rl ec a0 b0 := by
      intro idx htag hmeta hmp
      have hepEq : ((m.tags.getD idx (0 : UInt64)) >>> (32 : UInt64)).toUInt32 = curEp := by
        rw [(beqU64_iff _ _).mp htag, packEpochHash_hi]
      unfold limCapsOk at hmeta; rw [Bool.and_eq_true] at hmeta
      have hp := (hs.2.2.2 idx).1 hepEq
      unfold NbEPosDefEqMap.matchPair at hmp
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hmp
      rcases hmp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, _, _, hexprEqFO_toExpr h1, hexprEqFO_toExpr h2,
               (u32Le_iff _ _).mp hmeta.1, hmeta.2, hp⟩
      · exact ⟨_, _, _, _, hexprEqFO_toExpr h2, hexprEqFO_toExpr h1,
               (u32Le_iff _ _).mp hmeta.1, hmeta.2, hSymC _ _ _ _ hp⟩
    let base := setBase2 h m.mask
    by_cases hc0 : ((m.tags.getD base (0 : UInt64) == packEpochHash curEp h &&
        limCapsOk (m.metas.getD base (0 : UInt64)) taskLim taskCaps) &&
        m.matchPair base a b) = true
    · simp only [Bool.and_eq_true] at hc0; exact hlane base hc0.1.1 hc0.1.2 hc0.2
    · rw [ite_eq_right hc0] at hcont
      simp only [Bool.and_eq_true] at hcont; exact hlane (base + 1) hcont.1.1 hcont.1.2 hcont.2
  · have hcrf : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = false :=
      Bool.eq_false_iff.mpr hcr
    simp only [hcrf, Bool.false_eq_true, ↓reduceIte] at hcont ⊢
    have hlane : ∀ idx,
        (m.tags.getD idx (0 : UInt64) == packEpochHash te h) = true →
        u64Le (m.metas.getD idx (0 : UInt64)) depth.toUInt64 = true →
        m.matchPair idx a b = true →
        ∃ a0 b0 reqD, a0.toExpr = a.toExpr ∧ b0.toExpr = b.toExpr ∧ reqD ≤ depth ∧ PTask reqD a0 b0 := by
      intro idx htag hmeta hmp
      have hepEq : ((m.tags.getD idx (0 : UInt64)) >>> (32 : UInt64)).toUInt32 = te := by
        rw [(beqU64_iff _ _).mp htag, packEpochHash_hi]
      have hle := (u64Le_iff _ _).mp hmeta
      have hdEq : depth.toUInt64.toNat = depth := by simp [Nat.mod_eq_of_lt hdLt]
      rw [hdEq] at hle
      have hp := (hs.2.2.2 idx).2.1 hepEq
      unfold NbEPosDefEqMap.matchPair at hmp
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hmp
      rcases hmp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨_, _, _, hexprEqFO_toExpr h1, hexprEqFO_toExpr h2, hle, hp⟩
      · exact ⟨_, _, _, hexprEqFO_toExpr h2, hexprEqFO_toExpr h1, hle, hSymT _ _ _ hp⟩
    let base := setBase2 h m.mask
    by_cases hc0 : ((m.tags.getD base (0 : UInt64) == packEpochHash te h &&
        u64Le (m.metas.getD base (0 : UInt64)) depth.toUInt64) &&
        m.matchPair base a b) = true
    · simp only [Bool.and_eq_true] at hc0; exact hlane base hc0.1.1 hc0.1.2 hc0.2
    · rw [ite_eq_right hc0] at hcont
      simp only [Bool.and_eq_true] at hcont; exact hlane (base + 1) hcont.1.1 hcont.1.2 hcont.2

private theorem NbEPosDefEqMap.setSlot_sound
    {ts ms : Array UInt64} {ls rs : Array (HExpr .anon)} {msk clk clk' : UInt32}
    {curEp te : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : NbEPosDefEqMap.Sound curEp te PCross PTask ⟨ts, ms, ls, rs, msk, clk⟩)
    (idx : Nat) (want meta64 : UInt64) (k1 k2 : HExpr .anon)
    (hEntry :
      let ep' := (want >>> (32 : UInt64)).toUInt32
      (ep' = curEp → PCross (meta64 >>> (32 : UInt64)).toUInt32 meta64.toUInt32 k1 k2) ∧
      (ep' = te → PTask meta64.toNat k1 k2) ∧
      (ep'.toNat ≤ curEp.toNat ∨ (0x80000001 ≤ ep'.toNat ∧ ep'.toNat ≤ te.toNat))) :
    NbEPosDefEqMap.Sound curEp te PCross PTask
      ⟨ts.setIfInBounds idx want, ms.setIfInBounds idx meta64,
       ls.setIfInBounds idx k1, rs.setIfInBounds idx k2, msk, clk'⟩ := by
  obtain ⟨h1, h2, h3, hall⟩ := hs
  refine ⟨by simp [h1], by simp [h2], by simp [h3], fun i => ?_⟩
  by_cases hlt : idx < ts.size
  · by_cases hi : i = idx
    · subst hi
      rw [Ix.Kernel.array_getD_setIfInBounds_eq ts hlt,
          Ix.Kernel.array_getD_setIfInBounds_eq ms (h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq ls (h2 ▸ h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq rs (h3 ▸ h2 ▸ h1 ▸ hlt)]
      exact hEntry
    · rw [Ix.Kernel.array_getD_setIfInBounds_ne ts hi,
          Ix.Kernel.array_getD_setIfInBounds_ne ms hi,
          Ix.Kernel.array_getD_setIfInBounds_ne ls hi,
          Ix.Kernel.array_getD_setIfInBounds_ne rs hi]
      exact hall i
  · have hge : ts.size ≤ idx := Nat.le_of_not_lt hlt
    rw [Ix.Kernel.array_getD_setIfInBounds_of_ge ts hge,
        Ix.Kernel.array_getD_setIfInBounds_of_ge ms (h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge ls (h2 ▸ h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge rs (h3 ▸ h2 ▸ h1 ▸ hge)]
    exact hall i

theorem NbEPosDefEqMap.insert_sound {m : NbEPosDefEqMap} {curEp te reqLim taskCaps : UInt32}
    {PCross : UInt32 → UInt32 → HExpr .anon → HExpr .anon → Prop}
    {PTask : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound curEp te PCross PTask)
    (hc : ValidCrossEpoch curEp) (ht : ValidTaskEpoch te)
    (hSymC : ∀ rl ec x y, PCross rl ec x y → PCross rl ec y x)
    (hSymT : ∀ d x y, PTask d x y → PTask d y x)
    {a b : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hPC : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = true →
      PCross reqLim taskCaps a b)
    (hPT : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = false →
      PTask depth a b) :
    (m.insert a b depth reqLim taskCaps curEp te).Sound curEp te PCross PTask := by
  rcases m with ⟨ts, ms, ls, rs, msk, clk⟩
  unfold NbEPosDefEqMap.insert NbEPosDefEqMap.insertOrdered
  simp only [nbe_isCrossSizeM_eq, nbe_packEpochHashM_eq, nbe_packLimCapsM_eq, nbe_setBase2M_eq, nbe_u64LeM_eq,
    nbe_u64_or_zero, nbe_u32_or_zero]
  by_cases hord : u64Le a.hash b.hash = true
  · simp only [hord, ↓reduceIte]
    apply NbEPosDefEqMap.setSlot_sound hs
    dsimp only; rw [packEpochHash_hi]
    by_cases hcr : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = true
    · rw [ite_eq_left hcr, ite_eq_left hcr, packLimCaps_hi, packLimCaps_lo]
      exact ⟨fun _ => hPC hcr, fun heq => absurd heq (crossEpoch_ne_taskEpoch hc ht), Or.inl (Nat.le_refl _)⟩
    · have hcrf : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = false :=
        Bool.eq_false_iff.mpr hcr
      rw [ite_eq_right hcr, ite_eq_right hcr]
      have hdEq : depth.toUInt64.toNat = depth := by simp [Nat.mod_eq_of_lt hdLt]
      have ht1 : 0x80000001 ≤ te.toNat := ht.1
      rw [hdEq]
      exact ⟨fun heq => absurd heq (crossEpoch_ne_taskEpoch hc ht).symm, fun _ => hPT hcrf, Or.inr ⟨ht1, Nat.le_refl _⟩⟩
  · simp only [hord, Bool.false_eq_true, ↓reduceIte]
    apply NbEPosDefEqMap.setSlot_sound hs
    dsimp only; rw [packEpochHash_hi]
    have hcrSwap : (hIsCrossCacheSize b.metaW && hIsCrossCacheSize a.metaW && hHasNoLetFVar b && hHasNoLetFVar a) =
        (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) := by
      cases hIsCrossCacheSize a.metaW <;> cases hIsCrossCacheSize b.metaW <;>
        cases hHasNoLetFVar a <;> cases hHasNoLetFVar b <;> rfl
    rw [hcrSwap]
    by_cases hcr : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = true
    · rw [ite_eq_left hcr, ite_eq_left hcr, packLimCaps_hi, packLimCaps_lo]
      exact ⟨fun _ => hSymC _ _ _ _ (hPC hcr), fun heq => absurd heq (crossEpoch_ne_taskEpoch hc ht), Or.inl (Nat.le_refl _)⟩
    · have hcrf : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = false :=
        Bool.eq_false_iff.mpr hcr
      rw [ite_eq_right hcr, ite_eq_right hcr]
      have hdEq : depth.toUInt64.toNat = depth := by simp [Nat.mod_eq_of_lt hdLt]
      have ht1 : 0x80000001 ≤ te.toNat := ht.1
      rw [hdEq]
      exact ⟨fun heq => absurd heq (crossEpoch_ne_taskEpoch hc ht).symm, fun _ => hSymT _ _ _ (hPT hcrf), Or.inr ⟨ht1, Nat.le_refl _⟩⟩

/-- Task-local epoch invariant for `NbEUnannInferMap` (`inferUnannC`). -/
def _root_.Ix.ConIx.NbEUnannInferMap.Sound (taskEpoch : UInt32)
    (P : Nat → HExpr .anon → HExpr .anon → Prop) (m : NbEUnannInferMap) : Prop :=
  m.tags.size = m.metas.size ∧ m.metas.size = m.keys.size ∧ m.keys.size = m.vals.size ∧
  ∀ i, let tag := m.tags.getD i (0 : UInt64)
       let ep := (tag >>> (32 : UInt64)).toUInt32
       let mt := m.metas.getD i (0 : UInt64)
       (ep = taskEpoch → P mt.toNat (m.keys.getD i HExpr.dummy) (m.vals.getD i HExpr.dummy)) ∧
       ep.toNat ≤ taskEpoch.toNat

theorem NbEUnannInferMap.empty_sound (cap : Nat) (te : UInt32) (ht : ValidTaskEpoch te)
    (P : Nat → HExpr .anon → HExpr .anon → Prop) :
    (NbEUnannInferMap.empty cap).Sound te P := by
  unfold NbEUnannInferMap.empty NbEUnannInferMap.Sound; dsimp only
  refine ⟨by rw [nbe_mkFill64_size], by rw [nbe_mkFill64_size, nbeMkFillHExpr_size],
          by rw [nbeMkFillHExpr_size], fun i => ?_⟩
  rw [mkFill64_getD_zero]
  have h0 : (((0 : UInt64) >>> (32 : UInt64)).toUInt32) = (0 : UInt32) := by decide
  rw [h0]
  exact ⟨fun he => absurd he.symm (validTaskEpoch_ne_zero ht), Nat.zero_le _⟩

theorem NbEUnannInferMap.clearStamps_sound {m : NbEUnannInferMap} {te te' : UInt32}
    {P P' : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound te P) (ht' : ValidTaskEpoch te') :
    m.clearStamps.Sound te' P' := by
  rcases m with ⟨ts, ms, ks, vs, msk, clk⟩
  obtain ⟨h1, h2, h3, _⟩ := hs
  unfold NbEUnannInferMap.clearStamps NbEUnannInferMap.Sound; dsimp only at h1 h2 h3 ⊢
  refine ⟨by rw [nbe_mkFill64_size, h1], h2, h3, fun i => ?_⟩
  rw [mkFill64_getD_zero]
  have h0 : (((0 : UInt64) >>> (32 : UInt64)).toUInt32) = (0 : UInt32) := by decide
  rw [h0]
  exact ⟨fun he => absurd he.symm (validTaskEpoch_ne_zero ht'), Nat.zero_le _⟩

theorem NbEUnannInferMap.advanceTask_sound {m : NbEUnannInferMap} {te te' : UInt32}
    {P P' : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound te P) (hlt : te.toNat < te'.toNat) :
    m.Sound te' P' := by
  obtain ⟨h1, h2, h3, hall⟩ := hs
  refine ⟨h1, h2, h3, fun i => ?_⟩
  have hle := (hall i).2
  exact ⟨fun hEq => by have := congrArg UInt32.toNat hEq; omega, Nat.le_trans hle (Nat.le_of_lt hlt)⟩

theorem NbEUnannInferMap.mono {m : NbEUnannInferMap} {te : UInt32}
    {P P' : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound te P) (himp : ∀ d k v, P d k v → P' d k v) : m.Sound te P' :=
  ⟨hs.1, hs.2.1, hs.2.2.1, fun i => ⟨fun h => himp _ _ _ ((hs.2.2.2 i).1 h), (hs.2.2.2 i).2⟩⟩

theorem NbEUnannInferMap.get?_sound {m : NbEUnannInferMap} {te : UInt32}
    {P : Nat → HExpr .anon → HExpr .anon → Prop} (hs : m.Sound te P)
    {e ty : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hget : m.get? e depth te = some ty) :
    ∃ e0 reqD, e0.toExpr = e.toExpr ∧ reqD ≤ depth ∧ P reqD e0 ty := by
  unfold NbEUnannInferMap.get? at hget
  simp only [nbe_packEpochHashM_eq, nbe_setBase2M_eq, nbe_u64LeM_eq, nbe_u64_or_zero] at hget
  have hcheck : ∀ idx,
      (m.tags.getD idx (0 : UInt64) == packEpochHash te e.hash) = true →
      u64Le (m.metas.getD idx (0 : UInt64)) depth.toUInt64 = true →
      hexprEqFO (m.keys.getD idx HExpr.dummy) e = true →
      ∃ e0 reqD, e0.toExpr = e.toExpr ∧ reqD ≤ depth ∧ P reqD e0 (m.vals.getD idx HExpr.dummy) := by
    intro idx htag hmeta hkeq
    have hepEq : ((m.tags.getD idx (0 : UInt64)) >>> (32 : UInt64)).toUInt32 = te := by
      rw [(beqU64_iff _ _).mp htag, packEpochHash_hi]
    have hle := (u64Le_iff _ _).mp hmeta
    have hdEq : depth.toUInt64.toNat = depth := by simp [Nat.mod_eq_of_lt hdLt]
    rw [hdEq] at hle
    exact ⟨_, _, hexprEqFO_toExpr hkeq, hle, (hs.2.2.2 idx).1 hepEq⟩
  let base := setBase2 e.hash m.mask
  by_cases hc0 : ((m.tags.getD base (0 : UInt64) == packEpochHash te e.hash &&
      u64Le (m.metas.getD base (0 : UInt64)) depth.toUInt64) &&
      hexprEqFO (m.keys.getD base HExpr.dummy) e) = true
  · rw [ite_eq_left hc0] at hget; cases hget
    simp only [Bool.and_eq_true] at hc0; exact hcheck base hc0.1.1 hc0.1.2 hc0.2
  · rw [ite_eq_right hc0] at hget
    by_cases hc1 : ((m.tags.getD (base + 1) (0 : UInt64) == packEpochHash te e.hash &&
        u64Le (m.metas.getD (base + 1) (0 : UInt64)) depth.toUInt64) &&
        hexprEqFO (m.keys.getD (base + 1) HExpr.dummy) e) = true
    · rw [ite_eq_left hc1] at hget; cases hget
      simp only [Bool.and_eq_true] at hc1; exact hcheck (base + 1) hc1.1.1 hc1.1.2 hc1.2
    · rw [ite_eq_right hc1] at hget; exact nomatch hget

private theorem NbEUnannInferMap.setSlot_sound
    {ts ms : Array UInt64} {ks vs : Array (HExpr .anon)} {msk clk clk' : UInt32}
    {te : UInt32} {P : Nat → HExpr .anon → HExpr .anon → Prop}
    (hs : NbEUnannInferMap.Sound te P ⟨ts, ms, ks, vs, msk, clk⟩)
    (idx : Nat) (want meta64 : UInt64) (e ty : HExpr .anon)
    (hEntry : ((want >>> (32 : UInt64)).toUInt32 = te → P meta64.toNat e ty) ∧
              ((want >>> (32 : UInt64)).toUInt32).toNat ≤ te.toNat) :
    NbEUnannInferMap.Sound te P
      ⟨ts.setIfInBounds idx want, ms.setIfInBounds idx meta64,
       ks.setIfInBounds idx e, vs.setIfInBounds idx ty, msk, clk'⟩ := by
  obtain ⟨h1, h2, h3, hall⟩ := hs
  refine ⟨by simp [h1], by simp [h2], by simp [h3], fun i => ?_⟩
  by_cases hlt : idx < ts.size
  · by_cases hi : i = idx
    · subst hi
      rw [Ix.Kernel.array_getD_setIfInBounds_eq ts hlt,
          Ix.Kernel.array_getD_setIfInBounds_eq ms (h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq ks (h2 ▸ h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq vs (h3 ▸ h2 ▸ h1 ▸ hlt)]
      exact hEntry
    · rw [Ix.Kernel.array_getD_setIfInBounds_ne ts hi,
          Ix.Kernel.array_getD_setIfInBounds_ne ms hi,
          Ix.Kernel.array_getD_setIfInBounds_ne ks hi,
          Ix.Kernel.array_getD_setIfInBounds_ne vs hi]
      exact hall i
  · have hge : ts.size ≤ idx := Nat.le_of_not_lt hlt
    rw [Ix.Kernel.array_getD_setIfInBounds_of_ge ts hge,
        Ix.Kernel.array_getD_setIfInBounds_of_ge ms (h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge ks (h2 ▸ h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge vs (h3 ▸ h2 ▸ h1 ▸ hge)]
    exact hall i

theorem NbEUnannInferMap.insert_sound {m : NbEUnannInferMap} {te : UInt32}
    {P : Nat → HExpr .anon → HExpr .anon → Prop} (hs : m.Sound te P)
    {e ty : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64) (hP : P depth e ty) :
    (m.insert e ty depth te).Sound te P := by
  rcases m with ⟨ts, ms, ks, vs, msk, clk⟩
  unfold NbEUnannInferMap.insert
  simp only [nbe_packEpochHashM_eq, nbe_setBase2M_eq, nbe_u64_or_zero]
  apply NbEUnannInferMap.setSlot_sound hs
  rw [packEpochHash_hi]
  have hdEq : depth.toUInt64.toNat = depth := by simp [Nat.mod_eq_of_lt hdLt]
  rw [hdEq]; exact ⟨fun _ => hP, Nat.le_refl _⟩

/-- Task-local epoch invariant for `NbEAnnotInferMap` (`annotInferC`). -/
def _root_.Ix.ConIx.NbEAnnotInferMap.Sound (taskEpoch : UInt32)
    (P : Nat → HExpr .anon → HExpr .anon → HExpr .anon → Prop) (m : NbEAnnotInferMap) : Prop :=
  m.tags.size = m.metas.size ∧ m.metas.size = m.keys.size ∧
  m.keys.size = m.exprs.size ∧ m.exprs.size = m.tys.size ∧
  ∀ i, let tag := m.tags.getD i (0 : UInt64)
       let ep := (tag >>> (32 : UInt64)).toUInt32
       let mt := m.metas.getD i (0 : UInt64)
       (ep = taskEpoch →
         P mt.toNat (m.keys.getD i HExpr.dummy) (m.exprs.getD i HExpr.dummy) (m.tys.getD i HExpr.dummy)) ∧
       ep.toNat ≤ taskEpoch.toNat

theorem NbEAnnotInferMap.empty_sound (cap : Nat) (te : UInt32) (ht : ValidTaskEpoch te)
    (P : Nat → HExpr .anon → HExpr .anon → HExpr .anon → Prop) :
    (NbEAnnotInferMap.empty cap).Sound te P := by
  unfold NbEAnnotInferMap.empty NbEAnnotInferMap.Sound; dsimp only
  refine ⟨by rw [nbe_mkFill64_size], by rw [nbe_mkFill64_size, nbeMkFillHExpr_size],
          by rw [nbeMkFillHExpr_size],
          by rw [nbeMkFillHExpr_size], fun i => ?_⟩
  rw [mkFill64_getD_zero]
  have h0 : (((0 : UInt64) >>> (32 : UInt64)).toUInt32) = (0 : UInt32) := by decide
  rw [h0]
  exact ⟨fun he => absurd he.symm (validTaskEpoch_ne_zero ht), Nat.zero_le _⟩

theorem NbEAnnotInferMap.clearStamps_sound {m : NbEAnnotInferMap} {te te' : UInt32}
    {P P' : Nat → HExpr .anon → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound te P) (ht' : ValidTaskEpoch te') :
    m.clearStamps.Sound te' P' := by
  rcases m with ⟨ts, ms, ks, es, tys, msk, clk⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := hs
  unfold NbEAnnotInferMap.clearStamps NbEAnnotInferMap.Sound; dsimp only at h1 h2 h3 h4 ⊢
  refine ⟨by rw [nbe_mkFill64_size, h1], h2, h3, h4, fun i => ?_⟩
  rw [mkFill64_getD_zero]
  have h0 : (((0 : UInt64) >>> (32 : UInt64)).toUInt32) = (0 : UInt32) := by decide
  rw [h0]
  exact ⟨fun he => absurd he.symm (validTaskEpoch_ne_zero ht'), Nat.zero_le _⟩

theorem NbEAnnotInferMap.advanceTask_sound {m : NbEAnnotInferMap} {te te' : UInt32}
    {P P' : Nat → HExpr .anon → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound te P) (hlt : te.toNat < te'.toNat) :
    m.Sound te' P' := by
  obtain ⟨h1, h2, h3, h4, hall⟩ := hs
  refine ⟨h1, h2, h3, h4, fun i => ?_⟩
  have hle := (hall i).2
  exact ⟨fun hEq => by have := congrArg UInt32.toNat hEq; omega, Nat.le_trans hle (Nat.le_of_lt hlt)⟩

theorem NbEAnnotInferMap.mono {m : NbEAnnotInferMap} {te : UInt32}
    {P P' : Nat → HExpr .anon → HExpr .anon → HExpr .anon → Prop}
    (hs : m.Sound te P) (himp : ∀ d k e v, P d k e v → P' d k e v) : m.Sound te P' :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun i => ⟨fun h => himp _ _ _ _ ((hs.2.2.2.2 i).1 h), (hs.2.2.2.2 i).2⟩⟩

theorem NbEAnnotInferMap.getHit_sound {m : NbEAnnotInferMap} {te : UInt32}
    {P : Nat → HExpr .anon → HExpr .anon → HExpr .anon → Prop} (hs : m.Sound te P)
    {e ea ty : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hget : m.getHit e depth te = .hit ea ty) :
    ∃ e0 reqD, e0.toExpr = e.toExpr ∧ reqD ≤ depth ∧ P reqD e0 ea ty := by
  unfold NbEAnnotInferMap.getHit at hget
  simp only [nbe_packEpochHashM_eq, nbe_setBase2M_eq, nbe_u64LeM_eq, nbe_u64_or_zero] at hget
  have hcheck : ∀ idx,
      (m.tags.getD idx (0 : UInt64) == packEpochHash te e.hash) = true →
      u64Le (m.metas.getD idx (0 : UInt64)) depth.toUInt64 = true →
      hexprEqFO (m.keys.getD idx HExpr.dummy) e = true →
      ∃ e0 reqD, e0.toExpr = e.toExpr ∧ reqD ≤ depth ∧
        P reqD e0 (m.exprs.getD idx HExpr.dummy) (m.tys.getD idx HExpr.dummy) := by
    intro idx htag hmeta hkeq
    have hepEq : ((m.tags.getD idx (0 : UInt64)) >>> (32 : UInt64)).toUInt32 = te := by
      rw [(beqU64_iff _ _).mp htag, packEpochHash_hi]
    have hle := (u64Le_iff _ _).mp hmeta
    have hdEq : depth.toUInt64.toNat = depth := by simp [Nat.mod_eq_of_lt hdLt]
    rw [hdEq] at hle
    exact ⟨_, _, hexprEqFO_toExpr hkeq, hle, (hs.2.2.2.2 idx).1 hepEq⟩
  let base := setBase2 e.hash m.mask
  by_cases hc0 : ((m.tags.getD base (0 : UInt64) == packEpochHash te e.hash &&
      u64Le (m.metas.getD base (0 : UInt64)) depth.toUInt64) &&
      hexprEqFO (m.keys.getD base HExpr.dummy) e) = true
  · rw [ite_eq_left hc0] at hget; cases hget
    simp only [Bool.and_eq_true] at hc0; exact hcheck base hc0.1.1 hc0.1.2 hc0.2
  · rw [ite_eq_right hc0] at hget
    by_cases hc1 : ((m.tags.getD (base + 1) (0 : UInt64) == packEpochHash te e.hash &&
        u64Le (m.metas.getD (base + 1) (0 : UInt64)) depth.toUInt64) &&
        hexprEqFO (m.keys.getD (base + 1) HExpr.dummy) e) = true
    · rw [ite_eq_left hc1] at hget; cases hget
      simp only [Bool.and_eq_true] at hc1; exact hcheck (base + 1) hc1.1.1 hc1.1.2 hc1.2
    · rw [ite_eq_right hc1] at hget; exact nomatch hget

private theorem NbEAnnotInferMap.setSlot_sound
    {ts ms : Array UInt64} {ks es tys : Array (HExpr .anon)} {msk clk clk' : UInt32}
    {te : UInt32} {P : Nat → HExpr .anon → HExpr .anon → HExpr .anon → Prop}
    (hs : NbEAnnotInferMap.Sound te P ⟨ts, ms, ks, es, tys, msk, clk⟩)
    (idx : Nat) (want meta64 : UInt64) (e ea ty : HExpr .anon)
    (hEntry : ((want >>> (32 : UInt64)).toUInt32 = te → P meta64.toNat e ea ty) ∧
              ((want >>> (32 : UInt64)).toUInt32).toNat ≤ te.toNat) :
    NbEAnnotInferMap.Sound te P
      ⟨ts.setIfInBounds idx want, ms.setIfInBounds idx meta64,
       ks.setIfInBounds idx e, es.setIfInBounds idx ea, tys.setIfInBounds idx ty, msk, clk'⟩ := by
  obtain ⟨h1, h2, h3, h4, hall⟩ := hs
  refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], fun i => ?_⟩
  by_cases hlt : idx < ts.size
  · by_cases hi : i = idx
    · subst hi
      rw [Ix.Kernel.array_getD_setIfInBounds_eq ts hlt,
          Ix.Kernel.array_getD_setIfInBounds_eq ms (h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq ks (h2 ▸ h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq es (h3 ▸ h2 ▸ h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq tys (h4 ▸ h3 ▸ h2 ▸ h1 ▸ hlt)]
      exact hEntry
    · rw [Ix.Kernel.array_getD_setIfInBounds_ne ts hi,
          Ix.Kernel.array_getD_setIfInBounds_ne ms hi,
          Ix.Kernel.array_getD_setIfInBounds_ne ks hi,
          Ix.Kernel.array_getD_setIfInBounds_ne es hi,
          Ix.Kernel.array_getD_setIfInBounds_ne tys hi]
      exact hall i
  · have hge : ts.size ≤ idx := Nat.le_of_not_lt hlt
    rw [Ix.Kernel.array_getD_setIfInBounds_of_ge ts hge,
        Ix.Kernel.array_getD_setIfInBounds_of_ge ms (h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge ks (h2 ▸ h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge es (h3 ▸ h2 ▸ h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge tys (h4 ▸ h3 ▸ h2 ▸ h1 ▸ hge)]
    exact hall i

theorem NbEAnnotInferMap.insert_sound {m : NbEAnnotInferMap} {te : UInt32}
    {P : Nat → HExpr .anon → HExpr .anon → HExpr .anon → Prop} (hs : m.Sound te P)
    {e ea ty : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64) (hP : P depth e ea ty) :
    (m.insert e ea ty depth te).Sound te P := by
  rcases m with ⟨ts, ms, ks, es, tys, msk, clk⟩
  unfold NbEAnnotInferMap.insert
  simp only [nbe_packEpochHashM_eq, nbe_setBase2M_eq, nbe_u64_or_zero]
  apply NbEAnnotInferMap.setSlot_sound hs
  rw [packEpochHash_hi]
  have hdEq : depth.toUInt64.toNat = depth := by simp [Nat.mod_eq_of_lt hdLt]
  rw [hdEq]; exact ⟨fun _ => hP, Nat.le_refl _⟩

/-- Soundness invariant for `NbELvlEquivMap` (`lvlEquivC`). -/
def _root_.Ix.ConIx.NbELvlEquivMap.Sound (m : NbELvlEquivMap) : Prop :=
  m.hashes.size = m.lhs.size ∧ m.lhs.size = m.rhs.size ∧ m.rhs.size = m.vals.size ∧
  ∀ i, m.vals.getD i (0 : UInt8) = (2 : UInt8) →
    ∀ φ : LevelParam → Nat, Level.eval φ (m.lhs.getD i .zero) = Level.eval φ (m.rhs.getD i .zero)

theorem NbELvlEquivMap.empty_sound (cap : Nat) : (NbELvlEquivMap.empty cap).Sound := by
  unfold NbELvlEquivMap.empty NbELvlEquivMap.Sound; dsimp only
  refine ⟨by rw [nbe_mkFill64_size, nbeMkFillLvl_size], by rw [nbeMkFillLvl_size],
          by rw [nbeMkFillLvl_size, nbe_mkFillU8_size], fun i h => ?_⟩
  rw [mkFillU8_getD_zero] at h; exact nomatch h

theorem NbELvlEquivMap.getRaw_eq2_sound {m : NbELvlEquivMap} (hs : m.Sound)
    {u v : Level} (h : m.getRaw u v = (2 : UInt8)) :
    ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v := by
  have hlane : ∀ idx,
      m.vals.getD idx (0 : UInt8) = (2 : UInt8) →
      ((levelEqFO (m.lhs.getD idx .zero) u && levelEqFO (m.rhs.getD idx .zero) v) ||
       (levelEqFO (m.lhs.getD idx .zero) v && levelEqFO (m.rhs.getD idx .zero) u)) = true →
      ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v := by
    intro idx hv heq φ
    have hlv := hs.2.2.2 idx hv φ
    simp only [Bool.or_eq_true, Bool.and_eq_true] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have he1 : m.lhs.getD idx .zero = u := eq_of_beq (by simpa [levelEqFO_eq] using h1)
      have he2 : m.rhs.getD idx .zero = v := eq_of_beq (by simpa [levelEqFO_eq] using h2)
      rw [← he1, ← he2]; exact hlv
    · have he1 : m.lhs.getD idx .zero = v := eq_of_beq (by simpa [levelEqFO_eq] using h1)
      have he2 : m.rhs.getD idx .zero = u := eq_of_beq (by simpa [levelEqFO_eq] using h2)
      rw [← he1, ← he2]; exact hlv.symm
  unfold NbELvlEquivMap.getRaw at h
  simp only [nbe_setBase2M_eq, nbe_u64LeM_eq, nbe_u64_or_zero, nbe_u8_or_zero] at h
  let hu := Ix.Kernel.hHashLevel u
  let hv := Ix.Kernel.hHashLevel v
  let hval := if u64Le hu hv = true then Ix.Kernel.hMixHash hu hv else Ix.Kernel.hMixHash hv hu
  let base := setBase2 hval m.mask
  by_cases hc0 : ((m.vals.getD base (0 : UInt8) != (0 : UInt8) &&
      m.hashes.getD base (0 : UInt64) == hval) &&
      ((levelEqFO (m.lhs.getD base .zero) u && levelEqFO (m.rhs.getD base .zero) v) ||
       (levelEqFO (m.lhs.getD base .zero) v && levelEqFO (m.rhs.getD base .zero) u))) = true
  · rw [ite_eq_left hc0] at h
    simp only [Bool.and_eq_true] at hc0
    rw [ite_eq_left hc0.1.1] at h
    exact hlane base h hc0.2
  · rw [ite_eq_right hc0] at h
    have h0ne : ((0 : UInt8) != (0 : UInt8)) = false := by decide
    rw [ite_eq_right (by rw [h0ne]; exact Bool.false_ne_true)] at h
    by_cases hc1 : ((m.vals.getD (base + 1) (0 : UInt8) != (0 : UInt8) &&
        m.hashes.getD (base + 1) (0 : UInt64) == hval) &&
        ((levelEqFO (m.lhs.getD (base + 1) .zero) u && levelEqFO (m.rhs.getD (base + 1) .zero) v) ||
         (levelEqFO (m.lhs.getD (base + 1) .zero) v && levelEqFO (m.rhs.getD (base + 1) .zero) u))) = true
    · rw [ite_eq_left hc1] at h
      simp only [Bool.and_eq_true] at hc1
      exact hlane (base + 1) h hc1.2
    · rw [ite_eq_right hc1] at h; exact nomatch h

private theorem NbELvlEquivMap.setSlot_sound
    {hsA : Array UInt64} {ls rs : Array Level} {vs : Array UInt8} {msk clk clk' : UInt32}
    (hs : NbELvlEquivMap.Sound ⟨hsA, ls, rs, vs, msk, clk⟩)
    (idx : Nat) (hVal : UInt64) (k1 k2 : Level) (tag : UInt8)
    (hEntry : tag = (2 : UInt8) → ∀ φ : LevelParam → Nat, Level.eval φ k1 = Level.eval φ k2) :
    NbELvlEquivMap.Sound
      ⟨hsA.setIfInBounds idx hVal, ls.setIfInBounds idx k1,
       rs.setIfInBounds idx k2, vs.setIfInBounds idx tag, msk, clk'⟩ := by
  obtain ⟨h1, h2, h3, hall⟩ := hs
  refine ⟨by simp [h1], by simp [h2], by simp [h3], fun i hv φ => ?_⟩
  by_cases hlt : idx < hsA.size
  · by_cases hi : i = idx
    · subst hi
      rw [Ix.Kernel.array_getD_setIfInBounds_eq vs (h3 ▸ h2 ▸ h1 ▸ hlt)] at hv
      rw [Ix.Kernel.array_getD_setIfInBounds_eq ls (h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq rs (h2 ▸ h1 ▸ hlt)]
      exact hEntry hv φ
    · rw [Ix.Kernel.array_getD_setIfInBounds_ne vs hi] at hv
      rw [Ix.Kernel.array_getD_setIfInBounds_ne ls hi,
          Ix.Kernel.array_getD_setIfInBounds_ne rs hi]
      exact hall i hv φ
  · have hge : hsA.size ≤ idx := Nat.le_of_not_lt hlt
    rw [Ix.Kernel.array_getD_setIfInBounds_of_ge vs (h3 ▸ h2 ▸ h1 ▸ hge)] at hv
    rw [Ix.Kernel.array_getD_setIfInBounds_of_ge ls (h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge rs (h2 ▸ h1 ▸ hge)]
    exact hall i hv φ

theorem NbELvlEquivMap.insert_sound {m : NbELvlEquivMap} (hs : m.Sound)
    {u v : Level} {res : Bool}
    (hres : res = true → ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v) :
    (m.insert u v res).Sound := by
  rcases m with ⟨hsA, ls, rs, vs, msk, clk⟩
  unfold NbELvlEquivMap.insert NbELvlEquivMap.insertOrdered
  simp only [nbe_setBase2M_eq, nbe_u64LeM_eq, nbe_u64_or_zero, nbe_u8_or_zero]
  by_cases hord : u64Le (Ix.Kernel.hHashLevel u) (Ix.Kernel.hHashLevel v) = true
  · simp only [hord, ↓reduceIte]
    apply NbELvlEquivMap.setSlot_sound hs
    intro hv φ; cases res with
    | false => exact nomatch hv
    | true => exact hres rfl φ
  · simp only [hord, Bool.false_eq_true, ↓reduceIte]
    apply NbELvlEquivMap.setSlot_sound hs
    intro hv φ; cases res with
    | false => exact nomatch hv
    | true => exact (hres rfl φ).symm

/-- Soundness invariant for slot-indexed `NbEConstInstMap` (`constTyC`, `constValC`). -/
def _root_.Ix.ConIx.NbEConstInstMap.Sound (P : UInt32 → List Level → HExpr .anon → Prop)
    (m : NbEConstInstMap) : Prop :=
  m.tags.size = m.usArr.size ∧ m.usArr.size = m.vals.size ∧
  ∀ i, let tag := m.tags.getD i (0 : UInt64)
       let slot := (tag >>> (32 : UInt64)).toUInt32
       slot ≠ (0 : UInt32) →
       P slot (m.usArr.getD i []) (m.vals.getD i HExpr.dummy)

theorem NbEConstInstMap.empty_sound (cap : Nat) (P : UInt32 → List Level → HExpr .anon → Prop) :
    (NbEConstInstMap.empty cap).Sound P := by
  unfold NbEConstInstMap.empty NbEConstInstMap.Sound; dsimp only
  refine ⟨by rw [nbe_mkFill64_size, nbeMkFillLvlList_size],
          by rw [nbeMkFillLvlList_size, nbeMkFillHExpr_size], fun i hne => ?_⟩
  rw [mkFill64_getD_zero] at hne; exact absurd rfl hne

theorem NbEConstInstMap.get?_sound {m : NbEConstInstMap}
    {P : UInt32 → List Level → HExpr .anon → Prop} (hs : m.Sound P)
    {slot : UInt32} {us : List Level} {v : HExpr .anon}
    (hget : m.get? slot us = some v) :
    slot ≠ (0 : UInt32) ∧ P slot us v := by
  unfold NbEConstInstMap.get? at hget
  simp only [nbe_packEpochHashM_eq, nbe_setBase2M_eq, nbe_u64_or_zero] at hget
  by_cases h0 : (slot == (0 : UInt32)) = true
  · rw [ite_eq_left h0] at hget; exact nomatch hget
  · rw [ite_eq_right h0] at hget
    have hne : slot ≠ (0 : UInt32) := fun heq => h0 ((beqU32_iff _ _).mpr heq)
    let hval := Ix.Kernel.hMixHash (slot.toUInt64 + (1 : UInt64)) (Ix.Kernel.hHashLevelList us)
    let base := setBase2 hval m.mask
    have hcheck : ∀ idx,
        (m.tags.getD idx (0 : UInt64) == packEpochHash slot hval) = true →
        levelListEqFO (m.usArr.getD idx []) us = true →
        P slot us (m.vals.getD idx HExpr.dummy) := by
      intro idx htag hus
      have hslotEq : ((m.tags.getD idx (0 : UInt64)) >>> (32 : UInt64)).toUInt32 = slot := by
        rw [(beqU64_iff _ _).mp htag, packEpochHash_hi]
      have husEq : m.usArr.getD idx [] = us := eq_of_beq (by simpa [levelListEqFO_eq] using hus)
      have hp := hs.2.2 idx (by rw [hslotEq]; exact hne)
      rwa [hslotEq, husEq] at hp
    by_cases hc0 : (m.tags.getD base (0 : UInt64) == packEpochHash slot hval &&
        levelListEqFO (m.usArr.getD base []) us) = true
    · rw [ite_eq_left hc0] at hget; cases hget
      simp only [Bool.and_eq_true] at hc0; exact ⟨hne, hcheck base hc0.1 hc0.2⟩
    · rw [ite_eq_right hc0] at hget
      by_cases hc1 : (m.tags.getD (base + 1) (0 : UInt64) == packEpochHash slot hval &&
          levelListEqFO (m.usArr.getD (base + 1) []) us) = true
      · rw [ite_eq_left hc1] at hget; cases hget
        simp only [Bool.and_eq_true] at hc1; exact ⟨hne, hcheck (base + 1) hc1.1 hc1.2⟩
      · rw [ite_eq_right hc1] at hget; exact nomatch hget

private theorem NbEConstInstMap.setSlot_sound
    {ts : Array UInt64} {ua : Array (List Level)} {vs : Array (HExpr .anon)} {msk clk clk' : UInt32}
    {P : UInt32 → List Level → HExpr .anon → Prop}
    (hs : NbEConstInstMap.Sound P ⟨ts, ua, vs, msk, clk⟩)
    (idx : Nat) (want : UInt64) (us : List Level) (v : HExpr .anon)
    (hEntry : (want >>> (32 : UInt64)).toUInt32 ≠ (0 : UInt32) →
              P (want >>> (32 : UInt64)).toUInt32 us v) :
    NbEConstInstMap.Sound P
      ⟨ts.setIfInBounds idx want, ua.setIfInBounds idx us, vs.setIfInBounds idx v, msk, clk'⟩ := by
  obtain ⟨h1, h2, hall⟩ := hs
  refine ⟨by simp [h1], by simp [h2], fun i hne => ?_⟩
  by_cases hlt : idx < ts.size
  · by_cases hi : i = idx
    · subst hi
      rw [Ix.Kernel.array_getD_setIfInBounds_eq ts hlt] at hne ⊢
      rw [Ix.Kernel.array_getD_setIfInBounds_eq ua (h1 ▸ hlt),
          Ix.Kernel.array_getD_setIfInBounds_eq vs (h2 ▸ h1 ▸ hlt)]
      exact hEntry hne
    · rw [Ix.Kernel.array_getD_setIfInBounds_ne ts hi] at hne ⊢
      rw [Ix.Kernel.array_getD_setIfInBounds_ne ua hi,
          Ix.Kernel.array_getD_setIfInBounds_ne vs hi]
      exact hall i hne
  · have hge : ts.size ≤ idx := Nat.le_of_not_lt hlt
    rw [Ix.Kernel.array_getD_setIfInBounds_of_ge ts hge] at hne ⊢
    rw [Ix.Kernel.array_getD_setIfInBounds_of_ge ua (h1 ▸ hge),
        Ix.Kernel.array_getD_setIfInBounds_of_ge vs (h2 ▸ h1 ▸ hge)]
    exact hall i hne

theorem NbEConstInstMap.insert_sound {m : NbEConstInstMap}
    {P : UInt32 → List Level → HExpr .anon → Prop} (hs : m.Sound P)
    {slot : UInt32} {us : List Level} {v : HExpr .anon}
    (hP : slot ≠ (0 : UInt32) → P slot us v) :
    (m.insert slot us v).Sound P := by
  rcases m with ⟨ts, ua, vs, msk, clk⟩
  unfold NbEConstInstMap.insert
  simp only [nbe_packEpochHashM_eq, nbe_setBase2M_eq, nbe_u64_or_zero]
  apply NbEConstInstMap.setSlot_sound hs
  rw [packEpochHash_hi]; exact hP

/-! ## Section 3: Semantic Relations, Persistent `NbECrossOnlyInv`, & Active `NbEWorkerInv` -/

/-- Cross-task reduction relation (`curEpoch`): valid in `envAt rl` at `fvarBoundDeep k.toExpr`. -/
def NbERedCrossRel (envAt : UInt32 → Env .anon) (rl _ec : UInt32) (k v : HExpr .anon) : Prop :=
  k.Wf ∧ v.Wf ∧ hHasNoLetFVar k = true ∧ hHasNoLetFVar v = true ∧
  let d := fvarBoundDeep k.toExpr
  let env := envAt rl
  Red env d k.toExpr v.toExpr ∧
  fvarBoundDeep v.toExpr ≤ d ∧
  v.toExpr.wscopedB d = true ∧
  v.toExpr.constsResolve env = true

/-- Task-local reduction relation (`taskEpoch`): valid in current `env` at `reqD` under `expandLets`. -/
def NbERedTaskRel (env : Env .anon) (lets : NbELetStore) (reqD : Nat) (k v : HExpr .anon) : Prop :=
  k.Wf ∧ v.Wf ∧ k.toExpr.letsBelow lets.count.toNat ∧ v.toExpr.letsBelow lets.count.toNat ∧
  let ek := expandLets lets k.toExpr
  let ev := expandLets lets v.toExpr
  Red env reqD ek ev ∧
  fvarBoundDeep ek ≤ reqD ∧ fvarBoundDeep ev ≤ reqD ∧
  ev.wscopedB reqD = true ∧
  ev.constsResolve env = true

/-- Cross-task inference relation (`curEpoch`, `inferC` / `inferIOC`). -/
def NbEInferCrossRel (envAt : UInt32 → Env .anon) (g : Grade) (rl _ec : UInt32)
    (k v : HExpr .anon) : Prop :=
  k.Wf ∧ v.Wf ∧ hHasNoLetFVar k = true ∧ hHasNoLetFVar v = true ∧
  let d := fvarBoundDeep k.toExpr
  let env := envAt rl
  Infer env g d k.toExpr v.toExpr ∧
  fvarBoundDeep v.toExpr ≤ d ∧
  v.toExpr.wscopedB d = true ∧
  k.toExpr.constsResolve env = true ∧
  v.toExpr.constsResolve env = true

/-- Task-local inference relation (`taskEpoch`, `inferC` / `inferIOC`). -/
def NbEInferTaskRel (env : Env .anon) (lets : NbELetStore) (g : Grade) (reqD : Nat)
    (k v : HExpr .anon) : Prop :=
  k.Wf ∧ v.Wf ∧ k.toExpr.letsBelow lets.count.toNat ∧ v.toExpr.letsBelow lets.count.toNat ∧
  let ek := expandLets lets k.toExpr
  let ev := expandLets lets v.toExpr
  Infer env g reqD ek ev ∧
  fvarBoundDeep ek ≤ reqD ∧ fvarBoundDeep ev ≤ reqD ∧
  ev.wscopedB reqD = true ∧
  ek.constsResolve env = true ∧ ev.constsResolve env = true

/-- Cross-task positive `DefEq` relation (`curEpoch`, `defeqC`). -/
def NbEDefEqCrossRel (envAt : UInt32 → Env .anon) (rl _ec : UInt32) (a b : HExpr .anon) : Prop :=
  a.Wf ∧ b.Wf ∧ hHasNoLetFVar a = true ∧ hHasNoLetFVar b = true ∧
  let d := max (fvarBoundDeep a.toExpr) (fvarBoundDeep b.toExpr)
  DefEq (envAt rl) d a.toExpr b.toExpr

/-- Task-local positive `DefEq` relation (`taskEpoch`, `defeqC`). -/
def NbEDefEqTaskRel (env : Env .anon) (lets : NbELetStore) (reqD : Nat)
    (a b : HExpr .anon) : Prop :=
  a.Wf ∧ b.Wf ∧ a.toExpr.letsBelow lets.count.toNat ∧ b.toExpr.letsBelow lets.count.toNat ∧
  let ea := expandLets lets a.toExpr
  let eb := expandLets lets b.toExpr
  DefEq env reqD ea eb ∧ fvarBoundDeep ea ≤ reqD ∧ fvarBoundDeep eb ≤ reqD

/-- Task-local unannotated synthesis relation (`inferUnannC`). -/
def NbEUnannInferRel (env : Env .anon) (lps : List LevelParam) (lets : NbELetStore)
    (reqD : Nat) (e ty : HExpr .anon) : Prop :=
  e.Wf ∧ ty.Wf ∧ e.toExpr.letsBelow lets.count.toNat ∧ ty.toExpr.letsBelow lets.count.toNat ∧
  let ee := expandLets lets e.toExpr
  let et := expandLets lets ty.toExpr
  fvarBoundDeep ee ≤ reqD ∧ fvarBoundDeep et ≤ reqD ∧
  et.wscopedB reqD = true ∧
  et.constsResolve env = true ∧
  ∃ ea : Expr .anon,
    Annot reqD ee ea ∧ Infer env .full reqD ea et ∧
    fvarBoundDeep ea ≤ reqD ∧ ea.wscopedB reqD = true ∧
    ea.constsResolve env = true ∧ ea.allLevelParamsDefined lps = true ∧
    (Ix.Kernel.exprHasBLP e.toExpr = false ∧ (Ix.Kernel.exprMetaFO e.toExpr).hasLet = false → ea = ee)

/-- Task-local annotate+infer relation (`annotInferC`). -/
def NbEAnnotInferRel (env : Env .anon) (lps : List LevelParam) (lets : NbELetStore)
    (reqD : Nat) (e ea ty : HExpr .anon) : Prop :=
  e.Wf ∧ ea.Wf ∧ ty.Wf ∧
  e.toExpr.letsBelow lets.count.toNat ∧
  ea.toExpr.letsBelow lets.count.toNat ∧
  ty.toExpr.letsBelow lets.count.toNat ∧
  let ee := expandLets lets e.toExpr
  let eea := expandLets lets ea.toExpr
  let et := expandLets lets ty.toExpr
  Annot reqD ee eea ∧ Infer env .full reqD eea et ∧
  fvarBoundDeep ee ≤ reqD ∧ fvarBoundDeep eea ≤ reqD ∧ fvarBoundDeep et ≤ reqD ∧
  eea.wscopedB reqD = true ∧ et.wscopedB reqD = true ∧
  eea.constsResolve env = true ∧ et.constsResolve env = true ∧
  eea.allLevelParamsDefined lps = true

/-- Immutable slot-indexed constant type instantiation relation (`constTyC`). -/
def NbEConstTyRel (ctxF : FinalHEnv .anon) (slot : UInt32) (us : List Level) (v : HExpr .anon) : Prop :=
  ∀ k hci, ctxF.findSlot? k = some (slot, hci) → hci.isTowerEntry = false →
    let cv := hci.toConstantVal
    v.Wf ∧ hHasNoLetFVar v = true ∧
    v.toExpr = cv.type.toExpr.instantiateLevelParams cv.levelParams us

/-- Immutable slot-indexed constant value instantiation relation (`constValC`). -/
def NbEConstValRel (ctxF : FinalHEnv .anon) (slot : UInt32) (us : List Level) (v : HExpr .anon) : Prop :=
  ∀ k cv val hint, ctxF.findSlot? k = some (slot, .defnInfo cv val hint) →
    us.length = cv.levelParams.length →
    v.Wf ∧ hHasNoLetFVar v = true ∧
    v.toExpr = val.toExpr.instantiateLevelParams cv.levelParams us

/-- **Persistent Between-Tasks Invariant (`NbECrossOnlyInv`):**
Certifies ALL cross-task caches + epoch bounds + `lets` array size invariant + `SubstMemo`/`InternCache`
without fixing `lps`, `taskLimit`, or task-local predicates! Invariant across ALL `PhaseATrace` steps! -/
structure NbECrossOnlyInv (ctxF : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (st : NbEWorkerState) : Prop where
  crossEpValid : ValidCrossEpoch st.curEpoch
  taskEpValid  : ValidTaskEpoch st.taskEpoch
  letsSizes    : st.lets.vals.size = st.lets.tys.size ∧ st.lets.tys.size = st.lets.depths.size
  whnfOk       : st.whnfC.Sound st.curEpoch st.taskEpoch
                   (NbERedCrossRel envAt) (fun _ _ _ => True)
  whnfCoreOk   : st.whnfCoreC.Sound st.curEpoch st.taskEpoch
                   (NbERedCrossRel envAt) (fun _ _ _ => True)
  whnfCheapOk  : st.whnfCoreCheapC.Sound st.curEpoch st.taskEpoch
                   (NbERedCrossRel envAt) (fun _ _ _ => True)
  inferOk      : st.inferC.Sound st.curEpoch st.taskEpoch
                   (NbEInferCrossRel envAt .full) (fun _ _ _ => True)
  inferIOOk    : st.inferIOC.Sound st.curEpoch st.taskEpoch
                   (NbEInferCrossRel envAt .io) (fun _ _ _ => True)
  defeqOk      : st.defeqC.Sound st.curEpoch st.taskEpoch
                   (NbEDefEqCrossRel envAt) (fun _ _ _ => True)
  inferUnannOk : st.inferUnannC.Sound st.taskEpoch (fun _ _ _ => True)
  annotInferOk : st.annotInferC.Sound st.taskEpoch (fun _ _ _ _ => True)
  lvlEquivOk   : st.lvlEquivC.Sound
  constTyOk    : st.constTyC.Sound (NbEConstTyRel ctxF)
  constValOk   : st.constValC.Sound (NbEConstValRel ctxF)
  substOk      : st.substM.BaseInv
  internOk     : st.internC.Wf

/-- **Master Active Per-Worker Invariant (`NbEWorkerInv`):**
Certifies ALL 11 semantic caches + `NbELetInv` + `SubstMemo.BaseInv` + `InternCache.Wf` +
disjoint 2-epoch ranges during an active task `(st.taskLimit, lps)`. -/
structure NbEWorkerInv (ctxF : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (lps : List LevelParam) (st : NbEWorkerState) : Prop where
  crossEpValid : ValidCrossEpoch st.curEpoch
  taskEpValid  : ValidTaskEpoch st.taskEpoch
  letsInv      : NbELetInv (envAt st.taskLimit) lps st.lets
  whnfOk       : st.whnfC.Sound st.curEpoch st.taskEpoch
                   (NbERedCrossRel envAt) (NbERedTaskRel (envAt st.taskLimit) st.lets)
  whnfCoreOk   : st.whnfCoreC.Sound st.curEpoch st.taskEpoch
                   (NbERedCrossRel envAt) (NbERedTaskRel (envAt st.taskLimit) st.lets)
  whnfCheapOk  : st.whnfCoreCheapC.Sound st.curEpoch st.taskEpoch
                   (NbERedCrossRel envAt) (NbERedTaskRel (envAt st.taskLimit) st.lets)
  inferOk      : st.inferC.Sound st.curEpoch st.taskEpoch
                   (NbEInferCrossRel envAt .full) (NbEInferTaskRel (envAt st.taskLimit) st.lets .full)
  inferIOOk    : st.inferIOC.Sound st.curEpoch st.taskEpoch
                   (NbEInferCrossRel envAt .io) (NbEInferTaskRel (envAt st.taskLimit) st.lets .io)
  defeqOk      : st.defeqC.Sound st.curEpoch st.taskEpoch
                   (NbEDefEqCrossRel envAt) (NbEDefEqTaskRel (envAt st.taskLimit) st.lets)
  inferUnannOk : st.inferUnannC.Sound st.taskEpoch
                   (NbEUnannInferRel (envAt st.taskLimit) lps st.lets)
  annotInferOk : st.annotInferC.Sound st.taskEpoch
                   (NbEAnnotInferRel (envAt st.taskLimit) lps st.lets)
  lvlEquivOk   : st.lvlEquivC.Sound
  constTyOk    : st.constTyC.Sound (NbEConstTyRel ctxF)
  constValOk   : st.constValC.Sound (NbEConstValRel ctxF)
  substOk      : st.substM.BaseInv
  internOk     : st.internC.Wf

theorem NbECrossOnlyInv.init (ctxF : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (isSmall : Bool) : NbECrossOnlyInv ctxF envAt (NbEWorkerState.init isSmall) where
  crossEpValid := initEpoch32_validCross
  taskEpValid  := initTaskEpoch32_validTask
  letsSizes    := (NbELetStore.empty_wf _).sizesEq
  whnfOk       := NbEExprMap.empty_sound _ _ _ initEpoch32_validCross initTaskEpoch32_validTask _ _
  whnfCoreOk   := NbEExprMap.empty_sound _ _ _ initEpoch32_validCross initTaskEpoch32_validTask _ _
  whnfCheapOk  := NbEExprMap.empty_sound _ _ _ initEpoch32_validCross initTaskEpoch32_validTask _ _
  inferOk      := NbEExprMap.empty_sound _ _ _ initEpoch32_validCross initTaskEpoch32_validTask _ _
  inferIOOk    := NbEExprMap.empty_sound _ _ _ initEpoch32_validCross initTaskEpoch32_validTask _ _
  defeqOk      := NbEPosDefEqMap.empty_sound _ _ _ initEpoch32_validCross initTaskEpoch32_validTask _ _
  inferUnannOk := NbEUnannInferMap.empty_sound _ _ initTaskEpoch32_validTask _
  annotInferOk := NbEAnnotInferMap.empty_sound _ _ initTaskEpoch32_validTask _
  lvlEquivOk   := NbELvlEquivMap.empty_sound _
  constTyOk    := NbEConstInstMap.empty_sound _ _
  constValOk   := NbEConstInstMap.empty_sound _ _
  substOk      := SubstMemo.empty_baseInv (by cases isSmall <;> decide)
  internOk     := InternCache.empty_wf _

theorem NbEWorkerInv.toCrossOnly {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) : NbECrossOnlyInv ctxF envAt st where
  crossEpValid := hinv.crossEpValid
  taskEpValid  := hinv.taskEpValid
  letsSizes    := hinv.letsInv.wf.sizesEq
  whnfOk       := NbEExprMap.monoTask hinv.whnfOk (fun _ _ _ _ => trivial)
  whnfCoreOk   := NbEExprMap.monoTask hinv.whnfCoreOk (fun _ _ _ _ => trivial)
  whnfCheapOk  := NbEExprMap.monoTask hinv.whnfCheapOk (fun _ _ _ _ => trivial)
  inferOk      := NbEExprMap.monoTask hinv.inferOk (fun _ _ _ _ => trivial)
  inferIOOk    := NbEExprMap.monoTask hinv.inferIOOk (fun _ _ _ _ => trivial)
  defeqOk      := NbEPosDefEqMap.monoTask hinv.defeqOk (fun _ _ _ _ => trivial)
  inferUnannOk := NbEUnannInferMap.mono hinv.inferUnannOk (fun _ _ _ _ => trivial)
  annotInferOk := NbEAnnotInferMap.mono hinv.annotInferOk (fun _ _ _ _ _ => trivial)
  lvlEquivOk   := hinv.lvlEquivOk
  constTyOk    := hinv.constTyOk
  constValOk   := hinv.constValOk
  substOk      := hinv.substOk
  internOk     := hinv.internOk

/-- **`beginTask` Upgrade:** Starting ANY new task `(newLim, newCaps, lps')` from persistent
`NbECrossOnlyInv` yields full active `NbEWorkerInv` in O(1), keeping ALL cross-task caches warm! -/
theorem NbECrossOnlyInv.beginTask_inv {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {st : NbEWorkerState} (hinv : NbECrossOnlyInv ctxF envAt st)
    (lps' : List LevelParam) (newLim newCaps : UInt32) :
    NbEWorkerInv ctxF envAt lps' (st.beginTask newLim newCaps) ∧
    (st.beginTask newLim newCaps).taskLimit = newLim ∧
    (st.beginTask newLim newCaps).taskCaps = newCaps ∧
    (st.beginTask newLim newCaps).lets.count = (0 : UInt32) := by
  have hnte := nextTaskEpoch_spec hinv.taskEpValid
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.beginTask
  have hResetLets : NbELetInv (envAt newLim) lps' lts.reset :=
    ⟨⟨by show (0 : UInt32).toNat ≤ nbeMaxLets; decide,
      by show (0 : UInt32).toNat ≤ lts.vals.size; exact Nat.zero_le _,
      hinv.letsSizes, fun _ hk => by unfold NbELetStore.reset at hk; exact nomatch hk⟩,
     fun _ hk => by unfold NbELetStore.reset at hk; exact nomatch hk⟩
  obtain ⟨hte'V, hte'Lt⟩ := hnte
  dsimp only
  cases hw : (nextTaskEpoch te).2 with
  | true =>
    simp only [↓reduceIte]
    refine ⟨?_, trivial, trivial, rfl⟩
    exact
      { crossEpValid := hinv.crossEpValid
        taskEpValid  := hte'V
        letsInv      := hResetLets
        whnfOk       := NbEExprMap.clearStamps_sound hinv.whnfOk hinv.crossEpValid hte'V
        whnfCoreOk   := NbEExprMap.clearStamps_sound hinv.whnfCoreOk hinv.crossEpValid hte'V
        whnfCheapOk  := NbEExprMap.clearStamps_sound hinv.whnfCheapOk hinv.crossEpValid hte'V
        inferOk      := NbEExprMap.clearStamps_sound hinv.inferOk hinv.crossEpValid hte'V
        inferIOOk    := NbEExprMap.clearStamps_sound hinv.inferIOOk hinv.crossEpValid hte'V
        defeqOk      := NbEPosDefEqMap.clearStamps_sound hinv.defeqOk hinv.crossEpValid hte'V
        inferUnannOk := NbEUnannInferMap.clearStamps_sound hinv.inferUnannOk hte'V
        annotInferOk := NbEAnnotInferMap.clearStamps_sound hinv.annotInferOk hte'V
        lvlEquivOk   := hinv.lvlEquivOk
        constTyOk    := hinv.constTyOk
        constValOk   := hinv.constValOk
        substOk      := hinv.substOk
        internOk     := InternCache.bump_wf hinv.internOk }
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt := hte'Lt hw
    refine ⟨?_, trivial, trivial, rfl⟩
    exact
      { crossEpValid := hinv.crossEpValid
        taskEpValid  := hte'V
        letsInv      := hResetLets
        whnfOk       := NbEExprMap.advanceTask_sound hinv.whnfOk hinv.crossEpValid hinv.taskEpValid hlt
        whnfCoreOk   := NbEExprMap.advanceTask_sound hinv.whnfCoreOk hinv.crossEpValid hinv.taskEpValid hlt
        whnfCheapOk  := NbEExprMap.advanceTask_sound hinv.whnfCheapOk hinv.crossEpValid hinv.taskEpValid hlt
        inferOk      := NbEExprMap.advanceTask_sound hinv.inferOk hinv.crossEpValid hinv.taskEpValid hlt
        inferIOOk    := NbEExprMap.advanceTask_sound hinv.inferIOOk hinv.crossEpValid hinv.taskEpValid hlt
        defeqOk      := NbEPosDefEqMap.advanceTask_sound hinv.defeqOk hinv.crossEpValid hinv.taskEpValid hlt
        inferUnannOk := NbEUnannInferMap.advanceTask_sound hinv.inferUnannOk hlt
        annotInferOk := NbEAnnotInferMap.advanceTask_sound hinv.annotInferOk hlt
        lvlEquivOk   := hinv.lvlEquivOk
        constTyOk    := hinv.constTyOk
        constValOk   := hinv.constValOk
        substOk      := hinv.substOk
        internOk     := InternCache.bump_wf hinv.internOk }

/-- Same-task evolution of `NbEWorkerState`: preserves `curEpoch`, `taskEpoch`, `taskLimit`,
`taskCaps`, and monotonically extends `lets` (`NbELetExt`). -/
structure NbEStateStep (st₁ st₂ : NbEWorkerState) : Prop where
  curEpEq  : st₂.curEpoch = st₁.curEpoch
  taskEpEq : st₂.taskEpoch = st₁.taskEpoch
  limEq    : st₂.taskLimit = st₁.taskLimit
  capsEq   : st₂.taskCaps = st₁.taskCaps
  letsExt  : NbELetExt st₁.lets st₂.lets

theorem NbEStateStep.refl (st : NbEWorkerState) : NbEStateStep st st :=
  ⟨rfl, rfl, rfl, rfl, NbELetExt.refl st.lets⟩

theorem NbEStateStep.trans {a b c : NbEWorkerState} (h1 : NbEStateStep a b) (h2 : NbEStateStep b c) :
    NbEStateStep a c :=
  ⟨h2.curEpEq.trans h1.curEpEq, h2.taskEpEq.trans h1.taskEpEq,
   h2.limEq.trans h1.limEq, h2.capsEq.trans h1.capsEq, h1.letsExt.trans h2.letsExt⟩

theorem NbEWorkerState.pushLet_inv {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st)
    {val ty : HExpr .anon} {depth : Nat}
    (hvWf : val.Wf) (htWf : ty.Wf)
    (hvBelow : val.toExpr.letsBelow st.lets.count.toNat)
    (htBelow : ty.toExpr.letsBelow st.lets.count.toNat)
    (hLb : (expandLets st.lets val.toExpr).bvarBound = 0)
    (hFvV : fvarBoundDeep (expandLets st.lets val.toExpr) ≤ depth)
    (hFvT : fvarBoundDeep (expandLets st.lets ty.toExpr) ≤ depth)
    (hWsV : (expandLets st.lets val.toExpr).wscopedB depth = true)
    (hWsT : (expandLets st.lets ty.toExpr).wscopedB depth = true)
    (hCrV : (expandLets st.lets val.toExpr).constsResolve (envAt st.taskLimit) = true)
    (hCrT : (expandLets st.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true)
    (hLpV : (expandLets st.lets val.toExpr).allLevelParamsDefined lps = true)
    (hInf : Infer (envAt st.taskLimit) .full depth
              (expandLets st.lets val.toExpr) (expandLets st.lets ty.toExpr)) :
    let (st', idx) := st.pushLet val ty depth
    NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
    (idx ≠ 0 →
      idx = nbeLetFVarBase + st.lets.count.toNat ∧
      st'.lets.count.toNat = st.lets.count.toNat + 1 ∧
      depth < nbeLetFVarBase ∧
      st'.lets.getVal? idx = some val ∧
      st'.lets.tys.getD st.lets.count.toNat HExpr.dummy = ty ∧
      st'.lets.getDepth st.lets.count.toNat = depth) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.pushLet; dsimp only
  obtain ⟨hlts', hext, hnz⟩ :=
    hinv.letsInv.push hvWf htWf hvBelow htBelow hLb hFvV hFvT hWsV hWsT hCrV hCrT hLpV hInf
  let lts1 := (lts.push val ty depth).1
  have hEq : ∀ {e : Expr .anon}, e.letsBelow lts.count.toNat → expandLets lts1 e = expandLets lts e :=
    fun he => expandLets_ext_eq hinv.letsInv.wf hlts'.wf hext he
  have hRedM : ∀ d k v, NbERedTaskRel (envAt tl) lts d k v → NbERedTaskRel (envAt tl) lts1 d k v := by
    rintro d k v ⟨hk, hv, hkb, hvb, hr, hf1, hf2, hws, hcr⟩
    exact ⟨hk, hv, hkb.mono hext.countLe, hvb.mono hext.countLe,
           by rw [hEq hkb, hEq hvb]; exact hr,
           by rw [hEq hkb]; exact hf1, by rw [hEq hvb]; exact hf2,
           by rw [hEq hvb]; exact hws, by rw [hEq hvb]; exact hcr⟩
  have hInfM : ∀ g d k v, NbEInferTaskRel (envAt tl) lts g d k v → NbEInferTaskRel (envAt tl) lts1 g d k v := by
    rintro g d k v ⟨hk, hv, hkb, hvb, hi, hf1, hf2, hws, hcr1, hcr2⟩
    exact ⟨hk, hv, hkb.mono hext.countLe, hvb.mono hext.countLe,
           by rw [hEq hkb, hEq hvb]; exact hi,
           by rw [hEq hkb]; exact hf1, by rw [hEq hvb]; exact hf2,
           by rw [hEq hvb]; exact hws,
           by rw [hEq hkb]; exact hcr1, by rw [hEq hvb]; exact hcr2⟩
  have hDefM : ∀ d a b, NbEDefEqTaskRel (envAt tl) lts d a b → NbEDefEqTaskRel (envAt tl) lts1 d a b := by
    rintro d a b ⟨ha, hb, hab, hbb, hd, hf1, hf2⟩
    exact ⟨ha, hb, hab.mono hext.countLe, hbb.mono hext.countLe,
           by rw [hEq hab, hEq hbb]; exact hd,
           by rw [hEq hab]; exact hf1, by rw [hEq hbb]; exact hf2⟩
  have hUnM : ∀ d e t, NbEUnannInferRel (envAt tl) lps lts d e t → NbEUnannInferRel (envAt tl) lps lts1 d e t := by
    rintro d e t ⟨he, ht, heb, htb, hf1, hf2, hwsT, hcr, ea, hann, hinf, hfa, hwsA, hca, hla, hsim⟩
    exact ⟨he, ht, heb.mono hext.countLe, htb.mono hext.countLe,
           by rw [hEq heb]; exact hf1, by rw [hEq htb]; exact hf2,
           by rw [hEq htb]; exact hwsT, by rw [hEq htb]; exact hcr,
           ea, by rw [hEq heb]; exact hann, by rw [hEq htb]; exact hinf, hfa, hwsA, hca, hla,
           fun h => by rw [hEq heb]; exact hsim h⟩
  have hAnM : ∀ d e ea t, NbEAnnotInferRel (envAt tl) lps lts d e ea t → NbEAnnotInferRel (envAt tl) lps lts1 d e ea t := by
    rintro d e ea t ⟨he, hea, ht, heb, heab, htb, hann, hinf, hf1, hf2, hf3, hwsA, hwsT, hc1, hc2, hl1⟩
    exact ⟨he, hea, ht, heb.mono hext.countLe, heab.mono hext.countLe, htb.mono hext.countLe,
           by rw [hEq heb, hEq heab]; exact hann, by rw [hEq heab, hEq htb]; exact hinf,
           by rw [hEq heb]; exact hf1, by rw [hEq heab]; exact hf2, by rw [hEq htb]; exact hf3,
           by rw [hEq heab]; exact hwsA, by rw [hEq htb]; exact hwsT,
           by rw [hEq heab]; exact hc1, by rw [hEq htb]; exact hc2,
           by rw [hEq heab]; exact hl1⟩
  refine ⟨?_, ⟨rfl, rfl, rfl, rfl, hext⟩, hnz⟩
  exact
    { crossEpValid := hinv.crossEpValid
      taskEpValid  := hinv.taskEpValid
      letsInv      := hlts'
      whnfOk       := NbEExprMap.monoTask hinv.whnfOk hRedM
      whnfCoreOk   := NbEExprMap.monoTask hinv.whnfCoreOk hRedM
      whnfCheapOk  := NbEExprMap.monoTask hinv.whnfCheapOk hRedM
      inferOk      := NbEExprMap.monoTask hinv.inferOk (hInfM .full)
      inferIOOk    := NbEExprMap.monoTask hinv.inferIOOk (hInfM .io)
      defeqOk      := NbEPosDefEqMap.monoTask hinv.defeqOk hDefM
      inferUnannOk := NbEUnannInferMap.mono hinv.inferUnannOk hUnM
      annotInferOk := NbEAnnotInferMap.mono hinv.annotInferOk hAnM
      lvlEquivOk   := hinv.lvlEquivOk
      constTyOk    := hinv.constTyOk
      constValOk   := hinv.constValOk
      substOk      := hinv.substOk
      internOk     := hinv.internOk }

/-! ## Section 4: Cache Setter Preservation & High-Level Hit-Lifting Lemmas -/

theorem NbEWorkerInv.setDefEqFail {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) (a b : HExpr .anon) :
    NbEWorkerInv ctxF envAt lps (st.setDefEqFail a b) ∧ NbEStateStep st (st.setDefEqFail a b) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setDefEqFail; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk,
          hinv.whnfCheapOk, hinv.inferOk, hinv.inferIOOk, hinv.defeqOk, hinv.inferUnannOk,
          hinv.annotInferOk, hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk, hinv.substOk, hinv.internOk⟩,
         ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.getOrComputeNpMask {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) (slot : UInt32) (ty : HExpr .anon) :
    let r := st.getOrComputeNpMask taskCtx slot ty
    NbEWorkerInv ctxF envAt lps r.1 ∧ NbEStateStep st r.1 := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.getOrComputeNpMask
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk,
          hinv.whnfCheapOk, hinv.inferOk, hinv.inferIOOk, hinv.defeqOk, hinv.inferUnannOk,
          hinv.annotInferOk, hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk, hinv.substOk, hinv.internOk⟩,
         ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setLvlEquiv {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {u v : Level} {res : Bool}
    (hres : res = true → ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v) :
    NbEWorkerInv ctxF envAt lps (st.setLvlEquiv u v res) ∧ NbEStateStep st (st.setLvlEquiv u v res) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setLvlEquiv; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk,
          hinv.whnfCheapOk, hinv.inferOk, hinv.inferIOOk, hinv.defeqOk, hinv.inferUnannOk,
          hinv.annotInferOk, NbELvlEquivMap.insert_sound hinv.lvlEquivOk hres, hinv.constTyOk, hinv.constValOk,
          hinv.substOk, hinv.internOk⟩, ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setConstTy {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {slot : UInt32} {us : List Level} {ty : HExpr .anon}
    (hP : slot ≠ (0 : UInt32) → NbEConstTyRel ctxF slot us ty) :
    NbEWorkerInv ctxF envAt lps (st.setConstTy slot us ty) ∧ NbEStateStep st (st.setConstTy slot us ty) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setConstTy; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk,
          hinv.whnfCheapOk, hinv.inferOk, hinv.inferIOOk, hinv.defeqOk, hinv.inferUnannOk,
          hinv.annotInferOk, hinv.lvlEquivOk, NbEConstInstMap.insert_sound hinv.constTyOk hP, hinv.constValOk,
          hinv.substOk, hinv.internOk⟩, ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setConstVal {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {slot : UInt32} {us : List Level} {v : HExpr .anon}
    (hP : slot ≠ (0 : UInt32) → NbEConstValRel ctxF slot us v) :
    NbEWorkerInv ctxF envAt lps (st.setConstVal slot us v) ∧ NbEStateStep st (st.setConstVal slot us v) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setConstVal; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk,
          hinv.whnfCheapOk, hinv.inferOk, hinv.inferIOOk, hinv.defeqOk, hinv.inferUnannOk,
          hinv.annotInferOk, hinv.lvlEquivOk, hinv.constTyOk, NbEConstInstMap.insert_sound hinv.constValOk hP,
          hinv.substOk, hinv.internOk⟩, ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setWhnf {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {k v : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hC : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true →
      NbERedCrossRel envAt st.taskLimit st.taskCaps k v)
    (hT : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false →
      NbERedTaskRel (envAt st.taskLimit) st.lets depth k v) :
    NbEWorkerInv ctxF envAt lps (st.setWhnf k v depth) ∧ NbEStateStep st (st.setWhnf k v depth) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setWhnf; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv,
          NbEExprMap.insert_sound hinv.whnfOk hinv.crossEpValid hinv.taskEpValid hdLt hC hT,
          hinv.whnfCoreOk, hinv.whnfCheapOk, hinv.inferOk, hinv.inferIOOk, hinv.defeqOk,
          hinv.inferUnannOk, hinv.annotInferOk, hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk,
          hinv.substOk, hinv.internOk⟩, ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setWhnfCore {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {k v : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hC : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true →
      NbERedCrossRel envAt st.taskLimit st.taskCaps k v)
    (hT : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false →
      NbERedTaskRel (envAt st.taskLimit) st.lets depth k v) :
    NbEWorkerInv ctxF envAt lps (st.setWhnfCore k v depth) ∧ NbEStateStep st (st.setWhnfCore k v depth) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setWhnfCore; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk,
          NbEExprMap.insert_sound hinv.whnfCoreOk hinv.crossEpValid hinv.taskEpValid hdLt hC hT,
          hinv.whnfCheapOk, hinv.inferOk, hinv.inferIOOk, hinv.defeqOk,
          hinv.inferUnannOk, hinv.annotInferOk, hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk,
          hinv.substOk, hinv.internOk⟩, ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setWhnfCoreCheap {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {k v : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hC : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true →
      NbERedCrossRel envAt st.taskLimit st.taskCaps k v)
    (hT : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false →
      NbERedTaskRel (envAt st.taskLimit) st.lets depth k v) :
    NbEWorkerInv ctxF envAt lps (st.setWhnfCoreCheap k v depth) ∧ NbEStateStep st (st.setWhnfCoreCheap k v depth) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setWhnfCoreCheap; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk,
          NbEExprMap.insert_sound hinv.whnfCheapOk hinv.crossEpValid hinv.taskEpValid hdLt hC hT,
          hinv.inferOk, hinv.inferIOOk, hinv.defeqOk,
          hinv.inferUnannOk, hinv.annotInferOk, hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk,
          hinv.substOk, hinv.internOk⟩, ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setInfer {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {k v : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hC : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true →
      NbEInferCrossRel envAt .full st.taskLimit st.taskCaps k v)
    (hT : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false →
      NbEInferTaskRel (envAt st.taskLimit) st.lets .full depth k v) :
    NbEWorkerInv ctxF envAt lps (st.setInfer k v depth) ∧ NbEStateStep st (st.setInfer k v depth) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setInfer; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk, hinv.whnfCheapOk,
          NbEExprMap.insert_sound hinv.inferOk hinv.crossEpValid hinv.taskEpValid hdLt hC hT,
          hinv.inferIOOk, hinv.defeqOk, hinv.inferUnannOk, hinv.annotInferOk,
          hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk, hinv.substOk, hinv.internOk⟩,
         ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setInferIO {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {k v : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hC : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true →
      NbEInferCrossRel envAt .io st.taskLimit st.taskCaps k v)
    (hT : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false →
      NbEInferTaskRel (envAt st.taskLimit) st.lets .io depth k v) :
    NbEWorkerInv ctxF envAt lps (st.setInferIO k v depth) ∧ NbEStateStep st (st.setInferIO k v depth) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setInferIO; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk, hinv.whnfCheapOk,
          hinv.inferOk, NbEExprMap.insert_sound hinv.inferIOOk hinv.crossEpValid hinv.taskEpValid hdLt hC hT,
          hinv.defeqOk, hinv.inferUnannOk, hinv.annotInferOk,
          hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk, hinv.substOk, hinv.internOk⟩,
         ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setDefEqPos {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {a b : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hC : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = true →
      NbEDefEqCrossRel envAt st.taskLimit st.taskCaps a b)
    (hT : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = false →
      NbEDefEqTaskRel (envAt st.taskLimit) st.lets depth a b) :
    NbEWorkerInv ctxF envAt lps (st.setDefEqPos a b depth) ∧ NbEStateStep st (st.setDefEqPos a b depth) := by
  have hSymC : ∀ rl ec x y, NbEDefEqCrossRel envAt rl ec x y → NbEDefEqCrossRel envAt rl ec y x := by
    rintro rl ec x y ⟨hx, hy, hnx, hny, hd⟩
    exact ⟨hy, hx, hny, hnx, by rw [Nat.max_comm]; exact hd.symm⟩
  have hSymT : ∀ d x y, NbEDefEqTaskRel (envAt st.taskLimit) st.lets d x y →
      NbEDefEqTaskRel (envAt st.taskLimit) st.lets d y x := by
    rintro d x y ⟨hx, hy, hxb, hyb, hd, hf1, hf2⟩
    exact ⟨hy, hx, hyb, hxb, hd.symm, hf2, hf1⟩
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setDefEqPos; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk, hinv.whnfCheapOk,
          hinv.inferOk, hinv.inferIOOk,
          NbEPosDefEqMap.insert_sound hinv.defeqOk hinv.crossEpValid hinv.taskEpValid hSymC hSymT hdLt hC hT,
          hinv.inferUnannOk, hinv.annotInferOk,
          hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk, hinv.substOk, hinv.internOk⟩,
         ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setInferUnann {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {e ty : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hP : NbEUnannInferRel (envAt st.taskLimit) lps st.lets depth e ty) :
    NbEWorkerInv ctxF envAt lps (st.setInferUnann e ty depth) ∧ NbEStateStep st (st.setInferUnann e ty depth) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setInferUnann; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk, hinv.whnfCheapOk,
          hinv.inferOk, hinv.inferIOOk, hinv.defeqOk,
          NbEUnannInferMap.insert_sound hinv.inferUnannOk hdLt hP, hinv.annotInferOk,
          hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk, hinv.substOk, hinv.internOk⟩,
         ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.setAnnotInfer {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {e ea ty : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hP : NbEAnnotInferRel (envAt st.taskLimit) lps st.lets depth e ea ty) :
    NbEWorkerInv ctxF envAt lps (st.setAnnotInfer e ea ty depth) ∧ NbEStateStep st (st.setAnnotInfer e ea ty depth) := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.setAnnotInfer; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk, hinv.whnfCheapOk,
          hinv.inferOk, hinv.inferIOOk, hinv.defeqOk, hinv.inferUnannOk,
          NbEAnnotInferMap.insert_sound hinv.annotInferOk hdLt hP,
          hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk, hinv.substOk, hinv.internOk⟩,
         ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerInv.storeWhnfChain {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {pend : List (HExpr .anon)} {v : HExpr .anon}
    {depth : Nat} (hdLt : ∀ k ∈ pend, natMax (HExpr.fvarBound k) depth < 2 ^ 64)
    (hpC : ∀ k ∈ pend, (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true →
      NbERedCrossRel envAt st.taskLimit st.taskCaps k v)
    (hpT : ∀ k ∈ pend, (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false →
      NbERedTaskRel (envAt st.taskLimit) st.lets (natMax (HExpr.fvarBound k) depth) k v) :
    NbEWorkerInv ctxF envAt lps (st.storeWhnfChain pend v depth) ∧
    NbEStateStep st (st.storeWhnfChain pend v depth) := by
  have hlist : ∀ (ks : List (HExpr .anon)) (m : NbEExprMap),
      m.Sound st.curEpoch st.taskEpoch (NbERedCrossRel envAt) (NbERedTaskRel (envAt st.taskLimit) st.lets) →
      (∀ k ∈ ks, natMax (HExpr.fvarBound k) depth < 2 ^ 64) →
      (∀ k ∈ ks, (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true →
        NbERedCrossRel envAt st.taskLimit st.taskCaps k v) →
      (∀ k ∈ ks, (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = false →
        NbERedTaskRel (envAt st.taskLimit) st.lets (natMax (HExpr.fvarBound k) depth) k v) →
      (NbEWorkerState.setWhnfList v depth st.taskLimit st.taskCaps st.curEpoch st.taskEpoch ks m).Sound
        st.curEpoch st.taskEpoch (NbERedCrossRel envAt) (NbERedTaskRel (envAt st.taskLimit) st.lets) := by
    intro ks
    induction ks with
    | nil => intro m hm _ _ _; exact hm
    | cons k rest ih =>
      intro m hm hdl hC hT
      unfold NbEWorkerState.setWhnfList
      simp only [nbe_u32_or_zero]
      exact ih _ (NbEExprMap.insert_sound hm hinv.crossEpValid hinv.taskEpValid (hdl k (List.mem_cons_self ..))
        (hC k (List.mem_cons_self ..)) (hT k (List.mem_cons_self ..)))
        (fun x hx => hdl x (List.mem_cons_of_mem _ hx))
        (fun x hx => hC x (List.mem_cons_of_mem _ hx))
        (fun x hx => hT x (List.mem_cons_of_mem _ hx))
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.storeWhnfChain; dsimp only
  exact ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hlist pend wc hinv.whnfOk hdLt hpC hpT,
          hinv.whnfCoreOk, hinv.whnfCheapOk, hinv.inferOk, hinv.inferIOOk, hinv.defeqOk,
          hinv.inferUnannOk, hinv.annotInferOk, hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk,
          hinv.substOk, hinv.internOk⟩, ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

/-! ### High-Level Lookup Lifting Lemmas (Automatic `EnvExt` + `lift_fvarBound`!) -/

theorem NbEWorkerInv.redCache_hit {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt) (_hinv : NbEWorkerInv ctxF envAt lps st)
    {m : NbEExprMap}
    (hm : m.Sound st.curEpoch st.taskEpoch
            (NbERedCrossRel envAt) (NbERedTaskRel (envAt st.taskLimit) st.lets))
    {k v : HExpr .anon} {depth : Nat} (hkWf : k.Wf) (hdLt : depth < 2 ^ 64)
    (hfvK : fvarBoundDeep (expandLets st.lets k.toExpr) ≤ depth)
    (hget : m.get? k depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps = some v) :
    v.Wf ∧ v.toExpr.letsBelow st.lets.count.toNat ∧
    let env := envAt st.taskLimit
    Red env depth (expandLets st.lets k.toExpr) (expandLets st.lets v.toExpr) ∧
    fvarBoundDeep (expandLets st.lets v.toExpr) ≤ depth ∧
    (expandLets st.lets v.toExpr).wscopedB depth = true ∧
    (expandLets st.lets v.toExpr).constsResolve env = true := by
  have hg := NbEExprMap.get?_sound hm hdLt hget
  by_cases hcr : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true
  · rw [ite_eq_left hcr] at hg
    obtain ⟨k0, rl, ec, hkeq, hrle, _, hk0Wf, hvWf, hnoK0, hnoV, hred, hfvV, hwsV, hcrV⟩ := hg
    have hnoK : hHasNoLetFVar k = true := (Bool.and_eq_true _ _).mp hcr |>.2
    have hext : EnvExt (envAt rl) (envAt st.taskLimit) := htl.mono hrle
    have hredW := Red.weaken hext hred
    have hcrW := expr_constsResolve_mono hext hcrV
    have hexpK : expandLets st.lets k.toExpr = k0.toExpr := by
      rw [expandLets_of_hHasNoLetFVar st.lets hkWf hnoK, hkeq]
    have hexpV : expandLets st.lets v.toExpr = v.toExpr :=
      expandLets_of_hHasNoLetFVar st.lets hvWf hnoV
    have hfvK0 : fvarBoundDeep k0.toExpr ≤ depth := by rwa [hexpK] at hfvK
    refine ⟨hvWf, (letsBelow_zero_of_hHasNoLetFVar hvWf hnoV).mono (Nat.zero_le _), ?_, ?_, ?_, ?_⟩
    · rw [hexpK, hexpV]
      exact Ix.Kernel.Red.lift_fvarBound (htl.storeClosed _) hfvK0 (Nat.le_refl _) hfvV hredW
    · rw [hexpV]; exact Nat.le_trans hfvV hfvK0
    · rw [hexpV]; exact wscopedB_mono hfvK0 hwsV
    · rw [hexpV]; exact hcrW
  · rw [ite_eq_right hcr] at hg
    obtain ⟨k0, reqD, hkeq, hrdle, hk0Wf, hvWf, hk0b, hvb, hred, hfvK0, hfvV, hwsV, hcrV⟩ := hg
    refine ⟨hvWf, hvb, ?_, ?_, wscopedB_mono hrdle hwsV, hcrV⟩
    · rw [← hkeq]
      exact Ix.Kernel.Red.lift_fvarBound (htl.storeClosed _) hrdle hfvK0 hfvV hred
    · exact Nat.le_trans hfvV hrdle

theorem NbEWorkerInv.inferCache_hit {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt) (_hinv : NbEWorkerInv ctxF envAt lps st)
    {m : NbEExprMap} {g : Grade}
    (hm : m.Sound st.curEpoch st.taskEpoch
            (NbEInferCrossRel envAt g) (NbEInferTaskRel (envAt st.taskLimit) st.lets g))
    {k v : HExpr .anon} {depth : Nat} (hkWf : k.Wf) (hdLt : depth < 2 ^ 64)
    (hfvK : fvarBoundDeep (expandLets st.lets k.toExpr) ≤ depth)
    (hget : m.get? k depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps = some v) :
    v.Wf ∧ v.toExpr.letsBelow st.lets.count.toNat ∧
    let env := envAt st.taskLimit
    Infer env g depth (expandLets st.lets k.toExpr) (expandLets st.lets v.toExpr) ∧
    fvarBoundDeep (expandLets st.lets v.toExpr) ≤ depth ∧
    (expandLets st.lets v.toExpr).wscopedB depth = true ∧
    (expandLets st.lets k.toExpr).constsResolve env = true ∧
    (expandLets st.lets v.toExpr).constsResolve env = true := by
  have hg := NbEExprMap.get?_sound hm hdLt hget
  by_cases hcr : (hIsCrossCacheSize k.metaW && hHasNoLetFVar k) = true
  · rw [ite_eq_left hcr] at hg
    obtain ⟨k0, rl, ec, hkeq, hrle, _, hk0Wf, hvWf, hnoK0, hnoV, hinf, hfvV, hwsV, hcrK, hcrV⟩ := hg
    have hnoK : hHasNoLetFVar k = true := (Bool.and_eq_true _ _).mp hcr |>.2
    have hext : EnvExt (envAt rl) (envAt st.taskLimit) := htl.mono hrle
    have hinfW := Infer.weaken hext hinf
    have hexpK : expandLets st.lets k.toExpr = k0.toExpr := by
      rw [expandLets_of_hHasNoLetFVar st.lets hkWf hnoK, hkeq]
    have hexpV : expandLets st.lets v.toExpr = v.toExpr :=
      expandLets_of_hHasNoLetFVar st.lets hvWf hnoV
    have hfvK0 : fvarBoundDeep k0.toExpr ≤ depth := by rwa [hexpK] at hfvK
    refine ⟨hvWf, (letsBelow_zero_of_hHasNoLetFVar hvWf hnoV).mono (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexpK, hexpV]
      exact Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed _) hfvK0 (Nat.le_refl _) hfvV hinfW
    · rw [hexpV]; exact Nat.le_trans hfvV hfvK0
    · rw [hexpV]; exact wscopedB_mono hfvK0 hwsV
    · rw [hexpK]; exact expr_constsResolve_mono hext hcrK
    · rw [hexpV]; exact expr_constsResolve_mono hext hcrV
  · rw [ite_eq_right hcr] at hg
    obtain ⟨k0, reqD, hkeq, hrdle, hk0Wf, hvWf, hk0b, hvb, hinf, hfvK0, hfvV, hwsV, hcrK, hcrV⟩ := hg
    refine ⟨hvWf, hvb, ?_, Nat.le_trans hfvV hrdle, wscopedB_mono hrdle hwsV, by rw [← hkeq]; exact hcrK, hcrV⟩
    rw [← hkeq]
    exact Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed _) hrdle hfvK0 hfvV hinf

theorem NbEWorkerInv.defeqCache_hit {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt) (hinv : NbEWorkerInv ctxF envAt lps st)
    {a b : HExpr .anon} {depth : Nat} (haWf : a.Wf) (hbWf : b.Wf) (hdLt : depth < 2 ^ 64)
    (hfvA : fvarBoundDeep (expandLets st.lets a.toExpr) ≤ depth)
    (hfvB : fvarBoundDeep (expandLets st.lets b.toExpr) ≤ depth)
    (hcont : st.defeqC.contains a b depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps = true) :
    DefEq (envAt st.taskLimit) depth
      (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr) := by
  have hSymC : ∀ rl ec x y, NbEDefEqCrossRel envAt rl ec x y → NbEDefEqCrossRel envAt rl ec y x := by
    rintro rl ec x y ⟨hx, hy, hnx, hny, hd⟩
    exact ⟨hy, hx, hny, hnx, by rw [Nat.max_comm]; exact hd.symm⟩
  have hSymT : ∀ d x y, NbEDefEqTaskRel (envAt st.taskLimit) st.lets d x y →
      NbEDefEqTaskRel (envAt st.taskLimit) st.lets d y x := by
    rintro d x y ⟨hx, hy, hxb, hyb, hd, hf1, hf2⟩
    exact ⟨hy, hx, hyb, hxb, hd.symm, hf2, hf1⟩
  have hg := NbEPosDefEqMap.contains_sound hinv.defeqOk hSymC hSymT hdLt hcont
  by_cases hcr : (hIsCrossCacheSize a.metaW && hIsCrossCacheSize b.metaW && hHasNoLetFVar a && hHasNoLetFVar b) = true
  · rw [ite_eq_left hcr] at hg
    obtain ⟨a0, b0, rl, ec, haeq, hbeq, hrle, _, _, _, _, _, hde⟩ := hg
    simp only [Bool.and_eq_true] at hcr
    have hexpA : expandLets st.lets a.toExpr = a0.toExpr := by
      rw [expandLets_of_hHasNoLetFVar st.lets haWf hcr.1.2, haeq]
    have hexpB : expandLets st.lets b.toExpr = b0.toExpr := by
      rw [expandLets_of_hHasNoLetFVar st.lets hbWf hcr.2, hbeq]
    have hfvA0 : fvarBoundDeep a0.toExpr ≤ depth := by rwa [hexpA] at hfvA
    have hfvB0 : fvarBoundDeep b0.toExpr ≤ depth := by rwa [hexpB] at hfvB
    rw [hexpA, hexpB]
    exact Ix.Kernel.DefEq.lift_fvarBound (htl.storeClosed _) (Nat.max_le.mpr ⟨hfvA0, hfvB0⟩)
      (Nat.le_max_left _ _) (Nat.le_max_right _ _) (DefEq.weaken (htl.mono hrle) hde)
  · rw [ite_eq_right hcr] at hg
    obtain ⟨a0, b0, reqD, haeq, hbeq, hrdle, _, _, _, _, hde, hfvA0, hfvB0⟩ := hg
    rw [← haeq, ← hbeq]
    exact Ix.Kernel.DefEq.lift_fvarBound (htl.storeClosed _) hrdle hfvA0 hfvB0 hde

theorem NbEWorkerInv.inferUnann_hit {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt) (hinv : NbEWorkerInv ctxF envAt lps st)
    {e ty : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hget : st.inferUnannC.get? e depth st.taskEpoch = some ty) :
    ty.Wf ∧ ty.toExpr.letsBelow st.lets.count.toNat ∧
    let env := envAt st.taskLimit
    let ee := expandLets st.lets e.toExpr
    let et := expandLets st.lets ty.toExpr
    fvarBoundDeep et ≤ depth ∧ et.wscopedB depth = true ∧
    et.constsResolve env = true ∧
    ∃ ea : Expr .anon,
      Annot depth ee ea ∧ Infer env .full depth ea et ∧
      fvarBoundDeep ea ≤ depth ∧ ea.wscopedB depth = true ∧
      ea.constsResolve env = true ∧ ea.allLevelParamsDefined lps = true ∧
      (Ix.Kernel.exprHasBLP e.toExpr = false ∧ (Ix.Kernel.exprMetaFO e.toExpr).hasLet = false → ea = ee) := by
  obtain ⟨e0, reqD, heq, hrdle, _, htyWf, _, htyb, hfvE, hfvT, hwsT, hcrT, ea, hann, hinf, hfvA, hwsA, hcrA, hlpA, hsim⟩ :=
    NbEUnannInferMap.get?_sound hinv.inferUnannOk hdLt hget
  refine ⟨htyWf, htyb, Nat.le_trans hfvT hrdle, wscopedB_mono hrdle hwsT, hcrT, ea,
          ?_, ?_, Nat.le_trans hfvA hrdle, wscopedB_mono hrdle hwsA, hcrA, hlpA,
          fun h => by rw [← heq]; exact hsim (by rw [heq]; exact h)⟩
  · rw [← heq]; exact Ix.Kernel.Annot.lift_fvarBound hrdle hfvE hfvA hann
  · exact Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed _) hrdle hfvA hfvT hinf

theorem NbEWorkerInv.annotInfer_hit {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt) (hinv : NbEWorkerInv ctxF envAt lps st)
    {e ea ty : HExpr .anon} {depth : Nat} (hdLt : depth < 2 ^ 64)
    (hget : st.annotInferC.getHit e depth st.taskEpoch = .hit ea ty) :
    ea.Wf ∧ ty.Wf ∧ ea.toExpr.letsBelow st.lets.count.toNat ∧ ty.toExpr.letsBelow st.lets.count.toNat ∧
    let env := envAt st.taskLimit
    let ee := expandLets st.lets e.toExpr
    let eea := expandLets st.lets ea.toExpr
    let et := expandLets st.lets ty.toExpr
    Annot depth ee eea ∧ Infer env .full depth eea et ∧
    fvarBoundDeep eea ≤ depth ∧ fvarBoundDeep et ≤ depth ∧
    eea.wscopedB depth = true ∧ et.wscopedB depth = true ∧
    eea.constsResolve env = true ∧ et.constsResolve env = true ∧
    eea.allLevelParamsDefined lps = true := by
  obtain ⟨e0, reqD, heq, hrdle, _, heaWf, htyWf, _, heab, htyb, hann, hinf,
          hfvE, hfvA, hfvT, hwsA, hwsT, hcrA, hcrT, hlpA⟩ :=
    NbEAnnotInferMap.getHit_sound hinv.annotInferOk hdLt hget
  refine ⟨heaWf, htyWf, heab, htyb, ?_, ?_, Nat.le_trans hfvA hrdle, Nat.le_trans hfvT hrdle,
          wscopedB_mono hrdle hwsA, wscopedB_mono hrdle hwsT, hcrA, hcrT, hlpA⟩
  · rw [← heq]; exact Ix.Kernel.Annot.lift_fvarBound hrdle hfvE hfvA hann
  · exact Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed _) hrdle hfvA hfvT hinf

/-! ## Section 5: Linear `SubstMemo` / `InternCache` Wrapper Specs on `NbEWorkerState` -/

private theorem NbEWorkerInv.replaceSmInc {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {wc wcc wch ic iio} {dc} {dfc} {iuc} {aic} {lc} {ctc cvc} {npm} {lts}
    {sm sm' : SubstMemo .anon} {inc inc' : InternCache .anon} {ep te tl tc}
    (hinv : NbEWorkerInv ctxF envAt lps ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩)
    (hsm' : sm'.BaseInv) (hinc' : inc'.Wf) :
    NbEWorkerInv ctxF envAt lps ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm', inc', ep, te, tl, tc⟩ ∧
    NbEStateStep ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
                 ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm', inc', ep, te, tl, tc⟩ :=
  ⟨⟨hinv.crossEpValid, hinv.taskEpValid, hinv.letsInv, hinv.whnfOk, hinv.whnfCoreOk,
    hinv.whnfCheapOk, hinv.inferOk, hinv.inferIOOk, hinv.defeqOk, hinv.inferUnannOk,
    hinv.annotInferOk, hinv.lvlEquivOk, hinv.constTyOk, hinv.constValOk, hsm', hinc'⟩,
   ⟨rfl, rfl, rfl, rfl, NbELetExt.refl lts⟩⟩

theorem NbEWorkerState.expandLetsS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {e : HExpr .anon}
    (he : e.Wf) (hbel : e.toExpr.letsBelow st.lets.count.toNat) :
    let r := st.expandLetsS e
    r.val.Wf ∧ hHasNoLetFVar r.val = true ∧ r.val.toExpr = expandLets st.lets e.toExpr ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.expandLetsS
  by_cases hno : hHasNoLetFVar e = true
  · rw [ite_eq_left hno]
    exact ⟨he, hno, (expandLets_of_hHasNoLetFVar st.lets he hno).symm, hinv, NbEStateStep.refl st⟩
  · rw [ite_eq_right hno]
    rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
    obtain ⟨hvWf, hvTo, hsm', hinc'⟩ := nbeExpandLetsDeep_spec hinv.letsInv.wf (lts.count.toNat + 1) he
      (hbel.mono (Nat.le_succ _)) (SubstMemo.bump_opOk (ExpandLetsOp lts) hinv.substOk) hinv.internOk
    have hnoV : hHasNoLetFVar (nbeExpandLetsDeep (lts.count.toNat + 1) lts e sm.bump inc).val = true :=
      (letsBelow_zero_iff_hHasNoLetFVar hvWf).mpr (hvTo ▸ expandLets_noLetFVar hinv.letsInv.wf hbel)
    have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hinc'
    exact ⟨hvWf, hnoV, hvTo, hi', hst'⟩

theorem NbEWorkerState.expandLetsListS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} :
    ∀ {es : List (HExpr .anon)} {st : NbEWorkerState},
      NbEWorkerInv ctxF envAt lps st →
      (∀ e ∈ es, e.Wf) →
      (∀ e ∈ es, e.toExpr.letsBelow st.lets.count.toNat) →
      let (es', st') := st.expandLetsListS es
      (∀ e ∈ es', e.Wf) ∧
      (∀ e ∈ es', hHasNoLetFVar e = true) ∧
      es'.map HExpr.toExpr = es.map (fun e => expandLets st.lets e.toExpr) ∧
      NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st'
  | [], st, hinv, _, _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), rfl, hinv, NbEStateStep.refl st⟩
  | e :: rest, st, hinv, hes, hbel => by
    unfold NbEWorkerState.expandLetsListS
    have heWf := hes e (List.mem_cons_self ..)
    have heBel := hbel e (List.mem_cons_self ..)
    have h1 := NbEWorkerState.expandLetsS_spec hinv heWf heBel
    cases hr1 : st.expandLetsS e with
    | mk e' st1 =>
      rw [hr1] at h1; dsimp only at h1 ⊢
      obtain ⟨he'Wf, he'No, he'To, hinv1, hstep1⟩ := h1
      have hrestWf : ∀ x ∈ rest, x.Wf := fun x hx => hes x (List.mem_cons_of_mem _ hx)
      have hrestBel : ∀ x ∈ rest, x.toExpr.letsBelow st1.lets.count.toNat :=
        fun x hx => (hbel x (List.mem_cons_of_mem _ hx)).mono hstep1.letsExt.countLe
      have h2 := NbEWorkerState.expandLetsListS_spec hinv1 hrestWf hrestBel
      cases hr2 : st1.expandLetsListS rest with
      | mk rest' st2 =>
        rw [hr2] at h2; dsimp only at h2 ⊢
        obtain ⟨hrWf, hrNo, hrTo, hinv2, hstep2⟩ := h2
        have hmapEq : rest.map (fun x => expandLets st1.lets x.toExpr) =
                      rest.map (fun x => expandLets st.lets x.toExpr) := by
          apply List.map_congr_left
          intro x hx
          exact expandLets_ext_eq hinv.letsInv.wf hinv1.letsInv.wf hstep1.letsExt (hbel x (List.mem_cons_of_mem _ hx))
        refine ⟨?_, ?_, ?_, hinv2, hstep1.trans hstep2⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
          · exact he'Wf
          · exact hrWf x hmem
        · intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
          · exact he'No
          · exact hrNo x hmem
        · rw [List.map_cons, List.map_cons, he'To, hrTo, hmapEq]

theorem NbEWorkerState.internAppS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {f a : HExpr .anon} (hf : f.Wf) (ha : a.Wf) :
    let r := st.internAppS f a
    r.val.Wf ∧ r.val.toExpr = .app f.toExpr a.toExpr ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.internAppS; dsimp only
  obtain ⟨hval, hic'⟩ := inc.internApp_spec hinv.internOk hf ha
  have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hinv.substOk hic'
  exact ⟨hval ▸ HExpr.Wf.app hf ha, by rw [hval, HExpr.toExpr_mkApp], hi', hst'⟩

theorem NbEWorkerState.internLamS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {ty b : HExpr .anon} (ht : ty.Wf) (hb : b.Wf) (bm : BinderMeta) :
    let r := st.internLamS ty b bm
    r.val.Wf ∧ r.val.toExpr = .lam ty.toExpr b.toExpr bm ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.internLamS; dsimp only
  obtain ⟨hval, hic'⟩ := inc.internLam_spec hinv.internOk bm ht hb
  have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hinv.substOk hic'
  exact ⟨hval ▸ HExpr.Wf.lam bm ht hb, by rw [hval, HExpr.toExpr_mkLam], hi', hst'⟩

theorem NbEWorkerState.internForallES_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {ty b : HExpr .anon} (ht : ty.Wf) (hb : b.Wf) (bm : BinderMeta) :
    let r := st.internForallES ty b bm
    r.val.Wf ∧ r.val.toExpr = .forallE ty.toExpr b.toExpr bm ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.internForallES; dsimp only
  obtain ⟨hval, hic'⟩ := inc.internForallE_spec hinv.internOk bm ht hb
  have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hinv.substOk hic'
  exact ⟨hval ▸ HExpr.Wf.forallE bm ht hb, by rw [hval, HExpr.toExpr_mkForallE], hi', hst'⟩

theorem NbEWorkerState.internProjS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) (s : Key .anon) (i : Nat) {sub : HExpr .anon} (hs : sub.Wf) :
    let r := st.internProjS s i sub
    r.val.Wf ∧ r.val.toExpr = .proj s i sub.toExpr ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.internProjS; dsimp only
  obtain ⟨hval, hic'⟩ := inc.internProj_spec hinv.internOk s i hs
  have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hinv.substOk hic'
  exact ⟨hval ▸ HExpr.Wf.proj s i hs, by rw [hval, HExpr.toExpr_mkProj], hi', hst'⟩

theorem NbEWorkerState.internFVarS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) (idx : Nat) {ty : HExpr .anon} (ht : ty.Wf) :
    let r := st.internFVarS idx ty
    r.val.Wf ∧ r.val.toExpr = .fvar idx ty.toExpr ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
  unfold NbEWorkerState.internFVarS; dsimp only
  obtain ⟨hval, hic'⟩ := inc.internFVar_spec hinv.internOk idx ht
  have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hinv.substOk hic'
  exact ⟨hval ▸ HExpr.Wf.fvar idx ht, by rw [hval, HExpr.toExpr_mkFVar], hi', hst'⟩

theorem NbEWorkerState.mkAppNS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {f : HExpr .anon} {args : List (HExpr .anon)}
    (hf : f.Wf) (hargs : ∀ a ∈ args, a.Wf) :
    let r := st.mkAppNS f args
    r.val.Wf ∧ r.val.toExpr = Expr.mkAppN f.toExpr (args.map HExpr.toExpr) ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.mkAppNS
  cases args with
  | nil => exact ⟨hf, rfl, hinv, NbEStateStep.refl st⟩
  | cons a rest =>
    rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
    obtain ⟨hwf, hto, hic'⟩ := CheckCache.mkAppNGo_spec hf hargs hinv.internOk
    have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hinv.substOk hic'
    exact ⟨hwf, hto, hi', hst'⟩

theorem NbEWorkerState.mkAppNArrRevS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {f : HExpr .anon} {argsRev : Array (HExpr .anon)}
    (hf : f.Wf) (hargs : ∀ a ∈ argsRev.toList, a.Wf) :
    let r := st.mkAppNArrRevS f argsRev
    r.val.Wf ∧ r.val.toExpr = Expr.mkAppN f.toExpr (argsRev.toList.reverse.map HExpr.toExpr) ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.mkAppNArrRevS
  by_cases h0 : Nat.beq argsRev.size 0 = true
  · rw [ite_eq_left h0]
    have hempty : argsRev.toList = [] := by
      have : argsRev.toList.length = 0 := by rw [Array.length_toList]; exact Nat.eq_of_beq_eq_true h0
      exact List.eq_nil_of_length_eq_zero this
    rw [hempty]; exact ⟨hf, rfl, hinv, NbEStateStep.refl st⟩
  · rw [ite_eq_right h0]
    rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
    obtain ⟨hwf, hto, hic'⟩ := CheckCache.mkAppNArrRevGo_spec argsRev hargs argsRev.size (Nat.le_refl _) hf hinv.internOk
    have htake : argsRev.toList.take argsRev.size = argsRev.toList :=
      List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_refl _)
    rw [htake] at hto
    have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hinv.substOk hic'
    exact ⟨hwf, hto, hi', hst'⟩

theorem NbEWorkerState.mkAppNArrRevDropS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {f : HExpr .anon} {argsRev : Array (HExpr .anon)}
    (need : Nat) (hf : f.Wf) (hargs : ∀ a ∈ argsRev.toList, a.Wf) :
    let r := st.mkAppNArrRevDropS f argsRev need
    r.val.Wf ∧ r.val.toExpr = Expr.mkAppN f.toExpr ((argsRev.toList.reverse.drop need).map HExpr.toExpr) ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.mkAppNArrRevDropS
  dsimp only
  by_cases h0 : Nat.beq (argsRev.size - need) 0 = true
  · rw [ite_eq_left h0]
    have hge : argsRev.toList.reverse.length ≤ need := by
      rw [List.length_reverse, Array.length_toList]; have := Nat.eq_of_beq_eq_true h0; omega
    rw [List.drop_of_length_le hge]; exact ⟨hf, rfl, hinv, NbEStateStep.refl st⟩
  · rw [ite_eq_right h0]
    rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
    obtain ⟨hwf, hto, hic'⟩ := CheckCache.mkAppNArrRevGo_spec argsRev hargs (argsRev.size - need) (Nat.sub_le _ _) hf hinv.internOk
    have hrev : (argsRev.toList.take (argsRev.size - need)).reverse = argsRev.toList.reverse.drop need := by
      rw [List.drop_reverse, Array.length_toList]
    rw [hrev] at hto
    have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hinv.substOk hic'
    exact ⟨hwf, hto, hi', hst'⟩

theorem NbEWorkerState.inst1S_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {e v : HExpr .anon} {d : Nat}
    (he : e.Wf) (hv : v.Wf) :
    let r := st.inst1S e v d
    r.val.Wf ∧ r.val.toExpr = e.toExpr.instantiate1 v.toExpr d ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.inst1S
  by_cases hbd : Nat.ble (HExpr.bvarBound e) d = true
  · rw [ite_eq_left hbd]
    have hle : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hbd
    exact ⟨he, (Ix.Kernel.expr_instantiate1_of_bvarBound_le hle).symm, hinv, NbEStateStep.refl st⟩
  · rw [ite_eq_right hbd]
    by_cases hsm : hIsSmallMeta e.metaW = true
    · rw [ite_eq_left hsm]
      have hsp := hInst1_spec hv d he
      exact ⟨hsp.1, hsp.2, hinv, NbEStateStep.refl st⟩
    · rw [ite_eq_right hsm]
      cases e with
      | bvar h m i =>
        dsimp only
        by_cases heq : Nat.beq i d = true
        · rw [ite_eq_left heq]; have hi : i = d := Nat.eq_of_beq_eq_true heq
          exact ⟨hv, by simp [HExpr.toExpr, hi], hinv, NbEStateStep.refl st⟩
        · rw [ite_eq_right heq]
          have hne : i ≠ d := fun h => heq (by rw [h]; exact Nat.beq_refl _)
          by_cases hlt : Nat.blt d i = true
          · rw [ite_eq_left hlt]; have hgt : d < i := nat_lt_of_blt_eq_true hlt
            exact ⟨.bvar (i - 1), by simp [HExpr.toExpr, hne, hgt], hinv, NbEStateStep.refl st⟩
          · rw [ite_eq_right hlt]
            have hge : ¬ (d < i) := fun h => hlt (Nat.ble_eq_true_of_le h)
            exact ⟨he, by simp [HExpr.toExpr, hne, hge],
                   hinv, NbEStateStep.refl st⟩
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
        exact ⟨he, by simp [HExpr.toExpr, Expr.instantiate1], hinv, NbEStateStep.refl st⟩
      | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
        rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
        obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInst1MemoGo_spec hv d he (SubstMemo.bump_opOk _ hinv.substOk) hinv.internOk
        have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hic'
        exact ⟨hwf, hto, hi', hst'⟩

theorem NbEWorkerState.instListClosedS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {e : HExpr .anon} {vs : List (HExpr .anon)} {d : Nat}
    (he : e.Wf) (hvs : ∀ v ∈ vs, v.Wf ∧ v.toExpr.bvarBound = 0) :
    let r := st.instListClosedS e vs d
    r.val.Wf ∧ r.val.toExpr = e.toExpr.instantiateList (vs.map HExpr.toExpr) d ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.instListClosedS
  cases vs with
  | nil =>
    exact ⟨he, (Expr.instantiateList_nil e.toExpr d).symm, hinv, NbEStateStep.refl st⟩
  | cons v rest =>
    dsimp only
    by_cases hbd : Nat.ble (HExpr.bvarBound e) d = true
    · rw [ite_eq_left hbd]
      have hle : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hbd
      exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hle).symm, hinv, NbEStateStep.refl st⟩
    · rw [ite_eq_right hbd]
      have hvsW : ∀ x ∈ v :: rest, x.Wf := fun x hx => (hvs x hx).1
      have hvsC : ∀ x ∈ v :: rest, x.toExpr.bvarBound = 0 := fun x hx => (hvs x hx).2
      by_cases hsm : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsm]
        cases rest with
        | nil =>
          have hsp := hInst1_spec (hvs v (List.mem_cons_self ..)).1 d he
          exact ⟨hsp.1, hsp.2.trans (by
            have h1 : ([v].map HExpr.toExpr) = [v.toExpr] := rfl
            rw [h1]; exact (expr_instantiateList_singleton v.toExpr e.toExpr d).symm),
                 hinv, NbEStateStep.refl st⟩
        | cons v2 r2 =>
          have hsp := hInstListClosed_spec hvsW hvsC d he
          exact ⟨hsp.1, hsp.2, hinv, NbEStateStep.refl st⟩
      · rw [ite_eq_right hsm]
        cases e with
        | bvar h m i =>
          dsimp only
          by_cases hlt : Nat.blt i d = true
          · rw [ite_eq_left hlt]; have hlt' : i < d := nat_lt_of_blt_eq_true hlt
            exact ⟨he, by rw [HExpr.toExpr, Expr.instantiateList.eq_def]; simp [hlt'], hinv, NbEStateStep.refl st⟩
          · rw [ite_eq_right hlt]
            have hge : d ≤ i := nat_le_of_blt_ne_true hlt
            rw [hInstBVarList_eq_nthOpt]
            cases hopt : hListNthOpt (v :: rest) (i - d) with
            | hit r =>
              have hto := instantiateList_bvar_closed hvsC hge
              rw [hopt] at hto
              exact ⟨hListNthOpt_wf hvsW hopt, hto.symm, hinv, NbEStateStep.refl st⟩
            | miss rem =>
              have hto := instantiateList_bvar_closed hvsC hge
              rw [hopt] at hto
              exact ⟨HExpr.Wf.bvar _, hto.symm, hinv, NbEStateStep.refl st⟩
        | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
          exact ⟨he, by rw [HExpr.toExpr, Expr.instantiateList.eq_def], hinv, NbEStateStep.refl st⟩
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
          rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
          cases rest with
          | nil =>
            obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInst1MemoGo_spec (hvs v (List.mem_cons_self ..)).1 d he
              (SubstMemo.bump_opOk _ hinv.substOk) hinv.internOk
            have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hic'
            exact ⟨hwf, hto.trans (by
              have h1 : ([v].map HExpr.toExpr) = [v.toExpr] := rfl
              rw [h1]; exact (expr_instantiateList_singleton v.toExpr _ d).symm), hi', hst'⟩
          | cons v2 r2 =>
            by_cases hlong : Ix.Kernel.CheckCache.hListLongerThan 16 (v2 :: r2) = true
            · rw [ite_eq_left hlong]
              let fvs := (v :: v2 :: r2).reverse.toArray
              have hfvsW : ∀ x ∈ fvs.toList, x.Wf := by
                intro x hx; change x ∈ (v :: v2 :: r2).reverse at hx; exact hvsW x (List.mem_reverse.mp hx)
              have hfvsC : ∀ x ∈ fvs.toList, x.toExpr.bvarBound = 0 := by
                intro x hx; change x ∈ (v :: v2 :: r2).reverse at hx; exact hvsC x (List.mem_reverse.mp hx)
              obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInstArrClosedMemoGo_spec hfvsW hfvsC d he
                (SubstMemo.bump_opOk _ hinv.substOk) hinv.internOk
              have hrev : fvs.toList.reverse = v :: v2 :: r2 := by simp [fvs]
              rw [hrev] at hto
              have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hic'
              exact ⟨hwf, hto, hi', hst'⟩
            · rw [ite_eq_right hlong]
              obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInstListClosedMemoGo_spec hvsW hvsC d he
                (SubstMemo.bump_opOk _ hinv.substOk) hinv.internOk
              have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hic'
              exact ⟨hwf, hto, hi', hst'⟩

theorem NbEWorkerState.instArrRevRangeS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {e : HExpr .anon} {argsRev : Array (HExpr .anon)}
    {base count d : Nat}
    (hbound : base + count ≤ argsRev.size)
    (he : e.Wf) (hWf : ∀ v ∈ argsRev.toList, v.Wf) (hCl : ∀ v ∈ argsRev.toList, v.toExpr.bvarBound = 0) :
    let r := st.instArrRevRangeS e argsRev base count d
    r.val.Wf ∧
    r.val.toExpr = e.toExpr.instantiateList (((argsRev.toList.drop base).take count).map HExpr.toExpr) d ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.instArrRevRangeS
  by_cases hskip : (Nat.beq count 0 || Nat.ble (HExpr.bvarBound e) d) = true
  · rw [ite_eq_left hskip]
    rcases (Bool.or_eq_true _ _).mp hskip with h0 | hle
    · have hc0 := Nat.eq_of_beq_eq_true h0; subst hc0
      simp only [List.take_zero, List.map_nil]
      exact ⟨he, (Expr.instantiateList_nil e.toExpr d).symm, hinv, NbEStateStep.refl st⟩
    · have hbb : e.toExpr.bvarBound ≤ d := he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      exact ⟨he, (Expr.instantiateList_of_bvarBound_le e.toExpr _ d hbb).symm, hinv, NbEStateStep.refl st⟩
  · rw [ite_eq_right hskip]
    have hc1Check : count ≠ 0 := fun hc => hskip (by rw [hc]; simp)
    by_cases hc1 : Nat.beq count 1 = true
    · rw [ite_eq_left hc1]
      have h1 := Nat.eq_of_beq_eq_true hc1; subst h1
      have hblt : base < argsRev.size := by omega
      have htake : (argsRev.toList.drop base).take 1 = [argsRev.getD base HExpr.dummy] := by
        have hget : argsRev.getD base HExpr.dummy = argsRev.toList[base]'(by rw [Array.length_toList]; exact hblt) := by
          simp [Array.getD, hblt]
        rw [hget]
        cases h : argsRev.toList.drop base with
        | nil =>
          have hlen := congrArg List.length h
          simp [Array.length_toList] at hlen; omega
        | cons x xs =>
          have h0 : (argsRev.toList.drop base)[0]'(by rw [h]; simp) = x := by simp [h]
          simp only [List.getElem_drop, Nat.add_zero] at h0
          simp [h0]
      have hvWf : (argsRev.getD base HExpr.dummy).Wf := by
        have hmem : argsRev.getD base HExpr.dummy ∈ argsRev.toList := by simp [Array.getD, hblt]
        exact hWf _ hmem
      have hsp := NbEWorkerState.inst1S_spec hinv (d := d) he hvWf
      cases hr : st.inst1S e (argsRev.getD base HExpr.dummy) d with
      | mk val st' =>
        rw [hr] at hsp; dsimp only at hsp ⊢
        refine ⟨hsp.1, ?_, hsp.2.2.1, hsp.2.2.2⟩
        rw [htake, List.map_cons, List.map_nil, hsp.2.1]
        exact (expr_instantiateList_singleton _ e.toExpr d).symm
    · rw [ite_eq_right hc1]
      by_cases hsm : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsm]
        have hsp := hInstArrRevRangeGo_spec hbound hWf hCl d he
        exact ⟨hsp.1, hsp.2, hinv, NbEStateStep.refl st⟩
      · rw [ite_eq_right hsm]
        cases e with
        | bvar _ _ i =>
          dsimp only
          by_cases hlt : Nat.blt i d = true
          · rw [ite_eq_left hlt]; have hid : i < d := nat_lt_of_blt_eq_true hlt
            exact ⟨he, by rw [HExpr.toExpr, Expr.instantiateList.eq_def]; simp [hid], hinv, NbEStateStep.refl st⟩
          · rw [ite_eq_right hlt]
            have hge : d ≤ i := nat_le_of_blt_ne_true hlt
            have hto := instantiateList_bvar_arr_range_closed hbound hCl hge
            by_cases hrel : Nat.blt (i - d) count = true
            · rw [ite_eq_left hrel] at hto ⊢
              have hrlt : i - d < count := nat_lt_of_blt_eq_true hrel
              have hwf' : (argsRev.getD (base + (i - d)) HExpr.dummy).Wf := by
                rw [array_getD_range_eq argsRev hbound hrlt]
                exact hWf _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem ..)))
              exact ⟨hwf', hto.symm, hinv, NbEStateStep.refl st⟩
            · rw [ite_eq_right hrel] at hto ⊢
              exact ⟨HExpr.Wf.bvar _, hto.symm, hinv, NbEStateStep.refl st⟩
        | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
          exact ⟨he, by rw [HExpr.toExpr, Expr.instantiateList.eq_def], hinv, NbEStateStep.refl st⟩
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
          rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
          obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInstArrRevRangeMemoGo_spec hbound hWf hCl d he
            (SubstMemo.bump_opOk _ hinv.substOk) hinv.internOk
          have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hic'
          exact ⟨hwf, hto, hi', hst'⟩

theorem NbEWorkerState.instLevelParamsS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) (ks : List LevelParam) (us : List Level)
    {e : HExpr .anon} (he : e.Wf) :
    let r := st.instLevelParamsS ks us e
    r.val.Wf ∧ r.val.toExpr = e.toExpr.instantiateLevelParams ks us ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.instLevelParamsS
  cases ks with
  | nil =>
    exact ⟨he, (Ix.Kernel.exprInstLevelParams_nil us e.toExpr).symm, hinv, NbEStateStep.refl st⟩
  | cons k0 kr =>
    dsimp only
    by_cases h0 : Nat.beq (HExpr.maxLP e) 0 = true
    · rw [ite_eq_left h0]
      have hm0 : exprMaxLevelParamFO e.toExpr = 0 := he.maxLP_eq ▸ Nat.eq_of_beq_eq_true h0
      exact ⟨he, (expr_instLevelParams_of_maxLP_zero (k0 :: kr) us hm0).symm,
             hinv, NbEStateStep.refl st⟩
    · rw [ite_eq_right h0]
      by_cases hsm : hIsSmallMeta e.metaW = true
      · rw [ite_eq_left hsm]
        have hsp := hInstLevelParamsGo_spec (k0 :: kr) us he
        exact ⟨hsp.1, hsp.2, hinv, NbEStateStep.refl st⟩
      · rw [ite_eq_right hsm]
        cases e with
        | bvar _ _ _ | lit _ _ _ => exact ⟨he, rfl, hinv, NbEStateStep.refl st⟩
        | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
        | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
          rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
          obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hInstLevelParamsMemoGo_spec (k0 :: kr) us he
            (SubstMemo.bump_opOk _ hinv.substOk) hinv.internOk
          have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hic'
          exact ⟨hwf, hto, hi', hst'⟩

theorem NbEWorkerState.abstract1S_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {e : HExpr .anon} {d k : Nat}
    (he : e.Wf) (hbel : e.toExpr.letsBelow st.lets.count.toNat) :
    let r := st.abstract1S e d k
    r.val.Wf ∧ hHasNoLetFVar r.val = true ∧
    r.val.toExpr = (expandLets st.lets e.toExpr).abstract1 d k ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.abstract1S
  have hExp0 :
      let p := if hHasNoLetFVar e = true then ⟨e, st⟩ else st.expandLetsS e
      p.val.Wf ∧ hHasNoLetFVar p.val = true ∧ p.val.toExpr = expandLets st.lets e.toExpr ∧
      NbEWorkerInv ctxF envAt lps p.st ∧ NbEStateStep st p.st := by
    by_cases hno : hHasNoLetFVar e = true
    · rw [ite_eq_left hno]
      exact ⟨he, hno, (expandLets_of_hHasNoLetFVar st.lets he hno).symm, hinv, NbEStateStep.refl st⟩
    · rw [ite_eq_right hno]; exact NbEWorkerState.expandLetsS_spec hinv he hbel
  cases hp : (if hHasNoLetFVar e = true then ⟨e, st⟩ else st.expandLetsS e) with
  | mk e0 st0 =>
    rw [hp] at hExp0; dsimp only at hExp0 ⊢
    obtain ⟨he0Wf, he0No, he0To, hinv0, hstep0⟩ := hExp0
    have hNoAbs : ∀ (x : HExpr .anon), x.Wf → x.toExpr = e0.toExpr.abstract1 d k → hHasNoLetFVar x = true := by
      intro x hxWf hxTo
      rw [letsBelow_zero_iff_hHasNoLetFVar hxWf, hxTo]
      have h0 : e0.toExpr.letsBelow 0 := (letsBelow_zero_iff_hHasNoLetFVar he0Wf).mp he0No
      have hab : ∀ {y : Expr .anon} (c : Nat), y.letsBelow 0 → (y.abstract1 d c).letsBelow 0 := by
        intro y
        induction y with
        | bvar _ | sort _ | const _ _ | lit _ => intro _ _; trivial
        | fvar idx ty _ =>
          intro c ⟨h1, h2⟩; unfold Expr.abstract1
          split
          · trivial
          · exact ⟨h1, h2⟩
        | app f a ihf iha => intro c ⟨h1, h2⟩; exact ⟨ihf c h1, iha c h2⟩
        | lam ty b _ iht ihb => intro c ⟨h1, h2⟩; exact ⟨iht c h1, ihb (c + 1) h2⟩
        | forallE ty b _ iht ihb => intro c ⟨h1, h2⟩; exact ⟨iht c h1, ihb (c + 1) h2⟩
        | letE ty v b _ iht ihv ihb => intro c ⟨h1, h2, h3⟩; exact ⟨iht c h1, ihv c h2, ihb (c + 1) h3⟩
        | proj _ _ sub ihs => intro c h1; exact ihs c h1
      exact hab k h0
    by_cases hbd : Nat.ble (HExpr.fvarBound e0) d = true
    · rw [ite_eq_left hbd]
      have hle : fvarBoundDeep e0.toExpr ≤ d := he0Wf.fvarBound_eq ▸ Nat.le_of_ble_eq_true hbd
      have hab := (Ix.Kernel.expr_abstract1_of_fvarBoundDeep_le hle (k := k)).symm
      exact ⟨he0Wf, he0No, by rw [← he0To]; exact hab, hinv0, hstep0⟩
    · rw [ite_eq_right hbd]
      by_cases hsm : hIsSmallMeta e0.metaW = true
      · rw [ite_eq_left hsm]
        have hsp := hAbstract1Go_spec d k he0Wf
        exact ⟨hsp.1, hNoAbs _ hsp.1 hsp.2, by rw [← he0To]; exact hsp.2, hinv0, hstep0⟩
      · rw [ite_eq_right hsm]
        cases e0 with
        | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
          exact ⟨he0Wf, he0No, by rw [← he0To]; rfl, hinv0, hstep0⟩
        | fvar _ _ idx ty =>
          dsimp only
          by_cases heq : Nat.beq idx d = true
          · rw [ite_eq_left heq]; have hidx := Nat.eq_of_beq_eq_true heq; subst hidx
            exact ⟨HExpr.Wf.bvar _, by unfold hHasNoLetFVar; rw [(HExpr.Wf.bvar k).fvarBound_eq, HExpr.toExpr_mkBVar]; rfl,
                   by rw [← he0To]; simp [HExpr.toExpr, Expr.abstract1], hinv0, hstep0⟩
          · rw [ite_eq_right heq]
            have hne : idx ≠ d := fun h => heq (by rw [h]; exact Nat.beq_refl _)
            exact ⟨he0Wf, he0No, by rw [← he0To]; simp [HExpr.toExpr, Expr.abstract1, hne], hinv0, hstep0⟩
        | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
          rcases st0 with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
          obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hAbstract1MemoGo_spec d k he0Wf (SubstMemo.bump_opOk _ hinv0.substOk) hinv0.internOk
          have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv0 hsm'.baseInv hic'
          exact ⟨hwf, hNoAbs _ hwf hto, by rw [← he0To]; exact hto, hi', hstep0.trans hst'⟩

theorem NbEWorkerState.abstractRangeS_spec {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {e : HExpr .anon} {d k ch : Nat}
    (he : e.Wf) (hbel : e.toExpr.letsBelow st.lets.count.toNat) :
    let r := st.abstractRangeS e d k ch
    r.val.Wf ∧
    (k > 0 → hHasNoLetFVar r.val = true) ∧
    expandLets r.st.lets r.val.toExpr = (expandLets st.lets e.toExpr).abstractRange d k ch ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.abstractRangeS
  by_cases hk0 : Nat.beq k 0 = true
  · rw [ite_eq_left hk0]; have h0 := Nat.eq_of_beq_eq_true hk0; subst h0
    refine ⟨he, fun h => by omega, ?_, hinv, NbEStateStep.refl st⟩
    have hzero : ∀ (y : Expr .anon) (c : Nat), y.abstractRange d 0 c = y := by
      intro y; induction y with
      | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
      | fvar idx ty _ => intro c; unfold Expr.abstractRange; simp
      | app f a ihf iha => intro c; simp [Expr.abstractRange, ihf c, iha c]
      | lam ty b _ iht ihb => intro c; simp [Expr.abstractRange, iht c, ihb (c + 1)]
      | forallE ty b _ iht ihb => intro c; simp [Expr.abstractRange, iht c, ihb (c + 1)]
      | letE ty v b _ iht ihv ihb => intro c; simp [Expr.abstractRange, iht c, ihv c, ihb (c + 1)]
      | proj _ _ sub ihs => intro c; simp [Expr.abstractRange, ihs c]
    exact (hzero _ ch).symm
  · rw [ite_eq_right hk0]
    have hExp0 :
        let p := if hHasNoLetFVar e = true then ⟨e, st⟩ else st.expandLetsS e
        p.val.Wf ∧ hHasNoLetFVar p.val = true ∧ p.val.toExpr = expandLets st.lets e.toExpr ∧
        NbEWorkerInv ctxF envAt lps p.st ∧ NbEStateStep st p.st := by
      by_cases hno : hHasNoLetFVar e = true
      · rw [ite_eq_left hno]
        exact ⟨he, hno, (expandLets_of_hHasNoLetFVar st.lets he hno).symm, hinv, NbEStateStep.refl st⟩
      · rw [ite_eq_right hno]; exact NbEWorkerState.expandLetsS_spec hinv he hbel
    cases hp : (if hHasNoLetFVar e = true then ⟨e, st⟩ else st.expandLetsS e) with
    | mk e0 st0 =>
      rw [hp] at hExp0; dsimp only at hExp0 ⊢
      obtain ⟨he0Wf, he0No, he0To, hinv0, hstep0⟩ := hExp0
      have hNoAbs : ∀ (x : HExpr .anon), x.Wf → x.toExpr = e0.toExpr.abstractRange d k ch → hHasNoLetFVar x = true := by
        intro x hxWf hxTo
        rw [letsBelow_zero_iff_hHasNoLetFVar hxWf, hxTo]
        have h0 : e0.toExpr.letsBelow 0 := (letsBelow_zero_iff_hHasNoLetFVar he0Wf).mp he0No
        have hab : ∀ {y : Expr .anon} (c : Nat), y.letsBelow 0 → (y.abstractRange d k c).letsBelow 0 := by
          intro y
          induction y with
          | bvar _ | sort _ | const _ _ | lit _ => intro _ _; trivial
          | fvar idx ty _ =>
            intro c ⟨h1, h2⟩; unfold Expr.abstractRange
            split
            · trivial
            · exact ⟨h1, h2⟩
          | app f a ihf iha => intro c ⟨h1, h2⟩; exact ⟨ihf c h1, iha c h2⟩
          | lam ty b _ iht ihb => intro c ⟨h1, h2⟩; exact ⟨iht c h1, ihb (c + 1) h2⟩
          | forallE ty b _ iht ihb => intro c ⟨h1, h2⟩; exact ⟨iht c h1, ihb (c + 1) h2⟩
          | letE ty v b _ iht ihv ihb => intro c ⟨h1, h2, h3⟩; exact ⟨iht c h1, ihv c h2, ihb (c + 1) h3⟩
          | proj _ _ sub ihs => intro c h1; exact ihs c h1
        exact hab ch h0
      by_cases hbd : Nat.ble (HExpr.fvarBound e0) d = true
      · rw [ite_eq_left hbd]
        have hfv : e0.toExpr.fvarRange ≤ d :=
          Nat.le_trans (Ix.Kernel.fvarRange_le_fvarBoundDeep e0.toExpr)
            (he0Wf.fvarBound_eq ▸ Nat.le_of_ble_eq_true hbd)
        have hab := (Ix.Kernel.abstractRange_eq_self (k := k) (c := ch) (fvarsBelow_of_fvarRange_le hfv)).symm
        rw [expandLets_of_hHasNoLetFVar st0.lets he0Wf he0No]
        exact ⟨he0Wf, fun _ => he0No, by rw [← he0To]; exact hab, hinv0, hstep0⟩
      · rw [ite_eq_right hbd]
        by_cases hk1 : Nat.beq k 1 = true
        · rw [ite_eq_left hk1]; have h1 := Nat.eq_of_beq_eq_true hk1; subst h1
          have he0Bel : e0.toExpr.letsBelow st0.lets.count.toNat :=
            ((letsBelow_zero_iff_hHasNoLetFVar he0Wf).mp he0No).mono (Nat.zero_le _)
          have hsp := NbEWorkerState.abstract1S_spec hinv0 (d := d) (k := ch) he0Wf he0Bel
          cases hr : st0.abstract1S e0 d ch with
          | mk val st1 =>
            rw [hr] at hsp; dsimp only at hsp ⊢
            obtain ⟨hvWf, hvNo, hvTo, hinv1, hstep1⟩ := hsp
            rw [expandLets_of_hHasNoLetFVar st1.lets hvWf hvNo, hvTo,
                expandLets_of_hHasNoLetFVar st0.lets he0Wf he0No, ← he0To]
            have h1eq : ∀ (y : Expr .anon) (c : Nat), y.abstract1 d c = y.abstractRange d 1 c := by
              intro y; induction y with
              | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
              | fvar idx ty _ =>
                intro c; unfold Expr.abstract1 Expr.abstractRange
                by_cases heq : idx = d
                · subst heq; simp
                · have : ¬ (d ≤ idx ∧ idx < d + 1) := by omega
                  simp [heq, this]
              | app f a ihf iha => intro c; simp [Expr.abstract1, Expr.abstractRange, ihf c, iha c]
              | lam ty b _ iht ihb => intro c; simp [Expr.abstract1, Expr.abstractRange, iht c, ihb (c + 1)]
              | forallE ty b _ iht ihb => intro c; simp [Expr.abstract1, Expr.abstractRange, iht c, ihb (c + 1)]
              | letE ty v b _ iht ihv ihb => intro c; simp [Expr.abstract1, Expr.abstractRange, iht c, ihv c, ihb (c + 1)]
              | proj _ _ sub ihs => intro c; simp [Expr.abstract1, Expr.abstractRange, ihs c]
            exact ⟨hvWf, fun _ => hvNo, h1eq e0.toExpr ch, hinv1, hstep0.trans hstep1⟩
        · rw [ite_eq_right hk1]
          by_cases hsm : hIsSmallMeta e0.metaW = true
          · rw [ite_eq_left hsm]
            have hsp := hAbstractRangeGo_spec d k ch he0Wf
            have hno := hNoAbs _ hsp.1 hsp.2
            rw [expandLets_of_hHasNoLetFVar st0.lets hsp.1 hno]
            exact ⟨hsp.1, fun _ => hno, by rw [← he0To]; exact hsp.2, hinv0, hstep0⟩
          · rw [ite_eq_right hsm]
            cases e0 with
            | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ =>
              rw [expandLets_of_hHasNoLetFVar st0.lets he0Wf he0No]
              exact ⟨he0Wf, fun _ => he0No, by rw [← he0To]; rfl, hinv0, hstep0⟩
            | fvar _ _ idx ty =>
              dsimp only
              by_cases hcond : (Nat.ble d idx && Nat.blt idx (d + k)) = true
              · rw [ite_eq_left hcond]
                simp only [Bool.and_eq_true] at hcond
                have h3 : d ≤ idx ∧ idx < d + k := ⟨Nat.le_of_ble_eq_true hcond.1, nat_lt_of_blt_eq_true hcond.2⟩
                refine ⟨HExpr.Wf.bvar _, fun _ => by
                    unfold hHasNoLetFVar; rw [(HExpr.Wf.bvar _).fvarBound_eq, HExpr.toExpr_mkBVar]; rfl, ?_, hinv0, hstep0⟩
                rw [HExpr.toExpr_mkBVar, expandLets_bvar, ← he0To]
                simp [HExpr.toExpr, Expr.abstractRange, h3]
              · rw [ite_eq_right hcond]
                have h3 : ¬ (d ≤ idx ∧ idx < d + k) := fun ⟨h1, h2⟩ =>
                  hcond (by simp [Nat.ble_eq_true_of_le h1, nbe_nat_blt_eq_true h2])
                rw [expandLets_of_hHasNoLetFVar st0.lets he0Wf he0No]
                exact ⟨he0Wf, fun _ => he0No, by rw [← he0To]; simp [HExpr.toExpr, Expr.abstractRange, h3],
                       hinv0, hstep0⟩
            | app _ _ _ _ | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ =>
              rcases st0 with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
              obtain ⟨⟨hwf, hto, _⟩, hsm', hic'⟩ := hAbstractRangeMemoGo_spec d k ch he0Wf
                (SubstMemo.bump_opOk _ hinv0.substOk) hinv0.internOk
              have hno := hNoAbs _ hwf hto
              have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv0 hsm'.baseInv hic'
              rw [expandLets_of_hHasNoLetFVar lts hwf hno]
              exact ⟨hwf, fun _ => hno, by rw [← he0To]; exact hto, hi', hstep0.trans hst'⟩

theorem NbEWorkerState.wscopedS_sound {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {d : Nat} (hdLe : d ≤ nbeLetFVarBase)
    {e : HExpr .anon} (he : e.Wf) :
    let r := st.wscopedS d e
    (r.ok = true → (expandLets st.lets e.toExpr).wscopedB d = true) ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  unfold NbEWorkerState.wscopedS
  by_cases h0 : Nat.beq (HExpr.fvarBound e) 0 = true
  · rw [ite_eq_left h0]
    have hfz : fvarBoundDeep e.toExpr = 0 := he.fvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
    have hno : hHasNoLetFVar e = true := by unfold hHasNoLetFVar; rw [Nat.eq_of_beq_eq_true h0]; decide
    refine ⟨fun _ => ?_, hinv, NbEStateStep.refl st⟩
    rw [expandLets_of_hHasNoLetFVar st.lets he hno]
    exact wscopedB_of_fvarBoundDeep_zero d hfz
  · rw [ite_eq_right h0]
    by_cases hno : hHasNoLetFVar e = true
    · rw [ite_eq_left hno]
      by_cases hle : Nat.ble (HExpr.fvarBound e) d = true
      · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hfv : fvarBoundDeep e.toExpr ≤ d := he.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle
        rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
        obtain ⟨hokS, hsm'⟩ := hFvarTypesWscopedMemoGo_sound 0 he (SubstMemo.bump_opOk Ix.Kernel.WscopedOp hinv.substOk)
        have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hinv.internOk
        refine ⟨fun hok => ?_, hi', hst'⟩
        rw [expandLets_of_hHasNoLetFVar lts he hno]
        exact wscopedB_of_fvarBoundDeep_and_types hfv (hokS hok)
      · simp only [hle, Bool.not_false, ↓reduceIte]
        exact ⟨(fun hf => nomatch hf), hinv, NbEStateStep.refl st⟩
    · rw [ite_eq_right hno]
      rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
      obtain ⟨hokS, hsm'⟩ := nbeWscopedMemoGo_sound hinv.letsInv he hdLe
        (SubstMemo.bump_opOk (NbEWscopedOp lts) hinv.substOk)
      have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hinv.internOk
      exact ⟨hokS, hi', hst'⟩

private theorem expandLets_of_count_zero {lts : NbELetStore} (hc0 : lts.count.toNat = 0) :
    ∀ (x : Expr .anon), expandLets lts x = x := by
  have hnone : ∀ idx, lts.getVal? idx = none := fun idx => by
    unfold NbELetStore.getVal?
    split
    · rfl
    · have : Nat.blt (idx - nbeLetFVarBase) lts.count.toNat = false :=
        Bool.eq_false_iff.mpr (fun h => Nat.not_lt_zero _ (hc0 ▸ nat_lt_of_blt_eq_true h))
      simp [this]
  have hstep : ∀ x : Expr .anon, expandLetsStep (expandLetsFuel 0 lts) lts x = x := by
    intro x; induction x with
    | bvar _ | sort _ | const _ _ | lit _ => rfl
    | fvar idx ty iht => unfold expandLetsStep; rw [hnone idx, iht]
    | app f a ihf iha => unfold expandLetsStep; rw [ihf, iha]
    | lam ty b bm iht ihb => unfold expandLetsStep; rw [iht, ihb]
    | forallE ty b bm iht ihb => unfold expandLetsStep; rw [iht, ihb]
    | letE ty v b lm iht ihv ihb => unfold expandLetsStep; rw [iht, ihv, ihb]
    | proj s i sub ihs => unfold expandLetsStep; rw [ihs]
  intro x; unfold expandLets; rw [hc0]; exact hstep x

private theorem hFvarTypesWscopedListMemoGo_sound (d : Nat) :
    ∀ {xs : List (HExpr .anon)} {sm : SubstMemo .anon}, (∀ e ∈ xs, e.Wf) →
      sm.OpOk Ix.Kernel.WscopedOp →
      let r := hFvarTypesWscopedListMemoGo d xs sm
      (r.ok = true → ∀ e ∈ xs, e.toExpr.wscopedB d = true) ∧ r.memo.OpOk Ix.Kernel.WscopedOp
  | [], sm, _, hsm => ⟨(fun _ _ h => nomatch h), hsm⟩
  | x :: xs, sm, hxs, hsm => by
    unfold hFvarTypesWscopedListMemoGo
    have hx := hxs x (List.mem_cons_self ..)
    have hrest := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    by_cases hle : Nat.ble x.fvarBound d = true
    · simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hfv : fvarBoundDeep x.toExpr ≤ d := hx.fvarBound_eq ▸ Nat.le_of_ble_eq_true hle
      obtain ⟨ihx, hsm1⟩ := hFvarTypesWscopedMemoGo_sound 0 hx hsm
      cases hr1 : hFvarTypesWscopedMemoGo 0 x sm with
      | mk ok1 sm1 =>
        rw [hr1] at ihx hsm1; dsimp only at ihx hsm1
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨ihxs, hsm2⟩ := hFvarTypesWscopedListMemoGo_sound d hrest hsm1
          refine ⟨fun ht e he => ?_, hsm2⟩
          rcases List.mem_cons.mp he with rfl | hmem
          · exact wscopedB_of_fvarBoundDeep_and_types hfv (ihx rfl)
          · exact ihxs ht e hmem
    · simp only [hle, Bool.not_false, ↓reduceIte]; exact ⟨(fun h => nomatch h), hsm⟩

theorem NbEWorkerState.exprListWscopedS_sound {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {d : Nat} (hdLe : d ≤ nbeLetFVarBase)
    {es : List (HExpr .anon)} (hes : ∀ e ∈ es, e.Wf) :
    let r := st.exprListWscopedS d es
    (r.ok = true → ∀ e ∈ es, (expandLets st.lets e.toExpr).wscopedB d = true) ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  have hallClosed : ∀ {xs : List (HExpr .anon)}, (∀ e ∈ xs, e.Wf) →
      Ix.Kernel.hExprListAllFvarClosed xs = true →
      ∀ e ∈ xs, (expandLets st.lets e.toExpr).wscopedB d = true := by
    intro xs hxs hc' e he
    induction xs with
    | nil => exact nomatch he
    | cons x xs ih =>
      simp only [Ix.Kernel.hExprListAllFvarClosed, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp he with rfl | hmem
      · have hx := hxs e (List.mem_cons_self ..)
        have hz : fvarBoundDeep e.toExpr = 0 := hx.fvarBound_eq ▸ Nat.eq_of_beq_eq_true hc'.1
        have hno : hHasNoLetFVar e = true := by unfold hHasNoLetFVar; rw [Nat.eq_of_beq_eq_true hc'.1]; decide
        rw [expandLets_of_hHasNoLetFVar st.lets hx hno]
        exact wscopedB_of_fvarBoundDeep_zero d hz
      · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hc'.2 hmem
  unfold NbEWorkerState.exprListWscopedS
  by_cases hcl : Ix.Kernel.hExprListAllFvarClosed es = true
  · rw [ite_eq_left hcl]; exact ⟨fun _ => hallClosed hes hcl, hinv, NbEStateStep.refl st⟩
  · rw [ite_eq_right hcl]
    rcases st with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
    dsimp only
    by_cases hcnt0 : Nat.beq lts.count.toNat 0 = true
    · rw [ite_eq_left hcnt0]
      have hc0 : lts.count.toNat = 0 := Nat.eq_of_beq_eq_true hcnt0
      obtain ⟨hokS, hsm'⟩ := hFvarTypesWscopedListMemoGo_sound d hes
        (SubstMemo.bump_opOk Ix.Kernel.WscopedOp hinv.substOk)
      have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hinv.internOk
      refine ⟨fun hok e he => ?_, hi', hst'⟩
      rw [expandLets_of_count_zero hc0]; exact hokS hok e he
    · rw [ite_eq_right hcnt0]
      obtain ⟨hokS, hsm'⟩ := nbeWscopedListMemoGo_sound hinv.letsInv hdLe hes
        (SubstMemo.bump_opOk (NbEWscopedOp lts) hinv.substOk)
      have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv hsm'.baseInv hinv.internOk
      exact ⟨hokS, hi', hst'⟩

theorem NbEWorkerState.exprListFvarLeavesSubS_sound {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st : NbEWorkerState}
    (hinv : NbEWorkerInv ctxF envAt lps st) {target : HExpr .anon} {es : List (HExpr .anon)}
    (ht : target.Wf) (htBel : target.toExpr.letsBelow st.lets.count.toNat)
    (hes : ∀ e ∈ es, e.Wf) (hesBel : ∀ e ∈ es, e.toExpr.letsBelow st.lets.count.toNat) :
    let r := st.exprListFvarLeavesSubS target es
    (r.ok = true → ∀ e ∈ es, ∀ l ∈ (expandLets st.lets e.toExpr).fvarLeaves,
        l ∈ (expandLets st.lets target.toExpr).fvarLeaves) ∧
    NbEWorkerInv ctxF envAt lps r.st ∧ NbEStateStep st r.st := by
  have hallClosed : ∀ {xs : List (HExpr .anon)}, (∀ e ∈ xs, e.Wf) →
      Ix.Kernel.hExprListAllFvarClosed xs = true →
      ∀ e ∈ xs, ∀ l ∈ (expandLets st.lets e.toExpr).fvarLeaves,
        l ∈ (expandLets st.lets target.toExpr).fvarLeaves := by
    intro xs hxs hc' e he l hl
    induction xs with
    | nil => exact nomatch he
    | cons x xs ih =>
      simp only [Ix.Kernel.hExprListAllFvarClosed, Bool.and_eq_true] at hc'
      rcases List.mem_cons.mp he with rfl | hmem
      · have hx := hxs e (List.mem_cons_self ..)
        have hno : hHasNoLetFVar e = true := by unfold hHasNoLetFVar; rw [Nat.eq_of_beq_eq_true hc'.1]; decide
        rw [expandLets_of_hHasNoLetFVar st.lets hx hno] at hl
        have hempty := fvarLeaves_empty_of_zero (hx.fvarBound_eq ▸ Nat.eq_of_beq_eq_true hc'.1)
        rw [hempty] at hl; exact nomatch hl
      · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hc'.2 hmem
  have hgoList : ∀ {tgt : Expr .anon} {allowed : List (Nat × HExpr .anon)},
      (∀ p ∈ allowed, (p.1, p.2.toExpr) ∈ tgt.fvarLeaves) →
      ∀ {xs : List (HExpr .anon)} {sm : SubstMemo .anon}, (∀ e ∈ xs, e.Wf) →
      sm.OpOk (Ix.Kernel.LeavesSubOp tgt) →
      let r := hCheckFvarLeavesListMemoGo allowed xs sm
      (r.ok = true → ∀ e ∈ xs, ∀ l ∈ e.toExpr.fvarLeaves, l ∈ tgt.fvarLeaves) ∧
      r.memo.OpOk (Ix.Kernel.LeavesSubOp tgt) := by
    intro tgt allowed hall xs
    induction xs with
    | nil => intro sm _ hsm; exact ⟨(fun _ _ h => nomatch h), hsm⟩
    | cons x xs ih =>
      intro sm hxs hsm
      unfold hCheckFvarLeavesListMemoGo
      have hx := hxs x (List.mem_cons_self ..)
      have hrest := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      obtain ⟨ihx, hsm1⟩ := hCheckFvarLeavesInMemoGo_sound tgt 0 hall hx hsm
      cases hr1 : hCheckFvarLeavesInMemoGo 0 allowed x sm with
      | mk ok1 sm1 =>
        rw [hr1] at ihx hsm1; dsimp only at ihx hsm1
        cases ok1 with
        | false => exact ⟨(fun h => nomatch h), hsm1⟩
        | true =>
          dsimp only
          obtain ⟨ihxs, hsm2⟩ := ih hrest hsm1
          refine ⟨fun ht' e he => ?_, hsm2⟩
          rcases List.mem_cons.mp he with rfl | hmem
          · exact ihx rfl
          · exact ihxs ht' e hmem
  unfold NbEWorkerState.exprListFvarLeavesSubS
  by_cases hcl : Ix.Kernel.hExprListAllFvarClosed es = true
  · rw [ite_eq_left hcl]; exact ⟨fun _ => hallClosed hes hcl, hinv, NbEStateStep.refl st⟩
  · rw [ite_eq_right hcl]
    by_cases ht0 : Nat.beq (HExpr.fvarBound target) 0 = true
    · rw [ite_eq_left ht0]; exact ⟨(fun hf => nomatch hf), hinv, NbEStateStep.refl st⟩
    · rw [ite_eq_right ht0]
      have hExpT :
          let p := if hHasNoLetFVar target = true then ⟨target, st⟩ else st.expandLetsS target
          p.val.Wf ∧ p.val.toExpr = expandLets st.lets target.toExpr ∧
          NbEWorkerInv ctxF envAt lps p.st ∧ NbEStateStep st p.st := by
        by_cases hno : hHasNoLetFVar target = true
        · rw [ite_eq_left hno]
          exact ⟨ht, (expandLets_of_hHasNoLetFVar st.lets ht hno).symm, hinv, NbEStateStep.refl st⟩
        · rw [ite_eq_right hno]
          have h := NbEWorkerState.expandLetsS_spec hinv ht htBel
          exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      cases hpT : (if hHasNoLetFVar target = true then ⟨target, st⟩ else st.expandLetsS target) with
      | mk target0 st0 =>
        rw [hpT] at hExpT; dsimp only at hExpT ⊢
        obtain ⟨ht0Wf, ht0To, hinv0, hstep0⟩ := hExpT
        have hExpE :
            let p := if Nat.beq st0.lets.count.toNat 0 = true then (es, st0) else st0.expandLetsListS es
            (∀ e ∈ p.1, e.Wf) ∧
            p.1.map HExpr.toExpr = es.map (fun e => expandLets st.lets e.toExpr) ∧
            NbEWorkerInv ctxF envAt lps p.2 ∧ NbEStateStep st0 p.2 := by
          by_cases hc0 : Nat.beq st0.lets.count.toNat 0 = true
          · rw [ite_eq_left hc0]
            have h0 : st0.lets.count.toNat = 0 := Nat.eq_of_beq_eq_true hc0
            have h0s : st.lets.count.toNat = 0 := by have := hstep0.letsExt.countLe; omega
            have hmap : es.map HExpr.toExpr = es.map (fun e => expandLets st.lets e.toExpr) := by
              apply List.map_congr_left
              intro e he
              have hbel0 : e.toExpr.letsBelow 0 := by rw [← h0s]; exact hesBel e he
              exact (expandLetsFuel_of_letsBelow0 st.lets _ hbel0).symm
            exact ⟨hes, hmap, hinv0, NbEStateStep.refl st0⟩
          · rw [ite_eq_right hc0]
            have hesBel0 : ∀ e ∈ es, e.toExpr.letsBelow st0.lets.count.toNat :=
              fun e he => (hesBel e he).mono hstep0.letsExt.countLe
            have h := NbEWorkerState.expandLetsListS_spec hinv0 hes hesBel0
            cases hr : st0.expandLetsListS es with
            | mk es' st1 =>
              rw [hr] at h; dsimp only at h ⊢
              have hmapEq : es.map (fun e => expandLets st0.lets e.toExpr) =
                            es.map (fun e => expandLets st.lets e.toExpr) := by
                apply List.map_congr_left
                intro e he
                exact expandLets_ext_eq hinv.letsInv.wf hinv0.letsInv.wf hstep0.letsExt (hesBel e he)
              exact ⟨h.1, h.2.2.1.trans hmapEq, h.2.2.2.1, h.2.2.2.2⟩
        cases hpE : (if Nat.beq st0.lets.count.toNat 0 = true then (es, st0) else st0.expandLetsListS es) with
        | mk es0 st1 =>
          rw [hpE] at hExpE; dsimp only at hExpE ⊢
          obtain ⟨hes0Wf, hes0Map, hinv1, hstep1⟩ := hExpE
          rcases st1 with ⟨wc, wcc, wch, ic, iio, dc, dfc, iuc, aic, lc, ctc, cvc, npm, lts, sm, inc, ep, te, tl, tc⟩
          have hsm0 : sm.bump.BaseInv := (sm.bump_opOk (P := fun _ _ _ _ => True) hinv1.substOk).1
          obtain ⟨hleaves, hsm1⟩ := hCollectFvarLeavesMemoGo_sound target0.toExpr 0 (acc := []) ht0Wf
            (fun _ h => h) (fun _ h => nomatch h) hsm0
          obtain ⟨hokS, hsm2⟩ := hgoList hleaves hes0Wf
            (SubstMemo.bump_opOk (Ix.Kernel.LeavesSubOp target0.toExpr) hsm1)
          have ⟨hi', hst'⟩ := NbEWorkerInv.replaceSmInc hinv1 hsm2.baseInv hinv1.internOk
          refine ⟨fun hok e he l hl => ?_, hi', (hstep0.trans hstep1).trans hst'⟩
          have hmem : expandLets st.lets e.toExpr ∈ es0.map HExpr.toExpr := by
            rw [hes0Map]; exact List.mem_map_of_mem he
          obtain ⟨e0, he0Mem, he0Eq⟩ := List.mem_map.mp hmem
          rw [← ht0To]
          rw [← he0Eq] at hl
          exact hokS hok e0 he0Mem l hl

end Ix.ConIx.Verify
