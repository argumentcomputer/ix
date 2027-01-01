import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.Outer.EntryH2
import IxCCAiur.Compression.Refine.Lenient.Mono
import Ix.Cert.MultiStark.OuterSound
import Ix.Cert.MultiStark.OuterZkSound
import Ix.Cert.ProgramBridge.OuterSourceSound
import Ix.Cert.ProgramBridge.OuterZkSourceSound
import Ix.Cert.Aggr.CompiledLeaf
import Ix.Cert.Aggr.MultiStarkAggrPcd
import IxCCAiur.PartitionCoherence
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiBaseTight

/-!
# Full 3-Stage Compiled IxVM Outer E2E — Shared Core, Mirror Bridges, & Internal Combinators
(`Refine.EndToEnd.CompiledIxVMOuterE2E.Core`)

Shared foundation for all 3-stage outer STARK compression × compiled-IxVM-in-aggregation E2E
modules:
- **Section 1:** Shared-oracle `OracleComp` commutation (`LookupEq`, `DLookupInvariant`,
  `prob_bind_comm`), `ThreeStageOuterSpec`, `threeStageJointExp`, marginal/union-bound reductions,
  and 122–124-bit outer discharge arithmetic;
- **Section 2:** Deterministic outer-to-inner mirror & weak-to-`AggrTree` bridges
  (`outerMirrorLenient_to_pureF_or_collision`, `outerMirrorLenient_to_pinnedWeak_of_fuel64`,
  `PinnedMultiArityOuterAccepted`, `NarrowHopVerifierAccepted`);
- **Internal Combinators (`Refine.EndToEnd.CompiledIxVMOuterE2E.Internal`):** Shared 3-stage
  outer × inner PCD composition combinators;
- **Shared Outer Failure Events & Pinned-VK Bridge:** `OuterCompiledLeafShardedTopoFails`,
  `OuterCatalogVSetFails`, and `outerZkPinnedVk_facts`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch
   compactSingleOf decodeKey_encodeKey)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedImported (keyWith_eq_self)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement (packDigest8V05 addressV05_blake3Pure_size packDigest8V05_inj)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.CompiledVerifierIngress (CheckedBatch DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (CertifiedIxVMLinkedBelow effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (IxVMCompiledConclusion rootChecksFields16B)
open Refine.Lenient (verifyMultiStarkProofPureF verifyMultiStarkProofPureF_64)
open Refine.Outer
  (RecursionEntryMirrorLenient OuterMirrorLenientHolds outerMirrorLenientHolds_of_source
   knownClaims_of_lenient outerVerify_source_sound_closed outerVerify_zk_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed outerVerify_zk_source_sound_bits_123_closed
   verifyMultiStarkProofWithFloorF_eq_one_iff)
open Refine.EndToEnd.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness CompiledAggrWitnessedRel)
open Refine.EndToEnd.CompiledE2E128
  (aiurProfile_shards_le depth_budget_of_bits_123 compiled_aggr_pcd_depth_concrete_kappa_123)
open Refine.EndToEnd.CompiledIxVMAggrE2E

universe u

/-! ## Section 1: Shared-Oracle `OracleComp` Commutation, 3-Stage Joint Experiment, & 122–124-Bit Union Bounds -/

section OracleCommutation

variable {X : Type*} {Y : X → Type*} [DecidableEq X]

/-- Log-lookup equivalence (`dlookup` agreement at every query). -/
def LookupEq (l₁ l₂ : Log Y) : Prop :=
  ∀ x, l₁.dlookup x = l₂.dlookup x

theorem LookupEq.refl (l : Log Y) : LookupEq l l := fun _ => rfl

theorem LookupEq.append_single {l₁ l₂ : Log Y} (h : LookupEq l₁ l₂) (x : X) (y : Y x) :
    LookupEq (l₁ ++ [⟨x, y⟩]) (l₂ ++ [⟨x, y⟩]) := by
  intro z
  simp only [List.dlookup_append, h z]

theorem LookupEq.append_swap_ne {l : Log Y} {x y : X} (hne : x ≠ y) (vx : Y x) (vy : Y y) :
    LookupEq ((l ++ [⟨x, vx⟩]) ++ [⟨y, vy⟩]) ((l ++ [⟨y, vy⟩]) ++ [⟨x, vx⟩]) := by
  intro z
  simp only [List.append_assoc, List.dlookup_append]
  cases h : l.dlookup z with
  | some w => simp only [Option.some_or]
  | none =>
    simp only [Option.none_or]
    by_cases hzx : z = x
    · subst hzx
      rw [List.dlookup_cons_eq _ _ vx, List.dlookup_cons_ne _ _ hne,
        List.dlookup_nil, Option.some_or, Option.none_or]
    · by_cases hzy : z = y
      · subst hzy
        rw [List.dlookup_cons_ne _ _ hzx, List.dlookup_cons_eq _ _ vy,
          List.dlookup_nil, Option.none_or, Option.some_or]
      · rw [List.dlookup_cons_ne _ _ hzx, List.dlookup_cons_ne _ _ hzy]

/-- Function `f` on `(α, Log Y)` depends on the log only via `dlookup`. -/
def ExpectLookupInvariant {α : Type*} (f : α → Log Y → ℝ) : Prop :=
  ∀ a l₁ l₂, LookupEq l₁ l₂ → f a l₁ = f a l₂

/-- Event `E` on `(α, Log Y)` depends on the log only via `dlookup`. -/
def DLookupInvariant {α : Type*} (E : α → Log Y → Prop) : Prop :=
  ∀ a l₁ l₂, LookupEq l₁ l₂ → (E a l₁ ↔ E a l₂)

theorem expectLookupInvariant_of_dlookupInvariant {α : Type*} {E : α → Log Y → Prop}
    (hE : DLookupInvariant E) :
    ExpectLookupInvariant (fun a l => @ite ℝ (E a l) (Classical.propDecidable (E a l)) 1 0) := by
  intro a l₁ l₂ hl
  by_cases h : E a l₁
  · have h2 : E a l₂ := (hE a l₁ l₂ hl).mp h
    simp [h, h2]
  · have h2 : ¬ E a l₂ := fun hh => h ((hE a l₁ l₂ hl).mpr hh)
    simp [h, h2]

section ProbComm
variable [∀ x, Fintype (Y x)]

/-- Expectation of a `dlookup`-invariant integrand is unchanged across `LookupEq` logs. -/
theorem expect_congr_log_dlookup {α : Type*} {f : α → Log Y → ℝ}
    (hf : ExpectLookupInvariant f) (c : OracleComp Y α) {l₁ l₂ : Log Y} (h : LookupEq l₁ l₂) :
    expect f c l₁ = expect f c l₂ := by
  induction c generalizing l₁ l₂ with
  | pure a => exact hf a l₁ l₂ h
  | queryBind x k ih =>
    have hx := h x
    cases hl₁ : l₁.dlookup x with
    | some y =>
      have hl₂ : l₂.dlookup x = some y := hx.symm.trans hl₁
      rw [expect_queryBind_of_lookup hl₁, expect_queryBind_of_lookup hl₂]
      exact ih y h
    | none =>
      have hl₂ : l₂.dlookup x = none := hx.symm.trans hl₁
      rw [expect_queryBind_of_fresh hl₁, expect_queryBind_of_fresh hl₂]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ih y (h.append_single x y)

/-- Probability of a `dlookup`-invariant event is unchanged across `LookupEq` logs. -/
theorem prob_congr_log_dlookup {α : Type*} {E : α → Log Y → Prop}
    (hE : DLookupInvariant E) (c : OracleComp Y α) {l₁ l₂ : Log Y} (h : LookupEq l₁ l₂) :
    prob E c l₁ = prob E c l₂ :=
  expect_congr_log_dlookup (expectLookupInvariant_of_dlookupInvariant hE) c h

/-- Binding a query already present in the initial log returns the logged value cleanly across any
preceding computation `c`. -/
theorem expect_bind_query_of_dlookup {α γ : Type*} {f : γ → Log Y → ℝ}
    (c : OracleComp Y α) {y : X} {vy : Y y} (g : α → Y y → OracleComp Y γ)
    {l : Log Y} (hl : l.dlookup y = some vy) :
    expect f (c.bind fun a => (query y).bind fun v => g a v) l =
      expect f (c.bind fun a => g a vy) l := by
  induction c generalizing l with
  | pure a =>
    simp only [pure_bind, query_bind]
    rw [expect_queryBind_of_lookup hl]
  | queryBind x k ih =>
    rw [queryBind_bind, queryBind_bind]
    cases hx : l.dlookup x with
    | some u =>
      rw [expect_queryBind_of_lookup hx, expect_queryBind_of_lookup hx]
      exact ih u hl
    | none =>
      rw [expect_queryBind_of_fresh hx, expect_queryBind_of_fresh hx]
      congr 1
      refine Finset.sum_congr rfl fun u _ =>
        ih u (dlookup_of_prefix hl (List.prefix_append l _))

/-- Single-query commutation past an arbitrary oracle computation `c₁` when `f` is `dlookup`-invariant. -/
theorem expect_bind_query_comm {α γ : Type*} {f : γ → Log Y → ℝ}
    (hf : ExpectLookupInvariant f) (c₁ : OracleComp Y α) (y : X)
    (g : α → Y y → OracleComp Y γ) (l : Log Y) :
    expect f (c₁.bind fun a => (query y).bind fun v => g a v) l =
      expect f ((query y).bind fun v => c₁.bind fun a => g a v) l := by
  induction c₁ generalizing l with
  | pure a => rfl
  | queryBind x k ih =>
    cases hy : l.dlookup y with
    | some vy =>
      rw [expect_bind_query_of_dlookup (.queryBind x k) g hy]
      rw [query_bind, expect_queryBind_of_lookup hy]
    | none =>
      cases hx : l.dlookup x with
      | some u =>
        rw [queryBind_bind, expect_queryBind_of_lookup hx, ih u l]
        rw [query_bind, expect_queryBind_of_fresh hy, query_bind, expect_queryBind_of_fresh hy]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [queryBind_bind, expect_queryBind_of_lookup (dlookup_of_prefix hx (List.prefix_append l _))]
      | none =>
        by_cases hxy : x = y
        · subst hxy
          rw [queryBind_bind, expect_queryBind_of_fresh hx, query_bind, expect_queryBind_of_fresh hy]
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          have hxu : (l ++ [(⟨x, u⟩ : Sigma Y)]).dlookup x = some u := by
            rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq _ _ u]
          rw [expect_bind_query_of_dlookup (k u) g hxu, queryBind_bind, expect_queryBind_of_lookup hxu]
        · rw [queryBind_bind, expect_queryBind_of_fresh hx, query_bind, expect_queryBind_of_fresh hy]
          have hSwap1 :
              (∑ u : Y x, expect f ((k u).bind fun a => (query y).bind fun v => g a v)
                (l ++ [(⟨x, u⟩ : Sigma Y)])) /
                (Fintype.card (Y x) : ℝ) =
              (∑ u : Y x, (∑ v : Y y, expect f ((k u).bind fun a => g a v)
                ((l ++ [(⟨x, u⟩ : Sigma Y)]) ++ [(⟨y, v⟩ : Sigma Y)])) /
                  (Fintype.card (Y y) : ℝ)) /
                (Fintype.card (Y x) : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [ih u (l ++ [(⟨x, u⟩ : Sigma Y)])]
            have hly : (l ++ [(⟨x, u⟩ : Sigma Y)]).dlookup y = none := by
              rw [List.dlookup_append, hy, Option.none_or,
                List.dlookup_cons_ne _ _ (Ne.symm hxy), List.dlookup_nil]
            rw [query_bind, expect_queryBind_of_fresh hly]
          have hSwap2 :
              (∑ v : Y y, expect f ((queryBind x k).bind fun a => g a v)
                (l ++ [(⟨y, v⟩ : Sigma Y)])) /
                (Fintype.card (Y y) : ℝ) =
              (∑ v : Y y, (∑ u : Y x, expect f ((k u).bind fun a => g a v)
                ((l ++ [(⟨y, v⟩ : Sigma Y)]) ++ [(⟨x, u⟩ : Sigma Y)])) /
                  (Fintype.card (Y x) : ℝ)) /
                (Fintype.card (Y y) : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun v _ => ?_
            have hlx : (l ++ [(⟨y, v⟩ : Sigma Y)]).dlookup x = none := by
              rw [List.dlookup_append, hx, Option.none_or,
                List.dlookup_cons_ne _ _ hxy, List.dlookup_nil]
            rw [queryBind_bind, expect_queryBind_of_fresh hlx]
          rw [hSwap1, hSwap2]
          simp only [← Finset.sum_div, div_div]
          rw [mul_comm (Fintype.card (Y y) : ℝ) (Fintype.card (Y x) : ℝ), Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          exact expect_congr_log_dlookup hf _ (LookupEq.append_swap_ne hxy u v)

/-- Arbitrary independent computation commutation for `dlookup`-invariant expectations. -/
theorem expect_bind_comm {α β γ : Type*} {f : γ → Log Y → ℝ}
    (hf : ExpectLookupInvariant f) (c₁ : OracleComp Y α) (c₂ : OracleComp Y β)
    (g : α → β → OracleComp Y γ) (l : Log Y) :
    expect f (c₁.bind fun a => c₂.bind fun b => g a b) l =
      expect f (c₂.bind fun b => c₁.bind fun a => g a b) l := by
  induction c₂ generalizing l with
  | pure b => simp only [pure_bind]
  | queryBind y k ih =>
    have hq : OracleComp.queryBind y k = (query y).bind k := rfl
    rw [hq]
    have hL : (c₁.bind fun a => ((query y).bind k).bind (g a)) =
        c₁.bind fun a => (query y).bind fun v => (k v).bind (g a) := by
      simp only [bind_assoc]
    have hR : ((query y).bind k).bind (fun b => c₁.bind fun a => g a b) =
        (query y).bind fun v => (k v).bind fun b => c₁.bind fun a => g a b :=
      bind_assoc _ _ _
    rw [hL, hR, expect_bind_query_comm hf c₁ y (fun a v => (k v).bind (g a)) l]
    rw [expect_bind, expect_bind]
    refine expect_congr_of_outcome fun v l' _ => ih v l'

/-- Arbitrary independent computation commutation for `dlookup`-invariant events. -/
theorem prob_bind_comm {α β γ : Type*} {E : γ → Log Y → Prop}
    (hE : DLookupInvariant E) (c₁ : OracleComp Y α) (c₂ : OracleComp Y β)
    (g : α → β → OracleComp Y γ) (l : Log Y) :
    prob E (c₁.bind fun a => c₂.bind fun b => g a b) l =
      prob E (c₂.bind fun b => c₁.bind fun a => g a b) l :=
  expect_bind_comm (expectLookupInvariant_of_dlookupInvariant hE) c₁ c₂ g l

end ProbComm
end OracleCommutation

/-! ## Shared-Oracle 3-Stage Joint Experiment & Marginal Reductions -/

/-- Abstract interface of an outer byte-level verifier sharing the `ByteAns` random oracle with an
inner recursive tree experiment (`twoKeySetup` / `twoKeyRecSystem`). -/
structure ThreeStageOuterSpec (KO AttO : Type) where
  setupO : OracleComp ByteAns KO
  queryBoundSetupO : ℕ
  setupO_queryBound : setupO.QueryBound queryBoundSetupO
  vkBytesO : KO → ByteArray
  attemptO : KO → ByteArray × ByteArray → AttO
  verifyO : AttO → OracleComp ByteAns Bool
  queryBoundVerifyO : ℕ
  verifyO_queryBound : ∀ att, (verifyO att).QueryBound queryBoundVerifyO
  OuterAccepts : KO → ByteArray × ByteArray → Log ByteAns → Prop
  outerAccepts_dlookup : ∀ ko cp, DLookupInvariant (fun (_ : Unit) l => OuterAccepts ko cp l)
  outerAccepts_prefix_anti : ∀ {ko cp l₁ l₂}, l₁ <+: l₂ → OuterAccepts ko cp l₂ → OuterAccepts ko cp l₁
  OuterStmt : KO → ByteArray × ByteArray → Prop

/-- Swap the deterministic `OuterStmt` predicate of a `ThreeStageOuterSpec`. -/
def ThreeStageOuterSpec.withStmt {KO AttO : Type} (spec : ThreeStageOuterSpec KO AttO)
    (S' : KO → ByteArray × ByteArray → Prop) : ThreeStageOuterSpec KO AttO :=
  { spec with OuterStmt := S' }


namespace Internal

theorem threeStageOuterSpec_withStmt_self {KO AttO : Type}
    (spec : ThreeStageOuterSpec KO AttO) :
    spec.withStmt spec.OuterStmt = spec := by
  cases spec; rfl

end Internal

/-- Constructive `ThreeStageOuterSpec` for a transparent outer STARK with imported fixed traces. -/
noncomputable def outerTransparentImportedSpec (P : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {verifyM : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf P kO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards) verifyM) :
    ThreeStageOuterSpec Digest
      (Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest) where
  setupO := keygenRoot sysO TO
  queryBoundSetupO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  setupO_queryBound := queryBound_keygenRootComp .v6Batch sysO TO
  vkBytesO := fun dO => encodeKey (keyWith kO dO)
  attemptO := fun dO cp => (dO, compactSingleOf (keyWith kO default).compactShape cp.1 cp.2)
  verifyO := verifyM
  queryBoundVerifyO :=
    fixedRootQueries GoldilocksExt3.starkModel sysO TO +
      ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards
  verifyO_queryBound := hvO.queryBound
  OuterAccepts := fun dO cp l =>
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyCompactSingleBytesOf G (encodeKey (keyWith kO dO)) cp.1 cp.2 = true
  outerAccepts_dlookup := fun dO cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨G, hG, hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩
  outerAccepts_prefix_anti := fun {dO cp l₁ l₂} hpre ⟨G, hG, hacc⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩
  OuterStmt := fun _ cp =>
    OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO TO Goldilocks.toZMod
      P.bounds (compactSingleOf (keyWith kO default).compactShape cp.1 cp.2).preamble

/-- Constructive `ThreeStageOuterSpec` for a transparent outer STARK without fixed traces. -/
noncomputable def outerTransparentNoFixedSpec (P : Profile) (kO : Key)
    (sysO : System Goldilocks Digest)
    {V : (DomainSep.KeyedInput → Digest) →
      Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest → Bool}
    {verifyM : Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier V
      (ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards) verifyM) :
    ThreeStageOuterSpec Unit
      (Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest) where
  setupO := .pure ()
  queryBoundSetupO := 0
  setupO_queryBound := queryBound_pure () 0
  vkBytesO := fun _ => encodeKey kO
  attemptO := fun _ cp => compactSingleOf kO.compactShape cp.1 cp.2
  verifyO := verifyM
  queryBoundVerifyO := ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards
  verifyO_queryBound := hvO.queryBound
  OuterAccepts := fun _ cp l =>
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyCompactSingleBytesOf G (encodeKey kO) cp.1 cp.2 = true
  outerAccepts_dlookup := fun _ cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨G, hG, hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩
  outerAccepts_prefix_anti := fun {_ cp l₁ l₂} hpre ⟨G, hG, hacc⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩
  OuterStmt := fun _ cp =>
    OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO
      (VerifyBytesPinnedNoFixed.emptyTrace sysO)
      Goldilocks.toZMod P.bounds (compactSingleOf kO.compactShape cp.1 cp.2).preamble

/-- Constructive `ThreeStageOuterSpec` for a hiding (`--stark-zk`) outer STARK with fixed traces `TO`. -/
noncomputable def outerZkImportedSpec (P : Profile) (kO : ZkKey)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {verifyM : Digest × ZkSingleAttempt → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckZkOf P kO sysO TO)
      (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries 1) verifyM) :
    ThreeStageOuterSpec Digest (Digest × ZkSingleAttempt) where
  setupO := keygenRootZk sysO TO
  queryBoundSetupO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
  setupO_queryBound := queryBound_fixedRootZkB sysO TO (byteIfaceZ .v6ZkBatch)
  vkBytesO := fun dO => encodeZkKey (KeygenZk.zkKeyWith kO dO)
  attemptO := fun dO cp =>
    (dO, compactZkSingleOf (KeygenZk.zkKeyWith kO default).compactShape cp.1 cp.2)
  verifyO := verifyM
  queryBoundVerifyO :=
    fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
      ByteQueries.byteBatchQueries sysO.fri.numQueries 1
  verifyO_queryBound := hvO.queryBound
  OuterAccepts := fun dO cp l =>
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith kO dO)) cp.1 cp.2 = true
  outerAccepts_dlookup := fun dO cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨G, hG, hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩
  outerAccepts_prefix_anti := fun {dO cp l₁ l₂} hpre ⟨G, hG, hacc⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩
  OuterStmt := fun _ cp =>
    OneShardStatementHoldsFieldPlainFixedBaseZk GoldilocksExt3.starkModel sysO TO
      Goldilocks.toZMod P.bounds
      (compactZkSingleOf (KeygenZk.zkKeyWith kO default).compactShape cp.1 cp.2).preamble

/-- Reduction adversary passed into the outer verifier's keyed experiment. -/
def jointOuterAdv {KAV A : Type} (setupAV : OracleComp ByteAns KAV)
    (adv : KAV × ByteArray → OracleComp ByteAns A) :
    ByteArray → OracleComp ByteAns (KAV × A) := fun vkO =>
  setupAV.bind fun kAV => (adv (kAV, vkO)).bind fun a => .pure (kAV, a)

theorem jointOuterAdv_queryBound {KAV A : Type} {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ}
    (hSAV : setupAV.QueryBound NSAV) {adv : KAV × ByteArray → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q) (vkO : ByteArray) :
    (jointOuterAdv setupAV adv vkO).QueryBound (NSAV + Q) := by
  unfold jointOuterAdv
  exact hSAV.bind fun kAV => ((hQ (kAV, vkO)).bind fun _ => queryBound_pure _ 0).mono (by omega)

theorem jointOuterAdv_queryCost_v6Single {KAV A : Type} {setupAV : OracleComp ByteAns KAV}
    {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    {adv : KAV × ByteArray → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) (vkO : ByteArray) :
    (jointOuterAdv setupAV adv vkO).QueryCost (transcriptLoad .v6Single 2) (NSAV * 2 + WO) := by
  unfold jointOuterAdv
  exact (hSAV.queryCost (fun x => transcriptLoad_le .v6Single 2 x)).bind fun kAV =>
    ((hWO (kAV, vkO)).bind fun _ => queryCost_pure _ 0).mono (by omega)

/-- Reduction adversary passed into the inner two-key PCD experiment. -/
def jointInnerAdv {KAV KO A AttO : Type} (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray) :
    KAV → OracleComp ByteAns ((KO × A) × Bool) := fun kAV =>
  spec.setupO.bind fun ko =>
    (adv (kAV, spec.vkBytesO ko)).bind fun a =>
      (spec.verifyO (spec.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
        .pure ((ko, a), okO)

theorem jointInnerAdv_queryBound {KAV KO A AttO : Type} (spec : ThreeStageOuterSpec KO AttO)
    {adv : KAV × ByteArray → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q) (outerOut : KAV × A → ByteArray × ByteArray) (kAV : KAV) :
    (jointInnerAdv spec adv outerOut kAV).QueryBound
      (spec.queryBoundSetupO + Q + spec.queryBoundVerifyO) := by
  unfold jointInnerAdv
  refine (spec.setupO_queryBound.bind fun ko =>
    (hQ (kAV, spec.vkBytesO ko)).bind fun a =>
      (spec.verifyO_queryBound (spec.attemptO ko (outerOut (kAV, a)))).bind fun _ =>
        queryBound_pure _ 0).mono (by omega)

theorem jointInnerAdv_loadBounded {KAV KO A AttO : Type} (spec : ThreeStageOuterSpec KO AttO)
    (PA PV : Profile) {adv : KAV × ByteArray → OracleComp ByteAns A} {WI : Bool → ℕ}
    (hWI : ∀ b p, (adv p).QueryCost (twoKeyLoad PA PV b) (WI b))
    (outerOut : KAV × A → ByteArray × ByteArray)
    (rootI : KAV × ((KO × A) × Bool) → ByteNode) :
    LoadBounded (twoKeyLoad PA PV)
      (fun b =>
        spec.queryBoundSetupO * ((bif b then PA else PV).bounds.shards + 1) +
        WI b +
        spec.queryBoundVerifyO * ((bif b then PA else PV).bounds.shards + 1))
      ((KO × A) × Bool) (jointInnerAdv spec adv outerOut) rootI := by
  intro b kAV
  unfold jointInnerAdv
  let B := (bif b then PA else PV).bounds.shards + 1
  have hwt : ∀ x, twoKeyLoad PA PV b x ≤ B := fun x => transcriptLoad_le .v6Batch _ x
  have hS : spec.setupO.QueryCost (twoKeyLoad PA PV b) (spec.queryBoundSetupO * B) :=
    spec.setupO_queryBound.queryCost hwt
  have hV : ∀ att, (spec.verifyO att).QueryCost (twoKeyLoad PA PV b) (spec.queryBoundVerifyO * B) :=
    fun att => (spec.verifyO_queryBound att).queryCost hwt
  refine (hS.bind fun ko =>
    (hWI b (kAV, spec.vkBytesO ko)).bind fun a =>
      (hV (spec.attemptO ko (outerOut (kAV, a)))).bind fun _ =>
        queryCost_pure _ 0).mono ?_
  dsimp only [B]
  omega

/-- **Shared-oracle 3-stage joint experiment:** samples inner setup `setupAV` and outer setup
`spec.setupO`, runs `adv` against BOTH keys, executes the outer byte verifier `spec.verifyO` AND
the inner recursive verifier `V_I.verifyM` on ONE common lazily sampled `ByteAns` random oracle. -/
def threeStageJointExp {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × ((KO × A) × Bool) → Node) :
    OracleComp ByteAns ((KAV × ((KO × A) × Bool)) × Bool) :=
  setupAV.bind fun kAV =>
    spec.setupO.bind fun ko =>
      (adv (kAV, spec.vkBytesO ko)).bind fun a =>
        (spec.verifyO (spec.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
          (V_I.verifyM (rootI (kAV, ((ko, a), okO)))).bind fun okI =>
            .pure ((kAV, ((ko, a), okO)), okI)

private def threeStageMidStage {KAV KO A AttO : Type}
    (setupAV : OracleComp ByteAns KAV)
    (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray) :
    OracleComp ByteAns (KAV × ((KO × A) × Bool)) :=
  setupAV.bind fun kAV =>
    spec.setupO.bind fun ko =>
      (adv (kAV, spec.vkBytesO ko)).bind fun a =>
        (spec.verifyO (spec.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
          .pure (kAV, ((ko, a), okO))


section ThreeStageJointCore

variable {KAV KO A AttO Node : Type}
  (setupAV : OracleComp ByteAns KAV)
  (spec : ThreeStageOuterSpec KO AttO)
  (adv : KAV × ByteArray → OracleComp ByteAns A)
  (outerOut : KAV × A → ByteArray × ByteArray)
  (V_I : RomVerifier ByteAns Node)
  (rootI : KAV × ((KO × A) × Bool) → Node)

include KAV KO A AttO Node setupAV spec adv outerOut V_I rootI

theorem threeStageJointExp_eq_innerExperiment :
    threeStageJointExp setupAV spec adv outerOut V_I rootI =
      Ix.Cert.Aggr.Recursion.experiment V_I (afterSetup setupAV (jointInnerAdv spec adv outerOut)) rootI := by
  unfold threeStageJointExp Ix.Cert.Aggr.Recursion.experiment afterSetup jointInnerAdv
  simp only [bind_assoc, pure_bind]

/-- Outer marginal reduction: drops `V_I.verifyM` (`prob_bind_le_prob`) and commutes `setupAV` past
`spec.setupO` (`prob_bind_comm`). -/
theorem prob_threeStageJoint_outer_le :
    prob (fun out l =>
        spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        ¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)))
      (threeStageJointExp setupAV spec adv outerOut V_I rootI) [] ≤
    prob (fun out l =>
        spec.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
        ¬ spec.OuterStmt out.1.1 (outerOut out.1.2))
      (byteExperiment spec.verifyO
        (spec.setupO.bind fun ko => (jointOuterAdv setupAV adv (spec.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => spec.attemptO p.1 (outerOut p.2))) [] := by
  have hSplit :
      threeStageJointExp setupAV spec adv outerOut V_I rootI =
        (threeStageMidStage setupAV spec adv outerOut).bind fun q =>
          (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI) := by
    unfold threeStageJointExp threeStageMidStage
    simp only [bind_assoc, pure_bind]
  rw [hSplit]
  have hDrop :
      prob (fun out l =>
          spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          ¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)))
        ((threeStageMidStage setupAV spec adv outerOut).bind fun q =>
          (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI)) [] ≤
      prob (fun q l =>
          spec.OuterAccepts q.2.1.1 (outerOut (q.1, q.2.1.2)) l ∧
          ¬ spec.OuterStmt q.2.1.1 (outerOut (q.1, q.2.1.2)))
        (threeStageMidStage setupAV spec adv outerOut) [] := by
    refine prob_bind_le_prob fun q l' out l'' _ hV ⟨hAcc, hNot⟩ => ?_
    obtain ⟨okI, l₁, hV', hP⟩ := outcome_bind.mp hV
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hP
    exact ⟨spec.outerAccepts_prefix_anti hV'.prefix hAcc, hNot⟩
  refine hDrop.trans_eq ?_
  have hInv :
      DLookupInvariant (fun (q : KAV × ((KO × A) × Bool)) l =>
        spec.OuterAccepts q.2.1.1 (outerOut (q.1, q.2.1.2)) l ∧
        ¬ spec.OuterStmt q.2.1.1 (outerOut (q.1, q.2.1.2))) := by
    intro q l₁ l₂ hl
    exact and_congr (spec.outerAccepts_dlookup q.2.1.1 (outerOut (q.1, q.2.1.2)) () l₁ l₂ hl)
      Iff.rfl
  unfold threeStageMidStage
  rw [prob_bind_comm hInv setupAV spec.setupO]
  let repack : KAV × ((KO × A) × Bool) → (KO × (KAV × A)) × Bool :=
    fun q => ((q.2.1.1, (q.1, q.2.1.2)), q.2.2)
  have hExp :
      byteExperiment spec.verifyO
        (spec.setupO.bind fun ko => (jointOuterAdv setupAV adv (spec.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => spec.attemptO p.1 (outerOut p.2)) =
      (spec.setupO.bind fun ko =>
        setupAV.bind fun kAV =>
          (adv (kAV, spec.vkBytesO ko)).bind fun a =>
            (spec.verifyO (spec.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
              .pure (kAV, ((ko, a), okO))).bind fun q => .pure (repack q) := by
    unfold byteExperiment jointOuterAdv
    simp only [bind_assoc, pure_bind, repack]
  rw [hExp, prob_bind_pure]


theorem prob_threeStageJoint_inner_le
    (InnerBad : Node → Log ByteAns → Prop) :
    prob (fun out l =>
        spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        out.2 = true ∧ InnerBad (rootI out.1) l)
      (threeStageJointExp setupAV spec adv outerOut V_I rootI) [] ≤
    prob (fun r l => r.2 = true ∧ InnerBad (rootI r.1) l)
      (Ix.Cert.Aggr.Recursion.experiment V_I (afterSetup setupAV (jointInnerAdv spec adv outerOut)) rootI) [] := by
  rw [threeStageJointExp_eq_innerExperiment]
  exact prob_mono (fun _ _ ⟨_, hacc, hBad⟩ => ⟨hacc, hBad⟩) _ _


/-- **Unified 3-Stage ROM Union Bound:** splits joint bad acceptance (outer OR inner failure while
both outer and inner accept) into the outer byte-experiment error PLUS the inner two-key PCD
experiment error over the single shared `ByteAns` random oracle. -/
theorem prob_threeStageJoint_union_le
    (InnerBad : Node → Log ByteAns → Prop) :
    prob (fun out l =>
        spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        out.2 = true ∧
        (¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
          InnerBad (rootI out.1) l))
      (threeStageJointExp setupAV spec adv outerOut V_I rootI) [] ≤
    prob (fun out l =>
        spec.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
        ¬ spec.OuterStmt out.1.1 (outerOut out.1.2))
      (byteExperiment spec.verifyO
        (spec.setupO.bind fun ko => (jointOuterAdv setupAV adv (spec.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => spec.attemptO p.1 (outerOut p.2))) [] +
    prob (fun r l => r.2 = true ∧ InnerBad (rootI r.1) l)
      (Ix.Cert.Aggr.Recursion.experiment V_I (afterSetup setupAV (jointInnerAdv spec adv outerOut)) rootI) [] := by
  have hSplit := prob_le_add_of_outcome
    (E := fun out l =>
      spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      out.2 = true ∧
      (¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
        InnerBad (rootI out.1) l))
    (E₁ := fun out l =>
      spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      ¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)))
    (E₂ := fun out l =>
      spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      out.2 = true ∧ InnerBad (rootI out.1) l)
    (c := threeStageJointExp setupAV spec adv outerOut V_I rootI) (l := [])
    (fun _ _ _ ⟨hAcc, hOkI, hOr⟩ =>
      hOr.elim (fun hNot => Or.inl ⟨hAcc, hNot⟩) (fun hBad => Or.inr ⟨hAcc, hOkI, hBad⟩))
  exact hSplit.trans (add_le_add
    (prob_threeStageJoint_outer_le setupAV spec adv outerOut V_I rootI)
    (prob_threeStageJoint_inner_le setupAV spec adv outerOut V_I rootI InnerBad))

end ThreeStageJointCore

/-- Drops the trivial outer unit setup from `prob_threeStageJoint_outer_le` for `NoFixed` keys. -/
theorem prob_outerNoFixed_setup_eq {A AttO : Type}
    (verifyO : AttO → OracleComp ByteAns Bool)
    (adv : ByteArray → OracleComp ByteAns A)
    (vkBytes : ByteArray)
    (attempt : A → AttO)
    (E : Unit × A → Log ByteAns → Prop) :
    prob (fun out l => E out.1 l)
      (byteExperiment verifyO
        ((.pure () : OracleComp ByteAns Unit).bind fun u =>
          (adv vkBytes).bind fun a => .pure (u, a))
        (fun p => attempt p.2)) [] =
    prob (fun out l => E ((), out.1) l)
      (byteExperiment verifyO (adv vkBytes) attempt) [] := by
  have h1 :
      byteExperiment verifyO
        ((.pure () : OracleComp ByteAns Unit).bind fun u =>
          (adv vkBytes).bind fun a => .pure (u, a))
        (fun p => attempt p.2) =
      (byteExperiment verifyO (adv vkBytes) attempt).bind fun r =>
        .pure (((), r.1), r.2) := by
    unfold byteExperiment
    simp only [pure_bind, bind_assoc]
  rw [h1, prob_bind_pure]

/-! ## Concrete 122–124-Bit Outer Discharges & Union-Bound Arithmetic -/

/-- Exact 124-bit outer tight-bound discharge for any 1-shard imported outer key. -/
theorem outerImported_tightBound_bits_124
    {B : BatchBounds} (hS : B.shards = 1)
    {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hks : kO.toSystem = some sysO) (hw : kO.wireOk = true) (hT : fixedTraceOk sysO TO = true)
    (Q W : ℕ) :
    let N := ByteQueries.byteBatchQueries sysO.fri.numQueries B.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
    let SQ := B.shards * shardQueriesPrunedSponge sysO B.toBounds 32
    min 1 (tightBound 1 NT N SQ Q W) ≤ (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N NT SQ
  have hNT : NT ≤ 2 ^ 34 := TightBound.fixedRootQueries_le_of_fixedTraceOk hT
  have hq : sysO.fri.numQueries < 2 ^ 16 := TightBound.numQueries_lt_of_toSystem hw hks
  have hN1 : N = ByteQueries.byteBatchQueries sysO.fri.numQueries 1 := by simp [N, hS]
  have hN48 : NT + (NT + N) ≤ 2 ^ 48 := by
    rw [hN1]
    exact TightBound.two_nt_add_byteBatchQueries_le_pow48 hNT (by omega) hq
  have hSQ : SQ ≤ 2 * (NT + (NT + N)) := by
    simpa [SQ, N] using TightBound.unpinnedSQ_le_two_mul sysO B NT (by omega)
  exact TightBound.tightBound_bits_124 1 NT N SQ Q W (by omega) hN48 hSQ

/-- Exact 124-bit outer tight-bound discharge for any 1-shard outer key without fixed traces. -/
theorem outerNoFixed_tightBound_bits_124
    {B : BatchBounds} (hS : B.shards = 1)
    {kO : Key} {sysO : System Goldilocks Digest}
    (hks : kO.toSystem = some sysO) (hw : kO.wireOk = true) (Q W : ℕ) :
    let N := ByteQueries.byteBatchQueries sysO.fri.numQueries B.shards
    let SQ := B.shards * shardQueriesPrunedSponge sysO B.toBounds 32
    min 1 (tightBound 1 0 N SQ Q W) ≤ ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N SQ
  have hq : sysO.fri.numQueries < 2 ^ 16 := TightBound.numQueries_lt_of_toSystem hw hks
  have hN1 : N = ByteQueries.byteBatchQueries sysO.fri.numQueries 1 := by simp [N, hS]
  have hN48 : 0 + (0 + N) ≤ 2 ^ 48 := by
    rw [hN1]
    exact TightBound.two_nt_add_byteBatchQueries_le_pow48 (by omega) (by omega) hq
  have hSQ : SQ ≤ 2 * (0 + (0 + N)) := by
    simpa [SQ, N] using TightBound.unpinnedSQ_le_two_mul sysO B 0 (by omega)
  simpa using TightBound.tightBound_bits_124 1 0 N SQ Q W (by omega) hN48 hSQ

/-- **124-bit Transparent Outer Soundness (`outerVerify_sound_bits_124`):**
Upgrades `OuterCompact.outerVerify_sound` directly to `≤ work_O / 2^124` for BOTH imported
fixed-trace keys (`NT + Q + NT + N + W`) and no-fixed keys (`Q + N + W`). -/
theorem outerVerify_sound_bits_124 {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts false profile key claims proof = true)
    (hk : outerKeyCheck false profile key fixed = true) :
    ∃ P, outerProfile false profile = some P ∧ P.verifyCompactSingleBytes key claims proof = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey key = some k ∧
          k.toSystem = some sys ∧ k.wireOk = true ∧ fixedTraceOk sys T = true ∧
          P.bounds.shards = 1 ∧ OuterSoundImported P key k sys T ∧
          ∀ verifyM (_ : ComputesByteVerifier (fixedSingleCheckOf P k sys T)
              (fixedRootQueries GoldilocksExt3.starkModel sys T +
                ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM)
            (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
            (∀ vk, (adv vk).QueryBound Q) →
            (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
            ∀ output : A → ByteArray × ByteArray,
              let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
              let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
              let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
              prob (fun out l =>
                  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                    P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                      (output out.1.2).1 (output out.1.2).2 = true) ∧
                  ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
                    Goldilocks.toZMod P.bounds
                    (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                      (output out.1.2).2).preamble)
                (byteExperiment verifyM (keyedAdversary k sys T adv)
                  fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                    (output p.2).2)) [] ≤
                tightBound 1 NT N SQ Q W →
              prob (fun out l =>
                  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                    P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                      (output out.1.2).1 (output out.1.2).2 = true) ∧
                  ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
                    Goldilocks.toZMod P.bounds
                    (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                      (output out.1.2).2).preamble)
                (byteExperiment verifyM (keyedAdversary k sys T adv)
                  fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                    (output p.2).2)) [] ≤
                (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) ∨
       (∃ k sys, decodeKey key = some k ∧ k.toSystem = some sys ∧
          k.wireOk = true ∧ P.bounds.shards = 1 ∧ OuterSoundNoFixed P key k sys ∧
          ∀ verifyM (_ : ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof)
              (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM)
            (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
            (∀ vk, (adv vk).QueryBound Q) →
            (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
            ∀ output : A → ByteArray × ByteArray,
              let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
              let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
              prob (fun out l =>
                  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                    P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                      (output out.1).2 = true) ∧
                  ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
                    (VerifyBytesPinnedNoFixed.emptyTrace sys)
                    Goldilocks.toZMod P.bounds
                    (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
                (byteExperiment verifyM (adv (encodeKey k))
                  fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
                tightBound 1 0 N SQ Q W →
              prob (fun out l =>
                  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                    P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                      (output out.1).2 = true) ∧
                  ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
                    (VerifyBytesPinnedNoFixed.emptyTrace sys)
                    Goldilocks.toZMod P.bounds
                    (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
                (byteExperiment verifyM (adv (encodeKey k))
                  fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
                ((Q + N + W : ℕ) : ℝ) / 2 ^ 124)) := by
  obtain ⟨P, pre, k, hP, hpre, hd, hv, hcase⟩ := outerVerify_hypotheses h hk
  have hcases := outerPreset_cases hpre
  refine ⟨P, hP, hv, ?_⟩
  rcases hcase with hnf | ⟨T, hT, himp⟩
  · obtain ⟨sys, hks, hw, _, _, hsysOk⟩ := Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardNoFixed_spec hnf
    obtain ⟨_, hS1, _⟩ := Cryptix.CertiFRI.P3.KeyChecked.oneShardSysOk_spec hsysOk
    obtain ⟨sys', hks', hs⟩ := outerSoundNoFixed_of_check hcases hd hnf
    rw [hks] at hks'; cases hks'
    refine Or.inr ⟨k, sys, hd, hks, hw, hS1, hs, ?_⟩
    intro verifyM _ A adv Q W _ _ output N SQ htb
    exact TightBound.prob_le_of_min_le htb (outerNoFixed_tightBound_bits_124 hS1 hks hw Q W)
  · obtain ⟨k', sys, hd', hks, hw, _, hFT, _, hsysOk⟩ :=
      Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardImported_spec himp
    rw [hd] at hd'; cases hd'
    obtain ⟨_, hS1, _⟩ := Cryptix.CertiFRI.P3.KeyChecked.oneShardSysOk_spec hsysOk
    obtain ⟨k'', sys', hd'', hks', hs⟩ := outerSoundImported_of_check hcases himp
    rw [hd] at hd''; cases hd''
    rw [hks] at hks'; cases hks'
    refine Or.inl ⟨T, k, sys, hT, hd, hks, hw, hFT, hS1, hs, ?_⟩
    intro verifyM _ A adv Q W _ _ output N NT SQ htb
    exact TightBound.prob_le_of_min_le htb (outerImported_tightBound_bits_124 hS1 hks hw hFT Q W)


private theorem sum_div_pow123_le_max_div_pow122 {wO wA : ℝ} :
    (wO + wA) / (2 : ℝ) ^ 123 ≤ (max wO wA) / 2 ^ 122 := by
  have hm : wO + wA ≤ 2 * max wO wA := by
    have := le_max_left wO wA
    have := le_max_right wO wA
    linarith
  calc (wO + wA) / (2 : ℝ) ^ 123 ≤ (2 * max wO wA) / (2 : ℝ) ^ 123 :=
        div_le_div_of_nonneg_right hm (by positivity)
    _ = (max wO wA) / (2 : ℝ) ^ 122 := by ring

set_option maxRecDepth 4000 in
/-- Arithmetic union bound combining 124-bit outer soundness with 123-bit inner PCD soundness. -/
theorem outer124_add_aggr123_le {wO wA : ℝ} (hwO : 0 ≤ wO) (_hwA : 0 ≤ wA) :
    wO / 2 ^ 124 + wA / 2 ^ 123 ≤ (wO + wA) / 2 ^ 123 ∧
    (wO + wA) / 2 ^ 123 ≤ (max wO wA) / 2 ^ 122 := by
  have h1 : wO / (2 : ℝ) ^ 124 + wA / 2 ^ 123 = (wO / 2 + wA) / 2 ^ 123 := by ring
  have h2 : (wO / 2 + wA) / (2 : ℝ) ^ 123 ≤ (wO + wA) / 2 ^ 123 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  exact ⟨h1.symm ▸ h2, sum_div_pow123_le_max_div_pow122⟩

/-- Arithmetic union bound combining 123-bit outer soundness with 123-bit inner PCD soundness. -/
theorem outer123_add_aggr123_le {wO wA : ℝ} :
    wO / (2 : ℝ) ^ (123 : ℝ) + wA / 2 ^ 123 = (wO + wA) / 2 ^ 123 ∧
    (wO + wA) / 2 ^ 123 ≤ (max wO wA) / 2 ^ 122 := by
  have hpow : (2 : ℝ) ^ (123 : ℝ) = (2 : ℝ) ^ (123 : ℕ) := by norm_num
  have h1 : wO / (2 : ℝ) ^ (123 : ℝ) + wA / 2 ^ 123 = (wO + wA) / 2 ^ 123 := by
    rw [hpow]
    ring
  exact ⟨h1, sum_div_pow123_le_max_div_pow122⟩
/-- Arithmetic union bound combining 123.7-bit ZK outer soundness with 123-bit inner PCD soundness. -/
theorem outer123_7_add_aggr123_le {wO wA : ℝ} (hwO : 0 ≤ wO) :
    wO / (2 : ℝ) ^ (123.7 : ℝ) + wA / 2 ^ 123 ≤ (wO + wA) / 2 ^ 123 := by
  have hpow : (2 : ℝ) ^ (123 : ℝ) ≤ (2 : ℝ) ^ (123.7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hle : wO / (2 : ℝ) ^ (123.7 : ℝ) ≤ wO / (2 : ℝ) ^ (123 : ℝ) :=
    div_le_div_of_nonneg_left hwO (Real.rpow_pos_of_pos (by norm_num) _) hpow
  have heq : wO / (2 : ℝ) ^ (123 : ℝ) + wA / 2 ^ 123 = (wO + wA) / 2 ^ 123 :=
    outer123_add_aggr123_le.1
  linarith

/-- Concrete-`κ` + fixed-budget (`2^60` / `2^80`) corollary over combined `(outer + aggr)` work. -/
theorem outer_aggr_concrete_kappa_123 {p workTotal : ℝ} {d : ℕ} {κ : ℕ → ℕ → ℝ} {Q_in : ℕ}
    (hp : p ≤ workTotal / 2 ^ 123 + ∑ k : Fin d, κ k Q_in)
    (hκ : ∀ k : Fin d, κ k Q_in ≤ workTotal / 2 ^ 124)
    (hwork : 0 ≤ workTotal) :
    p ≤ (1 + (d : ℝ)) * (workTotal / 2 ^ 123) ∧
    (workTotal ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
    (workTotal ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) :=
  compiled_aggr_pcd_depth_concrete_kappa_123 hp hκ hwork

/-! ## Section 2: Deterministic Outer-to-Inner Mirror & Weak-to-`AggrTree` Bridges -/

/-- **Deterministic Outer-to-Inner Lenient Mirror Bridge:**
Given `OuterMirrorLenientHolds pre` on an outer preamble carrying claims for `(a, b)` and known
verifier claims `cb₀` (`cb₀.size < 2^35`, `packDigest8V05 (AddressV05.blake3Pure cb₀) = b`), either:
1. the lenient recursive verifier mirror `Refine.Outer.verifyMultiStarkProofPureF` accepts
   `(kb, cb₀, pb)` at some `kb.size < 2^64`, `fuel`, and `(sd, cd)` matching `(a, b)`, OR
2. a concrete 256-bit BLAKE3 collision `cb ≠ cb₀ ∧ AddressV05.blake3Pure cb = AddressV05.blake3Pure cb₀`
   occurred! -/
theorem outerMirrorLenient_to_pureF_or_collision
    {pre : BatchPreamble Goldilocks Digest}
    (hMirror : OuterMirrorLenientHolds pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8V05 (AddressV05.blake3Pure cb₀) = b) :
    (∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8V05 (AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      digest8OfWords cd = b ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧
      _root_.AddressV05.blake3Pure cb = _root_.AddressV05.blake3Pure cb₀) :=
  knownClaims_of_lenient (hMirror a b hclaims) cb₀ hcb₀ hb₀

/-- **Fuel-parameterized mirror statement of `MultiStark::verify_multi_stark_proof`:**
identical to `Refine.Outer.RecursionEntryMirrorLenient`, except that proof acceptance holds at the
concrete accepting execution's sampler fuel `fuel` rather than an existentially quantified fuel. -/
def RecursionEntryMirrorF (fuel : Nat) (a b : Digest8) : Prop :=
  ∃ (kb cb : ByteArray) (sd cd : StarkWire.Digest32Words),
    kb.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
    StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes kb.data.toList)) = sd ∧
    packDigest8V05 (_root_.AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
    StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes cb.data.toList)) = cd ∧
    packDigest8V05 (_root_.AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
    (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (WireBridge.ofBytes cb.data.toList)).rest = .nil ∧
    (cb.size < 2 ^ 35 →
      ∃ pb : ByteArray,
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes cb.data.toList)
          (WireBridge.ofBytes pb.data.toList) = 1)

/-- Forgetting the concrete sampler fuel recovers `Refine.Outer.RecursionEntryMirrorLenient`. -/
theorem recursionEntryMirrorF_to_lenient {fuel : Nat} {a b : Digest8}
    (h : RecursionEntryMirrorF fuel a b) : RecursionEntryMirrorLenient a b := by
  obtain ⟨kb, cb, sd, cd, hkb, hcb, hsd, hka, hsda, hcd, hcbB, hcdb, hsys, hcl, hcr, hacc⟩ := h
  exact ⟨kb, cb, sd, cd, hkb, hcb, hsd, hka, hsda, hcd, hcbB, hcdb, hsys, hcl, hcr, fun h35 =>
    let ⟨pb, hp⟩ := hacc h35
    ⟨fuel, pb, hp⟩⟩

/-- **Fuel-preserving known-claims dichotomy:** given `RecursionEntryMirrorF fuel a b` and known
verifier claims `cb₀` (`cb₀.size < 2 ^ 35`, `packDigest8V05 (AddressV05.blake3Pure cb₀) = b`), preserves
the concrete execution fuel `fuel` or exhibits a target-scoped 256-bit BLAKE3 collision against
`cb₀`. -/
theorem knownClaims_of_lenientF {fuel : Nat} {a b : Digest8}
    (h : RecursionEntryMirrorF fuel a b)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) = b) :
    (∃ (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      digest8OfWords cd = b ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧
      _root_.AddressV05.blake3Pure cb = _root_.AddressV05.blake3Pure cb₀) := by
  obtain ⟨kb, cb, sd, cd, hkb64, -, -, hka, hsda, -, hcbB, hcdb, -, -, -, hacc⟩ := h
  by_cases heq : cb = cb₀
  · subst heq
    obtain ⟨pb, hp⟩ := hacc hcb₀
    exact .inl ⟨kb, pb, sd, cd, hkb64, hka, hsda, hcdb, hp⟩
  · refine .inr ⟨cb, heq, ?_⟩
    exact packDigest8V05_inj (addressV05_blake3Pure_size cb) (addressV05_blake3Pure_size cb₀)
      (hcbB.trans hb₀.symm)

/-- **Fuel-parameterized outer preamble mirror predicate (`OuterMirrorLenientFHolds fuel pre`):**
every `(a, b)` carried by `pre` satisfies `RecursionEntryMirrorF fuel a b` at the concrete
accepting execution's sampler fuel `fuel`. -/
def OuterMirrorLenientFHolds (fuel : Nat) (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ a b : Digest8,
    batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)] →
    RecursionEntryMirrorF fuel a b

theorem outerMirrorLenientFHolds_to_lenient {fuel : Nat} {pre : BatchPreamble Goldilocks Digest}
    (h : OuterMirrorLenientFHolds fuel pre) : OuterMirrorLenientHolds pre :=
  fun a b hc => recursionEntryMirrorF_to_lenient (h a b hc)

/-- **Fuel-preserving deterministic outer-to-inner mirror bridge:** refines
`OuterMirrorLenientFHolds fuel pre` on known claims `cb₀` into `verifyMultiStarkProofPureF fuel`
at that concrete `fuel`, or exhibits a target-scoped 256-bit BLAKE3 collision against `cb₀`. -/
theorem outerMirrorLenientF_to_pureF_or_collision
    {fuel : Nat} {pre : BatchPreamble Goldilocks Digest}
    (hMirror : OuterMirrorLenientFHolds fuel pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) = b) :
    (∃ (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      digest8OfWords cd = b ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧
      _root_.AddressV05.blake3Pure cb = _root_.AddressV05.blake3Pure cb₀) :=
  knownClaims_of_lenientF (hMirror a b hclaims) cb₀ hcb₀ hb₀

/-- **Fuel-64 + `VerifierEntries.streamsFit` Upgrade to CertiFRI's Weak Pinned Verifier:**
Under `fuel ≤ 64`, `VerifierEntries.streamsFit`, `claimsAtMostOneOk`, `decodeKey`, `Pinned.keyOk`,
and `FixedTables.programKeyBoundsOk`, `verifyMultiStarkProofPureF fuel` acceptance implies
`Pinned.verifyBatchBytesPinnedWeak kb cb₀ pb = true`.

**Weak-vs-Strong Mirror Boundary Note:** `Pinned.verifyBatchBytesPinnedWeak` checks `shapeOkWeak`
(`fun _ => 0` in place of `Stark.quotientLog`) and does not run the two-key ROM verifier's
fixed-trace root check; Section 3 closes the strong side unconditionally by verifying the inner
two-key root node inside `threeStageJointExp` over the shared `ByteAns` random oracle. -/
theorem verifyMultiStarkProofPureF_to_pinnedWeak
    {fuel : Nat} (hfuel : fuel ≤ 64)
    {sd cd : StarkWire.Digest32Words} {kb cb₀ pb : ByteArray} {k : Key}
    (hPureF : verifyMultiStarkProofPureF fuel sd cd
      (WireBridge.ofBytes kb.data.toList)
      (WireBridge.ofBytes cb₀.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1)
    (hfit : VerifierEntries.streamsFit
      (WireBridge.ofBytes kb.data.toList)
      (WireBridge.ofBytes cb₀.data.toList)
      (WireBridge.ofBytes pb.data.toList) = true)
    (hone : WireBridge.claimsAtMostOneOk
      (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
      (StarkWire.readClaims (WireBridge.ofBytes cb₀.data.toList)).val = 1)
    (hk : decodeKey kb = some k) (hkey : Pinned.keyOk k = true)
    (hunseg : Pinned.keyHasUnsegmentedRom k = false)
    (hwt : WireBridge.keyRowWeightsMirrorOk k = true)
    (hbounds : FixedTables.programKeyBoundsOk kb = true) :
    Pinned.verifyBatchBytesPinnedWeak kb cb₀ pb = true ∧
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = digest8OfWords sd ∧
      packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) = digest8OfWords cd := by
  obtain ⟨hsd, hcd, hcore⟩ := verifyMultiStarkProofWithFloorF_eq_one_iff.mp hPureF
  have hcore64 :
      Refine.Lenient.verifyBatchBytesCoreF 64 1
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 := by
    rw [Refine.Lenient.verifyBatchBytesCoreF_mono hfuel (by rw [hcore]; decide)]
    exact hcore
  have hPure64 :
      verifyMultiStarkProofPureF 64 sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 :=
    verifyMultiStarkProofWithFloorF_eq_one_iff.mpr ⟨hsd, hcd, hcore64⟩
  rw [congrFun (congrFun (congrFun (congrFun (congrFun verifyMultiStarkProofPureF_64 sd) cd) _) _) _] at hPure64
  have hrec : VerifierEntries.verifyRecursive sd cd
      (WireBridge.ofBytes kb.data.toList)
      (WireBridge.ofBytes cb₀.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1 :=
    (VerifierEntries.verifyRecursive_accepts sd cd _ _ _).mpr hPure64
  obtain ⟨hweak, -, -, hpd1, hpd2⟩ :=
    WireBridge.verifyBatchBytesPinnedWeak_of_verifyRecursive hrec hfit hone hk hkey hunseg hwt hbounds
  exact ⟨hweak, hpd1, hpd2⟩

/-- **1-shard pinned multi-arity intermediate outer-hop acceptance (`PinnedMultiArityOuterAccepted`):**
models intermediate `LeanTiling2V1` hops (`i ≥ 1`) verified inside `StarkVerifierOuterHop`:
- `pre ∈ {.balanced, .ultraZk}` with `pre.pinned = true` (`L = 8` for `balanced`, `L = 10` for
  `ultraZk`; explicitly rejecting unpinned `fast`);
- `P.bounds.shards = 1`, `P.bounds.messages = 0`, `stage1Pinning = true`
  (`key.toPinnedSystem = some sys`, `KeyChecks.pinnedGateOk P sys = true`);
- `KeyChecks.pinnedSysOk P pre sys false true = true`;
- accepted by CertiFRI's pinned byte verifier
  `P.verifyBytesPinned kb cb (Wire.encodeMessages #[]) pb = true`.

Crucially, 1-shard pinned outer hops do **NOT** require binary-only `Pinned.keyOk` (Finding 18B)
or `Pinned.keyHasUnsegmentedRom = false` (Finding 18C), because 1-shard batches cannot
ROM-equivocate across shards — making `SingleCircuit`/`MixedCompact` `LeanTiling2V1` intermediate
hops genuinely satisfiable. -/
def PinnedMultiArityOuterAccepted (kb cb pb : ByteArray) : Prop :=
  ∃ (P : Profile) (pre : Preset) (key : Key) (sys : System Goldilocks Digest),
    (pre = .balanced ∨ pre = .ultraZk) ∧
    pre.pinned = true ∧
    P.bounds.shards = 1 ∧
    P.bounds.messages = 0 ∧
    decodeKey kb = some key ∧
    key.toPinnedSystem = some sys ∧
    KeyChecks.pinnedSysOk P pre sys false true = true ∧
    KeyChecks.pinnedGateOk P sys = true ∧
    P.verifyBytesPinned kb cb (Wire.encodeMessages #[]) pb = true

/-- **Per-hop verifier acceptance (`NarrowHopVerifierAccepted`):**
- `isOuterHop = false` (hop `0`, inner pinned binary segmented-ROM `IXAGGR2` / `IxVM`):
  `Pinned.verifyBatchBytesPinnedWeak kb cb pb = true`;
- `isOuterHop = true` (intermediate `LeanTiling2V1` multi-arity 1-shard pinned hop `i ≥ 1`):
  `PinnedMultiArityOuterAccepted kb cb pb`. -/
def NarrowHopVerifierAccepted (isOuterHop : Bool) (kb cb pb : ByteArray) : Prop :=
  if isOuterHop then
    PinnedMultiArityOuterAccepted kb cb pb
  else
    Pinned.verifyBatchBytesPinnedWeak kb cb pb = true

/-- End-to-end deterministic composition from `OuterMirrorLenientFHolds fuel pre` at concrete
accepting-run sampler fuel `fuel` (non-vacuous accepting-run fuel bound `hfuel : isOuterHop = false → fuel ≤ 64`,
avoiding the vacuous universal `∀ fuel, ... → fuel ≤ 64` contradicted by `verifyMultiStarkProofPureF_mono`):
- when `isOuterHop = false` (inner pinned binary segmented-ROM `IXAGGR2`/`IxVM` hop), upgrades to
  `Pinned.verifyBatchBytesPinnedWeak kb cb₀ pb = true`;
- when `isOuterHop = true` (intermediate 1-shard pinned multi-arity `LeanTiling2V1` outer hop),
  upgrades to `PinnedMultiArityOuterAccepted kb cb₀ pb` (without requiring binary-only
  `Pinned.keyOk` or `Pinned.keyHasUnsegmentedRom = false`);
or exhibits a target-scoped 256-bit BLAKE3 collision against `cb₀`. -/
theorem outerMirrorLenient_to_pinnedWeak_of_fuel64
    {fuel : Nat} {pre : BatchPreamble Goldilocks Digest}
    (hMirror : OuterMirrorLenientFHolds fuel pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) = b)
    (isOuterHop : Bool := false)
    (hfuel : isOuterHop = false → fuel ≤ 64)
    (hClose : ∀ (kb pb : ByteArray) (sd cd : StarkWire.Digest32Words),
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = a →
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 →
      if isOuterHop then
        PinnedMultiArityOuterAccepted kb cb₀ pb
      else
        VerifierEntries.streamsFit
          (WireBridge.ofBytes kb.data.toList)
          (WireBridge.ofBytes cb₀.data.toList)
          (WireBridge.ofBytes pb.data.toList) = true ∧
        WireBridge.claimsAtMostOneOk
          (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
          (StarkWire.readClaims (WireBridge.ofBytes cb₀.data.toList)).val = 1 ∧
        ∃ k : Key, decodeKey kb = some k ∧ Pinned.keyOk k = true ∧
          Pinned.keyHasUnsegmentedRom k = false ∧
          WireBridge.keyRowWeightsMirrorOk k = true ∧
          FixedTables.programKeyBoundsOk kb = true) :
    (∃ (kb pb : ByteArray),
      packDigest8V05 (_root_.AddressV05.blake3Pure kb) = a ∧
      NarrowHopVerifierAccepted isOuterHop kb cb₀ pb) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧
      _root_.AddressV05.blake3Pure cb = _root_.AddressV05.blake3Pure cb₀) := by
  rcases outerMirrorLenientF_to_pureF_or_collision hMirror hclaims cb₀ hcb₀ hb₀ with
    ⟨kb, pb, sd, cd, _, hpa, _, _, hPureF⟩ | hCol
  · have hC := hClose kb pb sd cd hpa hPureF
    cases isOuterHop with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hC
      obtain ⟨hfit, hone, k, hk, hkey, hunseg, hwt, hbounds⟩ := hC
      obtain ⟨hweak, _, _⟩ :=
        verifyMultiStarkProofPureF_to_pinnedWeak (hfuel rfl) hPureF hfit hone hk hkey hunseg hwt hbounds
      exact Or.inl ⟨kb, pb, hpa, hweak⟩
    | true =>
      simp only [↓reduceIte] at hC
      exact Or.inl ⟨kb, pb, hpa, hC⟩
  · exact Or.inr hCol

/-- Extracts `P.bounds.shards = 1` and `fixedTraceOk sys T = true` from the key-check hypotheses
of `EntryH2.outerVerify_source_sound_closed`. -/
theorem outerLink_fixedTraceOk_of_check
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf)
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.wireOk = true)
    (hkc : Pf.keyChecksOneShardImported pre (encodeKey key) T false true = true) :
    Pf.bounds.shards = 1 ∧ fixedTraceOk sys T = true := by
  have hS1 : Pf.bounds.shards = 1 := outerProfile_shards_eq_one hP
  have hdecK : decodeKey (encodeKey key) = some key :=
    decodeKey_encodeKey key (Key.wireOk_spec hw) hck
  obtain ⟨k', sys', hd', hs', _, _, hFT, _, _⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksOneShardImported_spec hkc
  rw [hdecK] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  exact ⟨hS1, hFT⟩

/-- Direct deterministic `CheckedBatch` → `CompiledAggrStepWitness` → 19-shape
`PinnedAcceptedAggrTree` → `AggrDerivation19` → `AggrNodeHolds` bridge helper. -/
theorem outer_checkedBatch_to_aggrTree
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray}
    (hBatch : CheckedBatch kA sysA TA idxA a b bytes) :
    ∃ w : AggregatePure.AggrStepWitness,
      CompiledAggrStepWitness sourceA entryA a b w ∧
      ∀ {tbl : List ByteArray}
        (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
        (t : AggregatePure.AggrTreeWitness),
        t.rootStep = w →
        AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
        AggregateSpec.AggrTreeCovered tbl t →
        AggregateSpec.AllTreeChildrenPinnedAdmissible t →
        AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
        Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
          (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
        _root_.Aggr.AggrDerivation19 sem batchClaim
          (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
        _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b)) := by
  obtain ⟨w, hw⟩ :=
    Refine.EndToEnd.CompiledPcd.compiledAggrStepWitness_of_checkedBatch linkA unitA hEntryA hBatch
  refine ⟨w, hw, fun ctx t hrootEq hsub hcov hadm => ?_⟩
  obtain ⟨_, _, _, _, _, hacc⟩ := hw
  rw [← hrootEq] at hacc
  exact AggregateSpec.acceptedAggrTree_of_stepAndSubtrees hacc hsub ctx hcov hadm



namespace Internal

/-! ## Shared Internal 3-Stage Outer × Inner PCD Composition Combinators -/

abbrev AggrSemT :=
  _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry

abbrev BatchClaimT :=
  Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop

abbrev TwoKeyComputes (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (v : Digest × PinnedBatch → OracleComp ByteAns Bool) : Prop :=
  ComputesByteVerifier
    (fixedCheckOf (aiurProfile k) k (sys.withFixedCommit default) T)
    (nodeQueries (aiurProfile k) (sys.withFixedCommit default) T) v

theorem twoKeySetup_queryBound
    (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) :
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound
      (fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV) :=
  queryBound_pairSetup
    (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
    (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)

abbrev ThreeStageJointTriple {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × ((KO × A) × Bool) → Node)
    (InnerBad : Node → Log ByteAns → Prop)
    (denomO workO workI : ℝ) (d : ℕ) (κ : ℕ → ℕ → ℝ) (Q_in : ℕ) : Prop :=
  let p := prob (fun out l =>
      specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      out.2 = true ∧
      (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
        InnerBad (rootI out.1) l))
    (threeStageJointExp setupAV specO adv outerOut V_I rootI) []
  p ≤ workO / denomO + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
  p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
  p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

theorem threeStageJoint_bounds
    {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × ((KO × A) × Bool) → Node)
    (InnerBad : Node → Log ByteAns → Prop)
    {denomO workO workI : ℝ} {d : ℕ} {κ : ℕ → ℕ → ℝ} {Q_in : ℕ}
    (h123 : workO / denomO + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123)
    (hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv setupAV adv (specO.vkBytesO ko)).bind fun ka =>
            .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
        workO / denomO)
    (hInnerProb :
      prob (fun r l => r.2 = true ∧ InnerBad (rootI r.1) l)
        (Ix.Cert.Aggr.Recursion.experiment V_I
          (afterSetup setupAV (jointInnerAdv specO adv outerOut)) rootI) [] ≤
        workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :
    ThreeStageJointTriple setupAV specO adv outerOut V_I rootI InnerBad
      denomO workO workI d κ Q_in := by
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            InnerBad (rootI out.1) l))
        (threeStageJointExp setupAV specO adv outerOut V_I rootI) [] ≤
      workO / denomO + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in :=
    ((prob_threeStageJoint_union_le setupAV specO adv outerOut V_I rootI InnerBad).trans
      (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add sum_div_pow123_le_max_div_pow122 le_rfl)⟩

abbrev OuterTransparent124BoundFor (Pf : Profile) (keyO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    (verifyM : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool) : Prop :=
  let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
  let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
    (∀ vk, (adv vk).QueryBound Q) →
    (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
    ∀ output : A → ByteArray × ByteArray,
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
              (output out.1.2).1 (output out.1.2).2 = true) ∧
          ¬ OuterStmt
            (compactSingleOf (keyWith keyO default).compactShape (output out.1.2).1
              (output out.1.2).2).preamble)
        (byteExperiment verifyM (keyedAdversary keyO sysO TO adv)
          fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape (output p.2).1
            (output p.2).2)) [] ≤
        (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124

abbrev OuterTransparent124Bound (Pf : Profile) (keyO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop) : Prop :=
  ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) verifyM ∧
    OuterTransparent124BoundFor Pf keyO sysO TO OuterStmt verifyM

theorem outerTransparent124Bound_mono
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {S₁ S₂ : BatchPreamble Goldilocks Digest → Prop}
    (h : OuterTransparent124Bound Pf keyO sysO TO S₁)
    (himp : ∀ pre, S₁ pre → S₂ pre) :
    OuterTransparent124Bound Pf keyO sysO TO S₂ := by
  obtain ⟨vO, hvO, hbound⟩ := h
  exact ⟨vO, hvO, fun A adv Q W hQ hW output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun h1 => hE.2 (himp _ h1)⟩) _ _).trans
      (hbound A adv Q W hQ hW output)⟩

theorem outerTransparent124Bound_of_tight
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {S₁ S₂ : BatchPreamble Goldilocks Digest → Prop}
    (hS1 : Pf.bounds.shards = 1) (hsysO : keyO.toSystem = some sysO)
    (hwO : keyO.wireOk = true) (hFT : fixedTraceOk sysO TO = true)
    {vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
    (htb :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sysO Pf.bounds.toBounds 32
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ S₁ (compactSingleOf (keyWith keyO default).compactShape (output out.1.2).1
                (output out.1.2).2).preamble)
            (byteExperiment vO (keyedAdversary keyO sysO TO adv)
              fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W)
    (himp : ∀ pre, S₁ pre → S₂ pre) :
    OuterTransparent124Bound Pf keyO sysO TO S₂ :=
  outerTransparent124Bound_mono
    ⟨vO, hvO, fun A adv Q W hQ hW output =>
      TightBound.prob_le_of_min_le (htb A adv Q W hQ hW output)
        (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q W)⟩
    himp

theorem outerCompact_outer124Bound
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true) :
    OuterTransparent124Bound Pf keyO sysO TO OuterMirrorLenientHolds := by
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  exact outerTransparent124Bound_of_tight hS1 hsysO hwO hFT hvO htb (fun _ h => h)

abbrev OuterZk1237BoundFor (Pf : Profile) (keyO : ZkKey)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    (verifyM : Digest × ZkSingleAttempt → OracleComp ByteAns Bool) : Prop :=
  let N := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
  let NT := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
  ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
    (∀ vk, (adv vk).QueryBound Q) →
    ∀ output : A → ByteArray × ByteArray,
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
              (output out.1.2).1 (output out.1.2).2 = true) ∧
          ¬ OuterStmt
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
              (output out.1.2).1 (output out.1.2).2).preamble)
        (byteExperiment verifyM (keyedAdversaryZk keyO sysO TO adv)
          fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
            (output p.2).1 (output p.2).2)) [] ≤
        (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ)

abbrev OuterZk1237Bound (Pf : Profile) (keyO : ZkKey)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop) : Prop :=
  ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
      (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries 1) verifyM ∧
    OuterZk1237BoundFor Pf keyO sysO TO OuterStmt verifyM

theorem outerZk1237Bound_mono
    {Pf : Profile} {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {S₁ S₂ : BatchPreamble Goldilocks Digest → Prop}
    (h : OuterZk1237Bound Pf keyO sysO TO S₁)
    (himp : ∀ pre, S₁ pre → S₂ pre) :
    OuterZk1237Bound Pf keyO sysO TO S₂ := by
  obtain ⟨vO, hvO, hbound⟩ := h
  exact ⟨vO, hvO, fun A adv Q hQ output =>
    (prob_mono (fun _ _ hE => ⟨hE.1, fun h1 => hE.2 (himp _ h1)⟩) _ _).trans
      (hbound A adv Q hQ output)⟩

abbrev CompiledAggrTreeClause (sem : AggrSemT) (batchClaim : BatchClaimT)
    (a b : Digest8) (w : AggregatePure.AggrStepWitness) : Prop :=
  ∀ {tbl : List ByteArray}
    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
    (t : AggregatePure.AggrTreeWitness),
    t.rootStep = w →
    AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
    AggregateSpec.AggrTreeCovered tbl t →
    AggregateSpec.AllTreeChildrenPinnedAdmissible t →
    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))

abbrev CompiledAggrClauses (sem : AggrSemT) (batchClaim : BatchClaimT)
    (sourceA : Generic.Source Fp) (entryA : String) (kA kV : Key)
    (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
    (LeafValid : ByteNode → Prop)
    (Acc : Log ByteAns → ByteNode → Prop)
    (Good : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode)
    (Valid : Log ByteAns → ByteNode → Prop) (ch : Log ByteAns → ByteNode → List ByteNode)
    (Tail : Prop) : Prop :=
  (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
    CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
  (∀ l n, Valid l n → IsAggrNode kA kV n →
    ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
      CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
      CompiledAggrTreeClause sem batchClaim a b w) ∧
  (∀ l n, Valid l n → IsVmNode kA kV n → LeafValid n) ∧
  (∀ l n, Acc l n → Good l n → ¬ IsVmNode kA kV n → ch l n = children l n) ∧
  (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
  Tail

abbrev HandwrittenAggrClauses (kA kV : Key)
    (rel : ByteNode → List ByteNode → Prop)
    (Acc : Log ByteAns → ByteNode → Prop)
    (Good : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode)
    (Valid : Log ByteAns → ByteNode → Prop) (ch : Log ByteAns → ByteNode → List ByteNode)
    (Tail : Prop) : Prop :=
  (∀ l n, Valid l n → ¬ IsVmNode kA kV n → rel n (ch l n)) ∧
  (∀ l n, Acc l n → Good l n → ¬ IsVmNode kA kV n → ch l n = children l n) ∧
  (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
  Tail

abbrev TwoKeyInnerPcdStep
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (R : RecSystem ByteAns ByteNode)
    (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ)
    (Clauses : (Log ByteAns → ByteNode → Prop) → (Log ByteAns → ByteNode → List ByteNode) → Prop → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
    (∀ k, (adv k).QueryBound Q) →
    ∀ root : (Digest × Digest) × A → ByteNode,
    Class A adv root →
    ∀ W : Bool → ℕ,
    LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
    ∀ d : ℕ,
    let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
    let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
    ∃ (Valid : Log ByteAns → ByteNode → Prop)
      (ch : Log ByteAns → ByteNode → List ByteNode),
      Clauses Valid ch
        (prob (fun r l => r.2 = true ∧ InnerFails ch (root r.1) d l)
          (experiment R.verifier (afterSetup
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv) root) [] ≤
          work / 2 ^ 123 + ∑ k : Fin d, κ k Q)

abbrev ThreeStageT124Step
    (Pf : Profile) (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    {vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (R : RecSystem ByteAns ByteNode)
    (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ)
    (Clauses : (Log ByteAns → ByteNode → Prop) → (Log ByteAns → ByteNode → List ByteNode) → Prop → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
    (fun _ cp => OuterStmt
      (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
  ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
    (∀ p, (adv p).QueryBound Q) →
    (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
    ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
      (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
    Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
    ∀ WI : Bool → ℕ,
    (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
    ∀ d : ℕ,
    let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
    let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
    let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let Q_in := NTO + Q + (NTO + NO)
    let W_in : Bool → ℕ := fun b =>
      NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
      WI b +
      (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
    let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
    ∃ (Valid : Log ByteAns → ByteNode → Prop)
      (ch : Log ByteAns → ByteNode → List ByteNode),
      Clauses Valid ch
        (ThreeStageJointTriple
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI (InnerFails ch · d ·)
          (2 ^ 124) workO workI d κ Q_in)

abbrev ThreeStageZkStep
    (Pf : Profile) (keyO : ZkKey) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    {vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
      (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (R : RecSystem ByteAns ByteNode)
    (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ)
    (Clauses : (Log ByteAns → ByteNode → Prop) → (Log ByteAns → ByteNode → List ByteNode) → Prop → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
    (fun _ cp => OuterStmt
      (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
  ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
    (∀ p, (adv p).QueryBound Q) →
    ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
      (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
    Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
    ∀ WI : Bool → ℕ,
    (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
    ∀ d : ℕ,
    let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
    let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
    let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
    let Q_in := NTO + Q + (NTO + NO)
    let W_in : Bool → ℕ := fun b =>
      NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
      WI b +
      (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
    let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
    ∃ (Valid : Log ByteAns → ByteNode → Prop)
      (ch : Log ByteAns → ByteNode → List ByteNode),
      Clauses Valid ch
        (ThreeStageJointTriple
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI (InnerFails ch · d ·)
          ((2 : ℝ) ^ (123.7 : ℝ)) workO workI d κ Q_in)

theorem threeStage_transparent124_step
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    {vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
    (hOuter : OuterTransparent124BoundFor Pf keyO sysO TO OuterStmt vO)
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    {R : RecSystem ByteAns ByteNode}
    {Class : AdversaryClass ByteAns (Digest × Digest) ByteNode} {κ : ℕ → ℕ → ℝ}
    {Clauses : (Log ByteAns → ByteNode → Prop) → (Log ByteAns → ByteNode → List ByteNode) → Prop → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : TwoKeyInnerPcdStep kA TA sysA kV sysV TV R Class κ Clauses InnerFails)
    (hMono : ∀ {Valid ch} {P Q : Prop}, (P → Q) → Clauses Valid ch P → Clauses Valid ch Q) :
    ThreeStageT124Step Pf keyO sysO TO OuterStmt hvO kA TA sysA kV sysV TV R Class κ Clauses
      InnerFails := by
  intro A adv Q WO hQ hWO outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
    (fun _ cp => OuterStmt
      (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
  obtain ⟨Valid, ch, hClauses⟩ :=
    hInner ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in
      (jointInnerAdv_queryBound specO hQ outerOut) rootI hCl W_in
      (jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI) d
  have hNS_QB := twoKeySetup_queryBound sysA TA sysV TV
  refine ⟨Valid, ch, hMono (fun hInnerProb => ?_) hClauses⟩
  exact threeStageJoint_bounds
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    specO adv outerOut R.verifier rootI (InnerFails ch · d ·)
    (outer124_add_aggr123_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1
    (hOuter ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (NS * 2 + WO)
      (jointOuterAdv_queryBound hNS_QB hQ)
      (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
      outerOut)
    hInnerProb

theorem threeStage_zk1237_step
    {Pf : Profile} {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    {vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
      (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
    (hOuter : OuterZk1237BoundFor Pf keyO sysO TO OuterStmt vO)
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    {R : RecSystem ByteAns ByteNode}
    {Class : AdversaryClass ByteAns (Digest × Digest) ByteNode} {κ : ℕ → ℕ → ℝ}
    {Clauses : (Log ByteAns → ByteNode → Prop) → (Log ByteAns → ByteNode → List ByteNode) → Prop → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : TwoKeyInnerPcdStep kA TA sysA kV sysV TV R Class κ Clauses InnerFails)
    (hMono : ∀ {Valid ch} {P Q : Prop}, (P → Q) → Clauses Valid ch P → Clauses Valid ch Q) :
    ThreeStageZkStep Pf keyO sysO TO OuterStmt hvO kA TA sysA kV sysV TV R Class κ Clauses
      InnerFails := by
  intro A adv Q hQ outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
    (fun _ cp => OuterStmt
      (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
  obtain ⟨Valid, ch, hClauses⟩ :=
    hInner ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in
      (jointInnerAdv_queryBound specO hQ outerOut) rootI hCl W_in
      (jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI) d
  have hNS_QB := twoKeySetup_queryBound sysA TA sysV TV
  refine ⟨Valid, ch, hMono (fun hInnerProb => ?_) hClauses⟩
  exact threeStageJoint_bounds
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    specO adv outerOut R.verifier rootI (InnerFails ch · d ·)
    (outer123_7_add_aggr123_le (Nat.cast_nonneg _))
    (hOuter ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut)
    hInnerProb

abbrev CompiledAggrWrap (sourceA : Generic.Source Fp) (entryA : String)
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (rowCap : Nat) (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idxV : Nat)
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvA : TwoKeyComputes kA sysA TA vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvV : TwoKeyComputes kV sysV TV vV)
    (Body : (Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop) →
      RecSystem ByteAns ByteNode → AdversaryClass ByteAns (Digest × Digest) ByteNode →
      (ℕ → ℕ → ℝ) → Prop) : Prop :=
  ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
    let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
      hvA hvV children calls
    ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
    (∀ k Q, 0 ≤ κ k Q) →
    ChildKnowledgeAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
      Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
    Body execChildren R Class κ

abbrev HandwrittenAggrWrap (progA : Aiur.Modules.Program Fp)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (rowCap : Nat) (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idxV : Nat)
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvA : TwoKeyComputes kA sysA TA vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvV : TwoKeyComputes kV sysV TV vV)
    (Body : (ByteNode → List ByteNode → Prop) →
      RecSystem ByteAns ByteNode → AdversaryClass ByteAns (Digest × Digest) ByteNode →
      (ℕ → ℕ → ℝ) → Prop) : Prop :=
  ∀ (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
    let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
      hvA hvV children calls
    ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
    ChildKnowledgeAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
      Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (AggrRel preparedA argsOf execChildren) κ →
    Body (AggrRel preparedA argsOf execChildren) R Class κ

theorem threeStage_transparent124_of_compiledAggrPcd
    {sem : AggrSemT} {batchClaim : BatchClaimT}
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    (hOuter : OuterTransparent124Bound Pf keyO sysO TO OuterStmt)
    {sourceA : Generic.Source Fp} {entryA : String}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {rowCap : Nat} {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idxV : Nat}
    {LeafValid : ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvA : TwoKeyComputes kA sysA TA vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvV : TwoKeyComputes kV sysV TV vV)
    (hpcd : CompiledAggrWrap sourceA entryA kA TA sysA rowCap kV sysV TV idxV hvA hvV
      fun execChildren R Class κ =>
        TwoKeyInnerPcdStep kA TA sysA kV sysV TV R Class κ
          (CompiledAggrClauses sem batchClaim sourceA entryA kA kV execChildren LeafValid (Accepts R.verifier) R.Good R.children)
          InnerFails) :
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool) (hvA : TwoKeyComputes kA sysA TA vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool) (hvV : TwoKeyComputes kV sysV TV vV),
      CompiledAggrWrap sourceA entryA kA TA sysA rowCap kV sysV TV idxV hvA hvV
        fun execChildren R Class κ =>
          ThreeStageT124Step Pf keyO sysO TO OuterStmt hvO kA TA sysA kV sysV TV R Class κ
            (CompiledAggrClauses sem batchClaim sourceA entryA kA kV execChildren LeafValid (Accepts R.verifier) R.Good R.children)
            InnerFails := by
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuter
  exact ⟨vO, hvO, vA, hvA, vV, hvV, fun execChildren children calls Class κ hκ0 hK =>
    threeStage_transparent124_step hvO hOuterBound
      (hpcd execChildren children calls Class κ hκ0 hK)
      (fun h ⟨a, b, c, d, e, t⟩ => ⟨a, b, c, d, e, h t⟩)⟩

theorem threeStage_zk1237_of_compiledAggrPcd
    {sem : AggrSemT} {batchClaim : BatchClaimT}
    {Pf : Profile} {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    (hOuter : OuterZk1237Bound Pf keyO sysO TO OuterStmt)
    {sourceA : Generic.Source Fp} {entryA : String}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {rowCap : Nat} {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idxV : Nat}
    {LeafValid : ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvA : TwoKeyComputes kA sysA TA vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvV : TwoKeyComputes kV sysV TV vV)
    (hpcd : CompiledAggrWrap sourceA entryA kA TA sysA rowCap kV sysV TV idxV hvA hvV
      fun execChildren R Class κ =>
        TwoKeyInnerPcdStep kA TA sysA kV sysV TV R Class κ
          (CompiledAggrClauses sem batchClaim sourceA entryA kA kV execChildren LeafValid (Accepts R.verifier) R.Good R.children)
          InnerFails) :
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool) (hvA : TwoKeyComputes kA sysA TA vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool) (hvV : TwoKeyComputes kV sysV TV vV),
      CompiledAggrWrap sourceA entryA kA TA sysA rowCap kV sysV TV idxV hvA hvV
        fun execChildren R Class κ =>
          ThreeStageZkStep Pf keyO sysO TO OuterStmt hvO kA TA sysA kV sysV TV R Class κ
            (CompiledAggrClauses sem batchClaim sourceA entryA kA kV execChildren LeafValid (Accepts R.verifier) R.Good R.children)
            InnerFails := by
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuter
  exact ⟨vO, hvO, vA, hvA, vV, hvV, fun execChildren children calls Class κ hκ0 hK =>
    threeStage_zk1237_step hvO hOuterBound
      (hpcd execChildren children calls Class κ hκ0 hK)
      (fun h ⟨a, b, c, d, e, t⟩ => ⟨a, b, c, d, e, h t⟩)⟩

theorem threeStage_transparent124_of_handwrittenPcd
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    (hOuter : OuterTransparent124Bound Pf keyO sysO TO OuterStmt)
    {progA : Aiur.Modules.Program Fp}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {rowCap : Nat} {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idxV : Nat}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvA : TwoKeyComputes kA sysA TA vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvV : TwoKeyComputes kV sysV TV vV)
    (hpcd : HandwrittenAggrWrap progA AggrRel kA TA sysA rowCap kV sysV TV idxV hvA hvV
      fun rel R Class κ =>
        TwoKeyInnerPcdStep kA TA sysA kV sysV TV R Class κ
          (HandwrittenAggrClauses kA kV rel (Accepts R.verifier) R.Good R.children) InnerFails) :
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool) (hvA : TwoKeyComputes kA sysA TA vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool) (hvV : TwoKeyComputes kV sysV TV vV),
      HandwrittenAggrWrap progA AggrRel kA TA sysA rowCap kV sysV TV idxV hvA hvV
        fun rel R Class κ =>
          ThreeStageT124Step Pf keyO sysO TO OuterStmt hvO kA TA sysA kV sysV TV R Class κ
            (HandwrittenAggrClauses kA kV rel (Accepts R.verifier) R.Good R.children) InnerFails := by
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuter
  exact ⟨vO, hvO, vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls Class κ hK =>
    threeStage_transparent124_step hvO hOuterBound
      (hpcd preparedA argsOf execChildren children calls Class κ hK)
      (fun h ⟨a, b, c, t⟩ => ⟨a, b, c, h t⟩)⟩

theorem threeStage_zk1237_of_handwrittenPcd
    {Pf : Profile} {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    (hOuter : OuterZk1237Bound Pf keyO sysO TO OuterStmt)
    {progA : Aiur.Modules.Program Fp}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {rowCap : Nat} {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idxV : Nat}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvA : TwoKeyComputes kA sysA TA vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool} (hvV : TwoKeyComputes kV sysV TV vV)
    (hpcd : HandwrittenAggrWrap progA AggrRel kA TA sysA rowCap kV sysV TV idxV hvA hvV
      fun rel R Class κ =>
        TwoKeyInnerPcdStep kA TA sysA kV sysV TV R Class κ
          (HandwrittenAggrClauses kA kV rel (Accepts R.verifier) R.Good R.children) InnerFails) :
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool) (hvA : TwoKeyComputes kA sysA TA vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool) (hvV : TwoKeyComputes kV sysV TV vV),
      HandwrittenAggrWrap progA AggrRel kA TA sysA rowCap kV sysV TV idxV hvA hvV
        fun rel R Class κ =>
          ThreeStageZkStep Pf keyO sysO TO OuterStmt hvO kA TA sysA kV sysV TV R Class κ
            (HandwrittenAggrClauses kA kV rel (Accepts R.verifier) R.Good R.children) InnerFails := by
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuter
  exact ⟨vO, hvO, vA, hvA, vV, hvV, fun preparedA argsOf execChildren children calls Class κ hK =>
    threeStage_zk1237_step hvO hOuterBound
      (hpcd preparedA argsOf execChildren children calls Class κ hK)
      (fun h ⟨a, b, c, t⟩ => ⟨a, b, c, h t⟩)⟩

theorem outer_aggrTree_canonical_of_ctx
    {sem : AggrSemT} {batchClaim : BatchClaimT}
    {a b : Digest8} {w : AggregatePure.AggrStepWitness}
    (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    (hbr : CompiledAggrTreeClause sem batchClaim a b w)
    (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray)
    (hroot : t.rootStep = w)
    (hsub : AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t)
    (hcov : AggregateSpec.AggrTreeCovered tbl t)
    (hadm : AggregateSpec.AllTreeChildrenPinnedAdmissible t) :
    AggregateSpec.Blake3CollisionWitness tbl ∨
      (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
       Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
         ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
       _root_.Aggr.AggrDerivation19 sem batchClaim
         ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
       _root_.Aggr.AggrNodeHolds sem
         ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) := by
  rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
  · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
      t hroot hsub hcov hadm)
  · exact Or.inl hCol

theorem outer_vmChildStatementWithCap_2_39_eq
    (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idxV : Nat) :
    VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV =
      VmChildStatement kA kV sysV TV idxV :=
  funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)


end Internal

/-! ## Shared Outer Failure Events & Pinned-VK Key-Check Bridge -/

section SharedOuterDefs

open Ix.Cert.Aggr
open Ix.DynamicLink
open _root_.Aggr

/-- **Combined `hCoh`-free `VSet.{u}` + `TopoShardOrdered` Sharded Gluing + `CompiledLeaf`
Depth-`d` Failure Event for 3-Stage Outer E2E (`OuterCompiledLeafShardedTopoFails`):**
simultaneously captures:
1. Full single-leaf and two-run `VSet.{u}` consistency + 3-way run-hashed `no-False`
   (`CompiledIxVMVSetFullConsumerFails`),
2. Direct `PartitionGlue.gluePartition_actually_hashed_byte_tied` gluing under structural
   `PartitionCoherence.TopoShardOrdered` (`ShardedPartitionGluedOutcome`).
(Disjunct (3) over unextracted `PcdAggrNonLeafCtx` was dropped in `CompiledIxVMAggrE2E` (`IX-5`),
while keeping positional parameters intact for downstream compatibility.) -/
def OuterCompiledLeafShardedTopoFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch n₀ d l


/-- **Combined Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered`
Depth-`d` Failure Event for 3-Stage Outer E2E (`OuterCatalogVSetFails`):**
simultaneously captures:
1. Full single-leaf and two-run `VSet.{u}` consistency + pure 3-way run-hashed `no-False`
   (`CompiledIxVMVSetFullConsumerFails`),
2. Direct `PartitionGlue.gluePartition_actually_hashed_byte_tied` gluing under structural
   `PartitionCoherence.TopoShardOrdered` (`ShardedPartitionGluedOutcome`) for EVERY member
   binding `b` in the tree.
(Disjunct (3) over unextracted `PcdAggrNonLeafCtx` was dropped in `CompiledIxVMAggrE2E` (`IX-5`),
while keeping positional parameters intact for downstream compatibility.) -/
def OuterCatalogVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry)
    (batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop)
    (ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l


/-- **Pinned-VK `--stark-zk` Key-Check Bridge (`outerZkPinnedVk_facts`):**
Given `outerAccepts true` + `outerZkKeyCheckPinnedVk` (the live path `BatchVerifier.checkOuter`
executes when verifying pinned `--stark-zk` `IXSTARK6` v3 proofs with `fixed.isEmpty`) together
with offline-certified `(hdecO, hsysO, hTO, hRootO)`, discharges ALL structural `ZkKey` checks,
`OuterZkSoundImportedBits (123.7)` on `vkBytesO`, AND CertiFRI's bundled
`Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true` (bridging `vkBytesO` to
`encodeZkKey keyO` via `decodeZkKey_encodeZkKey_of_fixedRoot`). -/
theorem outerZkPinnedVk_facts
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO]) :
    ∃ Pf pre,
      outerProfile true profile = some Pf ∧
      outerHidingPreset profile = some pre ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      keyO.check = true ∧
      keyO.key.wireOk = true ∧
      keyO.randomizerWidth < 65536 ∧
      keyO.minLogDegree < 65536 ∧
      Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true := by
  obtain ⟨Pf, pre, hP, hpre, hchkVk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hkO hdecO hsysO hTO hRootO
  obtain ⟨P', _, k', sys', hP', hdec', hsys', hwO, hrwO, hmlO, hckO, -⟩ :=
    outerZkKeyCheckPinnedVk_spec hkO
  rw [hP] at hP'; cases hP'
  rw [hdecO] at hdec'; cases hdec'
  rw [hsysO] at hsys'; cases hsys'
  obtain ⟨Pf2, hP2, hv, hbits⟩ :=
    outerVerify_zk_sound_pinnedVk_bits_123_7 hacc hkO hdecO hsysO hTO hRootO
  rw [hP] at hP2; cases hP2
  have hdecEnc : decodeZkKey (encodeZkKey keyO) = some keyO :=
    Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.decodeZkKey_encodeZkKey_of_fixedRoot hwO hrwO hmlO hckO hRootO
  have hchkEnc : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true := by
    unfold Profile.zkKeyChecksSingleImported ZkKeyChecks.keyOk at hchkVk ⊢
    rw [hdecO] at hchkVk
    rw [hdecEnc]
    exact hchkVk
  exact ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hchkEnc⟩


end SharedOuterDefs

/-! ## Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.prob_bind_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_bind_comm

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.prob_threeStageJoint_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_threeStageJoint_union_le

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerVerify_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_sound_bits_124

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerMirrorLenient_to_pureF_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerMirrorLenient_to_pureF_or_collision

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerMirrorLenient_to_pinnedWeak_of_fuel64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerMirrorLenient_to_pinnedWeak_of_fuel64

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerZkPinnedVk_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerZkPinnedVk_facts

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.recursionEntryMirrorF_to_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursionEntryMirrorF_to_lenient

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.knownClaims_of_lenientF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms knownClaims_of_lenientF

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerMirrorLenientFHolds_to_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerMirrorLenientFHolds_to_lenient

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerMirrorLenientF_to_pureF_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerMirrorLenientF_to_pureF_or_collision

end AxiomFences

end Refine.EndToEnd.CompiledIxVMOuterE2E
