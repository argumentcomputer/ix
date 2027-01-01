import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom
import IxCCAiur.Compression.Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
import Ix.Cert.Security.SecurityAudit
import Ix.Cert.MultiStark.OuterZkSound
import CryptixProofs.CertiFRI.P3.GoldilocksExt3QromCompact
import CryptixProofs.CertiFRI.Exec.Stark.SingleMultiBase
import CryptixProofs.CertiFRI.Exec.Stark.FixedFamilyZkBase
import CryptixProofs.CertiFRI.Exec.Stark.PlainBaseZk

/-!
# Shared QRO Helpers, Deterministic Semantic Lifts, & Composition Infrastructure
(`Refine.EndToEnd.CompiledIxVMShippedOuterQrom.CompositionInfra`)

Submodule 1 of `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`:
- `SharedHelpers`: `systemWithMaxLogDegree`, `outerCompact64Cap`, runtime-capped sponge verifiers
  (`verifyCompactSingleSpongeAcceptsWithCap`, `verifyCompactZkSpongeAcceptsWithCap`), and shared
  pre-adversary keygen computations (`sharedFixedRootZkH`, `sharedZkKeygenComp`,
  `sharedPlainKeygenComp`);
- `ShippedOuterQromLifts`: deterministic QRO semantic lifts (`QromAcceptedOuterCompactShared*`,
  `QromAcceptedOuterZkCompactShared*`, `outerCompactAccept_facts_sponge`,
  `outerZkCompactAccept_facts_sponge`, and `shippedOuter{Compact,ZkCompact}_*_to_compressWrapMirrorLenient_of_qrom`);
- `CompositionInfra`: shared QRO probability union-bound lemmas, key/system decoding helpers,
  `DriverIxVMSetupShipped`, `FrontendSetupShipped`, single-hop dominating domains, and joint
  2-circuit / 3-circuit keygen combinators.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMShippedOuterQrom

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.Sponge Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.PcsRbr
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.P3.KeyChecked
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Security
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd
open IxCCAiur.IxVM.CompiledDriverBridge
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   VerifiedFrontendProgramBoundedArgsWithCap verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow
   frontendIxVMComposedConclusion_of_conclusions)
open Refine.EndToEnd.CompiledIxVMQrom
open Refine.EndToEnd.CompiledIxVMOuterQrom
open Refine.EndToEnd.CompiledIxVMFullQrom
open Refine.EndToEnd.CompressWrapMultiHopE2E hiding ShippedOuterProgram
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E

/-! ## Section 1: Dominating-Domain Multi-Keygen `FieldBase` QRO Engines for Shipped
Transparent `OuterCompact` and Hiding `--stark-zk` `OuterZkCompact` -/

section SharedHelpers

/-- System view with active-trace log-degree ceiling tightened to `cap`, preserving `circuits`,
`preprocessedCommit`, `preprocessedIndices`, and `fri` identically. Used by the non-vacuous `64.0b`
runtime-capped outer QROM theorems so real decoded wire keys (`sys.maxLogDegree = 27` transparent,
`26` hiding) satisfy the 133-bit Johnson bounds without contradicting `Key.toSystem` /
`ZkKey.toSystem`. -/
def systemWithMaxLogDegree {F D : Type} (sys : System F D) (cap : ℕ) : System F D :=
  { sys with maxLogDegree := cap }

theorem withFixedCommit_systemWithMaxLogDegree {F D : Type} (sys : System F D)
    (cap : ℕ) (d : D) :
    (systemWithMaxLogDegree sys cap).withFixedCommit d =
      systemWithMaxLogDegree (sys.withFixedCommit d) cap := rfl

theorem firstMessage_systemWithMaxLogDegree {F EF D InputProof CommitProof : Type}
    [FieldOps F] (sys : System F D) (cap : ℕ)
    (proof : Proof F EF D InputProof CommitProof) (claims : Array (Array F)) :
    firstMessage (systemWithMaxLogDegree sys cap) proof claims =
      firstMessage sys proof claims := rfl

theorem nextMsgTensorMulti_systemWithMaxLogDegree {F EF D K : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
    [Inhabited D] {fslots slots width : ℕ}
    (M : StarkModel F EF K) (sys : System F D) (cap : ℕ)
    (proof : Proof F EF D (Array (List D)) (Array (List D)))
    (m0 mid : RawMsg F EF D) :
    nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M (systemWithMaxLogDegree sys cap) proof m0 mid =
    nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys proof m0 mid := rfl

private theorem checkAfterChallengesTensorMultiArity_systemWithMaxLogDegree
    {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D]
    (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D) (chal : Challenger σ F EF D)
    (sys : System F D) (cap : ℕ)
    (proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof)
    (s : σ) (β γ acc : EF) :
    checkAfterChallengesTensorMultiArity inputMmcs friMmcs chal
      (systemWithMaxLogDegree sys cap) proof s β γ acc =
    checkAfterChallengesTensorMultiArity inputMmcs friMmcs chal sys proof s β γ acc := rfl

theorem oneShardStatementHoldsFieldFixedBaseZk_systemWithMaxLogDegree
    {sys : System Goldilocks Digest} {cap : ℕ} {T : FixedTrace Goldilocks}
    {pre : BatchPreamble Goldilocks Digest} :
    OneShardStatementHoldsFieldFixedBaseZk starkModel (systemWithMaxLogDegree sys cap) T pre ↔
      OneShardStatementHoldsFieldFixedBaseZk starkModel sys T pre :=
  Iff.rfl

/-- Canonical per-preset `64.0b` active trace log-degree cap for shipped outer compact presets:
- transparent (`zk = false`): `compact400KBBalanced → 22`, `compact400KBFast → 24`,
  `ultraCompact400KBZk → 19`;
- hiding (`zk = true`): `compact400KBBalanced → 21`, `compact400KBFast → 23`,
  `ultraCompact400KBZk → 18`. -/
def outerCompact64Cap (zk : Bool) (fri : FriParams) : ℕ :=
  if fri == FriParams.compact400KBBalanced then (if zk then 21 else 22)
  else if fri == FriParams.compact400KBFast then (if zk then 23 else 24)
  else if fri == FriParams.ultraCompact400KBZk then (if zk then 18 else 19)
  else 0

theorem outerCompact64Cap_balanced (zk : Bool) :
    outerCompact64Cap zk FriParams.compact400KBBalanced = if zk then 21 else 22 := by
  cases zk <;> decide

theorem outerCompact64Cap_fast (zk : Bool) :
    outerCompact64Cap zk FriParams.compact400KBFast = if zk then 23 else 24 := by
  cases zk <;> decide

theorem outerCompact64Cap_ultraZk (zk : Bool) :
    outerCompact64Cap zk FriParams.ultraCompact400KBZk = if zk then 18 else 19 := by
  cases zk <;> decide

/-- Runtime-capped transparent 1-shard outer compact sponge verifier: enforces that every active
circuit's `log_degree` in the decoded compact proof is `≤ cap` AND
`verifyCompactSingleSpongeAccepts` accepts. -/
noncomputable def verifyCompactSingleSpongeAcceptsWithCap {fslots slots width : ℕ}
    (cap : ℕ) (P : Profile) (s₀ : Digest)
    (f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  match decodeKey vkBytes with
  | none => false
  | some k =>
    match decodeCompactV6 k.compactShape compactBytes with
    | none => false
    | some p =>
      p.logDegrees.all (fun d => decide (d ≤ cap)) &&
        verifyCompactSingleSpongeAccepts P s₀ f vkBytes claimsBytes compactBytes

/-- Runtime-capped hiding (`--stark-zk`) 1-shard outer compact sponge verifier: enforces that every
active circuit's `log_degree` in the decoded compact proof is `≤ cap` AND
`verifyCompactZkSpongeAccepts` accepts. -/
noncomputable def verifyCompactZkSpongeAcceptsWithCap {fslots slots width : ℕ}
    (cap : ℕ) (P : Profile) (s₀ : Digest)
    (f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q)
    (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  match decodeZkKey vkBytes with
  | none => false
  | some k =>
    match decodeCompactV6Zk k.compactShape compactBytes with
    | none => false
    | some p =>
      p.logDegrees.all (fun d => decide (d ≤ cap)) &&
        verifyCompactZkSpongeAccepts P s₀ f vkBytes claimsBytes compactBytes

theorem verifyCompactSingleSpongeAcceptsWithCap_spec {fslots slots width : ℕ}
    {cap : ℕ} {P : Profile} {s₀ : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {vkBytes claimsBytes compactBytes : ByteArray} {k : Key}
    (hdec : decodeKey vkBytes = some k)
    (hacc : verifyCompactSingleSpongeAcceptsWithCap cap P s₀ f vkBytes claimsBytes compactBytes = true) :
    verifyCompactSingleSpongeAccepts P s₀ f vkBytes claimsBytes compactBytes = true ∧
      ∀ d ∈ (compactSingleOf k.compactShape claimsBytes compactBytes).proof.logDegrees, d ≤ cap := by
  unfold verifyCompactSingleSpongeAcceptsWithCap at hacc
  rw [hdec] at hacc
  cases hp : decodeCompactV6 k.compactShape compactBytes with
  | none => simp [hp] at hacc
  | some p =>
    simp only [hp, Bool.and_eq_true] at hacc
    refine ⟨hacc.2, ?_⟩
    unfold compactSingleOf
    rw [hp]
    cases Cryptix.CertiFRI.P3.Wire.decodeClaims claimsBytes with
    | none =>
      intro d hd
      exact absurd hd (Array.not_mem_empty d)
    | some claims =>
      intro d hd
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hd
      exact of_decide_eq_true (Array.all_eq_true.mp hacc.1 i hi)

theorem verifyCompactZkSpongeAcceptsWithCap_spec {fslots slots width : ℕ}
    {cap : ℕ} {P : Profile} {s₀ : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {vkBytes claimsBytes compactBytes : ByteArray} {k : ZkKey}
    (hdec : decodeZkKey vkBytes = some k)
    (hacc : verifyCompactZkSpongeAcceptsWithCap cap P s₀ f vkBytes claimsBytes compactBytes = true) :
    verifyCompactZkSpongeAccepts P s₀ f vkBytes claimsBytes compactBytes = true ∧
      ∀ d ∈ (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
        k.compactShape claimsBytes compactBytes).proof.logDegrees, d ≤ cap := by
  unfold verifyCompactZkSpongeAcceptsWithCap at hacc
  rw [hdec] at hacc
  cases hp : decodeCompactV6Zk k.compactShape compactBytes with
  | none => simp [hp] at hacc
  | some p =>
    simp only [hp, Bool.and_eq_true] at hacc
    refine ⟨hacc.2, ?_⟩
    unfold Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
    rw [hp]
    cases Cryptix.CertiFRI.P3.Wire.decodeClaims claimsBytes with
    | none =>
      intro d hd
      exact absurd hd (Array.not_mem_empty d)
    | some claims =>
      intro d hd
      by_cases hz : zkSingleWireOk p = true
      · simp only [hz, ↓reduceIte] at hd
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hd
        exact of_decide_eq_true (Array.all_eq_true.mp hacc.1 i hi)
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hd
        exact absurd hd (Array.not_mem_empty d)

private theorem logDegrees_getD_le_of_mem {logDegrees : Array ℕ} {cap : ℕ}
    (h : ∀ d ∈ logDegrees, d ≤ cap) (pos : ℕ) :
    logDegrees.getD pos 0 ≤ cap := by
  by_cases hpos : pos < logDegrees.size
  · have hget : logDegrees.getD pos 0 = logDegrees[pos] := by simp [Array.getD, hpos]
    rw [hget]
    exact h _ (Array.getElem_mem hpos)
  · have hget : logDegrees.getD pos 0 = 0 := by simp [Array.getD, hpos]
    rw [hget]
    exact Nat.zero_le cap

theorem shapeOkWeak_withMaxLogDegree_of_shapeOk {F EF D InputProof CommitProof : Type}
    [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    {sys : System F D} {cap : ℕ}
    {proof : Proof F EF D InputProof CommitProof}
    (hshape : Stark.shapeOk sys proof = true)
    (hdeg : ∀ d ∈ proof.logDegrees, d ≤ cap) :
    Stark.shapeOkWith (fun _ => 0) (systemWithMaxLogDegree sys cap) proof = true := by
  unfold Stark.shapeOk at hshape
  unfold Stark.shapeOkWith systemWithMaxLogDegree
  simp only [Bool.and_eq_true, List.all_eq_true] at hshape ⊢
  refine ⟨hshape.1, fun p hp => ?_⟩
  have hp' := hshape.2 p hp
  have hle : proof.logDegrees.getD p.2 0 ≤ cap := logDegrees_getD_le_of_mem hdeg p.2
  simp only [decide_eq_true_eq] at hp' ⊢
  exact ⟨⟨⟨⟨⟨⟨hle, by omega⟩, hp'.1.1.1.1.2⟩, hp'.1.1.1.2⟩, hp'.1.1.2⟩, hp'.1.2⟩, hp'.2⟩

private theorem shapeOkZk_withMaxLogDegree_of_shapeOkZk {InputProof CommitProof : Type}
    {hp : HidingParams} {sys : System Goldilocks Digest} {cap : ℕ}
    {proof : Proof Goldilocks GoldilocksExt3 Digest InputProof CommitProof}
    (hshape : Stark.shapeOkZk hp sys proof = true)
    (hdeg : ∀ d ∈ proof.logDegrees, d ≤ cap) :
    Stark.shapeOkZk hp (systemWithMaxLogDegree sys cap) proof = true := by
  unfold Stark.shapeOkZk at hshape ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hshape ⊢
  refine ⟨⟨⟨hshape.1.1.1, fun p hp' => ?_⟩, hshape.1.2⟩, hshape.2⟩
  have h1 := hshape.1.1.2 p hp'
  have hle : proof.logDegrees.getD p.2 0 ≤ cap := logDegrees_getD_le_of_mem hdeg p.2
  dsimp only [systemWithMaxLogDegree] at h1 ⊢
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨hmin, -⟩, hzq⟩, hqdom⟩, hprep⟩, hs1⟩, hs2⟩, hpr⟩, hqo⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hmin, decide_eq_true hle⟩, hzq⟩, hqdom⟩, hprep⟩, hs1⟩, hs2⟩, hpr⟩, hqo⟩

theorem verifyTensorMultiArityPrunedSpongeAcceptsZk_withMaxLogDegree
    {fslots slots width sw : ℕ} {S : Type}
    {s₀ : Digest} {sys : System Goldilocks Digest} {cap : ℕ}
    {prm : HidingParams} {ι : S → Vector Fp3Model sw}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {a : SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest S}
    (hacc : verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel sys prm ι f a = true)
    (hdeg : ∀ d ∈ a.proof.logDegrees, d ≤ cap) :
    verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel
      (systemWithMaxLogDegree sys cap) prm ι f a = true := by
  simp only [verifyTensorMultiArityPrunedSpongeAcceptsZk, verifyTensorMultiArityPrunedAcceptsZk,
    Stark.verifyTensorMultiArityZk, Bool.and_eq_true] at hacc ⊢
  exact ⟨⟨shapeOkZk_withMaxLogDegree_of_shapeOkZk hacc.1.1 hdeg, hacc.1.2⟩, hacc.2⟩

theorem oneShardStatementHoldsFieldBase_of_withMaxLogDegree_le
    {sys : System Goldilocks Digest} {cap : ℕ} (hcapLe : cap ≤ sys.maxLogDegree)
    {T : FixedTrace Goldilocks} {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    (h : OneShardStatementHoldsFieldBase starkModel (systemWithMaxLogDegree sys cap) T B pre) :
    OneShardStatementHoldsFieldBase starkModel sys T B pre := by
  obtain ⟨w, ⟨hdeg, hfix, hcons, hlift, hbal⟩, hbase⟩ := h
  refine ⟨w, ⟨hdeg, hfix, hcons, fun hunit => ?_, hbal⟩, hbase⟩
  have hrowLe : (oneShardBounds (systemWithMaxLogDegree sys cap) B).lookupRows ≤
      (oneShardBounds sys B).lookupRows := by
    unfold oneShardBounds systemWithMaxLogDegree
    exact List.sum_le_sum fun c _ =>
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hcapLe)
  have hbw : balanceWeight (oneShardBounds (systemWithMaxLogDegree sys cap) B)
      (systemWithMaxLogDegree sys cap) ≤
      balanceWeight (oneShardBounds sys B) sys := by
    unfold balanceWeight
    exact Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hrowLe) _) _
  exact (hlift hunit).mono hbw

/-- Pre-adversary honest classical hiding fixed-trace commitment root under `sharedSpongeOracle`:
the Merkle root of `fixedTreeZk starkModel sys T σ` hashed with `sharedSpongeOracle ... H`. -/
noncomputable def sharedFixedRootZkH {fslots slots width sw : ℕ}
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (σ : ℕ → ℕ → Vector Fp3Model sw) (stepMax chunkMax rowMax : ℕ)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    Digest :=
  Merkle.root (funHasher spongeIface (sharedSpongeOracle stepMax chunkMax rowMax H))
    (fixedTreeZk starkModel sys T σ)

/-- Classical pre-adversary hiding keygen `OracleComp` computing `sharedFixedRootZkH` under the
shared finite ideal-sponge + Merkle oracle. -/
noncomputable def sharedZkKeygenComp {fslots slots width sw : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (σ : ℕ → ℕ → Vector Fp3Model sw) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) Digest :=
  (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax).compileComp
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
    (merkleRootComp spongeIface (fixedTreeZk starkModel sys T σ))

theorem queryBound_sharedZkKeygenComp {fslots slots width sw : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (σ : ℕ → ℕ → Vector Fp3Model sw) :
    (sharedZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys T σ).QueryBound (fixedRootQueriesZk starkModel sys T) :=
  queryBound_compileComp _ _
    (queryBound_merkleRootComp_fixedZk starkModel sys T spongeIface
      (fixedTreeZk starkModel sys T σ) (maxLogHeight_fixedTreeZk starkModel sys T σ))

theorem run_sharedZkKeygenComp {fslots slots width sw : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (σ : ℕ → ℕ → Vector Fp3Model sw)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (sharedZkKeygenComp stepMax chunkMax rowMax sys T σ).run H =
      sharedFixedRootZkH sys T σ stepMax chunkMax rowMax H := by
  dsimp only [sharedZkKeygenComp, sharedFixedRootZkH]
  rw [run_compileComp_eq, run_merkleRootComp_eq]

/-- Classical pre-adversary transparent keygen `OracleComp` computing `sharedFixedRootH` under
the shared finite ideal-sponge + Merkle oracle. -/
noncomputable def sharedPlainKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) Digest :=
  (concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax).compileComp
    (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model stepMax chunkMax rowMax)
    (merkleRootComp spongeIface (fixedMats starkModel sys T))

theorem queryBound_sharedPlainKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    (sharedPlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys T).QueryBound (fixedRootQueries starkModel sys T) :=
  queryBound_compileComp _ _ (queryBound_merkleRootComp spongeIface _)

theorem run_sharedPlainKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (sharedPlainKeygenComp stepMax chunkMax rowMax sys T).run H =
      sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H := by
  dsimp only [sharedPlainKeygenComp, sharedFixedRootH]
  rw [run_compileComp_eq, run_merkleRootComp_eq, ← root_inputHasher_fixedMatsF]

private theorem inSpongeQueryBound_mono_shipped {s₁ s₂ c₁ c₂ r₁ r₂ : ℕ}
    (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) (hr : r₁ ≤ r₂)
    {q : _} :
    InSpongeQueryBound (F := Goldilocks) (EF := GoldilocksExt3) (D_dig := Digest) (K := Fp3Model)
      s₁ c₁ r₁ q →
    InSpongeQueryBound (F := Goldilocks) (EF := GoldilocksExt3) (D_dig := Digest) (K := Fp3Model)
      s₂ c₂ r₂ q := by
  cases q with
  | chal i prev m =>
    intro ⟨hi, hlen⟩
    exact ⟨Nat.lt_of_lt_of_le hi hs, hlen.trans hc⟩
  | other hq =>
    cases hq with
    | rows xs => intro hsz; exact hsz.trans hr
    | node _ _ => intro _; trivial

theorem compInDomain_concreteEncQuery_mono_shipped {fslots slots width : ℕ}
    {s₁ s₂ c₁ c₂ r₁ r₂ : ℕ} (hs : s₁ ≤ s₂) (hc : c₁ ≤ c₂) (hr : r₁ ≤ r₂)
    {α : Type*}
    {c : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) α}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q} :
    CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model s₁ c₁ r₁) c f →
    CompInDomain (concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model s₂ c₂ r₂) c f := by
  induction c with
  | pure _ => intro _; trivial
  | queryBind q k ih =>
    intro ⟨hq, hk⟩
    refine ⟨?_, ih (f q) hk⟩
    unfold concreteEncQuery at hq ⊢
    split_ifs at hq with h1
    · have h2 := inSpongeQueryBound_mono_shipped hs hc hr h1
      simp [h2]
    · simp at hq

theorem fullCap_qrom_bound_61_5_shared_aux {Q Nv NT NT_aux : ℕ} {cardY : ℝ}
    (hQ : (Q + Nv + 2 * NT + NT_aux) ^ 2 ≤ 2 ^ 123) (hY : (2 : ℝ) ^ 256 ≤ cardY) :
    24 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
      96 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
      2 * ((Nv + NT : ℕ) : ℝ) / cardY ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  have hQ' : ((Q + NT_aux) + Nv + 2 * NT) ^ 2 ≤ 2 ^ 123 := by
    have : (Q + NT_aux) + Nv + 2 * NT = Q + Nv + 2 * NT + NT_aux := by omega
    rw [this]; exact hQ
  have harith := fullCap_qrom_bound_61_5_fixed (Q := Q + NT_aux) (Nv := Nv) (NT := NT) hQ' hY
  have hnat : Q + Nv + 2 * NT + NT_aux = (Q + NT_aux) + Nv + 2 * NT := by omega
  rw [hnat]
  calc 24 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
        96 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / cardY
      ≤ (7 / 8 : ℝ) * (((((Q + NT_aux : ℕ) : ℝ) + (Nv : ℝ) + 2 * (NT : ℝ)) ^ 2) / (2 : ℝ) ^ 123) :=
        harith
    _ = (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
        push_cast; ring

theorem qrom64_bound_7_8_shared_aux {εmax : ℝ} {Q Nv NT NT_aux : ℕ} {cardY : ℝ}
    (hε : εmax ≤ (3 / 4 : ℝ) / 2 ^ 133)
    (hQ : Q + Nv + 2 * NT + NT_aux ≤ 2 ^ 64) (hY : (2 : ℝ) ^ 256 ≤ cardY) :
    32 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 2 * εmax +
      96 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
      2 * ((Nv + NT : ℕ) : ℝ) / cardY ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  have hQ' : (Q + NT_aux) + Nv + 2 * NT ≤ 2 ^ 64 := by omega
  have harith := qrom64_bound_7_8_fixed (Q := Q + NT_aux) (Nv := Nv) (NT := NT) hε hQ' hY
  have hnat : Q + Nv + 2 * NT + NT_aux = (Q + NT_aux) + Nv + 2 * NT := by omega
  rw [hnat]
  calc 32 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 2 * εmax +
        96 * (((Q + NT_aux) + Nv + 2 * NT : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / cardY
      ≤ (7 / 8 : ℝ) * (((((Q + NT_aux : ℕ) : ℝ) + (Nv : ℝ) + 2 * (NT : ℝ)) / 2 ^ 64) ^ 2) :=
        harith
    _ = (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
        push_cast; ring

private theorem outerPreset_cases {profile : String} {pre : Preset}
    (hpre : outerPreset profile = some pre) :
    pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk ∨
      pre = .balancedLb5 ∨ pre = .fastLb5 ∨ pre = .ultraZkLb5 := by
  unfold outerPreset at hpre
  split at hpre <;> cases hpre <;> simp

end SharedHelpers


theorem shardPairs_heights_of_singleAccepts_shipped {fslots slots width : ℕ}
    {s₀ : Digest} {sys : System Goldilocks Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {a : SAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hacc : verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel sys f a = true) :
    ∀ q ∈ shardPairs a.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  simp only [verifyTensorMultiArityPrunedSpongeAccepts, verifyTensorMultiArityPrunedAccepts,
    Stark.verifyTensorMultiArity, Bool.and_eq_true] at hacc
  have hshape : Stark.shapeOk sys a.proof = true := hacc.1.1
  have hh := heights_of_shapeOk hshape
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl
  intro q hq
  simp only [shardPairs, SAttemptPruned.preamble, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨⟨hdr, idx⟩, hmem, p, hp, rfl⟩ := hq
  have hhdr : hdr = ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩ := by
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton, Prod.mk.injEq] at hmem
    exact hmem.1
  subst hhdr
  exact hh p hp


/-! ## Section 2: Deterministic QRO Semantic Lifts for Shipped Transparent `OuterCompact`
and Hiding `--stark-zk` `OuterZkCompact` (`CompressWrap::verify_root` & `FixedHop::verify_root`) -/

section ShippedOuterQromLifts

/-- Shared-QRO transparent 1-shard outer compact acceptance predicate matching
`Profile.verifyCompactSingleBytes` byte-for-byte with keyed BLAKE3 replaced by
`sharedSpongeOracle stepMax chunkMax rowMax H`. -/
def QromAcceptedOuterCompactShared {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) (P : Profile) (k : Key)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pubBytes pfBytes : ByteArray) : Prop :=
  verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
    (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) pubBytes pfBytes = true

/-- Canonical decoded preamble of a transparent 1-shard outer compact proof, independent of the
digest `d` inside `keyWith k d`. -/
def outerCompactPreamble (k : Key) (pubBytes pfBytes : ByteArray) :
    BatchPreamble Goldilocks Digest :=
  (compactSingleOf (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
    pubBytes pfBytes).preamble

/-- Shared-QRO hiding (`--stark-zk`) 1-shard outer compact acceptance predicate matching
`Profile.verifyCompactZkBytes` byte-for-byte with keyed BLAKE3 replaced by
`sharedSpongeOracle stepMax chunkMax rowMax H`. -/
def QromAcceptedOuterZkCompactShared {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) (P : Profile) (k : ZkKey)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pubBytes pfBytes : ByteArray) : Prop :=
  verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
    (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) pubBytes pfBytes = true

/-- Canonical decoded preamble of a hiding (`--stark-zk`) 1-shard outer compact proof, independent
of the digest `d` inside `zkKeyWith k d`. -/
def outerZkCompactPreamble (k : ZkKey) (pubBytes pfBytes : ByteArray) :
    BatchPreamble Goldilocks Digest :=
  (Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes).preamble

/-- Runtime-capped `64.0b` shared-QRO transparent 1-shard outer compact acceptance predicate:
enforces the per-preset active trace log-degree cap `outerCompact64Cap false sys.fri`
(`balanced ≤ 22`, `fast ≤ 24`, `ultraZk ≤ 19`) AND `verifyCompactSingleSpongeAccepts`. -/
def QromAcceptedOuterCompactShared64 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) (P : Profile)
    (k : Key) (sys : System Goldilocks Digest)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pubBytes pfBytes : ByteArray) : Prop :=
  verifyCompactSingleSpongeAcceptsWithCap (outerCompact64Cap false sys.fri) P s₀
    (sharedSpongeOracle stepMax chunkMax rowMax H)
    (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) pubBytes pfBytes = true

theorem QromAcceptedOuterCompactShared64.to_uncapped {fslots slots width : ℕ}
    {stepMax chunkMax rowMax : ℕ} {s₀ : Digest} {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {d : Digest} {pubBytes pfBytes : ByteArray}
    (hdec : decodeKey (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
    (h : QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ P k sys H d pubBytes pfBytes) :
    QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ P k H d pubBytes pfBytes :=
  (verifyCompactSingleSpongeAcceptsWithCap_spec hdec h).1

/-- Runtime-capped `64.0b` shared-QRO hiding (`--stark-zk`) 1-shard outer compact acceptance
predicate: enforces the per-preset active trace log-degree cap `outerCompact64Cap true sys.fri`
(`balanced ≤ 21`, `fast ≤ 23`, `ultra ≤ 18`) AND `verifyCompactZkSpongeAccepts`. -/
def QromAcceptedOuterZkCompactShared64 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) (P : Profile)
    (k : ZkKey) (sys : System Goldilocks Digest)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pubBytes pfBytes : ByteArray) : Prop :=
  verifyCompactZkSpongeAcceptsWithCap (outerCompact64Cap true sys.fri) P s₀
    (sharedSpongeOracle stepMax chunkMax rowMax H)
    (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) pubBytes pfBytes = true

theorem QromAcceptedOuterZkCompactShared64.to_uncapped {fslots slots width : ℕ}
    {stepMax chunkMax rowMax : ℕ} {s₀ : Digest} {P : Profile}
    {k : ZkKey} {sys : System Goldilocks Digest}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {d : Digest} {pubBytes pfBytes : ByteArray}
    (hdec : decodeZkKey (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) =
      some (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
    (h : QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ P k sys H d pubBytes pfBytes) :
    QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ P k H d pubBytes pfBytes :=
  (verifyCompactZkSpongeAcceptsWithCap_spec hdec h).1

/-- **Transparent QRO acceptance structural facts (`outerCompactAccept_facts_sponge`):**
extracts single-shard header, empty messages, `hdr.active.size = sys.circuits.size`, fixed-trace
heights, `logDegrees ≤ sys.maxLogDegree`, AND `P.rejectInactivePreprocessed = true →
Admissible.fixedActiveOk sys pre = true` directly from `verifyCompactSingleSpongeAccepts`. -/
theorem outerCompactAccept_facts_sponge {fslots slots width : ℕ}
    {P : Profile} {s₀ : Digest} {k : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hdec : decodeKey (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
    (hks : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d))
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hacc : verifyCompactSingleSpongeAccepts P s₀ f
      (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) pubBytes pfBytes = true) :
    let pre := outerCompactPreamble k pubBytes pfBytes
    ∃ hdr : ShardHeader Goldilocks Digest, pre.headers = #[hdr] ∧
      pre.messages = #[] ∧ hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs pre,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) ∧
      (P.rejectInactivePreprocessed = true → Admissible.fixedActiveOk sys pre = true) := by
  intro pre
  unfold verifyCompactSingleSpongeAccepts at hacc
  cases hzk : P.zk <;> cases hpin : P.stage1Pinning <;>
    simp only [hzk, hpin, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at hacc
  rw [hdec] at hacc; dsimp only at hacc
  rw [hks] at hacc; dsimp only at hacc
  by_cases hfri : (sys.withFixedCommit d).fri = P.fri
  · simp only [hfri, ne_eq, not_true_eq_false, ↓reduceIte] at hacc
    have hsh : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).compactShape =
        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape := compactShape_keyWith k d
    rw [hsh] at hacc
    cases hc : Cryptix.CertiFRI.P3.Wire.decodeClaims pubBytes with
    | none => simp [hc] at hacc
    | some claims =>
      cases hp : decodeCompactV6 (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
          pfBytes with
      | none => simp [hc, hp] at hacc
      | some p =>
        simp only [hc, hp, Bool.and_eq_true] at hacc
        obtain ⟨⟨hpreChk, hver⟩, _⟩ := hacc
        have hcomp : compactSingleOf
            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).compactShape pubBytes pfBytes =
            ⟨claims, p⟩ := by
          simp [compactSingleOf, hc, hp]
        have hpreEq : pre = (SAttemptPruned.mk claims p).preamble := by
          dsimp only [pre, outerCompactPreamble]; rw [hcomp]
        have hcov := Cryptix.CertiFRI.P3.ByteFaithful.singleCovered_of_preambleChecks (a := ⟨claims, p⟩) hpreChk
        have hshape : Stark.shapeOk (sys.withFixedCommit d) p = true := by
          simp only [verifyTensorMultiArityPrunedSpongeAccepts,
            verifyTensorMultiArityPrunedAccepts, Stark.verifyTensorMultiArity,
            Bool.and_eq_true] at hver
          exact hver.1.1
        have hhdrOk := headerOk_of_shapeOkS (sys.withFixedCommit d) P.bounds.toBounds hshape
          hcov.claims hcov.claim_len
        have hheights : ∀ q ∈ shardPairs (SAttemptPruned.mk claims p).preamble,
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
              2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
                (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
          simpa [System.withFixedCommit] using shardPairs_heights_of_singleAccepts_shipped hver
        refine ⟨⟨p.active, p.stage1Commit, p.logDegrees, claims⟩, ?_, ?_, hhdrOk.active,
          ?_, ?_, fun hrej => ?_⟩
        · rw [hpreEq]; rfl
        · rw [hpreEq]; rfl
        · rw [hpreEq]; exact hheights
        · rw [hpreEq]
          intro q hq
          have hmem := (header_mem_of_mem_shardPairs hq).1
          have hqEq : q.2.1 = ⟨p.active, p.stage1Commit, p.logDegrees, claims⟩ := by
            simpa [SAttemptPruned.preamble] using hmem
          rw [hqEq]
          exact hhdrOk.logDegree_le q.2.2.2
        · have hfa := (Profile.preambleChecks_spec hpreChk).2.1 hrej
          rw [hpreEq]
          simpa [Admissible.fixedActiveOk, Admissible.hasFixed, System.withFixedCommit,
            oneShardBatch, SAttemptPruned.preamble] using hfa
  · simp only [hfri, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] at hacc

/-- **Hiding (`--stark-zk`) QRO acceptance structural facts (`outerZkCompactAccept_facts_sponge`):**
extracts single-shard header, empty messages, `hdr.active.size = sys.circuits.size`, fixed-trace
heights, `logDegrees ≤ sys.maxLogDegree`, AND `P.rejectInactivePreprocessed = true →
Admissible.fixedActiveOk sys pre = true` directly from `verifyCompactZkSpongeAccepts`. -/
theorem outerZkCompactAccept_facts_sponge {fslots slots width : ℕ}
    {P : Profile} {s₀ : Digest} {k : ZkKey} {sys : System Goldilocks Digest} {d : Digest}
    (hdec : decodeZkKey (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) =
      some (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
    (hks : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d))
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hacc : verifyCompactZkSpongeAccepts P s₀ f
      (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) pubBytes pfBytes = true) :
    let pre := outerZkCompactPreamble k pubBytes pfBytes
    ∃ hdr : ShardHeader Goldilocks Digest, pre.headers = #[hdr] ∧
      pre.messages = #[] ∧ hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs pre,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) ∧
      (P.rejectInactivePreprocessed = true → Admissible.fixedActiveOk sys pre = true) := by
  intro pre
  unfold verifyCompactZkSpongeAccepts at hacc
  cases hzk : P.zk <;> cases hpin : P.stage1Pinning <;>
    simp only [hzk, hpin, Bool.not_false, Bool.not_true, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte] at hacc
  rw [hdec] at hacc; dsimp only at hacc
  rw [hks] at hacc; dsimp only at hacc
  by_cases hfri : (sys.withFixedCommit d).fri = P.fri
  · simp only [hfri, ne_eq, not_true_eq_false, ↓reduceIte] at hacc
    rw [compactShape_zkKeyWith] at hacc
    cases hc : Cryptix.CertiFRI.P3.Wire.decodeClaims pubBytes with
    | none => simp [hc] at hacc
    | some claims =>
      cases hp : decodeCompactV6Zk (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape
          pfBytes with
      | none => simp [hc, hp] at hacc
      | some p =>
        simp only [hc, hp, Bool.and_eq_true] at hacc
        obtain ⟨⟨⟨hw, hsc⟩, hver⟩, _⟩ := hacc
        have hcomp : Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf
            (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes =
            ⟨claims, p⟩ := by
          simp [Cryptix.CertiFRI.P3.CompactZkTransfer.compactZkSingleOf, hc, hp, hw]
        have hpreEq : pre = (SAttemptPrunedZk.mk claims p).preamble := by
          dsimp only [pre, outerZkCompactPreamble]; rw [hcomp]
        have hpreCov : Admissible.preambleCoveredOk P.bounds (zkSinglePreamble p claims) = true := by
          simp only [Profile.singleChecksZk, Bool.and_eq_true] at hsc; exact hsc.1
        obtain ⟨hs, hcl, -, -⟩ := Admissible.preambleCoveredOk_spec hpreCov
        have hhmem : (⟨p.active, p.stage1Commit, p.logDegrees, claims⟩ :
            ShardHeader Goldilocks Digest) ∈ (zkSinglePreamble p claims).headers :=
          Array.mem_toList_iff.mp (List.mem_singleton.mpr rfl)
        have hshape : shapeOkZk k.hidingParams (sys.withFixedCommit d) p = true := by
          simp only [verifyTensorMultiArityPrunedSpongeAcceptsZk,
            verifyTensorMultiArityPrunedAcceptsZk, Stark.verifyTensorMultiArityZk,
            Bool.and_eq_true] at hver
          exact hver.1.1
        have hhdrOk := headerOk_of_shapeOkZk (sys.withFixedCommit d) k.hidingParams
          P.bounds.toBounds hshape
          (hdr := singleHeaderZk (SAttemptPrunedZk.mk claims p)) rfl rfl
          (hcl _ hhmem).1 (hcl _ hhmem).2
        have hht := heights_of_shapeOkZk hshape
          (hdr := singleHeaderZk (SAttemptPrunedZk.mk claims p)) rfl rfl
        refine ⟨⟨p.active, p.stage1Commit, p.logDegrees, claims⟩, ?_, ?_, hhdrOk.active,
          ?_, ?_, fun hrej => ?_⟩
        · rw [hpreEq]; rfl
        · rw [hpreEq]; rfl
        · rw [hpreEq]
          intro q hq
          obtain ⟨hmem, hpair⟩ := header_mem_of_mem_shardPairs hq
          have hqEq : q.2.1 = singleHeaderZk (SAttemptPrunedZk.mk claims p) := by
            simpa [SAttemptPrunedZk.preamble, singleHeaderZk] using hmem
          rw [hqEq]
          exact hht q.2.2 (hqEq ▸ hpair)
        · rw [hpreEq]
          intro q hq
          have hmem := (header_mem_of_mem_shardPairs hq).1
          have hqEq : q.2.1 = singleHeaderZk (SAttemptPrunedZk.mk claims p) := by
            simpa [SAttemptPrunedZk.preamble, singleHeaderZk] using hmem
          rw [hqEq]
          exact hhdrOk.logDegree_le q.2.2.2
        · simp only [Profile.singleChecksZk, hrej, Bool.not_true, Bool.false_or,
            Bool.and_eq_true] at hsc
          rw [hpreEq]
          simpa [Admissible.fixedActiveOk, Admissible.hasFixed, System.withFixedCommit,
            zkSinglePreamble, SAttemptPrunedZk.preamble] using hsc.2.1
  · simp only [hfri, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] at hacc

/-- **Deterministic QRO semantic lift — Shipped Transparent 1-Shard `OuterCompact` Option C
(`SingleCircuit`, unguarded):** lifts an accepted `QromAcceptedOuterCompactShared` proof +
`OneShardStatementHoldsFieldPlainBase` directly to `OuterTiling2CompressWrapMirrorLenientHolds`
for ANY `ShippedOuterProgram` (`CompressWrap::verify_root` OR `FixedHop::verify_root`) with ZERO
`MirrorBridge`! -/
theorem shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {s₀ : Digest} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d : Digest}
    (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
    (hm : outerProg.Matches prep)
    (LO : OuterTiling2SingleLink sys T) (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances}
    (hfind : prep.find? outerProg.entry = some sel)
    (hres : sel.resolved.name = outerProg.entry)
    (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
    (hdec : decodeKey (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
    (hks : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d))
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pubBytes pfBytes : ByteArray}
    (hacc : QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ P k H d pubBytes pfBytes)
    (hstmt : OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (outerCompactPreamble k pubBytes pfBytes)) :
    OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
      (outerCompactPreamble k pubBytes pfBytes) := by
  obtain ⟨hdr, hpre, hmsgs, hact, hheights, hdeg, -⟩ :=
    outerCompactAccept_facts_sponge hdec hks hacc
  have hobs : OuterTiling2SingleSourceObsHolds LO (outerCompactPreamble k pubBytes pfBytes) :=
    fun R hclaims =>
      outerTiling2Single_obsFn_of_fieldPlainBase LO R hstmt hpre hmsgs hact hheights hdeg hclaims
  have hresAll : ∀ entry, prep.find? outerProg.entry = some entry →
      entry.resolved.name = outerProg.entry := by
    intro entry hentry; rw [hfind] at hentry; cases hentry; exact hres
  exact outerTiling2SingleSourceObsHolds_to_compressWrap_lenient prep
    (outerProg.provider hm hresAll) LO hsrc hfind hres hret hobs

/-- **Deterministic QRO semantic lift — Shipped Transparent 1-Shard `OuterCompact` Option B
(`MixedStrict`, `P.rejectInactivePreprocessed = true`):** lifts an accepted
`QromAcceptedOuterCompactShared` proof + `OneShardStatementHoldsFieldPlainBase` directly to
`OuterTiling2CompressWrapMirrorLenientHolds` for ANY `ShippedOuterProgram`
(`CompressWrap::verify_root` OR `FixedHop::verify_root`) with ZERO `MirrorBridge`! -/
theorem shippedOuterCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {s₀ : Digest} {P : Profile} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d : Digest}
    (hrej : P.rejectInactivePreprocessed = true)
    (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
    (hm : outerProg.Matches prep)
    (LO : OuterTiling2MixedLink sys T) (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances}
    (hfind : prep.find? outerProg.entry = some sel)
    (hres : sel.resolved.name = outerProg.entry)
    (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
    (hdec : decodeKey (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d))
    (hks : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d))
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pubBytes pfBytes : ByteArray}
    (hacc : QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ P k H d pubBytes pfBytes)
    (hstmt : OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (outerCompactPreamble k pubBytes pfBytes)) :
    OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
      (outerCompactPreamble k pubBytes pfBytes) := by
  obtain ⟨hdr, hpre, hmsgs, hact, hheights, hdeg, hfa⟩ :=
    outerCompactAccept_facts_sponge hdec hks hacc
  have hobs : OuterTiling2MixedSourceObsHolds LO (outerCompactPreamble k pubBytes pfBytes) :=
    fun R hclaims =>
      outerTiling2Mixed_obsFn_of_fieldPlainBase LO R hstmt hpre hmsgs hact (hfa hrej)
        hheights hdeg hclaims
  have hresAll : ∀ entry, prep.find? outerProg.entry = some entry →
      entry.resolved.name = outerProg.entry := by
    intro entry hentry; rw [hfind] at hentry; cases hentry; exact hres
  exact outerTiling2MixedSourceObsHolds_to_compressWrap_lenient prep
    (outerProg.provider hm hresAll) LO hsrc hfind hres hret hobs

/-- **Deterministic QRO semantic lift — Shipped Hiding (`--stark-zk`) 1-Shard `OuterZkCompact`
Option C (`SingleCircuit`, unguarded):** lifts an accepted `QromAcceptedOuterZkCompactShared`
proof + `OneShardStatementHoldsFieldPlainFixedBaseZk` directly to
`OuterTiling2CompressWrapMirrorLenientHolds` for ANY `ShippedOuterProgram`
(`CompressWrap::verify_root` OR `FixedHop::verify_root`) with ZERO `MirrorBridge`! -/
theorem shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {s₀ : Digest} {P : Profile} {k : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d : Digest}
    (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
    (hm : outerProg.Matches prep)
    (LO : OuterTiling2SingleLink sys T) (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances}
    (hfind : prep.find? outerProg.entry = some sel)
    (hres : sel.resolved.name = outerProg.entry)
    (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
    (hdec : decodeZkKey (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) =
      some (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
    (hks : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d))
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pubBytes pfBytes : ByteArray}
    (hacc : QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ P k H d pubBytes pfBytes)
    (hstmt : OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
      (outerZkCompactPreamble k pubBytes pfBytes)) :
    OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
      (outerZkCompactPreamble k pubBytes pfBytes) := by
  obtain ⟨hdr, hpre, hmsgs, hact, hheights, hdeg, -⟩ :=
    outerZkCompactAccept_facts_sponge hdec hks hacc
  have hobs : OuterTiling2SingleSourceObsHolds LO (outerZkCompactPreamble k pubBytes pfBytes) :=
    fun R hclaims =>
      outerTiling2Single_obsFn_of_fieldPlainFixedBaseZk LO R hstmt hpre hmsgs hact hheights hdeg
        hclaims
  have hresAll : ∀ entry, prep.find? outerProg.entry = some entry →
      entry.resolved.name = outerProg.entry := by
    intro entry hentry; rw [hfind] at hentry; cases hentry; exact hres
  exact outerTiling2SingleSourceObsHolds_to_compressWrap_lenient prep
    (outerProg.provider hm hresAll) LO hsrc hfind hres hret hobs

/-- **Deterministic QRO semantic lift — Shipped Hiding (`--stark-zk`) 1-Shard `OuterZkCompact`
Option B (`MixedStrict`, `P.rejectInactivePreprocessed = true`):** lifts an accepted
`QromAcceptedOuterZkCompactShared` proof + `OneShardStatementHoldsFieldPlainFixedBaseZk` directly
to `OuterTiling2CompressWrapMirrorLenientHolds` for ANY `ShippedOuterProgram`
(`CompressWrap::verify_root` OR `FixedHop::verify_root`) with ZERO `MirrorBridge`! -/
theorem shippedOuterZkCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {s₀ : Digest} {P : Profile} {k : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d : Digest}
    (hrej : P.rejectInactivePreprocessed = true)
    (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
    (hm : outerProg.Matches prep)
    (LO : OuterTiling2MixedLink sys T) (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances}
    (hfind : prep.find? outerProg.entry = some sel)
    (hres : sel.resolved.name = outerProg.entry)
    (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
    (hdec : decodeZkKey (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) =
      some (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d))
    (hks : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d))
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pubBytes pfBytes : ByteArray}
    (hacc : QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ P k H d pubBytes pfBytes)
    (hstmt : OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
      (outerZkCompactPreamble k pubBytes pfBytes)) :
    OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
      (outerZkCompactPreamble k pubBytes pfBytes) := by
  obtain ⟨hdr, hpre, hmsgs, hact, hheights, hdeg, hfa⟩ :=
    outerZkCompactAccept_facts_sponge hdec hks hacc
  have hobs : OuterTiling2MixedSourceObsHolds LO (outerZkCompactPreamble k pubBytes pfBytes) :=
    fun R hclaims =>
      outerTiling2Mixed_obsFn_of_fieldPlainFixedBaseZk LO R hstmt hpre hmsgs hact (hfa hrej)
        hheights hdeg hclaims
  have hresAll : ∀ entry, prep.find? outerProg.entry = some entry →
      entry.resolved.name = outerProg.entry := by
    intro entry hentry; rw [hfind] at hentry; cases hentry; exact hres
  exact outerTiling2MixedSourceObsHolds_to_compressWrap_lenient prep
    (outerProg.provider hm hresAll) LO hsrc hfind hres hret hobs

end ShippedOuterQromLifts


/-! ## Section 3: Single-Hop Standard-QRO Composition of `CompiledIxVM` & `Frontend`
with Shipped 1-Shard Transparent `OuterCompact` -/

section CompositionInfra

private theorem measProb_congr_pred_shipped {S : Type*} [Fintype S]
    {P Q : S → Prop} {dP : DecidablePred P} {dQ : DecidablePred Q}
    {ψ₁ ψ₂ : QState S} (hPQ : ∀ s, P s ↔ Q s) (hψ : ψ₁ = ψ₂) :
    @measProb S _ P dP ψ₁ = @measProb S _ Q dQ ψ₂ := by
  subst hψ
  unfold measProb sqNorm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hP : P s
  · have hQ : Q s := (hPQ s).mp hP
    simp only [proj, hP, hQ, ↓reduceIte]
  · have hQ : ¬ Q s := mt (hPQ s).mpr hP
    simp only [proj, hP, hQ, ↓reduceIte]

private theorem avg_measProb_dec_congr {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S] {P : (X → Y) → S → Prop}
    {d1 d2 : ∀ H, DecidablePred (P H)} {ψ : (X → Y) → QState S} {b : ℝ}
    (hb : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, @measProb S _ (P H) (d2 H) (ψ H) ≤ b) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, @measProb S _ (P H) (d1 H) (ψ H) ≤ b := by
  refine (le_of_eq ?_).trans hb
  congr 1
  exact Finset.sum_congr rfl fun H _ => measProb_congr_pred_shipped (fun _ => Iff.rfl) rfl

theorem avg_measProb_iff_congr {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S] {P Q : (X → Y) → S → Prop}
    {d1 : ∀ H, DecidablePred (P H)} {d2 : ∀ H, DecidablePred (Q H)}
    {ψ : (X → Y) → QState S} {b : ℝ}
    (hPQ : ∀ H a, P H a ↔ Q H a)
    (hb : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, @measProb S _ (Q H) (d2 H) (ψ H) ≤ b) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, @measProb S _ (P H) (d1 H) (ψ H) ≤ b := by
  refine (le_of_eq ?_).trans hb
  congr 1
  exact Finset.sum_congr rfl fun H _ => measProb_congr_pred_shipped (hPQ H) rfl

theorem avg_measProb_mono_shipped {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {P Q : (X → Y) → S → Prop} [∀ H, DecidablePred (P H)] [∀ H, DecidablePred (Q H)]
    {ψ : (X → Y) → QState S}
    (hImp : ∀ H a, P H a → Q H a) {b : ℝ}
    (hb : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q H) (ψ H) ≤ b) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H) ≤ b := by
  have hsum : ∑ H, measProb (P H) (ψ H) ≤ ∑ H, measProb (Q H) (ψ H) :=
    Finset.sum_le_sum fun H _ => measProb_mono (hImp H) (ψ H)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hb

private theorem avg_measProb_le_add_shipped {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {P Q R : (X → Y) → S → Prop}
    [∀ H, DecidablePred (P H)] [∀ H, DecidablePred (Q H)] [∀ H, DecidablePred (R H)]
    {ψ : (X → Y) → QState S}
    (hPQR : ∀ H a, P H a → Q H a ∨ R H a) {b1 b2 : ℝ}
    (hb1 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q H) (ψ H) ≤ b1)
    (hb2 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (R H) (ψ H) ≤ b2) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H) ≤ b1 + b2 := by
  have hsum : ∑ H, measProb (P H) (ψ H) ≤
      ∑ H, measProb (Q H) (ψ H) + ∑ H, measProb (R H) (ψ H) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun H _ => measProb_le_add_of_imp (hPQR H) (ψ H)
  calc (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H)
      ≤ (1 / (Fintype.card (X → Y) : ℝ)) *
          (∑ H, measProb (Q H) (ψ H) + ∑ H, measProb (R H) (ψ H)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q H) (ψ H) +
          (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (R H) (ψ H) := by ring
    _ ≤ b1 + b2 := add_le_add hb1 hb2

private theorem avg_measProb_le_add3_shipped {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {P Q₁ Q₂ Q₃ : (X → Y) → S → Prop}
    [∀ H, DecidablePred (P H)] [∀ H, DecidablePred (Q₁ H)]
    [∀ H, DecidablePred (Q₂ H)] [∀ H, DecidablePred (Q₃ H)]
    {ψ : (X → Y) → QState S}
    (hImp : ∀ H a, P H a → Q₁ H a ∨ Q₂ H a ∨ Q₃ H a) {b1 b2 b3 : ℝ}
    (hb1 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₁ H) (ψ H) ≤ b1)
    (hb2 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₂ H) (ψ H) ≤ b2)
    (hb3 : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₃ H) (ψ H) ≤ b3) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P H) (ψ H) ≤ b1 + b2 + b3 := by
  classical
  have h23 := avg_measProb_le_add_shipped (P := fun H a => Q₂ H a ∨ Q₃ H a)
    (fun _ _ h => h) hb2 hb3
  have h123 := avg_measProb_le_add_shipped hImp hb1 h23
  linarith

private theorem measProb_le_sum_fin_shipped {S : Type*} [Fintype S] :
    ∀ {k : ℕ} {PBad : S → Prop} {P : Fin k → S → Prop}
      [DecidablePred PBad] [∀ j, DecidablePred (P j)]
      (ψ : QState S),
      (∀ a, PBad a → ∃ j : Fin k, P j a) →
      measProb PBad ψ ≤ ∑ j : Fin k, measProb (P j) ψ
  | 0, PBad, _, _, _, ψ, hImp => by
    have hzero : measProb PBad ψ = 0 := by
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun s _ => ?_
      have hnot : ¬ PBad s := fun h => Fin.elim0 (hImp s h).choose
      simp [proj, hnot]
    simp [hzero]
  | _ + 1, PBad, P, _, _, ψ, hImp => by
    classical
    have hsplit : ∀ a, PBad a → P 0 a ∨ ∃ j : Fin _, P j.succ a := fun a h =>
      Fin.exists_fin_succ.mp (hImp a h)
    have hadd := measProb_le_add_of_imp hsplit ψ
    have hih := measProb_le_sum_fin_shipped (PBad := fun a => ∃ j : Fin _, P j.succ a)
      (P := fun j => P j.succ) ψ (fun _ h => h)
    rw [Fin.sum_univ_succ]
    exact hadd.trans (add_le_add (le_refl _) hih)

private theorem avg_measProb_le_sum_fin_shipped {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S] {k : ℕ}
    {PBad : (X → Y) → S → Prop} {P : Fin k → (X → Y) → S → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ j H, DecidablePred (P j H)]
    {ψ : (X → Y) → QState S} {b : Fin k → ℝ}
    (hImp : ∀ H a, PBad H a → ∃ j : Fin k, P j H a)
    (hb : ∀ j : Fin k, (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P j H) (ψ H) ≤ b j) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (PBad H) (ψ H) ≤ ∑ j : Fin k, b j := by
  have hsum : ∑ H, measProb (PBad H) (ψ H) ≤ ∑ j : Fin k, ∑ H, measProb (P j H) (ψ H) := by
    calc ∑ H, measProb (PBad H) (ψ H)
        ≤ ∑ H, ∑ j : Fin k, measProb (P j H) (ψ H) :=
          Finset.sum_le_sum fun H _ => measProb_le_sum_fin_shipped (ψ H) (hImp H)
      _ = ∑ j : Fin k, ∑ H, measProb (P j H) (ψ H) := Finset.sum_comm
  calc (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (PBad H) (ψ H)
      ≤ (1 / (Fintype.card (X → Y) : ℝ)) * ∑ j : Fin k, ∑ H, measProb (P j H) (ψ H) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∑ j : Fin k, (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (P j H) (ψ H) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j : Fin k, b j := Finset.sum_le_sum fun j _ => hb j

theorem avg_measProb_le_add_keygen {X Y D_out : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {keygenComp : OracleComp (fun _ : X => Y) D_out} {f : (X → Y) → D_out}
    (hrun : ∀ H, keygenComp.run H = f H)
    {ψ : D_out → (X → Y) → QState S}
    {PBad Q₁ Q₂ : (X → Y) → S → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ H, DecidablePred (Q₁ H)] [∀ H, DecidablePred (Q₂ H)]
    {b1 b2 : ℝ}
    (hb1 : (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H, measProb (Q₁ H) (ψ (keygenComp.run H) H) ≤ b1)
    (hb2 : (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H, measProb (Q₂ H) (ψ (keygenComp.run H) H) ≤ b2)
    (hImp : ∀ H a, PBad H a → Q₁ H a ∨ Q₂ H a) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (PBad H) (ψ (f H) H) ≤ b1 + b2 := by
  have hb1' : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₁ H) (ψ (f H) H) ≤ b1 := by
    refine (le_of_eq ?_).trans hb1
    congr 1
    exact Finset.sum_congr rfl fun H _ => by rw [hrun H]
  have hb2' : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₂ H) (ψ (f H) H) ≤ b2 := by
    refine (le_of_eq ?_).trans hb2
    congr 1
    exact Finset.sum_congr rfl fun H _ => by rw [hrun H]
  exact avg_measProb_le_add_shipped hImp hb1' hb2'

theorem avg_measProb_le_add3_keygen {X Y D_out : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S]
    {keygenComp : OracleComp (fun _ : X => Y) D_out} {f : (X → Y) → D_out}
    (hrun : ∀ H, keygenComp.run H = f H)
    {ψ : D_out → (X → Y) → QState S}
    {PBad Q₁ Q₂ Q₃ : (X → Y) → S → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ H, DecidablePred (Q₁ H)]
    [∀ H, DecidablePred (Q₂ H)] [∀ H, DecidablePred (Q₃ H)]
    {b1 b2 b3 : ℝ}
    (hb1 : (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H, measProb (Q₁ H) (ψ (keygenComp.run H) H) ≤ b1)
    (hb2 : (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H, measProb (Q₂ H) (ψ (keygenComp.run H) H) ≤ b2)
    (hb3 : (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H, measProb (Q₃ H) (ψ (keygenComp.run H) H) ≤ b3)
    (hImp : ∀ H a, PBad H a → Q₁ H a ∨ Q₂ H a ∨ Q₃ H a) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (PBad H) (ψ (f H) H) ≤ b1 + b2 + b3 := by
  have hb1' : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₁ H) (ψ (f H) H) ≤ b1 := by
    refine (le_of_eq ?_).trans hb1
    congr 1
    exact Finset.sum_congr rfl fun H _ => by rw [hrun H]
  have hb2' : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₂ H) (ψ (f H) H) ≤ b2 := by
    refine (le_of_eq ?_).trans hb2
    congr 1
    exact Finset.sum_congr rfl fun H _ => by rw [hrun H]
  have hb3' : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₃ H) (ψ (f H) H) ≤ b3 := by
    refine (le_of_eq ?_).trans hb3
    congr 1
    exact Finset.sum_congr rfl fun H _ => by rw [hrun H]
  exact avg_measProb_le_add3_shipped hImp hb1' hb2' hb3'

theorem avg_measProb_le_add_sum_fin_keygen {X Y D_out : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] {S : Type*} [Fintype S] {k : ℕ}
    {keygenComp : OracleComp (fun _ : X => Y) D_out} {f : (X → Y) → D_out}
    (hrun : ∀ H, keygenComp.run H = f H)
    {ψ : D_out → (X → Y) → QState S}
    {PBad Q₀ : (X → Y) → S → Prop}
    {Qh : Fin k → (X → Y) → S → Prop}
    [∀ H, DecidablePred (PBad H)] [∀ H, DecidablePred (Q₀ H)] [∀ j H, DecidablePred (Qh j H)]
    {b0 : ℝ} {bh : Fin k → ℝ}
    (hb0 : (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H, measProb (Q₀ H) (ψ (keygenComp.run H) H) ≤ b0)
    (hbh : ∀ j : Fin k, (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H, measProb (Qh j H) (ψ (keygenComp.run H) H) ≤ bh j)
    (hImp : ∀ H a, PBad H a → Q₀ H a ∨ ∃ j : Fin k, Qh j H a) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (PBad H) (ψ (f H) H) ≤
      b0 + ∑ j : Fin k, bh j := by
  classical
  have hb0' : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, measProb (Q₀ H) (ψ (f H) H) ≤ b0 := by
    refine (le_of_eq ?_).trans hb0
    congr 1
    exact Finset.sum_congr rfl fun H _ => by rw [hrun H]
  have hbh' : ∀ j : Fin k, (1 / (Fintype.card (X → Y) : ℝ)) *
      ∑ H, measProb (Qh j H) (ψ (f H) H) ≤ bh j := fun j => by
    refine (le_of_eq ?_).trans (hbh j)
    congr 1
    exact Finset.sum_congr rfl fun H _ => by rw [hrun H]
  have hfin := avg_measProb_le_sum_fin_shipped (PBad := fun H a => ∃ j : Fin k, Qh j H a)
    (P := Qh) (fun _ _ h => h) hbh'
  exact avg_measProb_le_add_shipped hImp hb0' hfin

theorem qrom61_two_term_le_max_shipped {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (7 / 8 : ℝ) * (a ^ 2 / (2 : ℝ) ^ 123) + (7 / 8 : ℝ) * (b ^ 2 / (2 : ℝ) ^ 123) ≤
      (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 61) ^ 2) := by
  have ha2 : a ^ 2 ≤ (max a b) ^ 2 := sq_le_sq' (by linarith [le_max_left a b]) (le_max_left a b)
  have hb2 : b ^ 2 ≤ (max a b) ^ 2 := sq_le_sq' (by linarith [le_max_right a b]) (le_max_right a b)
  have hstep :
      (7 / 8 : ℝ) * (a ^ 2 / (2 : ℝ) ^ 123) + (7 / 8 : ℝ) * (b ^ 2 / (2 : ℝ) ^ 123) ≤
        (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 123) :=
    add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha2 (by positivity)) (by norm_num))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb2 (by positivity)) (by norm_num))
  exact hstep.trans_eq (by ring)

theorem qrom63_5_two_term_le_max_shipped {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (7 / 8 : ℝ) * ((a / (2 : ℝ) ^ 64) ^ 2) + (7 / 8 : ℝ) * ((b / (2 : ℝ) ^ 64) ^ 2) ≤
      (7 / 8 : ℝ) * ((max a b) ^ 2 / (2 : ℝ) ^ 127) := by
  have ha2 : (a / (2 : ℝ) ^ 64) ^ 2 ≤ (max a b / (2 : ℝ) ^ 64) ^ 2 :=
    sq_le_sq' (by nlinarith [le_max_left a b])
      (div_le_div_of_nonneg_right (le_max_left a b) (by positivity))
  have hb2 : (b / (2 : ℝ) ^ 64) ^ 2 ≤ (max a b / (2 : ℝ) ^ 64) ^ 2 :=
    sq_le_sq' (by nlinarith [le_max_right a b])
      (div_le_div_of_nonneg_right (le_max_right a b) (by positivity))
  have hstep :
      (7 / 8 : ℝ) * ((a / (2 : ℝ) ^ 64) ^ 2) + (7 / 8 : ℝ) * ((b / (2 : ℝ) ^ 64) ^ 2) ≤
        (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 64) ^ 2) +
        (7 / 8 : ℝ) * ((max a b / (2 : ℝ) ^ 64) ^ 2) :=
    add_le_add
      (mul_le_mul_of_nonneg_left ha2 (by norm_num))
      (mul_le_mul_of_nonneg_left hb2 (by norm_num))
  exact hstep.trans_eq (by ring)

theorem keyWith_decode_toSystem_of_parts
    {k : Key} {sys : System Goldilocks Digest} {d₀ : Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.preprocessedCommit = some #[d₀]) (d : Digest) :
    decodeKey (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d) ∧
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d) := by
  have hck_def : (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
    rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_check k default d₀,
      Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
    exact hck
  exact ⟨Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck_def d,
    Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.toSystem_keyWith hks hroot d⟩

theorem keyWith_decode_toSystem_of_imported
    {P : Profile} {pre : Preset} {vkBytes : ByteArray} {k : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hks : k.toSystem = some sys)
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) (d : Digest) :
    decodeKey (encodeKey (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d) ∧
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d) := by
  obtain ⟨k', sys', hdec', hks', hw, hck, -, hroot, -⟩ := keyChecksOneShardImported_spec hchk
  rw [hdec] at hdec'; cases hdec'
  rw [hks] at hks'; cases hks'
  exact keyWith_decode_toSystem_of_parts hw hck hks hroot d

theorem zkKeyWith_decode_toSystem_of_parts
    {k : ZkKey} {sys : System Goldilocks Digest} {d₀ : Digest}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.key.preprocessedCommit = some #[d₀]) (d : Digest) :
    decodeZkKey (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) =
      some (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d) ∧
    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d) := by
  have hck_def : (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k default).check = true := by
    rw [Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.zkKeyWith_check k default d₀,
      Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
    exact hck
  exact ⟨Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck_def d,
    Cryptix.CertiFRI.P3.VerifyBytesZkSingleImported.toSystem_zkKeyWith hks hroot d⟩

theorem zkKeyWith_decode_toSystem_of_imported
    {P : Profile} {pre : HidingPreset} {vkBytes : ByteArray} {k : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hks : k.toSystem = some sys)
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T false true = true) (d : Digest) :
    decodeZkKey (encodeZkKey (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d)) =
      some (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d) ∧
    (Cryptix.CertiFRI.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d) := by
  obtain ⟨k', sys', H⟩ := Cryptix.CertiFRI.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  have hdec' := H.hdec
  have hks' := H.hks
  rw [hdec] at hdec'; cases hdec'
  rw [hks] at hks'; cases hks'
  exact zkKeyWith_decode_toSystem_of_parts H.hw H.hrw H.hml H.hck H.hks H.hroot d

private theorem strictOk_parts_shipped {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true :=
  strictOk_parts_opt_cdb hStrict

private theorem compiledIxVMKeyPin_facts_shipped
    {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  exact ⟨hfacts, hclaimLen, himported⟩

private theorem programLink_of_cert_exact_shipped
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  have hsem := Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id, cert := cert,
    callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex),
    idOk := hidOk, fixedMaps := fm,
    romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan,
    names := P.names, romNodup := P.romNodup, romWidthsLt := P.romWidthsLt,
    memWidth := P.memWidth, enables := P.enables, keyRom := P.keyRom,
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
        Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem,
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix,
    romLanes := P.romLanes, rootOf := R.rootOf, wiresOf := R.wiresOf,
    output := R.output, result := R.result, signed := R.signed, rooted := R.rooted,
    outside := R.outside, arguments := R.arguments, decoded := R.decoded,
    rootEncode := R.rootEncode, shaped := R.shaped, ctxEmpty := R.ctxEmpty }, rfl, rfl⟩⟩

private theorem verifiedIxVMProgram_cast_shipped {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₁ := by
  cases hEq; exact h

private theorem verifiedFrontendProgram_cast_shipped {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf c₂) :
    VerifiedFrontendProgramBoundedArgsWithCap rowCap verifyElabIxonLitePure
      source entry argsOf c₁ := by
  cases hEq; exact h

private theorem constraintsPlainOk_of_keyedPlainOk_shipped
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsys : key.toPinnedSystem = some sys)
    (hcommit : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hplain : Pinned.keyedPlainOk key = true) (hfixed : Pinned.noFixedOk key = false) :
    Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true := by
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedPlainOk, hfam] at hplain
  exact hplain

theorem lookupRows_lt_of_aiurProfile_shipped
    {key : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hbs : Pinned.pinnedBuild key = some sys)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) (Pinned.aiurProfile key).bounds.toBounds pa) :
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ (Pinned.aiurProfile key).bounds.lookupRows at hlk
  rw [Pinned.aiurProfile_bounds hbs] at hlk
  exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) (lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key))

theorem lookupRows_lt_of_ixVm2p23_shipped
    {sys : System Goldilocks Digest} {B : BatchBounds} {d : Digest}
    (hshape : IxVm2p23_4096ShShape sys B)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa) :
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ B.lookupRows at hlk
  have hitem := hshape.hrowItem
  dsimp only [Cryptix.CertiFRI.Exec.Stark.rowItemBound, Cryptix.CertiFRI.Stark.BatchBounds.toBounds] at hitem
  omega

structure DriverIxVMSetupShipped
    (rowCap : Nat) (l : TypedLinked)
    {id : String → Except String Nat}
    (cert : CompiledCertOf l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Fp) (entryIdx : Nat)
    (key : Key) (sys : System Goldilocks Digest)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) where
  hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)
  hPinFacts : IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
  hClaimLen : ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key)
  hImported : (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
    false true = true
  L : ProgramLink l.prepared.environment.source l.entry key sys
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
    entryIdx (fun d : Digest16 => (List.ofFn d).map .field) (fun d : Digest16 => List.ofFn d)
  hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source l.entry L.cert
  hUnit : L.result = .tuple []
  hfixedOk : sys.FixedOk
  hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true
  hbs : Pinned.pinnedBuild key = some sys
  hcpow : sys.fri.commitPowBits ≤ 32

theorem exists_driverIxVMSetupShipped
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys) (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true) (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hDepthCap : groupedCallDepth rowCap cert.compiled.inlined.program.functions.length
      cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric false rowCap fuelEraseMin
      cert.compiled.inlined.program.functions.length cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap) 0 constFold = true) :
    Nonempty (DriverIxVMSetupShipped rowCap l cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest) := by
  have hGate := (strictOk_parts_shipped hStrict).1
  have hPtrEq := (strictOk_parts_shipped hStrict).2
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨cert.toModulesArtifact l.prepared hentries⟩
  have hroot' := hroot; rw [callableIndexFast_eq] at hroot'
  have hfacts := compiledIxVMKeyPin_facts_shipped hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_shipped hb hex hk hsys (rootFactsFields16_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields16_of_checks_result hroot')
  have hProgC := verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23
      hBindFids)
    cert (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq) hDepthCap hHfuel
  have hProgL := verifiedIxVMProgram_cast_shipped hLcert hProgC
  have hplainC := constraintsPlainOk_of_keyedPlainOk_shipped hsys hcommit hplain hfixed
  obtain ⟨_, _, sys', hsys', hbs, -, hadm, _, _⟩ := Pinned.keyOk_checks hkey
  rw [hsys] at hsys'; cases hsys'
  obtain ⟨_, _, _, hcpow, _, _, _⟩ := keyOk_to_innerV6_checked hkey hsys
  exact ⟨{
    hMod := hMod, hPinFacts := hfacts.1, hClaimLen := hfacts.2.1, hImported := hfacts.2.2,
    L := L, hProgL := hProgL, hUnit := hLUnit,
    hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1,
    hplainC := hplainC, hbs := hbs, hcpow := hcpow }⟩

structure FrontendSetupShipped
    (rowCapF : Nat) {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {idF : String → Except String Nat}
    (certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF)
    (exF : Aiur.Execution.Export Fp) (entryIdxF : Nat)
    (keyF : Key) (sysF : System Goldilocks Digest)
    (packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray) where
  hPinFacts : IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF
  hClaimLen : ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF)
  hImported : (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
    false true = true
  LF : ProgramLink cF.linked.prepared.environment.source cF.publicEntry keyF sysF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables)
    entryIdxF (fun d : Digest16 => (List.ofFn d).map .field) (fun d : Digest16 => List.ofFn d)
  hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
    cF.linked.prepared.environment.source cF.publicEntry
    (fun d => (List.ofFn d).map .field) LF.cert
  hUnit : LF.result = .tuple []
  hfixedOk : sysF.FixedOk
  hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysF = true
  hbs : Pinned.pinnedBuild keyF = some sysF
  hcpow : sysF.fri.commitPowBits ≤ 32

theorem exists_frontendSetupShipped
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)} {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF) (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true) (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields16B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hDepthCapF : groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF : checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
      0 = true) :
    Nonempty (FrontendSetupShipped rowCapF cF certF exF entryIdxF keyF sysF
      packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF) := by
  have hrootF' := hrootF; rw [callableIndexFast_eq] at hrootF'
  have hfactsF := compiledIxVMKeyPin_facts_shipped hsysF hdecF hfixedF hpinF
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    programLink_of_cert_exact_shipped hbF hexF hkF hsysF (rootFactsFields16_of_checks hrootF')
  have hLUnitF : LF.result = .tuple [] := hLresF.trans (rootFactsFields16_of_checks_result hrootF')
  have hProgF0 := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF
  have hProgF := verifiedFrontendProgram_cast_shipped hLcertF hProgF0
  have hplainCF := constraintsPlainOk_of_keyedPlainOk_shipped hsysF hcommitF hplainF hfixedF
  obtain ⟨_, _, sysF', hsysF', hbsF, -, hadmF, _, _⟩ := Pinned.keyOk_checks hkeyF
  rw [hsysF] at hsysF'; cases hsysF'
  obtain ⟨_, _, _, hcpowF, _, _, _⟩ := keyOk_to_innerV6_checked hkeyF hsysF
  exact ⟨{
    hPinFacts := hfactsF.1, hClaimLen := hfactsF.2.1, hImported := hfactsF.2.2,
    LF := LF, hProgF := hProgF, hUnit := hLUnitF,
    hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmF).1,
    hplainC := hplainCF, hbs := hbsF, hcpow := hcpowF }⟩

/-! ### Single-Hop Shared-QRO Dominating Domains & Joint Keygen Combinators -/

/-- Dominating step bound for 2-circuit (`CompiledIxVM` + shipped transparent `OuterCompact`). -/
def shippedOuter2StepMax (BV BO : BatchBounds) : ℕ :=
  max (pinnedSpongeMaxSteps BV.toBounds 32) (starkSpongeMaxSteps BO.toBounds 32)

/-- Dominating chunk bound for 2-circuit (`CompiledIxVM` + shipped transparent `OuterCompact`). -/
def shippedOuter2ChunkMax (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) : ℕ :=
  max (pinnedSpongeChunkMax sysV BV.toBounds 3 32) (singleSpongeChunkMax sysO BO.toBounds 3 32)

/-- Dominating row bound for 2-circuit (`CompiledIxVM` + shipped transparent `OuterCompact`). -/
def shippedOuter2RowMax (sysV sysO : System Goldilocks Digest) : ℕ :=
  max (pinnedSpongeRowMax sysV 3 3) (pinnedSpongeRowMax sysO 3 3)

/-- Shared finite QRO query domain for `CompiledIxVM` + shipped transparent `OuterCompact`. -/
abbrev ShippedOuter2SpongeQuery (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :=
  SharedSpongeQuery (shippedOuter2StepMax BV BO)
    (shippedOuter2ChunkMax sysV BV sysO BO) (shippedOuter2RowMax sysV sysO)

theorem le_shippedOuter2StepMax_1 (BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ shippedOuter2StepMax BV BO := le_max_left _ _
theorem le_shippedOuter2StepMax_2 (BV BO : BatchBounds) :
    starkSpongeMaxSteps BO.toBounds 32 ≤ shippedOuter2StepMax BV BO := le_max_right _ _
theorem le_shippedOuter2ChunkMax_1 (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ shippedOuter2ChunkMax sysV BV sysO BO := le_max_left _ _
theorem le_shippedOuter2ChunkMax_2 (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    singleSpongeChunkMax sysO BO.toBounds 3 32 ≤ shippedOuter2ChunkMax sysV BV sysO BO := le_max_right _ _
theorem le_shippedOuter2RowMax_1 (sysV sysO : System Goldilocks Digest) :
    pinnedSpongeRowMax sysV 3 3 ≤ shippedOuter2RowMax sysV sysO := le_max_left _ _
theorem le_shippedOuter2RowMax_2 (sysV sysO : System Goldilocks Digest) :
    pinnedSpongeRowMax sysO 3 3 ≤ shippedOuter2RowMax sysV sysO := le_max_right _ _

/-- Dominating step bound for 3-circuit (`Frontend + CompiledIxVM` + transparent `OuterCompact`). -/
def shippedOuter3StepMax (BF BV BO : BatchBounds) : ℕ :=
  max (pinnedSpongeMaxSteps BF.toBounds 32)
    (max (pinnedSpongeMaxSteps BV.toBounds 32) (starkSpongeMaxSteps BO.toBounds 32))

/-- Dominating chunk bound for 3-circuit (`Frontend + CompiledIxVM` + transparent `OuterCompact`). -/
def shippedOuter3ChunkMax (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) : ℕ :=
  max (pinnedSpongeChunkMax sysF BF.toBounds 3 32)
    (max (pinnedSpongeChunkMax sysV BV.toBounds 3 32) (singleSpongeChunkMax sysO BO.toBounds 3 32))

/-- Dominating row bound for 3-circuit (`Frontend + CompiledIxVM` + transparent `OuterCompact`). -/
def shippedOuter3RowMax (sysF sysV sysO : System Goldilocks Digest) : ℕ :=
  max (pinnedSpongeRowMax sysF 3 3)
    (max (pinnedSpongeRowMax sysV 3 3) (pinnedSpongeRowMax sysO 3 3))

/-- Shared finite QRO query domain for `Frontend + CompiledIxVM` + transparent `OuterCompact`. -/
abbrev ShippedOuter3SpongeQuery (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :=
  SharedSpongeQuery (shippedOuter3StepMax BF BV BO)
    (shippedOuter3ChunkMax sysF BF sysV BV sysO BO) (shippedOuter3RowMax sysF sysV sysO)

theorem le_shippedOuter3StepMax_1 (BF BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BF.toBounds 32 ≤ shippedOuter3StepMax BF BV BO := le_max_left _ _
theorem le_shippedOuter3StepMax_2 (BF BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ shippedOuter3StepMax BF BV BO :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_shippedOuter3StepMax_3 (BF BV BO : BatchBounds) :
    starkSpongeMaxSteps BO.toBounds 32 ≤ shippedOuter3StepMax BF BV BO :=
  (le_max_right _ _).trans (le_max_right _ _)
theorem le_shippedOuter3ChunkMax_1 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysF BF.toBounds 3 32 ≤ shippedOuter3ChunkMax sysF BF sysV BV sysO BO :=
  le_max_left _ _
theorem le_shippedOuter3ChunkMax_2 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ shippedOuter3ChunkMax sysF BF sysV BV sysO BO :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_shippedOuter3ChunkMax_3 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    singleSpongeChunkMax sysO BO.toBounds 3 32 ≤ shippedOuter3ChunkMax sysF BF sysV BV sysO BO :=
  (le_max_right _ _).trans (le_max_right _ _)
theorem le_shippedOuter3RowMax_1 (sysF sysV sysO : System Goldilocks Digest) :
    pinnedSpongeRowMax sysF 3 3 ≤ shippedOuter3RowMax sysF sysV sysO := le_max_left _ _
theorem le_shippedOuter3RowMax_2 (sysF sysV sysO : System Goldilocks Digest) :
    pinnedSpongeRowMax sysV 3 3 ≤ shippedOuter3RowMax sysF sysV sysO :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_shippedOuter3RowMax_3 (sysF sysV sysO : System Goldilocks Digest) :
    pinnedSpongeRowMax sysO 3 3 ≤ shippedOuter3RowMax sysF sysV sysO :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Dominating step bound for 2-circuit (`CompiledIxVM` + shipped hiding `OuterZkCompact`). -/
def shippedOuterZk2StepMax (BV BO : BatchBounds) : ℕ :=
  max (pinnedSpongeMaxSteps BV.toBounds 32) (starkSpongeMaxSteps BO.toBounds 32)

/-- Dominating chunk bound for 2-circuit (`CompiledIxVM` + shipped hiding `OuterZkCompact`). -/
def shippedOuterZk2ChunkMax (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) : ℕ :=
  max (pinnedSpongeChunkMax sysV BV.toBounds 3 32)
    (singleZkSpongeChunkMax sysO kO.hidingParams BO.toBounds 3 32)

/-- Dominating row bound for 2-circuit (`CompiledIxVM` + shipped hiding `OuterZkCompact`). -/
def shippedOuterZk2RowMax (sysV sysO : System Goldilocks Digest) (kO : ZkKey) : ℕ :=
  max (pinnedSpongeRowMax sysV 3 3)
    (singleZkSpongeRowMax sysO kO.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen)

/-- Shared finite QRO query domain for `CompiledIxVM` + shipped hiding `OuterZkCompact`. -/
abbrev ShippedOuterZk2SpongeQuery (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :=
  SharedSpongeQuery (shippedOuterZk2StepMax BV BO)
    (shippedOuterZk2ChunkMax sysV BV sysO kO BO) (shippedOuterZk2RowMax sysV sysO kO)

theorem le_shippedOuterZk2StepMax_1 (BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ shippedOuterZk2StepMax BV BO := le_max_left _ _
theorem le_shippedOuterZk2StepMax_2 (BV BO : BatchBounds) :
    starkSpongeMaxSteps BO.toBounds 32 ≤ shippedOuterZk2StepMax BV BO := le_max_right _ _
theorem le_shippedOuterZk2ChunkMax_1 (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ shippedOuterZk2ChunkMax sysV BV sysO kO BO :=
  le_max_left _ _
theorem le_shippedOuterZk2ChunkMax_2 (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    singleZkSpongeChunkMax sysO kO.hidingParams BO.toBounds 3 32 ≤
      shippedOuterZk2ChunkMax sysV BV sysO kO BO := le_max_right _ _
theorem le_shippedOuterZk2RowMax_1 (sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    pinnedSpongeRowMax sysV 3 3 ≤ shippedOuterZk2RowMax sysV sysO kO := le_max_left _ _
theorem le_shippedOuterZk2RowMax_2 (sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    singleZkSpongeRowMax sysO kO.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen ≤
      shippedOuterZk2RowMax sysV sysO kO := le_max_right _ _

/-- Dominating step bound for 3-circuit (`Frontend + CompiledIxVM` + hiding `OuterZkCompact`). -/
def shippedOuterZk3StepMax (BF BV BO : BatchBounds) : ℕ :=
  max (pinnedSpongeMaxSteps BF.toBounds 32)
    (max (pinnedSpongeMaxSteps BV.toBounds 32) (starkSpongeMaxSteps BO.toBounds 32))

/-- Dominating chunk bound for 3-circuit (`Frontend + CompiledIxVM` + hiding `OuterZkCompact`). -/
def shippedOuterZk3ChunkMax (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) : ℕ :=
  max (pinnedSpongeChunkMax sysF BF.toBounds 3 32)
    (max (pinnedSpongeChunkMax sysV BV.toBounds 3 32)
      (singleZkSpongeChunkMax sysO kO.hidingParams BO.toBounds 3 32))

/-- Dominating row bound for 3-circuit (`Frontend + CompiledIxVM` + hiding `OuterZkCompact`). -/
def shippedOuterZk3RowMax (sysF sysV sysO : System Goldilocks Digest) (kO : ZkKey) : ℕ :=
  max (pinnedSpongeRowMax sysF 3 3)
    (max (pinnedSpongeRowMax sysV 3 3)
      (singleZkSpongeRowMax sysO kO.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen))

/-- Shared finite QRO query domain for `Frontend + CompiledIxVM` + hiding `OuterZkCompact`. -/
abbrev ShippedOuterZk3SpongeQuery (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :=
  SharedSpongeQuery (shippedOuterZk3StepMax BF BV BO)
    (shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO BO) (shippedOuterZk3RowMax sysF sysV sysO kO)

theorem le_shippedOuterZk3StepMax_1 (BF BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BF.toBounds 32 ≤ shippedOuterZk3StepMax BF BV BO := le_max_left _ _
theorem le_shippedOuterZk3StepMax_2 (BF BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ shippedOuterZk3StepMax BF BV BO :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_shippedOuterZk3StepMax_3 (BF BV BO : BatchBounds) :
    starkSpongeMaxSteps BO.toBounds 32 ≤ shippedOuterZk3StepMax BF BV BO :=
  (le_max_right _ _).trans (le_max_right _ _)
theorem le_shippedOuterZk3ChunkMax_1 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysF BF.toBounds 3 32 ≤ shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO BO :=
  le_max_left _ _
theorem le_shippedOuterZk3ChunkMax_2 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO BO :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_shippedOuterZk3ChunkMax_3 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    singleZkSpongeChunkMax sysO kO.hidingParams BO.toBounds 3 32 ≤
      shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO BO :=
  (le_max_right _ _).trans (le_max_right _ _)
theorem le_shippedOuterZk3RowMax_1 (sysF sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    pinnedSpongeRowMax sysF 3 3 ≤ shippedOuterZk3RowMax sysF sysV sysO kO := le_max_left _ _
theorem le_shippedOuterZk3RowMax_2 (sysF sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    pinnedSpongeRowMax sysV 3 3 ≤ shippedOuterZk3RowMax sysF sysV sysO kO :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem le_shippedOuterZk3RowMax_3 (sysF sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    singleZkSpongeRowMax sysO kO.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen ≤
      shippedOuterZk3RowMax sysF sysV sysO kO :=
  (le_max_right _ _).trans (le_max_right _ _)

noncomputable def twoPlainKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sys₁ T₁).bind fun d₁ =>
    (sharedPlainKeygenComp stepMax chunkMax rowMax sys₂ T₂).bind fun d₂ =>
      .pure (d₁, d₂)

theorem queryBound_twoPlainKeygenComp_1 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) :
    (twoPlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys₁ sys₂ T₁ T₂).QueryBound
      (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sys₁ T₁).bind fun _ =>
    ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sys₂ T₂).bind fun _ =>
      show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

theorem queryBound_twoPlainKeygenComp_2 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) :
    (twoPlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys₁ sys₂ T₁ T₂).QueryBound
      (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₁ T₁) :=
  (queryBound_twoPlainKeygenComp_1 stepMax chunkMax rowMax sys₁ sys₂ T₁ T₂).mono (by omega)

theorem run_twoPlainKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (twoPlainKeygenComp stepMax chunkMax rowMax sys₁ sys₂ T₁ T₂).run H =
      (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
       sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H) := by
  simp [twoPlainKeygenComp, OracleComp.run_bind, OracleComp.run_pure, run_sharedPlainKeygenComp s₀]

noncomputable def threePlainKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × Digest) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sys₁ T₁).bind fun d₁ =>
    (sharedPlainKeygenComp stepMax chunkMax rowMax sys₂ T₂).bind fun d₂ =>
      (sharedPlainKeygenComp stepMax chunkMax rowMax sys₃ T₃).bind fun d₃ =>
        .pure (d₁, d₂, d₃)

theorem queryBound_threePlainKeygenComp_1 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks) :
    (threePlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).QueryBound
      (fixedRootQueries starkModel sys₁ T₁ +
        (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₃ T₃)) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sys₁ T₁).bind fun _ =>
    (queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sys₂ T₂).bind fun _ =>
      ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sys₃ T₃).bind fun _ =>
        show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

theorem queryBound_threePlainKeygenComp_2 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks) :
    (threePlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).QueryBound
      (fixedRootQueries starkModel sys₂ T₂ +
        (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₃ T₃)) :=
  (queryBound_threePlainKeygenComp_1 stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).mono (by omega)

theorem queryBound_threePlainKeygenComp_3 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks) :
    (threePlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).QueryBound
      (fixedRootQueries starkModel sys₃ T₃ +
        (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂)) :=
  (queryBound_threePlainKeygenComp_1 stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).mono (by omega)

theorem run_threePlainKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (threePlainKeygenComp stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).run H =
      (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
       sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H,
       sharedFixedRootH s₀ sys₃ T₃ stepMax chunkMax rowMax H) := by
  simp [threePlainKeygenComp, OracleComp.run_bind, OracleComp.run_pure, run_sharedPlainKeygenComp s₀]

noncomputable def twoPlainZkKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysV sysO : System Goldilocks Digest) (TV TO : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun dV =>
    (sharedZkKeygenComp stepMax chunkMax rowMax sysO TO
      Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk).bind fun dO =>
      .pure (dV, dO)

theorem queryBound_twoPlainZkKeygenComp_1 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysV sysO : System Goldilocks Digest) (TV TO : FixedTrace Goldilocks) :
    (twoPlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysV sysO TV TO).QueryBound
      (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun _ =>
    ((queryBound_sharedZkKeygenComp stepMax chunkMax rowMax sysO TO
        Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk).bind fun _ =>
      show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

theorem queryBound_twoPlainZkKeygenComp_2 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysV sysO : System Goldilocks Digest) (TV TO : FixedTrace Goldilocks) :
    (twoPlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysV sysO TV TO).QueryBound
      (fixedRootQueriesZk starkModel sysO TO + fixedRootQueries starkModel sysV TV) :=
  (queryBound_twoPlainZkKeygenComp_1 stepMax chunkMax rowMax sysV sysO TV TO).mono (by omega)

theorem run_twoPlainZkKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sysV sysO : System Goldilocks Digest) (TV TO : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (twoPlainZkKeygenComp stepMax chunkMax rowMax sysV sysO TV TO).run H =
      (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
         stepMax chunkMax rowMax H) := by
  simp [twoPlainZkKeygenComp, OracleComp.run_bind, OracleComp.run_pure,
    run_sharedPlainKeygenComp s₀, run_sharedZkKeygenComp]

noncomputable def threePlainZkKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × Digest) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sysF TF).bind fun dF =>
    (sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun dV =>
      (sharedZkKeygenComp stepMax chunkMax rowMax sysO TO
        Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk).bind fun dO =>
        .pure (dF, dV, dO)

theorem queryBound_threePlainZkKeygenComp_1 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks) :
    (threePlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysF sysV sysO TF TV TO).QueryBound
      (fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO)) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sysF TF).bind fun _ =>
    (queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun _ =>
      ((queryBound_sharedZkKeygenComp stepMax chunkMax rowMax sysO TO
          Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk).bind fun _ =>
        show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

theorem queryBound_threePlainZkKeygenComp_2 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks) :
    (threePlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysF sysV sysO TF TV TO).QueryBound
      (fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO)) :=
  (queryBound_threePlainZkKeygenComp_1 stepMax chunkMax rowMax sysF sysV sysO TF TV TO).mono (by omega)

theorem queryBound_threePlainZkKeygenComp_3 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks) :
    (threePlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysF sysV sysO TF TV TO).QueryBound
      (fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) :=
  (queryBound_threePlainZkKeygenComp_1 stepMax chunkMax rowMax sysF sysV sysO TF TV TO).mono (by omega)

theorem run_threePlainZkKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (threePlainZkKeygenComp stepMax chunkMax rowMax sysF sysV sysO TF TV TO).run H =
      (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
         stepMax chunkMax rowMax H) := by
  simp [threePlainZkKeygenComp, OracleComp.run_bind, OracleComp.run_pure,
    run_sharedPlainKeygenComp s₀, run_sharedZkKeygenComp]

end CompositionInfra


/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.shippedOuterCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedOuterCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.shippedOuterZkCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedOuterZkCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom

end Refine.EndToEnd.CompiledIxVMShippedOuterQrom
