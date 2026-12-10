import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom
import IxCCAiur.Compression.Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
import Ix.Cert.Security.SecurityAudit
import Ix.Cert.MultiStark.OuterZkSound
import CertiFriProofs.P3.GoldilocksExt3QromCompact
import CertiFriProofs.Exec.Stark.SingleMultiBase
import CertiFriProofs.Exec.Stark.FixedFamilyZkBase
import CertiFriProofs.Exec.Stark.PlainBaseZk

/-!
# Post-Quantum Standard-QRO Composition of `CompiledIxVM` & `Frontend` with Shipped 1-Shard
Transparent `OuterCompact` and Hiding `--stark-zk` `OuterZkCompact`
(`Refine.EndToEnd.CompiledIxVMShippedOuterQrom`)

Closes Whole-Repo Audit **P1-4**: composes `CompiledIxVM` (both full-cap `61.5b` and tightened
`IxVm2p23` `64.0b`, single-run, two-run `Binding + {Check,CheckEnv}`, `no-False` in `VSet.{u}`,
and 3-circuit `Frontend → IxonLite → Compiled IxVM`) in **Standard-QRO** over ONE shared finite
ideal-sponge + Merkle quantum random oracle `H : SharedSpongeQuery stepMax chunkMax rowMax →
PinnedSpongeAns fslots slots width` with joint pre-adversary honest classical keygen
(`permOracleV pinnedOpY`) against **BOTH shipped 1-shard outer verifiers**:

1. **Transparent shipped 1-shard `OuterCompact`** (`verifyCompactSingleSpongeAccepts`,
   `outerKeyCheckPinnedVk` / `outerTiling2KeyCheckPinnedVk`, `CompressWrap::verify_root` &
   `FixedHop::verify_root`, Option C `SingleCircuit` & Option B `MixedStrict`, full-cap `61.5b`
   and tightened `64.0b` balanced/fast/ultraZk); AND
2. **Hiding `--stark-zk` shipped 1-shard `OuterZkCompact`** (`verifyCompactZkSpongeAccepts`,
   `outerZkKeyCheckPinnedVk`, `CompressWrap::verify_root` & `FixedHop::verify_root`, Option C
   `SingleCircuit` & Option B `MixedStrict`, full-cap `61.5b` and tightened `64.0b`
   balanced/fast/ultra); AND
3. **Explicit-witness `(m + 1)`-hop shipped `CompressWrap`/`FixedHop` QROM composition**
   (arbitrary `k` hops, `compactFourHops = 4`, and RC2 `maxAiurHops = 8`) freely mixing transparent
   `OuterCompact` and hiding `--stark-zk` `OuterZkCompact` hops with exact `(k + 1)`-term
   Standard-QRO union bounds (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO `balanceKeyOk`,
   ZERO `statementOk`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero warnings;
every public theorem is locked to `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMShippedOuterQrom

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.Stark.Model
open CertiFri.Exec CertiFri.Exec.Stark CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Oracle.MerkleRO CertiFri.Sponge CertiFri.P3 CertiFri.P3.Pruned CertiFri.PcsRbr
open CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3 CertiFri.Qrom CertiFri.P3.KeyChecked
open CertiFri.Exec.Transcript (answer)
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
open IxCCAiur.IxVM.Wire (DigestWords)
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

universe u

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

private theorem withFixedCommit_systemWithMaxLogDegree {F D : Type} (sys : System F D)
    (cap : ℕ) (d : D) :
    (systemWithMaxLogDegree sys cap).withFixedCommit d =
      systemWithMaxLogDegree (sys.withFixedCommit d) cap := rfl

private theorem firstMessage_systemWithMaxLogDegree {F EF D InputProof CommitProof : Type}
    [FieldOps F] (sys : System F D) (cap : ℕ)
    (proof : Proof F EF D InputProof CommitProof) (claims : Array (Array F)) :
    firstMessage (systemWithMaxLogDegree sys cap) proof claims =
      firstMessage sys proof claims := rfl

private theorem nextMsgTensorMulti_systemWithMaxLogDegree {F EF D K : Type}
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

private theorem oneShardStatementHoldsFieldFixedBaseZk_systemWithMaxLogDegree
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
    cases CertiFri.P3.Wire.decodeClaims claimsBytes with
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
      ∀ d ∈ (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
        k.compactShape claimsBytes compactBytes).proof.logDegrees, d ≤ cap := by
  unfold verifyCompactZkSpongeAcceptsWithCap at hacc
  rw [hdec] at hacc
  cases hp : decodeCompactV6Zk k.compactShape compactBytes with
  | none => simp [hp] at hacc
  | some p =>
    simp only [hp, Bool.and_eq_true] at hacc
    refine ⟨hacc.2, ?_⟩
    unfold CertiFri.P3.CompactZkTransfer.compactZkSingleOf
    rw [hp]
    cases CertiFri.P3.Wire.decodeClaims claimsBytes with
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

private theorem shapeOkWeak_withMaxLogDegree_of_shapeOk {F EF D InputProof CommitProof : Type}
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

private theorem verifyTensorMultiArityPrunedSpongeAcceptsZk_withMaxLogDegree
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

private theorem oneShardStatementHoldsFieldBase_of_withMaxLogDegree_le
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

private theorem compInDomain_concreteEncQuery_mono_shipped {fslots slots width : ℕ}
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

private theorem fullCap_qrom_bound_61_5_shared_aux {Q Nv NT NT_aux : ℕ} {cardY : ℝ}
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

private theorem qrom64_bound_7_8_shared_aux {εmax : ℝ} {Q Nv NT NT_aux : ℕ} {cardY : ℝ}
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
    pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk := by
  unfold outerPreset at hpre
  split at hpre <;> cases hpre
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end SharedHelpers

/-! ### 1A. Transparent 1-Shard `OuterCompact` Dominating-Domain `FieldPlainBase` QRO Engine -/

section PrivateSingleHelpers

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [FieldOps EF] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq EF] in
private theorem claimValues_size_eq_of_widthsUniform_s {claims : Array (CommitmentOpening EF D_dig)}
    (hwu : widthsUniform claims = true) :
    (claimValues claims).size =
      ((claimShape claims).flatten.map fun ms => ms.numPoints * ms.width).sum := by
  simp only [widthsUniform, Array.all_eq_true] at hwu
  unfold claimValues claimShape
  rw [List.size_toArray, List.length_flatMap, List.map_flatten, List.sum_flatten]
  simp only [List.map_map, Function.comp_def]
  have hlist : ∀ (cs : List (CommitmentOpening EF D_dig)),
      (∀ c ∈ cs, ∀ m ∈ c.matrices.toList, ∀ p ∈ m.points.toList, p.values.size = claimedWidth m) →
      (cs.map fun c => (c.matrices.toList.flatMap fun m =>
        m.points.toList.flatMap (·.values.toList)).length).sum =
      (cs.map fun c => (c.matrices.toList.map fun m => m.points.size * claimedWidth m).sum).sum := by
    intro cs hcs
    congr 1
    refine List.map_congr_left fun c hc => ?_
    rw [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    rw [List.length_flatMap]
    have hpts : ∀ (ps : List (PointOpening EF)),
        (∀ p ∈ ps, p.values.size = claimedWidth m) →
        (ps.map fun p => p.values.size).sum = ps.length * claimedWidth m := by
      intro ps hps
      induction ps with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        rw [hps p List.mem_cons_self, ih fun q hq => hps q (List.mem_cons_of_mem p hq)]
        omega
    simpa [Array.length_toList] using hpts m.points.toList (hcs c hc m hm)
  exact hlist claims.toList fun c hc m hm p hp => by
    obtain ⟨ic, hic, rfl⟩ := List.mem_iff_getElem.mp hc
    have hic' : ic < claims.size := by simpa using hic
    obtain ⟨im, him, rfl⟩ := List.mem_iff_getElem.mp hm
    have him' : im < claims[ic].matrices.size := by simpa using him
    obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hp
    have hip' : ip < claims[ic].matrices[im].points.size := by simpa using hip
    exact beq_iff_eq.mp (hwu ic hic' im him' ip hip')


end PrivateSingleHelpers

section UnprunedSingleCongr

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D_dig] in
private theorem fsTranscriptA_eq_of_outcome_deriveSpongeA_s
    (s₀ : D_dig)
    (next : ∀ i, Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) i →
      RawMsg F EF D_dig)
    (digCap : ℕ → ℕ) (k r : ℕ) (hr : deriveSpongeQueries digCap k ≤ r)
    {l₀ l' : Log (STAnsSponge F EF D_dig K fslots slots width)}
    {sc : SpongeChain F EF D_dig K fslots slots width}
    {t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) k}
    (hder : Outcome (deriveSpongeA s₀ next digCap k) l₀ (some (sc, t)) l')
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hf₁ : ∀ x y, l'.dlookup x = some y → f₁ x = y)
    (hf₂ : ∀ x y, l'.dlookup x = some y → f₂ x = y) :
    fsTranscriptA (spongeToFS s₀ f₁) next k = fsTranscriptA (spongeToFS s₀ f₂) next k := by
  have h1 := (outcome_deriveSpongeA (l_fin := l') (r := r) f₁ hder hf₁ hr).2.2.1
  have h2 := (outcome_deriveSpongeA (l_fin := l') (r := r) f₂ hder hf₂ hr).2.2.1
  exact h1.symm.trans h2

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem answer_eq_of_fsTranscriptA_eq_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    {next : ∀ i, Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) i →
      RawMsg F EF D_dig}
    {k : ℕ} (heq : fsTranscriptA f₁ next k = fsTranscriptA f₂ next k) :
    (∀ j < k, next j (fsTranscriptA f₁ next j) = next j (fsTranscriptA f₂ next j)) ∧
    (∀ j < k, answer f₁ (fun i => next i (fsTranscriptA f₁ next i)) j =
      answer f₂ (fun i => next i (fsTranscriptA f₂ next i)) j) ∧
    (∀ j < k, answer f₁ (fun i => next i (fsTranscriptA f₁ next i)) j =
      answer f₂ (fun i => next i (fsTranscriptA f₁ next i)) j) := by
  have hmsg : ∀ j < k, next j (fsTranscriptA f₁ next j) = next j (fsTranscriptA f₂ next j) := by
    intro j hj
    have h1 := getElem?_msgs_fsTranscriptA_S f₁ next hj
    have h2 := getElem?_msgs_fsTranscriptA_S f₂ next hj
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hans : ∀ j < k, answer f₁ (fun i => next i (fsTranscriptA f₁ next i)) j =
      answer f₂ (fun i => next i (fsTranscriptA f₂ next i)) j := by
    intro j hj
    rw [← tAnsAt_chalsOf_fsTranscriptA_S f₁ next hj, ← tAnsAt_chalsOf_fsTranscriptA_S f₂ next hj, heq]
  have hfst : ∀ j ≤ k, fsTranscript f₂ (fun i => next i (fsTranscriptA f₂ next i)) j =
      fsTranscript f₂ (fun i => next i (fsTranscriptA f₁ next i)) j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := hmsg j (Nat.lt_of_succ_le hj)
      simp only [fsTranscript]
      rw [h1, ← h2]
  have hans1 : ∀ j < k, answer f₁ (fun i => next i (fsTranscriptA f₁ next i)) j =
      answer f₂ (fun i => next i (fsTranscriptA f₁ next i)) j := by
    intro j hj
    rw [hans j hj]
    unfold answer
    dsimp only
    rw [hfst j (Nat.le_of_lt hj), ← hmsg j hj]
  exact ⟨hmsg, hans, hans1⟩

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleExt_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb)
    (hans : answer f₁ ms i = answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleExt s = (uChallengerTensor f₂ m).sampleExt s := by
  have h1 := (h.sampleExt f₁ m).1
  have h2 := (h.sampleExt f₂ m).1
  refine Prod.ext ?_ rfl
  rw [h1, h2, hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleBits_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb) (b : ℕ)
    (hans : answer f₁ ms i = answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleBits s b = (uChallengerTensor f₂ m).sampleBits s b := by
  have h1 := (h.sampleBits f₁ m b).1
  have h2 := (h.sampleBits f₂ m b).1
  refine Prod.ext ?_ rfl
  rw [h1, h2, hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleExtMany_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig} :
    ∀ (cnt : ℕ) {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool},
      UAtTensor ms s i (ms i) sq nf nb →
      answer f₁ ms i = answer f₂ ms i →
      sampleExtMany (uChallengerTensor f₁ m) cnt s = sampleExtMany (uChallengerTensor f₂ m) cnt s
  | 0, _, _, _, _, _, _, _ => rfl
  | cnt + 1, s, i, nf, nb, sq, h, hans => by
      unfold sampleExtMany
      rw [uChallengerTensor_sampleExt_congr_s m h hans]
      have h' := (h.sampleExt f₂ m).2
      rcases hstep : (uChallengerTensor f₂ m).sampleExt s with ⟨r, s'⟩
      rw [hstep] at h'
      dsimp only
      rw [uChallengerTensor_sampleExtMany_congr_s m cnt h' hans]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_checkWitness_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i : ℕ} {cur : RawMsg F EF D_dig}
    (h : UAtTensor ms s i cur false 0 0) (b : ℕ) (w : F)
    (hms : ms i = cur ++ if b = 0 then [] else [.base w])
    (hans : answer f₁ ms i = answer f₂ ms i) :
    (uChallengerTensor f₁ m).checkWitness s b w = (uChallengerTensor f₂ m).checkWitness s b w := by
  by_cases hb : b = 0
  · simp only [Challenger.checkWitness, hb, ↓reduceIte]; rfl
  · rw [ite_eq_right hb] at hms
    have h' := h.observe f₁ m (.base w)
    rw [← hms] at h'
    have hobs_eq : (uChallengerTensor f₁ m).observe s (.base w) =
        (uChallengerTensor f₂ m).observe s (.base w) := rfl
    have hsb := uChallengerTensor_sampleBits_congr_s m h' b hans
    unfold Challenger.checkWitness
    simp only [hb, ↓reduceIte, hobs_eq] at hsb ⊢
    change (true && ((uChallengerTensor f₁ m).sampleBits _ b).1 == 0,
        ((uChallengerTensor f₁ m).sampleBits _ b).2) =
      (true && ((uChallengerTensor f₂ m).sampleBits _ b).1 == 0,
        ((uChallengerTensor f₂ m).sampleBits _ b).2)
    rw [hsb]

omit [TwoAdicOps F] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig]
  [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_sampleIndices_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    {s : UStateTensor F EF D_dig} {i nf nb : ℕ} {sq : Bool}
    (h : UAtTensor ms s i (ms i) sq nf nb) (b count : ℕ)
    (hans : answer f₁ ms i = answer f₂ ms i) :
    (uChallengerTensor f₁ m).sampleIndices b count s =
      (uChallengerTensor f₂ m).sampleIndices b count s := by
  rw [h.sampleIndices f₁ m b count, h.sampleIndices f₂ m b count, hans]

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_commitPhase_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (cpb : ℕ) (commits : Array D_dig) (witnesses : Array F) (i₀ : ℕ) :
    ∀ (r : ℕ) {s : UStateTensor F EF D_dig} {nf nb : ℕ},
      UAtTensor ms s i₀ (ms i₀) true nf nb →
      (∀ i < r, ms (i₀ + 1 + i) = .digest (commits.getD i default) ::
        (if cpb = 0 then [] else [.base (witnesses.getD i 0)])) →
      (∀ i < r, answer f₁ ms (i₀ + 1 + i) = answer f₂ ms (i₀ + 1 + i)) →
      commitPhase (uChallengerTensor f₁ m) cpb commits witnesses r s =
        commitPhase (uChallengerTensor f₂ m) cpb commits witnesses r s
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, s, nf, nb, h, hms, hans => by
      have hih := uChallengerTensor_commitPhase_congr_s m cpb commits witnesses i₀ r h
        (fun i hi => hms i (Nat.lt_succ_of_lt hi))
        (fun i hi => hans i (Nat.lt_succ_of_lt hi))
      obtain ⟨_, _, nf', nb', hs⟩ :=
        commitPhase_ufreeTensor f₂ m cpb commits witnesses r i₀
          (fun i hi => hms i (Nat.lt_succ_of_lt hi)) h
      have e : i₀ + r + 1 = i₀ + 1 + r := Nat.add_right_comm i₀ r 1
      have h1 := hs.observe_next f₂ m (.digest (commits.getD r default))
      rw [e] at h1
      have hcw := uChallengerTensor_checkWitness_congr_s m h1 cpb (witnesses.getD r 0)
        (hms r (Nat.lt_succ_self r)) (hans r (Nat.lt_succ_self r))
      have h2 := (h1.checkWitness f₂ m cpb (witnesses.getD r 0) (hms r (Nat.lt_succ_self r))).2
      have hse := uChallengerTensor_sampleExt_congr_s m h2 (hans r (Nat.lt_succ_self r))
      unfold commitPhase
      rw [hih]
      change let prev := commitPhase (uChallengerTensor f₂ m) cpb commits witnesses r s
        let s' := (uChallengerTensor f₂ m).observe prev.2.2 (.digest (commits.getD r default))
        let pow := (uChallengerTensor f₁ m).checkWitness s' cpb (witnesses.getD r 0)
        let beta := (uChallengerTensor f₁ m).sampleExt pow.2
        (prev.1.push beta.1, prev.2.1 && pow.1, beta.2) = _
      dsimp only
      rw [hcw, hse]

omit [TwoAdicOps F] [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem uChallengerTensor_transcriptTailMulti_congr_s
    {f₁ f₂ : ∀ x, STAns F EF D_dig K fslots slots width x}
    (m : FieldModel F EF K) {ms : ℕ → RawMsg F EF D_dig}
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    {InputProof CommitProof : Type} (proof : FriProof F EF D_dig InputProof CommitProof)
    (i₀ : ℕ) {s : UStateTensor F EF D_dig}
    (h : UAtTensor ms s i₀ (ms i₀) false 0 0)
    (hpos : 0 < tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
    (hmC : ∀ i < arities.length,
      ms (i₀ + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hmF : ms (i₀ + 1 + arities.length) =
      finalMessageMulti arities proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (hfinal : proof.finalPoly.size ≠ 0)
    (hans : ∀ j ≤ arities.length + 1, answer f₁ ms (i₀ + j) = answer f₂ ms (i₀ + j)) :
    transcriptTailTensorMulti (uChallengerTensor f₁ m) s params shape arities proof =
      transcriptTailTensorMulti (uChallengerTensor f₂ m) s params shape arities proof := by
  have hsched : TensorSchedule.sample (uChallengerTensor f₁ m) s (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) =
      TensorSchedule.sample (uChallengerTensor f₂ m) s (maxWidth shape)
        (maxOpeningsPerHeight params.logBlowup shape) := by
    unfold TensorSchedule.sample; dsimp only
    rw [uChallengerTensor_sampleExtMany_congr_s m (tensorNumChallenges (maxWidth shape))
      h (by simpa using hans 0 (Nat.zero_le _))]
    have hs1 := (h.sampleExtMany f₂ m (tensorNumChallenges (maxWidth shape))).2
    rw [uChallengerTensor_sampleExtMany_congr_s m
      (tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
      hs1 (by simpa using hans 0 (Nat.zero_le _))]
  obtain ⟨_, _, _, _, h1⟩ :=
    tensorSchedule_ufreeTensor f₂ m (maxWidth shape)
      (maxOpeningsPerHeight params.logBlowup shape) i₀ hpos h
  have hcom := uChallengerTensor_commitPhase_congr_s (f₁ := f₁) (f₂ := f₂) m params.commitPowBits
    proof.commitPhaseCommits proof.commitPowWitnesses i₀ arities.length h1 hmC
    (fun i hi => by rw [show i₀ + 1 + i = i₀ + (i + 1) by omega]; exact hans (i + 1) (by omega))
  obtain ⟨_, _, nf, nb, h2⟩ :=
    commitPhase_ufreeTensor f₂ m params.commitPowBits proof.commitPhaseCommits
      proof.commitPowWitnesses arities.length i₀ hmC h1
  have hne : finalMessageMulti (F := F) (D := D_dig) arities proof.finalPoly ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [finalMessageMulti, List.length_append, List.length_map, Array.length_toList,
      List.length_nil] at hlen
    omega
  have e : i₀ + arities.length + 1 = i₀ + 1 + arities.length :=
    Nat.add_right_comm i₀ arities.length 1
  have h3 := h2.observeAll_next f₂ m hne
  rw [e] at h3
  have hansF : answer f₁ ms (i₀ + 1 + arities.length) = answer f₂ ms (i₀ + 1 + arities.length) := by
    have := hans (arities.length + 1) le_rfl
    rwa [show i₀ + (arities.length + 1) = i₀ + 1 + arities.length by omega] at this
  have hcw := uChallengerTensor_checkWitness_congr_s m h3 params.queryPowBits proof.queryPowWitness
    hmF hansF
  have h4 := (h3.checkWitness f₂ m params.queryPowBits proof.queryPowWitness hmF).2
  have hidx := uChallengerTensor_sampleIndices_congr_s m h4 (logMaxHeight params.logBlowup shape)
    params.numQueries hansF
  unfold transcriptTailTensorMulti; dsimp only
  rw [hsched, hcom]
  have hobsAll_eq : ∀ s' l', (uChallengerTensor f₁ m).observeAll s' l' =
      (uChallengerTensor f₂ m).observeAll s' l' := fun _ _ => rfl
  simp only [hobsAll_eq] at hcw ⊢
  rw [hcw, hidx]

omit [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem verifyWithTensor_multi_input_of_run_s {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.MultiProof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : PcsRbr.TensorChal K W Mopen} {βM : ℕ → K} {idxM : Fin P.queries → ℕ}
    {g : ∀ x, HashOnlyAnswer K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT βM
      idxM).run g = true) :
    ∀ b : Fin P.batches,
      Merkle.verifyOpenings (hasherOf g) ((msg 0).inputRoots b) (P.dims b)
        (Array.ofFn fun k => idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn (pf.inputRows b)) (Array.ofFn (pf.inputPaths b)) = true := by
  rw [Compiled.MultiParams.run_verifyWithTensor] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact fun b => h.1.1 b (List.mem_finRange b)

omit [Inhabited D_dig] [DecidableEq F] [DecidableEq EF] in
private theorem verifyWithTensor_multi_commit_of_run_s {P : Compiled.MultiParams K} {W Mopen : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin Mopen × Fin W}
    {pf : Compiled.MultiProof K D_dig P.batches P.queries}
    {msg : ℕ → Compiled.Msg K D_dig P.batches}
    {rT : PcsRbr.TensorChal K W Mopen} {βM : ℕ → K} {idxM : Fin P.queries → ℕ}
    {g : ∀ x, HashOnlyAnswer K D_dig x}
    (h : (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen coord pf msg rT βM
      idxM).run g = true) :
    ∀ i < P.rounds,
      Merkle.verifyOpenings (hasherOf g) (msg (i + 1)).commitRoot (P.commitDims i)
        (Array.ofFn fun k => idxM k >>> P.cum (i + 1))
        (Array.ofFn fun k => #[P.encRow (P.commitRowTensor W Mopen coord pf (msg 0) rT βM (idxM k) k i)])
        (Array.ofFn (pf.commitPaths i)) = true := by
  rw [Compiled.MultiParams.run_verifyWithTensor] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact fun i hi => h.2 i (List.mem_range.mpr hi)

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Transfer `inputChecks` on an UNPRUNED `merkleMmcs` proof from `f₁` to `f₂` given
`P.verifyWithTensor` running to `true` on `f₂`. -/
private theorem inputChecks_merkle_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (ζ : EF) (ch : TensorChallenges EF)
    (idxM : Fin sys.fri.numQueries → ℕ)
    (msg0 : Compiled.Msg K D_dig (starkShape sys M.extData.d proof.active proof.logDegrees).length)
    (hmsg0 : msg0 = viewMulti M.toFieldModel sys.fri
      (starkShape sys M.extData.d proof.active proof.logDegrees)
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      (messagesMulti sys.fri (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        ((openingClaims sys proof ζ).map (·.commitment))
        (claimPoints (openingClaims sys proof ζ))
        (claimValues (openingClaims sys proof ζ)) proof.openingProof 0))
    (hidxM : ∀ k, idxM k = ch.indices.getD k.val 0)
    (hin₁ : Fri.inputChecks (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
      ((openingClaims sys proof ζ).map (·.commitment))
      proof.openingProof.inputOpenings ch.indices = true)
    (hverIn₂ : ∀ b : Fin (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).batches,
      Merkle.verifyOpenings (hasherOf (spongeToFS s₀ f₂)) (msg0.inputRoots b)
        ((modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).dims b)
        (Array.ofFn fun k => idxM k >>>
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d proof.active proof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).n -
            Merkle.maxLogHeight ((modelParamsMulti M.toFieldModel sys.fri
              (starkShape sys M.extData.d proof.active proof.logDegrees)
              (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
              (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
              (scheduleOfShape_sum_le hcap)).dims b).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          proof.openingProof).inputRows b))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          proof.openingProof).inputPaths b)) = true) :
    Fri.inputChecks (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
      ((openingClaims sys proof ζ).map (·.commitment))
      proof.openingProof.inputOpenings ch.indices = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  refine Exec.CompletenessChecks.inputChecks_of_open
    (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂))) fun b hb => ?_
  have hbP : b < P.batches := hb
  simp only [Fri.inputChecks, List.all_eq_true, List.mem_range] at hin₁
  have hb1 := hin₁ b hb
  split at hb1
  · next root o hroot ho =>
    obtain ⟨hrowsSz, hpathsSz⟩ := Exec.Checks.size_of_verifyOpenings hb1
    rw [Array.size_ofFn] at hrowsSz hpathsSz
    have ho' : proof.openingProof.inputOpenings[b]? = some o := ho
    have hidx_eq : (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList)) =
        (Array.ofFn (n := sys.fri.numQueries) fun k =>
          ch.indices.getD k.val 0 >>>
            (logMaxHeight sys.fri.logBlowup shape -
              Merkle.maxLogHeight (batchDims sys.fri.logBlowup (shape.getD b [])).toList)) := by
      congr 1; funext k; rw [hidxM k]; rfl
    have hroot_eq : msg0.inputRoots ⟨b, hbP⟩ = root := by
      rw [hmsg0]
      simp only [viewMulti, messagesMulti, ite_true, Exec.Checks.digestsIn_firstMessage,
        List.getD_eq_getElem?_getD, Array.getElem?_toList, hroot, Option.getD_some]
    have hrowsEq : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).inputRows ⟨b, hbP⟩) =
        o.openedValues.map fun r => r.map fun row => row.map M.base.toModel := by
      refine Array.ext (by simp [hrowsSz]) fun t h1 h2 => ?_
      have ht : t < o.openedValues.size := by rw [Array.size_ofFn] at h1; omega
      simp only [Array.getElem_ofFn, Array.getElem_map, modelProofMulti, queryRows]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ho']
      dsimp only [Option.map, Option.getD]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht]
      rfl
    have hpathsEq : Array.ofFn
          ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).inputPaths ⟨b, hbP⟩) =
        o.openingProof := by
      refine Array.ext (by simp [hpathsSz]) fun t h1 h2 => ?_
      simp only [Array.getElem_ofFn, modelProofMulti, ho']
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    have hver_b : Merkle.verifyOpenings (hasherOf fFS₂) (msg0.inputRoots ⟨b, hbP⟩) (P.dims ⟨b, hbP⟩)
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims ⟨b, hbP⟩).toList))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).inputRows ⟨b, hbP⟩))
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).inputPaths ⟨b, hbP⟩)) = true :=
      hverIn₂ ⟨b, hbP⟩
    rw [hroot_eq, hrowsEq, hpathsEq, hidx_eq] at hver_b
    refine ⟨root, o, hroot, ho, ?_⟩
    exact (Exec.Checks.verifyOpenings_inputHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
      hver_b
  · exact absurd hb1 (by simp)

attribute [local irreducible] levelClaims in
omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Transfer `commitChecksMulti` on an UNPRUNED `merkleMmcs` proof from `f₁` to `f₂`. -/
private theorem commitChecksMulti_merkle_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (ζ : EF) (ch : TensorChallenges EF)
    (rT : TensorChal K (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (msgM : ℕ → Compiled.Msg K D_dig (starkShape sys M.extData.d proof.active proof.logDegrees).length)
    (hmsgM : ∀ j, msgM j = viewMulti M.toFieldModel sys.fri
      (starkShape sys M.extData.d proof.active proof.logDegrees)
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      (messagesMulti sys.fri (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        ((openingClaims sys proof ζ).map (·.commitment))
        (claimPoints (openingClaims sys proof ζ))
        (claimValues (openingClaims sys proof ζ)) proof.openingProof j))
    (hfs : Fri.shapeOkMultiArity (F := F)
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
      ((openingClaims sys proof ζ).map (·.commitment))
      (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
      proof.openingProof = true)
    (hag : AgreesTensorMulti M.toFieldModel sys.fri
      (starkShape sys M.extData.d proof.active proof.logDegrees)
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      ((openingClaims sys proof ζ).map (·.commitment))
      (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
      proof.openingProof ch msgM rT βM idxM)
    (hok_all : ∀ k : Fin sys.fri.numQueries,
      (queryResultTensorMulti (F := F) sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
        proof.openingProof ch k.val).ok = true)
    (hcom₁ : commitChecksMulti (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₁))))
      sys.fri.numQueries
      (logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees))
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      proof.openingProof.commitPhaseCommits proof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensorMulti (F := F) sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
          proof.openingProof ch k.val).map (·.rows)) = true)
    (hverCom₂ : ∀ i < (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds,
      Merkle.verifyOpenings (hasherOf (spongeToFS s₀ f₂)) (msgM (i + 1)).commitRoot
        ((modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).commitDims i)
        (Array.ofFn fun k => idxM k >>>
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d proof.active proof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).cum (i + 1)))
        (Array.ofFn fun k => #[(modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).encRow
          ((modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d proof.active proof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).commitRowTensor
            (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
            (maxOpeningsPerHeight sys.fri.logBlowup
              (starkShape sys M.extData.d proof.active proof.logDegrees))
            (tensorCoordMulti sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
              (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)))
            (modelProofMulti M.toFieldModel sys.fri
              (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
            (msgM 0) rT βM (idxM k) k i)])
        (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          proof.openingProof).commitPaths i)) = true) :
    commitChecksMulti (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f₂))))
      sys.fri.numQueries
      (logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees))
      (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      proof.openingProof.commitPhaseCommits proof.openingProof.commitPhaseOpenings ch.indices
      ((Array.ofFn fun k : Fin sys.fri.numQueries =>
        queryResultTensorMulti (F := F) sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
          proof.openingProof ch k.val).map (·.rows)) = true := by
  let fFS₂ := spongeToFS s₀ f₂
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  simp only [commitChecksMulti, List.all_eq_true, List.mem_range] at hcom₁ ⊢
  intro i hi
  have hiP : i < P.rounds := hi
  have hi1 := hcom₁ i hi
  split at hi1
  · next root o hroot ho =>
    split
    · next root' o' hroot' ho'' =>
      rcases Option.some.inj (hroot.symm.trans hroot') with rfl
      rcases Option.some.inj (ho.symm.trans ho'') with rfl
      have ho' : proof.openingProof.commitPhaseOpenings[i]? = some o := ho
      obtain ⟨_, hpathsSz⟩ := Exec.Checks.size_of_verifyOpenings hi1
      rw [Array.size_ofFn] at hpathsSz
      have hroot_eq : (msgM (i + 1)).commitRoot = root := by
        rw [hmsgM (i + 1)]
        simp only [viewMulti, messagesMulti, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.succ_le_iff.mpr hi, Nat.add_sub_cancel]
        simp only [List.getD_eq_getElem?_getD, digestsIn, List.filterMap, Array.getD_eq_getD_getElem?,
          hroot, Option.getD_some, List.getElem?_cons_zero]
      have hidx_eq : (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1)) =
          (Array.ofFn fun k : Fin sys.fri.numQueries =>
            ch.indices.getD k.val 0 >>> cumLogArity arities (i + 1)) := by
        congr 1; funext k; rw [hag.index k]; rfl
      have ha_eq : arities.getD i 1 = P.logArity i := by
        dsimp only [P, modelParamsMulti, Compiled.MultiParams.logArity]
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
      have hdims_eq : #[Dimensions.mk (2 ^ arities.getD i 1)
          (logMaxHeight sys.fri.logBlowup shape - cumLogArity arities (i + 1))].map
            (scaleWidth M.leafWidth) = P.commitDims i := by
        rw [ha_eq]
        simp only [List.map_toArray, List.map_cons, List.map_nil, scaleWidth]
        rfl
      have hrows_eq :
          (Array.ofFn (n := sys.fri.numQueries) fun k =>
            #[(queryResultTensorMulti (F := F) sys.fri shape arities
              (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
              proof.openingProof ch k.val).rows.getD i #[]]).map
            (fun r => r.map fun row => Compiled.encRow M.leafEnc (row.map M.ext.toModel)) =
          Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
              (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
              (msgM 0) rT βM (idxM k) k i)] := by
        refine Array.ext (by simp [P, modelParamsMulti]) fun k hk1 hk2 => ?_
        have hkP : k < P.queries := by rw [Array.size_map, Array.size_ofFn] at hk1; exact hk1
        simp only [Array.getElem_map, Array.getElem_ofFn]
        have hqr := rows_queryResultTensorMulti M.toFieldModel sys.fri shape arities
          (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap) hfs hag ⟨k, hkP⟩ (hok_all ⟨k, hkP⟩) hi
        have hmap1 : ∀ (x : Array EF),
            Array.map (fun row => Compiled.encRow M.leafEnc (Array.map M.ext.toModel row)) #[x] =
              #[Compiled.encRow M.leafEnc (Array.map M.ext.toModel x)] := fun x => by simp
        rw [hmap1]
        exact congrArg (fun x => #[Compiled.encRow M.leafEnc x]) hqr
      have hpaths_eq : Array.ofFn
            ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).commitPaths i) =
          o.openingProof := by
        refine Array.ext (by simp [hpathsSz]) fun t h1 h2 => ?_
        simp only [Array.getElem_ofFn, modelProofMulti, ho']
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
      have hver_i : Merkle.verifyOpenings (hasherOf fFS₂) (msgM (i + 1)).commitRoot
          (P.commitDims i)
          (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
              (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
              (msgM 0) rT βM (idxM k) k i)])
          (Array.ofFn ((modelProofMulti M.toFieldModel sys.fri shape proof.openingProof).commitPaths i)) =
          true := hverCom₂ i hiP
      rw [hroot_eq, ← hdims_eq, hidx_eq, ← hrows_eq, hpaths_eq] at hver_i
      have hrows_simp :
          (Array.ofFn (n := sys.fri.numQueries) fun t =>
            #[(((Array.ofFn fun k : Fin sys.fri.numQueries =>
                queryResultTensorMulti (F := F) sys.fri shape arities
                  (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
                  proof.openingProof ch k.val).map (·.rows)).getD t.val []).getD i #[]]) =
          (Array.ofFn (n := sys.fri.numQueries) fun k =>
            #[(queryResultTensorMulti (F := F) sys.fri shape arities
                (claimPoints (openingClaims sys proof ζ)) (claimValues (openingClaims sys proof ζ))
                proof.openingProof ch k.val).rows.getD i #[]]) := by
        congr 1; funext t; simp only [Exec.Checks.getD_map_ofFn]
      dsimp only [merkleMmcs]
      rw [hrows_simp]
      exact (Exec.Checks.verifyOpenings_friHasher M.toFieldModel (hasherOf fFS₂) _ _ _ _ _).trans
        hver_i
    · next hne => exact absurd ho (hne root o hroot)
  · exact absurd hi1 (by simp)

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper 1: `lookupChallenges` and `mainChallenges` congruence + derived transcript facts. -/
private theorem lookupAndMain_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (inPaths comPaths : Array (Array (List D_dig))) (m0 : RawMsg F EF D_dig)
    {R : ℕ}
    (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (4 + (R + 2)))
    (htl₁ : t = fsTranscriptA (spongeToFS s₀ f₁)
      (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 []) (4 + (R + 2)))
    (htl₂ : t = fsTranscriptA (spongeToFS s₀ f₂)
      (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 []) (4 + (R + 2))) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths #[] #[]) m0 []
    let ms₁ := fun j => next0 j (fsTranscriptA fFS₁ next0 j)
    let proof := pproof.withPaths inPaths comPaths
    let lc₁ := lookupChallenges (uChallengerTensor fFS₁ M.toFieldModel)
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0)
    let lc₂ := lookupChallenges (uChallengerTensor fFS₂ M.toFieldModel)
      ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)
    let mc₁ := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc₁.2.2 proof
    let mc₂ := mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) lc₁.2.2 proof
    lc₁ = lc₂ ∧ mc₁ = mc₂ ∧
      mc₁.zeta = Function.surjInv M.surj (answer fFS₁ ms₁ 3).field ∧
      mc₁.zeta = rep M (tFieldAt (chalsOf t) 3) ∧
      UAtTensor ms₁ mc₁.state 3 (ms₁ 3) true 1 0 ∧
      (∀ j < 4 + (R + 2), tAnsAt (chalsOf t) j = answer fFS₁ ms₁ j) ∧
      (∀ j < 4 + (R + 2), answer fFS₁ ms₁ j = answer fFS₂ ms₁ j) ∧
      (∀ j, tLastField (fsTranscriptA fFS₁ next0 (j + 1)) = (answer fFS₁ ms₁ j).field) := by
  set fFS₁ := spongeToFS s₀ f₁
  set fFS₂ := spongeToFS s₀ f₂
  set next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
    M sys (pproof.withPaths #[] #[]) m0 []
  set ms₁ := fun j => next0 j (fsTranscriptA fFS₁ next0 j)
  let proof := pproof.withPaths inPaths comPaths
  have a0₁ : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0)
      0 m0 false 0 0 := UAtTensor.init.observeAll fFS₁ M.toFieldModel m0
  have hβ0₁ := (UAtTensor.sampleExt_zero fFS₁ M.toFieldModel a0₁).1
  obtain ⟨_, hγ₁, hs₁⟩ := lookupChallenges_ufreeTensor M fFS₁ m0 (ms := ms₁) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0₁.symm)
  have htr_eq : fsTranscriptA fFS₁ next0 (4 + (R + 2)) =
      fsTranscriptA fFS₂ next0 (4 + (R + 2)) := htl₁.symm.trans htl₂
  obtain ⟨_, _, hans_ms1⟩ := answer_eq_of_fsTranscriptA_eq_s htr_eq
  have hlast₁ : ∀ j, tLastField (fsTranscriptA fFS₁ next0 (j + 1)) = (answer fFS₁ ms₁ j).field :=
    fun j => by
      show UTensorAns.field (fFS₁ (.chal (fsTranscriptA fFS₁ next0 j)
          (next0 j (fsTranscriptA fFS₁ next0 j)))) =
        UTensorAns.field (fFS₁ (.chal (fsTranscript fFS₁ ms₁ j)
          (next0 j (fsTranscriptA fFS₁ next0 j))))
      rw [← fsTranscriptA_eq_fsTranscript]
  have hta : ∀ j < 4 + (R + 2), tAnsAt (chalsOf t) j = answer fFS₁ ms₁ j := by
    have hlen_ch : ∀ {n : ℕ}
        (tr : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) n),
        (chalsOf tr).length = n := by
      intro n tr; induction tr with
      | nil => rfl
      | snoc _ _ _ ih => show (chalsOf _ ++ [_]).length = _; rw [List.length_append, ih, List.length_singleton]
    have hch_at : ∀ n (k : ℕ), k < n →
        tAnsAt (chalsOf (fsTranscript fFS₁ ms₁ n)) k = answer fFS₁ ms₁ k := by
      intro n; induction n with
      | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
      | succ n ih =>
        intro k hk
        show ((chalsOf (fsTranscript fFS₁ ms₁ n) ++ [answer fFS₁ ms₁ n])[k]?).getD _ = answer fFS₁ ms₁ k
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
        · rw [List.getElem?_append_left (by rw [hlen_ch]; exact hlt)]; exact ih k hlt
        · subst hEq
          have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript fFS₁ ms₁ k))
            (a := answer fFS₁ ms₁ k)
          rw [hlen_ch] at heq; rw [heq]; rfl
    intro j hj
    rw [htl₁, fsTranscriptA_eq_fsTranscript fFS₁ next0 _]
    exact hch_at _ j hj
  have hlc_eq : lookupChallenges (uChallengerTensor fFS₁ M.toFieldModel)
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0) =
    lookupChallenges (uChallengerTensor fFS₂ M.toFieldModel)
      ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0) := by
    have hobs : (uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0 =
        (uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0 := rfl
    have hse0 := uChallengerTensor_sampleExt_congr_s M.toFieldModel a0₁ (hans_ms1 0 (by omega))
    rw [hobs] at hse0
    have a0' := (a0₁.sampleExt_zero fFS₂ M.toFieldModel).2
    have hobs1 : (uChallengerTensor fFS₁ M.toFieldModel).observe
          ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).2
          (.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1) =
        (uChallengerTensor fFS₂ M.toFieldModel).observe
          ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).2
          (.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1) := rfl
    have a1 : UAtTensor ms₁ ((uChallengerTensor fFS₂ M.toFieldModel).observe
        ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).2
        (.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1))
        1 (ms₁ 1) false 0 0 := by
      have h1' := a0'.observe_next fFS₂ M.toFieldModel
        (.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1)
      have hms1_eq : ms₁ 1 = [.ext ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)).1] := by
        rw [← hse0, ← hobs]
        exact congrArg (fun x => [Observation.ext x]) hβ0₁.symm
      rw [← hms1_eq] at h1'
      exact h1'
    have hse1 := uChallengerTensor_sampleExt_congr_s M.toFieldModel a1 (hans_ms1 1 (by omega))
    dsimp only [lookupChallenges]
    rw [hobs, hse0, hobs1, hse1]
    rfl
  set lc := lookupChallenges (uChallengerTensor fFS₁ M.toFieldModel)
    ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0)
  have h2₁ : ms₁ 2 = .ext lc.2.1 :: ([] ++ secondMessage proof) := by
    show Observation.ext (rep M (tLastField (fsTranscriptA fFS₁ next0 2))) ::
      ([] ++ secondMessage (pproof.withPaths #[] #[])) = _
    dsimp only [Stark.rep]
    rw [hlast₁ 1, ← hγ₁]; rfl
  have ha2 : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll lc.2.2
      (secondMessage proof)) 2 (ms₁ 2) false 0 0 := by
    rw [h2₁]; exact hs₁.observeAll fFS₁ M.toFieldModel _
  obtain ⟨_, ha2'⟩ := ha2.sampleExt_zero fFS₁ M.toFieldModel
  have ha3 : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observe
      ((uChallengerTensor fFS₁ M.toFieldModel).sampleExt
        ((uChallengerTensor fFS₁ M.toFieldModel).observeAll lc.2.2 (secondMessage proof))).2
      (.digest proof.quotientCommit)) 3 (ms₁ 3) false 0 0 :=
    ha2'.observe_next fFS₁ M.toFieldModel _
  obtain ⟨hζ₁, ha3'⟩ := ha3.sampleExt_zero fFS₁ M.toFieldModel
  have hmc_eq : mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc.2.2 proof =
      mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) lc.2.2 proof := by
    have hobs2 : (uChallengerTensor fFS₁ M.toFieldModel).observeAll lc.2.2 (secondMessage proof) =
        (uChallengerTensor fFS₂ M.toFieldModel).observeAll lc.2.2 (secondMessage proof) := rfl
    have hse2 := uChallengerTensor_sampleExt_congr_s M.toFieldModel ha2 (hans_ms1 2 (by omega))
    rw [hobs2] at hse2
    have hobs3 : (uChallengerTensor fFS₁ M.toFieldModel).observe
          ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll lc.2.2 (secondMessage proof))).2
          (.digest proof.quotientCommit) =
        (uChallengerTensor fFS₂ M.toFieldModel).observe
          ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
            ((uChallengerTensor fFS₂ M.toFieldModel).observeAll lc.2.2 (secondMessage proof))).2
          (.digest proof.quotientCommit) := rfl
    have ha3_2 : UAtTensor ms₁ ((uChallengerTensor fFS₂ M.toFieldModel).observe
        ((uChallengerTensor fFS₂ M.toFieldModel).sampleExt
          ((uChallengerTensor fFS₂ M.toFieldModel).observeAll lc.2.2 (secondMessage proof))).2
        (.digest proof.quotientCommit)) 3 (ms₁ 3) false 0 0 := by
      rw [← hse2, ← hobs2]; exact ha3
    have hse3 := uChallengerTensor_sampleExt_congr_s M.toFieldModel ha3_2 (hans_ms1 3 (by omega))
    dsimp only [mainChallenges]
    rw [hobs2, hse2, hobs3, hse3]
  have hζ_t : (mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc.2.2 proof).zeta =
      rep M (tFieldAt (chalsOf t) 3) := by
    dsimp only [mainChallenges]
    show _ = rep M (tAnsAt (chalsOf t) 3).field
    rw [hζ₁, hta 3 (by omega)]; rfl
  exact ⟨hlc_eq, hmc_eq, hζ₁, hζ_t, ha3', hta, hans_ms1, hlast₁⟩

omit [DecidableEq K]
  [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper 2a: an accepted `shapeOk` + `widthsUniform` proof has nonempty `claimValues`. -/
private theorem claimValues_ne_nil_single
    (M : StarkModel F EF K) (sys : System F D_dig)
    {IP CP : Type} (proof : Proof F EF D_dig IP CP) (ζ : EF)
    (hshape : Stark.shapeOk sys proof = true)
    (hwu : widthsUniform (openingClaims sys proof ζ) = true) :
    (claimValues (openingClaims sys proof ζ)).toList.map
      (Observation.ext (F := F) (D := D_dig)) ≠ [] := by
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  have hsh : claimShape (openingClaims sys proof ζ) = shape := by
    rw [claimShape_openingClaims sys proof hshape ζ, ← M.degree_eq]
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  intro h0
  have hsz0 : (claimValues (openingClaims sys proof ζ)).size = 0 := by
    have h1 := congrArg List.length (List.map_eq_nil_iff.mp h0)
    simpa using h1
  have hsz_eq := claimValues_size_eq_of_widthsUniform_s hwu
  rw [hsz0, hsh] at hsz_eq
  cases hact : activeIndices proof.active with
  | nil => rw [hact] at hact_ne; simp at hact_ne
  | cons ci rest =>
    have hpos_q : 0 < (sys.circuits.getD ci default).quotientDegree * M.extData.d :=
      Nat.mul_pos (Nat.pos_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo _)) M.extData.d_pos
    have hmem_ms : MatrixShape.mk (proof.logDegrees.getD 0 0)
        ((sys.circuits.getD ci default).quotientDegree * M.extData.d) 1 ∈ shape.flatten := by
      refine List.mem_flatten.mpr ⟨traceShapes (activeIndices proof.active) proof.logDegrees
          (fun c => (sys.circuits.getD c default).quotientDegree * M.extData.d) 1, ?_, ?_⟩
      · unfold shape starkShape
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · rw [hact]; unfold traceShapes; simp [List.zipIdx_cons]
    have hle_sum : 1 * ((sys.circuits.getD ci default).quotientDegree * M.extData.d) ≤
        (shape.flatten.map fun ms => ms.numPoints * ms.width).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem_ms, rfl⟩)
    omega

attribute [local irreducible] levelClaims in
omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper 2b: `transcriptFromTensorMulti` congruence + `UAtTensor` at round 4. -/
private theorem transcript_eq_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (inPaths comPaths : Array (Array (List D_dig))) (m0 : RawMsg F EF D_dig)
    (hshape : Stark.shapeOk sys pproof = true)
    (ζ : EF) (st : UStateTensor F EF D_dig) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths #[] #[]) m0 []
    let ms₁ := fun j => next0 j (fsTranscriptA fFS₁ next0 j)
    let proof := pproof.withPaths inPaths comPaths
    let shape := starkShape sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let claims := openingClaims sys proof ζ
    let ch₁ := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st
      sys.fri shape arities (claimValues claims) proof.openingProof
    let ch₂ := transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) st
      sys.fri shape arities (claimValues claims) proof.openingProof
    ζ = Function.surjInv M.surj (answer fFS₁ ms₁ 3).field →
    UAtTensor ms₁ st 3 (ms₁ 3) true 1 0 →
    (∀ j < 4 + (arities.length + 2), answer fFS₁ ms₁ j = answer fFS₂ ms₁ j) →
    (∀ j, tLastField (fsTranscriptA fFS₁ next0 (j + 1)) = (answer fFS₁ ms₁ j).field) →
    widthsUniform claims = true →
    Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) proof.openingProof = true →
    ch₁ = ch₂ ∧
      UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
        ((claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig))))
        4 (ms₁ 4) false 0 0 ∧
      0 < tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) ∧
      (∀ i < arities.length,
        ms₁ (4 + 1 + i) = .digest (proof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (proof.openingProof.commitPowWitnesses.getD i 0)])) ∧
      ms₁ (4 + 1 + arities.length) =
        finalMessageMulti arities proof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness]) ∧
      proof.openingProof.finalPoly.size ≠ 0 := by
  intro fFS₁ fFS₂ next0 ms₁ proof shape arities claims ch₁ ch₂
    hζ_val ha3' hans_ms1 hlast₁ hwu₁ hfs
  have hshapeP : Stark.shapeOk sys proof = true := hshape
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshapeP
    simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hcv_ne : (claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig)) ≠ [] :=
    claimValues_ne_nil_single M sys proof ζ hshapeP hwu₁
  have ha4_0 := ha3'.observeAll_next fFS₁ M.toFieldModel hcv_ne
  have hms4 : ms₁ 4 = (claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig)) := by
    show (claimValues (openingClaims sys (pproof.withPaths #[] #[])
      (rep M (tLastField (fsTranscriptA fFS₁ next0 4))))).toList.map _ = _
    dsimp only [Stark.rep]
    rw [hlast₁ 3, ← hζ_val]; rfl
  have ha4 : UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
      ((claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig))))
      4 (ms₁ 4) false 0 0 :=
    ⟨ha4_0.round, ha4_0.hist, ha4_0.cur.trans hms4.symm, ha4_0.squeezed, ha4_0.nfields, ha4_0.nbits⟩
  have hpos : 0 < tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) :=
    pos_tensorChallenges_starkShape sys M.extData.d hact_ne proof.logDegrees
  have hfinal : proof.openingProof.finalPoly.size ≠ 0 := by
    have hfs' := hfs
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at hfs'
    rw [hfs'.1.1.2]; exact (Nat.two_pow_pos _).ne'
  have hmC : ∀ i < arities.length,
      ms₁ (4 + 1 + i) = .digest (proof.openingProof.commitPhaseCommits.getD i default) ::
        (if sys.fri.commitPowBits = 0 then []
          else [.base (proof.openingProof.commitPowWitnesses.getD i 0)]) := by
    intro i hi
    rw [show 4 + 1 + i = i + 5 by omega]
    show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof (i + 1) = _
    rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
      Nat.add_sub_cancel]; rfl
  have hmF : ms₁ (4 + 1 + arities.length) =
      finalMessageMulti arities proof.openingProof.finalPoly ++
        (if sys.fri.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness]) := by
    rw [show 4 + 1 + arities.length = arities.length + 5 by omega]
    show messagesMulti sys.fri arities #[] #[] #[] (pproof.withPaths #[] #[]).openingProof
      (arities.length + 1) = _
    rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)]; rfl
  have hch_eq : ch₁ = ch₂ :=
    uChallengerTensor_transcriptTailMulti_congr_s M.toFieldModel sys.fri shape arities
      proof.openingProof 4 ha4 hpos hmC hmF hfinal
      (fun j hj => hans_ms1 (4 + j) (by omega))
  exact ⟨hch_eq, ha4, hpos, hmC, hmF, hfinal⟩

omit [DecidableEq K] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF] in
/-- Helper 2c: `AgreesTensorMulti` from round-4 `UAtTensor` (with abstract `ms₁` so the kernel
never unfolds `nextMsgTensorMulti` or `fsTranscriptA`). -/
private theorem agrees_tensorMulti_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig)
    {f₁ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (ζ : EF) (st : UStateTensor F EF D_dig) (ms₁ : ℕ → RawMsg F EF D_dig) :
    let fFS₁ := spongeToFS s₀ f₁
    let shape := starkShape sys M.extData.d proof.active proof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let claims := openingClaims sys proof ζ
    let ch₁ := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) st
      sys.fri shape arities (claimValues claims) proof.openingProof
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (4 + (arities.length + 2))),
      (∀ j < 4 + (arities.length + 2), tAnsAt (chalsOf t) j = answer fFS₁ ms₁ j) →
      UAtTensor ms₁ ((uChallengerTensor fFS₁ M.toFieldModel).observeAll st
        ((claimValues claims).toList.map (Observation.ext (F := F) (D := D_dig))))
        4 (ms₁ 4) false 0 0 →
      0 < tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) →
      (∀ i < arities.length,
        ms₁ (4 + 1 + i) = .digest (proof.openingProof.commitPhaseCommits.getD i default) ::
          (if sys.fri.commitPowBits = 0 then []
            else [.base (proof.openingProof.commitPowWitnesses.getD i 0)])) →
      ms₁ (4 + 1 + arities.length) =
        finalMessageMulti arities proof.openingProof.finalPoly ++
          (if sys.fri.queryPowBits = 0 then [] else [.base proof.openingProof.queryPowWitness]) →
      proof.openingProof.finalPoly.size ≠ 0 →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof ch₁
        (fun j => viewMulti M.toFieldModel sys.fri shape arities
          (messagesMulti sys.fri arities (claims.map (·.commitment))
            (claimPoints claims) (claimValues claims) proof.openingProof j))
        (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
          (tAnsAt (chalsOf t) 4))
        (fun i => if i < arities.length then tFieldAt (chalsOf t) (5 + i) else 0)
        (fun k => (tAnsAt (chalsOf t) (5 + arities.length)).bits
          (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
          (logMaxHeight sys.fri.logBlowup shape)) := by
  intro fFS₁ shape arities claims ch₁ t hta ha4 hpos hmC hmF hfinal
  obtain ⟨tcol, topen, tcolW, topenW, tβ, _, tidx⟩ :=
    transcriptTailTensorMulti_ufreeTensor fFS₁ M.toFieldModel sys.fri shape arities
      proof.openingProof 4 ha4 hpos hmC hmF hfinal
  change ch₁.schedule.colChallenges = _ at tcol
  change ch₁.schedule.openChallenges = _ at topen
  change ch₁.betas = _ at tβ
  change ch₁.indices = _ at tidx
  have hcolSz : ch₁.schedule.colChallenges.size = tensorNumChallenges (maxWidth shape) := by
    rw [tcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch₁.schedule.openChallenges.size =
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape) := by
    rw [topen, List.size_toArray, List.length_map, List.length_range]
  refine
    { msg := fun _ _ => rfl
      colSize := hcolSz
      openSize := hopenSz
      colWeights := tcolW
      openWeights := topenW
      colChals := fun b => ?_
      openChals := fun b => ?_
      beta := fun i hi => ?_
      index := fun k => ?_ }
  · dsimp only [tensorChalOfAns]
    rw [hta 4 (by omega)]
    have hlt : b.val < ch₁.schedule.colChallenges.size := by rw [hcolSz]; exact b.isLt
    have hg : ch₁.schedule.colChallenges[b.val]'hlt =
        Function.surjInv M.surj ((answer fFS₁ ms₁ 4).fieldAt b.val) := by
      have := Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj ((answer fFS₁ ms₁ 4).fieldAt k))
        (tensorNumChallenges (maxWidth shape)) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← tcol, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · dsimp only [tensorChalOfAns]
    rw [hta 4 (by omega)]
    have hlt : b.val < ch₁.schedule.openChallenges.size := by rw [hopenSz]; exact b.isLt
    have hg : ch₁.schedule.openChallenges[b.val]'hlt =
        Function.surjInv M.surj ((answer fFS₁ ms₁ 4).fieldAt
          (tensorNumChallenges (maxWidth shape) + b.val)) := by
      have := Transcript.getD_map_range (fun k =>
        Function.surjInv M.surj ((answer fFS₁ ms₁ 4).fieldAt
          (tensorNumChallenges (maxWidth shape) + k)))
        (tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup shape)) b.val 0
      rw [ite_eq_left b.isLt] at this
      rw [← this, ← topen, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hg, Function.surjInv_eq M.surj]
  · rw [ite_eq_left hi, tFieldAt, hta (5 + i) (by omega), tβ,
      Transcript.getD_map_range, ite_eq_left hi, Function.surjInv_eq M.surj]
  · rw [hta (5 + arities.length) (by omega), tidx, Transcript.getD_map_range,
      ite_eq_left k.isLt]

/-- Opaque-to-unification wrapper around `(P.verifyWithTensor ...).run g` so `levelClaims` is
elaborated ONCE instead of re-checked across congruence helpers. -/
private noncomputable def singleVerMultiRun
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (msgM : ℕ → Compiled.Msg K D_dig (starkShape sys M.extData.d proof.active proof.logDegrees).length)
    (rT : TensorChal K (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)))
    (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ)
    (g : ∀ x, MerkleAnswer Empty (fun _ => PUnit) K D_dig x) : Bool :=
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
    (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
    (tensorCoordMulti sys.fri shape arities)
    (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
    msgM rT βM idxM).run g

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper 3a: `verifyWithTensorMulti = true` implies `singleVerMultiRun = true`. -/
private theorem singleVerMultiRun_of_verifyWithTensorMulti
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (ζ : EF) (ch : TensorChallenges EF) :
    let fFS := spongeToFS s₀ f
    let shape := starkShape sys M.extData.d proof.active proof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaims sys proof ζ
    let msgM : ℕ → Compiled.Msg K D_dig shape.length := fun j =>
      viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities (claims.map (·.commitment))
          (claimPoints claims) (claimValues claims) proof.openingProof j)
    ∀ (rT : TensorChal K W Mopen) (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ),
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof ch msgM rT βM idxM →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        proof.openingProof ch = true →
      singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (CertiFri.Sponge.projHashFun f) = true := by
  intro fFS shape arities W Mopen claims msgM rT βM idxM hfs hag hvt
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  obtain ⟨_, hmc⟩ := modelChecksTensorMulti_of_verifyWithTensorMulti M.toFieldModel sys.fri
    shape arities (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
    (scheduleOfShape_sum_le hcap) (hasherOf fFS) hfs hag hvt
  have hmc' : modelChecksTensorMulti P W Mopen (tensorCoordMulti sys.fri shape arities)
      (hasherOf (CertiFri.Sponge.projHashFun f))
      (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof) msgM rT βM idxM = true := by
    rw [← hasherOf_spongeToFS s₀ f]
    exact hmc
  exact (P.run_verifyWithTensor _ _ _ (CertiFri.Sponge.projHashFun f) _ _ _ _ _).trans hmc'

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper 3b: transfer `verifyWithTensorMulti` on an UNPRUNED `merkleMmcs` proof from `f₁` to `f₂`
given `singleVerMultiRun ... f₂ = true`. -/
private theorem verifyWithTensorMulti_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (ζ : EF) (ch : TensorChallenges EF) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let shape := starkShape sys M.extData.d proof.active proof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    let claims := openingClaims sys proof ζ
    let msgM : ℕ → Compiled.Msg K D_dig shape.length := fun j =>
      viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities (claims.map (·.commitment))
          (claimPoints claims) (claimValues claims) proof.openingProof j)
    ∀ (rT : TensorChal K W Mopen) (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ),
      Fri.shapeOkMultiArity (F := F) arities sys.fri shape (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof = true →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof ch msgM rT βM idxM →
      singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (CertiFri.Sponge.projHashFun f₂) = true →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        proof.openingProof ch = true →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        proof.openingProof ch = true := by
  intro fFS₁ fFS₂ shape arities W Mopen claims msgM rT βM idxM hfs hag hverRun₂ hvt₁
  have hsp := hvt₁
  unfold verifyWithTensorMulti at hsp ⊢
  simp only [Bool.and_eq_true] at hsp ⊢
  obtain ⟨⟨⟨⟨⟨hpow, hidxSz⟩, hidxLt⟩, hin₁⟩, hqOk⟩, hcom₁⟩ := hsp
  have hok_all : ∀ k : Fin sys.fri.numQueries,
      (queryResultTensorMulti (F := F) sys.fri shape arities (claimPoints claims)
        (claimValues claims) proof.openingProof ch k.val).ok = true := fun k => by
    have h := Array.all_eq_true.mp hqOk k.val (by rw [Array.size_ofFn]; exact k.isLt)
    rwa [Array.getElem_ofFn] at h
  have hhash₂ : hasherOf (CertiFri.Sponge.projHashFun f₂) = hasherOf fFS₂ :=
    (hasherOf_spongeToFS s₀ f₂).symm
  refine ⟨⟨⟨⟨⟨hpow, hidxSz⟩, hidxLt⟩, ?_⟩, hqOk⟩, ?_⟩
  · exact inputChecks_merkle_congr_single s₀ M sys hcap proof htwo ζ ch idxM (msgM 0) rfl
      (fun k => hag.index k) hin₁
      (fun b => by rw [← hhash₂]; exact verifyWithTensor_multi_input_of_run_s hverRun₂ b)
  · exact commitChecksMulti_merkle_congr_single s₀ M sys hcap proof htwo ζ ch rT βM idxM
      msgM (fun _ => rfl) hfs hag hok_all hcom₁
      (fun i hi => by rw [← hhash₂]; exact verifyWithTensor_multi_commit_of_run_s hverRun₂ i hi)

omit [DecidableEq F] [DecidableEq EF] in
/-- Helper 3c: transfer `checkAfterChallengesTensorMultiArity` on an unpruned `proof` from `f₁`
to `f₂` given equal lookup/main/FRI challenges, `AgreesTensorMulti`, and equal `singleVerMultiRun`
(isolated from `nextMsgTensorMulti`/`fsTranscriptA` for fast kernel checking). -/
private theorem checkAfterChallenges_step2_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (proof : Proof F EF D_dig (Array (List D_dig)) (Array (List D_dig)))
    (hshape : Stark.shapeOk sys proof = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    (lc₁ lc₂ : EF × EF × UStateTensor F EF D_dig) (acc : EF) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let shape := starkShape sys M.extData.d proof.active proof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc₁.2.2 proof
    let claims := openingClaims sys proof mc.zeta
    let ch := transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state
      sys.fri shape arities (claimValues claims) proof.openingProof
    let msgM := fun j => viewMulti M.toFieldModel sys.fri shape arities
      (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
        (claimValues claims) proof.openingProof j)
    ∀ (rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape))
      (βM : ℕ → K) (idxM : Fin sys.fri.numQueries → ℕ),
      lc₁ = lc₂ →
      mc = mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) lc₁.2.2 proof →
      ch = transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) mc.state
        sys.fri shape arities (claimValues claims) proof.openingProof →
      AgreesTensorMulti M.toFieldModel sys.fri shape arities (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof.openingProof ch msgM rT βM idxM →
      singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (CertiFri.Sponge.projHashFun f₁) =
        singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (CertiFri.Sponge.projHashFun f₂) →
      checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁)))
        (uChallengerTensor fFS₁ M.toFieldModel) sys proof lc₁.2.2 lc₁.1 lc₁.2.1 acc = true →
      checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel) sys proof lc₂.2.2 lc₂.1 lc₂.2.1 acc = true := by
  intro fFS₁ fFS₂ shape arities mc claims ch msgM rT βM idxM hlc_eq hmc_eq hch_eq hag hverEq' hcheckUnp₁
  have hsh : claimShape claims = shape := by
    rw [claimShape_openingClaims sys proof hshape mc.zeta, ← M.degree_eq]
  have hcheck1' := hcheckUnp₁
  simp only [checkAfterChallengesTensorMultiArity, Bool.and_eq_true,
    verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule] at hcheck1'
  obtain ⟨⟨⟨hzetaOk₁, htcap₁⟩, ⟨hwu₁, hfs₁, hvt₁⟩⟩, hcons₁⟩ := hcheck1'
  have hfs : Fri.shapeOkMultiArity (F := F) arities sys.fri shape
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      proof.openingProof = true := by
    have haux : ∀ sh, sh = shape →
        Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri sh) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof = true →
        Fri.shapeOkMultiArity (F := F) arities sys.fri shape
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof = true := by rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hfs₁
  have hvt₁_sh : verifyWithTensorMulti
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      proof.openingProof ch = true := by
    have haux : ∀ sh, sh = shape →
        verifyWithTensorMulti
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri sh
          (scheduleOfShape sys.fri sh) (claims.map (·.commitment)) (claimPoints claims)
          (claimValues claims) proof.openingProof
          (transcriptFromTensorMulti (uChallengerTensor fFS₁ M.toFieldModel) mc.state sys.fri
            sh (scheduleOfShape sys.fri sh) (claimValues claims) proof.openingProof) = true →
        verifyWithTensorMulti
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁))) sys.fri shape arities
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof ch = true := by rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hvt₁
  have hverRun₁ := singleVerMultiRun_of_verifyWithTensorMulti s₀ M sys hcap proof htwo mc.zeta ch
    rT βM idxM hfs hag hvt₁_sh
  have hvt₂_sh := verifyWithTensorMulti_congr_single s₀ M sys hcap proof htwo mc.zeta ch
    rT βM idxM hfs hag (hverEq'.symm.trans hverRun₁) hvt₁_sh
  have hlc_aux : ∀ lc', lc₁ = lc' →
      checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel) sys proof lc₁.2.2 lc₁.1 lc₁.2.1 acc = true →
      checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
        (uChallengerTensor fFS₂ M.toFieldModel) sys proof lc'.2.2 lc'.1 lc'.2.1 acc = true := by
    rintro _ rfl h; exact h
  have hmc_aux : ∀ mc', mc = mc' →
      (zetaOk proof mc.zeta &&
        tensorCapOk sys.fri (claimShape (openingClaims sys proof mc.zeta)) &&
        verifyClaimsFromTensorMultiArity
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
          (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri
          (openingClaims sys proof mc.zeta) proof.openingProof &&
        constraintsOk sys proof lc₁.1 lc₁.2.1 acc mc.alpha mc.zeta) = true →
      (zetaOk proof mc'.zeta &&
        tensorCapOk sys.fri (claimShape (openingClaims sys proof mc'.zeta)) &&
        verifyClaimsFromTensorMultiArity
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
          (uChallengerTensor fFS₂ M.toFieldModel) mc'.state sys.fri
          (openingClaims sys proof mc'.zeta) proof.openingProof &&
        constraintsOk sys proof lc₁.1 lc₁.2.1 acc mc'.alpha mc'.zeta) = true := by
    rintro _ rfl h; exact h
  refine hlc_aux lc₂ hlc_eq ?_
  unfold checkAfterChallengesTensorMultiArity
  refine hmc_aux (mainChallenges (uChallengerTensor fFS₂ M.toFieldModel) lc₁.2.2 proof) hmc_eq ?_
  simp only [Bool.and_eq_true, verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule]
  refine ⟨⟨⟨hzetaOk₁, htcap₁⟩, hwu₁, hfs₁, ?_⟩, hcons₁⟩
  have haux : ∀ sh, sh = shape →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri shape arities
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
        proof.openingProof ch = true →
      verifyWithTensorMulti
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂))) sys.fri sh
        (scheduleOfShape sys.fri sh) (claims.map (·.commitment)) (claimPoints claims)
        (claimValues claims) proof.openingProof
        (transcriptFromTensorMulti (uChallengerTensor fFS₂ M.toFieldModel) mc.state sys.fri
          sh (scheduleOfShape sys.fri sh) (claimValues claims) proof.openingProof) = true := by
    rintro _ rfl h; rwa [← hch_eq]
  exact haux (claimShape claims) hsh hvt₂_sh

omit [DecidableEq F] [DecidableEq EF] in
/-- **Clean unpruned single-proof transfer**: transfers `lookupChallenges` equality and
`checkAfterChallengesTensorMultiArity` on `pproof.withPaths inPaths comPaths` from `f₁` to `f₂`,
given matching derived transcripts `htl₁`/`htl₂` and equal `singleVerMultiRun` outcomes `hverEq`. -/
private theorem checkAfterChallenges_unpruned_congr_single
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    {f₁ f₂ : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (PrunedPaths D_dig) (PrunedPaths D_dig))
    (inPaths comPaths : Array (Array (List D_dig))) (m0 : RawMsg F EF D_dig)
    (hshape : Stark.shapeOk sys pproof = true)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F)) :
    let fFS₁ := spongeToFS s₀ f₁
    let fFS₂ := spongeToFS s₀ f₂
    let proof := pproof.withPaths inPaths comPaths
    let shape := starkShape sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let lc₁ := lookupChallenges (uChallengerTensor fFS₁ M.toFieldModel)
      ((uChallengerTensor fFS₁ M.toFieldModel).observeAll UStateTensor.init m0)
    let lc₂ := lookupChallenges (uChallengerTensor fFS₂ M.toFieldModel)
      ((uChallengerTensor fFS₂ M.toFieldModel).observeAll UStateTensor.init m0)
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (4 + (arities.length + 2))),
      t = fsTranscriptA fFS₁ (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 []) (4 + (arities.length + 2)) →
      t = fsTranscriptA fFS₂ (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 []) (4 + (arities.length + 2)) →
      (let ζ := rep M (tFieldAt (chalsOf t) 3)
       let c := openingClaims sys proof ζ
       let msgM := fun j => viewMulti M.toFieldModel sys.fri shape arities
         (messagesMulti sys.fri arities (c.map (·.commitment)) (claimPoints c) (claimValues c)
           proof.openingProof j)
       let rT := tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
         (tAnsAt (chalsOf t) 4)
       let βM := fun i => if i < arities.length then tFieldAt (chalsOf t) (5 + i) else 0
       let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + arities.length)).bits
         (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape)
       singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (CertiFri.Sponge.projHashFun f₁) =
         singleVerMultiRun M sys hcap proof htwo msgM rT βM idxM (CertiFri.Sponge.projHashFun f₂)) →
      ∀ (acc : EF),
        checkAfterChallengesTensorMultiArity
          (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₁)))
          (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₁)))
          (uChallengerTensor fFS₁ M.toFieldModel) sys proof lc₁.2.2 lc₁.1 lc₁.2.1 acc = true →
        lc₁ = lc₂ ∧
          checkAfterChallengesTensorMultiArity
            (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS₂)))
            (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS₂)))
            (uChallengerTensor fFS₂ M.toFieldModel) sys proof lc₂.2.2 lc₂.1 lc₂.2.1 acc = true := by
  intro fFS₁ fFS₂ proof shape arities lc₁ lc₂ t htl₁ htl₂ hverEq acc hcheckUnp₁
  set mc := mainChallenges (uChallengerTensor fFS₁ M.toFieldModel) lc₁.2.2 proof
  set claims := openingClaims sys proof mc.zeta
  have hsh : claimShape claims = shape := by
    rw [claimShape_openingClaims sys proof hshape mc.zeta, ← M.degree_eq]; rfl
  have hcheck1' := hcheckUnp₁
  simp only [checkAfterChallengesTensorMultiArity, Bool.and_eq_true,
    verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity,
    verifyFromTensorWithSchedule] at hcheck1'
  obtain ⟨⟨⟨_, _⟩, ⟨hwu₁, hfs₁, _⟩⟩, _⟩ := hcheck1'
  have hfs : Fri.shapeOkMultiArity (F := F) arities sys.fri shape
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
      proof.openingProof = true := by
    have haux : ∀ sh, sh = shape →
        Fri.shapeOkMultiArity (F := F) (scheduleOfShape sys.fri sh) sys.fri sh
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof = true →
        Fri.shapeOkMultiArity (F := F) arities sys.fri shape
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
          proof.openingProof = true := by rintro _ rfl h; exact h
    exact haux (claimShape claims) hsh hfs₁
  obtain ⟨hlc_eq, hmc_eq, hζ_val, hζ_t, ha3', hta, hans_ms1, hlast₁⟩ :=
    lookupAndMain_congr_single s₀ M sys pproof inPaths comPaths m0 t htl₁ htl₂
  obtain ⟨hch_eq, ha4, hpos, hmC, hmF, hfinal⟩ :=
    transcript_eq_single s₀ M sys pproof inPaths comPaths m0 hshape
      mc.zeta mc.state hζ_val ha3' hans_ms1 hlast₁ hwu₁ hfs
  have hag := agrees_tensorMulti_single s₀ M sys proof mc.zeta mc.state _ t hta ha4 hpos hmC hmF hfinal
  let rT := tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
    (tAnsAt (chalsOf t) 4)
  let βM : ℕ → K := fun i => if i < arities.length then tFieldAt (chalsOf t) (5 + i) else 0
  let idxM : Fin sys.fri.numQueries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + arities.length)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape)
  have hverEq' :
      singleVerMultiRun M sys hcap proof htwo
        (fun j => viewMulti M.toFieldModel sys.fri shape arities
          (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
            (claimValues claims) proof.openingProof j))
        rT βM idxM (CertiFri.Sponge.projHashFun f₁) =
      singleVerMultiRun M sys hcap proof htwo
        (fun j => viewMulti M.toFieldModel sys.fri shape arities
          (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
            (claimValues claims) proof.openingProof j))
        rT βM idxM (CertiFri.Sponge.projHashFun f₂) := by
    have haux : ∀ z : EF, mc.zeta = z →
        singleVerMultiRun M sys hcap proof htwo
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities ((openingClaims sys proof z).map (·.commitment))
              (claimPoints (openingClaims sys proof z))
              (claimValues (openingClaims sys proof z)) proof.openingProof j))
          rT βM idxM (CertiFri.Sponge.projHashFun f₁) =
        singleVerMultiRun M sys hcap proof htwo
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities ((openingClaims sys proof z).map (·.commitment))
              (claimPoints (openingClaims sys proof z))
              (claimValues (openingClaims sys proof z)) proof.openingProof j))
          rT βM idxM (CertiFri.Sponge.projHashFun f₂) →
        singleVerMultiRun M sys hcap proof htwo
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
              (claimValues claims) proof.openingProof j))
          rT βM idxM (CertiFri.Sponge.projHashFun f₁) =
        singleVerMultiRun M sys hcap proof htwo
          (fun j => viewMulti M.toFieldModel sys.fri shape arities
            (messagesMulti sys.fri arities (claims.map (·.commitment)) (claimPoints claims)
              (claimValues claims) proof.openingProof j))
          rT βM idxM (CertiFri.Sponge.projHashFun f₂) := by
      intro z hz h; rw [← hz] at h; exact h
    exact haux _ hζ_t hverEq
  exact ⟨hlc_eq, checkAfterChallenges_step2_single s₀ M sys hcap proof hshape htwo lc₁ lc₂ acc
    rT βM idxM hlc_eq hmc_eq hch_eq hag hverEq' hcheckUnp₁⟩

end UnprunedSingleCongr

/-! ## 3. Concrete-Bridge Unconditional Standard-QRO Soundness (1-Shard Single Proofs) -/

section SingleWitnessAndRbr

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [DecidableEq F] [DecidableEq EF] in
/-- Extract `SingleShardSoundJ` from `¬ ShardCFailJ`, round-0/1 non-vanishing of `balPoly` on
every unbalanced `w01` tuple, and the verifier's residual check. -/
private theorem singleShardSoundJ_of_good_and_bal_single {InputProof CommitProof : Type}
    (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {com : Compiled.Committed K D_dig} {pre : BatchPreamble F D_dig} {hdr : ShardHeader F D_dig}
    {proof : Proof F EF D_dig InputProof CommitProof}
    (hshape : Stark.shapeOk sys proof = true)
    (hact : hdr.active = proof.active) (hst1 : hdr.stage1Commit = proof.stage1Commit)
    (hlog : hdr.logDegrees = proof.logDegrees)
    (β γ : EF)
    (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hsumZero : M.ext.toModel (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual proof) = 0)
    (hgood : ¬ ShardCFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel))
    (hbal : ∀ U : ShardTuple sys hdr.active w01 K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
      ¬ Balanced (allTupleItems M sys pre hdr U) →
      ((balPoly (allTupleItems M sys pre hdr U)).eval (Polynomial.C (M.ext.toModel β))).eval
        (M.ext.toModel γ) ≠ 0) :
    SingleShardSoundJ M sys θ com pre hdr proof.stage2Commit proof.quotientCommit
      (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨act, st1, logs, claims⟩ := hdr
  dsimp only at hact hst1 hlog hclaims hbal ⊢
  subst hact hst1 hlog
  unfold ShardCFailJ at hgood
  push Not at hgood
  obtain ⟨V, hVball, hVok⟩ := hgood
  refine ⟨V, hVball, hVok, ?_⟩
  set U := projShard01 sys V
  have hUball0 : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ w01 U :=
    inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hVball
  have hUball : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      default default θ w01 U :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp hUball0
  by_contra hnb
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal U hUball hnb)
  have hres := toModel_residual_of_shardTupleWith (qlog := Stark.quotientLog) (M := M) (sys := sys)
    (hdr := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    hplain h2 hshape rfl rfl htwo hclaims V hVok
    (fun it hit => hne it (by rw [allTupleItems]; exact List.mem_append_left _ hit))
  have hm : M.ext.toModel (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (pre.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  refine hsum ?_
  rw [allTupleItems, lookupSum_append, ← hres, ← hm, add_comm]
  exact hsumZero

/-- Helper: extract a 1-shard witness from `checkAfterChallenges_unpruned_congr_single` +
`shard_goodTensorMultiSpongeJ1_of_derive_verify` on `fD` inside a good log `l'`. -/
private theorem single_witness_of_goodLog_and_outcome
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l' : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedTensorMultiJ1L M sys hcap (singleVariant sys B) θ B)
      s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l')
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hfD : ∀ x y, l'.dlookup x = some y → fD x = y)
    (a : SAttemptPruned F EF D_dig)
    {l₀ l_ver : Log (STAnsSponge F EF D_dig K fslots slots width)}
    {b : Bool}
    (hout_ver : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l_ver)
    (hlH : ∀ q v, l_ver.dlookup q = some v → fH q = v)
    (hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v)
    (haccH : verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys fH a = true)
    (hcov : CoveredPruned B a) :
    PreOk sys B a.preamble ∧
      Stark.shapeOk sys a.proof = true ∧
      ∃ (β γ acc0 : K) (accs : Array K),
        SingleShardSoundJ M sys θ (M.baseRows (spongeCommittedRow l'))
          a.preamble ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩
          a.proof.stage2Commit a.proof.quotientCommit β γ acc0 accs := by
  have hlD_fD : ∀ q v, l_ver.dlookup q = some v → fD q = v := fun q v hqv =>
    hfD q v (hlD q v hqv)
  set fFSH := spongeToFS s₀ fH
  set fFSD := spongeToFS s₀ fD
  set m0 := firstMessage sys a.proof a.claims
  have haccH' := haccH
  simp only [verifyTensorMultiArityPrunedSpongeAccepts, verifyTensorMultiArityPrunedAccepts,
    Stark.verifyTensorMultiArity, Bool.and_eq_true] at haccH'
  obtain ⟨⟨hshape, hres⟩, hclaimsH, hcheckH⟩ := haccH'
  set next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
    M sys (a.proof.withPaths #[] #[]) m0 []
  set msH := fun j => next0 j (fsTranscriptA fFSH next0 j)
  have a0H : UAtTensor msH ((uChallengerTensor fFSH M.toFieldModel).observeAll
      UStateTensor.init m0) 0 m0 false 0 0 := UAtTensor.init.observeAll fFSH M.toFieldModel m0
  have hβ0H := (UAtTensor.sampleExt_zero fFSH M.toFieldModel a0H).1
  obtain ⟨_, hγH, hsH⟩ := lookupChallenges_ufreeTensor M fFSH m0 (ms := msH) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0H.symm)
  obtain ⟨htwo_p, inPaths, comPaths, hrestRunH, hcheckUnpH⟩ :=
    unprune_of_checkAfterChallengesTensorMultiArity_pruned M sys hcap fFSH a.proof m0 []
      hshape _ _ _ _ hγH hsH hcheckH
  let proof := a.proof.withPaths inPaths comPaths
  have hnextEq : nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys proof m0 [] = next0 := by
    funext j t; rcases j with _ | _ | _ | _ | _ | _ <;> rfl
  unfold shardCompTensorMultiPrunedSponge at hout_ver
  rw [dite_eq_left htwo_p, outcome_bind] at hout_ver
  obtain ⟨optD, l_d, hder_v, hrest1⟩ := hout_ver
  have hm0_dig : (digestsIn m0).length ≤ B.shards + 1 :=
    digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none fH hder_v hlH
      (fun j _ => digestsIn_nextMsgTensorMulti_le M sys B _ m0 [] hm0_dig
        (fun _ ho => absurd ho List.not_mem_nil) j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l_r, hrestOut, hver_v⟩ := hrest1
    have hfl_d_H : ∀ x y, l_d.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_d_D : ∀ x y, l_d.dlookup x = some y → fD x = y := fun x y hxy =>
      hlD_fD x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_r_H : ∀ x y, l_r.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy hver_v.prefix)
    have hrounds_le : (scheduleOfShape sys.fri
        (starkShape sys M.extData.d a.proof.active a.proof.logDegrees)).length ≤
        TwoAdicOps.twoAdicity (F := F) := by
      have hP := (modelParamsMulti M.toFieldModel sys.fri _ _
        (M.wellFormed sys.fri _ htwo_p) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds_le
      exact hP.trans htwo_p
    have hr_le : deriveSpongeQueries (starkSpongeDigCap B)
        (4 + ((scheduleOfShape sys.fri
          (starkShape sys M.extData.d a.proof.active a.proof.logDegrees)).length + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have htl₁ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fH hder_v hfl_d_H hr_le).2.2.1
    have htl₂ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fD hder_v hfl_d_D hr_le).2.2.1
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl_r_H
      rw [run_restoreShardPathsMultiHashM s₀ M sys hcap fH a.proof htwo_p t, htl₁] at h1
      exact h1.symm.trans hrestRunH
    subst hoptEq
    have hverEq := by
      have h1 := hver_v.run_eq hlH
      have h2 := hver_v.run_eq hlD_fD
      rw [CertiFri.Sponge.run_mapHashToSponge] at h1 h2
      exact h1.trans h2.symm
    obtain ⟨hlc_eq, hcheckUnpD⟩ :=
      checkAfterChallenges_unpruned_congr_single s₀ M sys hcap a.proof inPaths comPaths m0
        hshape htwo_p t htl₁ htl₂ hverEq _ hcheckUnpH
    have hclaimsD : (claimsAccumulator
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
        a.claims).1 = true := by
      rw [← hlc_eq]; exact hclaimsH
    have hcheckUnpD' : checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFSD)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFSD)))
        (uChallengerTensor fFSD M.toFieldModel) sys proof
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.2
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
        (claimsAccumulator
          (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
            ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
          (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
            ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
          a.claims).2 = true := by
      rw [← hlc_eq] at hcheckUnpD ⊢; exact hcheckUnpD
    have hder : Outcome (deriveSpongeA s₀
        (nextMsgTensorMulti M sys proof m0 []) (starkSpongeDigCap B) _) l' (some (sc, t)) l' := by
      rw [hnextEq]
      exact outcome_of_dlookup_subset hder_v fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv (hrestOut.prefix.trans hver_v.prefix))
    have hver : Outcome (mapHashToSponge _) l' b l' :=
      outcome_of_dlookup_subset hver_v fun q v hqv => hlD q v hqv
    have hhdr := headerOk_of_shapeOkS sys B hshape hcov.claims hcov.claim_len
    have hdec : (singleVariant (EF := EF) sys B).dec0 m0 = some a.preamble := by
      dsimp only [m0]
      rw [firstMessage_eq]
      exact singleVariant_dec0 M.base hN hcast hhdr
    have hpre : PreOk sys B a.preamble :=
      ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
        Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
    have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
    set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys proof m0 []
    set ms := fun j => next j (fsTranscriptA fFSD next j)
    have a0 : UAtTensor ms ((uChallengerTensor fFSD M.toFieldModel).observeAll
        UStateTensor.init m0) 0 m0 false 0 0 :=
      UAtTensor.init.observeAll fFSD M.toFieldModel _
    have hβ0 := (UAtTensor.sampleExt_zero fFSD M.toFieldModel a0).1
    obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M fFSD m0 (ms := ms) rfl
      (congrArg (fun x => [Observation.ext x]) hβ0.symm)
    obtain ⟨hgoodC, hbal⟩ := shard_goodTensorMultiSpongeJ1_of_derive_verify s₀ M sys hcap
      θ B (singleVariant sys B) hfixed hheightOk hlb hθρ hgood hfD proof m0 []
      (fun _ ho => absurd ho List.not_mem_nil) htwo_p hder (List.prefix_refl l') hver
      (List.prefix_refl l') hdec hpre
      (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩)
      rfl rfl rfl rfl
      (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape _ _ _ _ hβ hγ hs rfl hcheckUnpD'
    set lu := lookupOfTensorPruned M sys fFSD a
    have hsumZero : M.ext.toModel (messagesAccumulator lu.1 lu.2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
        M.ext.toModel (Stark.residual a.proof) = 0 := by
      have hmsg0 : (messagesAccumulator lu.1 lu.2
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
      rw [hmsg0, M.ext.map_zero, zero_add]
      exact ((M.ext.beq_iff _ _).mp hres).trans M.ext.map_zero
    refine ⟨hpre, hshape, M.ext.toModel lu.1, M.ext.toModel lu.2,
      M.ext.toModel (claimsAccumulator lu.1 lu.2 a.claims).2,
      a.proof.intermediateAccumulators.map M.ext.toModel, ?_⟩
    exact singleShardSoundJ_of_good_and_bal_single M sys θ hplain h2
      ((Nat.le_add_right _ _).trans htwo) hshape rfl rfl rfl
      lu.1 lu.2 hclaimsD rfl hsumZero hgoodC (hbal rfl)

omit [DecidableEq F] [DecidableEq EF] in
private theorem rbr_sdoomedTensorMultiJ1L_poly [Fintype K]
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D_dig K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) :
    RbrSound (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (sdoomedTensorMultiJ1L (fslots := fslots) (slots := slots) (width := width)
        M sys hcap (singleVariant sys B) θ B))
      (fun _ => εmax) :=
  rbrSound_collapseDoomed h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiJ1L hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots
        hcommit hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))

omit [DecidableEq F] [DecidableEq EF] in
private theorem rbr_sdoomedTensorMultiJ1FamS_poly [Fintype K]
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D_dig) (v : ShardView F EF D_dig K)
      (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) :
    RbrSound (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (doomedAll (sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots)
        (width := width) M sys hcap θ B)))
      (fun _ => εmax) :=
  rbrSound_collapseDoomed h0
    (hstep_doomedAll (keyedFamily_sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots)
      (width := width) (EF := EF) M sys hcap θ B) h0
      fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1L (sys := sys.withFixedCommit d) hheightOk htwo hεpcs hθ0
          hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d) hlen m hd).mono_right
          (hε msgs.length))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))

omit [DecidableEq F] [DecidableEq EF] in
private theorem singleShardSoundJ_of_good_and_bal_singleWith {qlog : Stark.Circuit F → ℕ}
    {InputProof CommitProof : Type}
    (M : StarkModel F EF K) (sys : System F D_dig) (θ : ℝ)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    {com : Compiled.Committed K D_dig} {pre : BatchPreamble F D_dig} {hdr : ShardHeader F D_dig}
    {proof : Proof F EF D_dig InputProof CommitProof}
    (hshape : Stark.shapeOkWith qlog sys proof = true)
    (hact : hdr.active = proof.active) (hst1 : hdr.stage1Commit = proof.stage1Commit)
    (hlog : hdr.logDegrees = proof.logDegrees)
    (β γ : EF)
    (hclaims : (claimsAccumulator β γ hdr.claims).1 = true)
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hsumZero : M.ext.toModel (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
      M.ext.toModel (Stark.residual proof) = 0)
    (hgood : ¬ ShardCFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel))
    (hbal : ∀ U : ShardTuple sys hdr.active w01 K,
      InShardBall M sys com hdr.active hdr.logDegrees hdr.stage1Commit default default θ w01 U →
      ¬ Balanced (allTupleItems M sys pre hdr U) →
      ((balPoly (allTupleItems M sys pre hdr U)).eval (Polynomial.C (M.ext.toModel β))).eval
        (M.ext.toModel γ) ≠ 0) :
    SingleShardSoundJ M sys θ com pre hdr proof.stage2Commit proof.quotientCommit
      (M.ext.toModel β) (M.ext.toModel γ)
      (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel) := by
  obtain ⟨act, st1, logs, claims⟩ := hdr
  dsimp only at hact hst1 hlog hclaims hbal ⊢
  subst hact hst1 hlog
  unfold ShardCFailJ at hgood
  push Not at hgood
  obtain ⟨V, hVball, hVok⟩ := hgood
  refine ⟨V, hVball, hVok, ?_⟩
  set U := projShard01 sys V
  have hUball0 : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      proof.stage2Commit proof.quotientCommit θ w01 U :=
    inShardBall_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hVball
  have hUball : InShardBall M sys com proof.active proof.logDegrees proof.stage1Commit
      default default θ w01 U :=
    (inShardBall01_congr rfl (fun _ _ => rfl)).mp hUball0
  by_contra hnb
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal U hUball hnb)
  have hres := toModel_residual_of_shardTupleWith (qlog := qlog) (M := M) (sys := sys)
    (hdr := ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    hplain h2 hshape rfl rfl htwo hclaims V hVok
    (fun it hit => hne it (by rw [allTupleItems]; exact List.mem_append_left _ hit))
  have hm : M.ext.toModel (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel β) (M.ext.toModel γ)
        (pre.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  refine hsum ?_
  rw [allTupleItems, lookupSum_append, ← hres, ← hm, add_comm]
  exact hsumZero

private theorem single_witness_of_goodLog_and_outcome_withCap
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (cap : ℕ)
    (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : (systemWithMaxLogDegree sys cap).HeightOk)
    (htwo : cap + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys cap) B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ)
    {l' : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedTensorMultiJ1LWith (qlog := fun _ => 0) M (systemWithMaxLogDegree sys cap)
        hcap (singleVariant (systemWithMaxLogDegree sys cap) B) θ B)
      s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l')
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hfD : ∀ x y, l'.dlookup x = some y → fD x = y)
    (a : SAttemptPruned F EF D_dig)
    {l₀ l_ver : Log (STAnsSponge F EF D_dig K fslots slots width)}
    {b : Bool}
    (hout_ver : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l_ver)
    (hlH : ∀ q v, l_ver.dlookup q = some v → fH q = v)
    (hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v)
    (haccH : verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys fH a = true)
    (hdegCap : ∀ d ∈ a.proof.logDegrees, d ≤ cap)
    (hcov : CoveredPruned B a) :
    let sysCap := systemWithMaxLogDegree sys cap
    PreOk sysCap B a.preamble ∧
      Stark.shapeOkWith (fun _ => 0) sysCap a.proof = true ∧
      ∃ (β γ acc0 : K) (accs : Array K),
        SingleShardSoundJ M sysCap θ (M.baseRows (spongeCommittedRow l'))
          a.preamble ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩
          a.proof.stage2Commit a.proof.quotientCommit β γ acc0 accs := by
  set sysCap := systemWithMaxLogDegree sys cap
  have hlD_fD : ∀ q v, l_ver.dlookup q = some v → fD q = v := fun q v hqv =>
    hfD q v (hlD q v hqv)
  set fFSH := spongeToFS s₀ fH
  set fFSD := spongeToFS s₀ fD
  set m0 := firstMessage sys a.proof a.claims
  have haccH' := haccH
  simp only [verifyTensorMultiArityPrunedSpongeAccepts, verifyTensorMultiArityPrunedAccepts,
    Stark.verifyTensorMultiArity, Bool.and_eq_true] at haccH'
  obtain ⟨⟨hshape_orig, hres⟩, hclaimsH, hcheckH⟩ := haccH'
  have hshape_weak : Stark.shapeOkWith (fun _ => 0) sysCap a.proof = true :=
    shapeOkWeak_withMaxLogDegree_of_shapeOk hshape_orig hdegCap
  set next0 := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
    M sys (a.proof.withPaths #[] #[]) m0 []
  set msH := fun j => next0 j (fsTranscriptA fFSH next0 j)
  have a0H : UAtTensor msH ((uChallengerTensor fFSH M.toFieldModel).observeAll
      UStateTensor.init m0) 0 m0 false 0 0 :=
    UAtTensor.init.observeAll fFSH M.toFieldModel m0
  have hβ0H := (UAtTensor.sampleExt_zero fFSH M.toFieldModel a0H).1
  obtain ⟨_, hγH, hsH⟩ := lookupChallenges_ufreeTensor M fFSH m0 (ms := msH) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0H.symm)
  obtain ⟨htwo_p, inPaths, comPaths, hrestRunH, hcheckUnpH⟩ :=
    unprune_of_checkAfterChallengesTensorMultiArity_pruned M sys hcap fFSH a.proof m0 []
      hshape_orig _ _ _ _ hγH hsH hcheckH
  let proof := a.proof.withPaths inPaths comPaths
  have hnextEq : nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys proof m0 [] = next0 := by
    funext j t; rcases j with _ | _ | _ | _ | _ | _ <;> rfl
  unfold shardCompTensorMultiPrunedSponge at hout_ver
  rw [dite_eq_left htwo_p, outcome_bind] at hout_ver
  obtain ⟨optD, l_d, hder_v, hrest1⟩ := hout_ver
  have hm0_dig : (digestsIn m0).length ≤ B.shards + 1 :=
    digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none fH hder_v hlH
      (fun j _ => digestsIn_nextMsgTensorMulti_le M sys B _ m0 [] hm0_dig
        (fun _ ho => absurd ho List.not_mem_nil) j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l_r, hrestOut, hver_v⟩ := hrest1
    have hfl_d_H : ∀ x y, l_d.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_d_D : ∀ x y, l_d.dlookup x = some y → fD x = y := fun x y hxy =>
      hlD_fD x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_r_H : ∀ x y, l_r.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy hver_v.prefix)
    have hrounds_le : (scheduleOfShape sys.fri
        (starkShape sys M.extData.d a.proof.active a.proof.logDegrees)).length ≤
        TwoAdicOps.twoAdicity (F := F) := by
      have hP := (modelParamsMulti M.toFieldModel sys.fri _ _
        (M.wellFormed sys.fri _ htwo_p) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds_le
      exact hP.trans htwo_p
    have hr_le : deriveSpongeQueries (starkSpongeDigCap B)
        (4 + ((scheduleOfShape sys.fri
          (starkShape sys M.extData.d a.proof.active a.proof.logDegrees)).length + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have htl₁ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fH hder_v hfl_d_H hr_le).2.2.1
    have htl₂ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fD hder_v hfl_d_D hr_le).2.2.1
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl_r_H
      rw [run_restoreShardPathsMultiHashM s₀ M sys hcap fH a.proof htwo_p t, htl₁] at h1
      exact h1.symm.trans hrestRunH
    subst hoptEq
    have hverEq := by
      have h1 := hver_v.run_eq hlH
      have h2 := hver_v.run_eq hlD_fD
      rw [CertiFri.Sponge.run_mapHashToSponge] at h1 h2
      exact h1.trans h2.symm
    obtain ⟨hlc_eq, hcheckUnpD⟩ :=
      checkAfterChallenges_unpruned_congr_single s₀ M sys hcap a.proof inPaths comPaths m0
        hshape_orig htwo_p t htl₁ htl₂ hverEq _ hcheckUnpH
    have hclaimsD : (claimsAccumulator
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
        a.claims).1 = true := by
      rw [← hlc_eq]; exact hclaimsH
    have hcheckUnpD' : checkAfterChallengesTensorMultiArity
        (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFSD)))
        (merkleMmcs (friHasher M.toFieldModel (hasherOf fFSD)))
        (uChallengerTensor fFSD M.toFieldModel) sysCap proof
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.2
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
        (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
          ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
        (claimsAccumulator
          (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
            ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).1
          (lookupChallenges (uChallengerTensor fFSD M.toFieldModel)
            ((uChallengerTensor fFSD M.toFieldModel).observeAll UStateTensor.init m0)).2.1
          a.claims).2 = true := by
      dsimp only [sysCap]
      rw [← hlc_eq] at hcheckUnpD ⊢
      exact hcheckUnpD
    have hder : Outcome (deriveSpongeA s₀
        (nextMsgTensorMulti M sysCap proof m0 []) (starkSpongeDigCap B) _)
        l' (some (sc, t)) l' := by
      dsimp only [sysCap]
      rw [nextMsgTensorMulti_systemWithMaxLogDegree, hnextEq]
      exact outcome_of_dlookup_subset hder_v fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv (hrestOut.prefix.trans hver_v.prefix))
    have hver : Outcome (mapHashToSponge _) l' b l' :=
      outcome_of_dlookup_subset hver_v fun q v hqv => hlD q v hqv
    have hhdr := headerOk_of_shapeOkSWith (qlog := fun _ => 0) sysCap B hshape_weak
      hcov.claims hcov.claim_len
    have hdec : (singleVariant (EF := EF) sysCap B).dec0 m0 = some a.preamble := by
      dsimp only [m0, sysCap]
      rw [← firstMessage_systemWithMaxLogDegree sys cap a.proof a.claims, firstMessage_eq]
      exact singleVariant_dec0 M.base hN hcast hhdr
    have hpre : PreOk sysCap B a.preamble :=
      ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
        Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
    have hdigs : digestsIn m0 =
        (match sysCap.preprocessedCommit with | some c => [c] | none => []) ++
          [a.proof.stage1Commit] := by
      dsimp only [m0, sysCap]
      rw [← firstMessage_systemWithMaxLogDegree sys cap a.proof a.claims]
      have h := digestsIn_firstMessage_eq (EF := EF) (systemWithMaxLogDegree sys cap) a.proof a.claims
      cases hc : sys.preprocessedCommit <;>
        simpa [Option.toList, systemWithMaxLogDegree, hc] using h
    set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sysCap proof m0 []
    set ms := fun j => next j (fsTranscriptA fFSD next j)
    have a0 : UAtTensor ms ((uChallengerTensor fFSD M.toFieldModel).observeAll
        UStateTensor.init m0) 0 m0 false 0 0 :=
      UAtTensor.init.observeAll fFSD M.toFieldModel _
    have hβ0 := (UAtTensor.sampleExt_zero fFSD M.toFieldModel a0).1
    obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M fFSD m0 (ms := ms) rfl
      (congrArg (fun x => [Observation.ext x]) hβ0.symm)
    obtain ⟨hgoodC, hbal⟩ := shard_goodTensorMultiSpongeJ1_of_derive_verifyWith
      (qlog := fun _ => 0) s₀ M sysCap hcap
      θ B (singleVariant sysCap B) hfixed hheightOk hlb hθρ hgood hfD proof m0 []
      (fun _ ho => absurd ho List.not_mem_nil) htwo_p hder (List.prefix_refl l') hver
      (List.prefix_refl l') hdec hpre
      (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩)
      rfl rfl rfl rfl
      (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape_weak _ _ _ _ hβ hγ hs rfl hcheckUnpD'
    set lu := lookupOfTensorPruned M sysCap fFSD a
    have hsumZero : M.ext.toModel (messagesAccumulator lu.1 lu.2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
        M.ext.toModel (Stark.residual a.proof) = 0 := by
      have hmsg0 : (messagesAccumulator lu.1 lu.2
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
      rw [hmsg0, M.ext.map_zero, zero_add]
      exact ((M.ext.beq_iff _ _).mp hres).trans M.ext.map_zero
    refine ⟨hpre, hshape_weak, M.ext.toModel lu.1, M.ext.toModel lu.2,
      M.ext.toModel (claimsAccumulator lu.1 lu.2 a.claims).2,
      a.proof.intermediateAccumulators.map M.ext.toModel, ?_⟩
    exact singleShardSoundJ_of_good_and_bal_singleWith (qlog := fun _ => 0) M sysCap θ
      hplain h2 (by change cap ≤ TwoAdicOps.twoAdicity (F := F); omega) hshape_weak rfl rfl rfl
      lu.1 lu.2 hclaimsD rfl hsumZero hgoodC (hbal rfl)

omit [DecidableEq F] [DecidableEq EF] in
private theorem rbr_sdoomedTensorMultiJ1FamSWith_poly {qlog : Stark.Circuit F → ℕ} [Fintype K]
    (M : StarkModel F EF K) (sys : System F D_dig) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D_dig) (v : ShardView F EF D_dig K)
      (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) :
    RbrSound (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (doomedAll (sdoomedTensorMultiJ1FamSWith (qlog := qlog)
        (fslots := fslots) (slots := slots) (width := width) M sys hcap θ B)))
      (fun _ => εmax) :=
  rbrSound_collapseDoomed h0
    (hstep_doomedAll (keyedFamily_sdoomedTensorMultiJ1FamSWith (qlog := qlog)
      (fslots := fslots) (slots := slots) (width := width) (EF := EF) M sys hcap θ B) h0
      fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1LWith (qlog := qlog) (sys := sys.withFixedCommit d)
          hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d)
          hlen m hd).mono_right (hε msgs.length))
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))

end SingleWitnessAndRbr

section TransparentOuterDomEngine

/-- **Dominating-domain multi-keygen Standard-QRO soundness for transparent 1-shard proofs
yielding `OneShardStatementHoldsFieldBase`** (with base-field coefficients, over ANY dominating
`(stepMax, chunkMax, rowMax)` and ANY multi-circuit `keygenComp` computing `sharedFixedRootH`). -/
theorem stdQro_verifySingleMulti_fixedKeygenFieldBase_dom_aux
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : BatchBounds)
    (hstepMax : starkSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shape starkModel (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti starkModel (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel sys B.toBounds L εpcs i ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        CoveredPruned B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          CoveredPruned B.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set stepOwn := starkSpongeMaxSteps B.toBounds 32
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let verCompSponge : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        shardCompTensorMultiPrunedSponge s₀ starkModel (sys.withFixedCommit (projD dout)) hcap
          B.toBounds (attempt dout a).proof
          (firstMessage (sys.withFixedCommit (projD dout))
            (attempt dout a).proof (attempt dout a).claims) []
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (shardCompTensorMultiPrunedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit (projD dout)) hcap B.toBounds (attempt dout a).proof
        (firstMessage (sys.withFixedCommit (projD dout))
          (attempt dout a).proof (attempt dout a).claims) []).QueryBound Nv :=
      (queryBound_shardCompTensorMultiPrunedSponge s₀ starkModel
        (sys.withFixedCommit (projD dout)) hcap B.toBounds _ _ _).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (SharedSpongeQuery stepMax chunkMax rowMax) := by
    by_contra h
    have hemp : (Finset.univ : Finset (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0; norm_num at hψ0
  let x0 : SharedSpongeQuery stepMax chunkMax rowMax := Classical.arbitrary _
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots)
    (width := width) (EF := GoldilocksExt3) starkModel sys hcap θ B.toBounds
  let doomedFam := sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots) (width := width)
    starkModel sys hcap θ B.toBounds
  let BadDB : (SharedSpongeQuery stepMax chunkMax rowMax →
      Option (PinnedSpongeAns fslots slots width)) → Prop :=
    DbHasSpongeBad bridge s₀ stepOwn (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepOwn (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbr_sdoomedTensorMultiJ1FamS_poly starkModel sys hcap θ B.toBounds hheightOk htwo hθ0 hθ1 hgap hL
      hεpcs h0 hfslots hslots hcommit hquery hwidth hpcs hε
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [CertiFri.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_co))
        (SharedSpongeQuery stepMax chunkMax rowMax) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT_all + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT_all + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT_all + Q + (Nv + NT) = Q + Nv + NT + NT_all := by omega
    rw [← hq_eq]; exact hco
  have hImp : ∀ (dout : D_out)
      (a : SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
      (D : SharedSpongeQuery stepMax chunkMax rowMax → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (SharedSpongeQuery stepMax chunkMax rowMax))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      dout = keygenComp.run H →
      (verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout))
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        CoveredPruned B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp dout a)) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro dout a H D trX trY hd_eq ⟨haccH, hcov, hnot⟩ hTrNext hTrH hRec
    by_contra hnotBad
    set d := projD dout
    set sys' := sys.withFixedCommit d
    set sa := attempt dout a
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp dout a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hlX_H, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb dout a) H (trYFun pinnedY0 trY) hStep
    have hlX_D : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdom_root : CompInDomain encQuery rootCompSponge
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_merkleRootComp_fixedMats starkModel sys T 3
        ((Nat.le_max_left _ _).trans hrowMax) _
    have hdom_sh : CompInDomain encQuery
        (shardCompTensorMultiPrunedSponge s₀ starkModel sys' hcap B.toBounds sa.proof
          (firstMessage sys' sa.proof sa.claims) [])
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_concreteEncQuery_mono_shipped hstepMax hchunkMax hrowMax
        (compInDomain_shardCompMultiSingle_of_accepts s₀ starkModel sys' hcap B.toBounds
          (sharedSpongeOracle stepMax chunkMax rowMax H) sa haccH hcov)
    have hdom : CompInDomain encQuery (verCompSponge dout a)
        (sharedSpongeOracle stepMax chunkMax rowMax H) := by
      dsimp only [verCompSponge]
      rw [compInDomain_bind]
      exact ⟨hdom_root, hdom_sh⟩
    obtain ⟨l_ver, hout_ver, hlH_all, hlD_all⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hlX_H hlX_D hdom
    obtain ⟨r_out, l_root, hroot_ver, hsh_ver⟩ := outcome_bind.mp hout_ver
    have hr_eq_d : r_out = d := by
      have hr1 := hroot_ver.run_eq fun q v hqv =>
        hlH_all q v (dlookup_of_prefix hqv hsh_ver.prefix)
      rw [run_merkleRootComp_eq] at hr1
      have hdg : d = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H := by
        dsimp only [d]; rw [hd_eq]; exact hkg_proj H
      rw [hdg, sharedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    obtain ⟨l', _, hlu, _, hgood⟩ :=
      goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam) s₀ stepOwn D hnotBad
    have hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v := fun q v hqv => by
      rw [hlu q]; exact hlD_all q v hqv
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD
        (sharedSpongeOracle stepMax chunkMax rowMax H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v h => by
      simp [f_D, ← hlu q, h]
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv hsh_ver.prefix)
    have hknown : TreeKnown l' d (fixedMats starkModel sys' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepOwn l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hN' : BoundsLE sys' B.toBounds N :=
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    obtain ⟨hpre', hshape, β, γ, acc0, accs, V, hVball, hVok, hVbal⟩ :=
      single_witness_of_goodLog_and_outcome s₀ starkModel sys' hcap θ B.toBounds hplain
        Fp3Model.two_ne_zero hfixed hheightOk htwo hshards hN' (Fp3Model.natCast_inj_le hNp)
        hlb hθρ hgood_d hfD sa hsh_ver hlH_all hlD haccH hcov
    have hhdr1 : sa.preamble.headers =
        #[⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩] := rfl
    have hok' : HeaderOk sys' B.toBounds
        ⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩ :=
      hpre'.header _ (by rw [hhdr1]; simp)
    have hpre : PreOk sys B.toBounds sa.preamble :=
      ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
        (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
        (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
    have htwoH : logMaxHeight sys'.fri.logBlowup
        (starkShape sys' starkModel.extData.d sa.proof.active sa.proof.logDegrees) ≤ 32 :=
      (logMaxHeight_le_of_headerOk (M := starkModel) (sys := sys') hheightOk hok').trans htwo
    exact hnot (oneShardStatementHoldsFieldBase_of_witness hpre hhdr1
      (fun i j => hVball.1 i j)
      (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl_nocol
        (heights_of_shapeOk hshape rfl rfl) htwoH hθ hVball i hfix j hj)
      hVok hVbal (inShardBall_coeff_mem_base (sys := sys') starkModel hVball htwoH hθ))
  exact stdQro_preKeygen_compressedOracle_bound keygenComp d0 NT_all hNT_all verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun dout a H =>
      verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout))
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
      CoveredPruned B.toBounds (attempt dout a) ∧
      ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)
    BadDB hImp hBad

private theorem shardPairs_heights_of_singleAccepts_shipped {fslots slots width : ℕ}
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

private theorem compactSingle_fieldPlainBase_event_imp {fslots slots width : ℕ}
    {P : Profile} {s₀ : Digest} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ d : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hw : k.wireOk = true)
    (hck_def : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).check = true)
    (hks : k.toSystem = some sys) (hroot : k.preprocessedCommit = some #[d₀])
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOk sys T = true)
    (htwo : sys.maxLogDegree ≤ 32)
    (haccC : verifyCompactSingleSpongeAccepts P s₀ f
      (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) pubBytes pfBytes = true)
    (hnotP : ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
      (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
        pubBytes pfBytes).preamble) :
    let att := compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
      pubBytes pfBytes
    verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d) f att = true ∧
      CoveredPruned P.bounds.toBounds att ∧
      ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds att.preamble := by
  have hdec_d : decodeKey (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d) :=
    CertiFri.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck_def d
  have hks_d : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d) :=
    CertiFri.P3.VerifyBytesUnpinnedBase.toSystem_keyWith hks hroot d
  obtain ⟨_, _, _, hver, hcov, _⟩ := verifyCompactSingleSpongeAccepts_spec hdec_d hks_d haccC
  have hshape_eq : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d).compactShape =
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape :=
    compactShape_keyWith k d
  rw [hshape_eq] at hver hcov
  refine ⟨hver, hcov, fun hfield => hnotP ?_⟩
  set att := compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
    pubBytes pfBytes
  have hh := shardPairs_heights_of_singleAccepts_shipped hver
  have hshape : Stark.shapeOk (sys.withFixedCommit d) att.proof = true := by
    simp only [verifyTensorMultiArityPrunedSpongeAccepts,
      verifyTensorMultiArityPrunedAccepts, Stark.verifyTensorMultiArity,
      Bool.and_eq_true] at hver
    exact hver.1.1
  have hhdrOk := headerOk_of_shapeOkS (sys.withFixedCommit d) P.bounds.toBounds hshape
    hcov.claims hcov.claim_len
  have hdeg_sh : ∀ q ∈ shardPairs att.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) := by
    intro q hq
    have hqEq : q.2.1 = ⟨att.proof.active, att.proof.stage1Commit, att.proof.logDegrees, att.claims⟩ := by
      simpa [SAttemptPruned.preamble] using (header_mem_of_mem_shardPairs hq).1
    rw [hqEq]
    exact (hhdrOk.logDegree_le q.2.2.2).trans htwo
  exact hfield.plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT hh hdeg_sh

private theorem outerCompact_fixedKeygenFieldBase_core
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) (k : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
    (hshards1 : P.bounds.shards = 1) {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shape starkModel (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti starkModel (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel sys P.bounds.toBounds L εpcs i ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
            (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  let attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun dout a => compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
      (output dout a).1 (output dout a).2
  have hmain := stdQro_verifySingleMulti_fixedKeygenFieldBase_dom_aux s₀ sys T hcap θ P.bounds
    hstepMax hchunkMax hrowMax keygenComp d0 projD NT_all hNT_all hkg_proj
    hplain hfixed hheightOk htwo hshards1.ge hN hNp hlb hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
    rw [CertiFri.P3.VerifyBytesPinnedKeyed.keyWith_check k default d₀,
      CertiFri.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          CoveredPruned P.bounds.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    exact compactSingle_fieldPlainBase_event_imp hw hck_def hks hroot hplainC hT
      ((Nat.le_add_right _ _).trans htwo) ha.1 ha.2
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Full-cap (`~61.5b`) dominating-domain multi-keygen Standard-QRO soundness for shipped
transparent 1-shard `OuterCompact` (`verifyCompactSingleSpongeAccepts`)** driven directly by
`P.keyChecksOneShardImported pre vkBytes T false true = true`, yielding
**`OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds`**! -/
theorem outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    {P : Profile} (pre : Preset) (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hks : k.toSystem = some sys)
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true)
    (s₀ : Digest)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : (Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
            (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨k', sys', hdec', hks', hw, hck, hT, hroot, hsys⟩ := keyChecksOneShardImported_spec hchk
  rw [hdec] at hdec'; cases hdec'
  rw [hks] at hks'; cases hks'
  obtain ⟨hfriP, hs1, hadm, hnum, -, hpl⟩ := oneShardSysOk_spec hsys
  obtain ⟨hC, hZ, hB, hG, hN, hNp⟩ := Admissible.numericOk_sound hnum
  obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
  intro NT
  by_cases hfriEq : sys.fri = P.fri
  · have hlb4 : sys.fri.logBlowup = 4 := by
      rcases hpre with rfl | rfl | rfl
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_balanced hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_fast hfriP))
      · exact congrArg FriParams.logBlowup (hfriEq.trans (Preset.friOk_ultraZk hfriP))
    have hdeg31 : sys.maxLogDegree + sys.fri.logBlowup ≤ 31 := by
      rw [Key.toSystem_maxLogDegree hks, hlb4]; decide
    have hmain :
        (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dout := keygenComp.run H
              let d := projD dout
              verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
                (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
                (output dout a).1 (output dout a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                  (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                    (output dout a).1 (output dout a).2).preamble)
              (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
          32 * ((Q + Nv + NT + (NT + NT_aux) : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
            96 * ((Q + Nv + NT + (NT + NT_aux) : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
      rcases hpre with rfl | rfl | rfl
      · have hfri : sys.fri = FriParams.compact400KBBalanced :=
          hfriEq.trans (Preset.friOk_balanced hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact outerCompact_fixedKeygenFieldBase_core P s₀ k sys T (77 / 256)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          hw hck hks hroot hcap hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced (sys.withFixedCommit d)
            hfri hcap v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 8 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.compact400KBFast :=
          hfriEq.trans (Preset.friOk_fast hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact outerCompact_fixedKeygenFieldBase_core P s₀ k sys T (79 / 256)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          hw hck hks hroot hcap hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast (sys.withFixedCommit d)
            hfri hcap v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 8 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
      · have hfri : sys.fri = FriParams.ultraCompact400KBZk :=
          hfriEq.trans (Preset.friOk_ultraZk hfriP)
        have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact outerCompact_fixedKeygenFieldBase_core P s₀ k sys T (37 / 128)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          hw hck hks hroot hcap hplain (hpl rfl) hfixed hheightOk (by omega) hs1 hN hNp (by omega)
          (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk (sys.withFixedCommit d)
            hfri hcap (by rw [← hlb]; exact hdeg31) v hs)
          (roundErrJ1_le_128 sys P.bounds.toBounds 10 hB hG hC hZ) hT hAdvU hψ0 Q Nv hNv output
    have hnat : Q + Nv + NT + (NT + NT_aux) = Q + Nv + 2 * NT + NT_aux := by omega
    refine hmain.trans ?_
    rw [hnat]
    calc 32 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
          96 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
          2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ)
        = 24 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
          96 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
          2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
          ring
      _ ≤ (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
          fullCap_qrom_bound_61_5_shared_aux hQ (card_pinnedSpongeAns_ge fslots slots width)
  · have hck_def : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
      rw [CertiFri.P3.VerifyBytesPinnedKeyed.keyWith_check k default (FixedKeygen.fixedRoot sys T),
        CertiFri.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
      exact hck
    have h0 :
        (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H
            let d := projD dout
            verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
              (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
              (output dout a).1 (output dout a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
                (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                  (output dout a).1 (output dout a).2).preamble)
            (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) = 0 := by
      refine Finset.sum_eq_zero fun H _ => ?_
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ (let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble) := fun ⟨haccC, _⟩ => by
        have hdec_d := CertiFri.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith
          (Key.wireOk_spec hw) hck_def (projD (keygenComp.run H))
        have hks_d := CertiFri.P3.VerifyBytesUnpinnedBase.toSystem_keyWith hks hroot
          (projD (keygenComp.run H))
        exact hfriEq (verifyCompactSingleSpongeAccepts_spec hdec_d hks_d haccC).2.2.1
      simp [proj, hne]
    rw [h0, mul_zero]; positivity

/-- **Runtime-capped dominating-domain multi-keygen Standard-QRO soundness for transparent 1-shard
proofs (`sysCap := systemWithMaxLogDegree sys cap`)**: works on ANY decoded wire system `sys`
(e.g. `sys.maxLogDegree = 27` from `Key.toSystem`), discharging the 133-bit Johnson PCS RBR bounds
from the runtime active-trace cap `∀ ld ∈ att.proof.logDegrees, ld ≤ cap` rather than a static
contradictory `sys.maxLogDegree ≤ cap` hypothesis. -/
theorem stdQro_verifySingleMulti_fixedKeygenFieldBase_dom_aux_withCap
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (cap : ℕ) (hcapLe : cap ≤ sys.maxLogDegree)
    (T : FixedTrace Goldilocks)
    (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : BatchBounds)
    (hstepMax : starkSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : (systemWithMaxLogDegree sys cap).HeightOk)
    (htwo : cap + sys.fri.logBlowup ≤ 32)
    (hshards : 1 ≤ B.shards) {N : ℕ}
    (hN : BoundsLE (systemWithMaxLogDegree sys cap) B.toBounds N) (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri
              (v.shape starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti starkModel
              ((systemWithMaxLogDegree sys cap).withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel (systemWithMaxLogDegree sys cap) B.toBounds L εpcs i ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
        CoveredPruned B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
          CoveredPruned B.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set sysCap := systemWithMaxLogDegree sys cap
  set stepOwn := starkSpongeMaxSteps B.toBounds 32
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedMats starkModel sys T)
  let verCompSponge : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        shardCompTensorMultiPrunedSponge s₀ starkModel (sys.withFixedCommit (projD dout)) hcap
          B.toBounds (attempt dout a).proof
          (firstMessage (sys.withFixedCommit (projD dout))
            (attempt dout a).proof (attempt dout a).claims) []
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT := queryBound_merkleRootComp spongeIface _
    have h2 : (shardCompTensorMultiPrunedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit (projD dout)) hcap B.toBounds (attempt dout a).proof
        (firstMessage (sys.withFixedCommit (projD dout))
          (attempt dout a).proof (attempt dout a).claims) []).QueryBound Nv :=
      (queryBound_shardCompTensorMultiPrunedSponge s₀ starkModel
        (sys.withFixedCommit (projD dout)) hcap B.toBounds _ _ _).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (SharedSpongeQuery stepMax chunkMax rowMax) := by
    by_contra h
    have hemp : (Finset.univ : Finset (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0; norm_num at hψ0
  let x0 : SharedSpongeQuery stepMax chunkMax rowMax := Classical.arbitrary _
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1FamSWith (qlog := fun _ => 0)
    (fslots := fslots) (slots := slots) (width := width) (EF := GoldilocksExt3)
    starkModel sysCap hcap θ B.toBounds
  let doomedFam := sdoomedTensorMultiJ1FamSWith (qlog := fun _ => 0)
    (fslots := fslots) (slots := slots) (width := width)
    starkModel sysCap hcap θ B.toBounds
  let BadDB : (SharedSpongeQuery stepMax chunkMax rowMax →
      Option (PinnedSpongeAns fslots slots width)) → Prop :=
    DbHasSpongeBad bridge s₀ stepOwn (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepOwn (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbr_sdoomedTensorMultiJ1FamSWith_poly (qlog := fun _ => 0) starkModel sysCap hcap θ B.toBounds
      hheightOk htwo hθ0 hθ1 hgap hL hεpcs h0 hfslots hslots hcommit hquery hwidth hpcs hε
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [CertiFri.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_co))
        (SharedSpongeQuery stepMax chunkMax rowMax) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT_all + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT_all + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT_all + Q + (Nv + NT) = Q + Nv + NT + NT_all := by omega
    rw [← hq_eq]; exact hco
  have hImp : ∀ (dout : D_out)
      (a : SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
      (D : SharedSpongeQuery stepMax chunkMax rowMax → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (SharedSpongeQuery stepMax chunkMax rowMax))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      dout = keygenComp.run H →
      (verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout))
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
        CoveredPruned B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp dout a)) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro dout a H D trX trY hd_eq ⟨haccH, hdegCap, hcov, hnot⟩ hTrNext hTrH hRec
    by_contra hnotBad
    set d := projD dout
    set sys' := sys.withFixedCommit d
    set sysCap' := sysCap.withFixedCommit d
    set sa := attempt dout a
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp dout a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hlX_H, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb dout a) H (trYFun pinnedY0 trY) hStep
    have hlX_D : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hdom_root : CompInDomain encQuery rootCompSponge
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_merkleRootComp_fixedMats starkModel sys T 3
        ((Nat.le_max_left _ _).trans hrowMax) _
    have hdom_sh : CompInDomain encQuery
        (shardCompTensorMultiPrunedSponge s₀ starkModel sys' hcap B.toBounds sa.proof
          (firstMessage sys' sa.proof sa.claims) [])
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_concreteEncQuery_mono_shipped hstepMax hchunkMax hrowMax
        (compInDomain_shardCompMultiSingle_of_accepts s₀ starkModel sys' hcap B.toBounds
          (sharedSpongeOracle stepMax chunkMax rowMax H) sa haccH hcov)
    have hdom : CompInDomain encQuery (verCompSponge dout a)
        (sharedSpongeOracle stepMax chunkMax rowMax H) := by
      dsimp only [verCompSponge]
      rw [compInDomain_bind]
      exact ⟨hdom_root, hdom_sh⟩
    obtain ⟨l_ver, hout_ver, hlH_all, hlD_all⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hlX_H hlX_D hdom
    obtain ⟨r_out, l_root, hroot_ver, hsh_ver⟩ := outcome_bind.mp hout_ver
    have hr_eq_d : r_out = d := by
      have hr1 := hroot_ver.run_eq fun q v hqv =>
        hlH_all q v (dlookup_of_prefix hqv hsh_ver.prefix)
      rw [run_merkleRootComp_eq] at hr1
      have hdg : d = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H := by
        dsimp only [d]; rw [hd_eq]; exact hkg_proj H
      rw [hdg, sharedFixedRootH, root_inputHasher_fixedMatsF]
      exact hr1.symm
    obtain ⟨l', _, hlu, _, hgood⟩ :=
      goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam) s₀ stepOwn D hnotBad
    have hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v := fun q v hqv => by
      rw [hlu q]; exact hlD_all q v hqv
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD
        (sharedSpongeOracle stepMax chunkMax rowMax H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v h => by
      simp [f_D, ← hlu q, h]
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv hsh_ver.prefix)
    have hknown : TreeKnown l' d (fixedMats starkModel sysCap' T) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepOwn l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hN' : BoundsLE sysCap' B.toBounds N :=
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    obtain ⟨hpre', hshape_weak, β, γ, acc0, accs, V, hVball, hVok, hVbal⟩ :=
      single_witness_of_goodLog_and_outcome_withCap s₀ starkModel sys' cap hcap θ B.toBounds hplain
        Fp3Model.two_ne_zero hfixed hheightOk htwo hshards hN' (Fp3Model.natCast_inj_le hNp)
        hlb hθρ hgood_d hfD sa hsh_ver hlH_all hlD haccH hdegCap hcov
    have hhdr1 : sa.preamble.headers =
        #[⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩] := rfl
    have hok' : HeaderOk sysCap' B.toBounds
        ⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩ :=
      hpre'.header _ (by rw [hhdr1]; simp)
    have hpre : PreOk sysCap B.toBounds sa.preamble :=
      ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
        (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
        (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
    have htwoH : logMaxHeight sysCap'.fri.logBlowup
        (starkShape sysCap' starkModel.extData.d sa.proof.active sa.proof.logDegrees) ≤ 32 :=
      (logMaxHeight_le_of_headerOk (M := starkModel) (sys := sysCap') hheightOk hok').trans htwo
    have hstmtCap : OneShardStatementHoldsFieldBase starkModel sysCap T B sa.preamble :=
      oneShardStatementHoldsFieldBase_of_witness hpre hhdr1
        (fun i j => hVball.1 i j)
        (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sysCap') rfl hT hknown
          hl_nocol (heights_of_shapeOkWith (qlog := fun _ => 0) hshape_weak rfl rfl) htwoH hθ
          hVball i hfix j hj)
        hVok hVbal (inShardBall_coeff_mem_base (sys := sysCap') starkModel hVball htwoH hθ)
    exact hnot (oneShardStatementHoldsFieldBase_of_withMaxLogDegree_le hcapLe hstmtCap)
  exact stdQro_preKeygen_compressedOracle_bound keygenComp d0 NT_all hNT_all verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun dout a H =>
      verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit (projD dout))
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
      (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
      CoveredPruned B.toBounds (attempt dout a) ∧
      ¬ OneShardStatementHoldsFieldBase starkModel sys T B (attempt dout a).preamble)
    BadDB hImp hBad

private theorem outerCompact_fixedKeygenFieldBase_core_withCap
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) (k : Key) (sys : System Goldilocks Digest)
    (cap : ℕ) (hcapLe : cap ≤ sys.maxLogDegree) (htwoFull : sys.maxLogDegree ≤ 32)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : (systemWithMaxLogDegree sys cap).HeightOk)
    (htwo : cap + sys.fri.logBlowup ≤ 32)
    (hshards1 : P.bounds.shards = 1) {N : ℕ}
    (hN : BoundsLE (systemWithMaxLogDegree sys cap) P.bounds.toBounds N)
    (hNp : N < Goldilocks.order)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedJ starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri
              (v.shape starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti starkModel
              ((systemWithMaxLogDegree sys cap).withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 starkModel (systemWithMaxLogDegree sys cap) P.bounds.toBounds L εpcs i ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactSingleSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
            (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  let attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
    fun dout a => compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
      (output dout a).1 (output dout a).2
  have hmain := stdQro_verifySingleMulti_fixedKeygenFieldBase_dom_aux_withCap s₀ sys cap hcapLe T
    hcap θ P.bounds hstepMax hchunkMax hrowMax keygenComp d0 projD NT_all hNT_all hkg_proj
    hplain hfixed hheightOk htwo hshards1.ge hN hNp hlb hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
    rw [CertiFri.P3.VerifyBytesPinnedKeyed.keyWith_check k default d₀,
      CertiFri.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAccepts s₀ starkModel (sys.withFixedCommit d)
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          (∀ ld ∈ (attempt dout a).proof.logDegrees, ld ≤ cap) ∧
          CoveredPruned P.bounds.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldBase starkModel sys T P.bounds (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    set dout := keygenComp.run H
    set d := projD dout
    have hdec_d : decodeKey (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) =
        some (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d) :=
      CertiFri.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck_def d
    obtain ⟨hacc_uncap, hdeg⟩ := verifyCompactSingleSpongeAcceptsWithCap_spec hdec_d ha.1
    have hshape_eq : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d).compactShape =
        (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape :=
      compactShape_keyWith k d
    rw [hshape_eq] at hdeg
    obtain ⟨hver, hcov, hnotF⟩ := compactSingle_fieldPlainBase_event_imp hw hck_def hks hroot
      hplainC hT htwoFull hacc_uncap ha.2
    exact ⟨hver, hdeg, hcov, hnotF⟩
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Non-vacuous tightened `64.0b` shape witness for transparent 1-shard `OuterCompact`**
(`balanced` cap `22`, `fast` cap `24`, or `ultraZk` cap `19`) compatible with real decoded wire
keys (`Key.toSystem` sets `sys.maxLogDegree = 27` at `logBlowup = 4`): checks admissibility
(including fixed-table heights `≤ 2 ^ cap`) and the exact 133-bit numeric inequalities on
`systemWithMaxLogDegree sys cap`, while active proof trace degrees are enforced fail-closed at
runtime by `verifyCompactSingleSpongeAcceptsWithCap (outerCompact64Cap false sys.fri)`. -/
inductive OuterCompact64Shape (sys : System Goldilocks Digest) (P : Profile) : Prop where
  | balanced
      (hfri : sys.fri = FriParams.compact400KBBalanced)
      (hcapLe : 22 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 22).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      (hshards1 : P.bounds.shards = 1)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 22) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (12 * (2 * itemBound (systemWithMaxLogDegree sys 22) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (12 * (2 * itemBound (systemWithMaxLogDegree sys 22) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 22) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (12 * (constraintBound (systemWithMaxLogDegree sys 22) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (12 * zetaBound (systemWithMaxLogDegree sys 22) +
        cosetBound (systemWithMaxLogDegree sys 22)) ≤ 3 * Goldilocks.order ^ 3)
  | fast
      (hfri : sys.fri = FriParams.compact400KBFast)
      (hcapLe : 24 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 24).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      (hshards1 : P.bounds.shards = 1)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 24) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (9 * (2 * itemBound (systemWithMaxLogDegree sys 24) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (9 * (2 * itemBound (systemWithMaxLogDegree sys 24) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 24) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (9 * (constraintBound (systemWithMaxLogDegree sys 24) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (9 * zetaBound (systemWithMaxLogDegree sys 24) +
        cosetBound (systemWithMaxLogDegree sys 24)) ≤ 3 * Goldilocks.order ^ 3)
  | ultraZk
      (hfri : sys.fri = FriParams.ultraCompact400KBZk)
      (hcapLe : 19 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 19).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      (hshards1 : P.bounds.shards = 1)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 19) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (18 * (2 * itemBound (systemWithMaxLogDegree sys 19) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (18 * (2 * itemBound (systemWithMaxLogDegree sys 19) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 19) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (18 * (constraintBound (systemWithMaxLogDegree sys 19) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (18 * zetaBound (systemWithMaxLogDegree sys 19) +
        cosetBound (systemWithMaxLogDegree sys 19)) ≤ 3 * Goldilocks.order ^ 3)

/-- **Non-vacuous tightened `64.0b` dominating-domain multi-keygen Standard-QRO soundness for shipped
transparent 1-shard `OuterCompact` (`verifyCompactSingleSpongeAcceptsWithCap`)** under any
`OuterCompact64Shape sys P` and real decoded wire key `k.toSystem = some sys`, yielding
**`OneShardStatementHoldsFieldPlainBase`**! -/
theorem outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ : Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.preprocessedCommit = some #[d₀]) (hT : fixedTraceOk sys T = true)
    (hshape : OuterCompact64Shape sys P)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax sys P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax sys 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ sys T stepMax chunkMax rowMax H)
    (hfslots : fslotsBound sys 3 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactSingleSpongeAcceptsWithCap (outerCompact64Cap false sys.fri) P s₀
          (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
            (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueries starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactSingleSpongeAcceptsWithCap (outerCompact64Cap false sys.fri) P s₀
            (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds
              (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  have hnat : Q + Nv + NT + (NT + NT_aux) = Q + Nv + 2 * NT + NT_aux := by omega
  cases hshape with
  | balanced hfri hcapLe htwo hadm hplainC hs1 hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap false sys.fri = 22 := by
      rw [hfri]; exact outerCompact64Cap_balanced false
    have hmain := outerCompact_fixedKeygenFieldBase_core_withCap P s₀ k sys 22 hcapLe
      (by omega) T (289 / 1024)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hs1 hN hNp
      (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 12)
      (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBBalanced_289_133
        ((systemWithMaxLogDegree sys 22).withFixedCommit d) hfri hcap le_rfl v hs)
      (roundErrJ1_le_133 (systemWithMaxLogDegree sys 22) P.bounds.toBounds 12 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound
  | fast hfri hcapLe htwo hadm hplainC hs1 hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap false sys.fri = 24 := by
      rw [hfri]; exact outerCompact64Cap_fast false
    have hmain := outerCompact_fixedKeygenFieldBase_core_withCap P s₀ k sys 24 hcapLe
      (by omega) T (75 / 256)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hs1 hN hNp
      (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9)
      (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJ_compact400KBFast_75_133
        ((systemWithMaxLogDegree sys 24).withFixedCommit d) hfri hcap le_rfl v hs)
      (roundErrJ1_le_133 (systemWithMaxLogDegree sys 24) P.bounds.toBounds 9 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound
  | ultraZk hfri hcapLe htwo hadm hplainC hs1 hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap false sys.fri = 19 := by
      rw [hfri]; exact outerCompact64Cap_ultraZk false
    have hmain := outerCompact_fixedKeygenFieldBase_core_withCap P s₀ k sys 19 hcapLe
      (by omega) T (139 / 512)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hs1 hN hNp
      (by omega) (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18)
      (by rw [hlb]; norm_num) (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJ_ultraCompact400KBZk_139_133
        ((systemWithMaxLogDegree sys 19).withFixedCommit d) hfri hcap le_rfl v hs)
      (roundErrJ1_le_133 (systemWithMaxLogDegree sys 19) P.bounds.toBounds 18 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound

end TransparentOuterDomEngine

/-! ### 1B. Hiding `--stark-zk` 1-Shard `OuterZkCompact` Dominating-Domain `FieldPlainFixedBaseZk` QRO Engine -/

section SingleZkWitnessAndRbr

attribute [local irreducible] levelClaims

variable {F EF D_dig K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D_dig] [DecidableEq D_dig] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D_dig]
  [DecidableEq F] [DecidableEq EF] in
/-- Abstract `modelChecksTensorMultiZk` transfer across equal `verifyWithTensorZk` runs without
unfolding `P` or `tensorCoordMulti`. -/
private theorem modelChecksZk_transfer
    {P : Compiled.MultiParams K} {sw W M_open : ℕ}
    {coord : ∀ j, Fin (P.numClaims j) → Fin M_open × Fin W}
    (s₀ : D_dig) {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    {pf₁ pfH pfD : MultiProofZk K D_dig P.batches P.queries}
    {msg₁ msgH msgD : ℕ → Compiled.Msg K D_dig P.batches}
    {r₁ rH rD : TensorChal K W M_open} {β₁ βH βD : ℕ → K} {idx₁ idxH idxD : Fin P.queries → ℕ}
    (hverEq : (verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw W M_open coord
      pf₁ msg₁ r₁ β₁ idx₁).run (CertiFri.Sponge.projHashFun fH) =
      (verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw W M_open coord
      pf₁ msg₁ r₁ β₁ idx₁).run (CertiFri.Sponge.projHashFun fD))
    (hpfH : pf₁ = pfH) (hpfD : pf₁ = pfD)
    (hmsgH : msg₁ = msgH) (hmsgD : msg₁ = msgD)
    (hrH : r₁ = rH) (hrD : r₁ = rD)
    (hβH : β₁ = βH) (hβD : β₁ = βD)
    (hidxH : idx₁ = idxH) (hidxD : idx₁ = idxD)
    (hmodH : modelChecksTensorMultiZk P sw W M_open coord (hasherOf (spongeToFS s₀ fH))
      pfH msgH rH βH idxH = true) :
    modelChecksTensorMultiZk P sw W M_open coord (hasherOf (spongeToFS s₀ fD))
      pfD msgD rD βD idxD = true := by
  subst hpfH hpfD hmsgH hmsgD hrH hrD hβH hβD hidxH hidxD
  rw [run_verifyWithTensorZk, run_verifyWithTensorZk,
    ← hasherOf_spongeToFS s₀ fH, ← hasherOf_spongeToFS s₀ fD] at hverEq
  exact hverEq.symm.trans hmodH

omit [DecidableEq F] [DecidableEq EF] in
/-- Lightweight `RunFactsZk` transfer across two sponge oracles `fH`/`fD` with identical
derived transcript `t` and identical `verifyWithTensorZk` run outcome. -/
private theorem runFactsZk_transfer
    {sw : ℕ} {S : Type}
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity)
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (pproof : Proof F EF D_dig (HidingMultiProof S (PrunedPaths D_dig))
      (HidingMultiProof S (PrunedPaths D_dig)))
    (inPaths comPaths : Array (Array (List D_dig)))
    (msH msD : ℕ → RawMsg F EF D_dig) (βH γH accH βD γD accD : EF)
    (htwo : logMaxHeight sys.fri.logBlowup
      (hidingShape sys M.extData.d prm pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F)) :
    let fFSH := spongeToFS s₀ fH
    let fFSD := spongeToFS s₀ fD
    let proof := pproof.withPathsZk inPaths comPaths
    let shape := hidingShape sys M.extData.d prm pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    ∀ (t : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) (4 + (P.rounds + 2))),
      (∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSH msH j) →
      (∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSD msD j) →
      βH = βD → γH = γD → accH = accD →
      (let ζ := rep M (tFieldAt (chalsOf t) 3)
       let idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
         (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
       let c := verifyWithTensorZk (M' := Empty) (C := fun _ => PUnit) P sw
         (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
         (tensorCoordMulti sys.fri shape arities)
         (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof idxM)
         (fun j => viewMulti M.toFieldModel sys.fri shape arities
           (messagesMulti sys.fri arities
             ((openingClaimsZk sys proof ζ).map (·.commitment))
             (claimPoints (openingClaimsZk sys proof ζ))
             (claimValues (openingClaimsZk sys proof ζ))
             proof.openingProof j))
         (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
           (tAnsAt (chalsOf t) 4))
         (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) idxM
       c.run (CertiFri.Sponge.projHashFun fH) = c.run (CertiFri.Sponge.projHashFun fD)) →
      RunFactsZk M sys prm hcap sw fFSH proof msH βH γH accH htwo
        (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof
          (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) →
      RunFactsZk M sys prm hcap sw fFSD proof msD βD γD accD htwo
        (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof
          (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) := by
  intro fFSH fFSD proof shape arities P t hansH hansD hβ hγ hacc hverEq hrfH
  subst hβ hγ hacc
  have hans_eq : ∀ j < 4 + (P.rounds + 2), answer fFSH msH j = answer fFSD msD j := fun j hj =>
    (hansH j hj).symm.trans (hansD j hj)
  have hζH : rep M (tFieldAt (chalsOf t) 3) = Function.surjInv M.surj (answer fFSH msH 3).field := by
    show rep M (tAnsAt (chalsOf t) 3).field = _; rw [hansH 3 (by omega)]; rfl
  have hζD : rep M (tFieldAt (chalsOf t) 3) = Function.surjInv M.surj (answer fFSD msD 3).field := by
    show rep M (tAnsAt (chalsOf t) 3).field = _; rw [hansD 3 (by omega)]; rfl
  have hidxH : (fun k : Fin P.queries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) =
      (fun k : Fin P.queries => (answer fFSH msH (5 + arities.length)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (logMaxHeight sys.fri.logBlowup shape)) := by
    funext k; rw [hansH (5 + P.rounds) (by omega)]; rfl
  have hidxD : (fun k : Fin P.queries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n) =
      (fun k : Fin P.queries => (answer fFSD msD (5 + arities.length)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (logMaxHeight sys.fri.logBlowup shape)) := by
    funext k; rw [hansD (5 + P.rounds) (by omega)]; rfl
  have hβH : (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) =
      (fun i => if i < arities.length then (answer fFSH msH (5 + i)).field else 0) := by
    funext i; by_cases hi : i < arities.length
    · rw [ite_eq_left (show i < P.rounds from hi), ite_eq_left hi]
      show (tAnsAt (chalsOf t) (5 + i)).field = _
      rw [hansH (5 + i) (by have : i < P.rounds := hi; omega)]
    · rw [ite_eq_right (show ¬ i < P.rounds from hi), ite_eq_right hi]
  have hβD : (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0) =
      (fun i => if i < arities.length then (answer fFSD msD (5 + i)).field else 0) := by
    funext i; by_cases hi : i < arities.length
    · rw [ite_eq_left (show i < P.rounds from hi), ite_eq_left hi]
      show (tAnsAt (chalsOf t) (5 + i)).field = _
      rw [hansD (5 + i) (by have : i < P.rounds := hi; omega)]
    · rw [ite_eq_right (show ¬ i < P.rounds from hi), ite_eq_right hi]
  have hrH : tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (tAnsAt (chalsOf t) 4) =
      tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (answer fFSH msH 4) := by rw [hansH 4 (by omega)]
  have hrD : tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (tAnsAt (chalsOf t) 4) =
      tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
        (answer fFSD msD 4) := by rw [hansD 4 (by omega)]
  have hmsgH : (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j)) =
      (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSH msH 3).field)).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSH msH 3).field)))
          (claimValues (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSH msH 3).field)))
          proof.openingProof j)) := by funext j; rw [hζH]
  have hmsgD : (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaimsZk sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j)) =
      (fun j => viewMulti M.toFieldModel sys.fri shape arities
        (messagesMulti sys.fri arities
          ((openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSD msD 3).field)).map (·.commitment))
          (claimPoints (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSD msD 3).field)))
          (claimValues (openingClaimsZk sys proof
            (Function.surjInv M.surj (answer fFSD msD 3).field)))
          proof.openingProof j)) := by funext j; rw [hζD]
  have hmodelD := modelChecksZk_transfer s₀ hverEq rfl rfl hmsgH hmsgD hrH hrD
    hβH hβD hidxH hidxD hrfH.model
  exact
    { final := hrfH.final
      cap := hrfH.cap
      zeta := by rw [← hans_eq 3 (by omega)]; exact hrfH.zeta
      cons := by rw [← hans_eq 2 (by omega), ← hans_eq 3 (by omega)]; exact hrfH.cons
      powC := fun hne i hi => by
        rw [← hans_eq (5 + i) (by have : i < P.rounds := hi; omega)]
        exact hrfH.powC hne i hi
      powQ := fun hne => by
        change (answer fFSD msD (5 + arities.length)).bits 0 sys.fri.queryPowBits = 0
        rw [← hans_eq (5 + arities.length) (by show 5 + P.rounds < 4 + (P.rounds + 2); omega)]
        exact hrfH.powQ hne
      rows := fun b t' => ⟨_, rfl⟩
      model := hmodelD }

/-- Helper: extract `SingleShardSoundJZk` from `unpruneFactsZk_of_check` + `RunFactsZk` transfer
+ `shard_goodTensorMultiSpongeJ_of_derive_verifyZk` inside a good log `l'`. -/
private theorem singleZk_witness_of_goodLog_and_outcome [Fintype K]
    {sw : ℕ} {S : Type}
    (s₀ : D_dig) (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    (ι : S → Vector K sw) (hcap : 0 < sys.fri.maxLogArity)
    (θ : ℝ) (B : Bounds)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {l' : Log (STAnsSponge F EF D_dig K fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedTensorMultiJ1LZkU M sys prm hcap sw (singleVariant sys B) θ B
        (JEventsZk.hidingZk M sys prm θ))
      s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l')
    {fH fD : ∀ x, STAnsSponge F EF D_dig K fslots slots width x}
    (hfD : ∀ x y, l'.dlookup x = some y → fD x = y)
    (a : SAttemptPrunedZk F EF D_dig S)
    {l₀ l_ver : Log (STAnsSponge F EF D_dig K fslots slots width)}
    {b : Bool}
    (hout_ver : Outcome (shardCompTensorMultiPrunedSpongeZk s₀ M sys prm ι hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l_ver)
    (hlH : ∀ q v, l_ver.dlookup q = some v → fH q = v)
    (hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v)
    (haccH : verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M sys prm ι fH a = true)
    (hcov : SingleCoveredZk B a) :
    shapeOkZk prm sys a.proof = true ∧
      SingleShardSoundJZk M sys prm θ (tupleOkZk M sys prm θ)
        (M.baseRows (unsaltCom sw (spongeCommittedRow l')))
        a.preamble (singleHeaderZk a) a.proof
        (singleLookupZk M sys (spongeToFS s₀ fD) a).1
        (singleLookupZk M sys (spongeToFS s₀ fD) a).2 := by
  have hlD_fD : ∀ q v, l_ver.dlookup q = some v → fD q = v := fun q v hqv =>
    hfD q v (hlD q v hqv)
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  set fFSH := spongeToFS s₀ fH
  set fFSD := spongeToFS s₀ fD
  set m0 := firstMessage sys a.proof a.claims
  obtain ⟨hshape, hzero, hclaimsH, hcheckH⟩ :=
    single_checks_of_acceptsZk M sys prm ι (f := fFSH) haccH
  set next := nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
    M sys prm a.proof m0 []
  set msH := fun j => next j (fsTranscriptA fFSH next j)
  set msD := fun j => next j (fsTranscriptA fFSD next j)
  have a0H : UAtTensor msH ((uChallengerTensor fFSH M.toFieldModel).observeAll
      UStateTensor.init m0) 0 m0 false 0 0 := UAtTensor.init.observeAll fFSH M.toFieldModel m0
  have hβ0H := (UAtTensor.sampleExt_zero fFSH M.toFieldModel a0H).1
  obtain ⟨hβH, hγH, hsH⟩ := lookupChallenges_ufreeTensor M fFSH m0 (ms := msH) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0H.symm)
  obtain ⟨htwo_p, inPaths, comPaths, hrestRunH, hrfH⟩ :=
    unpruneFactsZk_of_check s₀ M sys prm ι hcap fH a.proof m0 [] _ _ _ _
      hshape hγH hsH hcheckH
  set shape := hidingShape sys M.extData.d prm a.proof.active a.proof.logDegrees
  set arities := scheduleOfShape sys.fri shape
  set P := modelParamsMulti M.toFieldModel sys.fri shape arities
    (M.wellFormed sys.fri shape htwo_p) (scheduleOfShape_pos hcap)
    (scheduleOfShape_sum_le hcap)
  unfold shardCompTensorMultiPrunedSpongeZk at hout_ver
  rw [dite_eq_left htwo_p, outcome_bind] at hout_ver
  obtain ⟨optD, l_d, hder_v, hrest1⟩ := hout_ver
  have hm0_dig : (digestsIn m0).length ≤ B.shards + 1 :=
    digestsIn_firstMessage_le (EF := EF) sys B hcov.shards a.proof a.claims
  have hmid : ∀ o ∈ ([] : RawMsg F EF D_dig), ∃ x : F, o = .base x :=
    fun _ ho => absurd ho List.not_mem_nil
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none fH hder_v hlH
      (fun j _ => digestsIn_nextMsgTensorMultiZk_le M sys prm B _ m0 [] hm0_dig hmid j _))
      False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l_r, hrestOut, hver_v⟩ := hrest1
    have hfl_d_H : ∀ x y, l_d.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_d_D : ∀ x y, l_d.dlookup x = some y → fD x = y := fun x y hxy =>
      hlD_fD x y (dlookup_of_prefix hxy (hrestOut.prefix.trans hver_v.prefix))
    have hfl_r_H : ∀ x y, l_r.dlookup x = some y → fH x = y := fun x y hxy =>
      hlH x y (dlookup_of_prefix hxy hver_v.prefix)
    have hrounds_le : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo_p
    have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have htl₁ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fH hder_v hfl_d_H hr_le).2.2.1
    have htl₂ := (outcome_deriveSpongeA (l_fin := l_d)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      fD hder_v hfl_d_D hr_le).2.2.1
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl_r_H
      rw [htl₁] at h1
      exact h1.symm.trans hrestRunH
    subst hoptEq
    have hlen_ch : ∀ {n : ℕ}
        (tr : Transcript (RawMsg F EF D_dig) (UTensorChal K fslots slots width) n),
        (chalsOf tr).length = n := by
      intro n tr; induction tr with
      | nil => rfl
      | snoc _ _ _ ih => show (chalsOf _ ++ [_]).length = _; rw [List.length_append, ih, List.length_singleton]
    have hch_at : ∀ (fFS : ∀ x, STAns F EF D_dig K fslots slots width x)
        (n k : ℕ), k < n →
        tAnsAt (chalsOf (fsTranscript fFS (fun j => next j (fsTranscriptA fFS next j)) n)) k =
          answer fFS (fun j => next j (fsTranscriptA fFS next j)) k := by
      intro fFS n
      let ms := fun j => next j (fsTranscriptA fFS next j)
      change ∀ k < n, tAnsAt (chalsOf (fsTranscript fFS ms n)) k = answer fFS ms k
      induction n with
      | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
      | succ n ih =>
        intro k hk
        show ((chalsOf (fsTranscript fFS ms n) ++ [answer fFS ms n])[k]?).getD _ = answer fFS ms k
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
        · rw [List.getElem?_append_left (by rw [hlen_ch]; exact hlt)]; exact ih k hlt
        · subst hEq
          have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript fFS ms k))
            (a := answer fFS ms k)
          rw [hlen_ch] at heq; rw [heq]; rfl
    have hansH : ∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSH msH j := fun j hj => by
      rw [htl₁, fsTranscriptA_eq_fsTranscript fFSH next _]; exact hch_at fFSH _ j hj
    have hansD : ∀ j < 4 + (P.rounds + 2), tAnsAt (chalsOf t) j = answer fFSD msD j := fun j hj => by
      rw [htl₂, fsTranscriptA_eq_fsTranscript fFSD next _]; exact hch_at fFSD _ j hj
    have hans_eq : ∀ j < 4 + (P.rounds + 2), answer fFSH msH j = answer fFSD msD j := fun j hj =>
      (hansH j hj).symm.trans (hansD j hj)
    have a0D : UAtTensor msD ((uChallengerTensor fFSD M.toFieldModel).observeAll
        UStateTensor.init m0) 0 m0 false 0 0 := UAtTensor.init.observeAll fFSD M.toFieldModel m0
    have hβ0D := (UAtTensor.sampleExt_zero fFSD M.toFieldModel a0D).1
    obtain ⟨hβD, hγD, _⟩ := lookupChallenges_ufreeTensor M fFSD m0 (ms := msD) rfl
      (congrArg (fun x => [Observation.ext x]) hβ0D.symm)
    have hβ_eq : (singleLookupZk M sys fFSH a).1 =
        (singleLookupZk M sys fFSD a).1 := by
      show (lookupChallenges _ _).1 = (lookupChallenges _ _).1
      rw [hβH, hβD, hans_eq 0 (by omega)]
    have hγ_eq : (singleLookupZk M sys fFSH a).2 =
        (singleLookupZk M sys fFSD a).2 := by
      show (lookupChallenges _ _).2.1 = (lookupChallenges _ _).2.1
      rw [hγH, hγD, hans_eq 1 (by omega)]
    have hclaimsD : (claimsAccumulator (singleLookupZk M sys fFSD a).1
        (singleLookupZk M sys fFSD a).2 a.claims).1 = true := by
      rw [← hβ_eq, ← hγ_eq]; exact hclaimsH
    set proof := a.proof.withPathsZk inPaths comPaths
    have hverEq := (hver_v.run_eq hlH).trans (hver_v.run_eq hlD_fD).symm
    rw [CertiFri.Sponge.run_mapHashToSponge, CertiFri.Sponge.run_mapHashToSponge] at hverEq
    have hnextEq : nextMsgTensorMultiZk (fslots := fslots) (slots := slots) (width := width)
        M sys prm proof m0 [] = next := by
      funext j tr; rcases j with _ | _ | _ | _ | _ | _ <;> rfl
    have hacc_eq : (claimsAccumulator (singleLookupZk M sys fFSH a).1
        (singleLookupZk M sys fFSH a).2 a.claims).2 =
      (claimsAccumulator (singleLookupZk M sys fFSD a).1
        (singleLookupZk M sys fFSD a).2 a.claims).2 := by
      rw [hβ_eq, hγ_eq]
    have hrfD_pf : RunFactsZk M sys prm hcap sw fFSD proof
        (fun j => nextMsgTensorMultiZk M sys prm proof m0 [] j
          (fsTranscriptA fFSD (nextMsgTensorMultiZk M sys prm proof m0 []) j))
        (singleLookupZk M sys fFSD a).1 (singleLookupZk M sys fFSD a).2
        (claimsAccumulator (singleLookupZk M sys fFSD a).1
          (singleLookupZk M sys fFSD a).2 a.claims).2 htwo_p
        (modelProofMultiZk M.toFieldModel ι sys.fri shape arities id id proof.openingProof
          (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n)) := by
      rw [← htl₁] at hrfH
      rw [hnextEq]
      exact runFactsZk_transfer s₀ M sys prm ι hcap a.proof inPaths comPaths msH msD
        (singleLookupZk M sys fFSH a).1 (singleLookupZk M sys fFSH a).2
        (claimsAccumulator (singleLookupZk M sys fFSH a).1
          (singleLookupZk M sys fFSH a).2 a.claims).2
        (singleLookupZk M sys fFSD a).1 (singleLookupZk M sys fFSD a).2
        (claimsAccumulator (singleLookupZk M sys fFSD a).1
          (singleLookupZk M sys fFSD a).2 a.claims).2
        htwo_p t hansH hansD hβ_eq hγ_eq hacc_eq hverEq hrfH
    have hder : Outcome (deriveSpongeA s₀ (nextMsgTensorMultiZk M sys prm proof m0 [])
        (starkSpongeDigCap B) (4 + (arities.length + 2))) l' (some (sc, t)) l' := by
      rw [hnextEq]
      exact outcome_of_dlookup_subset hder_v fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv (hrestOut.prefix.trans hver_v.prefix))
    have hver := outcome_of_dlookup_subset hver_v fun q v hqv => hlD q v hqv
    have hhdr : HeaderOk sys B (singleHeaderZk a) :=
      headerOk_of_shapeOkZk sys prm B hshape (hdr := singleHeaderZk a) rfl rfl hcov.claims
        hcov.claim_len
    have hpre : PreOk sys B a.preamble :=
      ⟨hcov.shards, fun h hh => by
          rw [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)]; exact hhdr,
        Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
    have hdec : (singleVariant (EF := EF) sys B).dec0 m0 = some a.preamble := by
      dsimp only [m0]
      rw [firstMessage_eq]
      exact singleVariant_dec0 M.base hN hcast hhdr
    have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
    have hE := JEventsZk.goodOn_hidingZk (M := M) (sys := sys) (prm := prm)
      hfixed hθ0 hθ1 hgap hL hθρ
    have hR := residualOn_hidingZk (M := M) (sys := sys) (prm := prm) hplain
      h2 (by omega) θ
    have hshapeP : shapeOkZk prm sys proof = true := hshape
    obtain ⟨hno, hT⟩ := shard_goodTensorMultiSpongeJ_of_derive_verifyZk s₀ M sys prm
      hcap sw (singleVariant sys B) B
      (goodOfDoomedZk_sdoomedTensorMultiJ1LZk hE) (failCongrZk_of_goodOn hE) hheightOk
      (fun _ _ h => h) sdoomedTensorMultiJ1LZk_nil hgood hfD proof m0 [] hmid htwo_p
      hder (List.prefix_refl l') _ hver (List.prefix_refl l') hdec hpre
      (hdr := singleHeaderZk a) rfl rfl rfl rfl
      (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshapeP _ _ _ (by rw [hnextEq]; exact hβD) (by rw [hnextEq]; exact hγD) rfl hrfD_pf
    set β := (singleLookupZk M sys fFSD a).1
    set γ := (singleLookupZk M sys fFSD a).2
    set com := M.baseRows (unsaltCom sw (spongeCommittedRow l'))
    obtain ⟨msgs, chals, hP, hlen2, hraw0, hcom0, hβc, hγc⟩ := hT
    have hdecU : (singleVariant (EF := EF) sys B).dec0 (rawAt (unsaltMsgs sw msgs) 0) =
        some a.preamble := by rw [rawAt_unsaltMsgs, hraw0]; exact hdec
    have hbal := ((hP a.preamble hdecU hpre).1 (singleHeaderZk a) rfl).2
      (by rw [length_unsaltMsgs]; exact hlen2)
    rw [hβc, hγc] at hbal
    have hc1 : com (singleHeaderZk a).stage1Commit =
        M.baseRows (comAt (unsaltMsgs sw msgs) 0) (singleHeaderZk a).stage1Commit := by
      refine baseRows_congrZk M ?_
      rw [comAt_unsaltMsgs, hcom0]
      refine unsaltCom_congr (ite_eq_left ?_).symm
      rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self
    have hc3 : ∀ root, sys.preprocessedCommit = some root →
        com root = M.baseRows (comAt (unsaltMsgs sw msgs) 0) root := by
      intro root hroot
      refine baseRows_congrZk M ?_
      rw [comAt_unsaltMsgs, hcom0]
      refine unsaltCom_congr (ite_eq_left ?_).symm
      rw [hdigs, hroot]; exact List.mem_append_left _ List.mem_cons_self
    have hCF : ¬ (JEventsZk.hidingZk M sys prm θ).CF
        (viewOfProofZk M (singleHeaderZk a) a.proof β γ) com := fun h =>
      hno ((hE.congrC (viewOfProofZk M (singleHeaderZk a) a.proof β γ)
        ⟨singleHeaderZk a, proof.stage2Commit, proof.quotientCommit, _, _, _, _, _, _⟩
        com com trivial rfl rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl).mp h)
    obtain ⟨V, hV, hok, hres_fn⟩ := hR (singleHeaderZk a) a.proof β γ com trivial hshape
      rfl rfl rfl hclaimsD hCF
    refine ⟨hshape, V, hV, hok, ?_⟩
    by_contra hnb
    have hU : InShardBallZk M sys prm
        (M.baseRows (comAt (unsaltMsgs sw msgs) 0))
        (singleHeaderZk a).active (singleHeaderZk a).logDegrees (singleHeaderZk a).stage1Commit
        default default θ w01 (projShard01 sys V) :=
      (inShardBallZk01_congr hc1 hc3).mp
        (inShardBallZk_projShardLE (W₁ := w01) (W₂ := w12) (fun c => by unfold w01 w12; omega) hV)
    obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal (projShard01 sys V) hU hnb)
    have hres' := hres_fn fun it hit => hne it (by rw [allTupleItems]; exact List.mem_append_left _ hit)
    have hmsgs : (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true := rfl
    have hm : M.ext.toModel (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
        lookupSum (M.ext.toModel β) (M.ext.toModel γ)
          (a.preamble.messages.toList.map fun m =>
            (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
      (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
    have hsumZero : M.ext.toModel (messagesAccumulator β γ
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 +
        M.ext.toModel (Stark.residual a.proof) = 0 := by
      have hmsg0 : (messagesAccumulator β γ
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 = 0 := rfl
      rw [hmsg0, M.ext.map_zero, zero_add]
      exact ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero
    refine hsum ?_
    rw [allTupleItems, lookupSum_append, ← hres', ← hm, add_comm]
    exact hsumZero

omit [DecidableEq F] [DecidableEq EF] in
private theorem rbr_sdoomedZkFamS_poly [Fintype K]
    (M : StarkModel F EF K) (sys : System F D_dig) (prm : HidingParams)
    (hcap : 0 < sys.fri.maxLogArity)
    (sw : ℕ) (θ : ℝ) (B : Bounds)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D_dig) (v : ShardView F EF D_dig K)
      (hs : SupportedZk M (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk M (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) :
    RbrSound (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))
      (collapseDoomed (doomedAll (sdoomedZkFamS (fslots := fslots) (slots := slots)
        (width := width) M sys prm hcap sw θ B)))
      (fun _ => εmax) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  exact rbrSound_collapseDoomed h0
    (hstep_doomedAll (keyedFamily_sdoomedZkFamS (fslots := fslots) (slots := slots)
      (width := width) (EF := EF) M sys prm hcap sw θ B) h0
      fun d msgs _ hlen hd m => by
        have h := (fractionLE_sdoomedTensorMultiJ1LZk (M := M)
          (sys := sys.withFixedCommit d) (prm := prm) (hcap := hcap)
          (V := singleVariant (sys.withFixedCommit d) B) (θ := θ) (B := B) hheightOk htwo
          (JEventsZk.goodOn_hidingZk (M := M) (sys := sys.withFixedCommit d) (prm := prm)
            hfixed hθ0 hθ1 hgap hL hθρ)
          hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d)
          (msgs := unsaltMsgs sw msgs) (by rw [length_unsaltMsgs]; exact hlen)
          (m.1, unsaltCom sw m.2) hd).mono_right (hε (unsaltMsgs sw msgs).length)
        unfold sdoomedZkFamS sdoomedTensorMultiJ1LZkU
        simpa only [unsaltMsgs_append] using h)
    (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)))

end SingleZkWitnessAndRbr

section HidingOuterDomEngine

/-- **Dominating-domain multi-keygen Standard-QRO soundness for hiding (`--stark-zk`) 1-shard proofs
yielding `OneShardStatementHoldsFieldFixedBaseZk`** (with base-field coefficients, over ANY
dominating `(stepMax, chunkMax, rowMax)` and ANY multi-circuit `keygenComp` computing
`sharedFixedRootZkH`). -/
theorem stdQro_verifySingleMultiZk_fixedKeygenFieldBase_dom_aux
    {fslots slots width sw stepMax chunkMax rowMax : ℕ}
    {S D_out W_aux : Type} [Fintype W_aux]
    (s₀ : Digest) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (prm : HidingParams) (ι : S → Vector Fp3Model sw) (σ : ℕ → ℕ → Vector Fp3Model sw)
    (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ) (B : BatchBounds)
    (hstepMax : starkSpongeMaxSteps B.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys prm B.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys prm 3 3 sw ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootZkH sys T σ stepMax chunkMax rowMax H)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedZk starkModel (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk starkModel (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk starkModel (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk starkModel sys B.toBounds L (zetaBoundZkMasked sys) εpcs i ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout k, IsUnitary (advU dout k))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys B.toBounds 32 ≤ Nv)
    (attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest S)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
          (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        SingleCoveredZk B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d) prm ι
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          SingleCoveredZk B.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  intro NT
  set stepOwn := starkSpongeMaxSteps B.toBounds 32
  let bridge := concreteSpongeBridge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
    stepMax chunkMax rowMax
  let encQuery := concreteEncQuery Goldilocks GoldilocksExt3 Digest Fp3Model
    stepMax chunkMax rowMax
  let rootCompSponge : OracleComp
      (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Digest :=
    merkleRootComp spongeIface (fixedTreeZk starkModel sys T σ)
  let verCompSponge : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) Bool :=
    fun dout a =>
      rootCompSponge.bind fun _ =>
        shardCompTensorMultiPrunedSpongeZk s₀ starkModel (sys.withFixedCommit (projD dout)) prm ι
          hcap B.toBounds (attempt dout a).proof
          (firstMessage (sys.withFixedCommit (projD dout))
            (attempt dout a).proof (attempt dout a).claims) []
  let verComp : D_out →
      (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux)) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Bool :=
    fun dout a => bridge.compileComp encQuery (verCompSponge dout a)
  have hVerQb : ∀ dout a, (verComp dout a).QueryBound (Nv + NT) := fun dout a => by
    have h1 : rootCompSponge.QueryBound NT :=
      queryBound_merkleRootComp_fixedZk starkModel sys T spongeIface
        (fixedTreeZk starkModel sys T σ) (maxLogHeight_fixedTreeZk starkModel sys T σ)
    have h2 : (shardCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots) (width := width)
        s₀ starkModel (sys.withFixedCommit (projD dout)) prm ι hcap B.toBounds
        (attempt dout a).proof
        (firstMessage (sys.withFixedCommit (projD dout))
          (attempt dout a).proof (attempt dout a).claims) []).QueryBound Nv :=
      (queryBound_shardCompTensorMultiPrunedSpongeZk s₀ starkModel
        (sys.withFixedCommit (projD dout)) prm ι hcap B.toBounds _ _ _).mono hNv
    exact queryBound_compileComp bridge encQuery ((h1.bind fun _ => h2).mono (by omega))
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hNonemptyX : Nonempty (SharedSpongeQuery stepMax chunkMax rowMax) := by
    by_contra h
    have hemp : (Finset.univ : Finset (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))) = ∅ := by
      ext ⟨x, _⟩; exact False.elim (h ⟨x⟩)
    unfold IsUnitState sqNorm at hψ0
    rw [hemp, Finset.sum_empty] at hψ0; norm_num at hψ0
  let x0 : SharedSpongeQuery stepMax chunkMax rowMax := Classical.arbitrary _
  have hkeyed := keyedFamily_sdoomedZkFamS (fslots := fslots) (slots := slots)
    (width := width) (EF := GoldilocksExt3) starkModel sys prm hcap sw θ B.toBounds
  let doomedFam := sdoomedZkFamS (fslots := fslots) (slots := slots) (width := width)
    starkModel sys prm hcap sw θ B.toBounds
  let BadDB : (SharedSpongeQuery stepMax chunkMax rowMax →
      Option (PinnedSpongeAns fslots slots width)) → Prop :=
    DbHasSpongeBad bridge s₀ stepOwn (collapseDoomed (doomedAll doomedFam))
  have hrbr : RbrSound stepOwn (collapseDoomed (doomedAll doomedFam)) (fun _ => εmax) :=
    rbr_sdoomedZkFamS_poly starkModel sys prm hcap sw θ B.toBounds hfixed hheightOk htwo hθ0 hθ1
      hgap hL hεpcs h0 hfslots hslots hcommit hquery hwidth hpcs hε
  have hcardD : (Fintype.card Digest : ℝ) = (2 : ℝ) ^ 256 := by
    rw [CertiFri.P3.card_digest]; norm_num
  have hBad : ∀ (W_co : Type) [Fintype W_co]
      (alg : QQueryAlgorithm
        (SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_co))
        (SharedSpongeQuery stepMax chunkMax rowMax) (PinnedSpongeAns fslots slots width)),
      (∀ k, alg.oracleU k = compressedOracle (permOracleV pinnedOpY)) →
      measProb (fun s => BadDB s.2) (runAlg alg (NT_all + Q + (Nv + NT))) ≤
        32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
          96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 := by
    intro W_co _ alg halg
    have hco := compressed_oracle_sponge_bad_bound bridge
      (concreteSpongeBridge_hObs Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (concreteSpongeBridge_hExtract Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
        stepMax chunkMax rowMax)
      (s₀ := s₀) hrbr (fun _ _ => le_rfl) h0 (isUnitary_permOracleV pinnedOpY) alg halg
      (NT_all + Q + (Nv + NT))
    rw [hcardD] at hco
    have hq_eq : NT_all + Q + (Nv + NT) = Q + Nv + NT + NT_all := by omega
    rw [← hq_eq]; exact hco
  have hImp : ∀ (dout : D_out)
      (a : SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux))
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
      (D : SharedSpongeQuery stepMax chunkMax rowMax → Option (PinnedSpongeAns fslots slots width))
      (trX : Fin (Nv + NT) → Option (SharedSpongeQuery stepMax chunkMax rowMax))
      (trY : Fin (Nv + NT) → PinnedSpongeAns fslots slots width),
      dout = keygenComp.run H →
      (verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit (projD dout))
          prm ι (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
        SingleCoveredZk B.toBounds (attempt dout a) ∧
        ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble) →
      (∀ k : Fin (Nv + NT), trX k = nextQueryAt (trYFun pinnedY0 trY) k.val (verComp dout a)) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → H x = trY k) →
      (∀ (k : Fin (Nv + NT)) (x : SharedSpongeQuery stepMax chunkMax rowMax),
        trX k = some x → D x = some (trY k)) →
      BadDB D := by
    intro dout a H D trX trY hd_eq ⟨haccH, hcov, hnot⟩ hTrNext hTrH hRec
    by_contra hnotBad
    set d := projD dout
    set sys' := sys.withFixedCommit d
    set sa := attempt dout a
    have hStep : ∀ k < Nv + NT, ∀ x,
        nextQueryAt (trYFun pinnedY0 trY) k (verComp dout a) = some x →
        trYFun pinnedY0 trY k = H x := by
      intro k hk x hq
      simp only [trYFun, hk, ↓reduceDIte]
      exact (hTrH ⟨k, hk⟩ x (by rw [hTrNext ⟨k, hk⟩]; exact hq)).symm
    obtain ⟨lX, houtX, hlX_H, hXTr⟩ :=
      exists_outcome_of_verTrace (hVerQb dout a) H (trYFun pinnedY0 trY) hStep
    have hlX_D : ∀ x y, lX.dlookup x = some y → D x = some y := by
      intro x y hxy
      obtain ⟨k, hk, hqk, hyk⟩ := hXTr x y hxy
      have htx : trX ⟨k, hk⟩ = some x := by rw [hTrNext ⟨k, hk⟩]; exact hqk
      have hy : trY ⟨k, hk⟩ = y := by simpa [trYFun, hk] using hyk
      rw [← hy]
      exact hRec ⟨k, hk⟩ x htx
    have hrow_tree : sys.circuits.size * maxWidthBoundZk sys starkModel.extData.d +
        sys.circuits.size * sw ≤ rowMax := by
      have hle : sys.circuits.size * maxWidthBoundZk sys 3 + sys.circuits.size * sw ≤
          sys.circuits.size * (maxWidthBoundZk sys 3 + 3) + prm.randomizerWidth +
            (sys.circuits.size + 1) * sw := by nlinarith
      exact (hle.trans (Nat.le_max_left _ _)).trans hrowMax
    have hdom_root : CompInDomain encQuery rootCompSponge
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_merkleRootComp_fixedTreeZk starkModel sys T σ hrow_tree _
    have hdom_sh : CompInDomain encQuery
        (shardCompTensorMultiPrunedSpongeZk s₀ starkModel sys' prm ι hcap B.toBounds sa.proof
          (firstMessage sys' sa.proof sa.claims) [])
        (sharedSpongeOracle stepMax chunkMax rowMax H) :=
      compInDomain_concreteEncQuery_mono_shipped hstepMax hchunkMax hrowMax
        (compInDomain_shardCompMultiSingleZk_of_accepts s₀ starkModel sys' prm ι hcap B.toBounds
          (sharedSpongeOracle stepMax chunkMax rowMax H) sa haccH hcov)
    have hdom : CompInDomain encQuery (verCompSponge dout a)
        (sharedSpongeOracle stepMax chunkMax rowMax H) := by
      dsimp only [verCompSponge]
      rw [compInDomain_bind]
      exact ⟨hdom_root, hdom_sh⟩
    obtain ⟨l_ver, hout_ver, hlH_all, hlD_all⟩ :=
      outcome_of_compileComp_recorded bridge encQuery
        (concreteSpongeBridge_hEnc Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        (concreteSpongeBridge_hObsSome Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width
          stepMax chunkMax rowMax)
        houtX hlX_H hlX_D hdom
    obtain ⟨r_out, l_root, hroot_ver, hsh_ver⟩ := outcome_bind.mp hout_ver
    have hr_eq_d : r_out = d := by
      have hr1 := hroot_ver.run_eq fun q v hqv =>
        hlH_all q v (dlookup_of_prefix hqv hsh_ver.prefix)
      rw [run_merkleRootComp_eq] at hr1
      have hdg : d = sharedFixedRootZkH sys T σ stepMax chunkMax rowMax H := by
        dsimp only [d]; rw [hd_eq]; exact hkg_proj H
      rw [hdg, sharedFixedRootZkH]
      exact hr1.symm
    obtain ⟨l', _, hlu, _, hgood⟩ :=
      goodLogSponge_of_not_dbBad bridge (doomedAll doomedFam) s₀ stepOwn D hnotBad
    have hlD : ∀ q v, l_ver.dlookup q = some v → l'.dlookup q = some v := fun q v hqv => by
      rw [hlu q]; exact hlD_all q v hqv
    let f_D : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q :=
      fun q => ((bridge.dbLog D).dlookup q).getD
        (sharedSpongeOracle stepMax chunkMax rowMax H q)
    have hfD : ∀ q v, l'.dlookup q = some v → f_D q = v := fun q v h => by
      simp [f_D, ← hlu q, h]
    have hrootD : Outcome rootCompSponge l' r_out l' :=
      outcome_of_dlookup_subset hroot_ver fun q v hqv =>
        hlD q v (dlookup_of_prefix hqv hsh_ver.prefix)
    have hknown : TreeKnown l' d (fixedTreeZk starkModel sys' T σ) :=
      hr_eq_d ▸ outcome_spongeMerkleRoot hrootD
    have hl_nocol : ¬ LogCollision spongeHashObs l' :=
      not_logCollision_sponge_of_not_jointHit hgood.2
    have hgood_d : GoodLogSponge (doomedFam d) s₀ stepOwn l' :=
      goodLogSponge_of_doomedAll hkeyed hgood d
    have hN' : BoundsLE sys' B.toBounds N :=
      ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    obtain ⟨hshape, V, hball, hok, hbal⟩ :=
      singleZk_witness_of_goodLog_and_outcome s₀ starkModel sys' prm ι hcap θ B.toBounds hplain
        Fp3Model.two_ne_zero hfixed hheightOk htwo hN' (Fp3Model.natCast_inj_le hNp) hθ0 hθ1 hgap
        hL hgood_d hfD sa hsh_ver hlH_all hlD haccH hcov
    have hok' : HeaderOk sys' B.toBounds (singleHeaderZk sa) :=
      headerOk_of_shapeOkZk sys' prm B.toBounds hshape (hdr := singleHeaderZk sa) rfl rfl
        hcov.claims hcov.claim_len
    have htwoH : logMaxHeight sys'.fri.logBlowup
        (hidingShape sys' starkModel.extData.d prm (singleHeaderZk sa).active
          (singleHeaderZk sa).logDegrees) ≤ 32 :=
      (logMaxHeight_hidingShape_le_of_headerOk (sys := sys') hheightOk hok'
        starkModel.extData.d prm).trans htwo
    have hheights := heights_of_shapeOkZk hshape (hdr := singleHeaderZk sa) rfl rfl
    refine hnot ⟨singleHeaderZk sa, rfl, V,
      (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).β,
      (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).γ,
      starkModel.ext.toModel (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).acc0,
      (viewOfProofZk starkModel (singleHeaderZk sa) sa.proof
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).1
        (singleLookupZk starkModel sys' (spongeToFS s₀ f_D) sa).2).accs.map starkModel.ext.toModel,
      hball.1, fun i hfix j hj => inShardBallZk_fixed_eq_fixedInterp (sys := sys') rfl hT hknown
        hl_nocol hheights htwoH hθ hball i hfix j hj,
      fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz, hbal,
      fun i j n => inShardBallZk_coeff_mem_base hball htwoH hθ i j n⟩
  exact stdQro_preKeygen_compressedOracle_bound keygenComp d0 NT_all hNT_all verComp
    pinnedOpY x0 pinnedY0 concreteOpY_y0 hAdvU hψ0 Q (Nv + NT)
    (fun dout a H =>
      verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit (projD dout))
        prm ι (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
      SingleCoveredZk B.toBounds (attempt dout a) ∧
      ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble)
    BadDB hImp hBad

private theorem compactZk_fieldPlainFixedBase_event_imp {fslots slots width : ℕ}
    {P : Profile} {s₀ : Digest} {k : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ d : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck_def : (CertiFri.P3.KeygenZk.zkKeyWith k default).check = true)
    (hks : k.toSystem = some sys) (hroot : k.key.preprocessedCommit = some #[d₀])
    (hplainC : Admissible.constraintsPlainOk sys = true) (hT : fixedTraceOkZk sys T = true)
    (htwo : sys.maxLogDegree ≤ 32)
    (haccC : verifyCompactZkSpongeAccepts P s₀ f
      (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) pubBytes pfBytes = true)
    (hnotP : ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod
      P.bounds
      (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
        (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes).preamble) :
    let att := CertiFri.P3.CompactZkTransfer.compactZkSingleOf
      (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes
    verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d)
        k.hidingParams CertiFri.P3.TranscriptSimZk.saltEmbed f att = true ∧
      SingleCoveredZk P.bounds.toBounds att ∧
      ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T att.preamble := by
  have hdec_d : decodeZkKey (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) =
      some (CertiFri.P3.KeygenZk.zkKeyWith k d) :=
    CertiFri.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck_def d
  have hks_d : (CertiFri.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d) :=
    CertiFri.P3.VerifyBytesZkSingleImported.toSystem_zkKeyWith hks hroot d
  obtain ⟨_, _, _, hver, hcov, _⟩ := verifyCompactZkSpongeAccepts_spec hdec_d hks_d haccC
  have hshape_eq : (CertiFri.P3.KeygenZk.zkKeyWith k d).compactShape =
      (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape :=
    compactShape_zkKeyWith k d
  have hhp_eq : (CertiFri.P3.KeygenZk.zkKeyWith k d).hidingParams = k.hidingParams := rfl
  rw [hshape_eq] at hver hcov
  rw [hhp_eq] at hver
  refine ⟨hver, hcov, fun hfield => hnotP ?_⟩
  set att := CertiFri.P3.CompactZkTransfer.compactZkSingleOf
    (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes
  have hshape : shapeOkZk k.hidingParams (sys.withFixedCommit d) att.proof = true := by
    simp only [verifyTensorMultiArityPrunedSpongeAcceptsZk,
      verifyTensorMultiArityPrunedAcceptsZk, Stark.verifyTensorMultiArityZk,
      Bool.and_eq_true] at hver
    exact hver.1.1
  have hhdr : HeaderOk (sys.withFixedCommit d) P.bounds.toBounds (singleHeaderZk att) :=
    headerOk_of_shapeOkZk (sys.withFixedCommit d) k.hidingParams P.bounds.toBounds hshape
      (hdr := singleHeaderZk att) rfl rfl hcov.claims hcov.claim_len
  have hpre : PreOk sys P.bounds.toBounds att.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
    have hEq : h = singleHeaderZk att := by
      simpa [SAttemptPrunedZk.preamble, singleHeaderZk] using hh
    subst hEq
    exact ⟨hhdr.active, hhdr.logDegrees, hhdr.logDegree_le, hhdr.claims, hhdr.claim_len⟩
  have hheights : ∀ hdr ∈ att.preamble.headers, ∀ q ∈ (activeIndices hdr.active).zipIdx,
      (sys.circuits.getD q.1 default).preprocessedHeight = 0 ∨
        2 ^ hdr.logDegrees.getD q.2 0 = (sys.circuits.getD q.1 default).preprocessedHeight := by
    intro hdr hmem
    have hEq : hdr = singleHeaderZk att := by
      simpa [SAttemptPrunedZk.preamble, singleHeaderZk] using hmem
    subst hEq
    exact heights_of_shapeOkZk hshape (hdr := singleHeaderZk att) rfl rfl
  exact (hfield.lift hpre).plainBase (φ := Fp3Model.embedHom)
    Fp3Model.embedHom_injective (fun _ => rfl) hplainC hT hpre hheights htwo

private theorem outerCompactZk_fixedKeygenFieldBase_core
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) (k : ZkKey) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys k.hidingParams P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys k.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH sys T CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
          stepMax chunkMax rowMax H)
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.key.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
    {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N) (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedZk starkModel (sys.withFixedCommit d) k.hidingParams v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk starkModel (sys.withFixedCommit d) k.hidingParams)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk starkModel (sys.withFixedCommit d) k.hidingParams hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk starkModel sys P.bounds.toBounds L (zetaBoundZkMasked sys) εpcs i ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
            (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
              (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  let attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest CertiFri.P3.DomainSep.Salt :=
    fun dout a => CertiFri.P3.CompactZkTransfer.compactZkSingleOf
      (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
      (output dout a).1 (output dout a).2
  have hmain := stdQro_verifySingleMultiZk_fixedKeygenFieldBase_dom_aux s₀ sys T k.hidingParams
    CertiFri.P3.TranscriptSimZk.saltEmbed CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk hcap θ
    P.bounds hstepMax hchunkMax hrowMax keygenComp d0 projD NT_all hNT_all hkg_proj
    hplain hfixed hheightOk htwo hN hNp hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (CertiFri.P3.KeygenZk.zkKeyWith k default).check = true := by
    rw [CertiFri.P3.VerifyBytesZkKeyed.zkKeyWith_check k default d₀,
      CertiFri.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sys.withFixedCommit d)
            k.hidingParams CertiFri.P3.TranscriptSimZk.saltEmbed
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          SingleCoveredZk P.bounds.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sys T (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    exact compactZk_fieldPlainFixedBase_event_imp hw hrw hml hck_def hks hroot hplainC hT
      (by omega) ha.1 ha.2
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Full-cap (`~61.5b`) dominating-domain multi-keygen Standard-QRO soundness for shipped
hiding (`--stark-zk`) 1-shard `OuterZkCompact` (`verifyCompactZkSpongeAccepts`)** driven directly
by `P.zkKeyChecksSingleImported pre vkBytes T false true = true`, yielding
**`OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds`**! -/
theorem outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    {P : Profile} (pre : HidingPreset)
    {vkBytes : ByteArray} {k : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hks : k.toSystem = some sys)
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T false true = true)
    (s₀ : Digest)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys k.hidingParams P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys k.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueriesZk starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH sys T CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
          stepMax chunkMax rowMax H)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : (Q + Nv + 2 * fixedRootQueriesZk starkModel sys T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
            (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
              (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨k', sys', H⟩ := CertiFri.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
  have hdec' := H.hdec
  have hks' := H.hks
  rw [hdec] at hdec'; cases hdec'
  rw [hks] at hks'; cases hks'
  have hN : BoundsLE sys P.bounds.toBounds (Admissible.boundsMax sys P.bounds) := by
    obtain ⟨hc, hl, hs, hcl, hm, hlen⟩ := Admissible.le_boundsMax sys P.bounds
    exact ⟨hc, hl, hs, hcl, hm, hlen⟩
  have hfive : sys.maxLogDegree + 5 ≤ 31 :=
    ZkKey.maxLogDegree_add_five_le_of_toSystem H.hks H.hlb
  intro NT
  by_cases hfriEq : sys.fri = P.fri
  · have hmain :
        (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
            PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H_or : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dout := keygenComp.run H_or
              let d := projD dout
              verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H_or)
                (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
                (output dout a).1 (output dout a).2 = true ∧
              ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod
                  P.bounds
                  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                    (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                    (output dout a).1 (output dout a).2).preamble)
              (runWithOracle H_or (advU (keygenComp.run H_or)) (permOracleV pinnedOpY) ψ0 Q) ≤
          32 * ((Q + Nv + NT + (NT + NT_aux) : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
            96 * ((Q + Nv + NT + (NT + NT_aux) : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
            2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
      cases pre with
      | ultra =>
        have hfri : sys.fri = FriParams.ultraCompact400KBZk :=
          hfriEq.trans (H.hfriP.trans CertiFri.P3.ZkKeyChecksSound.fri_ultra)
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact outerCompactZk_fixedKeygenFieldBase_core P s₀ k sys T (37 / 128)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          H.hw H.hrw H.hml H.hck H.hks H.hroot H.hcap H.hplain (H.hplainC rfl)
          H.hfixed H.hheightOk (by rw [hlb]; omega) hN H.hNp (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 10) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk
            (sys.withFixedCommit d) hfri H.hcap hfive k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 10 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | balanced =>
        have hfri : sys.fri = FriParams.compact400KBBalanced :=
          hfriEq.trans (H.hfriP.trans CertiFri.P3.ZkKeyChecksSound.fri_balanced)
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact outerCompactZk_fixedKeygenFieldBase_core P s₀ k sys T (77 / 256)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          H.hw H.hrw H.hml H.hck H.hks H.hroot H.hcap H.hplain (H.hplainC rfl)
          H.hfixed H.hheightOk (by rw [hlb]; omega) hN H.hNp (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced
            (sys.withFixedCommit d) hfri H.hcap (Nat.le_succ_of_le hfive) k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 8 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
      | fast =>
        have hfri : sys.fri = FriParams.compact400KBFast :=
          hfriEq.trans (H.hfriP.trans CertiFri.P3.ZkKeyChecksSound.fri_fast)
        have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
        exact outerCompactZk_fixedKeygenFieldBase_core P s₀ k sys T (79 / 256)
          hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
          H.hw H.hrw H.hml H.hck H.hks H.hroot H.hcap H.hplain (H.hplainC rfl)
          H.hfixed H.hheightOk (by rw [hlb]; omega) hN H.hNp (by norm_num) (by norm_num)
          (by rw [hlb]; norm_num) (L := 8) (by rw [hlb]; norm_num)
          (by positivity) (by positivity) hfslots hslots
          (by rw [hfri]; exact Nat.zero_le _)
          (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
          (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFast
            (sys.withFixedCommit d) hfri H.hcap (Nat.le_succ_of_le hfive) k.hidingParams v hs)
          (roundErrJ1Zk_le_128 sys P.bounds.toBounds 8 H.hB H.hG H.hC H.hZ) H.hT
          hAdvU hψ0 Q Nv hNv output
    have hnat : Q + Nv + NT + (NT + NT_aux) = Q + Nv + 2 * NT + NT_aux := by omega
    refine hmain.trans ?_
    rw [hnat]
    calc 32 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 128) +
          96 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
          2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ)
        = 24 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ 128 +
          96 * ((Q + Nv + 2 * NT + NT_aux : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
          2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
          ring
      _ ≤ (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) :=
          fullCap_qrom_bound_61_5_shared_aux hQ (card_pinnedSpongeAns_ge fslots slots width)
  · have hck_def : (CertiFri.P3.KeygenZk.zkKeyWith k default).check = true := by
      rw [CertiFri.P3.VerifyBytesZkKeyed.zkKeyWith_check k default
          (CertiFri.P3.KeygenZk.fixedRootZk sys T),
        CertiFri.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self H.hroot]
      exact H.hck
    have h0 :
        (∑ H_or : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := keygenComp.run H_or
            let d := projD dout
            verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H_or)
              (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
              (output dout a).1 (output dout a).2 = true ∧
            ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod
                P.bounds
                (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                  (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                  (output dout a).1 (output dout a).2).preamble)
            (runWithOracle H_or (advU (keygenComp.run H_or)) (permOracleV pinnedOpY) ψ0 Q)) = 0 := by
      refine Finset.sum_eq_zero fun H_or _ => ?_
      unfold measProb sqNorm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : ¬ (let dout := keygenComp.run H_or
          let d := projD dout
          verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H_or)
            (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod
              P.bounds
              (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble) := fun ⟨haccC, _⟩ => by
        have hdec_d := CertiFri.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith H.hw H.hrw H.hml
          hck_def (projD (keygenComp.run H_or))
        have hks_d := CertiFri.P3.VerifyBytesZkSingleImported.toSystem_zkKeyWith H.hks H.hroot
          (projD (keygenComp.run H_or))
        exact hfriEq (verifyCompactZkSpongeAccepts_spec hdec_d hks_d haccC).2.2.1
      simp [proj, hne]
    rw [h0, mul_zero]; positivity

private theorem outerCompactZk_fixedKeygenFieldBase_core_withCap
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) (k : ZkKey) (sys : System Goldilocks Digest)
    (cap : ℕ) (htwoFull : sys.maxLogDegree ≤ 32)
    (T : FixedTrace Goldilocks) (θ : ℝ) {d₀ : Digest}
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys k.hidingParams P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys k.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_all : ℕ) (hNT_all : keygenComp.QueryBound NT_all)
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH sys T CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
          stepMax chunkMax rowMax H)
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.key.preprocessedCommit = some #[d₀])
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (hplainC : Admissible.constraintsPlainOk sys = true)
    (hfixed : sys.FixedOk) (hheightOk : (systemWithMaxLogDegree sys cap).HeightOk)
    (htwo : cap + 1 + sys.fri.logBlowup ≤ 32)
    {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys cap) P.bounds.toBounds N)
    (hNp : N < Goldilocks.order)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) < L + 1)
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (h0 : 0 ≤ εmax)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    (hpcs : ∀ (d : Digest) (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model)
      (hs : SupportedZk starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d)
        k.hidingParams v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri
              (v.shapeZk starkModel ((systemWithMaxLogDegree sys cap).withFixedCommit d)
                k.hidingParams)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk starkModel
              ((systemWithMaxLogDegree sys cap).withFixedCommit d) k.hidingParams hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk starkModel (systemWithMaxLogDegree sys cap) P.bounds.toBounds L
      (zetaBoundZkMasked (systemWithMaxLogDegree sys cap)) εpcs i ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    (Q Nv : ℕ)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactZkSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
            (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
              (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      32 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 2 * εmax +
        96 * ((Q + Nv + NT + NT_all : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ 256 +
        2 * ((Nv + NT : ℕ) : ℝ) / (Fintype.card (PinnedSpongeAns fslots slots width) : ℝ) := by
  classical
  set sysCap := systemWithMaxLogDegree sys cap
  let attempt : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      SAttemptPrunedZk Goldilocks GoldilocksExt3 Digest CertiFri.P3.DomainSep.Salt :=
    fun dout a => CertiFri.P3.CompactZkTransfer.compactZkSingleOf
      (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
      (output dout a).1 (output dout a).2
  have hmain := stdQro_verifySingleMultiZk_fixedKeygenFieldBase_dom_aux s₀ sysCap T k.hidingParams
    CertiFri.P3.TranscriptSimZk.saltEmbed CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk hcap θ
    P.bounds hstepMax hchunkMax hrowMax keygenComp d0 projD NT_all hNT_all hkg_proj
    hplain hfixed hheightOk htwo hN hNp hθ0 hθ1 hgap hL hεpcs h0
    hfslots hslots hcommit hquery hwidth hpcs hε hT hAdvU hψ0 Q Nv hNv attempt
  have hck_def : (CertiFri.P3.KeygenZk.zkKeyWith k default).check = true := by
    rw [CertiFri.P3.VerifyBytesZkKeyed.zkKeyWith_check k default d₀,
      CertiFri.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
    exact hck
  have hmono :
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAcceptsWithCap cap P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) ≤
      (∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel (sysCap.withFixedCommit d)
            k.hidingParams CertiFri.P3.TranscriptSimZk.saltEmbed
            (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true ∧
          SingleCoveredZk P.bounds.toBounds (attempt dout a) ∧
          ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sysCap T (attempt dout a).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q)) := by
    refine Finset.sum_le_sum fun H _ => measProb_mono (fun a ha => ?_) _
    set dout := keygenComp.run H
    set d := projD dout
    have hdec_d : decodeZkKey (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) =
        some (CertiFri.P3.KeygenZk.zkKeyWith k d) :=
      CertiFri.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck_def d
    obtain ⟨hacc_uncap, hdeg⟩ := verifyCompactZkSpongeAcceptsWithCap_spec hdec_d ha.1
    have hshape_eq : (CertiFri.P3.KeygenZk.zkKeyWith k d).compactShape =
        (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape :=
      compactShape_zkKeyWith k d
    rw [hshape_eq] at hdeg
    obtain ⟨hver, hcov, hnotF⟩ := compactZk_fieldPlainFixedBase_event_imp hw hrw hml hck_def hks
      hroot hplainC hT htwoFull hacc_uncap ha.2
    have hverCap : verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ starkModel
        (sysCap.withFixedCommit d) k.hidingParams CertiFri.P3.TranscriptSimZk.saltEmbed
        (sharedSpongeOracle stepMax chunkMax rowMax H) (attempt dout a) = true := by
      rw [withFixedCommit_systemWithMaxLogDegree]
      exact verifyTensorMultiArityPrunedSpongeAcceptsZk_withMaxLogDegree hver hdeg
    have hnotFCap : ¬ OneShardStatementHoldsFieldFixedBaseZk starkModel sysCap T
        (attempt dout a).preamble :=
      fun h => hnotF (oneShardStatementHoldsFieldFixedBaseZk_systemWithMaxLogDegree.mp h)
    exact ⟨hverCap, hcov, hnotFCap⟩
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hmain

/-- **Non-vacuous tightened `64.0b` shape witness for hiding (`--stark-zk`) 1-shard `OuterZkCompact`**
(`balanced` cap `21`, `fast` cap `23`, or `ultra` cap `18`) compatible with real decoded hiding
wire keys (`ZkKey.toSystem` sets `sys.maxLogDegree = 26` at `logBlowup = 4`): checks admissibility
(including fixed-table heights `≤ 2 ^ cap`) and the exact 133-bit numeric inequalities on
`systemWithMaxLogDegree sys cap`, while active proof trace degrees are enforced fail-closed at
runtime by `verifyCompactZkSpongeAcceptsWithCap (outerCompact64Cap true sys.fri)`. -/
inductive OuterZkCompact64Shape (sys : System Goldilocks Digest) (P : Profile) : Prop where
  | balanced
      (hfri : sys.fri = FriParams.compact400KBBalanced)
      (hcapLe : 21 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 21).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 21) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (12 * (2 * itemBound (systemWithMaxLogDegree sys 21) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (12 * (2 * itemBound (systemWithMaxLogDegree sys 21) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 21) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (12 * (constraintBound (systemWithMaxLogDegree sys 21) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (12 * zetaBoundZkMasked (systemWithMaxLogDegree sys 21) +
        cosetBoundZk (systemWithMaxLogDegree sys 21)) ≤ 3 * Goldilocks.order ^ 3)
  | fast
      (hfri : sys.fri = FriParams.compact400KBFast)
      (hcapLe : 23 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 23).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 23) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (9 * (2 * itemBound (systemWithMaxLogDegree sys 23) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (9 * (2 * itemBound (systemWithMaxLogDegree sys 23) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 23) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (9 * (constraintBound (systemWithMaxLogDegree sys 23) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (9 * zetaBoundZkMasked (systemWithMaxLogDegree sys 23) +
        cosetBoundZk (systemWithMaxLogDegree sys 23)) ≤ 3 * Goldilocks.order ^ 3)
  | ultra
      (hfri : sys.fri = FriParams.ultraCompact400KBZk)
      (hcapLe : 18 ≤ sys.maxLogDegree)
      (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ 32)
      (hadm : (systemWithMaxLogDegree sys 18).admissible = true)
      (hplainC : Admissible.constraintsPlainOk sys = true)
      {N : ℕ} (hN : BoundsLE (systemWithMaxLogDegree sys 18) P.bounds.toBounds N)
      (hNp : N < Goldilocks.order)
      (hB : 4 * 2 ^ 133 * (18 * (2 * itemBound (systemWithMaxLogDegree sys 18) P.bounds.toBounds)) ≤
        3 * Goldilocks.order ^ 3)
      (hG : 4 * 2 ^ 133 * (18 * (2 * itemBound (systemWithMaxLogDegree sys 18) P.bounds.toBounds *
        lenBound (systemWithMaxLogDegree sys 18) P.bounds.toBounds)) ≤ 3 * Goldilocks.order ^ 3)
      (hC : 4 * 2 ^ 133 * (18 * (constraintBound (systemWithMaxLogDegree sys 18) 3 - 1)) ≤
        3 * Goldilocks.order ^ 3)
      (hZ : 4 * 2 ^ 133 * (18 * zetaBoundZkMasked (systemWithMaxLogDegree sys 18) +
        cosetBoundZk (systemWithMaxLogDegree sys 18)) ≤ 3 * Goldilocks.order ^ 3)

/-- **Non-vacuous tightened `64.0b` dominating-domain multi-keygen Standard-QRO soundness for shipped
hiding (`--stark-zk`) 1-shard `OuterZkCompact` (`verifyCompactZkSpongeAcceptsWithCap`)** under any
`OuterZkCompact64Shape sys P` and real decoded wire key `k.toSystem = some sys`, yielding
**`OneShardStatementHoldsFieldPlainFixedBaseZk`**! -/
theorem outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) {k : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ : Digest}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.key.preprocessedCommit = some #[d₀]) (hT : fixedTraceOkZk sys T = true)
    (hshape : OuterZkCompact64Shape sys P)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax sys k.hidingParams P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax sys k.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueriesZk starkModel sys T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH sys T CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
          stepMax chunkMax rowMax H)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueriesZk starkModel sys T + NT_aux ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge sys P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        let d := projD dout
        verifyCompactZkSpongeAcceptsWithCap (outerCompact64Cap true sys.fri) P s₀
          (sharedSpongeOracle stepMax chunkMax rowMax H)
          (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
          (output dout a).1 (output dout a).2 = true ∧
        ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
            (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
              (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
              (output dout a).1 (output dout a).2).preamble)] :
    let NT := fixedRootQueriesZk starkModel sys T
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          let d := projD dout
          verifyCompactZkSpongeAcceptsWithCap (outerCompact64Cap true sys.fri) P s₀
            (sharedSpongeOracle stepMax chunkMax rowMax H)
            (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d))
            (output dout a).1 (output dout a).2 = true ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel sys T Goldilocks.toZMod P.bounds
              (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
                (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
                (output dout a).1 (output dout a).2).preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * NT + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  intro NT
  have hnat : Q + Nv + NT + (NT + NT_aux) = Q + Nv + 2 * NT + NT_aux := by omega
  cases hshape with
  | balanced hfri _ htwo hadm hplainC hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap true sys.fri = 21 := by
      rw [hfri]; exact outerCompact64Cap_balanced true
    have hmain := outerCompactZk_fixedKeygenFieldBase_core_withCap P s₀ k sys 21
      (by omega) T (289 / 1024)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hrw hml hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hN hNp
      (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 12) (by rw [hlb]; norm_num)
      (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBBalanced_289_133
        ((systemWithMaxLogDegree sys 21).withFixedCommit d) hfri hcap le_rfl k.hidingParams v hs)
      (roundErrJ1Zk_le_133 (systemWithMaxLogDegree sys 21) P.bounds.toBounds 12 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound
  | fast hfri _ htwo hadm hplainC hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap true sys.fri = 23 := by
      rw [hfri]; exact outerCompact64Cap_fast true
    have hmain := outerCompactZk_fixedKeygenFieldBase_core_withCap P s₀ k sys 23
      (by omega) T (75 / 256)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hrw hml hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hN hNp
      (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 9) (by rw [hlb]; norm_num)
      (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBFast]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJZk_compact400KBFast_75_133
        ((systemWithMaxLogDegree sys 23).withFixedCommit d) hfri hcap le_rfl k.hidingParams v hs)
      (roundErrJ1Zk_le_133 (systemWithMaxLogDegree sys 23) P.bounds.toBounds 9 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound
  | ultra hfri _ htwo hadm hplainC hN hNp hB hG hC hZ =>
    obtain ⟨hfixed, hheightOk, hplain⟩ := CertiFri.Stark.System.admissible_sound hadm
    have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
    have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
    have hcapEq : outerCompact64Cap true sys.fri = 18 := by
      rw [hfri]; exact outerCompact64Cap_ultraZk true
    have hmain := outerCompactZk_fixedKeygenFieldBase_core_withCap P s₀ k sys 18
      (by omega) T (139 / 512)
      hstepMax hchunkMax hrowMax keygenComp d0 projD (NT + NT_aux) hNT_all hkg_proj
      hw hrw hml hck hks hroot hcap hplain hplainC hfixed hheightOk (by rw [hlb]; omega) hN hNp
      (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 18) (by rw [hlb]; norm_num)
      (by positivity) (by positivity) hfslots hslots
      (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.ultraCompact400KBZk]; omega) hwidth
      (fun d v hs => rbrSound_pcsTensorMultiJointJZk_ultraCompact400KBZk_139_133
        ((systemWithMaxLogDegree sys 18).withFixedCommit d) hfri hcap le_rfl k.hidingParams v hs)
      (roundErrJ1Zk_le_133 (systemWithMaxLogDegree sys 18) P.bounds.toBounds 18 hB hG hC hZ)
      hT hAdvU hψ0 Q Nv hNv output
    dsimp only at hmain
    rw [hnat] at hmain
    have hbound := hmain.trans
      (qrom64_bound_7_8_shared_aux le_rfl hQ (card_pinnedSpongeAns_ge fslots slots width))
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
      measProb_mono (fun a ha => by rw [hcapEq] at ha; exact ha) _) (by positivity)).trans hbound

end HidingOuterDomEngine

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
    (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) pubBytes pfBytes = true

/-- Canonical decoded preamble of a transparent 1-shard outer compact proof, independent of the
digest `d` inside `keyWith k d`. -/
def outerCompactPreamble (k : Key) (pubBytes pfBytes : ByteArray) :
    BatchPreamble Goldilocks Digest :=
  (compactSingleOf (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
    pubBytes pfBytes).preamble

/-- Shared-QRO hiding (`--stark-zk`) 1-shard outer compact acceptance predicate matching
`Profile.verifyCompactZkBytes` byte-for-byte with keyed BLAKE3 replaced by
`sharedSpongeOracle stepMax chunkMax rowMax H`. -/
def QromAcceptedOuterZkCompactShared {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) (P : Profile) (k : ZkKey)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pubBytes pfBytes : ByteArray) : Prop :=
  verifyCompactZkSpongeAccepts P s₀ (sharedSpongeOracle stepMax chunkMax rowMax H)
    (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) pubBytes pfBytes = true

/-- Canonical decoded preamble of a hiding (`--stark-zk`) 1-shard outer compact proof, independent
of the digest `d` inside `zkKeyWith k d`. -/
def outerZkCompactPreamble (k : ZkKey) (pubBytes pfBytes : ByteArray) :
    BatchPreamble Goldilocks Digest :=
  (CertiFri.P3.CompactZkTransfer.compactZkSingleOf
    (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes).preamble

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
    (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) pubBytes pfBytes = true

theorem QromAcceptedOuterCompactShared64.to_uncapped {fslots slots width : ℕ}
    {stepMax chunkMax rowMax : ℕ} {s₀ : Digest} {P : Profile}
    {k : Key} {sys : System Goldilocks Digest}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {d : Digest} {pubBytes pfBytes : ByteArray}
    (hdec : decodeKey (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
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
    (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) pubBytes pfBytes = true

theorem QromAcceptedOuterZkCompactShared64.to_uncapped {fslots slots width : ℕ}
    {stepMax chunkMax rowMax : ℕ} {s₀ : Digest} {P : Profile}
    {k : ZkKey} {sys : System Goldilocks Digest}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {d : Digest} {pubBytes pfBytes : ByteArray}
    (hdec : decodeZkKey (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) =
      some (CertiFri.P3.KeygenZk.zkKeyWith k d))
    (h : QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ P k sys H d pubBytes pfBytes) :
    QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ P k H d pubBytes pfBytes :=
  (verifyCompactZkSpongeAcceptsWithCap_spec hdec h).1

/-- **Transparent QRO acceptance structural facts (`outerCompactAccept_facts_sponge`):**
extracts single-shard header, empty messages, `hdr.active.size = sys.circuits.size`, fixed-trace
heights, `logDegrees ≤ sys.maxLogDegree`, AND `P.rejectInactivePreprocessed = true →
Admissible.fixedActiveOk sys pre = true` directly from `verifyCompactSingleSpongeAccepts`. -/
theorem outerCompactAccept_facts_sponge {fslots slots width : ℕ}
    {P : Profile} {s₀ : Digest} {k : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hdec : decodeKey (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
    (hks : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d))
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hacc : verifyCompactSingleSpongeAccepts P s₀ f
      (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) pubBytes pfBytes = true) :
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
    have hsh : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d).compactShape =
        (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape := compactShape_keyWith k d
    rw [hsh] at hacc
    cases hc : CertiFri.P3.Wire.decodeClaims pubBytes with
    | none => simp [hc] at hacc
    | some claims =>
      cases hp : decodeCompactV6 (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape
          pfBytes with
      | none => simp [hc, hp] at hacc
      | some p =>
        simp only [hc, hp, Bool.and_eq_true] at hacc
        obtain ⟨⟨hpreChk, hver⟩, _⟩ := hacc
        have hcomp : compactSingleOf
            (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).compactShape pubBytes pfBytes =
            ⟨claims, p⟩ := by
          simp [compactSingleOf, hc, hp]
        have hpreEq : pre = (SAttemptPruned.mk claims p).preamble := by
          dsimp only [pre, outerCompactPreamble]; rw [hcomp]
        have hcov := CertiFri.P3.ByteFaithful.singleCovered_of_preambleChecks (a := ⟨claims, p⟩) hpreChk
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
    (hdec : decodeZkKey (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) =
      some (CertiFri.P3.KeygenZk.zkKeyWith k d))
    (hks : (CertiFri.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d))
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {pubBytes pfBytes : ByteArray}
    (hacc : verifyCompactZkSpongeAccepts P s₀ f
      (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) pubBytes pfBytes = true) :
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
    cases hc : CertiFri.P3.Wire.decodeClaims pubBytes with
    | none => simp [hc] at hacc
    | some claims =>
      cases hp : decodeCompactV6Zk (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape
          pfBytes with
      | none => simp [hc, hp] at hacc
      | some p =>
        simp only [hc, hp, Bool.and_eq_true] at hacc
        obtain ⟨⟨⟨hw, hsc⟩, hver⟩, _⟩ := hacc
        have hcomp : CertiFri.P3.CompactZkTransfer.compactZkSingleOf
            (CertiFri.P3.KeygenZk.zkKeyWith k default).compactShape pubBytes pfBytes =
            ⟨claims, p⟩ := by
          simp [CertiFri.P3.CompactZkTransfer.compactZkSingleOf, hc, hp, hw]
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
    (hdec : decodeKey (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
    (hks : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d))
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
    (hdec : decodeKey (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d))
    (hks : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d))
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
    (hdec : decodeZkKey (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) =
      some (CertiFri.P3.KeygenZk.zkKeyWith k d))
    (hks : (CertiFri.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d))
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
    (hdec : decodeZkKey (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) =
      some (CertiFri.P3.KeygenZk.zkKeyWith k d))
    (hks : (CertiFri.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d))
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

private theorem avg_measProb_iff_congr {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {S : Type*} [Fintype S] {P Q : (X → Y) → S → Prop}
    {d1 : ∀ H, DecidablePred (P H)} {d2 : ∀ H, DecidablePred (Q H)}
    {ψ : (X → Y) → QState S} {b : ℝ}
    (hPQ : ∀ H a, P H a ↔ Q H a)
    (hb : (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, @measProb S _ (Q H) (d2 H) (ψ H) ≤ b) :
    (1 / (Fintype.card (X → Y) : ℝ)) * ∑ H, @measProb S _ (P H) (d1 H) (ψ H) ≤ b := by
  refine (le_of_eq ?_).trans hb
  congr 1
  exact Finset.sum_congr rfl fun H _ => measProb_congr_pred_shipped (hPQ H) rfl

private theorem avg_measProb_mono_shipped {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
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

private theorem avg_measProb_le_add_keygen {X Y D_out : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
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

private theorem avg_measProb_le_add3_keygen {X Y D_out : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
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

private theorem avg_measProb_le_add_sum_fin_keygen {X Y D_out : Type*}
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

private theorem qrom61_two_term_le_max_shipped {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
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

private theorem qrom63_5_two_term_le_max_shipped {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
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

private theorem keyWith_decode_toSystem_of_parts
    {k : Key} {sys : System Goldilocks Digest} {d₀ : Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.preprocessedCommit = some #[d₀]) (d : Digest) :
    decodeKey (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d) ∧
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d) := by
  have hck_def : (CertiFri.P3.ByteLinkPinnedFixed.keyWith k default).check = true := by
    rw [CertiFri.P3.VerifyBytesPinnedKeyed.keyWith_check k default d₀,
      CertiFri.P3.VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
    exact hck
  exact ⟨CertiFri.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck_def d,
    CertiFri.P3.VerifyBytesUnpinnedBase.toSystem_keyWith hks hroot d⟩

private theorem keyWith_decode_toSystem_of_imported
    {P : Profile} {pre : Preset} {vkBytes : ByteArray} {k : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hks : k.toSystem = some sys)
    (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true) (d : Digest) :
    decodeKey (encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d)) =
      some (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d) ∧
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith k d).toSystem = some (sys.withFixedCommit d) := by
  obtain ⟨k', sys', hdec', hks', hw, hck, -, hroot, -⟩ := keyChecksOneShardImported_spec hchk
  rw [hdec] at hdec'; cases hdec'
  rw [hks] at hks'; cases hks'
  exact keyWith_decode_toSystem_of_parts hw hck hks hroot d

private theorem zkKeyWith_decode_toSystem_of_parts
    {k : ZkKey} {sys : System Goldilocks Digest} {d₀ : Digest}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some sys)
    (hroot : k.key.preprocessedCommit = some #[d₀]) (d : Digest) :
    decodeZkKey (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) =
      some (CertiFri.P3.KeygenZk.zkKeyWith k d) ∧
    (CertiFri.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d) := by
  have hck_def : (CertiFri.P3.KeygenZk.zkKeyWith k default).check = true := by
    rw [CertiFri.P3.VerifyBytesZkKeyed.zkKeyWith_check k default d₀,
      CertiFri.P3.VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
    exact hck
  exact ⟨CertiFri.P3.VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hck_def d,
    CertiFri.P3.VerifyBytesZkSingleImported.toSystem_zkKeyWith hks hroot d⟩

private theorem zkKeyWith_decode_toSystem_of_imported
    {P : Profile} {pre : HidingPreset} {vkBytes : ByteArray} {k : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeZkKey vkBytes = some k) (hks : k.toSystem = some sys)
    (hchk : P.zkKeyChecksSingleImported pre vkBytes T false true = true) (d : Digest) :
    decodeZkKey (encodeZkKey (CertiFri.P3.KeygenZk.zkKeyWith k d)) =
      some (CertiFri.P3.KeygenZk.zkKeyWith k d) ∧
    (CertiFri.P3.KeygenZk.zkKeyWith k d).toSystem = some (sys.withFixedCommit d) := by
  obtain ⟨k', sys', H⟩ := CertiFri.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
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
    {argsOf : Digest8 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T] ∧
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
    {argsOf : Digest8 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₁ := by
  cases hEq; exact h

private theorem verifiedFrontendProgram_cast_shipped {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest8 → List (SourceValue Fp)}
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
    CertiFri.Stark.Admissible.constraintsPlainOk sys = true := by
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedPlainOk, hfam] at hplain
  exact hplain

private theorem lookupRows_lt_of_aiurProfile_shipped
    {key : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hbs : Pinned.pinnedBuild key = some sys)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) (Pinned.aiurProfile key).bounds.toBounds pa) :
    CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ (Pinned.aiurProfile key).bounds.lookupRows at hlk
  rw [Pinned.aiurProfile_bounds hbs] at hlk
  exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) (lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key))

private theorem lookupRows_lt_of_ixVm2p23_shipped
    {sys : System Goldilocks Digest} {B : BatchBounds} {d : Digest}
    (hshape : IxVm2p23_4096ShShape sys B)
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hcov : BatchCoveredPinned (sys.withFixedCommit d) B.toBounds pa) :
    CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble + 1 < 2 ^ 63 := by
  have hlk := hcov.rows.lookupRows
  change CertiFri.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys
      pa.batch.preamble ≤ B.lookupRows at hlk
  have hitem := hshape.hrowItem
  dsimp only [CertiFri.Exec.Stark.rowItemBound, CertiFri.Stark.BatchBounds.toBounds] at hitem
  omega

private structure DriverIxVMSetupShipped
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
    entryIdx (fun d : Digest8 => (List.ofFn d).map .field) (fun d : Digest8 => List.ofFn d)
  hProgL : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source l.entry L.cert
  hUnit : L.result = .tuple []
  hfixedOk : sys.FixedOk
  hplainC : CertiFri.Stark.Admissible.constraintsPlainOk sys = true
  hbs : Pinned.pinnedBuild key = some sys
  hcpow : sys.fri.commitPowBits ≤ 32

private theorem exists_driverIxVMSetupShipped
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
      constFold partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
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
    programLink_of_cert_exact_shipped hb hex hk hsys (rootFactsFields8_of_checks hroot')
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields8_of_checks_result hroot')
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
    hfixedOk := (CertiFri.Stark.System.admissible_sound hadm).1,
    hplainC := hplainC, hbs := hbs, hcpow := hcpow }⟩

private structure FrontendSetupShipped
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
    entryIdxF (fun d : Digest8 => (List.ofFn d).map .field) (fun d : Digest8 => List.ofFn d)
  hProgF : VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
    cF.linked.prepared.environment.source cF.publicEntry
    (fun d => (List.ofFn d).map .field) LF.cert
  hUnit : LF.result = .tuple []
  hfixedOk : sysF.FixedOk
  hplainC : CertiFri.Stark.Admissible.constraintsPlainOk sysF = true
  hbs : Pinned.pinnedBuild keyF = some sysF
  hcpow : sysF.fri.commitPowBits ≤ 32

private theorem exists_frontendSetupShipped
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
    (hrootF : rootChecksFields8B certF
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
    programLink_of_cert_exact_shipped hbF hexF hkF hsysF (rootFactsFields8_of_checks hrootF')
  have hLUnitF : LF.result = .tuple [] := hLresF.trans (rootFactsFields8_of_checks_result hrootF')
  have hProgF0 := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF
  have hProgF := verifiedFrontendProgram_cast_shipped hLcertF hProgF0
  have hplainCF := constraintsPlainOk_of_keyedPlainOk_shipped hsysF hcommitF hplainF hfixedF
  obtain ⟨_, _, sysF', hsysF', hbsF, -, hadmF, _, _⟩ := Pinned.keyOk_checks hkeyF
  rw [hsysF] at hsysF'; cases hsysF'
  obtain ⟨_, _, _, hcpowF, _, _, _⟩ := keyOk_to_innerV6_checked hkeyF hsysF
  exact ⟨{
    hPinFacts := hfactsF.1, hClaimLen := hfactsF.2.1, hImported := hfactsF.2.2,
    LF := LF, hProgF := hProgF, hUnit := hLUnitF,
    hfixedOk := (CertiFri.Stark.System.admissible_sound hadmF).1,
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

private theorem le_shippedOuter2StepMax_1 (BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ shippedOuter2StepMax BV BO := le_max_left _ _
private theorem le_shippedOuter2StepMax_2 (BV BO : BatchBounds) :
    starkSpongeMaxSteps BO.toBounds 32 ≤ shippedOuter2StepMax BV BO := le_max_right _ _
private theorem le_shippedOuter2ChunkMax_1 (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ shippedOuter2ChunkMax sysV BV sysO BO := le_max_left _ _
private theorem le_shippedOuter2ChunkMax_2 (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    singleSpongeChunkMax sysO BO.toBounds 3 32 ≤ shippedOuter2ChunkMax sysV BV sysO BO := le_max_right _ _
private theorem le_shippedOuter2RowMax_1 (sysV sysO : System Goldilocks Digest) :
    pinnedSpongeRowMax sysV 3 3 ≤ shippedOuter2RowMax sysV sysO := le_max_left _ _
private theorem le_shippedOuter2RowMax_2 (sysV sysO : System Goldilocks Digest) :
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

private theorem le_shippedOuter3StepMax_1 (BF BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BF.toBounds 32 ≤ shippedOuter3StepMax BF BV BO := le_max_left _ _
private theorem le_shippedOuter3StepMax_2 (BF BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ shippedOuter3StepMax BF BV BO :=
  (le_max_left _ _).trans (le_max_right _ _)
private theorem le_shippedOuter3StepMax_3 (BF BV BO : BatchBounds) :
    starkSpongeMaxSteps BO.toBounds 32 ≤ shippedOuter3StepMax BF BV BO :=
  (le_max_right _ _).trans (le_max_right _ _)
private theorem le_shippedOuter3ChunkMax_1 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysF BF.toBounds 3 32 ≤ shippedOuter3ChunkMax sysF BF sysV BV sysO BO :=
  le_max_left _ _
private theorem le_shippedOuter3ChunkMax_2 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ shippedOuter3ChunkMax sysF BF sysV BV sysO BO :=
  (le_max_left _ _).trans (le_max_right _ _)
private theorem le_shippedOuter3ChunkMax_3 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (BO : BatchBounds) :
    singleSpongeChunkMax sysO BO.toBounds 3 32 ≤ shippedOuter3ChunkMax sysF BF sysV BV sysO BO :=
  (le_max_right _ _).trans (le_max_right _ _)
private theorem le_shippedOuter3RowMax_1 (sysF sysV sysO : System Goldilocks Digest) :
    pinnedSpongeRowMax sysF 3 3 ≤ shippedOuter3RowMax sysF sysV sysO := le_max_left _ _
private theorem le_shippedOuter3RowMax_2 (sysF sysV sysO : System Goldilocks Digest) :
    pinnedSpongeRowMax sysV 3 3 ≤ shippedOuter3RowMax sysF sysV sysO :=
  (le_max_left _ _).trans (le_max_right _ _)
private theorem le_shippedOuter3RowMax_3 (sysF sysV sysO : System Goldilocks Digest) :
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
    (singleZkSpongeRowMax sysO kO.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen)

/-- Shared finite QRO query domain for `CompiledIxVM` + shipped hiding `OuterZkCompact`. -/
abbrev ShippedOuterZk2SpongeQuery (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :=
  SharedSpongeQuery (shippedOuterZk2StepMax BV BO)
    (shippedOuterZk2ChunkMax sysV BV sysO kO BO) (shippedOuterZk2RowMax sysV sysO kO)

private theorem le_shippedOuterZk2StepMax_1 (BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ shippedOuterZk2StepMax BV BO := le_max_left _ _
private theorem le_shippedOuterZk2StepMax_2 (BV BO : BatchBounds) :
    starkSpongeMaxSteps BO.toBounds 32 ≤ shippedOuterZk2StepMax BV BO := le_max_right _ _
private theorem le_shippedOuterZk2ChunkMax_1 (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ shippedOuterZk2ChunkMax sysV BV sysO kO BO :=
  le_max_left _ _
private theorem le_shippedOuterZk2ChunkMax_2 (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    singleZkSpongeChunkMax sysO kO.hidingParams BO.toBounds 3 32 ≤
      shippedOuterZk2ChunkMax sysV BV sysO kO BO := le_max_right _ _
private theorem le_shippedOuterZk2RowMax_1 (sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    pinnedSpongeRowMax sysV 3 3 ≤ shippedOuterZk2RowMax sysV sysO kO := le_max_left _ _
private theorem le_shippedOuterZk2RowMax_2 (sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    singleZkSpongeRowMax sysO kO.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen ≤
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
      (singleZkSpongeRowMax sysO kO.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen))

/-- Shared finite QRO query domain for `Frontend + CompiledIxVM` + hiding `OuterZkCompact`. -/
abbrev ShippedOuterZk3SpongeQuery (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :=
  SharedSpongeQuery (shippedOuterZk3StepMax BF BV BO)
    (shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO BO) (shippedOuterZk3RowMax sysF sysV sysO kO)

private theorem le_shippedOuterZk3StepMax_1 (BF BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BF.toBounds 32 ≤ shippedOuterZk3StepMax BF BV BO := le_max_left _ _
private theorem le_shippedOuterZk3StepMax_2 (BF BV BO : BatchBounds) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ shippedOuterZk3StepMax BF BV BO :=
  (le_max_left _ _).trans (le_max_right _ _)
private theorem le_shippedOuterZk3StepMax_3 (BF BV BO : BatchBounds) :
    starkSpongeMaxSteps BO.toBounds 32 ≤ shippedOuterZk3StepMax BF BV BO :=
  (le_max_right _ _).trans (le_max_right _ _)
private theorem le_shippedOuterZk3ChunkMax_1 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysF BF.toBounds 3 32 ≤ shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO BO :=
  le_max_left _ _
private theorem le_shippedOuterZk3ChunkMax_2 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO BO :=
  (le_max_left _ _).trans (le_max_right _ _)
private theorem le_shippedOuterZk3ChunkMax_3 (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (sysO : System Goldilocks Digest) (kO : ZkKey) (BO : BatchBounds) :
    singleZkSpongeChunkMax sysO kO.hidingParams BO.toBounds 3 32 ≤
      shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO BO :=
  (le_max_right _ _).trans (le_max_right _ _)
private theorem le_shippedOuterZk3RowMax_1 (sysF sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    pinnedSpongeRowMax sysF 3 3 ≤ shippedOuterZk3RowMax sysF sysV sysO kO := le_max_left _ _
private theorem le_shippedOuterZk3RowMax_2 (sysF sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    pinnedSpongeRowMax sysV 3 3 ≤ shippedOuterZk3RowMax sysF sysV sysO kO :=
  (le_max_left _ _).trans (le_max_right _ _)
private theorem le_shippedOuterZk3RowMax_3 (sysF sysV sysO : System Goldilocks Digest) (kO : ZkKey) :
    singleZkSpongeRowMax sysO kO.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen ≤
      shippedOuterZk3RowMax sysF sysV sysO kO :=
  (le_max_right _ _).trans (le_max_right _ _)

private noncomputable def twoPlainKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sys₁ T₁).bind fun d₁ =>
    (sharedPlainKeygenComp stepMax chunkMax rowMax sys₂ T₂).bind fun d₂ =>
      .pure (d₁, d₂)

private theorem queryBound_twoPlainKeygenComp_1 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) :
    (twoPlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys₁ sys₂ T₁ T₂).QueryBound
      (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sys₁ T₁).bind fun _ =>
    ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sys₂ T₂).bind fun _ =>
      show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

private theorem queryBound_twoPlainKeygenComp_2 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks) :
    (twoPlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys₁ sys₂ T₁ T₂).QueryBound
      (fixedRootQueries starkModel sys₂ T₂ + fixedRootQueries starkModel sys₁ T₁) :=
  (queryBound_twoPlainKeygenComp_1 stepMax chunkMax rowMax sys₁ sys₂ T₁ T₂).mono (by omega)

private theorem run_twoPlainKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ : System Goldilocks Digest) (T₁ T₂ : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (twoPlainKeygenComp stepMax chunkMax rowMax sys₁ sys₂ T₁ T₂).run H =
      (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
       sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H) := by
  simp [twoPlainKeygenComp, OracleComp.run_bind, OracleComp.run_pure, run_sharedPlainKeygenComp s₀]

private noncomputable def threePlainKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × Digest) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sys₁ T₁).bind fun d₁ =>
    (sharedPlainKeygenComp stepMax chunkMax rowMax sys₂ T₂).bind fun d₂ =>
      (sharedPlainKeygenComp stepMax chunkMax rowMax sys₃ T₃).bind fun d₃ =>
        .pure (d₁, d₂, d₃)

private theorem queryBound_threePlainKeygenComp_1 {fslots slots width : ℕ}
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

private theorem queryBound_threePlainKeygenComp_2 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks) :
    (threePlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).QueryBound
      (fixedRootQueries starkModel sys₂ T₂ +
        (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₃ T₃)) :=
  (queryBound_threePlainKeygenComp_1 stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).mono (by omega)

private theorem queryBound_threePlainKeygenComp_3 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks) :
    (threePlainKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).QueryBound
      (fixedRootQueries starkModel sys₃ T₃ +
        (fixedRootQueries starkModel sys₁ T₁ + fixedRootQueries starkModel sys₂ T₂)) :=
  (queryBound_threePlainKeygenComp_1 stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).mono (by omega)

private theorem run_threePlainKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sys₁ sys₂ sys₃ : System Goldilocks Digest) (T₁ T₂ T₃ : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (threePlainKeygenComp stepMax chunkMax rowMax sys₁ sys₂ sys₃ T₁ T₂ T₃).run H =
      (sharedFixedRootH s₀ sys₁ T₁ stepMax chunkMax rowMax H,
       sharedFixedRootH s₀ sys₂ T₂ stepMax chunkMax rowMax H,
       sharedFixedRootH s₀ sys₃ T₃ stepMax chunkMax rowMax H) := by
  simp [threePlainKeygenComp, OracleComp.run_bind, OracleComp.run_pure, run_sharedPlainKeygenComp s₀]

private noncomputable def twoPlainZkKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysV sysO : System Goldilocks Digest) (TV TO : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × Digest) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun dV =>
    (sharedZkKeygenComp stepMax chunkMax rowMax sysO TO
      CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk).bind fun dO =>
      .pure (dV, dO)

private theorem queryBound_twoPlainZkKeygenComp_1 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysV sysO : System Goldilocks Digest) (TV TO : FixedTrace Goldilocks) :
    (twoPlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysV sysO TV TO).QueryBound
      (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun _ =>
    ((queryBound_sharedZkKeygenComp stepMax chunkMax rowMax sysO TO
        CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk).bind fun _ =>
      show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

private theorem queryBound_twoPlainZkKeygenComp_2 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysV sysO : System Goldilocks Digest) (TV TO : FixedTrace Goldilocks) :
    (twoPlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysV sysO TV TO).QueryBound
      (fixedRootQueriesZk starkModel sysO TO + fixedRootQueries starkModel sysV TV) :=
  (queryBound_twoPlainZkKeygenComp_1 stepMax chunkMax rowMax sysV sysO TV TO).mono (by omega)

private theorem run_twoPlainZkKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sysV sysO : System Goldilocks Digest) (TV TO : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (twoPlainZkKeygenComp stepMax chunkMax rowMax sysV sysO TV TO).run H =
      (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
         stepMax chunkMax rowMax H) := by
  simp [twoPlainZkKeygenComp, OracleComp.run_bind, OracleComp.run_pure,
    run_sharedPlainKeygenComp s₀, run_sharedZkKeygenComp]

private noncomputable def threePlainZkKeygenComp {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × Digest × Digest) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sysF TF).bind fun dF =>
    (sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun dV =>
      (sharedZkKeygenComp stepMax chunkMax rowMax sysO TO
        CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk).bind fun dO =>
        .pure (dF, dV, dO)

private theorem queryBound_threePlainZkKeygenComp_1 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks) :
    (threePlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysF sysV sysO TF TV TO).QueryBound
      (fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO)) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sysF TF).bind fun _ =>
    (queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun _ =>
      ((queryBound_sharedZkKeygenComp stepMax chunkMax rowMax sysO TO
          CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk).bind fun _ =>
        show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

private theorem queryBound_threePlainZkKeygenComp_2 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks) :
    (threePlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysF sysV sysO TF TV TO).QueryBound
      (fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO)) :=
  (queryBound_threePlainZkKeygenComp_1 stepMax chunkMax rowMax sysF sysV sysO TF TV TO).mono (by omega)

private theorem queryBound_threePlainZkKeygenComp_3 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks) :
    (threePlainZkKeygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysF sysV sysO TF TV TO).QueryBound
      (fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) :=
  (queryBound_threePlainZkKeygenComp_1 stepMax chunkMax rowMax sysF sysV sysO TF TV TO).mono (by omega)

private theorem run_threePlainZkKeygenComp {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (sysF sysV sysO : System Goldilocks Digest) (TF TV TO : FixedTrace Goldilocks)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (threePlainZkKeygenComp stepMax chunkMax rowMax sysF sysV sysO TF TV TO).run H =
      (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
       sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
         stepMax chunkMax rowMax H) := by
  simp [threePlainZkKeygenComp, OracleComp.run_bind, OracleComp.run_pure,
    run_sharedPlainKeygenComp s₀, run_sharedZkKeygenComp]

end CompositionInfra

section ShippedTransparentOuterQrom

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCapV : Nat}
  {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
  {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
  {frontOptsV : FrontOptions} {frV : Front}
  (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
  {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
  {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)} {idV : String → Except String Nat}
  {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
  {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
  {keyV : Key} {sysV : System Goldilocks Digest}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV = true)
  (hDepthCapV : groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV : checkStaticHfuelParametric false rowCapV fuelEraseMinV
    certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth
    bindSlopeV bindSlackV
    (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      rowCapV) 0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)

include hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-- **Single-Hop Transparent `OuterCompact` Option C (`SingleCircuit`, `~61.5b` per-term / `~61.0b`
max) + `CompiledIxVM` (`VSet.{u}`):** composes `CompiledIxVM` with ANY shipped 1-shard transparent
`OuterCompact` verifier (`CompressWrap::verify_root` OR `FixedHop::verify_root`) over ONE shared
ideal-sponge + Merkle standard QRO. ZERO `MirrorBridge`, ZERO `balanceKeyOk`, ZERO `statementOk`! -/
theorem compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap
    {PO : Profile} (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest8,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuter2StepMax BV PO.bounds
  let cM := shippedOuter2ChunkMax sysV BV sysO PO.bounds
  let rM := shippedOuter2RowMax sysV sysO
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuter2StepMax_1 BV PO.bounds) (le_shippedOuter2ChunkMax_1 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_1 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hpreO hdecO hksO hchkO
    s₀ (le_shippedOuter2StepMax_2 BV PO.bounds) (le_shippedOuter2ChunkMax_2 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_2 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    exact avg_measProb_le_add_keygen (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_imported hdecO hksO hchkO
        (sharedFixedRootH s₀ sysO TO sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV,
        shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom61_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Single-Hop Transparent `OuterCompact` Option B (`MixedStrict`, `PO.rejectInactivePreprocessed = true`,
`~61.5b` per-term / `~61.0b` max) + `CompiledIxVM` (`VSet.{u}`):** composes `CompiledIxVM` with ANY
shipped 1-shard transparent `OuterCompact` verifier (`CompressWrap` OR `FixedHop`). -/
theorem compiled_ixvm_shippedOuterCompact_mixedStrict_qrom61_strict_withCap
    {PO : Profile} (hrejO : PO.rejectInactivePreprocessed = true)
    (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2MixedLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest8,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuter2StepMax BV PO.bounds
  let cM := shippedOuter2ChunkMax sysV BV sysO PO.bounds
  let rM := shippedOuter2RowMax sysV sysO
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuter2StepMax_1 BV PO.bounds) (le_shippedOuter2ChunkMax_1 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_1 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hpreO hdecO hksO hchkO
    s₀ (le_shippedOuter2StepMax_2 BV PO.bounds) (le_shippedOuter2ChunkMax_2 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_2 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    exact avg_measProb_le_add_keygen (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_imported hdecO hksO hchkO
        (sharedFixedRootH s₀ sysO TO sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV,
        shippedOuterCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrejO outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom61_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` + `OuterCompact64Shape`) Transparent
`OuterCompact` Option C (`SingleCircuit`) + `CompiledIxVM` (`VSet.{u}`):** composes `CompiledIxVM`
(`BatchLogDegLE 23`) with ANY shipped 1-shard transparent `OuterCompact` verifier (`balanced ≤ 22`,
`fast ≤ 24`, `ultraZk ≤ 19`). -/
theorem compiled_ixvm_shippedOuterCompact_single_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.wireOk = true) (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOk sysO TO = true)
    (hshapeO : OuterCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest8,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuter2StepMax BV PO.bounds
  let cM := shippedOuter2ChunkMax sysV BV sysO PO.bounds
  let rM := shippedOuter2RowMax sysV sysO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_shippedOuter2StepMax_1 BV PO.bounds) (le_shippedOuter2ChunkMax_1 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_1 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hckO hksO hrootO
    hTO hshapeO (le_shippedOuter2StepMax_2 BV PO.bounds)
    (le_shippedOuter2ChunkMax_2 sysV BV sysO PO.bounds) (le_shippedOuter2RowMax_2 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_parts hwO hckO hksO hrootO
        (sharedFixedRootH s₀ sysO TO sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
        shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` + `OuterCompact64Shape`) Transparent
`OuterCompact` Option B (`MixedStrict`, `PO.rejectInactivePreprocessed = true`) + `CompiledIxVM`.** -/
theorem compiled_ixvm_shippedOuterCompact_mixedStrict_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) (hrejO : PO.rejectInactivePreprocessed = true)
    {kO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.wireOk = true) (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOk sysO TO = true)
    (hshapeO : OuterCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2MixedLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest8,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuter2StepMax BV PO.bounds
  let cM := shippedOuter2ChunkMax sysV BV sysO PO.bounds
  let rM := shippedOuter2RowMax sysV sysO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_shippedOuter2StepMax_1 BV PO.bounds) (le_shippedOuter2ChunkMax_1 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_1 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hckO hksO hrootO
    hTO hshapeO (le_shippedOuter2StepMax_2 BV PO.bounds)
    (le_shippedOuter2ChunkMax_2 sysV BV sysO PO.bounds) (le_shippedOuter2RowMax_2 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_parts hwO hckO hksO hrootO
        (sharedFixedRootH s₀ sysO TO sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
        shippedOuterCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrejO outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Two-Run (`Binding + {Check,CheckEnv}`, zero factor-of-2 loss on `sysV`) Full-Cap
(`~61.5b`/`~61.0b`) + Shipped Transparent `OuterCompact` Option C (`SingleCircuit`).** -/
theorem compiled_ixvm_two_run_shippedOuterCompact_single_qrom61_strict_withCap
    {PO : Profile} (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dB dA : Digest8,
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuter2StepMax BV PO.bounds
  let cM := shippedOuter2ChunkMax sysV BV sysO PO.bounds
  let rM := shippedOuter2RowMax sysV sysO
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuter2StepMax_1 BV PO.bounds) (le_shippedOuter2ChunkMax_1 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_1 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hpreO hdecO hksO hchkO
    s₀ (le_shippedOuter2StepMax_2 BV PO.bounds) (le_shippedOuter2ChunkMax_2 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_2 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    exact avg_measProb_le_add_keygen (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, hNot⟩ := hBad
      have hrun := run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBB := Classical.byContradiction fun hnb =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
      have hFBA := Classical.byContradiction fun hna =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
        (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQB_acc.2.1) hclB hFBB
      have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
        (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQA_acc.2.1) hclA hFBA
      have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_imported hdecO hksO hchkO
        (sharedFixedRootH s₀ sysO TO sM cM rM H)
      exact hNot ⟨ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA,
        shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom61_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Two-Run (`Binding + {Check,CheckEnv}`, zero factor-of-2 loss on `sysV`) Tightened
`64.0b`/`63.5b` (`IxVm2p23` + `OuterCompact64Shape`) + Shipped Transparent `OuterCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterCompact_single_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.wireOk = true) (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOk sysO TO = true)
    (hshapeO : OuterCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dB dA : Digest8,
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuter2StepMax BV PO.bounds
  let cM := shippedOuter2ChunkMax sysV BV sysO PO.bounds
  let rM := shippedOuter2RowMax sysV sysO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
    (le_shippedOuter2StepMax_1 BV PO.bounds) (le_shippedOuter2ChunkMax_1 sysV BV sysO PO.bounds)
    (le_shippedOuter2RowMax_1 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hckO hksO hrootO
    hTO hshapeO (le_shippedOuter2StepMax_2 BV PO.bounds)
    (le_shippedOuter2ChunkMax_2 sysV BV sysO PO.bounds) (le_shippedOuter2RowMax_2 sysV sysO)
    (twoPlainKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, hNot⟩ := hBad
      have hrun := run_twoPlainKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBB := Classical.byContradiction fun hnb =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inl hnb⟩
      have hFBA := Classical.byContradiction fun hna =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inr hna⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
        (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQB_acc.2.1) hclB hFBB
      have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
        (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQA_acc.2.1) hclA hFBA
      have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_parts hwO hckO hksO hrootO
        (sharedFixedRootH s₀ sysO TO sM cM rM H)
      exact hNot ⟨ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA,
        shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-! ### 3B. Explicit `no-False` (`Check`, `CheckEnv`, `Binding + {Check,CheckEnv}`) Headlines
with Shipped Transparent `OuterCompact` -/

/-- **Single-Hop Transparent `OuterCompact` Option C + `Check` `no-False` (`VSet.{u}`, full-cap
`~61.5b`/`~61.0b`):** explicit `IxVMNoFalseRunCollision` + `OuterTiling2CompressWrapMirrorLenientHolds`. -/
theorem compiled_ixvm_shippedOuterCompact_single_check_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hpreO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.2⟩

/-- **Single-Hop Transparent `OuterCompact` Option C + `CheckEnv` `no-False` (`VSet.{u}`, full-cap
`~61.5b`/`~61.0b`):** explicit `IxVMNoFalseCheckEnvRunCollision` + `OuterTiling2CompressWrapMirrorLenientHolds`. -/
theorem compiled_ixvm_shippedOuterCompact_single_checkEnv_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hpreO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.2⟩

/-- **Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` + `OuterCompact64Shape`) Transparent
`OuterCompact` Option C + `CheckEnv` `no-False` (`VSet.{u}`).** -/
theorem compiled_ixvm_shippedOuterCompact_single_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.wireOk = true) (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOk sysO TO = true)
    (hshapeO : OuterCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_shippedOuterCompact_single_qrom63_5_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV PO hwO hckO hksO hrootO hTO hshapeO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hDegV, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hDegV, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + Check` `no-False` (`VSet.{u}`, full-cap `~61.5b`/`~61.0b`) + Shipped
Transparent `OuterCompact` Option C:** explicit `IxVMNoFalseBindingAndCheckCollision`. -/
theorem compiled_ixvm_two_run_shippedOuterCompact_single_binding_check_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hpreO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + CheckEnv` `no-False` (`VSet.{u}`, full-cap `~61.5b`/`~61.0b`) + Shipped
Transparent `OuterCompact` Option C:** explicit `IxVMNoFalseBindingAndCheckEnvCollision`. -/
theorem compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hpreO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + Check` `no-False` (`VSet.{u}`, tightened `64.0b`/`63.5b` `IxVm2p23` +
`OuterCompact64Shape`) + Shipped Transparent `OuterCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterCompact_single_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.wireOk = true) (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOk sysO TO = true)
    (hshapeO : OuterCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterCompact_single_qrom63_5_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV PO hwO hckO hksO hrootO hTO hshapeO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + CheckEnv` `no-False` (`VSet.{u}`, tightened `64.0b`/`63.5b` `IxVm2p23` +
`OuterCompact64Shape`) + Shipped Transparent `OuterCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.wireOk = true) (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOk sysO TO = true)
    (hshapeO : OuterCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuter2StepMax BV PO.bounds
    let chunkMax := shippedOuter2ChunkMax sysV BV sysO PO.bounds
    let rowMax := shippedOuter2RowMax sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuter2SpongeQuery sysV BV sysO PO.bounds × (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuter2SpongeQuery sysV BV sysO PO.bounds → PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterCompact_single_qrom63_5_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV PO hwO hckO hksO hrootO hTO hshapeO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.2⟩

/-! ### 3C. 3-Circuit Single-Shared-QRO: `Frontend → IxonLite → Compiled IxVM` + Shipped
Transparent `OuterCompact` -/

section FrontendTransparentOuterQrom

variable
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
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
  (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF = true)
  (hDepthCapF : groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF : checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
    0 = true)
  (hTF : fixedTraceOk sysF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF
  hDepthCapF hHfuelF hTF

/-- **3-Circuit Full-Cap (`~61.5b`-per-term) `Frontend (verifyElabIxonLitePure) → IxonLite →
Compiled IxVM` + Shipped Transparent `OuterCompact` Option C:** composes all three circuits over
ONE shared `ShippedOuter3SpongeQuery`. -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_qrom61_5_strict_withCap
    {PO : Profile} (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter3StepMax BF BV PO.bounds
    let chunkMax := shippedOuter3ChunkMax sysF BF sysV BV sysO PO.bounds
    let rowMax := shippedOuter3RowMax sysF sysV sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptV : Digest × Digest × Digest →
        ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dF dV : Digest8,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ dF dV : Digest8,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptV outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuter3StepMax BF BV PO.bounds
  let cM := shippedOuter3ChunkMax sysF BF sysV BV sysO PO.bounds
  let rM := shippedOuter3RowMax sysF sysV sysO
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_shippedOuter3StepMax_1 BF BV PO.bounds) (le_shippedOuter3ChunkMax_1 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_1 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuter3StepMax_2 BF BV PO.bounds) (le_shippedOuter3ChunkMax_2 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_2 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hpreO hdecO hksO hchkO
    s₀ (le_shippedOuter3StepMax_3 BF BV PO.bounds) (le_shippedOuter3ChunkMax_3 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_3 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hQV_acc, hQO_acc, dF, dV, hclF, hclV, hNot⟩ := hBad
    have hrun := run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
    have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_aiurProfile_shipped SF.hbs hQF_acc.2.1) hclF hFBF
    have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV
    have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_imported hdecO hksO hchkO
      (sharedFixedRootH s₀ sysO TO sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
      shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)).trans_eq (by push_cast; ring)

/-- **3-Circuit Full-Cap (`~61.5b`-per-term) `Frontend → IxonLite → Compiled IxVM` Two-Run
`Binding + Check` `no-False` + Shipped Transparent `OuterCompact` Option C** (zero factor-of-2 loss
on `sysV`!). -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_check_no_False_VSet_qrom61_5_strict_withCap
    {PO : Profile} (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter3StepMax BF BV PO.bounds
    let chunkMax := shippedOuter3ChunkMax sysF BF sysV BV sysO PO.bounds
    let rowMax := shippedOuter3RowMax sysF sysV sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptB attemptA : Digest × Digest × Digest →
        ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                 @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptB attemptA outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuter3StepMax BF BV PO.bounds
  let cM := shippedOuter3ChunkMax sysF BF sysV BV sysO PO.bounds
  let rM := shippedOuter3RowMax sysF sysV sysO
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_shippedOuter3StepMax_1 BF BV PO.bounds) (le_shippedOuter3ChunkMax_1 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_1 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuter3StepMax_2 BF BV PO.bounds) (le_shippedOuter3ChunkMax_2 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_2 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hpreO hdecO hksO hchkO
    s₀ (le_shippedOuter3StepMax_3 BF BV PO.bounds) (le_shippedOuter3ChunkMax_3 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_3 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hQB_acc, hQA_acc, hQO_acc, dF, dB, dA, refClaimB, refClaimT, refRoleBytes,
      refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ := hBad
    have hrun := run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
    have hFBB := Classical.byContradiction fun hnb =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
    have hFBA := Classical.byContradiction fun hna =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_aiurProfile_shipped SF.hbs hQF_acc.2.1) hclF hFBF
    have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQB_acc.2.1) hclB hFBB
    have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQA_acc.2.1) hclA hFBA
    have hTwo := ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA
    have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_imported hdecO hksO hchkO
      (sharedFixedRootH s₀ sysO TO sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cA, hTwo,
      ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse,
      shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)).trans_eq (by push_cast; ring)

/-- **3-Circuit Full-Cap (`~61.5b`-per-term) `Frontend → IxonLite → Compiled IxVM` Two-Run
`Binding + CheckEnv` `no-False` + Shipped Transparent `OuterCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap
    {PO : Profile} (preO : Preset) (hpreO : preO = .balanced ∨ preO = .fast ∨ preO = .ultraZk)
    {vkBytesO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.keyChecksOneShardImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuter3StepMax BF BV PO.bounds
    let chunkMax := shippedOuter3ChunkMax sysF BF sysV BV sysO PO.bounds
    let rowMax := shippedOuter3RowMax sysF sysV sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptB attemptA : Digest × Digest × Digest →
        ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptB attemptA outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuter3StepMax BF BV PO.bounds
  let cM := shippedOuter3ChunkMax sysF BF sysV BV sysO PO.bounds
  let rM := shippedOuter3RowMax sysF sysV sysO
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_shippedOuter3StepMax_1 BF BV PO.bounds) (le_shippedOuter3ChunkMax_1 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_1 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuter3StepMax_2 BF BV PO.bounds) (le_shippedOuter3ChunkMax_2 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_2 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hpreO hdecO hksO hchkO
    s₀ (le_shippedOuter3StepMax_3 BF BV PO.bounds) (le_shippedOuter3ChunkMax_3 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_3 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hQB_acc, hQA_acc, hQO_acc, dF, dB, dA, refClaimB, refClaimT, refRoleBytes,
      refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ := hBad
    have hrun := run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
    have hFBB := Classical.byContradiction fun hnb =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
    have hFBA := Classical.byContradiction fun hna =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_aiurProfile_shipped SF.hbs hQF_acc.2.1) hclF hFBF
    have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQB_acc.2.1) hclB hFBB
    have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQA_acc.2.1) hclA hFBA
    have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA
    have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_imported hdecO hksO hchkO
      (sharedFixedRootH s₀ sysO TO sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cA, hTwo,
      ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse,
      shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)).trans_eq (by push_cast; ring)

/-- **3-Circuit Tightened `64.0b` (`IxVm2p23` + `OuterCompact64Shape`) `Frontend → IxonLite →
Compiled IxVM` Two-Run `Binding + CheckEnv` `no-False` + Shipped Transparent `OuterCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap
    {BF : BatchBounds} (hshapeF : IxVm2p23_4096ShShape sysF BF)
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.wireOk = true) (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOk sysO TO = true)
    (hshapeO : OuterCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuter3StepMax BF BV PO.bounds
    let chunkMax := shippedOuter3ChunkMax sysF BF sysV BV sysO PO.bounds
    let rowMax := shippedOuter3RowMax sysF sysV sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 (fslotsBound sysO 3) ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptB attemptA : Digest × Digest × Digest →
        ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card (ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuter3SpongeQuery sysF BF sysV BV sysO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + (NTF + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptB attemptA outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuter3StepMax BF BV PO.bounds
  let cM := shippedOuter3ChunkMax sysF BF sysV BV sysO PO.bounds
  let rM := shippedOuter3RowMax sysF sysV sysO
  have hF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
    (le_shippedOuter3StepMax_1 BF BV PO.bounds) (le_shippedOuter3ChunkMax_1 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_1 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SF.hcpow.trans hwidth) (by rw [hshapeF.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
    (le_shippedOuter3StepMax_2 BF BV PO.bounds) (le_shippedOuter3ChunkMax_2 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_2 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hckO hksO hrootO
    hTO hshapeO (le_shippedOuter3StepMax_3 BF BV PO.bounds)
    (le_shippedOuter3ChunkMax_3 sysF BF sysV BV sysO PO.bounds)
    (le_shippedOuter3RowMax_3 sysF sysV sysO)
    (threePlainKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hDegF, hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dF, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
      hclF, hclB, hclA, hFalse, hNot⟩ := hBad
    have hrun := run_threePlainKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hDegF, hnf⟩
    have hFBB := Classical.byContradiction fun hnb =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inl hnb⟩
    have hFBA := Classical.byContradiction fun hna =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inr hna⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_ixVm2p23_shipped hshapeF hQF_acc.2.1) hclF hFBF
    have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
      (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQB_acc.2.1) hclB hFBB
    have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
      (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQA_acc.2.1) hclA hFBA
    have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA
    have ⟨hdec_d, hks_d⟩ := keyWith_decode_toSystem_of_parts hwO hckO hksO hrootO
      (sharedFixedRootH s₀ sysO TO sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cA, hTwo,
      ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse,
      shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)).trans_eq (by push_cast; ring)

end FrontendTransparentOuterQrom

end ShippedTransparentOuterQrom

/-! ## Section 4: Single-Hop Standard-QRO Composition of `CompiledIxVM` & `Frontend`
with Shipped 1-Shard Hiding `--stark-zk` `OuterZkCompact` -/

section ShippedZkOuterQrom

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCapV : Nat}
  {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
  {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
  {frontOptsV : FrontOptions} {frV : Front}
  (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
  {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
  {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)} {idV : String → Except String Nat}
  {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
  {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
  {keyV : Key} {sysV : System Goldilocks Digest}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV = true)
  (hDepthCapV : groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV : checkStaticHfuelParametric false rowCapV fuelEraseMinV
    certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth
    bindSlopeV bindSlackV
    (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      rowCapV) 0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)

include hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-- **Single-Hop Hiding (`--stark-zk`) `OuterZkCompact` Option C (`SingleCircuit`, `~61.5b`
per-term / `~61.0b` max) + `CompiledIxVM` (`VSet.{u}`):** composes `CompiledIxVM` with ANY shipped
1-shard hiding `--stark-zk` `OuterZkCompact` verifier (`CompressWrap::verify_root` OR
`FixedHop::verify_root`, `ultra` / `balanced` / `fast`) over ONE shared QRO with joint classical
pre-adversary keygen (`sharedFixedRootH` + `sharedFixedRootZkH`). -/
theorem compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest8,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
        (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV,
        shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom61_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Single-Hop Hiding (`--stark-zk`) `OuterZkCompact` Option B (`MixedStrict`,
`PO.rejectInactivePreprocessed = true`, `~61.5b` per-term / `~61.0b` max) + `CompiledIxVM`.** -/
theorem compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom61_strict_withCap
    {PO : Profile} (hrejO : PO.rejectInactivePreprocessed = true)
    (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2MixedLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest8,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
        (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV,
        shippedOuterZkCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrejO outerProg
          prepO hmO LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom61_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` + `OuterZkCompact64Shape`) Hiding
(`--stark-zk`) `OuterZkCompact` Option C (`SingleCircuit`) + `CompiledIxVM` (`VSet.{u}`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest8,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hrwO hmlO hckO
    hksO hrootO hTO hshapeO (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_parts hwO hrwO hmlO hckO hksO hrootO
        (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
        shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` + `OuterZkCompact64Shape`) Hiding
(`--stark-zk`) `OuterZkCompact` Option B (`MixedStrict`, `PO.rejectInactivePreprocessed = true`)
+ `CompiledIxVM` (`VSet.{u}`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) (hrejO : PO.rejectInactivePreprocessed = true)
    {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2MixedLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest8,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hrwO hmlO hckO
    hksO hrootO hTO hshapeO (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_parts hwO hrwO hmlO hckO hksO hrootO
        (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
        shippedOuterZkCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrejO outerProg
          prepO hmO LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Two-Run (`Binding + {Check,CheckEnv}`, zero factor-of-2 loss on `sysV`) Full-Cap
(`~61.5b`/`~61.0b`) + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C (`SingleCircuit`).** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dB dA : Digest8,
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBB := Classical.byContradiction fun hnb =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
      have hFBA := Classical.byContradiction fun hna =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
        (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQB_acc.2.1) hclB hFBB
      have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
        (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQA_acc.2.1) hclA hFBA
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
        (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA,
        shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom61_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Two-Run (`Binding + {Check,CheckEnv}`, zero factor-of-2 loss on `sysV`) Tightened
`64.0b`/`63.5b` (`IxVm2p23` + `OuterZkCompact64Shape`) + Shipped Hiding (`--stark-zk`)
`OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dB dA : Digest8,
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dB dA : Digest8,
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hrwO hmlO hckO
    hksO hrootO hTO hshapeO (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBB := Classical.byContradiction fun hnb =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inl hnb⟩
      have hFBA := Classical.byContradiction fun hna =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inr hna⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
        (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQB_acc.2.1) hclB hFBB
      have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
        (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQA_acc.2.1) hclA hFBA
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_parts hwO hrwO hmlO hckO hksO hrootO
        (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA,
        shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-! ### 4B. Explicit `no-False` (`Check`, `CheckEnv`, `Binding + {Check,CheckEnv}`) Headlines
with Shipped Hiding `--stark-zk` `OuterZkCompact` -/

/-- **Single-Hop Hiding (`--stark-zk`) `OuterZkCompact` Option C + `Check` `no-False` (`VSet.{u}`,
full-cap `~61.5b`/`~61.0b`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_single_check_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.2⟩

/-- **Single-Hop Hiding (`--stark-zk`) `OuterZkCompact` Option C + `CheckEnv` `no-False`
(`VSet.{u}`, full-cap `~61.5b`/`~61.0b`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.2⟩

/-- **Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` + `OuterZkCompact64Shape`) Hiding
(`--stark-zk`) `OuterZkCompact` Option C + `CheckEnv` `no-False` (`VSet.{u}`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV PO hwO hrwO hmlO hckO hksO hrootO hTO hshapeO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hDegV, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hDegV, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + Check` `no-False` (`VSet.{u}`, full-cap `~61.5b`/`~61.0b`) + Shipped
Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + CheckEnv` `no-False` (`VSet.{u}`, full-cap `~61.5b`/`~61.0b`) + Shipped
Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + Check` `no-False` (`VSet.{u}`, tightened `64.0b`/`63.5b` `IxVm2p23` +
`OuterZkCompact64Shape`) + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV PO hwO hrwO hmlO hckO hksO hrootO hTO hshapeO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + CheckEnv` `no-False` (`VSet.{u}`, tightened `64.0b`/`63.5b` `IxVm2p23` +
`OuterZkCompact64Shape`) + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : DigestWords),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV PO hwO hrwO hmlO hckO hksO hrootO hTO hshapeO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.2⟩

/-! ### 4C. 3-Circuit Single-Shared-QRO: `Frontend → IxonLite → Compiled IxVM` + Shipped
Hiding `--stark-zk` `OuterZkCompact` -/

section FrontendZkOuterQrom

variable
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
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
  (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF = true)
  (hDepthCapF : groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF : checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
    0 = true)
  (hTF : fixedTraceOk sysF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF
  hDepthCapF hHfuelF hTF

/-- **3-Circuit Full-Cap (`~61.5b`-per-term) `Frontend (verifyElabIxonLitePure) → IxonLite →
Compiled IxVM` + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_qrom61_5_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk3StepMax BF BV PO.bounds
    let chunkMax := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk3RowMax sysF sysV sysO kO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptV : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dF dV : Digest8,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      (1 / (Fintype.card (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
              stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ dF dV : Digest8,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptV outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk3StepMax BF BV PO.bounds
  let cM := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk3RowMax sysF sysV sysO kO
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_shippedOuterZk3StepMax_1 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_1 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_1 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainZkKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk3StepMax_2 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_2 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_2 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainZkKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk3StepMax_3 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_3 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_3 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainZkKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hQV_acc, hQO_acc, dF, dV, hclF, hclV, hNot⟩ := hBad
    have hrun := run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
    have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_aiurProfile_shipped SF.hbs hQF_acc.2.1) hclF hFBF
    have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV
    have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
      (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
      shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)).trans_eq (by push_cast; ring)

/-- **3-Circuit Full-Cap (`~61.5b`-per-term) `Frontend → IxonLite → Compiled IxVM` Two-Run
`Binding + Check` `no-False` + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_5_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk3StepMax BF BV PO.bounds
    let chunkMax := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk3RowMax sysF sysV sysO kO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptB attemptA : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      (1 / (Fintype.card (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
              stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                 @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptB attemptA outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk3StepMax BF BV PO.bounds
  let cM := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk3RowMax sysF sysV sysO kO
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_shippedOuterZk3StepMax_1 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_1 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_1 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainZkKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk3StepMax_2 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_2 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_2 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainZkKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk3StepMax_3 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_3 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_3 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainZkKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hQB_acc, hQA_acc, hQO_acc, dF, dB, dA, refClaimB, refClaimT, refRoleBytes,
      refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ := hBad
    have hrun := run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
    have hFBB := Classical.byContradiction fun hnb =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
    have hFBA := Classical.byContradiction fun hna =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_aiurProfile_shipped SF.hbs hQF_acc.2.1) hclF hFBF
    have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQB_acc.2.1) hclB hFBB
    have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQA_acc.2.1) hclA hFBA
    have hTwo := ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA
    have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
      (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cA, hTwo,
      ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse,
      shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)).trans_eq (by push_cast; ring)

/-- **3-Circuit Full-Cap (`~61.5b`-per-term) `Frontend → IxonLite → Compiled IxVM` Two-Run
`Binding + CheckEnv` `no-False` + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk3StepMax BF BV PO.bounds
    let chunkMax := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk3RowMax sysF sysV sysO kO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptB attemptA : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      (1 / (Fintype.card (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
              stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptB attemptA outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk3StepMax BF BV PO.bounds
  let cM := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk3RowMax sysF sysV sysO kO
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_shippedOuterZk3StepMax_1 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_1 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_1 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainZkKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk3StepMax_2 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_2 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_2 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainZkKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk3StepMax_3 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_3 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_3 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainZkKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hQB_acc, hQA_acc, hQO_acc, dF, dB, dA, refClaimB, refClaimT, refRoleBytes,
      refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ := hBad
    have hrun := run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
    have hFBB := Classical.byContradiction fun hnb =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
    have hFBA := Classical.byContradiction fun hna =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_aiurProfile_shipped SF.hbs hQF_acc.2.1) hclF hFBF
    have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQB_acc.2.1) hclB hFBB
    have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQA_acc.2.1) hclA hFBA
    have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA
    have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
      (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cA, hTwo,
      ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse,
      shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)).trans_eq (by push_cast; ring)

/-- **3-Circuit Tightened `64.0b` (`IxVm2p23` + `OuterZkCompact64Shape`) `Frontend → IxonLite →
Compiled IxVM` Two-Run `Binding + CheckEnv` `no-False` + Shipped Hiding (`--stark-zk`)
`OuterZkCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap
    {BF : BatchBounds} (hshapeF : IxVm2p23_4096ShShape sysF BF)
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk3StepMax BF BV PO.bounds
    let chunkMax := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk3RowMax sysF sysV sysO kO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptB attemptA : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      (1 / (Fintype.card (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
              stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ (dF dB dA : Digest8) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + (NTF + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptB attemptA outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuterZk3StepMax BF BV PO.bounds
  let cM := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk3RowMax sysF sysV sysO kO
  have hF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
    (le_shippedOuterZk3StepMax_1 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_1 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_1 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainZkKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SF.hcpow.trans hwidth) (by rw [hshapeF.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
    (le_shippedOuterZk3StepMax_2 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_2 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_2 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainZkKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hrwO hmlO hckO
    hksO hrootO hTO hshapeO (le_shippedOuterZk3StepMax_3 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_3 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_3 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainZkKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hDegF, hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dF, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
      hclF, hclB, hclA, hFalse, hNot⟩ := hBad
    have hrun := run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hDegF, hnf⟩
    have hFBB := Classical.byContradiction fun hnb =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inl hnb⟩
    have hFBA := Classical.byContradiction fun hna =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inr hna⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_ixVm2p23_shipped hshapeF hQF_acc.2.1) hclF hFBF
    have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
      (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQB_acc.2.1) hclB hFBB
    have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
      (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQA_acc.2.1) hclA hFBA
    have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA
    have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_parts hwO hrwO hmlO hckO hksO hrootO
      (sharedFixedRootZkH sysO TO CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cA, hTwo,
      ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse,
      shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)).trans_eq (by push_cast; ring)

end FrontendZkOuterQrom

end ShippedZkOuterQrom

/-! ## Section 5: Explicit-Witness `(m + 1)`-Hop Heterogeneous Shipped `OuterCompact` /
`OuterZkCompact` Union-Bound Standard-QRO Composition (`compactFourHops = 4`, RC2 `maxAiurHops = 8`,
and Mixed Transparent-Prefix + Final ZK Hop) -/

section MultiHopShippedOuterInfra

open CertiFri.P3.ByteLinkPinned (pinnedBatchOf)

/-- Shared-QRO acceptance predicate for a **1-shard pinned multi-arity intermediate outer hop**
(`stage1Pinning = true`, `multiArity = true`, `headers.size = 1`, `messages = #[]`, optional
`rejectInactivePreprocessed → Admissible.fixedActiveOk`), matching production intermediate hops
verified by `StarkVerifierOuterHop` (Finding 18B). -/
def QromAcceptedPinnedOuterShared {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) (P : Profile) (sys : System Goldilocks Digest)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (_pubBytes pfBytes : ByteArray) : Prop :=
  let pa := pinnedBatchOf pfBytes
  QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sys P.bounds H d pa ∧
  (P.rejectInactivePreprocessed = true →
    CertiFri.Stark.Admissible.fixedActiveOk sys pa.batch.preamble = true)

/-- Tightened `64.0b` shared-QRO acceptance predicate for a **1-shard pinned multi-arity
intermediate outer hop** (`BatchLogDegLE 23` + `QromAcceptedPinnedOuterShared`). -/
def QromAcceptedPinnedOuterShared64 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) (P : Profile) (sys : System Goldilocks Digest)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pubBytes pfBytes : ByteArray) : Prop :=
  QromAcceptedPinnedOuterShared stepMax chunkMax rowMax s₀ P sys H d pubBytes pfBytes ∧
  BatchLogDegLE 23 (pinnedBatchOf pfBytes)

private theorem pinnedImported_parts_of_keyChecks {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hks : k.toPinnedSystem = some sys)
    (hchk : P.keyChecksPinnedImported pre vkBytes T false true = true) :
    k.wireOk = true ∧ k.check = true ∧ fixedTraceOk sys T = true ∧
    k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
    pre.pinned = true ∧ pre.friOk P = true ∧ sys.admissible = true ∧
    CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 pre.listBound P.bounds sys = true ∧
    CertiFri.Stark.Admissible.mainWidthOk sys = true ∧
    CertiFri.Stark.Admissible.constraintsPlainOk sys = true ∧
    sys.fri = P.fri := by
  unfold Profile.keyChecksPinnedImported at hchk
  rw [hdec] at hchk
  dsimp only at hchk
  rw [hks] at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, KeyChecks.pinnedSysOk, KeyChecks.pinnedGateOk,
    Bool.not_false, Bool.true_or, Bool.and_true, Bool.not_true, Bool.false_or] at hchk
  exact ⟨hchk.1.1.1.1.1, hchk.1.1.1.1.2, hchk.1.1.1.2, hchk.1.1.2,
    hchk.1.2.1.1.1.1.1, hchk.1.2.1.1.1.1.2, hchk.1.2.1.1.1.2,
    hchk.1.2.1.1.2, hchk.1.2.1.2, hchk.1.2.2, hchk.2.2⟩

private theorem pinnedOuterFacts_of_qrom_shared_fieldBase
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {s₀ d : Digest} {B : BatchBounds}
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pa : PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    (hfixed : sys.FixedOk)
    (hplainC : CertiFri.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    (hQacc : QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sys B H d pa)
    (hFB : BatchStatementHoldsFieldBase starkModel sys T B pa.batch.preamble) :
    ∃ hdr : ShardHeader Goldilocks Digest,
      pa.batch.preamble.headers = #[hdr] ∧
      pa.batch.preamble.messages = #[] ∧
      hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs pa.batch.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs pa.batch.preamble,
        q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) ∧
      BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
        B pa.batch.preamble := by
  obtain ⟨hacc, hcov, hsz, hmsgs⟩ := hQacc
  have hpreEq : ∃ hdr : ShardHeader Goldilocks Digest, pa.batch.preamble.headers = #[hdr] := by
    rcases hhdrs : pa.batch.preamble.headers with ⟨l⟩
    rw [hhdrs] at hsz
    cases l with
    | nil => simp at hsz
    | cons hdr tl =>
      cases tl with
      | nil => exact ⟨hdr, rfl⟩
      | cons _ _ => simp at hsz
  obtain ⟨hdr, hhdrEq⟩ := hpreEq
  have hpreOk : PreOk (sys.withFixedCommit d) B.toBounds pa.batch.preamble :=
    preOk_of_accepts hacc hcov
  have hhdrOk := hpreOk.header hdr (by rw [hhdrEq]; simp)
  have hact : hdr.active.size = sys.circuits.size := hhdrOk.active
  have hheights : ∀ q ∈ shardPairs pa.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
    intro q hq
    obtain ⟨hhdrMem, hm⟩ := header_mem_of_mem_shardPairs hq
    exact heights_of_accepts hacc hhdrMem q.2.2 hm
  have hdeg : ∀ q ∈ shardPairs pa.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree := by
    intro q hq
    obtain ⟨hhdrMem, _⟩ := header_mem_of_mem_shardPairs hq
    have hqHdr : q.2.1 = hdr := by
      rw [hhdrEq] at hhdrMem
      simpa using hhdrMem
    rw [hqHdr]
    exact hhdrOk.logDegree_le _
  have htwo' := twoAdic_of_verifyBatchPinned (sys := sys.withFixedCommit d) hfixed
    (by rw [batchPinnedPrunedSpongeAccepts] at hacc; exact hacc)
  have htwo : ∀ q ∈ shardPairs pa.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks) :=
    fun q hq => by
      have := htwo' q hq
      omega
  have hFPB : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pa.batch.preamble :=
    BatchStatementHoldsFieldBase.plainBase (φ := Fp3Model.embedHom)
      Fp3Model.embedHom_injective (fun _ => rfl) hFB hplainC hT hheights htwo
  exact ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, hFPB⟩

/-- **Deterministic Shipped Pinned Intermediate QROM → `OuterTiling2CompressWrapMirrorLenientHolds`
(Option C `SingleCircuit`, Finding 18B):** lifts a 1-shard pinned multi-arity QROM batch directly
to `OuterTiling2CompressWrapMirrorLenientHolds` for `CompressWrap::verify_root` or
`FixedHop::verify_root` (ZERO `MirrorBridge`!). -/
theorem shippedOuterPinned_single_to_compressWrapMirrorLenient_of_qrom
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {s₀ d : Digest} {P : Profile} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
    (hm : outerProg.Matches prep)
    (LO : OuterTiling2SingleLink sys T)
    (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances}
    (hfind : prep.find? outerProg.entry = some sel)
    (hres : sel.resolved.name = outerProg.entry)
    (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
    (hfixed : sys.FixedOk)
    (hplainC : CertiFri.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pubBytes pfBytes : ByteArray}
    (hacc : QromAcceptedPinnedOuterShared stepMax chunkMax rowMax s₀ P sys H d pubBytes pfBytes)
    (hstmt : BatchStatementHoldsFieldBase starkModel sys T P.bounds
      (pinnedBatchOf pfBytes).batch.preamble) :
    OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
      (pinnedBatchOf pfBytes).batch.preamble := by
  obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, hFPB⟩ :=
    pinnedOuterFacts_of_qrom_shared_fieldBase hfixed hplainC hT hacc.1 hstmt
  have hObs : OuterTiling2SingleSourceObsHolds LO (pinnedBatchOf pfBytes).batch.preamble := by
    intro R hclaims
    obtain ⟨w, t, hW, hTab⟩ := hFPB
    obtain ⟨-, heval, hfixcol, hzeros⟩ := hTab
    obtain ⟨-, -, -, -, hbal⟩ := hW
    exact outerTiling2Single_obsFn_of_tables LO R hhdrEq hmsgs hact hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact outerTiling2SingleSourceObsHolds_to_compressWrap_lenient prep
    (outerProg.provider hm (fun e hf => by rw [hfind] at hf; cases hf; exact hres))
    LO hsrc hfind hres hret hObs

/-- **Deterministic Shipped Pinned Intermediate QROM → `OuterTiling2CompressWrapMirrorLenientHolds`
(Option B `MixedStrict`, Finding 18B):** requires `P.rejectInactivePreprocessed = true`. -/
theorem shippedOuterPinned_mixedStrict_to_compressWrapMirrorLenient_of_qrom
    {fslots slots width stepMax chunkMax rowMax : ℕ}
    {s₀ d : Digest} {P : Profile} (hrej : P.rejectInactivePreprocessed = true)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
    (hm : outerProg.Matches prep)
    (LO : OuterTiling2MixedLink sys T)
    (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances}
    (hfind : prep.find? outerProg.entry = some sel)
    (hres : sel.resolved.name = outerProg.entry)
    (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
    (hfixed : sys.FixedOk)
    (hplainC : CertiFri.Stark.Admissible.constraintsPlainOk sys = true)
    (hT : fixedTraceOk sys T = true)
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {pubBytes pfBytes : ByteArray}
    (hacc : QromAcceptedPinnedOuterShared stepMax chunkMax rowMax s₀ P sys H d pubBytes pfBytes)
    (hstmt : BatchStatementHoldsFieldBase starkModel sys T P.bounds
      (pinnedBatchOf pfBytes).batch.preamble) :
    OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
      (pinnedBatchOf pfBytes).batch.preamble := by
  obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, hFPB⟩ :=
    pinnedOuterFacts_of_qrom_shared_fieldBase hfixed hplainC hT hacc.1 hstmt
  have hfixedAct := hacc.2 hrej
  have hObs : OuterTiling2MixedSourceObsHolds LO (pinnedBatchOf pfBytes).batch.preamble := by
    intro R hclaims
    obtain ⟨w, t, hW, hTab⟩ := hFPB
    obtain ⟨-, heval, hfixcol, hzeros⟩ := hTab
    obtain ⟨-, -, -, -, hbal⟩ := hW
    exact outerTiling2Mixed_obsFn_of_tables LO R hhdrEq hmsgs hact hfixedAct hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact outerTiling2MixedSourceObsHolds_to_compressWrap_lenient prep
    (outerProg.provider hm (fun e hf => by rw [hfind] at hf; cases hf; exact hres))
    LO hsrc hfind hres hret hObs

/-- A single full-cap (`61.5b`) shipped outer hop in a heterogeneous multi-hop Standard-QRO chain
(Finding 18B): freely selects either `CompressWrap::verify_root` or `FixedHop::verify_root`,
Option C (`SingleCircuit`) or Option B (`MixedStrict`), and ANY of:
- **Pinned multi-arity 1-shard intermediate hops** (`pinnedSingle`, `pinnedMixedStrict`,
  `stage1Pinning = true`, `key.toPinnedSystem = some sys`, `pre ∈ {.balanced, .ultraZk}`), matching
  production intermediate hops `0..m-1` verified by `StarkVerifierOuterHop`;
- **Terminal unpinned transparent `OuterCompact` hops** (`transparentSingle`, `transparentMixedStrict`,
  `stage1Pinning = false`, `key.toSystem = some sys`);
- **Terminal hiding `--stark-zk` `OuterZkCompact` hops** (`zkSingle`, `zkMixedStrict`). -/
inductive ShippedQromHop61_5 where
  | transparentSingle
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (pre : Preset) (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
      (vkBytes : ByteArray) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (hdec : decodeKey vkBytes = some k) (hks : k.toSystem = some sys)
      (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true)
      (LO : OuterTiling2SingleLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | transparentMixedStrict
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (hrej : P.rejectInactivePreprocessed = true)
      (pre : Preset) (hpre : pre = .balanced ∨ pre = .fast ∨ pre = .ultraZk)
      (vkBytes : ByteArray) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (hdec : decodeKey vkBytes = some k) (hks : k.toSystem = some sys)
      (hchk : P.keyChecksOneShardImported pre vkBytes T false true = true)
      (LO : OuterTiling2MixedLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | zkSingle
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (pre : HidingPreset)
      (vkBytes : ByteArray) (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (hdec : decodeZkKey vkBytes = some k) (hks : k.toSystem = some sys)
      (hchk : P.zkKeyChecksSingleImported pre vkBytes T false true = true)
      (LO : OuterTiling2SingleLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | zkMixedStrict
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (hrej : P.rejectInactivePreprocessed = true)
      (pre : HidingPreset)
      (vkBytes : ByteArray) (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (hdec : decodeZkKey vkBytes = some k) (hks : k.toSystem = some sys)
      (hchk : P.zkKeyChecksSingleImported pre vkBytes T false true = true)
      (LO : OuterTiling2MixedLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | pinnedSingle
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (pre : Preset) (hpre : pre = .balanced ∨ pre = .ultraZk)
      (vkBytes : ByteArray) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (hdec : decodeKey vkBytes = some k) (hks : k.toPinnedSystem = some sys)
      (hchk : P.keyChecksPinnedImported pre vkBytes T false true = true)
      (LO : OuterTiling2SingleLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | pinnedMixedStrict
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (hrej : P.rejectInactivePreprocessed = true)
      (pre : Preset) (hpre : pre = .balanced ∨ pre = .ultraZk)
      (vkBytes : ByteArray) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (hdec : decodeKey vkBytes = some k) (hks : k.toPinnedSystem = some sys)
      (hchk : P.keyChecksPinnedImported pre vkBytes T false true = true)
      (LO : OuterTiling2MixedLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)

namespace ShippedQromHop61_5

def isZk : ShippedQromHop61_5 → Bool
  | .transparentSingle .. | .transparentMixedStrict ..
  | .pinnedSingle .. | .pinnedMixedStrict .. => false
  | .zkSingle .. | .zkMixedStrict .. => true

def isPinned : ShippedQromHop61_5 → Bool
  | .pinnedSingle .. | .pinnedMixedStrict .. => true
  | .transparentSingle .. | .transparentMixedStrict ..
  | .zkSingle .. | .zkMixedStrict .. => false

def vkBytes : ShippedQromHop61_5 → ByteArray
  | .transparentSingle _ _ _ _ _ _ vk .. | .transparentMixedStrict _ _ _ _ _ _ _ vk ..
  | .zkSingle _ _ _ _ _ vk .. | .zkMixedStrict _ _ _ _ _ _ vk ..
  | .pinnedSingle _ _ _ _ _ _ vk .. | .pinnedMixedStrict _ _ _ _ _ _ _ vk .. => vk

def outerProg : ShippedQromHop61_5 → ShippedOuterProgram
  | .transparentSingle p .. | .transparentMixedStrict p ..
  | .zkSingle p .. | .zkMixedStrict p ..
  | .pinnedSingle p .. | .pinnedMixedStrict p .. => p

def entry (h : ShippedQromHop61_5) : String := h.outerProg.entry

def profile : ShippedQromHop61_5 → Profile
  | .transparentSingle _ _ _ P .. | .transparentMixedStrict _ _ _ P ..
  | .zkSingle _ _ _ P .. | .zkMixedStrict _ _ _ P ..
  | .pinnedSingle _ _ _ P .. | .pinnedMixedStrict _ _ _ P .. => P

def sys : ShippedQromHop61_5 → System Goldilocks Digest
  | .transparentSingle _ _ _ _ _ _ _ _ s .. | .transparentMixedStrict _ _ _ _ _ _ _ _ _ s ..
  | .zkSingle _ _ _ _ _ _ _ s .. | .zkMixedStrict _ _ _ _ _ _ _ _ s ..
  | .pinnedSingle _ _ _ _ _ _ _ _ s .. | .pinnedMixedStrict _ _ _ _ _ _ _ _ _ s .. => s

def fixedTrace : ShippedQromHop61_5 → FixedTrace Goldilocks
  | .transparentSingle _ _ _ _ _ _ _ _ _ T .. | .transparentMixedStrict _ _ _ _ _ _ _ _ _ _ T ..
  | .zkSingle _ _ _ _ _ _ _ _ T .. | .zkMixedStrict _ _ _ _ _ _ _ _ _ T ..
  | .pinnedSingle _ _ _ _ _ _ _ _ _ T .. | .pinnedMixedStrict _ _ _ _ _ _ _ _ _ _ T .. => T

def base : ShippedQromHop61_5 → Tiling2ExportBase
  | .transparentSingle _ _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .transparentMixedStrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .zkSingle _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .zkMixedStrict _ _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .pinnedSingle _ _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .pinnedMixedStrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ LO .. => LO.base

def stepReq : ShippedQromHop61_5 → ℕ
  | .pinnedSingle _ _ _ P .. | .pinnedMixedStrict _ _ _ P .. =>
    pinnedSpongeMaxSteps P.bounds.toBounds 32
  | h => starkSpongeMaxSteps h.profile.bounds.toBounds 32

def chunkReq : ShippedQromHop61_5 → ℕ
  | .transparentSingle _ _ _ P _ _ _ _ s ..
  | .transparentMixedStrict _ _ _ P _ _ _ _ _ s .. =>
    singleSpongeChunkMax s P.bounds.toBounds 3 32
  | .zkSingle _ _ _ P _ _ k s ..
  | .zkMixedStrict _ _ _ P _ _ _ k s .. =>
    singleZkSpongeChunkMax s k.hidingParams P.bounds.toBounds 3 32
  | .pinnedSingle _ _ _ P _ _ _ _ s ..
  | .pinnedMixedStrict _ _ _ P _ _ _ _ _ s .. =>
    pinnedSpongeChunkMax s P.bounds.toBounds 3 32

def rowReq : ShippedQromHop61_5 → ℕ
  | .transparentSingle _ _ _ _ _ _ _ _ s ..
  | .transparentMixedStrict _ _ _ _ _ _ _ _ _ s ..
  | .pinnedSingle _ _ _ _ _ _ _ _ s ..
  | .pinnedMixedStrict _ _ _ _ _ _ _ _ _ s .. =>
    pinnedSpongeRowMax s 3 3
  | .zkSingle _ _ _ _ _ _ k s ..
  | .zkMixedStrict _ _ _ _ _ _ _ k s .. =>
    singleZkSpongeRowMax s k.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen

def fslotsReq : ShippedQromHop61_5 → ℕ
  | .transparentSingle _ _ _ _ _ _ _ _ s ..
  | .transparentMixedStrict _ _ _ _ _ _ _ _ _ s .. => fslotsBound s 3
  | .zkSingle .. | .zkMixedStrict .. => defaultTensorChallengeCap
  | .pinnedSingle .. | .pinnedMixedStrict .. => 32

def slotsReq (h : ShippedQromHop61_5) : ℕ := h.sys.fri.numQueries + 1

noncomputable def rootQueries : ShippedQromHop61_5 → ℕ
  | .transparentSingle _ _ _ _ _ _ _ _ s T ..
  | .transparentMixedStrict _ _ _ _ _ _ _ _ _ s T ..
  | .pinnedSingle _ _ _ _ _ _ _ _ s T ..
  | .pinnedMixedStrict _ _ _ _ _ _ _ _ _ s T .. => fixedRootQueries starkModel s T
  | .zkSingle _ _ _ _ _ _ _ s T ..
  | .zkMixedStrict _ _ _ _ _ _ _ _ s T .. => fixedRootQueriesZk starkModel s T

def verifierQueries : ShippedQromHop61_5 → ℕ
  | .pinnedSingle _ _ _ P _ _ _ _ s ..
  | .pinnedMixedStrict _ _ _ P _ _ _ _ _ s .. =>
    P.bounds.toBounds.shards * shardQueriesPinnedSponge s P.bounds.toBounds 32
  | h => shardQueriesPrunedSponge h.sys h.profile.bounds.toBounds 32

noncomputable def sharedRootH {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ) :
    (h : ShippedQromHop61_5) →
      (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) → Digest
  | .transparentSingle _ _ _ _ _ _ _ _ s T .., H
  | .transparentMixedStrict _ _ _ _ _ _ _ _ _ s T .., H
  | .pinnedSingle _ _ _ _ _ _ _ _ s T .., H
  | .pinnedMixedStrict _ _ _ _ _ _ _ _ _ s T .., H =>
    sharedFixedRootH s₀ s T stepMax chunkMax rowMax H
  | .zkSingle _ _ _ _ _ _ _ s T .., H
  | .zkMixedStrict _ _ _ _ _ _ _ _ s T .., H =>
    sharedFixedRootZkH s T CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H

noncomputable def keygenComp {fslots slots width : ℕ} (stepMax chunkMax rowMax : ℕ) :
    ShippedQromHop61_5 →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Digest
  | .transparentSingle _ _ _ _ _ _ _ _ s T ..
  | .transparentMixedStrict _ _ _ _ _ _ _ _ _ s T ..
  | .pinnedSingle _ _ _ _ _ _ _ _ s T ..
  | .pinnedMixedStrict _ _ _ _ _ _ _ _ _ s T .. =>
    sharedPlainKeygenComp stepMax chunkMax rowMax s T
  | .zkSingle _ _ _ _ _ _ _ s T ..
  | .zkMixedStrict _ _ _ _ _ _ _ _ s T .. =>
    sharedZkKeygenComp stepMax chunkMax rowMax s T CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk

theorem queryBound_keygenComp {fslots slots width : ℕ} (stepMax chunkMax rowMax : ℕ)
    (h : ShippedQromHop61_5) :
    (h.keygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax).QueryBound h.rootQueries := by
  cases h <;> first
    | exact queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax _ _
    | exact queryBound_sharedZkKeygenComp stepMax chunkMax rowMax _ _ _

theorem run_keygenComp {fslots slots width : ℕ} (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (h : ShippedQromHop61_5)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (h.keygenComp stepMax chunkMax rowMax).run H = h.sharedRootH s₀ stepMax chunkMax rowMax H := by
  cases h <;> first
    | exact run_sharedPlainKeygenComp s₀ stepMax chunkMax rowMax _ _ H
    | exact run_sharedZkKeygenComp stepMax chunkMax rowMax _ _ _ H

def acceptedShared {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) :
    ShippedQromHop61_5 →
      (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) →
      Digest → ByteArray → ByteArray → Prop
  | .transparentSingle _ _ _ P _ _ _ k .., H, d, pub, pf
  | .transparentMixedStrict _ _ _ P _ _ _ _ k .., H, d, pub, pf =>
    QromAcceptedOuterCompactShared stepMax chunkMax rowMax s₀ P k H d pub pf
  | .zkSingle _ _ _ P _ _ k .., H, d, pub, pf
  | .zkMixedStrict _ _ _ P _ _ _ k .., H, d, pub, pf =>
    QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ P k H d pub pf
  | .pinnedSingle _ _ _ P _ _ _ _ s .., H, d, pub, pf
  | .pinnedMixedStrict _ _ _ P _ _ _ _ _ s .., H, d, pub, pf =>
    QromAcceptedPinnedOuterShared stepMax chunkMax rowMax s₀ P s H d pub pf

def preamble : ShippedQromHop61_5 → ByteArray → ByteArray → BatchPreamble Goldilocks Digest
  | .transparentSingle _ _ _ _ _ _ _ k .., pub, pf
  | .transparentMixedStrict _ _ _ _ _ _ _ _ k .., pub, pf =>
    outerCompactPreamble k pub pf
  | .zkSingle _ _ _ _ _ _ k .., pub, pf
  | .zkMixedStrict _ _ _ _ _ _ _ k .., pub, pf =>
    outerZkCompactPreamble k pub pf
  | .pinnedSingle .., _, pf
  | .pinnedMixedStrict .., _, pf =>
    (pinnedBatchOf pf).batch.preamble

def statementHolds : ShippedQromHop61_5 → ByteArray → ByteArray → Prop
  | .transparentSingle _ _ _ P _ _ _ k s T .., pub, pf
  | .transparentMixedStrict _ _ _ P _ _ _ _ k s T .., pub, pf =>
    OneShardStatementHoldsFieldPlainBase starkModel s T Goldilocks.toZMod P.bounds
      (outerCompactPreamble k pub pf)
  | .zkSingle _ _ _ P _ _ k s T .., pub, pf
  | .zkMixedStrict _ _ _ P _ _ _ k s T .., pub, pf =>
    OneShardStatementHoldsFieldPlainFixedBaseZk starkModel s T Goldilocks.toZMod P.bounds
      (outerZkCompactPreamble k pub pf)
  | .pinnedSingle _ _ _ P _ _ _ _ s T .., _, pf
  | .pinnedMixedStrict _ _ _ P _ _ _ _ _ s T .., _, pf =>
    BatchStatementHoldsFieldBase starkModel s T P.bounds (pinnedBatchOf pf).batch.preamble

theorem to_compressWrapMirrorLenient {fslots slots width stepMax chunkMax rowMax : ℕ}
    {s₀ : Digest} (h : ShippedQromHop61_5)
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {d : Digest} {pub pf : ByteArray}
    (hacc : h.acceptedShared stepMax chunkMax rowMax s₀ H d pub pf)
    (hstmt : h.statementHolds pub pf) :
    OuterTiling2CompressWrapMirrorLenientHolds h.entry h.base (h.preamble pub pf) := by
  cases h with
  | transparentSingle op prep hm P pre _ vk k s T hdec hks hchk LO hsrc sel hfind hres hret =>
    have ⟨hd, hs⟩ := keyWith_decode_toSystem_of_imported hdec hks hchk d
    exact shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom op prep hm LO hsrc
      hfind hres hret hd hs hacc hstmt
  | transparentMixedStrict op prep hm P hrej pre _ vk k s T hdec hks hchk LO hsrc sel hfind hres hret =>
    have ⟨hd, hs⟩ := keyWith_decode_toSystem_of_imported hdec hks hchk d
    exact shippedOuterCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrej op prep hm LO hsrc
      hfind hres hret hd hs hacc hstmt
  | zkSingle op prep hm P pre vk k s T hdec hks hchk LO hsrc sel hfind hres hret =>
    have ⟨hd, hs⟩ := zkKeyWith_decode_toSystem_of_imported hdec hks hchk d
    exact shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom op prep hm LO hsrc
      hfind hres hret hd hs hacc hstmt
  | zkMixedStrict op prep hm P hrej pre vk k s T hdec hks hchk LO hsrc sel hfind hres hret =>
    have ⟨hd, hs⟩ := zkKeyWith_decode_toSystem_of_imported hdec hks hchk d
    exact shippedOuterZkCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrej op prep hm LO hsrc
      hfind hres hret hd hs hacc hstmt
  | pinnedSingle op prep hm P pre _ vk k s T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨-, -, hT, -, -, -, hadm, -, -, hplain, -⟩ :=
      pinnedImported_parts_of_keyChecks hdec hks hchk
    exact shippedOuterPinned_single_to_compressWrapMirrorLenient_of_qrom (pubBytes := pub) op prep hm LO hsrc
      hfind hres hret (CertiFri.Stark.System.admissible_sound hadm).1 hplain hT hacc hstmt
  | pinnedMixedStrict op prep hm P hrej pre _ vk k s T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨-, -, hT, -, -, -, hadm, -, -, hplain, -⟩ :=
      pinnedImported_parts_of_keyChecks hdec hks hchk
    exact shippedOuterPinned_mixedStrict_to_compressWrapMirrorLenient_of_qrom (pubBytes := pub) hrej op prep hm LO hsrc
      hfind hres hret (CertiFri.Stark.System.admissible_sound hadm).1 hplain hT hacc hstmt

private theorem stdQro61_5_shared_pinned_aux {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (pre : Preset) (hpre : pre = .balanced ∨ pre = .ultraZk)
    {vkBytes : ByteArray} {k : Key} {s : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hks : k.toPinnedSystem = some s)
    (hchk : P.keyChecksPinnedImported pre vkBytes T false true = true)
    (s₀ : Digest)
    (hstepMax : pinnedSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax s P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax s 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel s T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ s T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : s.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : (Q + Nv + 2 * fixedRootQueries starkModel s T + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : P.bounds.toBounds.shards * shardQueriesPinnedSponge s P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        QromAcceptedPinnedOuterShared stepMax chunkMax rowMax s₀ P s H (projD dout)
          (output dout a).1 (output dout a).2 ∧
        ¬ BatchStatementHoldsFieldBase starkModel s T P.bounds
            (pinnedBatchOf (output dout a).2).batch.preamble)] :
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          QromAcceptedPinnedOuterShared stepMax chunkMax rowMax s₀ P s H (projD dout)
            (output dout a).1 (output dout a).2 ∧
          ¬ BatchStatementHoldsFieldBase starkModel s T P.bounds
              (pinnedBatchOf (output dout a).2).batch.preamble)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * fixedRootQueries starkModel s T + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨-, -, hT, -, -, hfriOk, hadm, hpinOk, hmainOk, -, hfriEq⟩ :=
    pinnedImported_parts_of_keyChecks hdec hks hchk
  rcases hpre with rfl | rfl
  · have hfri : s.fri = FriParams.compact400KBBalanced := by
      rw [hfriEq]; simpa [Preset.friOk] using hfriOk
    have hsl59 : 59 ≤ slots := by
      have : s.fri.numQueries + 1 = 59 := by rw [hfri]; rfl
      omega
    exact avg_measProb_mono_shipped (fun _ _ ⟨⟨⟨hacc, hcov, _, _⟩, _⟩, hNot⟩ => ⟨hacc, hcov, hNot⟩)
      (ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ s T P.bounds
        hadm hmainOk hT hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
        hfslots hwidth hAdvU hψ0 hQ hNv (fun dout a => pinnedBatchOf (output dout a).2)
        hfri hpinOk hsl59)
  · have hfri : s.fri = FriParams.ultraCompact400KBZk := by
      rw [hfriEq]; simpa [Preset.friOk] using hfriOk
    have hsl56 : 56 ≤ slots := by
      have : s.fri.numQueries + 1 = 56 := by rw [hfri]; rfl
      omega
    exact avg_measProb_mono_shipped (fun _ _ ⟨⟨⟨hacc, hcov, _, _⟩, _⟩, hNot⟩ => ⟨hacc, hcov, hNot⟩)
      (ep1Compact_fixedKeygenFieldBase_stdQro61_5_shared s₀ s T P.bounds
        hadm hmainOk hT hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
        hfslots hwidth hAdvU hψ0 hQ hNv (fun dout a => pinnedBatchOf (output dout a).2)
        hfri hpinOk hsl56)

theorem stdQro61_5_shared {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (h : ShippedQromHop61_5) (s₀ : Digest)
    (hstepMax : h.stepReq ≤ stepMax) (hchunkMax : h.chunkReq ≤ chunkMax)
    (hrowMax : h.rowReq ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (h.rootQueries + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = h.sharedRootH s₀ stepMax chunkMax rowMax H)
    (hfslots : h.fslotsReq ≤ fslots) (hslots : h.slotsReq ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : (Q + Nv + 2 * h.rootQueries + NT_aux) ^ 2 ≤ 2 ^ 123)
    (hNv : h.verifierQueries ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        h.acceptedShared stepMax chunkMax rowMax s₀ H (projD dout)
          (output dout a).1 (output dout a).2 ∧
        ¬ h.statementHolds (output dout a).1 (output dout a).2)] :
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          h.acceptedShared stepMax chunkMax rowMax s₀ H (projD dout)
            (output dout a).1 (output dout a).2 ∧
          ¬ h.statementHolds (output dout a).1 (output dout a).2)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * h.rootQueries + NT_aux : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  cases h with
  | transparentSingle _ _ _ _ pre hpre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    exact avg_measProb_dec_congr
      (outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared pre hpre hdec hks hchk s₀
        hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
        hfslots hslots hwidth hAdvU hψ0 hQ hNv output)
  | transparentMixedStrict _ _ _ _ _ pre hpre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    exact avg_measProb_dec_congr
      (outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared pre hpre hdec hks hchk s₀
        hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
        hfslots hslots hwidth hAdvU hψ0 hQ hNv output)
  | zkSingle _ _ _ _ pre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    exact avg_measProb_dec_congr
      (outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared pre hdec hks hchk s₀
        hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
        hfslots hslots hwidth hAdvU hψ0 hQ hNv output)
  | zkMixedStrict _ _ _ _ _ pre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    exact avg_measProb_dec_congr
      (outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared pre hdec hks hchk s₀
        hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
        hfslots hslots hwidth hAdvU hψ0 hQ hNv output)
  | pinnedSingle _ _ _ P pre hpre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    exact avg_measProb_dec_congr
      (stdQro61_5_shared_pinned_aux P pre hpre hdec hks hchk s₀
        hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
        hfslots hslots hwidth hAdvU hψ0 hQ hNv output)
  | pinnedMixedStrict _ _ _ P _ pre hpre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    exact avg_measProb_dec_congr
      (stdQro61_5_shared_pinned_aux P pre hpre hdec hks hchk s₀
        hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
        hfslots hslots hwidth hAdvU hψ0 hQ hNv output)

end ShippedQromHop61_5

/-- A single tightened `64.0b` shipped outer hop in a heterogeneous multi-hop Standard-QRO chain
(Finding 18B), backed by:
- `Ep1V6Tiling2SingleShape` / `Ep1V6Tiling2MixedShape` (`pinnedSingle`, `pinnedMixedStrict`,
  `stage1Pinning = true`, `k.toPinnedSystem = some sys`, 1-shard pinned multi-arity intermediate hops);
- `OuterCompact64Shape` (`transparentSingle`, `transparentMixedStrict`, unpinned terminal);
- `OuterZkCompact64Shape` (`zkSingle`, `zkMixedStrict`, hiding `--stark-zk` terminal). -/
inductive ShippedQromHop64 where
  | transparentSingle
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest) (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
      (hroot : k.preprocessedCommit = some #[d₀]) (hT : fixedTraceOk sys T = true)
      (hshape : OuterCompact64Shape sys P)
      (LO : OuterTiling2SingleLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | transparentMixedStrict
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (hrej : P.rejectInactivePreprocessed = true)
      (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest) (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some sys)
      (hroot : k.preprocessedCommit = some #[d₀]) (hT : fixedTraceOk sys T = true)
      (hshape : OuterCompact64Shape sys P)
      (LO : OuterTiling2MixedLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | zkSingle
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest) (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
      (hml : k.minLogDegree < 65536) (hck : k.check = true) (hks : k.toSystem = some sys)
      (hroot : k.key.preprocessedCommit = some #[d₀]) (hT : fixedTraceOkZk sys T = true)
      (hshape : OuterZkCompact64Shape sys P)
      (LO : OuterTiling2SingleLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | zkMixedStrict
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (hrej : P.rejectInactivePreprocessed = true)
      (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest) (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
      (hml : k.minLogDegree < 65536) (hck : k.check = true) (hks : k.toSystem = some sys)
      (hroot : k.key.preprocessedCommit = some #[d₀]) (hT : fixedTraceOkZk sys T = true)
      (hshape : OuterZkCompact64Shape sys P)
      (LO : OuterTiling2MixedLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | pinnedSingle
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest) (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
      (hroot : k.preprocessedCommit = some #[d₀]) (hT : fixedTraceOk sys T = true)
      (hplain : CertiFri.Stark.Admissible.constraintsPlainOk sys = true)
      (hshape : Ep1V6Tiling2SingleShape sys P.bounds)
      (LO : OuterTiling2SingleLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)
  | pinnedMixedStrict
      (outerProg : ShippedOuterProgram) (prep : Aiur.Modules.Prepared outerProg.prog)
      (hm : outerProg.Matches prep)
      (P : Profile) (hrej : P.rejectInactivePreprocessed = true)
      (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest) (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
      (hroot : k.preprocessedCommit = some #[d₀]) (hT : fixedTraceOk sys T = true)
      (hplain : CertiFri.Stark.Admissible.constraintsPlainOk sys = true)
      (hshape : Ep1V6Tiling2MixedShape sys P.bounds)
      (LO : OuterTiling2MixedLink sys T) (hsrc : LO.base.source = prep.environment.source)
      (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
      (hfind : prep.find? outerProg.entry = some sel)
      (hres : sel.resolved.name = outerProg.entry)
      (hret : tiling2RetainedOkB outerProg.retained LO.base = true)

namespace ShippedQromHop64

def isZk : ShippedQromHop64 → Bool
  | .transparentSingle .. | .transparentMixedStrict ..
  | .pinnedSingle .. | .pinnedMixedStrict .. => false
  | .zkSingle .. | .zkMixedStrict .. => true

def isPinned : ShippedQromHop64 → Bool
  | .pinnedSingle .. | .pinnedMixedStrict .. => true
  | .transparentSingle .. | .transparentMixedStrict ..
  | .zkSingle .. | .zkMixedStrict .. => false

def vkBytes : ShippedQromHop64 → ByteArray
  | .transparentSingle _ _ _ _ k .. | .transparentMixedStrict _ _ _ _ _ k ..
  | .pinnedSingle _ _ _ _ k .. | .pinnedMixedStrict _ _ _ _ _ k .. => encodeKey k
  | .zkSingle _ _ _ _ k .. | .zkMixedStrict _ _ _ _ _ k .. => encodeZkKey k

def outerProg : ShippedQromHop64 → ShippedOuterProgram
  | .transparentSingle p .. | .transparentMixedStrict p ..
  | .zkSingle p .. | .zkMixedStrict p ..
  | .pinnedSingle p .. | .pinnedMixedStrict p .. => p

def entry (h : ShippedQromHop64) : String := h.outerProg.entry

def profile : ShippedQromHop64 → Profile
  | .transparentSingle _ _ _ P .. | .transparentMixedStrict _ _ _ P ..
  | .zkSingle _ _ _ P .. | .zkMixedStrict _ _ _ P ..
  | .pinnedSingle _ _ _ P .. | .pinnedMixedStrict _ _ _ P .. => P

def sys : ShippedQromHop64 → System Goldilocks Digest
  | .transparentSingle _ _ _ _ _ s .. | .transparentMixedStrict _ _ _ _ _ _ s ..
  | .zkSingle _ _ _ _ _ s .. | .zkMixedStrict _ _ _ _ _ _ s ..
  | .pinnedSingle _ _ _ _ _ s .. | .pinnedMixedStrict _ _ _ _ _ _ s .. => s

def base : ShippedQromHop64 → Tiling2ExportBase
  | .transparentSingle _ _ _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .transparentMixedStrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .zkSingle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .zkMixedStrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .pinnedSingle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LO ..
  | .pinnedMixedStrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LO .. => LO.base

def stepReq : ShippedQromHop64 → ℕ
  | .pinnedSingle _ _ _ P .. | .pinnedMixedStrict _ _ _ P .. =>
    pinnedSpongeMaxSteps P.bounds.toBounds 32
  | h => starkSpongeMaxSteps h.profile.bounds.toBounds 32

def chunkReq : ShippedQromHop64 → ℕ
  | .transparentSingle _ _ _ P _ s ..
  | .transparentMixedStrict _ _ _ P _ _ s .. =>
    singleSpongeChunkMax s P.bounds.toBounds 3 32
  | .zkSingle _ _ _ P k s ..
  | .zkMixedStrict _ _ _ P _ k s .. =>
    singleZkSpongeChunkMax s k.hidingParams P.bounds.toBounds 3 32
  | .pinnedSingle _ _ _ P _ s ..
  | .pinnedMixedStrict _ _ _ P _ _ s .. =>
    pinnedSpongeChunkMax s P.bounds.toBounds 3 32

def rowReq : ShippedQromHop64 → ℕ
  | .transparentSingle _ _ _ _ _ s ..
  | .transparentMixedStrict _ _ _ _ _ _ s ..
  | .pinnedSingle _ _ _ _ _ s ..
  | .pinnedMixedStrict _ _ _ _ _ _ s .. =>
    pinnedSpongeRowMax s 3 3
  | .zkSingle _ _ _ _ k s ..
  | .zkMixedStrict _ _ _ _ _ k s .. =>
    singleZkSpongeRowMax s k.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen

def fslotsReq : ShippedQromHop64 → ℕ
  | .transparentSingle _ _ _ _ _ s ..
  | .transparentMixedStrict _ _ _ _ _ _ s .. => fslotsBound s 3
  | .zkSingle .. | .zkMixedStrict .. => defaultTensorChallengeCap
  | .pinnedSingle .. | .pinnedMixedStrict .. => 32

def slotsReq (h : ShippedQromHop64) : ℕ := h.sys.fri.numQueries + 1

noncomputable def rootQueries : ShippedQromHop64 → ℕ
  | .transparentSingle _ _ _ _ _ s T ..
  | .transparentMixedStrict _ _ _ _ _ _ s T ..
  | .pinnedSingle _ _ _ _ _ s T ..
  | .pinnedMixedStrict _ _ _ _ _ _ s T .. => fixedRootQueries starkModel s T
  | .zkSingle _ _ _ _ _ s T ..
  | .zkMixedStrict _ _ _ _ _ _ s T .. => fixedRootQueriesZk starkModel s T

def verifierQueries : ShippedQromHop64 → ℕ
  | .pinnedSingle _ _ _ P _ s ..
  | .pinnedMixedStrict _ _ _ P _ _ s .. =>
    P.bounds.toBounds.shards * shardQueriesPinnedSponge s P.bounds.toBounds 32
  | h => shardQueriesPrunedSponge h.sys h.profile.bounds.toBounds 32

noncomputable def sharedRootH {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ) :
    (h : ShippedQromHop64) →
      (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) → Digest
  | .transparentSingle _ _ _ _ _ s T .., H
  | .transparentMixedStrict _ _ _ _ _ _ s T .., H
  | .pinnedSingle _ _ _ _ _ s T .., H
  | .pinnedMixedStrict _ _ _ _ _ _ s T .., H =>
    sharedFixedRootH s₀ s T stepMax chunkMax rowMax H
  | .zkSingle _ _ _ _ _ s T .., H
  | .zkMixedStrict _ _ _ _ _ _ s T .., H =>
    sharedFixedRootZkH s T CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H

noncomputable def keygenComp {fslots slots width : ℕ} (stepMax chunkMax rowMax : ℕ) :
    ShippedQromHop64 →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) Digest
  | .transparentSingle _ _ _ _ _ s T ..
  | .transparentMixedStrict _ _ _ _ _ _ s T ..
  | .pinnedSingle _ _ _ _ _ s T ..
  | .pinnedMixedStrict _ _ _ _ _ _ s T .. =>
    sharedPlainKeygenComp stepMax chunkMax rowMax s T
  | .zkSingle _ _ _ _ _ s T ..
  | .zkMixedStrict _ _ _ _ _ _ s T .. =>
    sharedZkKeygenComp stepMax chunkMax rowMax s T CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk

theorem queryBound_keygenComp {fslots slots width : ℕ} (stepMax chunkMax rowMax : ℕ)
    (h : ShippedQromHop64) :
    (h.keygenComp (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax).QueryBound h.rootQueries := by
  cases h <;> first
    | exact queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax _ _
    | exact queryBound_sharedZkKeygenComp stepMax chunkMax rowMax _ _ _

theorem run_keygenComp {fslots slots width : ℕ} (s₀ : Digest) (stepMax chunkMax rowMax : ℕ)
    (h : ShippedQromHop64)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (h.keygenComp stepMax chunkMax rowMax).run H = h.sharedRootH s₀ stepMax chunkMax rowMax H := by
  cases h <;> first
    | exact run_sharedPlainKeygenComp s₀ stepMax chunkMax rowMax _ _ H
    | exact run_sharedZkKeygenComp stepMax chunkMax rowMax _ _ _ H

def acceptedShared {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) :
    ShippedQromHop64 →
      (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) →
      Digest → ByteArray → ByteArray → Prop
  | .transparentSingle _ _ _ P k s .., H, d, pub, pf
  | .transparentMixedStrict _ _ _ P _ k s .., H, d, pub, pf =>
    QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ P k s H d pub pf
  | .zkSingle _ _ _ P k s .., H, d, pub, pf
  | .zkMixedStrict _ _ _ P _ k s .., H, d, pub, pf =>
    QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ P k s H d pub pf
  | .pinnedSingle _ _ _ P _ s .., H, d, pub, pf
  | .pinnedMixedStrict _ _ _ P _ _ s .., H, d, pub, pf =>
    QromAcceptedPinnedOuterShared64 stepMax chunkMax rowMax s₀ P s H d pub pf

def preamble : ShippedQromHop64 → ByteArray → ByteArray → BatchPreamble Goldilocks Digest
  | .transparentSingle _ _ _ _ k .., pub, pf
  | .transparentMixedStrict _ _ _ _ _ k .., pub, pf =>
    outerCompactPreamble k pub pf
  | .zkSingle _ _ _ _ k .., pub, pf
  | .zkMixedStrict _ _ _ _ _ k .., pub, pf =>
    outerZkCompactPreamble k pub pf
  | .pinnedSingle .., _, pf
  | .pinnedMixedStrict .., _, pf =>
    (pinnedBatchOf pf).batch.preamble

def statementHolds : ShippedQromHop64 → ByteArray → ByteArray → Prop
  | .transparentSingle _ _ _ P k s T .., pub, pf
  | .transparentMixedStrict _ _ _ P _ k s T .., pub, pf =>
    OneShardStatementHoldsFieldPlainBase starkModel s T Goldilocks.toZMod P.bounds
      (outerCompactPreamble k pub pf)
  | .zkSingle _ _ _ P k s T .., pub, pf
  | .zkMixedStrict _ _ _ P _ k s T .., pub, pf =>
    OneShardStatementHoldsFieldPlainFixedBaseZk starkModel s T Goldilocks.toZMod P.bounds
      (outerZkCompactPreamble k pub pf)
  | .pinnedSingle _ _ _ P _ s T .., _, pf
  | .pinnedMixedStrict _ _ _ P _ _ s T .., _, pf =>
    BatchStatementHoldsFieldBase starkModel s T P.bounds (pinnedBatchOf pf).batch.preamble

theorem to_compressWrapMirrorLenient {fslots slots width stepMax chunkMax rowMax : ℕ}
    {s₀ : Digest} (h : ShippedQromHop64)
    {H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width}
    {d : Digest} {pub pf : ByteArray}
    (hacc : h.acceptedShared stepMax chunkMax rowMax s₀ H d pub pf)
    (hstmt : h.statementHolds pub pf) :
    OuterTiling2CompressWrapMirrorLenientHolds h.entry h.base (h.preamble pub pf) := by
  cases h with
  | transparentSingle op prep hm P k s T d₀ hw hck hks hroot _ _ LO hsrc sel hfind hres hret =>
    have ⟨hd, hs⟩ := keyWith_decode_toSystem_of_parts hw hck hks hroot d
    exact shippedOuterCompact_single_to_compressWrapMirrorLenient_of_qrom op prep hm LO hsrc
      hfind hres hret hd hs (hacc.to_uncapped hd) hstmt
  | transparentMixedStrict op prep hm P hrej k s T d₀ hw hck hks hroot _ _ LO hsrc sel hfind hres hret =>
    have ⟨hd, hs⟩ := keyWith_decode_toSystem_of_parts hw hck hks hroot d
    exact shippedOuterCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrej op prep hm LO hsrc
      hfind hres hret hd hs (hacc.to_uncapped hd) hstmt
  | zkSingle op prep hm P k s T d₀ hw hrw hml hck hks hroot _ _ LO hsrc sel hfind hres hret =>
    have ⟨hd, hs⟩ := zkKeyWith_decode_toSystem_of_parts hw hrw hml hck hks hroot d
    exact shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom op prep hm LO hsrc
      hfind hres hret hd hs (hacc.to_uncapped hd) hstmt
  | zkMixedStrict op prep hm P hrej k s T d₀ hw hrw hml hck hks hroot _ _ LO hsrc sel hfind hres hret =>
    have ⟨hd, hs⟩ := zkKeyWith_decode_toSystem_of_parts hw hrw hml hck hks hroot d
    exact shippedOuterZkCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrej op prep hm LO hsrc
      hfind hres hret hd hs (hacc.to_uncapped hd) hstmt
  | pinnedSingle op prep hm P _ s T _ _ _ _ _ hT hplain hshape LO hsrc sel hfind hres hret =>
    exact shippedOuterPinned_single_to_compressWrapMirrorLenient_of_qrom (pubBytes := pub) op prep hm LO hsrc
      hfind hres hret (CertiFri.Stark.System.admissible_sound hshape.hadm).1 hplain hT hacc.1 hstmt
  | pinnedMixedStrict op prep hm P hrej _ s T _ _ _ _ _ hT hplain hshape LO hsrc sel hfind hres hret =>
    exact shippedOuterPinned_mixedStrict_to_compressWrapMirrorLenient_of_qrom (pubBytes := pub) hrej op prep hm LO hsrc
      hfind hres hret (CertiFri.Stark.System.admissible_sound hshape.hadm).1 hplain hT hacc.1 hstmt

private theorem stdQro64_shared_transparent_aux {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) {k : Key} {s : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ : Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toSystem = some s)
    (hroot : k.preprocessedCommit = some #[d₀]) (hT : fixedTraceOk s T = true)
    (hshape : OuterCompact64Shape s P)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleSpongeChunkMax s P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax s 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel s T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ s T stepMax chunkMax rowMax H)
    (hfslots : fslotsBound s 3 ≤ fslots) (hslots : s.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel s T + NT_aux ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge s P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    {inst : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ P k s H (projD dout)
          (output dout a).1 (output dout a).2 ∧
        ¬ OneShardStatementHoldsFieldPlainBase starkModel s T Goldilocks.toZMod P.bounds
            (outerCompactPreamble k (output dout a).1 (output dout a).2))} :
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        @measProb _ _ (fun a =>
          let dout := keygenComp.run H
          QromAcceptedOuterCompactShared64 stepMax chunkMax rowMax s₀ P k s H (projD dout)
            (output dout a).1 (output dout a).2 ∧
          ¬ OneShardStatementHoldsFieldPlainBase starkModel s T Goldilocks.toZMod P.bounds
              (outerCompactPreamble k (output dout a).1 (output dout a).2))
          (inst H)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * fixedRootQueries starkModel s T + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  exact avg_measProb_iff_congr (fun _ _ => Iff.rfl)
    (outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared P s₀ hw hck hks hroot hT hshape
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output)

private theorem stdQro64_shared_zk_aux {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) {k : ZkKey} {s : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {d₀ : Digest}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536) (hml : k.minLogDegree < 65536)
    (hck : k.check = true) (hks : k.toSystem = some s)
    (hroot : k.key.preprocessedCommit = some #[d₀]) (hT : fixedTraceOkZk s T = true)
    (hshape : OuterZkCompact64Shape s P)
    (hstepMax : starkSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : singleZkSpongeChunkMax s k.hidingParams P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : singleZkSpongeRowMax s k.hidingParams 3 3 CertiFri.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueriesZk starkModel s T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH s T CertiFri.P3.VerifyBytesZkKeyed.fixedSaltsZk
          stepMax chunkMax rowMax H)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : s.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueriesZk starkModel s T + NT_aux ≤ 2 ^ 64)
    (hNv : shardQueriesPrunedSponge s P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    {inst : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ P k s H (projD dout)
          (output dout a).1 (output dout a).2 ∧
        ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel s T Goldilocks.toZMod P.bounds
            (outerZkCompactPreamble k (output dout a).1 (output dout a).2))} :
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        @measProb _ _ (fun a =>
          let dout := keygenComp.run H
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ P k s H (projD dout)
            (output dout a).1 (output dout a).2 ∧
          ¬ OneShardStatementHoldsFieldPlainFixedBaseZk starkModel s T Goldilocks.toZMod P.bounds
              (outerZkCompactPreamble k (output dout a).1 (output dout a).2))
          (inst H)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * fixedRootQueriesZk starkModel s T + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  exact avg_measProb_iff_congr (fun _ _ => Iff.rfl)
    (outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared P s₀ hw hrw hml hck hks hroot
      hT hshape hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output)

private theorem stdQro64_shared_pinnedSingle_aux {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) {s : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hT : fixedTraceOk s T = true) (hshape : Ep1V6Tiling2SingleShape s P.bounds)
    (hstepMax : pinnedSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax s P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax s 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel s T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ s T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : s.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel s T + NT_aux ≤ 2 ^ 64)
    (hNv : P.bounds.toBounds.shards * shardQueriesPinnedSponge s P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    {inst : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        QromAcceptedPinnedOuterShared64 stepMax chunkMax rowMax s₀ P s H (projD dout)
          (output dout a).1 (output dout a).2 ∧
        ¬ BatchStatementHoldsFieldBase starkModel s T P.bounds
            (pinnedBatchOf (output dout a).2).batch.preamble)} :
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        @measProb _ _ (fun a =>
          let dout := keygenComp.run H
          QromAcceptedPinnedOuterShared64 stepMax chunkMax rowMax s₀ P s H (projD dout)
            (output dout a).1 (output dout a).2 ∧
          ¬ BatchStatementHoldsFieldBase starkModel s T P.bounds
              (pinnedBatchOf (output dout a).2).batch.preamble)
          (inst H)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * fixedRootQueries starkModel s T + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  have hsl59 : 59 ≤ slots := by
    have : s.fri.numQueries + 1 = 59 := by rw [hshape.hfri]; rfl
    omega
  exact avg_measProb_mono_shipped
    (fun _ _ ⟨⟨⟨⟨hacc, hcov, _, _⟩, _⟩, hdeg⟩, hNot⟩ => ⟨hacc, hcov, hdeg, hNot⟩)
    (ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ s T P.bounds hshape hT
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hsl59 hwidth hAdvU hψ0 hQ hNv (fun dout a => pinnedBatchOf (output dout a).2))

private theorem stdQro64_shared_pinnedMixed_aux {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (P : Profile) (s₀ : Digest) {s : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hT : fixedTraceOk s T = true) (hshape : Ep1V6Tiling2MixedShape s P.bounds)
    (hstepMax : pinnedSpongeMaxSteps P.bounds.toBounds 32 ≤ stepMax)
    (hchunkMax : pinnedSpongeChunkMax s P.bounds.toBounds 3 32 ≤ chunkMax)
    (hrowMax : pinnedSpongeRowMax s 3 3 ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueries starkModel s T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = sharedFixedRootH s₀ s T stepMax chunkMax rowMax H)
    (hfslots : 32 ≤ fslots) (hslots : s.fri.numQueries + 1 ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * fixedRootQueries starkModel s T + NT_aux ≤ 2 ^ 64)
    (hNv : P.bounds.toBounds.shards * shardQueriesPinnedSponge s P.bounds.toBounds 32 ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    {inst : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        QromAcceptedPinnedOuterShared64 stepMax chunkMax rowMax s₀ P s H (projD dout)
          (output dout a).1 (output dout a).2 ∧
        ¬ BatchStatementHoldsFieldBase starkModel s T P.bounds
            (pinnedBatchOf (output dout a).2).batch.preamble)} :
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        @measProb _ _ (fun a =>
          let dout := keygenComp.run H
          QromAcceptedPinnedOuterShared64 stepMax chunkMax rowMax s₀ P s H (projD dout)
            (output dout a).1 (output dout a).2 ∧
          ¬ BatchStatementHoldsFieldBase starkModel s T P.bounds
              (pinnedBatchOf (output dout a).2).batch.preamble)
          (inst H)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * fixedRootQueries starkModel s T + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  have hsl59 : 59 ≤ slots := by
    have : s.fri.numQueries + 1 = 59 := by rw [hshape.hfri]; rfl
    omega
  exact avg_measProb_mono_shipped
    (fun _ _ ⟨⟨⟨⟨hacc, hcov, _, _⟩, _⟩, hdeg⟩, hNot⟩ => ⟨hacc, hcov, hdeg, hNot⟩)
    (ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared s₀ s T P.bounds hshape hT
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hsl59 hwidth hAdvU hψ0 hQ hNv (fun dout a => pinnedBatchOf (output dout a).2))

theorem stdQro64_shared {fslots slots width stepMax chunkMax rowMax : ℕ}
    {D_out W_aux : Type} [Fintype W_aux]
    (h : ShippedQromHop64) (s₀ : Digest)
    (hstepMax : h.stepReq ≤ stepMax) (hchunkMax : h.chunkReq ≤ chunkMax)
    (hrowMax : h.rowReq ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (h.rootQueries + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) = h.sharedRootH s₀ stepMax chunkMax rowMax H)
    (hfslots : h.fslotsReq ≤ fslots) (hslots : h.slotsReq ≤ slots) (hwidth : 32 ≤ width)
    {advU : D_out → ℕ →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (hAdvU : ∀ dout j, IsUnitary (advU dout j))
    {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ}
    (hQ : Q + Nv + 2 * h.rootQueries + NT_aux ≤ 2 ^ 64)
    (hNv : h.verifierQueries ≤ Nv)
    (output : D_out →
      SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
      ByteArray × ByteArray)
    [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dout := keygenComp.run H
        h.acceptedShared stepMax chunkMax rowMax s₀ H (projD dout)
          (output dout a).1 (output dout a).2 ∧
        ¬ h.statementHolds (output dout a).1 (output dout a).2)] :
    (1 / (Fintype.card (SharedSpongeQuery stepMax chunkMax rowMax →
        PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dout := keygenComp.run H
          h.acceptedShared stepMax chunkMax rowMax s₀ H (projD dout)
            (output dout a).1 (output dout a).2 ∧
          ¬ h.statementHolds (output dout a).1 (output dout a).2)
          (runWithOracle H (advU (keygenComp.run H)) (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + Nv + 2 * h.rootQueries + NT_aux : ℝ) / 2 ^ 64) ^ 2) := by
  cases h with
  | transparentSingle _ _ _ P _ _ _ _ hw hck hks hroot hT hshape _ _ _ _ _ _ =>
    exact stdQro64_shared_transparent_aux P s₀ hw hck hks hroot hT hshape
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
  | transparentMixedStrict _ _ _ P _ _ _ _ _ hw hck hks hroot hT hshape _ _ _ _ _ _ =>
    exact stdQro64_shared_transparent_aux P s₀ hw hck hks hroot hT hshape
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
  | zkSingle _ _ _ P _ _ _ _ hw hrw hml hck hks hroot hT hshape _ _ _ _ _ _ =>
    exact stdQro64_shared_zk_aux P s₀ hw hrw hml hck hks hroot hT hshape
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
  | zkMixedStrict _ _ _ P _ _ _ _ _ hw hrw hml hck hks hroot hT hshape _ _ _ _ _ _ =>
    exact stdQro64_shared_zk_aux P s₀ hw hrw hml hck hks hroot hT hshape
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
  | pinnedSingle _ _ _ P _ _ _ _ _ _ _ _ hT _ hshape _ _ _ _ _ _ =>
    exact stdQro64_shared_pinnedSingle_aux P s₀ hT hshape
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
  | pinnedMixedStrict _ _ _ P _ _ _ _ _ _ _ _ _ hT _ hshape _ _ _ _ _ _ =>
    exact stdQro64_shared_pinnedMixed_aux P s₀ hT hshape
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output

end ShippedQromHop64

/-! ### Multi-Hop Heterogeneous Dominating Domains & Joint Keygen Combinators -/

/-- Dominating step bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`61.5b`). -/
def multiHopShipped61StepMax {k : ℕ} (BV : BatchBounds) (hops : Fin k → ShippedQromHop61_5) : ℕ :=
  max (pinnedSpongeMaxSteps BV.toBounds 32) (Finset.univ.sup fun j => (hops j).stepReq)

/-- Dominating chunk bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`61.5b`). -/
def multiHopShipped61ChunkMax {k : ℕ} (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop61_5) : ℕ :=
  max (pinnedSpongeChunkMax sysV BV.toBounds 3 32) (Finset.univ.sup fun j => (hops j).chunkReq)

/-- Dominating row bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`61.5b`). -/
def multiHopShipped61RowMax {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop61_5) : ℕ :=
  max (pinnedSpongeRowMax sysV 3 3) (Finset.univ.sup fun j => (hops j).rowReq)

/-- Dominating `fslots` bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`61.5b`). -/
def multiHopShipped61Fslots {k : ℕ} (hops : Fin k → ShippedQromHop61_5) : ℕ :=
  max 32 (Finset.univ.sup fun j => (hops j).fslotsReq)

/-- Dominating `slots` bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`61.5b`). -/
def multiHopShipped61Slots {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop61_5) : ℕ :=
  max (sysV.fri.numQueries + 1) (Finset.univ.sup fun j => (hops j).slotsReq)

/-- Shared finite QRO query domain for `CompiledIxVM` + `k` heterogeneous shipped outer hops (`61.5b`). -/
abbrev MultiHopShipped61SpongeQuery {k : ℕ} (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop61_5) :=
  SharedSpongeQuery (multiHopShipped61StepMax BV hops)
    (multiHopShipped61ChunkMax sysV BV hops) (multiHopShipped61RowMax sysV hops)

/-- Dominating step bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`64.0b`). -/
def multiHopShipped64StepMax {k : ℕ} (BV : BatchBounds) (hops : Fin k → ShippedQromHop64) : ℕ :=
  max (pinnedSpongeMaxSteps BV.toBounds 32) (Finset.univ.sup fun j => (hops j).stepReq)

/-- Dominating chunk bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`64.0b`). -/
def multiHopShipped64ChunkMax {k : ℕ} (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop64) : ℕ :=
  max (pinnedSpongeChunkMax sysV BV.toBounds 3 32) (Finset.univ.sup fun j => (hops j).chunkReq)

/-- Dominating row bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`64.0b`). -/
def multiHopShipped64RowMax {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop64) : ℕ :=
  max (pinnedSpongeRowMax sysV 3 3) (Finset.univ.sup fun j => (hops j).rowReq)

/-- Dominating `fslots` bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`64.0b`). -/
def multiHopShipped64Fslots {k : ℕ} (hops : Fin k → ShippedQromHop64) : ℕ :=
  max 32 (Finset.univ.sup fun j => (hops j).fslotsReq)

/-- Dominating `slots` bound for inner `CompiledIxVM` + `k` heterogeneous shipped outer hops (`64.0b`). -/
def multiHopShipped64Slots {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop64) : ℕ :=
  max (sysV.fri.numQueries + 1) (Finset.univ.sup fun j => (hops j).slotsReq)

/-- Shared finite QRO query domain for `CompiledIxVM` + `k` heterogeneous shipped outer hops (`64.0b`). -/
abbrev MultiHopShipped64SpongeQuery {k : ℕ} (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop64) :=
  SharedSpongeQuery (multiHopShipped64StepMax BV hops)
    (multiHopShipped64ChunkMax sysV BV hops) (multiHopShipped64RowMax sysV hops)

private theorem le_multiHopShipped61StepMax_in {k : ℕ} (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop61_5) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ multiHopShipped61StepMax BV hops := le_max_left _ _
private theorem le_multiHopShipped61StepMax_hop {k : ℕ} (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop61_5) (j : Fin k) :
    (hops j).stepReq ≤ multiHopShipped61StepMax BV hops :=
  (Finset.le_sup (f := fun i => (hops i).stepReq) (Finset.mem_univ j)).trans (le_max_right _ _)
private theorem le_multiHopShipped61ChunkMax_in {k : ℕ} (sysV : System Goldilocks Digest)
    (BV : BatchBounds) (hops : Fin k → ShippedQromHop61_5) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ multiHopShipped61ChunkMax sysV BV hops := le_max_left _ _
private theorem le_multiHopShipped61ChunkMax_hop {k : ℕ} (sysV : System Goldilocks Digest)
    (BV : BatchBounds) (hops : Fin k → ShippedQromHop61_5) (j : Fin k) :
    (hops j).chunkReq ≤ multiHopShipped61ChunkMax sysV BV hops :=
  (Finset.le_sup (f := fun i => (hops i).chunkReq) (Finset.mem_univ j)).trans (le_max_right _ _)
private theorem le_multiHopShipped61RowMax_in {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop61_5) :
    pinnedSpongeRowMax sysV 3 3 ≤ multiHopShipped61RowMax sysV hops := le_max_left _ _
private theorem le_multiHopShipped61RowMax_hop {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop61_5) (j : Fin k) :
    (hops j).rowReq ≤ multiHopShipped61RowMax sysV hops :=
  (Finset.le_sup (f := fun i => (hops i).rowReq) (Finset.mem_univ j)).trans (le_max_right _ _)
private theorem le_multiHopShipped61Fslots_hop {k : ℕ}
    (hops : Fin k → ShippedQromHop61_5) (j : Fin k) :
    (hops j).fslotsReq ≤ multiHopShipped61Fslots hops :=
  (Finset.le_sup (f := fun i => (hops i).fslotsReq) (Finset.mem_univ j)).trans (le_max_right _ _)
private theorem le_multiHopShipped61Slots_hop {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop61_5) (j : Fin k) :
    (hops j).slotsReq ≤ multiHopShipped61Slots sysV hops :=
  (Finset.le_sup (f := fun i => (hops i).slotsReq) (Finset.mem_univ j)).trans (le_max_right _ _)

private theorem le_multiHopShipped64StepMax_in {k : ℕ} (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop64) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ multiHopShipped64StepMax BV hops := le_max_left _ _
private theorem le_multiHopShipped64StepMax_hop {k : ℕ} (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (hops j).stepReq ≤ multiHopShipped64StepMax BV hops :=
  (Finset.le_sup (f := fun i => (hops i).stepReq) (Finset.mem_univ j)).trans (le_max_right _ _)
private theorem le_multiHopShipped64ChunkMax_in {k : ℕ} (sysV : System Goldilocks Digest)
    (BV : BatchBounds) (hops : Fin k → ShippedQromHop64) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ multiHopShipped64ChunkMax sysV BV hops := le_max_left _ _
private theorem le_multiHopShipped64ChunkMax_hop {k : ℕ} (sysV : System Goldilocks Digest)
    (BV : BatchBounds) (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (hops j).chunkReq ≤ multiHopShipped64ChunkMax sysV BV hops :=
  (Finset.le_sup (f := fun i => (hops i).chunkReq) (Finset.mem_univ j)).trans (le_max_right _ _)
private theorem le_multiHopShipped64RowMax_in {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop64) :
    pinnedSpongeRowMax sysV 3 3 ≤ multiHopShipped64RowMax sysV hops := le_max_left _ _
private theorem le_multiHopShipped64RowMax_hop {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (hops j).rowReq ≤ multiHopShipped64RowMax sysV hops :=
  (Finset.le_sup (f := fun i => (hops i).rowReq) (Finset.mem_univ j)).trans (le_max_right _ _)
private theorem le_multiHopShipped64Fslots_hop {k : ℕ}
    (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (hops j).fslotsReq ≤ multiHopShipped64Fslots hops :=
  (Finset.le_sup (f := fun i => (hops i).fslotsReq) (Finset.mem_univ j)).trans (le_max_right _ _)
private theorem le_multiHopShipped64Slots_hop {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (hops j).slotsReq ≤ multiHopShipped64Slots sysV hops :=
  (Finset.le_sup (f := fun i => (hops i).slotsReq) (Finset.mem_univ j)).trans (le_max_right _ _)

private noncomputable def hopsKeygenComp61 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) :
    ∀ {k : ℕ}, (Fin k → ShippedQromHop61_5) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) (Fin k → Digest)
  | 0, _ => .pure Fin.elim0
  | _ + 1, hops =>
    ((hops 0).keygenComp stepMax chunkMax rowMax).bind fun d0 =>
      (hopsKeygenComp61 stepMax chunkMax rowMax (fun i => hops i.succ)).bind fun ds =>
        .pure (Fin.cons d0 ds)

private theorem queryBound_hopsKeygenComp61 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) :
    ∀ {k : ℕ} (hops : Fin k → ShippedQromHop61_5),
      (hopsKeygenComp61 (fslots := fslots) (slots := slots) (width := width)
        stepMax chunkMax rowMax hops).QueryBound (∑ i : Fin k, (hops i).rootQueries)
  | 0, _ => by simp only [hopsKeygenComp61, Fin.sum_univ_zero]; trivial
  | _ + 1, hops => by
    rw [Fin.sum_univ_succ]
    refine ((hops 0).queryBound_keygenComp stepMax chunkMax rowMax).bind fun _ => ?_
    exact ((queryBound_hopsKeygenComp61 stepMax chunkMax rowMax (fun i => hops i.succ)).bind
      fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

private theorem run_hopsKeygenComp61 {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ) :
    ∀ {k : ℕ} (hops : Fin k → ShippedQromHop61_5)
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width),
      (hopsKeygenComp61 stepMax chunkMax rowMax hops).run H =
        fun i : Fin k => (hops i).sharedRootH s₀ stepMax chunkMax rowMax H
  | 0, _, _ => by funext i; exact Fin.elim0 i
  | _ + 1, hops, H => by
    simp only [hopsKeygenComp61, OracleComp.run_bind, OracleComp.run_pure,
      ShippedQromHop61_5.run_keygenComp s₀, run_hopsKeygenComp61 s₀]
    funext i; exact Fin.cases rfl (fun _ => rfl) i

private noncomputable def innerHopsKeygenComp61 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop61_5) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × (Fin k → Digest)) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun dV =>
    (hopsKeygenComp61 stepMax chunkMax rowMax hops).bind fun dO =>
      .pure (dV, dO)

private theorem queryBound_innerHopsKeygenComp61_in {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop61_5) :
    (innerHopsKeygenComp61 (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysV TV hops).QueryBound
      (fixedRootQueries starkModel sysV TV + ∑ j : Fin k, (hops j).rootQueries) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun _ =>
    ((queryBound_hopsKeygenComp61 stepMax chunkMax rowMax hops).bind fun _ =>
      show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

private theorem queryBound_innerHopsKeygenComp61_hop {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop61_5) (j : Fin k) :
    (innerHopsKeygenComp61 (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysV TV hops).QueryBound
      ((hops j).rootQueries +
        (fixedRootQueries starkModel sysV TV +
          ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) := by
  have hsum : ∑ i : Fin k, (hops i).rootQueries =
      (hops j).rootQueries + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries :=
    (Finset.add_sum_erase Finset.univ (fun i => (hops i).rootQueries) (Finset.mem_univ j)).symm
  exact (queryBound_innerHopsKeygenComp61_in stepMax chunkMax rowMax sysV TV hops).mono (by omega)

private theorem run_innerHopsKeygenComp61 {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop61_5)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (innerHopsKeygenComp61 stepMax chunkMax rowMax sysV TV hops).run H =
      (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
       fun j : Fin k => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H) := by
  simp [innerHopsKeygenComp61, OracleComp.run_bind, OracleComp.run_pure,
    run_sharedPlainKeygenComp s₀, run_hopsKeygenComp61 s₀]

private noncomputable def hopsKeygenComp64 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) :
    ∀ {k : ℕ}, (Fin k → ShippedQromHop64) →
      OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
        PinnedSpongeAns fslots slots width) (Fin k → Digest)
  | 0, _ => .pure Fin.elim0
  | _ + 1, hops =>
    ((hops 0).keygenComp stepMax chunkMax rowMax).bind fun d0 =>
      (hopsKeygenComp64 stepMax chunkMax rowMax (fun i => hops i.succ)).bind fun ds =>
        .pure (Fin.cons d0 ds)

private theorem queryBound_hopsKeygenComp64 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) :
    ∀ {k : ℕ} (hops : Fin k → ShippedQromHop64),
      (hopsKeygenComp64 (fslots := fslots) (slots := slots) (width := width)
        stepMax chunkMax rowMax hops).QueryBound (∑ i : Fin k, (hops i).rootQueries)
  | 0, _ => by simp only [hopsKeygenComp64, Fin.sum_univ_zero]; trivial
  | _ + 1, hops => by
    rw [Fin.sum_univ_succ]
    refine ((hops 0).queryBound_keygenComp stepMax chunkMax rowMax).bind fun _ => ?_
    exact ((queryBound_hopsKeygenComp64 stepMax chunkMax rowMax (fun i => hops i.succ)).bind
      fun _ => show (OracleComp.pure _).QueryBound 0 from trivial).mono (by omega)

private theorem run_hopsKeygenComp64 {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ) :
    ∀ {k : ℕ} (hops : Fin k → ShippedQromHop64)
      (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width),
      (hopsKeygenComp64 stepMax chunkMax rowMax hops).run H =
        fun i : Fin k => (hops i).sharedRootH s₀ stepMax chunkMax rowMax H
  | 0, _, _ => by funext i; exact Fin.elim0 i
  | _ + 1, hops, H => by
    simp only [hopsKeygenComp64, OracleComp.run_bind, OracleComp.run_pure,
      ShippedQromHop64.run_keygenComp s₀, run_hopsKeygenComp64 s₀]
    funext i; exact Fin.cases rfl (fun _ => rfl) i

private noncomputable def innerHopsKeygenComp64 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop64) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × (Fin k → Digest)) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun dV =>
    (hopsKeygenComp64 stepMax chunkMax rowMax hops).bind fun dO =>
      .pure (dV, dO)

private theorem queryBound_innerHopsKeygenComp64_in {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop64) :
    (innerHopsKeygenComp64 (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysV TV hops).QueryBound
      (fixedRootQueries starkModel sysV TV + ∑ j : Fin k, (hops j).rootQueries) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun _ =>
    ((queryBound_hopsKeygenComp64 stepMax chunkMax rowMax hops).bind fun _ =>
      show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

private theorem queryBound_innerHopsKeygenComp64_hop {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (innerHopsKeygenComp64 (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysV TV hops).QueryBound
      ((hops j).rootQueries +
        (fixedRootQueries starkModel sysV TV +
          ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) := by
  have hsum : ∑ i : Fin k, (hops i).rootQueries =
      (hops j).rootQueries + ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries :=
    (Finset.add_sum_erase Finset.univ (fun i => (hops i).rootQueries) (Finset.mem_univ j)).symm
  exact (queryBound_innerHopsKeygenComp64_in stepMax chunkMax rowMax sysV TV hops).mono (by omega)

private theorem run_innerHopsKeygenComp64 {fslots slots width : ℕ}
    (s₀ : Digest) (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop64)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) :
    (innerHopsKeygenComp64 stepMax chunkMax rowMax sysV TV hops).run H =
      (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
       fun j : Fin k => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H) := by
  simp [innerHopsKeygenComp64, OracleComp.run_bind, OracleComp.run_pure,
    run_sharedPlainKeygenComp s₀, run_hopsKeygenComp64 s₀]

/-- Per-hop shipped `CompressWrap::verify_root` / `FixedHop::verify_root` mirror-lenient validity
for an explicit-witness `k`-hop heterogeneous chain (`61.5b`). -/
def MultiHopShipped61MirrorHolds {k : ℕ} (hops : Fin k → ShippedQromHop61_5)
    (outputs : Fin k → ByteArray × ByteArray) : Prop :=
  ∀ j : Fin k, OuterTiling2CompressWrapMirrorLenientHolds (hops j).entry (hops j).base
    ((hops j).preamble (outputs j).1 (outputs j).2)

/-- Per-hop shipped `CompressWrap::verify_root` / `FixedHop::verify_root` mirror-lenient validity
for an explicit-witness `k`-hop heterogeneous chain (`64.0b`). -/
def MultiHopShipped64MirrorHolds {k : ℕ} (hops : Fin k → ShippedQromHop64)
    (outputs : Fin k → ByteArray × ByteArray) : Prop :=
  ∀ j : Fin k, OuterTiling2CompressWrapMirrorLenientHolds (hops j).entry (hops j).base
    ((hops j).preamble (outputs j).1 (outputs j).2)

end MultiHopShippedOuterInfra

section MultiHopShippedOuterQrom

/-- Unified explicit-witness `(m + 1)`-hop heterogeneous full-cap (`61.5b`-per-term) Standard-QRO
conclusion composing `CompiledIxVM` (`VSet.{u}`) with ANY `(m + 1)` shipped outer hops freely
mixing transparent `OuterCompact` and hiding `--stark-zk` `OuterZkCompact` (`CompressWrap` and/or
`FixedHop`, Option C and/or Option B `MixedStrict`) over ONE shared QRO with an exact `(m + 2)`-term
union bound. Honest scope: every hop proof `outputO ds a j` is explicitly output by the adversary
(ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO `balanceKeyOk`, ZERO `statementOk`). -/
def MultiHopShipped61Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (m : ℕ) (hops : Fin (m + 1) → ShippedQromHop61_5) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let stepMax := multiHopShipped61StepMax BV hops
  let chunkMax := multiHopShipped61ChunkMax sysV BV hops
  let rowMax := multiHopShipped61RowMax sysV hops
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : multiHopShipped61Fslots hops ≤ fslots)
    (_hslots : multiHopShipped61Slots sysV hops ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × (Fin (m + 1) → Digest) → ℕ →
      QState (MultiHopShipped61SpongeQuery sysV BV hops ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopShipped61SpongeQuery sysV BV hops ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopShipped61SpongeQuery sysV BV hops ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvV : ℕ} {NvO : Fin (m + 1) → ℕ}
    (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      ∑ j : Fin (m + 1), (hops j).rootQueries) ^ 2 ≤ 2 ^ 123)
    (_hQO : ∀ j : Fin (m + 1), (Q + NvO j + 2 * (hops j).rootQueries +
      (fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin (m + 1), (hops j).verifierQueries ≤ NvO j)
    (attemptV : Digest × (Fin (m + 1) → Digest) →
      MultiHopShipped61SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (outputO : Digest × (Fin (m + 1) → Digest) →
      MultiHopShipped61SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
      Fin (m + 1) → ByteArray × ByteArray)
    [∀ H : MultiHopShipped61SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
        let ds := (dV_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
          (outputO ds a j).1 (outputO ds a j).2) ∧
        ∃ dV : Digest8,
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopShipped61MirrorHolds hops (outputO ds a)))],
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin (m + 1) => (hops j).rootQueries
    (1 / (Fintype.card
        (MultiHopShipped61SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopShipped61SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
            (outputO ds a j).1 (outputO ds a j).2) ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopShipped61MirrorHolds hops (outputO ds a)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((∑ j : Fin (m + 1), NTO j : ℕ) : ℝ) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      ∑ j : Fin (m + 1),
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) ^ 2) / (2 : ℝ) ^ 123)

/-- Unified explicit-witness `(m + 1)`-hop heterogeneous tightened `64.0b`-per-term (`IxVm2p23` +
per-hop `OuterCompact64Shape`/`OuterZkCompact64Shape`) Standard-QRO conclusion. -/
def MultiHopShipped64Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (m : ℕ) (hops : Fin (m + 1) → ShippedQromHop64) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let stepMax := multiHopShipped64StepMax BV hops
  let chunkMax := multiHopShipped64ChunkMax sysV BV hops
  let rowMax := multiHopShipped64RowMax sysV hops
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : multiHopShipped64Fslots hops ≤ fslots)
    (_hslots : multiHopShipped64Slots sysV hops ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × (Fin (m + 1) → Digest) → ℕ →
      QState (MultiHopShipped64SpongeQuery sysV BV hops ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopShipped64SpongeQuery sysV BV hops ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopShipped64SpongeQuery sysV BV hops ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvV : ℕ} {NvO : Fin (m + 1) → ℕ}
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      ∑ j : Fin (m + 1), (hops j).rootQueries ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin (m + 1), Q + NvO j + 2 * (hops j).rootQueries +
      (fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin (m + 1), (hops j).verifierQueries ≤ NvO j)
    (attemptV : Digest × (Fin (m + 1) → Digest) →
      MultiHopShipped64SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (outputO : Digest × (Fin (m + 1) → Digest) →
      MultiHopShipped64SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
      Fin (m + 1) → ByteArray × ByteArray)
    [∀ H : MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
        let ds := (dV_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
          (outputO ds a j).1 (outputO ds a j).2) ∧
        ∃ dV : Digest8,
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopShipped64MirrorHolds hops (outputO ds a)))],
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin (m + 1) => (hops j).rootQueries
    (1 / (Fintype.card
        (MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
            (outputO ds a j).1 (outputO ds a j).2) ∧
          ∃ dV : Digest8,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopShipped64MirrorHolds hops (outputO ds a)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((∑ j : Fin (m + 1), NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin (m + 1),
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCapV : Nat}
  {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
  {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
  {frontOptsV : FrontOptions} {frV : Front}
  (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
  {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
  {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)} {idV : String → Except String Nat}
  {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
  {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
  {keyV : Key} {sysV : System Goldilocks Digest}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV = true)
  (hDepthCapV : groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV : checkStaticHfuelParametric false rowCapV fuelEraseMinV
    certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth
    bindSlopeV bindSlackV
    (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      rowCapV) 0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)

include hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-- **Master `(m + 1)`-Hop Heterogeneous Shipped Outer Standard-QRO Theorem (Full-Cap `61.5b`):**
composes `CompiledIxVM` (`VSet.{u}`) with ANY `(m + 1)`-hop chain of shipped transparent
`OuterCompact` and/or hiding `--stark-zk` `OuterZkCompact` hops (`CompressWrap::verify_root` and/or
`FixedHop::verify_root`, Option C and/or Option B `MixedStrict`) over ONE shared QRO with an exact
`(m + 2)`-term Standard-QRO union bound! -/
theorem compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom61_5_strict_withCap
    (m : ℕ) (hops : Fin (m + 1) → ShippedQromHop61_5) :
    MultiHopShipped61Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV m hops := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := multiHopShipped61StepMax BV hops
  let cM := multiHopShipped61ChunkMax sysV BV hops
  let rM := multiHopShipped61RowMax sysV hops
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_multiHopShipped61StepMax_in BV hops) (le_multiHopShipped61ChunkMax_in sysV BV hops)
    (le_multiHopShipped61RowMax_in sysV hops)
    (innerHopsKeygenComp61 sM cM rM sysV TV hops) (default, fun _ => default) Prod.fst _
    (queryBound_innerHopsKeygenComp61_in sM cM rM sysV TV hops)
    (fun H => congrArg Prod.fst (run_innerHopsKeygenComp61 s₀ sM cM rM sysV TV hops H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := fun j : Fin (m + 1) =>
    (hops j).stdQro61_5_shared s₀
      (le_multiHopShipped61StepMax_hop BV hops j)
      (le_multiHopShipped61ChunkMax_hop sysV BV hops j)
      (le_multiHopShipped61RowMax_hop sysV hops j)
      (innerHopsKeygenComp61 sM cM rM sysV TV hops) (default, fun _ => default) (fun p => p.2 j) _
      (queryBound_innerHopsKeygenComp61_hop sM cM rM sysV TV hops j)
      (fun H => congrArg (fun p => p.2 j) (run_innerHopsKeygenComp61 s₀ sM cM rM sysV TV hops H))
      ((le_multiHopShipped61Fslots_hop hops j).trans hfslots)
      ((le_multiHopShipped61Slots_hop sysV hops j).trans hslots)
      hwidth hAdvU hψ0 (hQO j) (hNvO j) (fun ds a => outputO ds a j)
  refine avg_measProb_le_add_sum_fin_keygen (run_innerHopsKeygenComp61 s₀ sM cM rM sysV TV hops)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hV hO (fun H a hBad => by
    obtain ⟨hQV_acc, hQO_acc, dV, hclV, hNot⟩ := hBad
    have hrun := run_innerHopsKeygenComp61 s₀ sM cM rM sysV TV hops H
    by_contra hcon; rw [not_or] at hcon; push Not at hcon
    dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
    have hFBO : ∀ j : Fin (m + 1), (hops j).statementHolds
        (outputO (sharedFixedRootH s₀ sysV TV sM cM rM H,
          fun i => (hops i).sharedRootH s₀ sM cM rM H) a j).1
        (outputO (sharedFixedRootH s₀ sysV TV sM cM rM H,
          fun i => (hops i).sharedRootH s₀ sM cM rM H) a j).2 := fun j =>
      Classical.byContradiction fun hno => hcon.2 j ⟨hQO_acc j, hno⟩
    exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
        (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV,
      fun j => (hops j).to_compressWrapMirrorLenient (hQO_acc j) (hFBO j)⟩)

/-- **Master `(m + 1)`-Hop Heterogeneous Shipped Outer Standard-QRO Theorem (Tightened `64.0b`
`IxVm2p23` + per-hop `OuterCompact64Shape`/`OuterZkCompact64Shape`):** composes `CompiledIxVM`
(`BatchLogDegLE 23`, `VSet.{u}`) with ANY `(m + 1)`-hop chain of shipped transparent and/or hiding
`--stark-zk` outer hops with an exact `(m + 2)`-term `64.0b` Standard-QRO union bound! -/
theorem compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (m : ℕ) (hops : Fin (m + 1) → ShippedQromHop64) :
    MultiHopShipped64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV m hops := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := multiHopShipped64StepMax BV hops
  let cM := multiHopShipped64ChunkMax sysV BV hops
  let rM := multiHopShipped64RowMax sysV hops
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_multiHopShipped64StepMax_in BV hops) (le_multiHopShipped64ChunkMax_in sysV BV hops)
    (le_multiHopShipped64RowMax_in sysV hops)
    (innerHopsKeygenComp64 sM cM rM sysV TV hops) (default, fun _ => default) Prod.fst _
    (queryBound_innerHopsKeygenComp64_in sM cM rM sysV TV hops)
    (fun H => congrArg Prod.fst (run_innerHopsKeygenComp64 s₀ sM cM rM sysV TV hops H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := fun j : Fin (m + 1) =>
    (hops j).stdQro64_shared s₀
      (le_multiHopShipped64StepMax_hop BV hops j)
      (le_multiHopShipped64ChunkMax_hop sysV BV hops j)
      (le_multiHopShipped64RowMax_hop sysV hops j)
      (innerHopsKeygenComp64 sM cM rM sysV TV hops) (default, fun _ => default) (fun p => p.2 j) _
      (queryBound_innerHopsKeygenComp64_hop sM cM rM sysV TV hops j)
      (fun H => congrArg (fun p => p.2 j) (run_innerHopsKeygenComp64 s₀ sM cM rM sysV TV hops H))
      ((le_multiHopShipped64Fslots_hop hops j).trans hfslots)
      ((le_multiHopShipped64Slots_hop sysV hops j).trans hslots)
      hwidth hAdvU hψ0 (hQO j) (hNvO j) (fun ds a => outputO ds a j)
  refine avg_measProb_le_add_sum_fin_keygen (run_innerHopsKeygenComp64 s₀ sM cM rM sysV TV hops)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hV hO (fun H a hBad => by
    obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
    have hrun := run_innerHopsKeygenComp64 s₀ sM cM rM sysV TV hops H
    by_contra hcon; rw [not_or] at hcon; push Not at hcon
    dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
    have hFBO : ∀ j : Fin (m + 1), (hops j).statementHolds
        (outputO (sharedFixedRootH s₀ sysV TV sM cM rM H,
          fun i => (hops i).sharedRootH s₀ sM cM rM H) a j).1
        (outputO (sharedFixedRootH s₀ sysV TV sM cM rM H,
          fun i => (hops i).sharedRootH s₀ sM cM rM H) a j).2 := fun j =>
      Classical.byContradiction fun hno => hcon.2 j ⟨hQO_acc j, hno⟩
    exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
        (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
      fun j => (hops j).to_compressWrapMirrorLenient (hQO_acc j) (hFBO j)⟩)

/-- **Mixed Transparent-Prefix (`m` hops) + Final Hiding `--stark-zk` Hop (`m + 1` total hops,
full-cap `61.5b`):** production pattern where `m` inner compression hops use transparent
`OuterCompact` (`isZk = false`) and the final user-facing hop uses hiding `--stark-zk`
`OuterZkCompact` (`isZk = true`), proved directly via `Fin.snoc`. -/
theorem compiled_ixvm_multihop_shippedOuter_transparentPrefix_finalZk_qrom61_5_strict_withCap
    (m : ℕ) (transPrefix : Fin m → ShippedQromHop61_5)
    (hTrans : ∀ i : Fin m, (transPrefix i).isZk = false)
    (finalZk : ShippedQromHop61_5) (hFinalZk : finalZk.isZk = true) :
    let hops : Fin (m + 1) → ShippedQromHop61_5 := Fin.snoc transPrefix finalZk
    (∀ i : Fin m, (hops i.castSucc).isZk = false) ∧
    (hops (Fin.last m)).isZk = true ∧
    MultiHopShipped61Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV m hops :=
  ⟨fun i => by simp [Fin.snoc_castSucc, hTrans i], by simp [Fin.snoc_last, hFinalZk],
    compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom61_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      m (Fin.snoc transPrefix finalZk)⟩

/-- **Mixed Transparent-Prefix (`m` hops) + Final Hiding `--stark-zk` Hop (`m + 1` total hops,
tightened `64.0b` `IxVm2p23`).** -/
theorem compiled_ixvm_multihop_shippedOuter_transparentPrefix_finalZk_qrom64_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (m : ℕ) (transPrefix : Fin m → ShippedQromHop64)
    (hTrans : ∀ i : Fin m, (transPrefix i).isZk = false)
    (finalZk : ShippedQromHop64) (hFinalZk : finalZk.isZk = true) :
    let hops : Fin (m + 1) → ShippedQromHop64 := Fin.snoc transPrefix finalZk
    (∀ i : Fin m, (hops i.castSucc).isZk = false) ∧
    (hops (Fin.last m)).isZk = true ∧
    MultiHopShipped64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV m hops :=
  ⟨fun i => by simp [Fin.snoc_castSucc, hTrans i], by simp [Fin.snoc_last, hFinalZk],
    compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV m (Fin.snoc transPrefix finalZk)⟩

/-- **Production Pinned-Intermediate-Prefix (`m` hops, `stage1Pinning = true`, `balanced`/`ultraZk`)
+ Terminal Unpinned/ZK Hop (`m + 1` total hops, full-cap `61.5b`, Finding 18B):**
explicitly enforces `isPinned = true` on every intermediate hop `0..m-1`, `isPinned = false` on the
terminal hop `m`, AND explicit BLAKE3 VK-hash chaining
`(_root_.Address.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ`. -/
theorem compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom61_5_strict_withCap
    (m : ℕ) (pinnedPrefix : Fin m → ShippedQromHop61_5)
    (hPin : ∀ i : Fin m, (pinnedPrefix i).isPinned = true)
    (finalHop : ShippedQromHop61_5) (hFinalUnp : finalHop.isPinned = false)
    (vkDig : Fin (m + 1) → ByteArray)
    (hVkBind : ∀ i : Fin m, (_root_.Address.blake3Pure (pinnedPrefix i).vkBytes).hash = vkDig i.succ) :
    let hops : Fin (m + 1) → ShippedQromHop61_5 := Fin.snoc pinnedPrefix finalHop
    (∀ i : Fin m, (hops i.castSucc).isPinned = true) ∧
    (hops (Fin.last m)).isPinned = false ∧
    (∀ i : Fin m, (_root_.Address.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) ∧
    MultiHopShipped61Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV m hops :=
  ⟨fun i => by simp [Fin.snoc_castSucc, hPin i],
    by simp [Fin.snoc_last, hFinalUnp],
    fun i => by simp [Fin.snoc_castSucc, hVkBind i],
    compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom61_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      m (Fin.snoc pinnedPrefix finalHop)⟩

/-- **Production Pinned-Intermediate-Prefix (`m` hops, `stage1Pinning = true`, `Ep1V6Tiling2*Shape`)
+ Terminal Unpinned/ZK Hop (`m + 1` total hops, tightened `64.0b` `IxVm2p23`, Finding 18B):**
explicitly enforces `isPinned = true` on intermediate hops `0..m-1`, `isPinned = false` on the
terminal hop `m`, AND explicit BLAKE3 VK-hash chaining
`(_root_.Address.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ`. -/
theorem compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom64_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (m : ℕ) (pinnedPrefix : Fin m → ShippedQromHop64)
    (hPin : ∀ i : Fin m, (pinnedPrefix i).isPinned = true)
    (finalHop : ShippedQromHop64) (hFinalUnp : finalHop.isPinned = false)
    (vkDig : Fin (m + 1) → ByteArray)
    (hVkBind : ∀ i : Fin m, (_root_.Address.blake3Pure (pinnedPrefix i).vkBytes).hash = vkDig i.succ) :
    let hops : Fin (m + 1) → ShippedQromHop64 := Fin.snoc pinnedPrefix finalHop
    (∀ i : Fin m, (hops i.castSucc).isPinned = true) ∧
    (hops (Fin.last m)).isPinned = false ∧
    (∀ i : Fin m, (_root_.Address.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) ∧
    MultiHopShipped64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV m hops :=
  ⟨fun i => by simp [Fin.snoc_castSucc, hPin i],
    by simp [Fin.snoc_last, hFinalUnp],
    fun i => by simp [Fin.snoc_castSucc, hVkBind i],
    compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV m (Fin.snoc pinnedPrefix finalHop)⟩

/-- **Concrete `compactFourHops = 4` (`3 + 1` hops) Heterogeneous Shipped Outer QRO (`61.5b`).** -/
theorem compiled_ixvm_4hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap
    (hops : Fin 4 → ShippedQromHop61_5) :
    MultiHopShipped61Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV 3 hops :=
  compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom61_5_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV 3 hops

/-- **Concrete RC2 `maxAiurHops = 8` (`7 + 1` hops) Heterogeneous Shipped Outer QRO (`61.5b`).** -/
theorem compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap
    (hops : Fin 8 → ShippedQromHop61_5) :
    MultiHopShipped61Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV 7 hops :=
  compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom61_5_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV 7 hops

/-- **Concrete `compactFourHops = 4` (`3 + 1` hops) Heterogeneous Shipped Outer QRO (`64.0b` `IxVm2p23`).** -/
theorem compiled_ixvm_4hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hops : Fin 4 → ShippedQromHop64) :
    MultiHopShipped64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV 3 hops :=
  compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV 3 hops

/-- **Concrete RC2 `maxAiurHops = 8` (`7 + 1` hops) Heterogeneous Shipped Outer QRO (`64.0b` `IxVm2p23`).** -/
theorem compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hops : Fin 8 → ShippedQromHop64) :
    MultiHopShipped64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV 7 hops :=
  compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV 7 hops

/-- **`(m + 1)`-Hop Heterogeneous Shipped Outer Explicit `CheckEnv` `no-False` (`VSet.{u}`,
`61.5b`-per-term):** lifts `compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom61_5_strict_withCap`
directly to `IxVMNoFalseCheckEnvRunCollision ∧ MultiHopShipped61MirrorHolds`. -/
theorem compiled_ixvm_multihop_shippedOuter_heterogeneous_checkEnv_no_False_VSet_qrom61_5_strict_withCap
    (m : ℕ) (hops : Fin (m + 1) → ShippedQromHop61_5) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := multiHopShipped61StepMax BV hops
    let chunkMax := multiHopShipped61ChunkMax sysV BV hops
    let rowMax := multiHopShipped61RowMax sysV hops
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : multiHopShipped61Fslots hops ≤ fslots)
      (_hslots : multiHopShipped61Slots sysV hops ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × (Fin (m + 1) → Digest) → ℕ →
        QState (MultiHopShipped61SpongeQuery sysV BV hops ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (MultiHopShipped61SpongeQuery sysV BV hops ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
      {ψ0 : QState (MultiHopShipped61SpongeQuery sysV BV hops ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV : ℕ} {NvO : Fin (m + 1) → ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        ∑ j : Fin (m + 1), (hops j).rootQueries) ^ 2 ≤ 2 ^ 123)
      (_hQO : ∀ j : Fin (m + 1), (Q + NvO j + 2 * (hops j).rootQueries +
        (fixedRootQueries starkModel sysV TV +
          ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries)) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : ∀ j : Fin (m + 1), (hops j).verifierQueries ≤ NvO j)
      (attemptV : Digest × (Fin (m + 1) → Digest) →
        MultiHopShipped61SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × (Fin (m + 1) → Digest) →
        MultiHopShipped61SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin (m + 1) → ByteArray × ByteArray)
      [∀ H : MultiHopShipped61SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
            (outputO ds a j).1 (outputO ds a j).2) ∧
          ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               MultiHopShipped61MirrorHolds hops (outputO ds a)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fun j : Fin (m + 1) => (hops j).rootQueries
      (1 / (Fintype.card
          (MultiHopShipped61SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopShipped61SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
            let ds := (dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
              (outputO ds a j).1 (outputO ds a j).2) ∧
            ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 MultiHopShipped61MirrorHolds hops (outputO ds a)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     fun j => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvV + 2 * NTV + ((∑ j : Fin (m + 1), NTO j : ℕ) : ℝ) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        ∑ j : Fin (m + 1),
          (7 / 8 : ℝ) *
            (((Q + NvO j + 2 * NTO j +
              ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom61_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV m hops
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  exact avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO)

/-- **`(m + 1)`-Hop Heterogeneous Shipped Outer Explicit `CheckEnv` `no-False` (`VSet.{u}`,
tightened `64.0b`-per-term `IxVm2p23`).** -/
theorem compiled_ixvm_multihop_shippedOuter_heterogeneous_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (m : ℕ) (hops : Fin (m + 1) → ShippedQromHop64) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := multiHopShipped64StepMax BV hops
    let chunkMax := multiHopShipped64ChunkMax sysV BV hops
    let rowMax := multiHopShipped64RowMax sysV hops
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : multiHopShipped64Fslots hops ≤ fslots)
      (_hslots : multiHopShipped64Slots sysV hops ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × (Fin (m + 1) → Digest) → ℕ →
        QState (MultiHopShipped64SpongeQuery sysV BV hops ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (MultiHopShipped64SpongeQuery sysV BV hops ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
      {ψ0 : QState (MultiHopShipped64SpongeQuery sysV BV hops ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV : ℕ} {NvO : Fin (m + 1) → ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        ∑ j : Fin (m + 1), (hops j).rootQueries ≤ 2 ^ 64)
      (_hQO : ∀ j : Fin (m + 1), Q + NvO j + 2 * (hops j).rootQueries +
        (fixedRootQueries starkModel sysV TV +
          ∑ i ∈ Finset.univ.erase j, (hops i).rootQueries) ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : ∀ j : Fin (m + 1), (hops j).verifierQueries ≤ NvO j)
      (attemptV : Digest × (Fin (m + 1) → Digest) →
        MultiHopShipped64SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × (Fin (m + 1) → Digest) →
        MultiHopShipped64SpongeQuery sysV BV hops × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin (m + 1) → ByteArray × ByteArray)
      [∀ H : MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
            (outputO ds a j).1 (outputO ds a j).2) ∧
          ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : DigestWords),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               MultiHopShipped64MirrorHolds hops (outputO ds a)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fun j : Fin (m + 1) => (hops j).rootQueries
      (1 / (Fintype.card
          (MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopShipped64SpongeQuery sysV BV hops → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := fun j : Fin (m + 1) => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H
            let ds := (dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            (∀ j : Fin (m + 1), (hops j).acceptedShared stepMax chunkMax rowMax s₀ H (dO_H j)
              (outputO ds a j).1 (outputO ds a j).2) ∧
            ∃ (dV : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : DigestWords),
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 MultiHopShipped64MirrorHolds hops (outputO ds a)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     fun j => (hops j).sharedRootH s₀ stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvV + 2 * NTV + ((∑ j : Fin (m + 1), NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
        ∑ j : Fin (m + 1),
          (7 / 8 : ℝ) *
            (((Q + NvO j + 2 * NTO j +
              ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV m hops
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  exact avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hDegV, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO)

end MultiHopShippedOuterQrom

/-! ## Section 5B: Kernel-Checked Anti-Vacuity Witnesses (`OuterCompact64Shape`,
`OuterZkCompact64Shape`, Capped Verifier Rejection Controls, & `Nonempty ShippedQromHop64`)

Proves unconditionally (zero hypotheses) that concrete decoded wire keys (`Key.toSystem = some sys`
with `sys.maxLogDegree = 27`, and `ZkKey.toSystem = some sys` with `sys.maxLogDegree = 26`) inhabit
`OuterCompact64Shape` and `OuterZkCompact64Shape` across ALL 6 `(zk, preset)` combinations
(`balanced`, `fast`, `ultraZk`/`ultra`), that the runtime-capped verifiers strictly reject proofs
whose active trace `log_degree` exceeds the per-preset cap, and that ANY `ShippedQromHop61_5`
satisfying the capped shape inhabits `ShippedQromHop64` across all 4 constructors
(`Nonempty ShippedQromHop64`). -/

section AntiVacuity64

private def nonvacuousOuterKeyCircuit : KeyCircuit where
  mainWidth := 1
  preprocessedWidth := 1
  preprocessedHeight := 16
  maxConstraintDegree := 1
  lookupGroupSize := 1
  lookupPrefixLen := 1
  graph := { nodes := #[.const (Goldilocks.ofNat 0)], zeros := #[0], lookups := #[] }

private def nonvacuousOuterKeyParams (fri : FriParams) : KeyParams where
  logBlowup := fri.logBlowup
  capHeight := 0
  logFinalPolyLen := fri.logFinalPolyLen
  maxLogArity := fri.maxLogArity
  numQueries := fri.numQueries
  commitPowBits := fri.commitPowBits
  queryPowBits := fri.queryPowBits
  stage1Pinning := false

private def nonvacuousOuterKey (fri : FriParams) : Key where
  vkDigest := vkDigestOf #[nonvacuousOuterKeyCircuit] #[0]
  params := nonvacuousOuterKeyParams fri
  circuits := #[nonvacuousOuterKeyCircuit]
  preprocessedCommit := some #[default]
  preprocessedIndices := #[some 0]

private def nonvacuousOuterZkKey (fri : FriParams) : ZkKey where
  key := { nonvacuousOuterKey fri with
    vkDigest := vkDigestOfZk #[nonvacuousOuterKeyCircuit] #[0] }
  randomizerWidth := 4
  minLogDegree := minZkLogDegree fri.numQueries 3 fri.maxLogArity

private def nonvacuousOuterFixedTrace : FixedTrace Goldilocks :=
  #[Array.replicate 16 #[Goldilocks.ofNat 0]]

private def nonvacuousOuterProfile (zk : Bool) (fri : FriParams) : Profile where
  fri := fri
  bounds := outerBounds
  listSize := 8
  zk := zk
  rejectInactivePreprocessed := true

private def nonvacuousOuterSystem (fri : FriParams) (maxLogDeg : ℕ) : System Goldilocks Digest where
  circuits := #[nonvacuousOuterKeyCircuit.toCircuit]
  preprocessedCommit := some default
  preprocessedIndices := #[some 0]
  fri := fri
  maxLogDegree := maxLogDeg

private theorem nat_log2_two_pow_av (k : ℕ) : Nat.log2 (2 ^ k) = k := by
  induction k with
  | zero => rw [Nat.log2_def]; simp
  | succ k ih =>
    rw [Nat.log2_def]
    have hge : 2 ^ (k + 1) ≥ 2 := by
      have := Nat.one_le_two_pow (n := k)
      rw [Nat.pow_succ]; omega
    simp only [hge, ↓reduceIte]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hdiv, ih]

private theorem nat_log2_16_av : Nat.log2 16 = 4 := by
  simpa using nat_log2_two_pow_av 4

private theorem nonvacuousOuterKeyCircuit_wireOk :
    nonvacuousOuterKeyCircuit.wireOk = true := by
  simp [KeyCircuit.wireOk, nonvacuousOuterKeyCircuit, CertiFri.P3.Wire.nodeWireOk]

private theorem nonvacuousOuterKey_wireOk (fri : FriParams)
    (h1 : fri.logBlowup < 65536) (h2 : fri.logFinalPolyLen < 65536)
    (h3 : fri.maxLogArity < 65536) (h4 : fri.numQueries < 65536)
    (h5 : fri.commitPowBits < 65536) (h6 : fri.queryPowBits < 65536) :
    (nonvacuousOuterKey fri).wireOk = true := by
  simp [Key.wireOk, KeyParams.wireOk, nonvacuousOuterKey, nonvacuousOuterKeyParams,
    nonvacuousOuterKeyCircuit_wireOk, h1, h2, h3, h4, h5, h6]

private theorem nonvacuousOuterZkKey_wireOk (fri : FriParams)
    (h1 : fri.logBlowup < 65536) (h2 : fri.logFinalPolyLen < 65536)
    (h3 : fri.maxLogArity < 65536) (h4 : fri.numQueries < 65536)
    (h5 : fri.commitPowBits < 65536) (h6 : fri.queryPowBits < 65536) :
    (nonvacuousOuterZkKey fri).key.wireOk = true := by
  simp [Key.wireOk, KeyParams.wireOk, nonvacuousOuterZkKey, nonvacuousOuterKey,
    nonvacuousOuterKeyParams, nonvacuousOuterKeyCircuit_wireOk, h1, h2, h3, h4, h5, h6]

private theorem nonvacuousOuterKey_toSystem (fri : FriParams) :
    (nonvacuousOuterKey fri).toSystem =
      some (nonvacuousOuterSystem fri (31 - fri.logBlowup)) := by
  simp [Key.toSystem, Key.buildSystem, KeyParams.toFriParams, nonvacuousOuterKey,
    nonvacuousOuterKeyParams, nonvacuousOuterSystem, CertiFri.P3.Wire.unpinnedMaxLogLdeHeight]

private theorem nonvacuousOuterZkKey_toSystem (fri : FriParams) :
    (nonvacuousOuterZkKey fri).toSystem =
      some (nonvacuousOuterSystem fri (30 - fri.logBlowup)) := by
  simp [ZkKey.toSystem, Key.buildSystem, KeyParams.toFriParams, nonvacuousOuterZkKey,
    nonvacuousOuterKey, nonvacuousOuterKeyParams, nonvacuousOuterSystem,
    CertiFri.P3.Wire.twoAdicity]

private theorem nonvacuousOuterKeyCircuit_validate :
    KeyCircuit.validate 4 nonvacuousOuterKeyCircuit = some 0 := by
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  have hqf : ∀ k, nonvacuousOuterKeyCircuit.graph.quotientFitsAt 1 1 k = true := by
    intro k
    simp [nonvacuousOuterKeyCircuit, Graph.quotientFitsAt, Admissible.sweepDeg,
      Admissible.nodeDeg, lookupGroups, Model.lookupGroupFits]
    have := Nat.two_pow_pos k; omega
  unfold KeyCircuit.validate
  simp [nonvacuousOuterKeyCircuit, CertiFri.P3.Wire.recomputeDegrees?, KeyCircuit.nodeBoundsOk,
    KeyCircuit.contextsOk, KeyCircuit.lookupDegree, KeyCircuit.quotientDegree,
    Graph.quotientFits, CertiFri.P3.Wire.maxLookupGroup, CertiFri.P3.Wire.twoAdicity, hnp1]
  intro k _
  simpa [nonvacuousOuterKeyCircuit] using hqf k

private theorem nonvacuousOuterKey_trailerOk (fri : FriParams) (hlb : fri.logBlowup = 4) :
    (nonvacuousOuterKey fri).trailerOk = true := by
  unfold Key.trailerOk
  simp [nonvacuousOuterKey, nonvacuousOuterKeyParams, nonvacuousOuterKeyCircuit, hlb, nat_log2_16_av]

private theorem nonvacuousOuterZkKey_trailerOk (fri : FriParams) (hlb : fri.logBlowup = 4) :
    (nonvacuousOuterZkKey fri).trailerOk = true := by
  unfold ZkKey.trailerOk Key.trailerOk
  simp [nonvacuousOuterZkKey, nonvacuousOuterKey, nonvacuousOuterKeyParams,
    nonvacuousOuterKeyCircuit, hlb, nat_log2_16_av]

private theorem nonvacuousOuterFixedTrace_ok (fri : FriParams) (m : ℕ) (hlb : fri.logBlowup = 4) :
    fixedTraceOk (nonvacuousOuterSystem fri m) nonvacuousOuterFixedTrace = true := by
  unfold fixedTraceOk
  simp [nonvacuousOuterSystem, nonvacuousOuterFixedTrace, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, hlb, nat_log2_16_av]
  refine ⟨by decide, fun i _ => ?_⟩
  simp [CertiFri.Exec.Stark.fixedRows]

private theorem nonvacuousOuterFixedTrace_okZk (fri : FriParams) (m : ℕ) (hlb : fri.logBlowup = 4) :
    fixedTraceOkZk (nonvacuousOuterSystem fri m) nonvacuousOuterFixedTrace = true := by
  unfold fixedTraceOkZk CertiFri.Exec.Stark.fixedTraceOk System.zkFixedView
  simp [nonvacuousOuterSystem, nonvacuousOuterFixedTrace, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, CertiFri.Exec.Stark.fixedRows, hlb, nat_log2_16_av]
  refine ⟨by decide, ?_⟩
  change (Array.replicate 16 #[Goldilocks.ofNat 0]).all (fun a => a.size == 1) = true
  rw [Array.all_eq_true]
  intro i hi
  simp

private theorem minZkLogDegree_le_12_av {q a : ℕ} (hq : q ≤ 200) (ha : a ≤ 3) :
    minZkLogDegree q 3 a ≤ 12 := by
  unfold minZkLogDegree
  have hle : q * 2 ^ max a 1 + 2 * 3 ≤ 2 ^ 12 := by
    have : 2 ^ max a 1 ≤ 8 := by
      have : max a 1 ≤ 3 := by omega
      calc 2 ^ max a 1 ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) this
        _ = 8 := by norm_num
    nlinarith
  have hnp : (q * 2 ^ max a 1 + 2 * 3).nextPowerOfTwo ≤ 2 ^ 12 :=
    Nat.nextPowerOfTwo_le hle ⟨12, rfl⟩
  have hlt : (q * 2 ^ max a 1 + 2 * 3).nextPowerOfTwo < 2 ^ 13 := by omega
  have hne : (q * 2 ^ max a 1 + 2 * 3).nextPowerOfTwo ≠ 0 := by
    have := Nat.le_nextPowerOfTwo (q * 2 ^ max a 1 + 2 * 3)
    omega
  have hlog : Nat.log2 (q * 2 ^ max a 1 + 2 * 3).nextPowerOfTwo < 13 :=
    (Nat.log2_lt hne).mpr hlt
  omega

private theorem nonvacuousOuterZkKey_paramsOk (fri : FriParams)
    (hlb : fri.logBlowup = 4) (hq : fri.numQueries ≤ 200) (ha : fri.maxLogArity ≤ 3) :
    (nonvacuousOuterZkKey fri).paramsOk = true := by
  have hmin : minZkLogDegree fri.numQueries 3 fri.maxLogArity ≤ 12 :=
    minZkLogDegree_le_12_av hq ha
  unfold ZkKey.paramsOk
  simp only [nonvacuousOuterZkKey, nonvacuousOuterKey, nonvacuousOuterKeyParams,
    CertiFri.P3.Wire.twoAdicity, hlb, Bool.not_false, Bool.true_and, beq_self_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide, by omega⟩

private theorem nonvacuousOuterKey_check_aux (fri : FriParams)
    (hlb : fri.logBlowup = 4) (hok : (nonvacuousOuterKeyParams fri).ok = true) :
    (nonvacuousOuterKey fri).check = true := by
  unfold Key.check
  have hmap : (nonvacuousOuterKey fri).circuits.mapM
      (KeyCircuit.validate (nonvacuousOuterKey fri).params.logBlowup) = some #[0] := by
    simp [nonvacuousOuterKey, nonvacuousOuterKeyParams, hlb, nonvacuousOuterKeyCircuit_validate]
  rw [hmap]
  simp only [Bool.and_eq_true]
  refine ⟨hok, ?_, nonvacuousOuterKey_trailerOk fri hlb⟩
  change (vkDigestOf #[nonvacuousOuterKeyCircuit] #[0] ==
    vkDigestOf #[nonvacuousOuterKeyCircuit] #[0]) = true
  exact beq_self_eq_true _

private theorem nonvacuousOuterZkKey_check_aux (fri : FriParams)
    (hlb : fri.logBlowup = 4) (hq : fri.numQueries ≤ 200) (ha : fri.maxLogArity ≤ 3)
    (hok : (nonvacuousOuterKeyParams fri).ok = true) :
    (nonvacuousOuterZkKey fri).check = true := by
  unfold ZkKey.check
  have hmap : (nonvacuousOuterZkKey fri).key.circuits.mapM
      (KeyCircuit.validate (nonvacuousOuterZkKey fri).key.params.logBlowup) = some #[0] := by
    simp [nonvacuousOuterZkKey, nonvacuousOuterKey, nonvacuousOuterKeyParams, hlb,
      nonvacuousOuterKeyCircuit_validate]
  rw [hmap]
  simp only [Bool.and_eq_true]
  refine ⟨⟨nonvacuousOuterZkKey_paramsOk fri hlb hq ha, hok⟩, ?_,
    nonvacuousOuterZkKey_trailerOk fri hlb⟩
  change (vkDigestOfZk #[nonvacuousOuterKeyCircuit] #[0] ==
    vkDigestOfZk #[nonvacuousOuterKeyCircuit] #[0]) = true
  exact beq_self_eq_true _

private theorem nonvacuous_boundsLE (fri : FriParams) (cap : ℕ) (hcap : cap ≤ 64) :
    BoundsLE (systemWithMaxLogDegree (nonvacuousOuterSystem fri 27) cap)
      outerBounds.toBounds 64 := by
  refine ⟨?_, hcap, ?_, ?_, ?_, ?_⟩ <;>
    simp [systemWithMaxLogDegree, nonvacuousOuterSystem, outerBounds, BatchBounds.toBounds]

private theorem nonvacuous_boundsLE_zk (fri : FriParams) (cap : ℕ) (hcap : cap ≤ 64) :
    BoundsLE (systemWithMaxLogDegree (nonvacuousOuterSystem fri 26) cap)
      outerBounds.toBounds 64 := by
  refine ⟨?_, hcap, ?_, ?_, ?_, ?_⟩ <;>
    simp [systemWithMaxLogDegree, nonvacuousOuterSystem, outerBounds, BatchBounds.toBounds]

private theorem nonvacuousOuterSystem_admissible (fri : FriParams) (m cap : ℕ) (hcap4 : 4 ≤ cap) :
    (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap).admissible = true := by
  unfold System.admissible Admissible.fixedOk Admissible.heightOk Admissible.lookupsPlainOk
  simp [systemWithMaxLogDegree, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, Admissible.circuitLookupsPlainOk, nat_log2_16_av, hcap4]

private theorem nonvacuousOuterSystem_constraintsPlainOk (fri : FriParams) (m : ℕ) :
    Admissible.constraintsPlainOk (nonvacuousOuterSystem fri m) = true := by
  unfold Admissible.constraintsPlainOk
  simp [nonvacuousOuterSystem, nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit,
    Admissible.circuitZerosPlainOk, Admissible.plainPrefixLen]
  unfold Admissible.plainPrefixLen.go
  simp [Admissible.nodeIsPlain]
  unfold Admissible.plainPrefixLen.go
  simp

private theorem foldr_max_le_of_forall_av {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => exact Nat.zero_le M
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem nonvacuousOuterSystem_itemBound (fri : FriParams) (m cap : ℕ) :
    itemBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap)
      outerBounds.toBounds = 4 := by
  simp [itemBound, systemWithMaxLogDegree, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, outerBounds, BatchBounds.toBounds]

private theorem nonvacuousOuterSystem_lenBound (fri : FriParams) (m cap : ℕ) :
    lenBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap)
      outerBounds.toBounds = 64 := by
  simp [lenBound, systemWithMaxLogDegree, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, outerBounds, BatchBounds.toBounds]

private theorem nonvacuousOuterSystem_constraintBound (fri : FriParams) (m cap : ℕ) :
    constraintBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) 3 = 4 := by
  simp [constraintBound, systemWithMaxLogDegree, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
    KeyCircuit.toCircuit, lookupGroups]

private theorem nonvacuousOuterSystem_zetaBound_le (fri : FriParams) (m cap : ℕ) :
    zetaBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) ≤ 2 ^ (cap + 2) := by
  unfold zetaBound
  simp only [systemWithMaxLogDegree, nonvacuousOuterSystem, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, Nat.max_zero]
  refine foldr_max_le_of_forall_av fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  have hkle : k ≤ cap := by
    have := List.mem_range.mp hk
    omega
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  have hmax : ∀ d1 d2, Model.maxNodeDeg d1 d2 #[Node.const (Goldilocks.ofNat 0)] = 0 := by
    intro d1 d2
    unfold Model.maxNodeDeg Model.sweepDeg
    rw [← Array.foldl_toList]
    simp [Model.nodeDeg]
  simp [Circuit.zetaDegree, nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit,
    Circuit.quotientDegree, hmax, hnp1]
  have hpow : 2 ^ k ≤ 2 ^ cap := Nat.pow_le_pow_right (by omega) hkle
  have : 2 ^ (cap + 2) = 4 * 2 ^ cap := by ring
  omega

private theorem nonvacuousOuterSystem_zetaBoundZkMasked_le (fri : FriParams) (m cap : ℕ) :
    zetaBoundZkMasked (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) ≤ 2 ^ (cap + 3) := by
  unfold zetaBoundZkMasked System.hidingView
  simp only [systemWithMaxLogDegree, nonvacuousOuterSystem, Array.toList_map, List.map_cons,
    List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
  refine foldr_max_le_of_forall_av fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  have hkle : k ≤ cap := by
    have := List.mem_range.mp hk
    omega
  have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
  have hnp2 : (2 : ℕ).nextPowerOfTwo = 2 := Nat.nextPowerOfTwo_eq_self ⟨1, rfl⟩
  have hmax : ∀ d1 d2, Model.maxNodeDeg d1 d2 #[Node.const (Goldilocks.ofNat 0)] = 0 := by
    intro d1 d2
    unfold Model.maxNodeDeg Model.sweepDeg
    rw [← Array.foldl_toList]
    simp [Model.nodeDeg]
  simp [zetaDegreeMasked, Circuit.hidingView, nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit,
    Circuit.quotientDegree, Circuit.zkQuotientDegree, Circuit.zkSlices, hmax, hnp1, hnp2]
  have hpow : 2 ^ k ≤ 2 ^ cap := Nat.pow_le_pow_right (by omega) hkle
  have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have : 2 ^ (cap + 3) = 8 * 2 ^ cap := by ring
  omega

private theorem nonvacuousOuterSystem_cosetBound (fri : FriParams) (m cap : ℕ)
    (hlb : fri.logBlowup = 4) :
    cosetBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) = 8 * 2 ^ (cap + 4) := by
  simp [cosetBound, systemWithMaxLogDegree, nonvacuousOuterSystem, hlb]

private theorem nonvacuousOuterSystem_cosetBoundZk (fri : FriParams) (m cap : ℕ)
    (hlb : fri.logBlowup = 4) :
    cosetBoundZk (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) =
      16 * 2 ^ (cap + 5) := by
  simp [cosetBoundZk, systemWithMaxLogDegree, nonvacuousOuterSystem, hlb]

private theorem nonvacuousOuterSystem_numBounds (fri : FriParams) (m cap L : ℕ)
    (hlb : fri.logBlowup = 4) (hcap24 : cap ≤ 24) (hL18 : L ≤ 18) :
    let s := systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap
    let B := outerBounds.toBounds
    64 < Goldilocks.order ∧
    4 * 2 ^ 133 * (L * (2 * itemBound s B)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * (2 * itemBound s B * lenBound s B)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * (constraintBound s 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * zetaBound s + cosetBound s) ≤ 3 * Goldilocks.order ^ 3 := by
  dsimp only
  rw [nonvacuousOuterSystem_itemBound, nonvacuousOuterSystem_lenBound,
    nonvacuousOuterSystem_constraintBound, nonvacuousOuterSystem_cosetBound fri m cap hlb]
  have hz : zetaBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) ≤ 2 ^ 26 :=
    (nonvacuousOuterSystem_zetaBound_le fri m cap).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hc : 2 ^ (cap + 4) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) (by omega)
  have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
  rw [hord]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have h1 : L * (2 * 4) ≤ 18 * 8 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (2 * 4)) ≤ 4 * 2 ^ 133 * (18 * 8) := Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * (2 * 4 * 64) ≤ 18 * 512 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (2 * 4 * 64)) ≤ 4 * 2 ^ 133 * (18 * 512) :=
      Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * (4 - 1) ≤ 18 * 3 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (4 - 1)) ≤ 4 * 2 ^ 133 * (18 * 3) :=
      Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * zetaBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) +
        8 * 2 ^ (cap + 4) ≤ 18 * 2 ^ 26 + 8 * 2 ^ 28 := by nlinarith
    have h2 : 4 * 2 ^ 133 *
        (L * zetaBound (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) +
          8 * 2 ^ (cap + 4)) ≤
        4 * 2 ^ 133 * (18 * 2 ^ 26 + 8 * 2 ^ 28) := Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)

private theorem nonvacuousOuterSystem_numBoundsZk (fri : FriParams) (m cap L : ℕ)
    (hlb : fri.logBlowup = 4) (hcap24 : cap ≤ 24) (hL18 : L ≤ 18) :
    let s := systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap
    let B := outerBounds.toBounds
    64 < Goldilocks.order ∧
    4 * 2 ^ 133 * (L * (2 * itemBound s B)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * (2 * itemBound s B * lenBound s B)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * (constraintBound s 3 - 1)) ≤ 3 * Goldilocks.order ^ 3 ∧
    4 * 2 ^ 133 * (L * zetaBoundZkMasked s + cosetBoundZk s) ≤ 3 * Goldilocks.order ^ 3 := by
  dsimp only
  rw [nonvacuousOuterSystem_itemBound, nonvacuousOuterSystem_lenBound,
    nonvacuousOuterSystem_constraintBound, nonvacuousOuterSystem_cosetBoundZk fri m cap hlb]
  have hz : zetaBoundZkMasked (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) ≤ 2 ^ 27 :=
    (nonvacuousOuterSystem_zetaBoundZkMasked_le fri m cap).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hc : 2 ^ (cap + 5) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
  have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
  rw [hord]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · have h1 : L * (2 * 4) ≤ 18 * 8 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (2 * 4)) ≤ 4 * 2 ^ 133 * (18 * 8) := Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * (2 * 4 * 64) ≤ 18 * 512 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (2 * 4 * 64)) ≤ 4 * 2 ^ 133 * (18 * 512) :=
      Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * (4 - 1) ≤ 18 * 3 := by nlinarith
    have h2 : 4 * 2 ^ 133 * (L * (4 - 1)) ≤ 4 * 2 ^ 133 * (18 * 3) :=
      Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)
  · have h1 : L * zetaBoundZkMasked (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) +
        16 * 2 ^ (cap + 5) ≤ 18 * 2 ^ 27 + 16 * 2 ^ 29 := by nlinarith
    have h2 : 4 * 2 ^ 133 *
        (L * zetaBoundZkMasked (systemWithMaxLogDegree (nonvacuousOuterSystem fri m) cap) +
          16 * 2 ^ (cap + 5)) ≤
        4 * 2 ^ 133 * (18 * 2 ^ 27 + 16 * 2 ^ 29) := Nat.mul_le_mul_left _ h1
    exact h2.trans (by norm_num)

/-- **Unconditional anti-vacuity witness (transparent `balanced`, `sys.maxLogDegree = 27`, cap `22`):**
constructs a concrete wire key `k : Key` satisfying BOTH `k.toSystem = some sys` (`maxLogDegree = 27`)
AND `OuterCompact64Shape sys P` (plus `wireOk`, `check`, `preprocessedCommit`, `fixedTraceOk`,
`rejectInactivePreprocessed = true`, and `outerCompact64Cap false sys.fri = 22`). -/
theorem nonvacuous_outerCompact64Shape_balanced_of_toSystem :
    ∃ (P : Profile) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.compact400KBBalanced ∧
      P.rejectInactivePreprocessed = true ∧
      k.wireOk = true ∧ k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 27 ∧ outerCompact64Cap false sys.fri = 22 ∧
      k.preprocessedCommit = some #[d₀] ∧ fixedTraceOk sys T = true ∧
      OuterCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile false FriParams.compact400KBBalanced,
    nonvacuousOuterKey FriParams.compact400KBBalanced,
    nonvacuousOuterSystem FriParams.compact400KBBalanced 27,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    nonvacuousOuterKey_check_aux FriParams.compact400KBBalanced rfl (by decide),
    nonvacuousOuterKey_toSystem FriParams.compact400KBBalanced,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_ok FriParams.compact400KBBalanced 27 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBounds FriParams.compact400KBBalanced 27 22 12 rfl (by omega) (by omega)
  exact OuterCompact64Shape.balanced rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.compact400KBBalanced 27 22 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBBalanced 27) rfl
    (nonvacuous_boundsLE FriParams.compact400KBBalanced 22 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (transparent `fast`, `sys.maxLogDegree = 27`, cap `24`).** -/
theorem nonvacuous_outerCompact64Shape_fast_of_toSystem :
    ∃ (P : Profile) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.compact400KBFast ∧
      P.rejectInactivePreprocessed = true ∧
      k.wireOk = true ∧ k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 27 ∧ outerCompact64Cap false sys.fri = 24 ∧
      k.preprocessedCommit = some #[d₀] ∧ fixedTraceOk sys T = true ∧
      OuterCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile false FriParams.compact400KBFast,
    nonvacuousOuterKey FriParams.compact400KBFast,
    nonvacuousOuterSystem FriParams.compact400KBFast 27,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterKey_wireOk FriParams.compact400KBFast
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    nonvacuousOuterKey_check_aux FriParams.compact400KBFast rfl (by decide),
    nonvacuousOuterKey_toSystem FriParams.compact400KBFast,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_ok FriParams.compact400KBFast 27 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBounds FriParams.compact400KBFast 27 24 9 rfl (by omega) (by omega)
  exact OuterCompact64Shape.fast rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.compact400KBFast 27 24 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBFast 27) rfl
    (nonvacuous_boundsLE FriParams.compact400KBFast 24 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (transparent `ultraZk`, `sys.maxLogDegree = 27`, cap `19`).** -/
theorem nonvacuous_outerCompact64Shape_ultraZk_of_toSystem :
    ∃ (P : Profile) (k : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.ultraCompact400KBZk ∧
      P.rejectInactivePreprocessed = true ∧
      k.wireOk = true ∧ k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 27 ∧ outerCompact64Cap false sys.fri = 19 ∧
      k.preprocessedCommit = some #[d₀] ∧ fixedTraceOk sys T = true ∧
      OuterCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile false FriParams.ultraCompact400KBZk,
    nonvacuousOuterKey FriParams.ultraCompact400KBZk,
    nonvacuousOuterSystem FriParams.ultraCompact400KBZk 27,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterKey_wireOk FriParams.ultraCompact400KBZk
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    nonvacuousOuterKey_check_aux FriParams.ultraCompact400KBZk rfl (by decide),
    nonvacuousOuterKey_toSystem FriParams.ultraCompact400KBZk,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_ok FriParams.ultraCompact400KBZk 27 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBounds FriParams.ultraCompact400KBZk 27 19 18 rfl (by omega) (by omega)
  exact OuterCompact64Shape.ultraZk rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.ultraCompact400KBZk 27 19 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.ultraCompact400KBZk 27) rfl
    (nonvacuous_boundsLE FriParams.ultraCompact400KBZk 19 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (hiding `--stark-zk` `balanced`, `sys.maxLogDegree = 26`,
cap `21`):** constructs a concrete wire key `k : ZkKey` satisfying BOTH `k.toSystem = some sys`
(`maxLogDegree = 26`) AND `OuterZkCompact64Shape sys P`. -/
theorem nonvacuous_outerZkCompact64Shape_balanced_of_toSystem :
    ∃ (P : Profile) (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.compact400KBBalanced ∧
      P.rejectInactivePreprocessed = true ∧
      k.key.wireOk = true ∧ k.randomizerWidth < 65536 ∧ k.minLogDegree < 65536 ∧
      k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 26 ∧ outerCompact64Cap true sys.fri = 21 ∧
      k.key.preprocessedCommit = some #[d₀] ∧ fixedTraceOkZk sys T = true ∧
      OuterZkCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile true FriParams.compact400KBBalanced,
    nonvacuousOuterZkKey FriParams.compact400KBBalanced,
    nonvacuousOuterSystem FriParams.compact400KBBalanced 26,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterZkKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide,
    Nat.lt_of_le_of_lt (minZkLogDegree_le_12_av (by decide) (by decide)) (by decide),
    nonvacuousOuterZkKey_check_aux FriParams.compact400KBBalanced rfl (by decide) (by decide)
      (by decide),
    nonvacuousOuterZkKey_toSystem FriParams.compact400KBBalanced,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_okZk FriParams.compact400KBBalanced 26 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBoundsZk FriParams.compact400KBBalanced 26 21 12 rfl (by omega) (by omega)
  exact OuterZkCompact64Shape.balanced rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.compact400KBBalanced 26 21 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBBalanced 26)
    (nonvacuous_boundsLE_zk FriParams.compact400KBBalanced 21 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (hiding `--stark-zk` `fast`, `sys.maxLogDegree = 26`,
cap `23`).** -/
theorem nonvacuous_outerZkCompact64Shape_fast_of_toSystem :
    ∃ (P : Profile) (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.compact400KBFast ∧
      P.rejectInactivePreprocessed = true ∧
      k.key.wireOk = true ∧ k.randomizerWidth < 65536 ∧ k.minLogDegree < 65536 ∧
      k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 26 ∧ outerCompact64Cap true sys.fri = 23 ∧
      k.key.preprocessedCommit = some #[d₀] ∧ fixedTraceOkZk sys T = true ∧
      OuterZkCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile true FriParams.compact400KBFast,
    nonvacuousOuterZkKey FriParams.compact400KBFast,
    nonvacuousOuterSystem FriParams.compact400KBFast 26,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterZkKey_wireOk FriParams.compact400KBFast
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide,
    Nat.lt_of_le_of_lt (minZkLogDegree_le_12_av (by decide) (by decide)) (by decide),
    nonvacuousOuterZkKey_check_aux FriParams.compact400KBFast rfl (by decide) (by decide)
      (by decide),
    nonvacuousOuterZkKey_toSystem FriParams.compact400KBFast,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_okZk FriParams.compact400KBFast 26 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBoundsZk FriParams.compact400KBFast 26 23 9 rfl (by omega) (by omega)
  exact OuterZkCompact64Shape.fast rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.compact400KBFast 26 23 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBFast 26)
    (nonvacuous_boundsLE_zk FriParams.compact400KBFast 23 (by decide)) hNp hB hG hC hZ

/-- **Unconditional anti-vacuity witness (hiding `--stark-zk` `ultra`, `sys.maxLogDegree = 26`,
cap `18`).** -/
theorem nonvacuous_outerZkCompact64Shape_ultra_of_toSystem :
    ∃ (P : Profile) (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
      (d₀ : Digest),
      P.fri = FriParams.ultraCompact400KBZk ∧
      P.rejectInactivePreprocessed = true ∧
      k.key.wireOk = true ∧ k.randomizerWidth < 65536 ∧ k.minLogDegree < 65536 ∧
      k.check = true ∧ k.toSystem = some sys ∧
      sys.maxLogDegree = 26 ∧ outerCompact64Cap true sys.fri = 18 ∧
      k.key.preprocessedCommit = some #[d₀] ∧ fixedTraceOkZk sys T = true ∧
      OuterZkCompact64Shape sys P := by
  refine ⟨nonvacuousOuterProfile true FriParams.ultraCompact400KBZk,
    nonvacuousOuterZkKey FriParams.ultraCompact400KBZk,
    nonvacuousOuterSystem FriParams.ultraCompact400KBZk 26,
    nonvacuousOuterFixedTrace, default, rfl, rfl,
    nonvacuousOuterZkKey_wireOk FriParams.ultraCompact400KBZk
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide,
    Nat.lt_of_le_of_lt (minZkLogDegree_le_12_av (by decide) (by decide)) (by decide),
    nonvacuousOuterZkKey_check_aux FriParams.ultraCompact400KBZk rfl (by decide) (by decide)
      (by decide),
    nonvacuousOuterZkKey_toSystem FriParams.ultraCompact400KBZk,
    rfl, by decide, rfl,
    nonvacuousOuterFixedTrace_okZk FriParams.ultraCompact400KBZk 26 rfl, ?_⟩
  obtain ⟨hNp, hB, hG, hC, hZ⟩ :=
    nonvacuousOuterSystem_numBoundsZk FriParams.ultraCompact400KBZk 26 18 18 rfl (by omega) (by omega)
  exact OuterZkCompact64Shape.ultra rfl (by decide) (by decide)
    (nonvacuousOuterSystem_admissible FriParams.ultraCompact400KBZk 26 18 (by decide))
    (nonvacuousOuterSystem_constraintsPlainOk FriParams.ultraCompact400KBZk 26)
    (nonvacuous_boundsLE_zk FriParams.ultraCompact400KBZk 18 (by decide)) hNp hB hG hC hZ

/-- **Runtime-cap negative control (transparent):** `verifyCompactSingleSpongeAcceptsWithCap`
rejects fail-closed any proof whose decoded `logDegrees` contains an entry `> cap`. -/
theorem verifyCompactSingleSpongeAcceptsWithCap_rejects_over_cap {fslots slots width : ℕ}
    {cap : ℕ} {P : Profile} {s₀ : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {vkBytes claimsBytes compactBytes : ByteArray} {k : Key} {p : Wire.ShardProof} {d : ℕ}
    (hdec : decodeKey vkBytes = some k)
    (hp : decodeCompactV6 k.compactShape compactBytes = some p)
    (hd : d ∈ p.logDegrees) (hgt : cap < d) :
    verifyCompactSingleSpongeAcceptsWithCap cap P s₀ f vkBytes claimsBytes compactBytes = false := by
  unfold verifyCompactSingleSpongeAcceptsWithCap
  rw [hdec]
  dsimp only
  rw [hp]
  dsimp only
  have hfalse : p.logDegrees.all (fun x => decide (x ≤ cap)) = false := by
    cases hall : p.logDegrees.all (fun x => decide (x ≤ cap)) with
    | false => rfl
    | true =>
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hd
      have hle := of_decide_eq_true (Array.all_eq_true.mp hall i hi)
      omega
  simp [hfalse]

/-- **Runtime-cap negative control (hiding `--stark-zk`):** `verifyCompactZkSpongeAcceptsWithCap`
rejects fail-closed any proof whose decoded `logDegrees` contains an entry `> cap`. -/
theorem verifyCompactZkSpongeAcceptsWithCap_rejects_over_cap {fslots slots width : ℕ}
    {cap : ℕ} {P : Profile} {s₀ : Digest}
    {f : ∀ q, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width q}
    {vkBytes claimsBytes compactBytes : ByteArray} {k : ZkKey} {p : ZkShardProof} {d : ℕ}
    (hdec : decodeZkKey vkBytes = some k)
    (hp : decodeCompactV6Zk k.compactShape compactBytes = some p)
    (hd : d ∈ p.logDegrees) (hgt : cap < d) :
    verifyCompactZkSpongeAcceptsWithCap cap P s₀ f vkBytes claimsBytes compactBytes = false := by
  unfold verifyCompactZkSpongeAcceptsWithCap
  rw [hdec]
  dsimp only
  rw [hp]
  dsimp only
  have hfalse : p.logDegrees.all (fun x => decide (x ≤ cap)) = false := by
    cases hall : p.logDegrees.all (fun x => decide (x ≤ cap)) with
    | false => rfl
    | true =>
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hd
      have hle := of_decide_eq_true (Array.all_eq_true.mp hall i hi)
      omega
  simp [hfalse]

/-- **All-6-constructor `Nonempty ShippedQromHop64` lift from `ShippedQromHop61_5` (Finding 18B):**
any valid `61.5b` shipped outer hop (pinned intermediate Option C / Option B strict, transparent
terminal Option C / Option B strict, or hiding terminal Option C / Option B strict) whose system
satisfies its `64.0b` shape predicate directly inhabits `ShippedQromHop64`. -/
theorem nonempty_shippedQromHop64_of_61_5 (h : ShippedQromHop61_5)
    (hshape :
      match h with
      | .transparentSingle _ _ _ P _ _ _ _ sys ..
      | .transparentMixedStrict _ _ _ P _ _ _ _ _ sys .. => OuterCompact64Shape sys P
      | .zkSingle _ _ _ P _ _ _ sys ..
      | .zkMixedStrict _ _ _ P _ _ _ _ sys .. => OuterZkCompact64Shape sys P
      | .pinnedSingle _ _ _ P _ _ _ _ sys .. => Ep1V6Tiling2SingleShape sys P.bounds
      | .pinnedMixedStrict _ _ _ P _ _ _ _ _ sys .. => Ep1V6Tiling2MixedShape sys P.bounds) :
    Nonempty ShippedQromHop64 := by
  cases h with
  | transparentSingle op prep hm P pre _ vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨k', sys', hdec', hks', hw, hck, hT, hroot, -⟩ := keyChecksOneShardImported_spec hchk
    rw [hdec] at hdec'; cases hdec'
    rw [hks] at hks'; cases hks'
    exact ⟨ShippedQromHop64.transparentSingle op prep hm P k sys T
      (FixedKeygen.fixedRoot sys T) hw hck hks hroot hT hshape LO hsrc sel hfind hres hret⟩
  | transparentMixedStrict op prep hm P hrej pre _ vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨k', sys', hdec', hks', hw, hck, hT, hroot, -⟩ := keyChecksOneShardImported_spec hchk
    rw [hdec] at hdec'; cases hdec'
    rw [hks] at hks'; cases hks'
    exact ⟨ShippedQromHop64.transparentMixedStrict op prep hm P hrej k sys T
      (FixedKeygen.fixedRoot sys T) hw hck hks hroot hT hshape LO hsrc sel hfind hres hret⟩
  | zkSingle op prep hm P pre vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨k', sys', H⟩ := CertiFri.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
    have hd' := H.hdec; rw [hdec] at hd'; cases hd'
    have hs' := H.hks; rw [hks] at hs'; cases hs'
    exact ⟨ShippedQromHop64.zkSingle op prep hm P k sys T
      (CertiFri.P3.KeygenZk.fixedRootZk sys T) H.hw H.hrw H.hml H.hck hks H.hroot H.hT hshape
      LO hsrc sel hfind hres hret⟩
  | zkMixedStrict op prep hm P hrej pre vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨k', sys', H⟩ := CertiFri.P3.ZkKeyChecksSound.zkKeyChecksSingleImported_sound hchk
    have hd' := H.hdec; rw [hdec] at hd'; cases hd'
    have hs' := H.hks; rw [hks] at hs'; cases hs'
    exact ⟨ShippedQromHop64.zkMixedStrict op prep hm P hrej k sys T
      (CertiFri.P3.KeygenZk.fixedRootZk sys T) H.hw H.hrw H.hml H.hck hks H.hroot H.hT hshape
      LO hsrc sel hfind hres hret⟩
  | pinnedSingle op prep hm P pre _ vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨hw, hck, hT, hroot, -, -, -, -, -, hplain, -⟩ :=
      pinnedImported_parts_of_keyChecks hdec hks hchk
    exact ⟨ShippedQromHop64.pinnedSingle op prep hm P k sys T
      (FixedKeygen.fixedRoot sys T) hw hck hks hroot hT hplain hshape LO hsrc sel hfind hres hret⟩
  | pinnedMixedStrict op prep hm P hrej pre _ vkBytes k sys T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨hw, hck, hT, hroot, -, -, -, -, -, hplain, -⟩ :=
      pinnedImported_parts_of_keyChecks hdec hks hchk
    exact ⟨ShippedQromHop64.pinnedMixedStrict op prep hm P hrej k sys T
      (FixedKeygen.fixedRoot sys T) hw hck hks hroot hT hplain hshape LO hsrc sel hfind hres hret⟩

private theorem nonvacuousPinnedSystem_ep1V6Tiling2SingleShape (c : Option Digest) :
    Ep1V6Tiling2SingleShape (nonvacuousPinnedSystem FriParams.compact400KBBalanced c)
      (nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8).bounds := by
  have hz := nonvacuousPinnedSystem_zetaBound_le FriParams.compact400KBBalanced rfl c
  exact {
    hfri := rfl
    hadm := nonvacuousPinnedSystem_admissible FriParams.compact400KBBalanced rfl c
    hmainOk := nonvacuousPinnedSystem_mainWidthOk FriParams.compact400KBBalanced c
    hpreH := fun ci => by
      rcases ci with _ | ci
      · simp [nonvacuousPinnedSystem, nonvacuousCompactKeyCircuit, KeyCircuit.toCircuit, nat_log2_16_av]
      · simp [nonvacuousPinnedSystem, Array.getD]; decide
    hcircs := by simp [nonvacuousPinnedSystem]
    hmaxWidth := by
      have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
      simp [maxWidthBound, nonvacuousPinnedSystem, nonvacuousCompactKeyCircuit,
        KeyCircuit.toCircuit, KeyCircuit.stage2Width, KeyCircuit.lookupGroups,
        Circuit.quotientDegree, hnp1]
    hconstraint := by
      simp [constraintBound, nonvacuousPinnedSystem, nonvacuousCompactKeyCircuit,
        KeyCircuit.toCircuit, lookupGroups]
    hzeta := by
      have hz' : zetaBound (nonvacuousPinnedSystem FriParams.compact400KBBalanced c) ≤ 2 ^ 30 := hz
      exact hz'.trans (by norm_num)
    hcoset := by
      simp [cosetBound, nonvacuousPinnedSystem, FriParams.compact400KBBalanced]
    hrows := by
      simp [nonvacuousPinnedOuterProfile, outerBounds, BatchBounds.toBounds]
    hrowItem := by
      simp [rowItemBound, nonvacuousPinnedOuterProfile, outerBounds, BatchBounds.toBounds]
    hlen := by
      simp [lenBound, nonvacuousPinnedSystem, nonvacuousPinnedOuterProfile,
        outerBounds, BatchBounds.toBounds, nonvacuousCompactKeyCircuit, KeyCircuit.toCircuit]
    hNp := by
      simp [CertiFri.Stark.Admissible.boundsMax, nonvacuousPinnedSystem,
        nonvacuousPinnedOuterProfile, outerBounds, FriParams.compact400KBBalanced]
      decide
  }

private theorem nonvacuousPinnedSystem_ep1V6Tiling2MixedShape (c : Option Digest) :
    Ep1V6Tiling2MixedShape (nonvacuousPinnedSystem FriParams.compact400KBBalanced c)
      (nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8).bounds := by
  have h := nonvacuousPinnedSystem_ep1V6Tiling2SingleShape c
  exact {
    hfri := h.hfri
    hadm := h.hadm
    hmainOk := h.hmainOk
    hpreH := h.hpreH
    hcircs := h.hcircs.trans (by norm_num)
    hmaxWidth := h.hmaxWidth
    hconstraint := h.hconstraint
    hzeta := h.hzeta
    hcoset := h.hcoset.trans (by norm_num)
    hrows := h.hrows
    hrowItem := h.hrowItem
    hlen := h.hlen
    hNp := h.hNp
  }

private theorem keyChecksOneShardImported_of_parts
    (P : Profile) (pre : Preset) (kb : ByteArray) (k : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (d : Digest)
    (hdec : decodeKey kb = some k)
    (hsys : k.toSystem = some sys)
    (hwire : k.wireOk = true)
    (hchk : k.check = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hroot : k.preprocessedCommit = some #[d])
    (hfr : FixedKeygen.fixedRoot sys T = d)
    (hfri : pre.friOk P = true)
    (hsh : P.bounds.shards = 1)
    (hadm : sys.admissible = true)
    (hnum : Admissible.numericOk Goldilocks.order 3 pre.listBound P.bounds sys = true)
    (hplain : Admissible.constraintsPlainOk sys = true)
    (hzk : P.zk = false)
    (hpin : P.stage1Pinning = false)
    (hfriEq : sys.fri = P.fri) :
    P.keyChecksOneShardImported pre kb T false true = true := by
  unfold Profile.keyChecksOneShardImported
  rw [hdec]; dsimp only
  rw [hsys]; dsimp only
  have hos : KeyChecks.oneShardSysOk P pre sys false true = true := by
    unfold KeyChecks.oneShardSysOk
    simp [hfri, hsh, hadm, hnum, hplain]
  have hgt : KeyChecks.oneShardGateOk P sys = true := by
    unfold KeyChecks.oneShardGateOk
    simp [hzk, hpin, hfriEq]
  simp only [hwire, hchk, hT, hfr, hroot, hos, hgt, decide_true, Bool.and_self]

private theorem nonvacuousOuterKeyWith_keyChecksOneShard_balanced
    (d1 : Digest)
    (hd1 : FixedKeygen.fixedRoot (nonvacuousOuterSystem FriParams.compact400KBBalanced 27)
      nonvacuousOuterFixedTrace = d1) :
    let k1 : Key :=
      { nonvacuousOuterKey FriParams.compact400KBBalanced with
        preprocessedCommit := some #[d1] }
    let sys1 : System Goldilocks Digest :=
      { nonvacuousOuterSystem FriParams.compact400KBBalanced 27 with preprocessedCommit := some d1 }
    let kb1 := encodeKey k1
    let P1 := nonvacuousOuterProfile false FriParams.compact400KBBalanced
    decodeKey kb1 = some k1 ∧
    k1.toSystem = some sys1 ∧
    k1.toPinnedSystem = none ∧
    P1.keyChecksOneShardImported .balanced kb1 nonvacuousOuterFixedTrace false true = true := by
  intro k1 sys1 kb1 P1
  have hwire1 : k1.wireOk = true := by
    have hEq : ∀ (k : Key) (d : Digest),
        ({ k with preprocessedCommit := some #[d] } : Key).wireOk =
          ({ k with preprocessedCommit := some #[default] } : Key).wireOk := fun _ _ => by
      unfold Key.wireOk; rfl
    rw [show k1.wireOk = (nonvacuousOuterKey FriParams.compact400KBBalanced).wireOk from
      hEq (nonvacuousOuterKey FriParams.compact400KBBalanced) d1]
    exact nonvacuousOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hchk1 : k1.check = true := by
    have hEq : ∀ (k : Key) (d : Digest),
        ({ k with preprocessedCommit := some #[d] } : Key).check =
          ({ k with preprocessedCommit := some #[default] } : Key).check := fun _ _ => by
      unfold Key.check Key.trailerOk; rfl
    rw [show k1.check = (nonvacuousOuterKey FriParams.compact400KBBalanced).check from
      hEq (nonvacuousOuterKey FriParams.compact400KBBalanced) d1]
    exact nonvacuousOuterKey_check_aux FriParams.compact400KBBalanced rfl (by decide)
  have hdec1 : decodeKey kb1 = some k1 :=
    CertiFri.P3.Wire.decodeKey_encodeKey k1 (CertiFri.P3.Wire.Key.wireOk_spec hwire1) hchk1
  have hsys1 : k1.toSystem = some sys1 := by
    simp [k1, sys1, Key.toSystem, Key.buildSystem, KeyParams.toFriParams, nonvacuousOuterKey,
      nonvacuousOuterKeyParams, nonvacuousOuterSystem, FriParams.compact400KBBalanced,
      CertiFri.P3.Wire.unpinnedMaxLogLdeHeight]
  have hpin1 : k1.toPinnedSystem = none := by
    simp [k1, Key.toPinnedSystem, nonvacuousOuterKey, nonvacuousOuterKeyParams]
  have hT1 : KeyChecks.fixedTraceOk sys1 nonvacuousOuterFixedTrace = true := by
    have hT1' : fixedTraceOk sys1 nonvacuousOuterFixedTrace = true := by
      simpa [sys1, fixedTraceOk, nonvacuousOuterSystem] using
        nonvacuousOuterFixedTrace_ok FriParams.compact400KBBalanced 27 rfl
    exact hT1'
  have hadm1 : sys1.admissible = true := by
    have := nonvacuousOuterSystem_admissible FriParams.compact400KBBalanced 27 27 (by decide)
    simpa [sys1, systemWithMaxLogDegree, System.admissible, Admissible.fixedOk,
      Admissible.heightOk, Admissible.lookupsPlainOk, nonvacuousOuterSystem] using this
  have hplain1 : Admissible.constraintsPlainOk sys1 = true := by
    simpa [sys1, Admissible.constraintsPlainOk, nonvacuousOuterSystem] using
      nonvacuousOuterSystem_constraintsPlainOk FriParams.compact400KBBalanced 27
  have hnum1 : Admissible.numericOk Goldilocks.order 3 8 P1.bounds sys1 = true := by
    have hz : Admissible.zetaBound sys1 ≤ 2 ^ 29 := by
      have hzb1 : ∀ (sys : System Goldilocks Digest) (c : Option Digest),
          Admissible.zetaBound { sys with preprocessedCommit := c } =
            Admissible.zetaBound sys := fun _ _ => by
        unfold Admissible.zetaBound; rfl
      have hzb2 : ∀ (sys : System Goldilocks Digest),
          Admissible.zetaBound (systemWithMaxLogDegree sys sys.maxLogDegree) =
            Admissible.zetaBound sys := fun _ => by
        unfold Admissible.zetaBound systemWithMaxLogDegree; rfl
      rw [show Admissible.zetaBound sys1 =
            Admissible.zetaBound (nonvacuousOuterSystem FriParams.compact400KBBalanced 27) from
          hzb1 _ (some d1)]
      rw [← hzb2 (nonvacuousOuterSystem FriParams.compact400KBBalanced 27)]
      exact nonvacuousOuterSystem_zetaBound_le FriParams.compact400KBBalanced 27 27
    have hitem : Admissible.itemBound sys1 P1.bounds = 4 := by
      simp [Admissible.itemBound, sys1, P1, nonvacuousOuterProfile, nonvacuousOuterSystem,
        nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit, outerBounds]
    have hlen : Admissible.lenBound sys1 P1.bounds = 64 := by
      simp [Admissible.lenBound, sys1, P1, nonvacuousOuterProfile, nonvacuousOuterSystem,
        nonvacuousOuterKeyCircuit, KeyCircuit.toCircuit, outerBounds]
    have hcon : Admissible.constraintBound sys1 3 = 4 := by
      simp [Admissible.constraintBound, sys1, nonvacuousOuterSystem, nonvacuousOuterKeyCircuit,
        KeyCircuit.toCircuit, KeyCircuit.constraintCount, KeyCircuit.lookupGroups, lookupGroups]
    have hcos : Admissible.cosetBound sys1 = 8 * 2 ^ 31 := by
      simp [Admissible.cosetBound, sys1, nonvacuousOuterSystem, FriParams.compact400KBBalanced]
    have hbmax : Admissible.boundsMax sys1 P1.bounds = 64 := by
      simp [Admissible.boundsMax, sys1, P1, nonvacuousOuterProfile, nonvacuousOuterSystem,
        outerBounds]
    have hsec : ∀ {x : ℕ}, x ≤ 2 ^ 35 →
        Admissible.securityOk Goldilocks.order 3 x = true := by
      intro x hx
      unfold Admissible.securityOk
      simp only [decide_eq_true_eq]
      have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
      rw [hord]
      exact (Nat.mul_le_mul_left _ hx).trans (by norm_num)
    unfold Admissible.numericOk
    rw [hitem, hlen, hcon, hcos, hbmax]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact hsec (by norm_num)
    · exact hsec (by omega)
    · exact hsec (by norm_num)
    · exact hsec (by norm_num)
    · simp only [decide_eq_true_eq]
      have hord : Goldilocks.order = 0xFFFFFFFF00000001 := rfl
      rw [hord]
      norm_num
  have hfrEq : ∀ (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (c : Option Digest),
      FixedKeygen.fixedRoot { sys with preprocessedCommit := c } T =
        FixedKeygen.fixedRoot sys T := fun _ _ _ => by
    unfold FixedKeygen.fixedRoot FixedKeygen.fixedRootWith FixedKeygen.fixedMats; rfl
  have hkc1 : P1.keyChecksOneShardImported .balanced kb1 nonvacuousOuterFixedTrace false true = true :=
    keyChecksOneShardImported_of_parts P1 .balanced kb1 k1 sys1 nonvacuousOuterFixedTrace d1
      hdec1 hsys1 hwire1 hchk1 hT1 rfl
      ((hfrEq (nonvacuousOuterSystem FriParams.compact400KBBalanced 27) nonvacuousOuterFixedTrace
        (some d1)).trans hd1)
      (by simp [Preset.friOk, P1, nonvacuousOuterProfile]) rfl hadm1 hnum1 hplain1 rfl rfl rfl
  exact ⟨hdec1, hsys1, hpin1, hkc1⟩

/-- **Unconditional `m = 1` (2-hop) `61.5b` non-vacuity inhabitation witness (Finding 18B):**
constructs concrete keys, profiles, systems, fixed traces, and BLAKE3 VK digests for a 2-hop
`61.5b` chain:
- Hop `0` (pinned intermediate): `stage1Pinning = true`, `toSystem = none`,
  `toPinnedSystem = some sys0`, `Pinned.keyHasUnsegmentedRom = true`, `Pinned.keyOk = false`,
  `P0.keyChecksPinnedImported .balanced kb0 T0 false true = true`;
- Hop `1` (terminal unpinned): `stage1Pinning = false`, `toSystem = some sys1`,
  `P1.keyChecksOneShardImported .balanced kb1 T1 false true = true`;
- Explicit BLAKE3 VK-hash chaining: `(_root_.Address.blake3Pure kb0).hash = vkDig 1`,
  `(vkDig 1).size = 32`. -/
theorem nonvacuous_shippedQrom61_5_2hop_pinned_to_unpinned_vkChain :
    ∃ (P0 P1 : Profile) (kb0 kb1 : ByteArray) (k0 k1 : Key)
      (sys0 sys1 : System Goldilocks Digest) (T0 T1 : FixedTrace Goldilocks)
      (vkDig : Fin 2 → ByteArray),
      decodeKey kb0 = some k0 ∧
      k0.toSystem = none ∧
      k0.toPinnedSystem = some sys0 ∧
      Pinned.keyHasUnsegmentedRom k0 = true ∧
      Pinned.keyOk k0 = false ∧
      P0.keyChecksPinnedImported .balanced kb0 T0 false true = true ∧
      decodeKey kb1 = some k1 ∧
      k1.toSystem = some sys1 ∧
      k1.toPinnedSystem = none ∧
      P1.keyChecksOneShardImported .balanced kb1 T1 false true = true ∧
      (_root_.Address.blake3Pure kb0).hash = vkDig 1 ∧
      (vkDig 1).size = 32 := by
  let kb0 := encodeKey (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced)
  let d0 := FixedKeygen.fixedRoot (nonvacuousPinnedSystem FriParams.compact400KBBalanced)
    nonvacuousCompactFixedTrace
  let d1 := FixedKeygen.fixedRoot (nonvacuousOuterSystem FriParams.compact400KBBalanced 27)
    nonvacuousOuterFixedTrace
  let k1 : Key :=
    { nonvacuousOuterKey FriParams.compact400KBBalanced with
      preprocessedCommit := some #[d1] }
  let sys1 : System Goldilocks Digest :=
    { nonvacuousOuterSystem FriParams.compact400KBBalanced 27 with preprocessedCommit := some d1 }
  let kb1 := encodeKey k1
  let P1 := nonvacuousOuterProfile false FriParams.compact400KBBalanced
  let dig1 := (_root_.Address.blake3Pure kb0).hash
  let vkDig : Fin 2 → ByteArray := ![dig1, dig1]
  have hwire0 : (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced).wireOk = true :=
    nonvacuousPinnedOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdec0 : decodeKey kb0 = some (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced) :=
    CertiFri.P3.Wire.decodeKey_encodeKey _
      (CertiFri.P3.Wire.Key.wireOk_spec hwire0)
      (nonvacuousPinnedOuterKey_check FriParams.compact400KBBalanced rfl (by decide))
  obtain ⟨hdec1, hsys1, hpin1, hkc1⟩ := nonvacuousOuterKeyWith_keyChecksOneShard_balanced d1 rfl
  refine ⟨nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8, P1,
    kb0, kb1, nonvacuousPinnedOuterKey FriParams.compact400KBBalanced, k1,
    nonvacuousPinnedSystem FriParams.compact400KBBalanced (some d0), sys1,
    nonvacuousCompactFixedTrace, nonvacuousOuterFixedTrace, vkDig,
    hdec0,
    nonvacuousPinnedOuterKey_toSystem_none FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_toPinnedSystem FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_hasUnsegmentedRom FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_not_keyOk_balanced,
    nonvacuousPinnedOuterKey_keyChecksPinnedImported_balanced,
    hdec1, hsys1, hpin1, hkc1, rfl, Ix.Cert.MultiStarkRefinement.address_blake3Pure_size kb0⟩

/-- **Unconditional `m = 1` (2-hop) `64.0b` non-vacuity inhabitation witness (Finding 18B):**
constructs concrete keys, profiles, systems, fixed traces, `64.0b` shape witnesses, and BLAKE3 VK
digests for a 2-hop `64.0b` chain:
- Hop `0` (pinned intermediate): `stage1Pinning = true`, `toSystem = none`,
  `toPinnedSystem = some sys0`, `Pinned.keyHasUnsegmentedRom = true`, `Pinned.keyOk = false`,
  `Ep1V6Tiling2SingleShape sys0 P0.bounds` AND `Ep1V6Tiling2MixedShape sys0 P0.bounds`,
  `Admissible.constraintsPlainOk sys0 = true`, `fixedTraceOk sys0 T0 = true`;
- Hop `1` (terminal unpinned): `stage1Pinning = false`, `toSystem = some sys1`,
  `OuterCompact64Shape sys1 P1`, `fixedTraceOk sys1 T1 = true`;
- Explicit BLAKE3 VK-hash chaining: `(_root_.Address.blake3Pure (encodeKey k0)).hash = vkDig 1`,
  `(vkDig 1).size = 32`. -/
theorem nonvacuous_shippedQrom64_2hop_pinned_to_unpinned_vkChain :
    ∃ (P0 P1 : Profile) (k0 k1 : Key)
      (sys0 sys1 : System Goldilocks Digest) (T0 T1 : FixedTrace Goldilocks)
      (d0 d1 : Digest) (vkDig : Fin 2 → ByteArray),
      k0.wireOk = true ∧ k0.check = true ∧
      k0.toSystem = none ∧ k0.toPinnedSystem = some sys0 ∧
      Pinned.keyHasUnsegmentedRom k0 = true ∧ Pinned.keyOk k0 = false ∧
      k0.preprocessedCommit = some #[d0] ∧ fixedTraceOk sys0 T0 = true ∧
      CertiFri.Stark.Admissible.constraintsPlainOk sys0 = true ∧
      Ep1V6Tiling2SingleShape sys0 P0.bounds ∧
      Ep1V6Tiling2MixedShape sys0 P0.bounds ∧
      k1.wireOk = true ∧ k1.check = true ∧
      k1.toSystem = some sys1 ∧ k1.toPinnedSystem = none ∧
      k1.preprocessedCommit = some #[d1] ∧ fixedTraceOk sys1 T1 = true ∧
      OuterCompact64Shape sys1 P1 ∧
      (_root_.Address.blake3Pure (encodeKey k0)).hash = vkDig 1 ∧
      (vkDig 1).size = 32 := by
  obtain ⟨P1, k1, sys1, T1, d1, -, -, hw1, hck1, hks1, -, -, hroot1, hT1, hshape1⟩ :=
    nonvacuous_outerCompact64Shape_balanced_of_toSystem
  let d0 := FixedKeygen.fixedRoot (nonvacuousPinnedSystem FriParams.compact400KBBalanced)
    nonvacuousCompactFixedTrace
  let k0 := nonvacuousPinnedOuterKey FriParams.compact400KBBalanced
  let dig1 := (_root_.Address.blake3Pure (encodeKey k0)).hash
  let vkDig : Fin 2 → ByteArray := ![dig1, dig1]
  have htoPin1 : k1.toPinnedSystem = none := by
    unfold Key.toSystem at hks1
    cases hflag : k1.params.stage1Pinning with
    | false => simp [Key.toPinnedSystem, hflag]
    | true => simp [hflag] at hks1
  refine ⟨nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8, P1,
    k0, k1,
    nonvacuousPinnedSystem FriParams.compact400KBBalanced (some d0), sys1,
    nonvacuousCompactFixedTrace, T1, d0, d1, vkDig,
    nonvacuousPinnedOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    nonvacuousPinnedOuterKey_check FriParams.compact400KBBalanced rfl (by decide),
    nonvacuousPinnedOuterKey_toSystem_none FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_toPinnedSystem FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_hasUnsegmentedRom FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_not_keyOk_balanced,
    rfl,
    nonvacuousPinnedSystem_fixedTraceOk FriParams.compact400KBBalanced rfl (some d0),
    nonvacuousPinnedSystem_constraintsPlainOk FriParams.compact400KBBalanced (some d0),
    nonvacuousPinnedSystem_ep1V6Tiling2SingleShape (some d0),
    nonvacuousPinnedSystem_ep1V6Tiling2MixedShape (some d0),
    hw1, hck1, hks1, htoPin1, hroot1, hT1, hshape1, rfl,
    Ix.Cert.MultiStarkRefinement.address_blake3Pure_size (encodeKey k0)⟩

/-- **`Nonempty` 2-hop `ShippedQromHop61_5` chain inhabitation constructor (Finding 18B):**
given any pinned intermediate `h0` (`h0.isPinned = true`) and any terminal unpinned/ZK `h1`
(`h1.isPinned = false`), constructs `hops : Fin 2 → ShippedQromHop61_5` and `vkDig : Fin 2 → ByteArray`
with `(hops 0).isPinned = true`, `(hops 1).isPinned = false`, and
`(_root_.Address.blake3Pure (hops 0).vkBytes).hash = vkDig 1`. -/
theorem nonempty_shippedQrom61_5_2hop_pinnedPrefix_terminalUnpinned
    (h0 h1 : ShippedQromHop61_5) (hPin0 : h0.isPinned = true) (hUnp1 : h1.isPinned = false)
    (vk0 : ByteArray) :
    ∃ (hops : Fin 2 → ShippedQromHop61_5) (vkDig : Fin 2 → ByteArray),
      (∀ i : Fin 1, (hops i.castSucc).isPinned = true) ∧
      (hops (Fin.last 1)).isPinned = false ∧
      (∀ i : Fin 1, (_root_.Address.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) := by
  let hops : Fin 2 → ShippedQromHop61_5 := ![h0, h1]
  let vkDig : Fin 2 → ByteArray := ![vk0, (_root_.Address.blake3Pure h0.vkBytes).hash]
  refine ⟨hops, vkDig, ?_, hUnp1, ?_⟩
  · intro i; fin_cases i; exact hPin0
  · intro i; fin_cases i; rfl

/-- **`Nonempty` 2-hop `ShippedQromHop64` chain inhabitation constructor (Finding 18B).** -/
theorem nonempty_shippedQrom64_2hop_pinnedPrefix_terminalUnpinned
    (h0 h1 : ShippedQromHop64) (hPin0 : h0.isPinned = true) (hUnp1 : h1.isPinned = false)
    (vk0 : ByteArray) :
    ∃ (hops : Fin 2 → ShippedQromHop64) (vkDig : Fin 2 → ByteArray),
      (∀ i : Fin 1, (hops i.castSucc).isPinned = true) ∧
      (hops (Fin.last 1)).isPinned = false ∧
      (∀ i : Fin 1, (_root_.Address.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) := by
  let hops : Fin 2 → ShippedQromHop64 := ![h0, h1]
  let vkDig : Fin 2 → ByteArray := ![vk0, (_root_.Address.blake3Pure h0.vkBytes).hash]
  refine ⟨hops, vkDig, ?_, hUnp1, ?_⟩
  · intro i; fin_cases i; exact hPin0
  · intro i; fin_cases i; rfl

end AntiVacuity64

/-! ## Section 6: Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences
(Every Public Headline Theorem Locked Strictly to `[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared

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

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_mixedStrict_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterCompact_mixedStrict_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterCompact_single_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_mixedStrict_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterCompact_mixedStrict_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterCompact_single_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterCompact_single_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterCompact_single_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterCompact_single_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterCompact_single_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterCompact_single_binding_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterCompact_single_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_check_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_check_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop61_5.stdQro61_5_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedQromHop61_5.stdQro61_5_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ShippedQromHop64.stdQro64_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedQromHop64.stdQro64_shared

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_transparentPrefix_finalZk_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_transparentPrefix_finalZk_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_transparentPrefix_finalZk_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_transparentPrefix_finalZk_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_4hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_4hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_heterogeneous_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_heterogeneous_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_heterogeneous_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_heterogeneous_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerCompact64Shape_balanced_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerCompact64Shape_balanced_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerCompact64Shape_fast_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerCompact64Shape_fast_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerCompact64Shape_ultraZk_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerCompact64Shape_ultraZk_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerZkCompact64Shape_balanced_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerZkCompact64Shape_balanced_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerZkCompact64Shape_fast_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerZkCompact64Shape_fast_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_outerZkCompact64Shape_ultra_of_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_outerZkCompact64Shape_ultra_of_toSystem

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.verifyCompactSingleSpongeAcceptsWithCap_rejects_over_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactSingleSpongeAcceptsWithCap_rejects_over_cap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.verifyCompactZkSpongeAcceptsWithCap_rejects_over_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyCompactZkSpongeAcceptsWithCap_rejects_over_cap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonempty_shippedQromHop64_of_61_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_shippedQromHop64_of_61_5

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.shippedOuterPinned_single_to_compressWrapMirrorLenient_of_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedOuterPinned_single_to_compressWrapMirrorLenient_of_qrom

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.shippedOuterPinned_mixedStrict_to_compressWrapMirrorLenient_of_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedOuterPinned_mixedStrict_to_compressWrapMirrorLenient_of_qrom

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_shippedQrom61_5_2hop_pinned_to_unpinned_vkChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_shippedQrom61_5_2hop_pinned_to_unpinned_vkChain

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_shippedQrom64_2hop_pinned_to_unpinned_vkChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_shippedQrom64_2hop_pinned_to_unpinned_vkChain

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonempty_shippedQrom61_5_2hop_pinnedPrefix_terminalUnpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_shippedQrom61_5_2hop_pinnedPrefix_terminalUnpinned

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonempty_shippedQrom64_2hop_pinnedPrefix_terminalUnpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_shippedQrom64_2hop_pinnedPrefix_terminalUnpinned

end Refine.EndToEnd.CompiledIxVMShippedOuterQrom
