import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.CompositionInfra
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.TransEngine
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ZkEngine

/-!
# Explicit-Witness `(m + 1)`-Hop Heterogeneous Shipped `OuterCompact` / `OuterZkCompact` QRO Composition
(`Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHop`)

Submodule 6 of `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`:
- `MultiHopShippedOuterInfra`: `ShippedQromHop61_5`, `ShippedQromHop64`, pinned/unpinned &
  transparent/ZK hop union-bound infrastructure, dominating domains, and joint keygen combinators;
- `MultiHopShippedOuterQrom`: arbitrary `(m + 1)`-hop, `compactFourHops = 4`, RC2 `maxAiurHops = 8`,
  production pinned-prefix + terminal unpinned/ZK, and explicit `CheckEnv` `no-False` in `VSet.{u}`
  Standard-QRO composition capstones.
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

universe u

/-! ## Section 5: Explicit-Witness `(m + 1)`-Hop Heterogeneous Shipped `OuterCompact` /
`OuterZkCompact` Union-Bound Standard-QRO Composition (`compactFourHops = 4`, RC2 `maxAiurHops = 8`,
and Mixed Transparent-Prefix + Final ZK Hop) -/

section MultiHopShippedOuterInfra

open Cryptix.CertiFRI.P3.ByteLinkPinned (pinnedBatchOf)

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
    Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk sys pa.batch.preamble = true)

/-- Tightened `64.0b` shared-QRO acceptance predicate for a **1-shard pinned multi-arity
intermediate outer hop** (`BatchLogDegLE 23` + `QromAcceptedPinnedOuterShared`). -/
def QromAcceptedPinnedOuterShared64 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) (s₀ : Digest) (P : Profile) (sys : System Goldilocks Digest)
    (H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width)
    (d : Digest) (pubBytes pfBytes : ByteArray) : Prop :=
  QromAcceptedPinnedOuterShared stepMax chunkMax rowMax s₀ P sys H d pubBytes pfBytes ∧
  BatchLogDegLE 23 (pinnedBatchOf pfBytes)

theorem pinnedImported_parts_of_keyChecks {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some k) (hks : k.toPinnedSystem = some sys)
    (hchk : P.keyChecksPinnedImported pre vkBytes T false true = true) :
    k.wireOk = true ∧ k.check = true ∧ fixedTraceOk sys T = true ∧
    k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
    pre.pinned = true ∧ pre.friOk P = true ∧ sys.admissible = true ∧
    Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 pre.listBound P.bounds sys = true ∧
    Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sys = true ∧
    Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true ∧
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
    (hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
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
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks) :=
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
    (hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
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
    (hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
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
    singleZkSpongeRowMax s k.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen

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
    sharedFixedRootZkH s T Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H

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
    sharedZkKeygenComp stepMax chunkMax rowMax s T Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk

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
      hfind hres hret (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1 hplain hT hacc hstmt
  | pinnedMixedStrict op prep hm P hrej pre _ vk k s T hdec hks hchk LO hsrc sel hfind hres hret =>
    obtain ⟨-, -, hT, -, -, -, hadm, -, -, hplain, -⟩ :=
      pinnedImported_parts_of_keyChecks hdec hks hchk
    exact shippedOuterPinned_mixedStrict_to_compressWrapMirrorLenient_of_qrom (pubBytes := pub) hrej op prep hm LO hsrc
      hfind hres hret (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1 hplain hT hacc hstmt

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

set_option maxHeartbeats 800000 in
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
    have hbase := outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared pre hpre hdec hks hchk s₀
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
    refine avg_measProb_iff_congr ?_ hbase
    intro H a
    simp only [ShippedQromHop61_5.acceptedShared, ShippedQromHop61_5.statementHolds,
      QromAcceptedOuterCompactShared, outerCompactPreamble]
  | transparentMixedStrict _ _ _ _ _ pre hpre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    have hbase := outerCompact_imported_fixedKeygenFieldBase_stdQro61_5_shared pre hpre hdec hks hchk s₀
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
    refine avg_measProb_iff_congr ?_ hbase
    intro H a
    simp only [ShippedQromHop61_5.acceptedShared, ShippedQromHop61_5.statementHolds,
      QromAcceptedOuterCompactShared, outerCompactPreamble]
  | zkSingle _ _ _ _ pre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    have hbase := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared pre hdec hks hchk s₀
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
    refine avg_measProb_iff_congr ?_ hbase
    intro H a
    simp only [ShippedQromHop61_5.acceptedShared, ShippedQromHop61_5.statementHolds,
      QromAcceptedOuterZkCompactShared, outerZkCompactPreamble]
  | zkMixedStrict _ _ _ _ _ pre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    have hbase := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared pre hdec hks hchk s₀
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
    refine avg_measProb_iff_congr ?_ hbase
    intro H a
    simp only [ShippedQromHop61_5.acceptedShared, ShippedQromHop61_5.statementHolds,
      QromAcceptedOuterZkCompactShared, outerZkCompactPreamble]
  | pinnedSingle _ _ _ P pre hpre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    have hbase := stdQro61_5_shared_pinned_aux P pre hpre hdec hks hchk s₀
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
    refine avg_measProb_iff_congr ?_ hbase
    intro H a
    simp only [ShippedQromHop61_5.acceptedShared, ShippedQromHop61_5.statementHolds]
  | pinnedMixedStrict _ _ _ P _ pre hpre _ _ _ _ hdec hks hchk _ _ _ _ _ _ =>
    have hbase := stdQro61_5_shared_pinned_aux P pre hpre hdec hks hchk s₀
      hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
      hfslots hslots hwidth hAdvU hψ0 hQ hNv output
    refine avg_measProb_iff_congr ?_ hbase
    intro H a
    simp only [ShippedQromHop61_5.acceptedShared, ShippedQromHop61_5.statementHolds]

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
      (hplain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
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
      (hplain : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true)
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
    singleZkSpongeRowMax s k.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen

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
    sharedFixedRootZkH s T Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk stepMax chunkMax rowMax H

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
    sharedZkKeygenComp stepMax chunkMax rowMax s T Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk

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
      hfind hres hret (Cryptix.CertiFRI.Stark.System.admissible_sound hshape.hadm).1 hplain hT hacc.1 hstmt
  | pinnedMixedStrict op prep hm P hrej _ s T _ _ _ _ _ hT hplain hshape LO hsrc sel hfind hres hret =>
    exact shippedOuterPinned_mixedStrict_to_compressWrapMirrorLenient_of_qrom (pubBytes := pub) hrej op prep hm LO hsrc
      hfind hres hret (Cryptix.CertiFRI.Stark.System.admissible_sound hshape.hadm).1 hplain hT hacc.1 hstmt

set_option maxHeartbeats 800000 in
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
  have hbase := outerCompact_shape64_fixedKeygenFieldBase_stdQro64_shared P s₀ hw hck hks hroot
    hT hshape hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
    hfslots hslots hwidth hAdvU hψ0 hQ hNv output
  refine avg_measProb_iff_congr ?_ hbase
  intro H a
  simp only [QromAcceptedOuterCompactShared64, outerCompactPreamble]

set_option maxHeartbeats 800000 in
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
    (hrowMax : singleZkSpongeRowMax s k.hidingParams 3 3 Cryptix.CertiFRI.P3.DomainSep.saltLen ≤ rowMax)
    (keygenComp : OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) D_out)
    (d0 : D_out) (projD : D_out → Digest)
    (NT_aux : ℕ) (hNT_all : keygenComp.QueryBound (fixedRootQueriesZk starkModel s T + NT_aux))
    (hkg_proj : ∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
      projD (keygenComp.run H) =
        sharedFixedRootZkH s T Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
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
  have hbase := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared P s₀ hw hrw hml hck
    hks hroot hT hshape hstepMax hchunkMax hrowMax keygenComp d0 projD NT_aux hNT_all hkg_proj
    hfslots hslots hwidth hAdvU hψ0 hQ hNv output
  refine avg_measProb_iff_congr ?_ hbase
  intro H a
  simp only [QromAcceptedOuterZkCompactShared64, outerZkCompactPreamble]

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

theorem le_multiHopShipped64StepMax_in {k : ℕ} (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop64) :
    pinnedSpongeMaxSteps BV.toBounds 32 ≤ multiHopShipped64StepMax BV hops := le_max_left _ _
theorem le_multiHopShipped64StepMax_hop {k : ℕ} (BV : BatchBounds)
    (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (hops j).stepReq ≤ multiHopShipped64StepMax BV hops :=
  (Finset.le_sup (f := fun i => (hops i).stepReq) (Finset.mem_univ j)).trans (le_max_right _ _)
theorem le_multiHopShipped64ChunkMax_in {k : ℕ} (sysV : System Goldilocks Digest)
    (BV : BatchBounds) (hops : Fin k → ShippedQromHop64) :
    pinnedSpongeChunkMax sysV BV.toBounds 3 32 ≤ multiHopShipped64ChunkMax sysV BV hops := le_max_left _ _
theorem le_multiHopShipped64ChunkMax_hop {k : ℕ} (sysV : System Goldilocks Digest)
    (BV : BatchBounds) (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (hops j).chunkReq ≤ multiHopShipped64ChunkMax sysV BV hops :=
  (Finset.le_sup (f := fun i => (hops i).chunkReq) (Finset.mem_univ j)).trans (le_max_right _ _)
theorem le_multiHopShipped64RowMax_in {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop64) :
    pinnedSpongeRowMax sysV 3 3 ≤ multiHopShipped64RowMax sysV hops := le_max_left _ _
theorem le_multiHopShipped64RowMax_hop {k : ℕ} (sysV : System Goldilocks Digest)
    (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (hops j).rowReq ≤ multiHopShipped64RowMax sysV hops :=
  (Finset.le_sup (f := fun i => (hops i).rowReq) (Finset.mem_univ j)).trans (le_max_right _ _)
theorem le_multiHopShipped64Fslots_hop {k : ℕ}
    (hops : Fin k → ShippedQromHop64) (j : Fin k) :
    (hops j).fslotsReq ≤ multiHopShipped64Fslots hops :=
  (Finset.le_sup (f := fun i => (hops i).fslotsReq) (Finset.mem_univ j)).trans (le_max_right _ _)
theorem le_multiHopShipped64Slots_hop {k : ℕ} (sysV : System Goldilocks Digest)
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

noncomputable def hopsKeygenComp64 {fslots slots width : ℕ}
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

noncomputable def innerHopsKeygenComp64 {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop64) :
    OracleComp (fun _ : SharedSpongeQuery stepMax chunkMax rowMax =>
      PinnedSpongeAns fslots slots width) (Digest × (Fin k → Digest)) :=
  (sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun dV =>
    (hopsKeygenComp64 stepMax chunkMax rowMax hops).bind fun dO =>
      .pure (dV, dO)

theorem queryBound_innerHopsKeygenComp64_in {fslots slots width : ℕ}
    (stepMax chunkMax rowMax : ℕ) {k : ℕ}
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (hops : Fin k → ShippedQromHop64) :
    (innerHopsKeygenComp64 (fslots := fslots) (slots := slots) (width := width)
      stepMax chunkMax rowMax sysV TV hops).QueryBound
      (fixedRootQueries starkModel sysV TV + ∑ j : Fin k, (hops j).rootQueries) :=
  ((queryBound_sharedPlainKeygenComp stepMax chunkMax rowMax sysV TV).bind fun _ =>
    ((queryBound_hopsKeygenComp64 stepMax chunkMax rowMax hops).bind fun _ =>
      show (OracleComp.pure _).QueryBound 0 from trivial)).mono (by omega)

theorem queryBound_innerHopsKeygenComp64_hop {fslots slots width : ℕ}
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

theorem run_innerHopsKeygenComp64 {fslots slots width : ℕ}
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
        ∃ dV : Digest16,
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
          ∃ dV : Digest16,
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
        ∃ dV : Digest16,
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
          ∃ dV : Digest16,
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
    constFoldV partialEvalTargetedV true true false profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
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
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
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
`(_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ`. -/
theorem compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom61_5_strict_withCap
    (m : ℕ) (pinnedPrefix : Fin m → ShippedQromHop61_5)
    (hPin : ∀ i : Fin m, (pinnedPrefix i).isPinned = true)
    (finalHop : ShippedQromHop61_5) (hFinalUnp : finalHop.isPinned = false)
    (vkDig : Fin (m + 1) → ByteArray)
    (hVkBind : ∀ i : Fin m, (_root_.AddressV05.blake3Pure (pinnedPrefix i).vkBytes).hash = vkDig i.succ) :
    let hops : Fin (m + 1) → ShippedQromHop61_5 := Fin.snoc pinnedPrefix finalHop
    (∀ i : Fin m, (hops i.castSucc).isPinned = true) ∧
    (hops (Fin.last m)).isPinned = false ∧
    (∀ i : Fin m, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) ∧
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
`(_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ`. -/
theorem compiled_ixvm_multihop_shippedOuter_pinnedPrefix_finalUnpinned_qrom64_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (m : ℕ) (pinnedPrefix : Fin m → ShippedQromHop64)
    (hPin : ∀ i : Fin m, (pinnedPrefix i).isPinned = true)
    (finalHop : ShippedQromHop64) (hFinalUnp : finalHop.isPinned = false)
    (vkDig : Fin (m + 1) → ByteArray)
    (hVkBind : ∀ i : Fin m, (_root_.AddressV05.blake3Pure (pinnedPrefix i).vkBytes).hash = vkDig i.succ) :
    let hops : Fin (m + 1) → ShippedQromHop64 := Fin.snoc pinnedPrefix finalHop
    (∀ i : Fin m, (hops i.castSucc).isPinned = true) ∧
    (hops (Fin.last m)).isPinned = false ∧
    (∀ i : Fin m, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) ∧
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
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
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
            ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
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


/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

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

end Refine.EndToEnd.CompiledIxVMShippedOuterQrom
