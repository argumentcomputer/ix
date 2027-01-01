import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E.Core
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import Ix.Cert.ProgramBridge.OuterTiling2Sound

/-!
# Constructive, Bridge-Free `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`) 3-Stage E2E
(`Refine.EndToEnd.CompiledIxVMOuterE2E.ConstructiveNarrow`)

Parallel sibling depending only on `Core`:
- **Section 5C:** Composes claimed/observed `OuterTiling2{Single,Mixed}SourceObsHolds` directly
  with `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient`
  (`OuterTiling2NarrowMirrorLenientHolds`), including 1-shard pinned multi-arity intermediate
  outer-hop soundness helpers and transparent + pinned-VK `--stark-zk` Option C (`SingleCircuit`)
  and Option B (`MixedCompact`, strict) constructive bridge-free 3-stage E2E headlines.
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
open Internal

universe u

/-! ## Section 5C: Constructive, Bridge-Free `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`) E2E

Composes observed/claimed `LeanTiling2V1` soundness (`OuterTiling2{Single,Mixed}SourceObsHolds`,
`tiling2RetainedOkB`, `fieldArgsBoundedOn_of_tiling2RetainedOkB`,
`outerVerify{,_zk}_tiling2{Single,Mixed}_obs_sound_*`) with the complete refinement of
`MultiStark.StarkShrinkNarrow.recursionProgram` (`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient`),
eliminating the `OuterTiling2{Single,Mixed}MirrorBridge` hypothesis structure completely across
transparent and pinned-VK hiding (`--stark-zk`) Option C (`SingleCircuit`) and Option B
(`MixedCompact`, strict unguarded) 3-stage compiled-IxVM outer E2E headlines. -/

section ConstructiveNarrowTiling2E2E

open Ix.Cert.Aggr
open Ix.DynamicLink
open _root_.Aggr

/-- **Constructive narrow-sharded outer mirror statement (`OuterTiling2NarrowMirrorLenientHolds`):**
For every pair of digests `a, b : Digest8` and every `Tiling2RootSpec` of `base` targeting
`MultiStark::verify_multi_stark_proof` on `[digestValue a, digestValue b]` whose narrow-sharded
claim rows (`requestClaimRows base.S base.idOf R.root`) equal `batchClaimsFp pre`, the full
lenient pure mirror `Refine.Outer.RecursionEntryMirrorLenient a b` holds constructively. -/
def OuterTiling2NarrowMirrorLenientHolds (base : Tiling2ExportBase)
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ (a b : Digest8) (R : Tiling2RootSpec base),
    R.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry →
    R.args = [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] →
    batchClaimsFp pre = requestClaimRows base.S base.idOf R.root →
    RecursionEntryMirrorLenient a b

/-- **Fuel-parameterized constructive `LeanTiling2V1` narrow-shrinker outer mirror statement:**
every narrow recursion root `(a, b)` carried by `pre` satisfies `RecursionEntryMirrorF fuel a b`
at the concrete accepting execution's sampler fuel `fuel`. -/
def OuterTiling2NarrowMirrorLenientFHolds (fuel : Nat) (base : Tiling2ExportBase)
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ (a b : Digest8) (R : Tiling2RootSpec base),
    R.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry →
    R.args = [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] →
    batchClaimsFp pre = requestClaimRows base.S base.idOf R.root →
    RecursionEntryMirrorF fuel a b

theorem outerTiling2NarrowMirrorLenientFHolds_to_lenient {fuel : Nat}
    {base : Tiling2ExportBase} {pre : BatchPreamble Goldilocks Digest}
    (h : OuterTiling2NarrowMirrorLenientFHolds fuel base pre) :
    OuterTiling2NarrowMirrorLenientHolds base pre :=
  fun a b R hRn hRa hc => recursionEntryMirrorF_to_lenient (h a b R hRn hRa hc)

/-- **Constructive bridge-free Option C (`SingleCircuit`) mirror lemma:**
discharges `OuterTiling2NarrowMirrorLenientHolds LO.base pre` directly from
`OuterTiling2SingleSourceObsHolds LO pre` and
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — ZERO `MirrorBridge` structure! -/
theorem outerTiling2SingleSourceObsHolds_to_narrow_lenient
    (prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hm : Refine.Outer.NarrowRec.Matches prep)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sys T)
    (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel)
    (hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hret : tiling2RetainedOkB retainedNamesRec LO.base = true)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2SingleSourceObsHolds LO pre) :
    OuterTiling2NarrowMirrorLenientHolds LO.base pre := by
  intro a b R hRname hRargs hclaims
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    starkShrinkNarrow_recursion_obsFn_of_single prep LO hsrc hholds hfind R
      (hRname.trans hres.symm) hclaims
  rw [hRargs] at hobs
  exact Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient hm
    (fun entry hf => by rw [hfind] at hf; cases hf; exact hres)
    hobs (fieldArgsBoundedOn_of_tiling2RetainedOkB hret hfb)

/-- **Constructive bridge-free Option B (`MixedCompact`) mirror lemma:**
discharges `OuterTiling2NarrowMirrorLenientHolds LO.base pre` directly from
`OuterTiling2MixedSourceObsHolds LO pre` and
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — ZERO `MirrorBridge` structure! -/
theorem outerTiling2MixedSourceObsHolds_to_narrow_lenient
    (prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hm : Refine.Outer.NarrowRec.Matches prep)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sys T)
    (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel)
    (hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hret : tiling2RetainedOkB retainedNamesRec LO.base = true)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2MixedSourceObsHolds LO pre) :
    OuterTiling2NarrowMirrorLenientHolds LO.base pre := by
  intro a b R hRname hRargs hclaims
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    starkShrinkNarrow_recursion_obsFn_of_mixed prep LO hsrc hholds hfind R
      (hRname.trans hres.symm) hclaims
  rw [hRargs] at hobs
  exact Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient hm
    (fun entry hf => by rw [hfind] at hf; cases hf; exact hres)
    hobs (fieldArgsBoundedOn_of_tiling2RetainedOkB hret hfb)

/-- **Deterministic composition from `OuterTiling2NarrowMirrorLenientFHolds fuel` at concrete
accepting-run fuel `fuel` (non-vacuous accepting-run fuel bound `hfuel : isOuterHop = false → fuel ≤ 64`)**
to either `NarrowHopVerifierAccepted isOuterHop kb cb₀ pb` (`Pinned.verifyBatchBytesPinnedWeak` for
inner binary segmented-ROM `isOuterHop = false`, or 1-shard pinned multi-arity
`PinnedMultiArityOuterAccepted` for intermediate `LeanTiling2V1` hops `isOuterHop = true` —
avoiding Findings 18B & 18C!) or a target-scoped 256-bit BLAKE3 collision against `cb₀` — completely
bridge-free! -/
theorem outerTiling2NarrowMirrorLenient_to_pinnedWeak_of_fuel64
    {fuel : Nat} {base : Tiling2ExportBase} {pre : BatchPreamble Goldilocks Digest}
    (hMirror : OuterTiling2NarrowMirrorLenientFHolds fuel base pre)
    {a b : Digest8} (R : Tiling2RootSpec base)
    (hRname : R.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hRargs : R.args = [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b])
    (hclaims : batchClaimsFp pre = requestClaimRows base.S base.idOf R.root)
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
  rcases knownClaims_of_lenientF (hMirror a b R hRname hRargs hclaims) cb₀ hcb₀ hb₀ with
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

/-! ### 1-Shard Pinned Multi-Arity Intermediate Outer-Hop Soundness Helpers (Finding 19 / 18B+18C) -/

/-- **Unified per-query transcript load for heterogeneous narrow outer hops (`narrowOuterHopLoad`):**
pointwise maximum of `.v6Single` load (unpinned terminal hops) and `.v6Batch` load (1-shard pinned
multi-arity intermediate hops), capped at `2` per query. -/
def narrowOuterHopLoad (x : DomainSep.KeyedInput) : ℕ :=
  max (transcriptLoad .v6Single 2 x) (transcriptLoad .v6Batch 2 x)

theorem narrowOuterHopLoad_le (x : DomainSep.KeyedInput) : narrowOuterHopLoad x ≤ 2 :=
  max_le (transcriptLoad_le .v6Single 2 x) (transcriptLoad_le .v6Batch 2 x)

theorem transcriptLoad_v6Single_le_narrowOuterHopLoad (x : DomainSep.KeyedInput) :
    transcriptLoad .v6Single 2 x ≤ narrowOuterHopLoad x := le_max_left _ _

theorem transcriptLoad_v6Batch_le_narrowOuterHopLoad (x : DomainSep.KeyedInput) :
    transcriptLoad .v6Batch 2 x ≤ narrowOuterHopLoad x := le_max_right _ _

/-- **1-shard pinned multi-arity intermediate-hop profile** (`stage1Pinning = true`, `zk = false`,
`shards = 1`, `messages = 0`, `claims = 4`, `len = 64`), admitting ONLY the two CertiFRI-proved
pinned multi-arity presets (`"balanced"` = `Preset.balanced` at `L = 8` and `"compact"` =
`Preset.ultraZk` at `L = 10`, `Preset.pinned = true`; explicitly rejecting `"fast"`). -/
def narrowPinnedIntermediateProfile (balance rejectInactive : Bool) (rows lookupRows : Nat)
    (profile : String) : Option Profile :=
  match profile with
  | "balanced" => some {
      fri := FriParams.compact400KBBalanced
      bounds := { outerBounds with rows := rows, lookupRows := lookupRows }
      listSize := Preset.balanced.listBound
      zk := false
      stage1Pinning := true
      statementChecks := balance
      rejectInactivePreprocessed := rejectInactive }
  | "compact" => some {
      fri := FriParams.ultraCompact400KBZk
      bounds := { outerBounds with rows := rows, lookupRows := lookupRows }
      listSize := Preset.ultraZk.listBound
      zk := false
      stage1Pinning := true
      statementChecks := balance
      rejectInactivePreprocessed := rejectInactive }
  | _ => none

/-- CertiFRI preset corresponding to `narrowPinnedIntermediateProfile` (ONLY `Preset.pinned = true`
multi-arity presets `.balanced` and `.ultraZk`). -/
def narrowPinnedIntermediatePreset : String → Option Preset
  | "balanced" => some .balanced
  | "compact" => some .ultraZk
  | _ => none

/-- Constructive `ThreeStageOuterSpec` for a **1-shard pinned multi-arity intermediate hop**
(`stage1Pinning = true`, `P.bounds.shards = 1`, `P.bounds.messages = 0`,
`key.toPinnedSystem = some sysO`). -/
noncomputable def narrowPinnedImportedSpec (P : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedCheckOf P kO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.pinnedBatchQueries sysO.fri.numQueries P.bounds.shards) verifyM) :
    ThreeStageOuterSpec Digest (Digest × PinnedBatch) where
  setupO := keygenRoot sysO TO
  queryBoundSetupO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  setupO_queryBound := queryBound_keygenRootComp .v6Batch sysO TO
  vkBytesO := fun dO => encodeKey (keyWith kO dO)
  attemptO := fun dO cp => (dO, pinnedBatchOf cp.2)
  verifyO := verifyM
  queryBoundVerifyO :=
    fixedRootQueries GoldilocksExt3.starkModel sysO TO +
      ByteQueries.pinnedBatchQueries sysO.fri.numQueries P.bounds.shards
  verifyO_queryBound := hvO.queryBound
  OuterAccepts := fun dO cp l =>
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyBytesPinnedOf G (encodeKey (keyWith kO dO)) cp.1 (Wire.encodeMessages #[]) cp.2 = true
  outerAccepts_dlookup := fun dO cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨G, hG, hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩
  outerAccepts_prefix_anti := fun {dO cp l₁ l₂} hpre ⟨G, hG, hacc⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩
  OuterStmt := fun _ cp =>
    BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO TO Goldilocks.toZMod
      P.bounds (pinnedBatchOf cp.2).batch.preamble

private theorem narrowPinnedAccept_facts_with_fixedActive {P : Profile} (_hma : P.multiArity = true)
    (hS1 : P.bounds.shards = 1) (hM0 : P.bounds.messages = 0)
    {k : Key} {sys : System Goldilocks Digest} {d : Digest}
    (hdec : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hsys : (keyWith k d).toPinnedSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {claimsBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k d)) claimsBytes
      (Wire.encodeMessages #[]) proofBytes = true) :
    let pb := pinnedBatchOf proofBytes
    ∃ hdr : ShardHeader Goldilocks Digest, pb.batch.preamble.headers = #[hdr] ∧
      pb.batch.preamble.messages = #[] ∧ hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs pb.batch.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs pb.batch.preamble, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) ∧
      (P.rejectInactivePreprocessed = true →
        Admissible.fixedActiveOk sys pb.batch.preamble = true) := by
  intro pb
  obtain ⟨-, -, key', sys', expected, msgs, pb', hk', hs', -, -, -, hbp, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'; cases hk'
  rw [hsys] at hs'; cases hs'
  have hpbEq : pb = pb' := by simp [pb, pinnedBatchOf, hbp]
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨⟨hpreChk, -⟩, hvb⟩ := hchk
  have hheights' : ∀ q ∈ shardPairs pb'.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
    heights_of_verifyBatchPinned (sys := sys.withFixedCommit d) hvb
  obtain ⟨hcov, hfa, -⟩ := Profile.preambleChecks_spec hpreChk
  obtain ⟨hshLe, -, hmsgLe, -⟩ := Admissible.batchCoveredOk_spec hcov
  rw [hS1] at hshLe
  rw [hM0] at hmsgLe
  have hmsgsEmpty : pb'.batch.preamble.messages = #[] := by
    rcases hm : pb'.batch.preamble.messages with ⟨ml⟩
    rw [hm] at hmsgLe
    cases ml with
    | nil => rfl
    | cons _ _ => simp at hmsgLe
  simp only [verifyBatchPinnedOf, Stark.verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hvb
  obtain ⟨⟨⟨hne0, hszb⟩, -⟩, ⟨-, hall⟩, -⟩ := hvb
  have hszEq : pb'.batch.preamble.headers.size = pb'.batch.proofs.size := beq_iff_eq.mp hszb
  have hhdr1 : ∃ hdr : ShardHeader Goldilocks Digest, pb'.batch.preamble.headers = #[hdr] := by
    rcases hh : pb'.batch.preamble.headers with ⟨hl⟩
    rw [hh] at hshLe hne0
    cases hl with
    | nil => simp at hne0
    | cons hdr tl =>
      cases tl with
      | nil => exact ⟨hdr, rfl⟩
      | cons _ _ => simp at hshLe
  obtain ⟨hdr, hhdrEq⟩ := hhdr1
  have hprf1 : ∃ prf : Wire.ShardProof, pb'.batch.proofs = #[prf] := by
    rcases hp : pb'.batch.proofs with ⟨pl⟩
    rw [hhdrEq, hp] at hszEq
    cases pl with
    | nil => simp at hszEq
    | cons prf tl =>
      cases tl with
      | nil => exact ⟨prf, rfl⟩
      | cons _ _ => simp at hszEq
  obtain ⟨prf, hprfEq⟩ := hprf1
  have hshOk := hall ((hdr, prf), 0) (by rw [hhdrEq, hprfEq]; exact List.mem_cons_self)
  simp only [Stark.shardOkPinned, Bool.and_eq_true, beq_iff_eq] at hshOk
  obtain ⟨⟨⟨⟨hshape, hactEq⟩, -⟩, hdegEq⟩, -⟩ := hshOk
  simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at hshape
  have hactSz : hdr.active.size = sys.circuits.size := by
    rw [hactEq]; exact hshape.1.1.1.1.1.1.1.1.1.1.2
  have hdegLe : ∀ q ∈ shardPairs pb'.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree := by
    intro q hq
    obtain ⟨hhdrMem, hpair⟩ := header_mem_of_mem_shardPairs hq
    rw [hhdrEq] at hhdrMem
    have hqHdr : q.2.1 = hdr := by simpa using hhdrMem
    rw [hqHdr, hactEq] at hpair
    rw [hqHdr, hdegEq]
    exact (hshape.2 _ hpair).1.1.1.1.1.1
  rw [hpbEq]
  refine ⟨hdr, hhdrEq, hmsgsEmpty, hactSz, hheights', hdegLe, fun hrej => ?_⟩
  simpa [Admissible.fixedActiveOk, Admissible.hasFixed, System.withFixedCommit] using hfa hrej

/-- **124-bit classical ROM soundness for a 1-shard pinned multi-arity Option C (`SingleCircuit`)
intermediate hop** (`stage1Pinning = true`, `pre ∈ {.balanced, .ultraZk}`, `P.bounds.shards = 1`,
`P.bounds.messages = 0`). Backed directly by CertiFRI's
`verifyBytesPinned_soundness_ep1{Balanced,UltraZk}_keyed_plain_field_base_tight`; does **NOT**
require `Pinned.keyHasUnsegmentedRom = false`. -/
theorem outerVerify_narrowPinned_tiling2Single_obs_sound_bits_124
    {P : Profile} {pre : Preset} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hS1 : P.bounds.shards = 1) (hM0 : P.bounds.messages = 0)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (LO : OuterTiling2SingleLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost narrowOuterHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
              ¬ OuterTiling2SingleSourceObsHolds LO
                (pinnedBatchOf (output out.1.2).2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N NT
  obtain ⟨k', sys', hdec', hsys', hw, hck, hT, hroot, hsysOk⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  obtain ⟨-, hfri, hadm, hpinOk, hmainOk, -, hpl⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec hsysOk
  have hplainC := hpl rfl
  have hkd : keyWith key (FixedKeygen.fixedRoot sys T) = key :=
    VerifyBytesPinnedImported.keyWith_eq_self hroot
  have hsysW := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hroot
  have hck' : (keyWith key default).check = true := by
    rw [VerifyBytesPinnedKeyed.keyWith_check key default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck'
  have hma : P.multiArity = true := by
    rcases hpre with rfl | rfl
    · exact VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced
        (by simpa [Preset.friOk] using hfri)
    · exact VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk
        (by simpa [Preset.friOk] using hfri)
  have hcore :
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key (sys.withFixedCommit default) T)
          (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1)) (output out.1.2).1
                    (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel
                    (sys.withFixedCommit default) T Goldilocks.toZMod P.bounds
                    (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
              (byteExperiment verifyM (keyedAdversary key (sys.withFixedCommit default) T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
              tightBound P.bounds.shards NT N
                (P.bounds.shards * shardQueriesPinnedSponge (sys.withFixedCommit default)
                  P.bounds.toBounds 32) Q W := by
    rcases hpre with rfl | rfl
    · exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_tight
        (sys := sys.withFixedCommit default) hw hck' (hsysW default) hT
        (by simpa [Preset.friOk] using hfri) hadm hpinOk hmainOk hplainC default
    · exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_tight
        (sys := sys.withFixedCommit default) hw hck' (hsysW default) hT
        (by simpa [Preset.friOk] using hfri) hadm hpinOk hmainOk hplainC default
  obtain ⟨verifyM, hvM, hbound⟩ := hcore
  have hCheckEq : fixedCheckOf P key (sys.withFixedCommit default) T = fixedCheckOf P key sys T := by
    funext G a; rfl
  have hvM' : ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM :=
    hCheckEq ▸ hvM
  refine ⟨verifyM, hvM', fun A adv Q W hQ hW output => ?_⟩
  have hW' : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W := fun vk =>
    (hW vk).of_le fun x => by
      rw [hS1]; exact transcriptLoad_v6Batch_le_narrowOuterHopLoad x
  have hB := hbound A adv Q W hQ hW' (fun a => ((output a).1, Wire.encodeMessages #[], (output a).2))
  have hS16 : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hqLt : sys.fri.numQueries < 2 ^ 16 := numQueries_lt_of_toPinnedSystem hw hsys
  have hN48 := two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS16 hqLt
  have hSQ := pinnedSQ_le_two_mul_16 (sys.withFixedCommit default) P.bounds NT hS16
  have h124 := tightBound_bits_124 P.bounds.shards NT N
    (P.bounds.shards * shardQueriesPinnedSponge (sys.withFixedCommit default) P.bounds.toBounds 32)
    Q W (by omega) hN48 hSQ
  have hMono :
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
          ¬ OuterTiling2SingleSourceObsHolds LO (pinnedBatchOf (output out.1.2).2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key sys T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2)) [] ≤
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
          ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel
              (sys.withFixedCommit default) T Goldilocks.toZMod P.bounds
              (pinnedBatchOf (output out.1.2).2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key (sys.withFixedCommit default) T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2)) [] := by
    have hKeyEq : keyedAdversary key (sys.withFixedCommit default) T adv =
        keyedAdversary key sys T adv := rfl
    rw [hKeyEq]
    refine prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ => ⟨⟨G, hG, hacc⟩, fun hFPB => hnot ?_⟩) _ _
    obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, -⟩ :=
      narrowPinnedAccept_facts_with_fixedActive hma hS1 hM0 (hdecK out.1.1) (hsysW out.1.1) hacc
    intro R hclaims
    obtain ⟨w, t, hW', hTab⟩ := hFPB
    obtain ⟨-, heval, hfixcol, hzeros⟩ := hTab
    obtain ⟨-, -, -, -, hbal⟩ := hW'
    exact outerTiling2Single_obsFn_of_tables LO R hhdrEq hmsgs hact hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact prob_le_of_min_le (hMono.trans hB) (by simpa [NT, N] using h124)

/-- **124-bit classical ROM soundness for a 1-shard pinned multi-arity Option B strict
(`MixedCompact`, `P.rejectInactivePreprocessed = true`) intermediate hop** (`stage1Pinning = true`,
`pre ∈ {.balanced, .ultraZk}`, `P.bounds.shards = 1`, `P.bounds.messages = 0`). -/
theorem outerVerify_narrowPinned_tiling2Mixed_obs_sound_bits_124
    {P : Profile} {pre : Preset} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hS1 : P.bounds.shards = 1) (hM0 : P.bounds.messages = 0)
    (hrej : P.rejectInactivePreprocessed = true)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (LO : OuterTiling2MixedLink sys T)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost narrowOuterHopLoad W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
              ¬ OuterTiling2MixedSourceObsHolds LO
                (pinnedBatchOf (output out.1.2).2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N NT
  obtain ⟨k', sys', hdec', hsys', hw, hck, hT, hroot, hsysOk⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  obtain ⟨-, hfri, hadm, hpinOk, hmainOk, -, hpl⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec hsysOk
  have hplainC := hpl rfl
  have hkd : keyWith key (FixedKeygen.fixedRoot sys T) = key :=
    VerifyBytesPinnedImported.keyWith_eq_self hroot
  have hsysW := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hroot
  have hck' : (keyWith key default).check = true := by
    rw [VerifyBytesPinnedKeyed.keyWith_check key default (FixedKeygen.fixedRoot sys T), hkd]
    exact hck
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck'
  have hma : P.multiArity = true := by
    rcases hpre with rfl | rfl
    · exact VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced
        (by simpa [Preset.friOk] using hfri)
    · exact VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk
        (by simpa [Preset.friOk] using hfri)
  have hcore :
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key (sys.withFixedCommit default) T)
          (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1)) (output out.1.2).1
                    (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel
                    (sys.withFixedCommit default) T Goldilocks.toZMod P.bounds
                    (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
              (byteExperiment verifyM (keyedAdversary key (sys.withFixedCommit default) T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
              tightBound P.bounds.shards NT N
                (P.bounds.shards * shardQueriesPinnedSponge (sys.withFixedCommit default)
                  P.bounds.toBounds 32) Q W := by
    rcases hpre with rfl | rfl
    · exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base_tight
        (sys := sys.withFixedCommit default) hw hck' (hsysW default) hT
        (by simpa [Preset.friOk] using hfri) hadm hpinOk hmainOk hplainC default
    · exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_tight
        (sys := sys.withFixedCommit default) hw hck' (hsysW default) hT
        (by simpa [Preset.friOk] using hfri) hadm hpinOk hmainOk hplainC default
  obtain ⟨verifyM, hvM, hbound⟩ := hcore
  have hCheckEq : fixedCheckOf P key (sys.withFixedCommit default) T = fixedCheckOf P key sys T := by
    funext G a; rfl
  have hvM' : ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM :=
    hCheckEq ▸ hvM
  refine ⟨verifyM, hvM', fun A adv Q W hQ hW output => ?_⟩
  have hW' : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W := fun vk =>
    (hW vk).of_le fun x => by
      rw [hS1]; exact transcriptLoad_v6Batch_le_narrowOuterHopLoad x
  have hB := hbound A adv Q W hQ hW' (fun a => ((output a).1, Wire.encodeMessages #[], (output a).2))
  have hS16 : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hqLt : sys.fri.numQueries < 2 ^ 16 := numQueries_lt_of_toPinnedSystem hw hsys
  have hN48 := two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS16 hqLt
  have hSQ := pinnedSQ_le_two_mul_16 (sys.withFixedCommit default) P.bounds NT hS16
  have h124 := tightBound_bits_124 P.bounds.shards NT N
    (P.bounds.shards * shardQueriesPinnedSponge (sys.withFixedCommit default) P.bounds.toBounds 32)
    Q W (by omega) hN48 hSQ
  have hMono :
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
          ¬ OuterTiling2MixedSourceObsHolds LO (pinnedBatchOf (output out.1.2).2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key sys T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2)) [] ≤
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
          ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel
              (sys.withFixedCommit default) T Goldilocks.toZMod P.bounds
              (pinnedBatchOf (output out.1.2).2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key (sys.withFixedCommit default) T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2)) [] := by
    have hKeyEq : keyedAdversary key (sys.withFixedCommit default) T adv =
        keyedAdversary key sys T adv := rfl
    rw [hKeyEq]
    refine prob_mono (fun out l ⟨⟨G, hG, hacc⟩, hnot⟩ => ⟨⟨G, hG, hacc⟩, fun hFPB => hnot ?_⟩) _ _
    obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg, hfa⟩ :=
      narrowPinnedAccept_facts_with_fixedActive hma hS1 hM0 (hdecK out.1.1) (hsysW out.1.1) hacc
    intro R hclaims
    obtain ⟨w, t, hW', hTab⟩ := hFPB
    obtain ⟨-, heval, hfixcol, hzeros⟩ := hTab
    obtain ⟨-, -, -, -, hbal⟩ := hW'
    exact outerTiling2Mixed_obsFn_of_tables LO R hhdrEq hmsgs hact (hfa hrej) hheights hdeg hclaims
      w t heval hfixcol hzeros hbal
  exact prob_le_of_min_le (hMono.trans hB) (by simpa [NT, N] using h124)


section ConstructiveNarrowTiling2Headlines

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
    DynamicLinkStatement LinkedCircuitEntry}
  {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}

include hΩ sem batchClaim

/-- **Constructive, Bridge-Free Transparent Option C (`SingleCircuit`, UNGUARDED)
`LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`) → Compiled-IxVM-in-Aggr
`VSet.{u}` 122–123-Bit 3-Stage E2E:**
ZERO `OuterTiling2SingleMirrorBridge` hypothesis! Composes
`outerVerify_tiling2Single_obs_sound_bits_124` +
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` (`OuterTiling2NarrowMirrorLenientHolds`)
+ `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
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
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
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
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Single_obs_sound_bits_124 hP hpre LO hdecO hsysO hkO hTO hRootO
  have hOuter124 := outerTransparent124Bound_mono ⟨vO, hvO, hOuterObs⟩
    (fun _ hsrc => outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO hsrc)
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV,
    threeStage_transparent124_of_compiledAggrPcd hOuter124 hvA hvV hpcd⟩

/-- **Constructive, Bridge-Free Transparent Option B (`MixedCompact`, STRICT UNGUARDED
`outerProfileStrict false`) `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`)
→ Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit 3-Stage E2E:**
ZERO `OuterTiling2MixedMirrorBridge` hypothesis! Composes
`outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124` +
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` (`OuterTiling2NarrowMirrorLenientHolds`)
+ `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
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
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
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
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124 hP hpre LO hdecO hsysO hkO
      hTO hRootO
  have hOuter124 := outerTransparent124Bound_mono ⟨vO, hvO, hOuterObs⟩
    (fun _ hsrc => outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO hsrc)
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV,
    threeStage_transparent124_of_compiledAggrPcd hOuter124 hvA hvV hpcd⟩

/-- **Constructive, Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option C (`SingleCircuit`,
UNGUARDED) `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`) →
Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit 3-Stage E2E:**
ZERO `OuterTiling2SingleMirrorBridge` hypothesis! Composes
`outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7` +
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` (`OuterTiling2NarrowMirrorLenientHolds`)
+ `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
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
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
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
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterObs⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  have hOuterMirror := outerZk1237Bound_mono ⟨vO, hvO, hOuterObs⟩
    (fun _ hsrc => outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO hsrc)
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV,
    threeStage_zk1237_of_compiledAggrPcd hOuterMirror hvA hvV hpcd⟩

/-- **Constructive, Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option B (`MixedCompact`,
STRICT UNGUARDED `outerProfileStrict true`) `LeanTiling2V1`
(`MultiStark.StarkShrinkNarrow.recursionProgram`) → Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit
3-Stage E2E:**
ZERO `OuterTiling2MixedMirrorBridge` hypothesis! Composes
`outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7` +
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` (`OuterTiling2NarrowMirrorLenientHolds`)
+ `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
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
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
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
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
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
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterObs⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  have hOuterMirror := outerZk1237Bound_mono ⟨vO, hvO, hOuterObs⟩
    (fun _ hsrc => outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO hsrc)
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV,
    threeStage_zk1237_of_compiledAggrPcd hOuterMirror hvA hvV hpcd⟩

end ConstructiveNarrowTiling2Headlines

end ConstructiveNarrowTiling2E2E


/-! ## Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerTiling2SingleSourceObsHolds_to_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2SingleSourceObsHolds_to_narrow_lenient

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerTiling2MixedSourceObsHolds_to_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2MixedSourceObsHolds_to_narrow_lenient

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerTiling2NarrowMirrorLenient_to_pinnedWeak_of_fuel64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2NarrowMirrorLenient_to_pinnedWeak_of_fuel64

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerVerify_narrowPinned_tiling2Single_obs_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_narrowPinned_tiling2Single_obs_sound_bits_124

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerVerify_narrowPinned_tiling2Mixed_obs_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_narrowPinned_tiling2Mixed_obs_sound_bits_124

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.outerTiling2NarrowMirrorLenientFHolds_to_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2NarrowMirrorLenientFHolds_to_lenient

end AxiomFences

end Refine.EndToEnd.CompiledIxVMOuterE2E
