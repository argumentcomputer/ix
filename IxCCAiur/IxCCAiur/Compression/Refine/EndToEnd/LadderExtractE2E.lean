import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract
import IxCCAiur.Compression.Refine.EndToEnd.LadderSpecE2E

/-!
# What the final proof of a ladder gives alone

A multi-hop compact proof ships the proof of the last hop only, and `ix verify` checks that proof
against the last hop's key. The explicit-chain conclusions (`LadderSpecPcdConclusion`,
`LadderSpecLivePcdConclusion`) are about an adversary that outputs a proof for every hop and the
inner root. This file states and proves the conclusion for an adversary that receives the last
hop's key only and outputs the last hop's proof only, for a ladder whose intermediate hops are
arbitrary (`LadderHop`: a stated first hop, pinned tiling2 hops) and whose last hop is a terminal
unpinned hop (`ShippedNarrowHop`), which is the shape of the shipped four-hop ladder.

`CompiledIxVMOuterExtract.lean` has this conclusion for a ladder of `ShippedNarrowHop`s
(`MultiHopExtractConclusion`). Three things differ here.

* **The intermediate hops enter by their key bytes and their pins only.** The statement takes
  `midVk : Fin m → ByteArray`; nothing else of an intermediate hop is read by the definitions or
  used by the proof. `LadderExtractConclusion mids …` is the instance at
  `midVk i = (mids i).vkBytes`. In particular no hypothesis says that an intermediate key is
  unpinned (`key.toSystem = some sys`), which the fields of `ShippedNarrowHop` say and which no
  stage-1-pinned intermediate key satisfies.
* **The final specification is not bound by an existential.** It is `finalSpec hLast`, which is
  `LadderHop.spec` of the ladder hop `.narrow hLast.toCompressWrapNarrowHop`
  (`LadderSpecE2E.lean`); `finalSpec_mixedStrictTransparent` and `finalSpec_mixedStrictZk` say what
  it is for the two Option B terminal hops. The verdict function of the recursion system is the
  run of `(finalSpec hLast).verifyO` (`runVerdict`), so the system `ladderExtractRecSystem` of the
  knowledge assumption is a function of `hLast` as well.
* **The claim chain is inside the event.** `LadderExtractedFails` holds when *some* chain
  `(vkDig, cb, R)` passes the live claim check of the final proof and the extracted chain is not
  valid for it. In `MultiHopExtractConclusion` the chain is fixed before the experiment.

## What is proved and what is assumed

The last hop's soundness is used as a theorem (`finalSpec_sound`, from `LadderSpecE2E.ladderBound`:
124 bits for a transparent last hop, 123.7 bits for a hiding one). Everything below the last hop
is in the hypothesis `ChildKnowledgeAfter` on `ladderExtractRecSystem`, with the witnessed
relation `MultiHopWitnessedRel hLast pins …` of `CompiledIxVMOuterExtract.lean` unchanged: level
`k < m` says that the proof of intermediate hop `m - k`, which the circuit of the hop above it
verified, proves that hop's claimed statement; level `m` says the same of the inner aggregation
root; levels `m + 1 …` are the inner tree. The explicit-chain conclusions prove the first `m + 1`
of these in the random-oracle model for an adversary that outputs those proofs; here they are
assumed, with a loss `κ k Q` per level. `childKnowledge_finalHop_stmtDig_unique` records a
consequence of the assumption that a reader has to accept with it: the claim rows of an accepted
final proof whose statement holds determine the statement digest they carry.

## Dependencies on existing files, by name

`outer_extract_depth_core`, `multiHopExtractRecSystem`, `MultiHopExtractNode`,
`MultiHopExtractLeaf`, `MultiHopExtractHoldsWithCap`, `MultiHopExtractLeafValidFullVSet`,
`MultiHopWitnessedRel`, `FinalHopStepWitnessed`, `ShippedFinalOnlyLiveClaimHolds`,
`projectMultiHopInnerCh`, `nodeAt_projectMultiHopInnerCh_lift`, `InnerAggrKeyBound`,
`aggrWitnessedRelFor_active_of_isAggrNode`, `outerTransparent_outcome_accepts_implies_true`,
`outerZk_outcome_accepts_implies_true`, `outer_div_bits_chain`,
`multiHopExtract_childKnowledge_of_closed` and the private lemmas `multiHop_extract_raw`,
`nodeAt_append`, `vkDig_size_32`, `addr_eq_of_hash_eq`, `filterMap_map_multiHop_inner`,
`keyWith_check_of_root`, `zkKeyWith_check_of_root` (`CompiledIxVMOuterExtract.lean`; the private
ones do not mention the hops and are used through `open private`); `LadderHop.spec`,
`LadderSpecE2E.ladderBound`, `IsTransparentHopSpec`, `IsZkHopSpec` and the `spec_*` lemmas
(`LadderSpecE2E.lean`); `firstLadder` (`WideFirstHopMultiHopE2E.lean`). No existing file is edited.
-/

set_option autoImplicit false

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
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement
  (packDigest8V05 addressV05_blake3Pure_size packDigest8V05_inj certifri_blake3_eq_address_blake3Pure)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.MultiStarkAggrPcd (AggrWitnessedRelFor)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.Outer
  (RecursionEntryMirrorLenient OuterMirrorLenientHolds outerVerify_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops maxAiurHops)
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
open Refine.EndToEnd.CompiledIxVMOuterExtract
open Refine.EndToEnd.WideFirstHopMultiHopE2E
open Refine.EndToEnd.LadderSpecE2E

namespace Refine.EndToEnd.LadderExtractE2E

open private multiHop_extract_raw nodeAt_append vkDig_size_32 addr_eq_of_hash_eq
  filterMap_map_multiHop_inner keyWith_check_of_root zkKeyWith_check_of_root
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract

universe u

/-! ## The specification of the last hop -/

/-- **The specification of a terminal hop**: `LadderHop.spec` of the ladder hop
`.narrow hLast.toCompressWrapNarrowHop`. Its key generation, key bytes, attempt, verifier
computation and acceptance predicate are those of `IsTransparentHopSpec` (a transparent hop) or
`IsZkHopSpec` (a hiding hop); see `finalSpec_mixedStrictTransparent` and
`finalSpec_mixedStrictZk`. -/
noncomputable abbrev finalSpec (hLast : ShippedNarrowHop) :
    ThreeStageOuterSpec Digest hLast.toCompressWrapNarrowHop.AttO :=
  (LadderHop.narrow hLast.toCompressWrapNarrowHop).spec

/-- The verdict of a verifier computation against a total oracle: the result of running it. -/
def runVerdict {Att : Type} (verifyM : Att → OracleComp ByteAns Bool) :
    (DomainSep.KeyedInput → Digest) → Att → Bool :=
  fun G a => (verifyM a).run G

/-- The verifier computation of a narrow ladder hop makes at most the hop's verifier queries. -/
theorem narrow_spec_queryBound (c : CompressWrapNarrowHop) :
    ∀ a, ((LadderHop.narrow c).spec.verifyO a).QueryBound
      (LadderHop.narrow c).spec.queryBoundVerifyO := by
  cases c with
  | singleTransparent h => exact (spec_singleTransparent h).verifyO_computes.queryBound
  | mixedStrictTransparent h => exact (spec_mixedStrictTransparent h).verifyO_computes.queryBound
  | singleZkPinnedVk h =>
    obtain ⟨_, -, hs⟩ := spec_singleZk h
    exact hs.verifyO_computes.queryBound
  | mixedStrictZkPinnedVk h =>
    obtain ⟨_, -, hs⟩ := spec_mixedStrictZk h
    exact hs.verifyO_computes.queryBound
  | singlePinnedMultiArity h => exact (spec_singlePinned h).verifyO_computes.queryBound
  | mixedStrictPinnedMultiArity h => exact (spec_mixedStrictPinned h).verifyO_computes.queryBound

/-- The last hop's verifier computation computes its own run, within the hop's query bound. -/
theorem finalSpec_computes (hLast : ShippedNarrowHop) :
    ComputesByteVerifier (runVerdict (finalSpec hLast).verifyO)
      (finalSpec hLast).queryBoundVerifyO (finalSpec hLast).verifyO :=
  ⟨fun _ _ => rfl, narrow_spec_queryBound hLast.toCompressWrapNarrowHop⟩

/-- **The recursion system of the single-final-proof experiment** for a ladder with `m`
intermediate hops and last hop `hLast`: `multiHopExtractRecSystem` at `finalSpec hLast`. Its
verifier runs `(finalSpec hLast).verifyO` on a `.finalHop` node and rejects every other node; its
`Good` is the last hop's statement on a `.finalHop` node and `False` on every other node. -/
noncomputable def ladderExtractRecSystem (m : ℕ) (hLast : ShippedNarrowHop)
    (children : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
    (calls : Log ByteAns → MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns) :
    RecSystem ByteAns (MultiHopExtractNode m) :=
  multiHopExtractRecSystem m (finalSpec hLast) (finalSpec_computes hLast) children calls

/-- **The specification of the Option B strict transparent terminal hop**, in the fields of the
shipped hop: key generation from `h.T`, the key `h.key` with the generated root, a computation of
the compact single-proof fixed check, and acceptance by `h.Pf.verifyCompactSingleBytesOf`, where
`outerProfileStrict false h.profile = some h.Pf` (`h.hP`). -/
theorem finalSpec_mixedStrictTransparent (h : ShippedMixedStrictTransparentHop) :
    IsTransparentHopSpec (finalSpec (.mixedStrictTransparent h)) h.Pf h.key h.sys h.T
      (fun cp => OuterTiling2CompressWrapMirrorLenientHolds h.outerProg.entry h.LO.base
        (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble) :=
  spec_mixedStrictTransparent _

/-- **The specification of the Option B strict hiding terminal hop**, in the fields of the shipped
hop: acceptance by `Pf.verifyCompactZkBytesOf` at the profile
`outerProfileStrict true h.profile = some Pf`. -/
theorem finalSpec_mixedStrictZk (h : ShippedMixedStrictZkPinnedVkHop) :
    ∃ Pf, outerProfileStrict true h.profile = some Pf ∧
      IsZkHopSpec (finalSpec (.mixedStrictZkPinnedVk h)) Pf h.key h.sys h.T
        (fun cp => OuterTiling2CompressWrapMirrorLenientHolds h.outerProg.entry h.LO.base
          (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble) :=
  (spec_mixedStrictZk _ :
    ∃ Pf, _ ∧ IsZkHopSpec (finalSpec (.mixedStrictZkPinnedVk h)) Pf _ _ _ _)

/-! ## Acceptance in the experiment implies the verifier returned `true` -/

/-- For a transparent hop specification: on every outcome of its experiment, acceptance
(`OuterAccepts`: the byte-level verifier accepts under some oracle agreeing with the final log)
implies that the verifier computation returned `true`. -/
theorem transparentSpec_accepts_implies_true
    {s : ThreeStageOuterSpec Digest
      (Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest)}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {S : ByteArray × ByteArray → Prop}
    (hs : IsTransparentHopSpec s P key sys T S)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hsys : ∀ d, (keyWith key d).toSystem = some (sys.withFixedCommit d))
    {A : Type} (adv : ByteArray → OracleComp ByteAns A)
    (output : A → ByteArray × ByteArray)
    {out : (Digest × A) × Bool} {l : Log ByteAns}
    (hout : Outcome
      (byteExperiment s.verifyO
        (s.setupO.bind fun ko => (adv (s.vkBytesO ko)).bind fun a => .pure (ko, a))
        (fun p => s.attemptO p.1 (output p.2))) [] out l)
    (hAcc : s.OuterAccepts out.1.1 (output out.1.2) l) : out.2 = true := by
  obtain ⟨hset, hvk, hatt, hcomp, hacc, -⟩ := hs
  rw [hset, hvk, hatt] at hout
  exact outerTransparent_outcome_accepts_implies_true hdec hsys hcomp adv output hout
    ((hacc _ _ _).mp hAcc)

/-- For a hiding hop specification: as `transparentSpec_accepts_implies_true`. -/
theorem zkSpec_accepts_implies_true
    {s : ThreeStageOuterSpec Digest (Digest × ZkSingleAttempt)}
    {P : Profile} {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {S : ByteArray × ByteArray → Prop}
    (hs : IsZkHopSpec s P key sys T S)
    (hw : key.key.wireOk = true) (hrw : key.randomizerWidth < 65536)
    (hml : key.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith key default).check = true)
    (hsys : ∀ d, (KeygenZk.zkKeyWith key d).toSystem = some (sys.withFixedCommit d))
    {A : Type} (adv : ByteArray → OracleComp ByteAns A)
    (output : A → ByteArray × ByteArray)
    {out : (Digest × A) × Bool} {l : Log ByteAns}
    (hout : Outcome
      (byteExperiment s.verifyO
        (s.setupO.bind fun ko => (adv (s.vkBytesO ko)).bind fun a => .pure (ko, a))
        (fun p => s.attemptO p.1 (output p.2))) [] out l)
    (hAcc : s.OuterAccepts out.1.1 (output out.1.2) l) : out.2 = true := by
  obtain ⟨hset, hvk, hatt, hcomp, hacc, -⟩ := hs
  rw [hset, hvk, hatt] at hout
  exact outerZk_outcome_accepts_implies_true hw hrw hml hck hsys hcomp adv output hout
    ((hacc _ _ _).mp hAcc)

/-- For every unpinned narrow hop: acceptance in the experiment of its specification implies that
the verifier computation returned `true`. -/
theorem narrow_spec_accepts_implies_true (c : CompressWrapNarrowHop) (hp : c.isPinned = false)
    {A : Type} (adv : ByteArray → OracleComp ByteAns A)
    (output : A → ByteArray × ByteArray)
    {out : (Digest × A) × Bool} {l : Log ByteAns}
    (hout : Outcome
      (byteExperiment (LadderHop.narrow c).spec.verifyO
        ((LadderHop.narrow c).spec.setupO.bind fun ko =>
          (adv ((LadderHop.narrow c).spec.vkBytesO ko)).bind fun a => .pure (ko, a))
        (fun p => (LadderHop.narrow c).spec.attemptO p.1 (output p.2))) [] out l)
    (hAcc : (LadderHop.narrow c).spec.OuterAccepts out.1.1 (output out.1.2) l) :
    out.2 = true := by
  cases c with
  | singleTransparent h =>
    obtain ⟨P', pre', k', sys', hP', hpre', hdec', hsys', hw, hck, -, -, -⟩ :=
      outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    exact transparentSpec_accepts_implies_true (spec_singleTransparent h)
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
        (keyWith_check_of_root h.hRoot hck default))
      (VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot) adv output hout hAcc
  | mixedStrictTransparent h =>
    obtain ⟨P', pre', k', sys', hP', hpre', hdec', hsys', hw, hck, -, -, -⟩ :=
      outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    exact transparentSpec_accepts_implies_true (spec_mixedStrictTransparent h)
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
        (keyWith_check_of_root h.hRoot hck default))
      (VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot) adv output hout hAcc
  | singleZkPinnedVk h =>
    obtain ⟨Pf, -, hs⟩ := spec_singleZk h
    obtain ⟨_, _, k', _, _, hdec', _, hw, hrw, hml, hck, -, -, -, -⟩ :=
      outerZkKeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    exact zkSpec_accepts_implies_true hs hw hrw hml (zkKeyWith_check_of_root h.hRoot hck default)
      (VerifyBytesZkSingleImported.toSystem_zkKeyWith h.hsys h.hRoot) adv output hout hAcc
  | mixedStrictZkPinnedVk h =>
    obtain ⟨Pf, -, hs⟩ := spec_mixedStrictZk h
    obtain ⟨_, _, k', _, _, hdec', _, hw, hrw, hml, hck, -, -, -, -⟩ :=
      outerZkKeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    exact zkSpec_accepts_implies_true hs hw hrw hml (zkKeyWith_check_of_root h.hRoot hck default)
      (VerifyBytesZkSingleImported.toSystem_zkKeyWith h.hsys h.hRoot) adv output hout hAcc
  | singlePinnedMultiArity h => simp [CompressWrapNarrowHop.isPinned] at hp
  | mixedStrictPinnedMultiArity h => simp [CompressWrapNarrowHop.isPinned] at hp

/-! ## The last hop's soundness, as used -/

/-- **The work term of the last hop**: its key-generation queries, the adversary's `Q` queries,
its verifier queries and, for a transparent hop, the adversary's cost `WO` under
`outerHopLoad`. -/
noncomputable def finalWork (hLast : ShippedNarrowHop) (Q WO : ℕ) : ℝ :=
  (((hLast.toCompressWrapNarrowHop.setupQueries + Q) +
    hLast.toCompressWrapNarrowHop.verifyQueries +
    (if hLast.isTransparent then WO else 0) : ℕ) : ℝ)

/-- **The last hop's soundness in the single-final-proof experiment**: the probability that
`finalSpec hLast` accepts and its statement fails is at most `finalWork / 2 ^ 124` for a
transparent hop and `finalWork / 2 ^ 123.7` for a hiding one. From `LadderSpecE2E.ladderBound`. -/
theorem finalSpec_sound (hLast : ShippedNarrowHop) {A : Type}
    (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ)
    (hQ : ∀ vk, (adv vk).QueryBound Q)
    (hWO : ∀ vk, (adv vk).QueryCost outerHopLoad WO)
    (output : A → ByteArray × ByteArray) :
    prob (fun out l =>
        (finalSpec hLast).OuterAccepts out.1.1 (output out.1.2) l ∧
        ¬ (finalSpec hLast).OuterStmt out.1.1 (output out.1.2))
      (byteExperiment (finalSpec hLast).verifyO
        ((finalSpec hLast).setupO.bind fun ko =>
          (adv ((finalSpec hLast).vkBytesO ko)).bind fun a => .pure (ko, a))
        (fun p => (finalSpec hLast).attemptO p.1 (output p.2))) [] ≤
      (if hLast.isTransparent then finalWork hLast Q WO / 2 ^ 124
       else finalWork hLast Q WO / (2 : ℝ) ^ (123.7 : ℝ)) := by
  have htr : (LadderHop.narrow hLast.toCompressWrapNarrowHop).isTransparent = hLast.isTransparent :=
    hLast.toCompressWrapNarrowHop_isTransparent
  by_cases ht : hLast.isTransparent = true
  · have h := (ladderBound (.narrow hLast.toCompressWrapNarrowHop)).sound_124_of_transparent
      (htr.trans ht) A adv Q WO hQ hWO output
    simp only [finalWork, ht, ↓reduceIte]
    exact h
  · have hf : hLast.isTransparent = false := Bool.eq_false_iff.mpr ht
    have h := (ladderBound (.narrow hLast.toCompressWrapNarrowHop)).sound_123_7
      A adv Q WO hQ hWO output
    simp only [htr.trans hf, Bool.false_eq_true, ↓reduceIte] at h
    simp only [finalWork, hf, Bool.false_eq_true, ↓reduceIte]
    exact h

/-! ## The chain event -/

/-- **The pins carry the digests of the intermediate hops' key bytes**: for every intermediate hop
`i`, the BLAKE3 digest of its key bytes `midVk i` is the pinned digest `(pins i).vkDigest`. This is
all that the conclusion asks of an intermediate hop. -/
def LadderKeysBindPins {m : ℕ} (midVk : Fin m → ByteArray) (pins : Fin m → OuterHopPin) : Prop :=
  ∀ i : Fin m, (_root_.AddressV05.blake3Pure (midVk i)).hash = (pins i).vkDigest

/-- **The target-scoped BLAKE3 second-preimage event of a chain**: a second preimage of the
compress-wrap statement of some link, of the inner aggregation key `encodeKey kA`, or of the key
bytes `midVk j` of some intermediate hop. `MultiHopExtractSecondPreimage` with the intermediate
key bytes a parameter. -/
def LadderExtractSecondPreimage {m : ℕ} (midVk : Fin m → ByteArray) (kA : Key)
    (vkDig cb : Fin (m + 1) → ByteArray) : Prop :=
  (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i)) ∨
  (∃ x : ByteArray, x ≠ encodeKey kA ∧
    _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (encodeKey kA)) ∨
  (∃ (j : Fin m) (x : ByteArray), x ≠ midVk j ∧
    _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (midVk j))

/-- **The extracted chain is valid for the claim chain `(vkDig, cb)`**, at the final-hop node
`n₀` and the log `l`. `MultiHopExtractedChainValid` with the intermediate key bytes a parameter
and without the restated hypotheses:

1. the chain starts at the inner aggregation key (`vkDig 0` is the digest of `encodeKey kA`) and
   passes through the digests of the intermediate keys;
2. the pinned claim chain holds (`HopChainValid`, `chainHopStatementsChecked`,
   `tiling2ExpectedArgs`);
3. the node at path `replicate (m + 1) 0` below `n₀` is an inner node `rootInner`, and it is
   `Valid`;
4. either, for every link `i`, there are key bytes hashing to `vkDig i` (the key `midVk j` for
   `i = j + 1`, `encodeKey kA` for `i = 0`) and proof bytes that the lenient mirror verifier
   accepts for the claims `cb i`, and `rootInner` has the key `encodeKey kA`, the claims `cb 0`,
   is an aggregation node and carries an accepting `ix_aggr` execution over its extracted
   children; or `LadderExtractSecondPreimage` holds;
5. the inner statement does not fail on the extracted inner tree of depth `d`. -/
def LadderExtractedChainValid {m : ℕ} {progA : Aiur.Modules.Program Fp}
    (midVk : Fin m → ByteArray)
    (pins : Fin m → OuterHopPin)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
    (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
    (n₀ : MultiHopExtractNode m) (d : ℕ) (l : Log ByteAns) : Prop :=
  vkDig 0 = (_root_.AddressV05.blake3Pure (encodeKey kA)).hash ∧
  (∀ i : Fin m, (_root_.AddressV05.blake3Pure (midVk i)).hash = vkDig i.succ) ∧
  HopChainValid (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0))
    (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
  chainHopStatementsChecked (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
    some (vkDig (Fin.last m), Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
  tiling2ExpectedArgs true (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
    some (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))) ∧
  ∃ rootInner : ByteNode,
    nodeAt ch l n₀ (List.replicate (m + 1) 0) = some (.inner rootInner) ∧
    Valid l (.inner rootInner) ∧
    (((∀ i : Fin (m + 1),
        ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
          kb.size < 2 ^ 64 ∧
          (_root_.AddressV05.blake3Pure kb).hash = vkDig i ∧
          (∀ j : Fin m, i = j.succ → kb = midVk j) ∧
          (i = 0 → kb = encodeKey kA) ∧
          digest8OfWords sd = packDigest8V05 ⟨vkDig i⟩ ∧
          digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
          verifyMultiStarkProofPureF fuel sd cd
            (WireBridge.ofBytes kb.data.toList)
            (WireBridge.ofBytes (cb i).data.toList)
            (WireBridge.ofBytes pb.data.toList) = 1) ∧
      rootInner.1 = encodeKey kA ∧
      (_root_.AddressV05.blake3Pure rootInner.1).hash = vkDig 0 ∧
      rootInner.2.1 = cb 0 ∧
      IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner ∧
      (∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
         (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
        preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf rootInner.2.1) value heap calls ∧
        execChildren calls (projectMultiHopInnerCh ch l rootInner))) ∨
    LadderExtractSecondPreimage midVk kA vkDig cb) ∧
    ¬ InnerFails (projectMultiHopInnerCh ch) rootInner d l

/-- **The failure event of the single-final-proof experiment**, at the final-hop node
`.finalHop ko finalCp`: there is a claim chain `(vkDig, cb, R)` for which the live claim check of
the final proof holds (`ShippedFinalOnlyLiveClaimHolds`: the chain starts at the digest of
`encodeKey kA`, steps through the pins, and the final claims pass `outerClaimOkTiling2Checked`
against the pin list) and for which the extracted chain is not valid. The chain is quantified
inside the event, so it may depend on the adversary's output and on the oracle. -/
def LadderExtractedFails {m : ℕ} {progA : Aiur.Modules.Program Fp}
    (midVk : Fin m → ByteArray) (hLast : ShippedNarrowHop)
    (pins : Fin m → OuterHopPin)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
    (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
    (n₀ : MultiHopExtractNode m) (d : ℕ) (l : Log ByteAns) : Prop :=
  match n₀ with
  | .finalHop _ finalCp =>
    ∃ (vkDig cb : Fin (m + 1) → ByteArray)
      (R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
      ShippedFinalOnlyLiveClaimHolds kA hLast finalCp pins vkDig cb R ∧
      ¬ LadderExtractedChainValid midVk pins preparedA argsOf execChildren kA kV vkDig cb
          InnerFails Valid ch n₀ d l
  | .midHop _ _ => False
  | .inner _ => False

/-- **The deterministic step**: if every node within depth `(m + 1) + d` below the final-hop node
is valid, valid leaves satisfy the compiled-IxVM leaf statement, valid non-leaves are witnessed
and leaves have no children, then the failure event does not hold, for any claim chain. The proof
of `not_multiHopExtractedFails_of_valid`, with the binding of the intermediate keys taken as
`LadderKeysBindPins`. -/
theorem not_ladderExtractedFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {midVk : Fin m → ByteArray} {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {idxV : Nat}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hBind : LadderKeysBindPins midVk pins)
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {l : Log ByteAns} {ko : Digest} {finalCp : ByteArray × ByteArray} {d : ℕ}
    (hall : ∀ p n, p.length ≤ (m + 1) + d →
      nodeAt ch l (.finalHop ko finalCp) p = some n → Valid l n)
    (hleafV : ∀ l' n, Valid l' n → MultiHopExtractLeaf m kA kV n →
      MultiHopExtractLeafValidFullVSet m hΩ kA kV idxV n)
    (hwit : ∀ l' n, Valid l' n → ¬ MultiHopExtractLeaf m kA kV n →
      MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l' n))
    (hprune : ∀ l' n, MultiHopExtractLeaf m kA kV n → ch l' n = []) :
    ¬ LadderExtractedFails midVk hLast pins preparedA argsOf execChildren kA kV
        InnerFails Valid ch (.finalHop ko finalCp) d l := by
  rintro ⟨vkDig, cb, R, hLive, hNotValid⟩
  obtain ⟨hvk0Eq, hpinSz, hvkStep, hcbStep, hcbSz, hRname, hRargs, hWitClaim⟩ := hLive
  have hvk0 : (vkDig 0).size = 32 := by
    rw [hvk0Eq]
    exact addressV05_blake3Pure_size _
  have hvkSz := vkDig_size_32 hvk0 hpinSz hvkStep
  have hMidBind : ∀ i : Fin m, (_root_.AddressV05.blake3Pure (midVk i)).hash = vkDig i.succ :=
    fun i => (hBind i).trans (hvkStep i).symm
  obtain ⟨hHopValid, hClaimsEq⟩ := hWitClaim.batchClaimsFp_eq hvkStep hcbStep
  have hChk := chainHopStatementsChecked_ofFn_eq pins vkDig cb hvkStep hcbStep
  have hExp := tiling2ExpectedArgs_ofFn_eq pins vkDig cb hvk0 hpinSz hvkStep hcbStep
  obtain ⟨rootInner, hpath, hRaw⟩ :=
    multiHop_extract_raw hvkSz hcbStep hcbSz hRname hRargs hClaimsEq hall hwit
  have hallInner : ∀ p n, p.length ≤ d → nodeAt ch l (.inner rootInner) p = some n → Valid l n := by
    intro p n hp hn
    refine hall (List.replicate (m + 1) 0 ++ p) n (by simp; omega) ?_
    rw [nodeAt_append ch l _ _ _ _ hpath]
    exact hn
  have hValInner : Valid l (.inner rootInner) :=
    hallInner [] (.inner rootInner) (Nat.zero_le _) rfl
  have hNotFull : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV
      (projectMultiHopInnerCh ch) rootInner d l :=
    not_compiledIxVMVSetFullConsumerFails_of_valid hΩ
      (Valid := fun l' bn => Valid l' (.inner bn))
      (fun p n hp hn => hallInner p (.inner n) hp
        (nodeAt_projectMultiHopInnerCh_lift hallInner (hwit l) (hprune l) hp hn))
      (fun l' n hv hVm => hleafV l' (.inner n) hv hVm)
  refine hNotValid ⟨hvk0Eq, hMidBind, hHopValid, hChk, hExp,
    rootInner, hpath, hValInner, ?_, hImp _ _ _ _ hNotFull⟩
  by_cases hCol : LadderExtractSecondPreimage midVk kA vkDig cb
  · exact Or.inr hCol
  · have hNoStmt : ∀ i : Fin (m + 1), ¬ CompressWrapStatementSecondPreimage (vkDig i) (cb i) :=
      fun i hi => hCol (Or.inl ⟨i, hi⟩)
    have hNoKa : ∀ x : ByteArray,
        (_root_.AddressV05.blake3Pure x).hash = (_root_.AddressV05.blake3Pure (encodeKey kA)).hash →
        x = encodeKey kA := by
      intro x hx
      by_contra hne
      exact hCol (Or.inr (Or.inl ⟨x, hne, addr_eq_of_hash_eq hx⟩))
    have hNoHop : ∀ (j : Fin m) (x : ByteArray),
        (_root_.AddressV05.blake3Pure x).hash = (_root_.AddressV05.blake3Pure (midVk j)).hash →
        x = midVk j := by
      intro j x hx
      by_contra hne
      exact hCol (Or.inr (Or.inr ⟨j, x, hne, addr_eq_of_hash_eq hx⟩))
    rcases hRaw with ⟨hAll, hrootDig, hrootCb⟩ | ⟨i, hColI⟩
    · have hrootEq : rootInner.1 = encodeKey kA :=
        hNoKa rootInner.1 (hrootDig.trans hvk0Eq)
      obtain ⟨hAggr, hNotVm⟩ := hAggrKey.isAggrNode_of_eq_encodeKey hrootEq
      obtain ⟨cs', hcs, hAggrWit⟩ := hwit l (.inner rootInner) hValInner hNotVm
      have hproj : projectMultiHopInnerCh ch l rootInner = cs' := by
        unfold projectMultiHopInnerCh
        rw [hcs, filterMap_map_multiHop_inner]
      refine Or.inl ⟨fun i => ?_, hrootEq, hrootDig, hrootCb, hAggr, hNotVm, ?_⟩
      · obtain ⟨kb, pb, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩ := hAll i
        refine ⟨kb, pb, fuel, sd, cd, hkb, hdig, ?_, ?_, hsd, hcd, hp⟩
        · intro j hij
          subst hij
          exact hNoHop j kb (hdig.trans (hMidBind j).symm)
        · intro hi0
          subst hi0
          exact hNoKa kb (hdig.trans hvk0Eq)
      · rw [hproj]
        exact aggrWitnessedRelFor_active_of_isAggrNode hAggr hAggrWit
    · exact False.elim (hNoStmt i hColI)

/-! ## The conclusion -/

/-- **The single-final-proof conclusion of a ladder**, for intermediate key bytes `midVk`, last
hop `hLast` and pins `pins`.

*Experiment.* One byte-level random oracle. `(finalSpec hLast).setupO` generates the last hop's
key (the root of its fixed traces under the oracle). The adversary receives the last hop's key
bytes `(finalSpec hLast).vkBytesO ko` and nothing else, makes at most `Q` queries, and outputs
`(claims, proof) = output a` for the last hop and nothing else. `(finalSpec hLast).verifyO` runs
on it. No intermediate verifier and no inner verifier runs; the intermediate keys, `kA` and `kV`
are parameters.

*Assumption.* `ChildKnowledgeAfter` on `ladderExtractRecSystem m hLast children calls` with the
witnessed relation `MultiHopWitnessedRel hLast pins …` and a free loss `κ`, for any `children`,
`calls`, adversary class and aggregation execution data.

*Event.* `(finalSpec hLast).OuterAccepts` holds of the output on the final log, and
`LadderExtractedFails`: some claim chain passes the live claim check of the final proof and the
extracted chain is not valid for it.

*Bound.* `finalWork hLast Q WO / 2 ^ 123.7 + ∑ k < (m + 1) + d, κ k Q`, and with `2 ^ 124` when the
last hop is transparent. `WO` bounds the adversary's cost under `outerHopLoad`; it enters the work
term for a transparent last hop only. -/
def LadderKeysExtractConclusion {m : ℕ} (midVk : Fin m → ByteArray) (hLast : ShippedNarrowHop)
    (pins : Fin m → OuterHopPin)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idxV rowCap : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∀ (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (children : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
    (calls : Log ByteAns → MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns)
    (Class : AdversaryClass ByteAns Digest (MultiHopExtractNode m)) (κ : ℕ → ℕ → ℝ),
    ChildKnowledgeAfter (finalSpec hLast).setupO (ladderExtractRecSystem m hLast children calls)
      Class
      (MultiHopExtractLeaf m kA kV)
      (MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV)
      (MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV) κ →
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost outerHopLoad WO) →
      ∀ (output : A → ByteArray × ByteArray),
      Class A (fun ko => adv ((finalSpec hLast).vkBytesO ko))
        (fun p => .finalHop p.1 (output p.2)) →
      ∀ (d : ℕ),
      ∃ (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
        (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)),
        (∀ l n, Valid l n → ¬ MultiHopExtractLeaf m kA kV n →
          MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l n)) ∧
        (∀ l n, Accepts (ladderExtractRecSystem m hLast children calls).verifier l n →
          (ladderExtractRecSystem m hLast children calls).Good l n →
          ¬ MultiHopExtractLeaf m kA kV n → ch l n = children l n) ∧
        (∀ l n, MultiHopExtractLeaf m kA kV n → ch l n = []) ∧
        let p := prob (fun out l =>
            (finalSpec hLast).OuterAccepts out.1.1 (output out.1.2) l ∧
            LadderExtractedFails midVk hLast pins preparedA argsOf execChildren kA kV
              InnerFails Valid ch (.finalHop out.1.1 (output out.1.2)) d l)
          (byteExperiment (finalSpec hLast).verifyO
            ((finalSpec hLast).setupO.bind fun ko =>
              (adv ((finalSpec hLast).vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => (finalSpec hLast).attemptO p.1 (output p.2))) []
        (hLast.isTransparent = true →
          p ≤ finalWork hLast Q WO / 2 ^ 124 + ∑ k : Fin ((m + 1) + d), κ k Q) ∧
        p ≤ finalWork hLast Q WO / (2 : ℝ) ^ (123.7 : ℝ) + ∑ k : Fin ((m + 1) + d), κ k Q

/-- **The pins carry the digests of the intermediate ladder hops' keys.** -/
def LadderHopsBindPins {m : ℕ} (mids : Fin m → LadderHop) (pins : Fin m → OuterHopPin) : Prop :=
  LadderKeysBindPins (fun i => (mids i).vkBytes) pins

/-- **The single-final-proof conclusion of a ladder of `LadderHop`s** with intermediate hops
`mids` and last hop `hLast`: `LadderKeysExtractConclusion` at the key bytes of `mids`. The ladder
itself is `extractLadder mids hLast`. -/
def LadderExtractConclusion {m : ℕ} (mids : Fin m → LadderHop) (hLast : ShippedNarrowHop)
    (pins : Fin m → OuterHopPin)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idxV rowCap : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  LadderKeysExtractConclusion (fun i => (mids i).vkBytes) hLast pins progA kA kV sysV TV idxV
    rowCap InnerFails

/-- **The ladder with intermediate hops `mids` and last hop `hLast`.** -/
def extractLadder {m : ℕ} (mids : Fin m → LadderHop) (hLast : ShippedNarrowHop) :
    Fin (m + 1) → LadderHop :=
  Fin.snoc (α := fun _ => LadderHop) mids (.narrow hLast.toCompressWrapNarrowHop)

theorem extractLadder_castSucc {m : ℕ} (mids : Fin m → LadderHop) (hLast : ShippedNarrowHop)
    (i : Fin m) : extractLadder mids hLast i.castSucc = mids i :=
  Fin.snoc_castSucc (α := fun _ => LadderHop) _ _ i

theorem extractLadder_last {m : ℕ} (mids : Fin m → LadderHop) (hLast : ShippedNarrowHop) :
    extractLadder mids hLast (Fin.last m) = .narrow hLast.toCompressWrapNarrowHop :=
  Fin.snoc_last (α := fun _ => LadderHop) _ _

/-- **The shipped four-hop ladder is of this form**: a first hop `h1`, two pinned tiling2 hops and
a terminal hop. -/
theorem firstLadder_shipped_eq_extractLadder (h1 : LadderHop) (h2 h3 : ShippedPinnedHop)
    (h4 : ShippedNarrowHop) :
    firstLadder (m := 2) h1
        ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4] =
      extractLadder
        ![h1, .narrow h2.toCompressWrapNarrowHop, .narrow h3.toCompressWrapNarrowHop] h4 := by
  funext i
  fin_cases i <;> rfl

/-! ## The theorem -/

/-- **The single-final-proof conclusion from a leaf soundness implication.** For any intermediate
key bytes bound to the pins, any terminal last hop, an inner aggregation key bound to its program,
and a compiled-IxVM leaf statement that implies the leaf's validity. -/
theorem ladder_keys_extract_of_leaf
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (midVk : Fin m → ByteArray) (hLast : ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hBind : LadderKeysBindPins midVk pins)
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV rowCap : Nat}
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    LadderKeysExtractConclusion midVk hLast pins progA kA kV sysV TV idxV rowCap InnerFails := by
  intro preparedA argsOf execChildren children calls Class κ hCK A adv Q WO hQ hWO output hCl d
  have hLeafValid : ∀ n, MultiHopExtractLeaf m kA kV n →
      MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV n →
      MultiHopExtractLeafValidFullVSet m hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | finalHop _ _ => exact False.elim hL
    | midHop _ _ => exact False.elim hL
    | inner bn => exact hLeafSound bn hL hH
  have hNotFails :
      ∀ (Valid' : Log ByteAns → MultiHopExtractNode m → Prop)
        (ch' : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
        (l' : Log ByteAns) (n₀ : MultiHopExtractNode m),
        (∀ p n, p.length ≤ (m + 1) + d → nodeAt ch' l' n₀ p = some n → Valid' l' n) →
        (∀ l'' n, Valid' l'' n → MultiHopExtractLeaf m kA kV n →
          MultiHopExtractLeafValidFullVSet m hΩ kA kV idxV n) →
        (∀ l'' n, Valid' l'' n → ¬ MultiHopExtractLeaf m kA kV n →
          MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch' l'' n)) →
        (∀ l'' n, MultiHopExtractLeaf m kA kV n → ch' l'' n = []) →
        ¬ LadderExtractedFails midVk hLast pins preparedA argsOf execChildren kA kV
            InnerFails Valid' ch' n₀ d l' := by
    intro Valid' ch' l' n₀ hall hleafV hwit hprune
    cases n₀ with
    | finalHop ko cp =>
      exact not_ladderExtractedFails_of_valid hΩ hAggrKey hBind hImp hall hleafV hwit hprune
    | midHop _ _ => exact id
    | inner _ => exact id
  have hAccTrue : ∀ r l,
      Outcome (experiment (ladderExtractRecSystem m hLast children calls).verifier
        (afterSetup (finalSpec hLast).setupO (fun ko => adv ((finalSpec hLast).vkBytesO ko)))
        (fun p => .finalHop p.1 (output p.2))) [] r l →
      (finalSpec hLast).OuterAccepts r.1.1 (output r.1.2) l → r.2 = true :=
    fun _ _ hout hAcc =>
      narrow_spec_accepts_implies_true hLast.toCompressWrapNarrowHop
        hLast.toCompressWrapNarrowHop_isPinned adv output hout hAcc
  have hOuterErr :
      prob (fun out l =>
          (finalSpec hLast).OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ (ladderExtractRecSystem m hLast children calls).Good l
            (.finalHop out.1.1 (output out.1.2)))
        (experiment (ladderExtractRecSystem m hLast children calls).verifier
          (afterSetup (finalSpec hLast).setupO (fun ko => adv ((finalSpec hLast).vkBytesO ko)))
          (fun p => .finalHop p.1 (output p.2))) [] ≤
      (if hLast.isTransparent then finalWork hLast Q WO / 2 ^ 124
       else finalWork hLast Q WO / (2 : ℝ) ^ (123.7 : ℝ)) :=
    finalSpec_sound hLast adv Q WO hQ hWO output
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun Valid' ch' n₀ _ l => LadderExtractedFails midVk hLast pins preparedA argsOf
        execChildren kA kV InnerFails Valid' ch' n₀ d l)
      ((m + 1) + d) hNotFails
      (fun ko => adv ((finalSpec hLast).vkBytesO ko))
      (fun ko => hQ ((finalSpec hLast).vkBytesO ko))
      (fun p => .finalHop p.1 (output p.2)) hCl
      (fun r l => (finalSpec hLast).OuterAccepts r.1.1 (output r.1.2) l)
      hOuterErr hAccTrue
  have hWorkNN : 0 ≤ finalWork hLast Q WO := Nat.cast_nonneg _
  have h1237 :
      prob (fun out l =>
          (finalSpec hLast).OuterAccepts out.1.1 (output out.1.2) l ∧
          LadderExtractedFails midVk hLast pins preparedA argsOf execChildren kA kV
            InnerFails Valid ch (.finalHop out.1.1 (output out.1.2)) d l)
        (byteExperiment (finalSpec hLast).verifyO
          ((finalSpec hLast).setupO.bind fun ko =>
            (adv ((finalSpec hLast).vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => (finalSpec hLast).attemptO p.1 (output p.2))) [] ≤
      finalWork hLast Q WO / (2 : ℝ) ^ (123.7 : ℝ) + ∑ k : Fin ((m + 1) + d), κ k Q := by
    by_cases ht : hLast.isTransparent = true
    · simp only [ht, ↓reduceIte] at hProb
      exact hProb.trans (add_le_add (outer_div_bits_chain hWorkNN).1 le_rfl)
    · simp only [ht] at hProb
      exact hProb
  refine ⟨Valid, ch, hW, hG, hL, fun ht => ?_, h1237⟩
  simp only [ht, ↓reduceIte] at hProb
  exact hProb

/-- **The single-final-proof conclusion over the compiled-IxVM leaf** (the driver chain of
`shipped_multihop_extract_innerFails_core`), for any intermediate key bytes bound to the pins and
any terminal last hop. -/
theorem ladder_keys_extract_innerFails_core
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (midVk : Fin m → ByteArray) (hLast : ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hBindPins : LadderKeysBindPins midVk pins)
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
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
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
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    LadderKeysExtractConclusion midVk hLast pins progA kA kV sysV TV idxV rowCap InnerFails :=
  ladder_keys_extract_of_leaf hΩ midVk hLast pins hAggrKey hBindPins
    (fun _ _ hH hVm dd hcl => by
      let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      exact ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hH hVm dd hcl)))
    InnerFails hImp

/-- **The single-final-proof conclusion over the shipped per-chip leaf** (the driver chain of
`shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip`), for any
intermediate key bytes bound to the pins and any terminal last hop. -/
theorem ladder_keys_extract_innerFails_core_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (midVk : Fin m → ByteArray) (hLast : ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hBindPins : LadderKeysBindPins midVk pins)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    LadderKeysExtractConclusion midVk hLast pins progA kA kV sysV TV idxV rowCap InnerFails := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hLeafFn⟩ :=
    compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  exact ⟨hMod, hpinF, hclV, hchkV,
    ladder_keys_extract_of_leaf hΩ midVk hLast pins hAggrKey hBindPins
      (fun _ _ hH hVm dd hcl =>
        ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hLeafFn (hH hVm dd hcl)))
      InnerFails hImp⟩

/-! ## Controls -/

/-- **The assumption is satisfiable at loss `0`** on the system of the conclusion: for any
invariant `Valid` that contains `Good`, is closed under `children`, gives the leaf statement on
leaves and the witnessed relation on non-leaves. `multiHopExtract_childKnowledge_of_closed` at
`finalSpec hLast`. -/
theorem ladderExtract_childKnowledge_of_closed
    {m : ℕ} {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {progA : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {rowCap : Nat} {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idxV : Nat}
    {children : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {calls : Log ByteAns → MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns}
    (Class : AdversaryClass ByteAns Digest (MultiHopExtractNode m))
    (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
    (hroot : ∀ l n, (ladderExtractRecSystem m hLast children calls).Good l n → Valid l n)
    (hleaf : ∀ l n, Valid l n →
      MultiHopExtractLeaf m kA kV n → MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV n)
    (hwit : ∀ l n, Valid l n →
      ¬ MultiHopExtractLeaf m kA kV n →
      MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (children l n))
    (hclosed : ∀ l n, Valid l n → ∀ c ∈ children l n, Valid l c) :
    ChildKnowledgeAfter (finalSpec hLast).setupO (ladderExtractRecSystem m hLast children calls)
      Class (MultiHopExtractLeaf m kA kV)
      (MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV)
      (MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV)
      (fun _ _ => 0) :=
  multiHopExtract_childKnowledge_of_closed (finalSpec_computes hLast) Class Valid hroot hleaf hwit
    hclosed

/-- **A witnessed final-hop node fixes the statement digest**: if some child witnesses the
final-hop step for the claims of `cp`, then any two readings of those claims as a root call of the
hop's entry carry the same statement digest. The converse direction, with the mirror statement,
is `exists_finalHopStepWitnessed_of_unique`. -/
theorem finalHopStepWitnessed_stmtDig_unique {hLast : ShippedNarrowHop}
    {cp : ByteArray × ByteArray} {childBn : ByteNode}
    (h : FinalHopStepWitnessed hLast cp childBn)
    {s₁ s₂ : Digest8} {R₁ R₂ : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base}
    (hN₁ : R₁.name = hLast.toCompressWrapNarrowHop.extName)
    (hA₁ : R₁.args = [IxVM.Refinement.digest8Value zeroDigest8, IxVM.Refinement.digest8Value s₁])
    (hC₁ : batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf cp) =
      requestClaimRows hLast.toCompressWrapNarrowHop.base.S
        hLast.toCompressWrapNarrowHop.base.idOf R₁.root)
    (hN₂ : R₂.name = hLast.toCompressWrapNarrowHop.extName)
    (hA₂ : R₂.args = [IxVM.Refinement.digest8Value zeroDigest8, IxVM.Refinement.digest8Value s₂])
    (hC₂ : batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf cp) =
      requestClaimRows hLast.toCompressWrapNarrowHop.base.S
        hLast.toCompressWrapNarrowHop.base.idOf R₂.root) :
    s₁ = s₂ :=
  (h.2 s₁ R₁ hN₁ hA₁ hC₁).2.2.1.symm.trans (h.2 s₂ R₂ hN₂ hA₂ hC₂).2.2.1

/-- **What the assumption says of the claim layout.** If `ChildKnowledgeAfter` holds on the system
of the conclusion for the class of all adversaries (at any loss `κ`), then for every final-hop
node that the verifier accepts on a log and whose statement holds, the claim rows determine the
statement digest: two readings of the claims as a root call of the last hop's entry agree. So the
assumption cannot hold for a last hop whose accepted claims can be read with two digests. -/
theorem childKnowledge_finalHop_stmtDig_unique
    {m : ℕ} {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {progA : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {rowCap : Nat} {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idxV : Nat}
    {children : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {calls : Log ByteAns → MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns}
    {κ : ℕ → ℕ → ℝ}
    (hCK : ChildKnowledgeAfter (finalSpec hLast).setupO
      (ladderExtractRecSystem m hLast children calls)
      (allAdversaries Digest (MultiHopExtractNode m))
      (MultiHopExtractLeaf m kA kV)
      (MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV)
      (MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV) κ)
    {l : Log ByteAns} {ko : Digest} {cp : ByteArray × ByteArray}
    (hAcc : Accepts (ladderExtractRecSystem m hLast children calls).verifier l (.finalHop ko cp))
    (hStmt : (finalSpec hLast).OuterStmt ko cp)
    {s₁ s₂ : Digest8} {R₁ R₂ : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base}
    (hN₁ : R₁.name = hLast.toCompressWrapNarrowHop.extName)
    (hA₁ : R₁.args = [IxVM.Refinement.digest8Value zeroDigest8, IxVM.Refinement.digest8Value s₁])
    (hC₁ : batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf cp) =
      requestClaimRows hLast.toCompressWrapNarrowHop.base.S
        hLast.toCompressWrapNarrowHop.base.idOf R₁.root)
    (hN₂ : R₂.name = hLast.toCompressWrapNarrowHop.extName)
    (hA₂ : R₂.args = [IxVM.Refinement.digest8Value zeroDigest8, IxVM.Refinement.digest8Value s₂])
    (hC₂ : batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf cp) =
      requestClaimRows hLast.toCompressWrapNarrowHop.base.S
        hLast.toCompressWrapNarrowHop.base.idOf R₂.root) :
    s₁ = s₂ := by
  obtain ⟨Valid, ch, -, hwit, hgood, -⟩ :=
    hCK Unit (fun _ => .pure ()) 0 (fun _ => queryBound_pure () 0)
      (fun _ => .finalHop ko cp) trivial
  have hV : Valid l (.finalHop ko cp) := (hgood l (.finalHop ko cp) hAcc hStmt).1
  have hw := hwit l (.finalHop ko cp) hV (by simp [MultiHopExtractLeaf])
  cases m with
  | zero =>
    simp only [MultiHopWitnessedRel] at hw
    obtain ⟨child, -, hF⟩ := hw
    exact finalHopStepWitnessed_stmtDig_unique hF hN₁ hA₁ hC₁ hN₂ hA₂ hC₂
  | succ m' =>
    simp only [MultiHopWitnessedRel] at hw
    obtain ⟨child, -, hF⟩ := hw
    exact finalHopStepWitnessed_stmtDig_unique hF hN₁ hA₁ hC₁ hN₂ hA₂ hC₂

/-- **Control: the inner aggregation key is live.** A chain that does not start at the digest of
`encodeKey kA` is not valid. -/
theorem not_ladderExtractedChainValid_of_tampered_kA
    {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {midVk : Fin m → ByteArray} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {n₀ : MultiHopExtractNode m} {d : ℕ} {l : Log ByteAns}
    (hne : vkDig 0 ≠ (_root_.AddressV05.blake3Pure (encodeKey kA)).hash) :
    ¬ LadderExtractedChainValid midVk pins preparedA argsOf execChildren kA kV vkDig cb
        InnerFails Valid ch n₀ d l :=
  fun h => hne h.1

/-- **Control: the intermediate key bytes are live.** A chain whose link `i + 1` does not carry
the digest of `midVk i` is not valid. -/
theorem not_ladderExtractedChainValid_of_tampered_midVk
    {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {midVk : Fin m → ByteArray} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {n₀ : MultiHopExtractNode m} {d : ℕ} {l : Log ByteAns} {i : Fin m}
    (hne : (_root_.AddressV05.blake3Pure (midVk i)).hash ≠ vkDig i.succ) :
    ¬ LadderExtractedChainValid midVk pins preparedA argsOf execChildren kA kV vkDig cb
        InnerFails Valid ch n₀ d l :=
  fun h => hne (h.2.1 i)

/-- **Control: the inner statement is live.** If the inner statement fails at every inner node
that sits at the end of the hop path, the chain is not valid. -/
theorem not_ladderExtractedChainValid_of_innerFails
    {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {midVk : Fin m → ByteArray} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {n₀ : MultiHopExtractNode m} {d : ℕ} {l : Log ByteAns}
    (hFail : ∀ rootInner : ByteNode,
      nodeAt ch l n₀ (List.replicate (m + 1) 0) = some (.inner rootInner) →
      InnerFails (projectMultiHopInnerCh ch) rootInner d l) :
    ¬ LadderExtractedChainValid midVk pins preparedA argsOf execChildren kA kV vkDig cb
        InnerFails Valid ch n₀ d l :=
  fun ⟨_, _, _, _, _, rootInner, hpath, _, _, hnf⟩ => hnf (hFail rootInner hpath)

/-- **Control: the pin digests are live.** Pins whose digest at `i` is not the digest of `midVk i`
are not bound. -/
theorem not_ladderKeysBindPins_of_tampered_pin {m : ℕ} {midVk : Fin m → ByteArray}
    {pins : Fin m → OuterHopPin} {i : Fin m}
    (hne : (_root_.AddressV05.blake3Pure (midVk i)).hash ≠ (pins i).vkDigest) :
    ¬ LadderKeysBindPins midVk pins :=
  fun h => hne (h i)

/-- **Control: the event is not empty by construction.** A live claim chain whose extracted chain
is not valid is in the failure event. -/
theorem ladderExtractedFails_of_live_not_valid
    {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {midVk : Fin m → ByteArray} {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
    {R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {ko : Digest} {finalCp : ByteArray × ByteArray} {d : ℕ} {l : Log ByteAns}
    (hLive : ShippedFinalOnlyLiveClaimHolds kA hLast finalCp pins vkDig cb R)
    (hNot : ¬ LadderExtractedChainValid midVk pins preparedA argsOf execChildren kA kV vkDig cb
        InnerFails Valid ch (.finalHop ko finalCp) d l) :
    LadderExtractedFails midVk hLast pins preparedA argsOf execChildren kA kV
      InnerFails Valid ch (.finalHop ko finalCp) d l :=
  ⟨vkDig, cb, R, hLive, hNot⟩

/-- **Control: the acceptance predicate of the conclusion is the byte-level verifier.** For the
Option B strict transparent terminal hop, if `h.Pf.verifyCompactSingleBytesOf` rejects the claim
and proof bytes under the key with root `d` against every oracle that agrees with the log, then
`(finalSpec _).OuterAccepts` does not hold. -/
theorem not_finalSpec_outerAccepts_of_rejects (h : ShippedMixedStrictTransparentHop)
    {d : Digest} {cp : ByteArray × ByteArray} {l : Log ByteAns}
    (hrej : ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      h.Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith h.key d)) cp.1 cp.2 = false) :
    ¬ (finalSpec (.mixedStrictTransparent h)).OuterAccepts d cp l := by
  intro hAcc
  obtain ⟨G, hG, hV⟩ := ((finalSpec_mixedStrictTransparent h).outerAccepts_iff d cp l).mp hAcc
  rw [hrej G hG] at hV
  cases hV

/-- **Control: below the last hop nothing is checked against the oracle.** The verifier of the
system of the conclusion accepts final-hop nodes only. So the `κ = 0` instances that need every
child of an accepted node to be accepted by the verifier (`childKnowledge_of_forall`,
`ixChildKnowledge_of_closed`) do not apply to this system: the validity of an intermediate-hop node
or of an inner node comes from `ChildKnowledgeAfter` alone. -/
theorem not_accepts_ladderExtract_of_not_finalHop {m : ℕ} {hLast : ShippedNarrowHop}
    {children : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {calls : Log ByteAns → MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns}
    {l : Log ByteAns} {n : MultiHopExtractNode m}
    (hn : ∀ ko cp, n ≠ .finalHop ko cp) :
    ¬ Accepts (ladderExtractRecSystem m hLast children calls).verifier l n := by
  rintro ⟨G, -, hv⟩
  cases n with
  | finalHop ko cp => exact hn ko cp rfl
  | midHop _ _ =>
    simp [ladderExtractRecSystem, multiHopExtractRecSystem, multiHopFinalOnlyRomVerifier] at hv
  | inner _ =>
    simp [ladderExtractRecSystem, multiHopExtractRecSystem, multiHopFinalOnlyRomVerifier] at hv

/-- **The earlier event is contained in this one.** For a ladder of `ShippedNarrowHop`s bound to
its pins, the failure event of `MultiHopExtractConclusion` for a claim chain implies
`LadderExtractedFails` at the key bytes of the intermediate hops. -/
theorem ladderExtractedFails_of_multiHopExtractedFails
    {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
    {R : Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {n₀ : MultiHopExtractNode m} {d : ℕ} {l : Log ByteAns}
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (hF : MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV vkDig cb R
      InnerFails Valid ch n₀ d l) :
    LadderExtractedFails (fun i => (hops i.castSucc).vkBytes) (hops (Fin.last m)) pins
      preparedA argsOf execChildren kA kV InnerFails Valid ch n₀ d l := by
  cases n₀ with
  | finalHop ko finalCp =>
    obtain ⟨hLive, hNot⟩ := hF
    exact ⟨vkDig, cb, R, hLive, fun hV => hNot ⟨hHopsPins, hV⟩⟩
  | midHop _ _ => exact hF
  | inner _ => exact hF

/-! ## The ladder of `LadderHop`s and the shipped shape -/

/-- **The single-final-proof conclusion for a ladder of `LadderHop`s**, over the shipped per-chip
leaf: any intermediate ladder hops `mids` (a stated first hop, pinned tiling2 hops) whose key
digests are the pins, and a terminal last hop. Nothing of an intermediate hop but its key bytes is
used. -/
theorem ladder_extract_innerFails_core_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (mids : Fin m → LadderHop) (hLast : ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hBindPins : LadderHopsBindPins mids pins)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    LadderExtractConclusion mids hLast pins progA kA kV sysV TV idxV rowCap InnerFails :=
  ladder_keys_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ
    (fun i => (mids i).vkBytes) hLast pins hAggrKey hBindPins
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel InnerFails hImp

/-- **The pin binding of a three-hop prefix**, from the three digest equations. -/
theorem ladderHopsBindPins_three {h1 h2 h3 : LadderHop} {pins : Fin 3 → OuterHopPin}
    (e1 : (_root_.AddressV05.blake3Pure h1.vkBytes).hash = (pins 0).vkDigest)
    (e2 : (_root_.AddressV05.blake3Pure h2.vkBytes).hash = (pins 1).vkDigest)
    (e3 : (_root_.AddressV05.blake3Pure h3.vkBytes).hash = (pins 2).vkDigest) :
    LadderHopsBindPins ![h1, h2, h3] pins := by
  intro i
  fin_cases i
  · exact e1
  · exact e2
  · exact e3

/-- **The pin binding of three intermediate keys**, from the three digest equations. -/
theorem ladderKeysBindPins_three {vk1 vk2 vk3 : ByteArray} {pins : Fin 3 → OuterHopPin}
    (e1 : (_root_.AddressV05.blake3Pure vk1).hash = (pins 0).vkDigest)
    (e2 : (_root_.AddressV05.blake3Pure vk2).hash = (pins 1).vkDigest)
    (e3 : (_root_.AddressV05.blake3Pure vk3).hash = (pins 2).vkDigest) :
    LadderKeysBindPins ![vk1, vk2, vk3] pins := by
  intro i
  fin_cases i
  · exact e1
  · exact e2
  · exact e3

/-- The key bytes of the three intermediate hops of the shipped four-hop ladder. -/
theorem shipped_mids_vkBytes (h1 : LadderHop) (h2 h3 : ShippedPinnedHop) :
    (fun i : Fin 3 => ((![h1, .narrow h2.toCompressWrapNarrowHop,
      .narrow h3.toCompressWrapNarrowHop] : Fin 3 → LadderHop) i).vkBytes) =
      ![h1.vkBytes, h2.vkBytes, h3.vkBytes] := by
  funext i
  fin_cases i
  · rfl
  · exact h2.toCompressWrapNarrowHop_vkBytes
  · exact h3.toCompressWrapNarrowHop_vkBytes

/-- **For the shipped four-hop ladder the two forms of the conclusion are one statement**: the
conclusion for the ladder `firstLadder h1 ![h2, h3, h4]`
(`firstLadder_shipped_eq_extractLadder`) is the conclusion at the three key byte strings. So the
packages `h1`, `h2`, `h3` of the intermediate hops are not needed to have it. -/
theorem ladderExtractConclusion_shipped_iff (h1 : LadderHop) (h2 h3 : ShippedPinnedHop)
    (h4 : ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (progA : Aiur.Modules.Program Fp) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idxV rowCap : Nat)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    LadderExtractConclusion
        ![h1, .narrow h2.toCompressWrapNarrowHop, .narrow h3.toCompressWrapNarrowHop] h4 pins
        progA kA kV sysV TV idxV rowCap InnerFails ↔
      LadderKeysExtractConclusion ![h1.vkBytes, h2.vkBytes, h3.vkBytes] h4 pins
        progA kA kV sysV TV idxV rowCap InnerFails := by
  unfold LadderExtractConclusion
  rw [shipped_mids_vkBytes]

/-- **The shipped four-hop shape**: three intermediate keys given by their bytes `vk1`, `vk2`,
`vk3` (hop 1 the segmented batch, hops 2 and 3 pinned tiling2) and a terminal hop `h4`, over the
shipped per-chip leaf. The hypotheses on the outer side are exactly: the package `h4` of the last
hop; `InnerAggrKeyBound progA kA`; and the three digest equations between the intermediate key
bytes and the pins. No package of an intermediate hop is a hypothesis. -/
theorem fourHop_keys_extract_innerFails_core_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vk1 vk2 vk3 : ByteArray) (h4 : ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (e1 : (_root_.AddressV05.blake3Pure vk1).hash = (pins 0).vkDigest)
    (e2 : (_root_.AddressV05.blake3Pure vk2).hash = (pins 1).vkDigest)
    (e3 : (_root_.AddressV05.blake3Pure vk3).hash = (pins 2).vkDigest)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    LadderKeysExtractConclusion ![vk1, vk2, vk3] h4 pins progA kA kV sysV TV idxV rowCap
      InnerFails :=
  ladder_keys_extract_innerFails_core_withCap_fused_stream_fromExport_perChip hΩ
    ![vk1, vk2, vk3] h4 pins hAggrKey (ladderKeysBindPins_three e1 e2 e3)
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel InnerFails hImp

/-! ## Axiom fences -/

/-- info: 'Refine.EndToEnd.LadderExtractE2E.finalSpec_computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finalSpec_computes

/-- info: 'Refine.EndToEnd.LadderExtractE2E.narrow_spec_accepts_implies_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_spec_accepts_implies_true

/-- info: 'Refine.EndToEnd.LadderExtractE2E.finalSpec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finalSpec_sound

/-- info: 'Refine.EndToEnd.LadderExtractE2E.not_ladderExtractedFails_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_ladderExtractedFails_of_valid

/-- info: 'Refine.EndToEnd.LadderExtractE2E.ladder_keys_extract_of_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladder_keys_extract_of_leaf

/-- info: 'Refine.EndToEnd.LadderExtractE2E.ladder_keys_extract_innerFails_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladder_keys_extract_innerFails_core

/-- info: 'Refine.EndToEnd.LadderExtractE2E.ladder_keys_extract_innerFails_core_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladder_keys_extract_innerFails_core_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.LadderExtractE2E.ladder_extract_innerFails_core_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladder_extract_innerFails_core_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.LadderExtractE2E.ladderExtract_childKnowledge_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladderExtract_childKnowledge_of_closed

/-- info: 'Refine.EndToEnd.LadderExtractE2E.childKnowledge_finalHop_stmtDig_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms childKnowledge_finalHop_stmtDig_unique

/-- info: 'Refine.EndToEnd.LadderExtractE2E.not_accepts_ladderExtract_of_not_finalHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_accepts_ladderExtract_of_not_finalHop

/-- info: 'Refine.EndToEnd.LadderExtractE2E.firstLadder_shipped_eq_extractLadder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstLadder_shipped_eq_extractLadder

/-- info: 'Refine.EndToEnd.LadderExtractE2E.ladderExtractConclusion_shipped_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladderExtractConclusion_shipped_iff

/-- info: 'Refine.EndToEnd.LadderExtractE2E.fourHop_keys_extract_innerFails_core_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourHop_keys_extract_innerFails_core_withCap_fused_stream_fromExport_perChip

end Refine.EndToEnd.LadderExtractE2E
