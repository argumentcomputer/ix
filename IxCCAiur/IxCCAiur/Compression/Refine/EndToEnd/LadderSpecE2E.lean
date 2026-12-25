import IxCCAiur.Compression.Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E

/-!
# The ladder conclusions with the hop specifications exposed

`LadderHeterogeneousPcdConclusion` and `LadderLivePcdConclusion` (and the conclusions of
`CompressWrapMultiHopE2E.lean` they follow) begin `∃ specs, …` and say of each hop's
`ThreeStageOuterSpec` only its two query counts and its statement. The experiment
(`multiHopJointExp … specs …`) and the event (`(specs i).OuterAccepts …`) are those of the bound
specifications, so the conclusion as a statement does not say which key generation, which verifier
and which acceptance predicate it is about. This file restates the two ladder conclusions with no
existential over the specifications.

* `LadderHop.spec h : ThreeStageOuterSpec Digest h.AttO`, the specification of a ladder hop. For a
  `LadderHop.stated h` it is the field `h.spec`. For a wide pinned hop and for the six narrow
  constructors it is the constructor of `CompiledIxVMOuterE2E.lean` / `CompressWrapMultiHopE2E.lean`
  (`outerPinnedImportedSpec`, `outerTransparentImportedSpec`, `outerZkImportedSpec`) at the hop's
  profile, key, system and fixed traces, with the hop's mirror statement, and with the verifier
  computation that the per-hop soundness theorem provides.
* `IsPinnedHopSpec`, `IsTransparentHopSpec`, `IsZkHopSpec` say what such a specification is:
  `setupO` is the key generation from the fixed traces, `vkBytesO` the encoding of the key with the
  generated root, `verifyO` a `ComputesByteVerifier` of the hop's byte-level check, and
  `OuterAccepts ko cp l` is "some oracle that agrees with the log `l` makes the byte-level verifier
  (`Profile.verifyBytesPinnedOf`, `verifyCompactSingleBytesOf`, `verifyCompactZkBytesOf`) accept the
  claim bytes `cp.1` and the proof bytes `cp.2` under the key bytes `vkBytesO ko`". One lemma per
  constructor (`spec_wide`, `spec_mixedStrictPinned`, …) gives it for `LadderHop.spec`.
* `LadderSpecPcdConclusion hops specs …` and `LadderSpecLivePcdConclusion hops specs …` are the two
  ladder conclusions with `specs` a parameter; the theorems instantiate it at
  `fun i => (hops i).spec`. The earlier conclusions follow by forgetting the specifications
  (`ladderHeterogeneous_of_spec_conclusion`, `ladderLive_of_specLive_conclusion`).

## How `OuterAccepts` and `verifyO` are related

`OuterAccepts` is not defined through `verifyO`, and no proof here or in the files this one imports
passes from "`verifyO` returned `true`" to `OuterAccepts`. The event of every bound is
`OuterAccepts`, which is acceptance by the byte-level verifier function under an oracle agreeing
with the final log; an accepting run of that function against the experiment's oracle is such an
acceptance, whatever `verifyO` is. `verifyO` enters only through the experiment: it is run on
`attemptO ko cp`, so its queries are in the final log. This pairing (event by the byte-level
verifier, experiment with a `ComputesByteVerifier` of the fixed check) is the one of the per-hop
soundness theorems of CertiFRI that the hop bounds apply.

## Dependencies on existing files, by name

`CompressWrapNarrowHop` and its `Bound`, `AttO`, `setupQueries`, `verifyQueries`, `isTransparent`,
`outerPinnedImportedSpec`, `outerHopLoad`, `transcriptLoad_v6Single_le_outerHopLoad`,
`transcriptLoad_v6Batch_le_outerHopLoad`, `multiHopOuterAdv`, `multiHopInnerAdv`,
`multiHopJointExp`, `prob_multiHopJoint_union_le`, `multiHopOuterAdv_queryBound`,
`multiHopInnerAdv_queryBound`, `multiHopInnerAdv_loadBounded`, `InnerPcd123Bound`
(`CompressWrapMultiHopE2E.lean` and its imports); `ThreeStageOuterSpec`,
`outerTransparentImportedSpec`, `outerZkImportedSpec` (`CompiledIxVMOuterE2E.lean`); the per-hop
theorems `outerVerify_tiling2Single_obs_sound_bits_124`,
`outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124`,
`outerVerify_pinned_tiling2Single_obs_sound_bits_124`,
`outerVerify_pinned_tiling2Mixed_obs_sound_bits_124`,
`outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7`,
`outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7`,
`outerVerify_pinned_source_sound_bits_124`; `ShippedMultiHop`, `ShippedPinnedHop`,
`ShippedNarrowHop` (`ShippedCompressWrapMultiHopE2E.lean`). No existing file is edited. The six
narrow bounds are re-derived here because `CompressWrapNarrowHop.toBound` returns
`Nonempty (Bound h)`, which hides the specification.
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
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.FrontendOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E
open Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
open Refine.EndToEnd.FrontendMultiHopE2E
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
open Refine.EndToEnd.WideFirstHopMultiHopE2E
open Refine.EndToEnd.ShippedWideFirstHopE2E
open Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E

namespace Refine.EndToEnd.LadderSpecE2E

/-! ## The per-hop bound of a specification -/

/-- **The 124-bit per-hop bound of a specification `spec`** under the transcript load `load`, with
`setupQ` key-generation queries and `verifyQ` verifier queries: in the experiment "generate the
key, run the adversary on its bytes, run `spec.verifyO` on the attempt", the event
"`spec.OuterAccepts` and not `spec.OuterStmt`" has probability at most
`((setupQ + Q) + verifyQ + W) / 2 ^ 124` for an adversary of at most `Q` queries and cost at most
`W` under `load`. The text of `CompressWrapNarrowHop.Bound.sound_124_of_transparent`. -/
def SpecSound124 {AttO : Type} (spec : ThreeStageOuterSpec Digest AttO)
    (load : DomainSep.KeyedInput → ℕ) (setupQ verifyQ : ℕ) : Prop :=
  ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
    (∀ vk, (adv vk).QueryBound Q) →
    (∀ vk, (adv vk).QueryCost load W) →
    ∀ output : A → ByteArray × ByteArray,
      prob (fun out l =>
          spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ spec.OuterStmt out.1.1 (output out.1.2))
        (byteExperiment spec.verifyO
          (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => spec.attemptO p.1 (output p.2))) [] ≤
        (((setupQ + Q) + verifyQ + W : ℕ) : ℝ) / 2 ^ 124

/-- **The 123.7-bit per-hop bound of a hiding specification**: as `SpecSound124`, with no
transcript-load term and the bound `((setupQ + Q) + verifyQ) / 2 ^ 123.7`. -/
def SpecSoundZk123_7 {AttO : Type} (spec : ThreeStageOuterSpec Digest AttO)
    (setupQ verifyQ : ℕ) : Prop :=
  ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
    (∀ vk, (adv vk).QueryBound Q) →
    ∀ output : A → ByteArray × ByteArray,
      prob (fun out l =>
          spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ spec.OuterStmt out.1.1 (output out.1.2))
        (byteExperiment spec.verifyO
          (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => spec.attemptO p.1 (output p.2))) [] ≤
        (((setupQ + Q) + verifyQ : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ)

private theorem div_pow124_le_rpow123_7_spec {x : ℝ} (hx : 0 ≤ x) :
    x / (2 : ℝ) ^ (124 : ℕ) ≤ x / (2 : ℝ) ^ (123.7 : ℝ) := by
  have hpow : (2 : ℝ) ^ (123.7 : ℝ) ≤ (2 : ℝ) ^ (124 : ℕ) := by
    rw [← Real.rpow_natCast (2 : ℝ) 124]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos (by norm_num) _) hpow

/-! ## The three families of hop specifications -/

/-- **A pinned multi-arity hop's verifier computation and bound**: a computation `verifyM` of the
pinned fixed check of `(P, key, sys, T)`, and the 124-bit bound of the specification
`outerPinnedImportedSpec P key sys T` built from it, with the statement `S`. -/
structure PinnedHopPkg (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (S : ByteArray × ByteArray → Prop) where
  verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool
  computes : ComputesByteVerifier (fixedCheckOf P key sys T)
    (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM
  sound : SpecSound124
    ((outerPinnedImportedSpec P key sys T computes).withStmt fun _ cp => S cp)
    outerHopLoad
    (fixedRootQueries GoldilocksExt3.starkModel sys T)
    (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)

/-- The specification of a pinned multi-arity hop: `outerPinnedImportedSpec` at the package's
verifier computation, with the statement `S`. -/
noncomputable def PinnedHopPkg.spec {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {S : ByteArray × ByteArray → Prop}
    (p : PinnedHopPkg P key sys T S) : ThreeStageOuterSpec Digest (Digest × PinnedBatch) :=
  (outerPinnedImportedSpec P key sys T p.computes).withStmt fun _ cp => S cp

/-- **A transparent terminal hop's verifier computation and bound**: as `PinnedHopPkg`, for
`outerTransparentImportedSpec` (the compact single-proof verifier). -/
structure TransparentHopPkg (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (S : ByteArray × ByteArray → Prop) where
  verifyM : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
    OracleComp ByteAns Bool
  computes : ComputesByteVerifier (fixedSingleCheckOf P key sys T)
    (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM
  sound : SpecSound124
    ((outerTransparentImportedSpec P key sys T computes).withStmt fun _ cp => S cp)
    outerHopLoad
    (fixedRootQueries GoldilocksExt3.starkModel sys T)
    (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards)

/-- The specification of a transparent terminal hop. -/
noncomputable def TransparentHopPkg.spec {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {S : ByteArray × ByteArray → Prop} (p : TransparentHopPkg P key sys T S) :
    ThreeStageOuterSpec Digest
      (Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest) :=
  (outerTransparentImportedSpec P key sys T p.computes).withStmt fun _ cp => S cp

/-- **A hiding terminal hop's profile, verifier computation and bound**: the profile `Pf` that the
per-hop theorem derives from the hop's profile name (`PfOk Pf`), a computation of the hiding fixed
check, and the 123.7-bit bound of `outerZkImportedSpec Pf key sys T` with the statement `S`. -/
structure ZkHopPkg (PfOk : Profile → Prop) (key : ZkKey) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (S : ByteArray × ByteArray → Prop) where
  Pf : Profile
  hPf : PfOk Pf
  verifyM : Digest × ZkSingleAttempt → OracleComp ByteAns Bool
  computes : ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T)
    (fixedRootQueriesZk GoldilocksExt3.starkModel sys T +
      ByteQueries.byteBatchQueries sys.fri.numQueries 1) verifyM
  sound : SpecSoundZk123_7
    ((outerZkImportedSpec Pf key sys T computes).withStmt fun _ cp => S cp)
    (fixedRootQueriesZk GoldilocksExt3.starkModel sys T)
    (fixedRootQueriesZk GoldilocksExt3.starkModel sys T +
      ByteQueries.byteBatchQueries sys.fri.numQueries 1)

/-- The specification of a hiding terminal hop. -/
noncomputable def ZkHopPkg.spec {PfOk : Profile → Prop} {key : ZkKey}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {S : ByteArray × ByteArray → Prop} (p : ZkHopPkg PfOk key sys T S) :
    ThreeStageOuterSpec Digest (Digest × ZkSingleAttempt) :=
  (outerZkImportedSpec p.Pf key sys T p.computes).withStmt fun _ cp => S cp

/-! ## What a specification of each family is -/

/-- **What the specification of a pinned multi-arity hop is.** Key generation is the Merkle root
of the fixed traces `T` of `sys` under the experiment's oracle; the key bytes given to the
adversary are the encoding of `key` with that root; the experiment runs a computation of the
pinned fixed check on the root and the pinned batch decoded from the proof bytes; and acceptance
of `(claims, proof) = cp` under the generated root `d` on the log `l` is: some oracle agreeing
with `l` makes `P.verifyBytesPinnedOf` accept the claim bytes, no messages, and the proof bytes
under the key bytes of `d`. The statement is `S`. -/
structure IsPinnedHopSpec (s : ThreeStageOuterSpec Digest (Digest × PinnedBatch)) (P : Profile)
    (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (S : ByteArray × ByteArray → Prop) : Prop where
  setupO_eq : s.setupO = keygenRoot sys T
  vkBytesO_eq : s.vkBytesO = fun d => encodeKey (keyWith key d)
  attemptO_eq : s.attemptO = fun d cp => (d, pinnedBatchOf cp.2)
  verifyO_computes : ComputesByteVerifier (fixedCheckOf P key sys T)
    (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) s.verifyO
  outerAccepts_iff : ∀ (d : Digest) (cp : ByteArray × ByteArray) (l : Log ByteAns),
    s.OuterAccepts d cp l ↔
      ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyBytesPinnedOf G (encodeKey (keyWith key d)) cp.1 (Wire.encodeMessages #[]) cp.2 =
          true
  outerStmt_iff : ∀ (d : Digest) (cp : ByteArray × ByteArray), s.OuterStmt d cp ↔ S cp

theorem PinnedHopPkg.isSpec {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {S : ByteArray × ByteArray → Prop}
    (p : PinnedHopPkg P key sys T S) : IsPinnedHopSpec p.spec P key sys T S :=
  ⟨rfl, rfl, rfl, p.computes, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **What the specification of a transparent terminal hop is**: as `IsPinnedHopSpec`, with the
compact single-proof attempt and `P.verifyCompactSingleBytesOf` (the function `ix verify` runs on
a transparent outer proof) as the byte-level verifier. -/
structure IsTransparentHopSpec
    (s : ThreeStageOuterSpec Digest
      (Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest))
    (P : Profile) (key : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (S : ByteArray × ByteArray → Prop) : Prop where
  setupO_eq : s.setupO = keygenRoot sys T
  vkBytesO_eq : s.vkBytesO = fun d => encodeKey (keyWith key d)
  attemptO_eq : s.attemptO = fun d cp =>
    (d, compactSingleOf (keyWith key default).compactShape cp.1 cp.2)
  verifyO_computes : ComputesByteVerifier (fixedSingleCheckOf P key sys T)
    (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) s.verifyO
  outerAccepts_iff : ∀ (d : Digest) (cp : ByteArray × ByteArray) (l : Log ByteAns),
    s.OuterAccepts d cp l ↔
      ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyCompactSingleBytesOf G (encodeKey (keyWith key d)) cp.1 cp.2 = true
  outerStmt_iff : ∀ (d : Digest) (cp : ByteArray × ByteArray), s.OuterStmt d cp ↔ S cp

theorem TransparentHopPkg.isSpec {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {S : ByteArray × ByteArray → Prop}
    (p : TransparentHopPkg P key sys T S) : IsTransparentHopSpec p.spec P key sys T S :=
  ⟨rfl, rfl, rfl, p.computes, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **What the specification of a hiding terminal hop is**: as `IsTransparentHopSpec`, with the
hiding key generation (`keygenRootZk`), the hiding key encoding and `P.verifyCompactZkBytesOf`. -/
structure IsZkHopSpec (s : ThreeStageOuterSpec Digest (Digest × ZkSingleAttempt)) (P : Profile)
    (key : ZkKey) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (S : ByteArray × ByteArray → Prop) : Prop where
  setupO_eq : s.setupO = keygenRootZk sys T
  vkBytesO_eq : s.vkBytesO = fun d => encodeZkKey (KeygenZk.zkKeyWith key d)
  attemptO_eq : s.attemptO = fun d cp =>
    (d, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape cp.1 cp.2)
  verifyO_computes : ComputesByteVerifier (fixedSingleCheckZkOf P key sys T)
    (fixedRootQueriesZk GoldilocksExt3.starkModel sys T +
      ByteQueries.byteBatchQueries sys.fri.numQueries 1) s.verifyO
  outerAccepts_iff : ∀ (d : Digest) (cp : ByteArray × ByteArray) (l : Log ByteAns),
    s.OuterAccepts d cp l ↔
      ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key d)) cp.1 cp.2 = true
  outerStmt_iff : ∀ (d : Digest) (cp : ByteArray × ByteArray), s.OuterStmt d cp ↔ S cp

theorem ZkHopPkg.isSpec {PfOk : Profile → Prop} {key : ZkKey} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {S : ByteArray × ByteArray → Prop}
    (p : ZkHopPkg PfOk key sys T S) : IsZkHopSpec p.spec p.Pf key sys T S :=
  ⟨rfl, rfl, rfl, p.computes, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-! ## The package of each hop constructor (re-derivation of `toBound_*` with the data kept) -/

/-- The wide pinned hop (`LadderHop.toBound_wide`, with the verifier computation kept). -/
theorem wide_nonempty (h : CompressWrapWidePinnedHop) :
    Nonempty (PinnedHopPkg h.Pf h.key h.sys h.T fun cp =>
      OuterWideCompressWrapMirrorLenientHolds h.idx (pinnedBatchOf cp.2).batch.preamble) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_pinned_source_sound_bits_124 h.hpre h.hS1 h.hM0 h.LO h.hdec h.hsys h.hkc
  refine ⟨{ verifyM := vO, computes := hvO, sound := ?_ }⟩
  intro A adv Q W hQ hW output
  have hW' : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W := fun vk =>
    (hW vk).of_le fun x => transcriptLoad_v6Batch_le_outerHopLoad x
  dsimp only [outerPinnedImportedSpec, ThreeStageOuterSpec.withStmt]
  refine le_trans ?_ (hObs A adv Q W hQ hW' output)
  exact prob_mono (fun out l hE =>
    ⟨hE.1, fun hsrc => hE.2 (outerSourceHolds_to_compressWrap_wide_lenient h.LO h.prov hsrc)⟩) _ _

/-- Option C pinned multi-arity hop (`CompressWrapNarrowHop.toBound_singlePinnedMultiArity`). -/
theorem singlePinned_nonempty (h : CompressWrapSinglePinnedHop) :
    Nonempty (PinnedHopPkg h.Pf h.key h.sys h.T fun cp =>
      OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (pinnedBatchOf cp.2).batch.preamble) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_pinned_tiling2Single_obs_sound_bits_124 h.hpre h.hS1 h.hM0 h.LO h.hdec h.hsys h.hkc
  refine ⟨{ verifyM := vO, computes := hvO, sound := ?_ }⟩
  intro A adv Q W hQ hW output
  dsimp only [outerPinnedImportedSpec, ThreeStageOuterSpec.withStmt]
  refine le_trans ?_ (hObs A adv Q W hQ hW output)
  exact prob_mono (fun out l hE =>
    ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
      h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _

/-- Option B strict pinned multi-arity hop
(`CompressWrapNarrowHop.toBound_mixedStrictPinnedMultiArity`): hops 2 and 3 of the shipped
ladder. -/
theorem mixedStrictPinned_nonempty (h : CompressWrapMixedStrictPinnedHop) :
    Nonempty (PinnedHopPkg h.Pf h.key h.sys h.T fun cp =>
      OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (pinnedBatchOf cp.2).batch.preamble) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_pinned_tiling2Mixed_obs_sound_bits_124
      h.hpre h.hS1 h.hM0 h.hrej h.LO h.hdec h.hsys h.hkc
  refine ⟨{ verifyM := vO, computes := hvO, sound := ?_ }⟩
  intro A adv Q W hQ hW output
  dsimp only [outerPinnedImportedSpec, ThreeStageOuterSpec.withStmt]
  refine le_trans ?_ (hObs A adv Q W hQ hW output)
  exact prob_mono (fun out l hE =>
    ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
      h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _

/-- Option C transparent terminal hop (`CompressWrapNarrowHop.toBound_singleTransparent`). -/
theorem singleTransparent_nonempty (h : CompressWrapSingleTransparentHop) :
    Nonempty (TransparentHopPkg h.Pf h.key h.sys h.T fun cp =>
      OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Single_obs_sound_bits_124 h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  refine ⟨{ verifyM := vO, computes := hvO, sound := ?_ }⟩
  intro A adv Q W hQ hW output
  dsimp only [outerTransparentImportedSpec, ThreeStageOuterSpec.withStmt]
  refine le_trans ?_ (hObs A adv Q W hQ
    (fun vk => (hW vk).of_le transcriptLoad_v6Single_le_outerHopLoad) output)
  exact prob_mono (fun out l hE =>
    ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
      h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _

/-- Option B strict transparent terminal hop
(`CompressWrapNarrowHop.toBound_mixedStrictTransparent`): hop 4 of the shipped ladder at a
transparent profile. -/
theorem mixedStrictTransparent_nonempty (h : CompressWrapMixedStrictTransparentHop) :
    Nonempty (TransparentHopPkg h.Pf h.key h.sys h.T fun cp =>
      OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124
      h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  refine ⟨{ verifyM := vO, computes := hvO, sound := ?_ }⟩
  intro A adv Q W hQ hW output
  dsimp only [outerTransparentImportedSpec, ThreeStageOuterSpec.withStmt]
  refine le_trans ?_ (hObs A adv Q W hQ
    (fun vk => (hW vk).of_le transcriptLoad_v6Single_le_outerHopLoad) output)
  exact prob_mono (fun out l hE =>
    ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
      h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _

/-- Option C hiding terminal hop (`CompressWrapNarrowHop.toBound_singleZkPinnedVk`). -/
theorem singleZk_nonempty (h : CompressWrapSingleZkPinnedVkHop) :
    Nonempty (ZkHopPkg (fun Pf => outerProfile true h.profile = some Pf) h.key h.sys h.T fun cp =>
      OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble) :=
    by
  obtain ⟨Pf, hP, -, vO, hvO, hObs⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7
      h.LO h.hacc h.hk h.hdec h.hsys h.hT h.hRoot
  refine ⟨{ Pf := Pf, hPf := hP, verifyM := vO, computes := hvO, sound := ?_ }⟩
  intro A adv Q hQ output
  dsimp only [outerZkImportedSpec, ThreeStageOuterSpec.withStmt]
  refine le_trans ?_ (hObs A adv Q hQ output)
  exact prob_mono (fun out l hE =>
    ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
      h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _

/-- Option B strict hiding terminal hop
(`CompressWrapNarrowHop.toBound_mixedStrictZkPinnedVk`): hop 4 of the shipped ladder at a hiding
profile. -/
theorem mixedStrictZk_nonempty (h : CompressWrapMixedStrictZkPinnedVkHop) :
    Nonempty (ZkHopPkg (fun Pf => outerProfileStrict true h.profile = some Pf) h.key h.sys h.T
      fun cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble) :=
    by
  obtain ⟨Pf, hP, -, vO, hvO, hObs⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7
      h.LO h.hacc h.hk h.hdec h.hsys h.hT h.hRoot
  refine ⟨{ Pf := Pf, hPf := hP, verifyM := vO, computes := hvO, sound := ?_ }⟩
  intro A adv Q hQ output
  dsimp only [outerZkImportedSpec, ThreeStageOuterSpec.withStmt]
  refine le_trans ?_ (hObs A adv Q hQ output)
  exact prob_mono (fun out l hE =>
    ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
      h.prep h.prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _

/-- The package of a wide pinned hop. -/
noncomputable def widePkg (h : CompressWrapWidePinnedHop) :=
  Classical.choice (wide_nonempty h)

/-- The package of an Option C pinned multi-arity hop. -/
noncomputable def singlePinnedPkg (h : CompressWrapSinglePinnedHop) :=
  Classical.choice (singlePinned_nonempty h)

/-- The package of an Option B strict pinned multi-arity hop. -/
noncomputable def mixedStrictPinnedPkg (h : CompressWrapMixedStrictPinnedHop) :=
  Classical.choice (mixedStrictPinned_nonempty h)

/-- The package of an Option C transparent terminal hop. -/
noncomputable def singleTransparentPkg (h : CompressWrapSingleTransparentHop) :=
  Classical.choice (singleTransparent_nonempty h)

/-- The package of an Option B strict transparent terminal hop. -/
noncomputable def mixedStrictTransparentPkg (h : CompressWrapMixedStrictTransparentHop) :=
  Classical.choice (mixedStrictTransparent_nonempty h)

/-- The package of an Option C hiding terminal hop. -/
noncomputable def singleZkPkg (h : CompressWrapSingleZkPinnedVkHop) :=
  Classical.choice (singleZk_nonempty h)

/-- The package of an Option B strict hiding terminal hop. -/
noncomputable def mixedStrictZkPkg (h : CompressWrapMixedStrictZkPinnedVkHop) :=
  Classical.choice (mixedStrictZk_nonempty h)

/-! ## The bound of every hop, with its specification as data -/

/-- **The bound of a narrow hop, as data**: `CompressWrapNarrowHop.toBound` with the specification
kept (`(narrowBound h).spec` is the package's specification of `h`'s constructor). -/
noncomputable def narrowBound : (h : CompressWrapNarrowHop) → CompressWrapNarrowHop.Bound h
  | .singleTransparent h =>
    { spec := (singleTransparentPkg h).spec
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      sound_124_of_transparent := fun _ => (singleTransparentPkg h).sound
      sound_123_7 := fun A adv Q W hQ hW output =>
        le_trans ((singleTransparentPkg h).sound A adv Q W hQ hW output)
          (div_pow124_le_rpow123_7_spec (Nat.cast_nonneg _)) }
  | .mixedStrictTransparent h =>
    { spec := (mixedStrictTransparentPkg h).spec
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      sound_124_of_transparent := fun _ => (mixedStrictTransparentPkg h).sound
      sound_123_7 := fun A adv Q W hQ hW output =>
        le_trans ((mixedStrictTransparentPkg h).sound A adv Q W hQ hW output)
          (div_pow124_le_rpow123_7_spec (Nat.cast_nonneg _)) }
  | .singleZkPinnedVk h =>
    { spec := (singleZkPkg h).spec
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      sound_124_of_transparent := fun ht => by
        simp [CompressWrapNarrowHop.isTransparent] at ht
      sound_123_7 := fun A adv Q _ hQ _ output => by
        dsimp only [CompressWrapNarrowHop.setupQueries, CompressWrapNarrowHop.verifyQueries,
          CompressWrapNarrowHop.isTransparent]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact (singleZkPkg h).sound A adv Q hQ output }
  | .mixedStrictZkPinnedVk h =>
    { spec := (mixedStrictZkPkg h).spec
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      sound_124_of_transparent := fun ht => by
        simp [CompressWrapNarrowHop.isTransparent] at ht
      sound_123_7 := fun A adv Q _ hQ _ output => by
        dsimp only [CompressWrapNarrowHop.setupQueries, CompressWrapNarrowHop.verifyQueries,
          CompressWrapNarrowHop.isTransparent]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact (mixedStrictZkPkg h).sound A adv Q hQ output }
  | .singlePinnedMultiArity h =>
    { spec := (singlePinnedPkg h).spec
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      sound_124_of_transparent := fun _ => (singlePinnedPkg h).sound
      sound_123_7 := fun A adv Q W hQ hW output =>
        le_trans ((singlePinnedPkg h).sound A adv Q W hQ hW output)
          (div_pow124_le_rpow123_7_spec (Nat.cast_nonneg _)) }
  | .mixedStrictPinnedMultiArity h =>
    { spec := (mixedStrictPinnedPkg h).spec
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      sound_124_of_transparent := fun _ => (mixedStrictPinnedPkg h).sound
      sound_123_7 := fun A adv Q W hQ hW output =>
        le_trans ((mixedStrictPinnedPkg h).sound A adv Q W hQ hW output)
          (div_pow124_le_rpow123_7_spec (Nat.cast_nonneg _)) }

/-- **The bound of a ladder hop, as data**: `LadderHop.toBound` with the specification kept. -/
noncomputable def ladderBound : (h : LadderHop) → LadderHop.Bound h
  | .wide h =>
    { spec := (widePkg h).spec
      setupQ_eq := rfl
      verifyQ_eq := rfl
      stmt_eq := rfl
      sound_124_of_transparent := fun _ => (widePkg h).sound
      sound_123_7 := fun A adv Q W hQ hW output =>
        le_trans ((widePkg h).sound A adv Q W hQ hW output)
          (div_pow124_le_rpow123_7_spec (Nat.cast_nonneg _)) }
  | .stated h =>
    { spec := h.spec
      setupQ_eq := h.setupQ_eq
      verifyQ_eq := h.verifyQ_eq
      stmt_eq := h.stmt_eq
      sound_124_of_transparent := h.sound_124_of_transparent
      sound_123_7 := h.sound_123_7 }
  | .narrow h =>
    { spec := (narrowBound h).spec
      setupQ_eq := (narrowBound h).setupQ_eq
      verifyQ_eq := (narrowBound h).verifyQ_eq
      stmt_eq := (narrowBound h).stmt_eq
      sound_124_of_transparent := (narrowBound h).sound_124_of_transparent
      sound_123_7 := (narrowBound h).sound_123_7 }

end Refine.EndToEnd.LadderSpecE2E

namespace Refine.EndToEnd.WideFirstHopMultiHopE2E.LadderHop

open Refine.EndToEnd.LadderSpecE2E

/-- **The outer specification of a ladder hop**: its key generation, key encoding, attempt,
verifier computation, acceptance predicate and statement. `LadderHop.spec (.stated h) = h.spec`;
for the other constructors see `LadderSpecE2E.spec_wide`, `spec_mixedStrictPinned`,
`spec_mixedStrictTransparent`, `spec_mixedStrictZk` and the three Option C lemmas. -/
noncomputable def spec (h : LadderHop) : ThreeStageOuterSpec Digest h.AttO :=
  (ladderBound h).spec

theorem spec_setupQ (h : LadderHop) : h.spec.queryBoundSetupO = h.setupQueries :=
  (ladderBound h).setupQ_eq

theorem spec_verifyQ (h : LadderHop) : h.spec.queryBoundVerifyO = h.verifyQueries :=
  (ladderBound h).verifyQ_eq

theorem spec_stmt (h : LadderHop) :
    h.spec.OuterStmt = fun _ cp => h.Stmt (h.preambleOf cp) :=
  (ladderBound h).stmt_eq

/-- The specification of a stated hop is its field. -/
theorem spec_stated (h : WideStatedHop) : (LadderHop.stated h).spec = h.spec := rfl

end Refine.EndToEnd.WideFirstHopMultiHopE2E.LadderHop

namespace Refine.EndToEnd.LadderSpecE2E

/-! ## What the specification of each ladder hop is -/

/-- **The specification of a wide pinned hop.** -/
theorem spec_wide (h : CompressWrapWidePinnedHop) :
    IsPinnedHopSpec (LadderHop.wide h).spec h.Pf h.key h.sys h.T (fun cp =>
      OuterWideCompressWrapMirrorLenientHolds h.idx (pinnedBatchOf cp.2).batch.preamble) :=
  (widePkg h).isSpec

/-- **The specification of an Option C pinned tiling2 hop.** -/
theorem spec_singlePinned (h : CompressWrapSinglePinnedHop) :
    IsPinnedHopSpec (LadderHop.narrow (.singlePinnedMultiArity h)).spec h.Pf h.key h.sys h.T
      (fun cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (pinnedBatchOf cp.2).batch.preamble) :=
  (singlePinnedPkg h).isSpec

/-- **The specification of an Option B strict pinned tiling2 hop** (hops 2 and 3 of the shipped
ladder): key generation from the hop's fixed traces, the hop's key with the generated root, a
computation of the pinned fixed check, and acceptance by `h.Pf.verifyBytesPinnedOf` with no
messages. -/
theorem spec_mixedStrictPinned (h : CompressWrapMixedStrictPinnedHop) :
    IsPinnedHopSpec (LadderHop.narrow (.mixedStrictPinnedMultiArity h)).spec h.Pf h.key h.sys h.T
      (fun cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (pinnedBatchOf cp.2).batch.preamble) :=
  (mixedStrictPinnedPkg h).isSpec

/-- **The specification of an Option C transparent terminal hop.** -/
theorem spec_singleTransparent (h : CompressWrapSingleTransparentHop) :
    IsTransparentHopSpec (LadderHop.narrow (.singleTransparent h)).spec h.Pf h.key h.sys h.T
      (fun cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble) :=
  (singleTransparentPkg h).isSpec

/-- **The specification of an Option B strict transparent terminal hop** (hop 4 of the shipped
ladder at a transparent profile): acceptance by `h.Pf.verifyCompactSingleBytesOf`, where
`outerProfileStrict false h.profile = some h.Pf` (the hop's field `hP`). -/
theorem spec_mixedStrictTransparent (h : CompressWrapMixedStrictTransparentHop) :
    IsTransparentHopSpec (LadderHop.narrow (.mixedStrictTransparent h)).spec h.Pf h.key h.sys h.T
      (fun cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
        (compactSingleOf (keyWith h.key default).compactShape cp.1 cp.2).preamble) :=
  (mixedStrictTransparentPkg h).isSpec

/-- **The specification of an Option C hiding terminal hop**, at the profile of the hop's profile
name. -/
theorem spec_singleZk (h : CompressWrapSingleZkPinnedVkHop) :
    ∃ Pf, outerProfile true h.profile = some Pf ∧
      IsZkHopSpec (LadderHop.narrow (.singleZkPinnedVk h)).spec Pf h.key h.sys h.T
        (fun cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
          (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble) :=
  ⟨(singleZkPkg h).Pf, (singleZkPkg h).hPf, (singleZkPkg h).isSpec⟩

/-- **The specification of an Option B strict hiding terminal hop** (hop 4 of the shipped ladder at
a hiding profile): acceptance by `Pf.verifyCompactZkBytesOf` at the profile
`outerProfileStrict true h.profile = some Pf`. -/
theorem spec_mixedStrictZk (h : CompressWrapMixedStrictZkPinnedVkHop) :
    ∃ Pf, outerProfileStrict true h.profile = some Pf ∧
      IsZkHopSpec (LadderHop.narrow (.mixedStrictZkPinnedVk h)).spec Pf h.key h.sys h.T
        (fun cp => OuterTiling2CompressWrapMirrorLenientHolds h.extName h.LO.base
          (compactZkSingleOf (KeygenZk.zkKeyWith h.key default).compactShape cp.1 cp.2).preamble) :=
  ⟨(mixedStrictZkPkg h).Pf, (mixedStrictZkPkg h).hPf, (mixedStrictZkPkg h).isSpec⟩

/-! ## The conclusions, with the specifications a parameter -/

/-- **The heterogeneous three-stage conclusion over a ladder, for given hop specifications**:
the text of `LadderHeterogeneousPcdConclusion` with `specs` a parameter instead of an existential.
The experiment is `multiHopJointExp … specs …`: the two inner key setups, every `(specs i).setupO`,
the adversary on the inner keys and on every `(specs i).vkBytesO`, every `(specs i).verifyO` on
`(specs i).attemptO` of hop `i`'s output, and the inner verifier, on one oracle. The event is
"every `(specs i).OuterAccepts` holds of hop `i`'s output on the final log, the inner verifier
accepts, and the mirror statements of the ladder fail or the inner statement fails". The
assumption (`ChildKnowledgeAfter` with free `κ`), the per-hop cost accounting and the three bounds
are those of `LadderHeterogeneousPcdConclusion`. The inner verifier computations `vA`, `vV` stay
existential: each is fixed against every oracle by its `ComputesByteVerifier`. -/
def LadderSpecPcdConclusion
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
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
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q : ℕ) (WO : Fin (m + 1) → ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ j p, (adv p).QueryCost (hops j).load (WO j)) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            (if (hops j).isTransparent then
              (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * (hops j).loadCap + WO j
            else 0) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ LadderMirrorHolds hops
                  (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
                InnerFails ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- The cost of the adversary of hop `j` under a load bounded by `cap` (a copy of the private
lemma of `WideFirstHopMultiHopE2E.lean`). -/
private theorem multiHopOuterAdv_queryCost_load_spec {m : ℕ} {KAV A : Type}
    {AttO : Fin (m + 1) → Type} (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {load : DomainSep.KeyedInput → ℕ} {cap : ℕ} (hcap : ∀ x, load x ≤ cap)
    {adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost load WO) (vkj : ByteArray) :
    (multiHopOuterAdv j setupAV specs adv vkj).QueryCost load
      ((NSAV + ∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) * cap + WO) := by
  unfold multiHopOuterAdv
  have hRest := (runFinComp_queryBound (fun i : Fin m =>
    (specs (j.succAbove i)).setupO_queryBound)).queryCost hcap
  refine ((hSAV.queryCost hcap).bind fun kAV =>
    hRest.bind fun ksRest =>
      (hWO _).bind fun _ => queryCost_pure _ 0).mono ?_
  rw [Nat.add_mul]
  omega

/-- The union bound of the joint experiment from the per-hop bounds (a copy of the private lemma
of `WideFirstHopMultiHopE2E.lean`). -/
private theorem ladder_prob_union_of_perHop_spec
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    (bounds : (i : Fin (m + 1)) → LadderHop.Bound (hops i))
    {KAV A Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (adv : KAV × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin (m + 1)) → KAV × A → ByteArray × ByteArray)
    (verI : RomVerifier ByteAns Node)
    (rootI : KAV × (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → Node)
    (BadI : Node → Log ByteAns → Prop)
    {denom innerBound : ℝ} {workHop : Fin (m + 1) → ℝ}
    (hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j setupAV (fun i => (bounds i).spec) adv
              ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / denom)
    (hInnerProb :
      prob (fun r l => r.2 = true ∧ BadI (rootI r.1) l)
        (experiment verI
          (afterSetup setupAV (multiHopInnerAdv (fun i => (bounds i).spec) adv hopOut))
          rootI) [] ≤ innerBound) :
    prob (fun out l =>
        (∀ i : Fin (m + 1),
          (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
        out.2 = true ∧
        (¬ LadderMirrorHolds hops
            (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
          BadI (rootI out.1) l))
      (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] ≤
    (∑ j : Fin (m + 1), workHop j) / denom + innerBound := by
  have hOuterSum :
      (∑ j : Fin (m + 1),
        prob (fun out l =>
            (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
            ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
          (byteExperiment (bounds j).spec.verifyO
            ((bounds j).spec.setupO.bind fun kj =>
              (multiHopOuterAdv j setupAV (fun i => (bounds i).spec) adv
                ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
            (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) []) ≤
      (∑ j : Fin (m + 1), workHop j) / denom := by
    calc _ ≤ ∑ j : Fin (m + 1), workHop j / denom := Finset.sum_le_sum fun j _ => hPerHop j
      _ = (∑ j : Fin (m + 1), workHop j) / denom := (Finset.sum_div _ _ _).symm
  have hNotChain : ∀ (ks : Fin (m + 1) → Digest) (kAV : KAV) (a : A),
      ¬ LadderMirrorHolds hops (fun i => (hops i).preambleOf (hopOut i (kAV, a))) →
      ∃ j : Fin (m + 1), ¬ (bounds j).spec.OuterStmt (ks j) (hopOut j (kAV, a)) := by
    intro ks kAV a hNot
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hNot
    refine ⟨j, ?_⟩
    rw [(bounds j).stmt_eq]
    exact hj
  have hMono :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ LadderMirrorHolds hops
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            BadI (rootI out.1) l))
        (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] ≤
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ j : Fin (m + 1),
              ¬ (bounds j).spec.OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2))) ∨
            BadI (rootI out.1) l))
        (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] :=
    prob_mono (fun out l ⟨hAcc, hOkI, hOr⟩ =>
      ⟨hAcc, hOkI, hOr.imp (hNotChain _ _ _) id⟩) _ _
  have hU := prob_multiHopJoint_union_le
    setupAV (fun i => (bounds i).spec) adv hopOut verI rootI BadI
  exact (hMono.trans hU).trans (add_le_add hOuterSum hInnerProb)

/-- **The combinator, for the specifications of any per-hop bounds**: the proof of
`ladder_threeStage_multihop_heterogeneous_pcd_compose` with the bounds a parameter, so that the
conclusion names their specifications. -/
theorem ladder_spec_pcd_compose_of_bounds
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    (bounds : (i : Fin (m + 1)) → LadderHop.Bound (hops i))
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderSpecPcdConclusion hops (fun i => (bounds i).spec) kA TA sysA kV TV sysV idxV rowCap
      AggrRel InnerFails := by
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  show LadderSpecPcdConclusion hops specs kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WO hQ hWO hopOut rootI
    hCl WI hWI d NS NTO NVO Q_in W_in workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
        (multiHopInnerAdv specs adv hopOut) rootI := by
    have hL := multiHopInnerAdv_loadBounded specs (aiurProfile kA) (aiurProfile kV) hWI hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  have hInnerQB : ∀ k, (multiHopInnerAdv specs adv hopOut k).QueryBound Q_in := by
    intro k
    have hB := multiHopInnerAdv_queryBound specs hQ hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
      (multiHopInnerAdv specs adv hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / (2 : ℝ) ^ (123.7 : ℝ) := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hQ_j := multiHopOuterAdv_queryBound j hNS_QB specs hQ
    have hW_j := multiHopOuterAdv_queryCost_load_spec j hNS_QB specs (hops j).load_le (hWO j)
    rw [hRestEq] at hQ_j hW_j
    have hB := (bounds j).sound_123_7 ((Digest × Digest) × A)
      (multiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specs adv)
      (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)
      ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * (hops j).loadCap + WO j)
      hQ_j hW_j (hopOut j)
    have hSumJ : (hops j).setupQueries + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hHead :
        (hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q) =
          NTO + NS + Q := by
      omega
    have hWorkEq :
        ((hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)) +
          (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * (hops j).loadCap + WO j
          else 0) =
        (NTO + NS + Q) + (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * (hops j).loadCap + WO j
          else 0) := by
      rw [hHead]
    simpa only [workHop, hWorkEq] using hB
  have hUnion := (ladder_prob_union_of_perHop_spec hops bounds
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    adv hopOut R.verifier rootI (InnerFails ch · d ·) hPerHop hInnerProb).trans_eq
    (add_assoc _ _ _).symm
  have hWorkO_nn : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le hWorkO_nn
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **The heterogeneous three-stage combinator over a ladder, with the specifications exposed.**
For every ladder `hops` (wide pinned, stated and narrow hops in any positions) the conclusion
holds of the hops' own specifications `fun i => (hops i).spec`: no specification is bound
existentially. Same adversary model, same named assumption (`ChildKnowledgeAfter`, inside the
conclusion), same bounds as `ladder_threeStage_multihop_heterogeneous_pcd_compose`. -/
theorem ladder_spec_threeStage_multihop_heterogeneous_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderSpecPcdConclusion hops (fun i => (hops i).spec) kA TA sysA kV TV sysV idxV rowCap
      AggrRel InnerFails :=
  ladder_spec_pcd_compose_of_bounds hops (fun i => ladderBound (hops i)) hInner

/-- **Forgetting the specifications**: the conclusion at the hops' specifications gives
`LadderHeterogeneousPcdConclusion`, whose specifications are existential. -/
theorem ladderHeterogeneous_of_spec_conclusion
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (h : LadderSpecPcdConclusion hops (fun i => (hops i).spec) kA TA sysA kV TV sysV idxV rowCap
      AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel
      InnerFails := by
  obtain ⟨vA, hvA, vV, hvV, hBody⟩ := h
  exact ⟨fun i => (hops i).spec, vA, hvA, vV, hvV,
    fun i => ⟨(hops i).spec_setupQ, (hops i).spec_verifyQ, (hops i).spec_stmt⟩, hBody⟩

/-! ## The live event -/

/-- **The heterogeneous three-stage conclusion over a ladder with a live event, for given hop
specifications**: the text of `LadderLivePcdConclusion` with `specs` a parameter instead of an
existential. Experiment, assumption, accounting and bounds are those of
`LadderSpecPcdConclusion`; the mirror failure of its event is replaced by
`Live … ∧ ¬ Unchained …`. -/
def LadderSpecLivePcdConclusion
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (RS : Type)
    (Live : (Fin (m + 1) → ByteArray × ByteArray) → (Fin m → OuterHopPin) →
      (Fin (m + 1) → ByteArray) → (Fin (m + 1) → ByteArray) → RS → Prop)
    (Unchained : (Fin m → OuterHopPin) → (Fin (m + 1) → ByteArray) →
      (Fin (m + 1) → ByteArray) → Prop) :
    Prop :=
  ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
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
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q : ℕ) (WO : Fin (m + 1) → ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ j p, (adv p).QueryCost (hops j).load (WO j)) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ (pins : (Digest × Digest) × A → Fin m → OuterHopPin)
          (vkDig cb : (Digest × Digest) × A → Fin (m + 1) → ByteArray)
          (rootSpec : (Digest × Digest) × A → RS)
          (d : ℕ),
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            (if (hops j).isTransparent then
              (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * (hops j).loadCap + WO j
            else 0) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              let x := (out.1.1, out.1.2.1.2)
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i x) l) ∧
              out.2 = true ∧
              Live (fun i => hopOut i x) (pins x) (vkDig x) (cb x) (rootSpec x) ∧
              (¬ Unchained (pins x) (vkDig x) (cb x) ∨
                InnerFails ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **A deterministic consequence of the mirror statements, inside the event, for given hop
specifications**: `ladder_live_of_threeStage_heterogeneous_conclusion` with `specs` a parameter. -/
theorem ladder_specLive_of_spec_conclusion
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    {specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {RS : Type}
    {Live : (Fin (m + 1) → ByteArray × ByteArray) → (Fin m → OuterHopPin) →
      (Fin (m + 1) → ByteArray) → (Fin (m + 1) → ByteArray) → RS → Prop}
    {Unchained : (Fin m → OuterHopPin) → (Fin (m + 1) → ByteArray) →
      (Fin (m + 1) → ByteArray) → Prop}
    (hSound : ∀ (cps : Fin (m + 1) → ByteArray × ByteArray) (pins : Fin m → OuterHopPin)
      (vkDig cb : Fin (m + 1) → ByteArray) (rs : RS),
      LadderMirrorHolds hops (fun i => (hops i).preambleOf (cps i)) →
      Live cps pins vkDig cb rs → Unchained pins vkDig cb)
    (hConc : LadderSpecPcdConclusion hops specs kA TA sysA kV TV sysV idxV rowCap AggrRel
      InnerFails) :
    LadderSpecLivePcdConclusion hops specs kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
      RS Live Unchained := by
  obtain ⟨vA, hvA, vV, hvV, hBody⟩ := hConc
  unfold LadderSpecLivePcdConclusion
  refine ⟨vA, hvA, vV, hvV,
    fun preparedA argsOf execChildren children calls Class κ hCK A adv Q WO hQ hWO
        hopOut rootI hClass WI hWI pins vkDig cb rootSpec d => ?_⟩
  obtain ⟨Valid, ch, hValid, hChGood, hChVm, hp1, hp2, hp3⟩ :=
    hBody preparedA argsOf execChildren children calls Class κ hCK A adv Q WO hQ hWO
      hopOut rootI hClass WI hWI d
  have hMono :
      prob (fun out l =>
          let x := (out.1.1, out.1.2.1.2)
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i x) l) ∧
          out.2 = true ∧
          Live (fun i => hopOut i x) (pins x) (vkDig x) (cb x) (rootSpec x) ∧
          (¬ Unchained (pins x) (vkDig x) (cb x) ∨
            InnerFails ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut
          (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls).verifier rootI) [] ≤
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ LadderMirrorHolds hops
              (fun i => (hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            InnerFails ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut
          (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls).verifier rootI) [] :=
    prob_mono
      (fun out l ⟨hAcc, hOkI, hLive, hBad⟩ =>
        ⟨hAcc, hOkI, hBad.imp_left fun hNotUnchained hMir =>
          hNotUnchained
            (hSound (fun i => hopOut i (out.1.1, out.1.2.1.2)) _ _ _ _ hMir hLive)⟩)
      _ _
  exact ⟨Valid, ch, hValid, hChGood, hChVm, hMono.trans hp1, hMono.trans hp2, hMono.trans hp3⟩

/-- **Forgetting the specifications, live event**: the live conclusion at the hops'
specifications gives `LadderLivePcdConclusion`, whose specifications are existential. -/
theorem ladderLive_of_specLive_conclusion
    {m : ℕ} (hops : Fin (m + 1) → LadderHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {RS : Type}
    {Live : (Fin (m + 1) → ByteArray × ByteArray) → (Fin m → OuterHopPin) →
      (Fin (m + 1) → ByteArray) → (Fin (m + 1) → ByteArray) → RS → Prop}
    {Unchained : (Fin m → OuterHopPin) → (Fin (m + 1) → ByteArray) →
      (Fin (m + 1) → ByteArray) → Prop}
    (h : LadderSpecLivePcdConclusion hops (fun i => (hops i).spec) kA TA sysA kV TV sysV idxV
      rowCap AggrRel InnerFails RS Live Unchained) :
    LadderLivePcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
      RS Live Unchained := by
  obtain ⟨vA, hvA, vV, hvV, hBody⟩ := h
  exact ⟨fun i => (hops i).spec, vA, hvA, vV, hvV,
    fun i => ⟨(hops i).spec_setupQ, (hops i).spec_verifyQ, (hops i).spec_stmt⟩, hBody⟩

/-- **The three-stage conclusion with the live event and the specifications exposed, on a ladder
whose first hop has the wide claim, followed by `m + 1` shipped hops.** The first hop is any
`LadderHop` with `wideIdx? = some idx0` (a `WideStatedHop` given by its own per-hop soundness is
the slot for the segmented hop 1 of the shipped ladder). In the joint experiment of the hops' own
specifications `(firstLadder h0 tail i).spec`, the event "every hop's proof is accepted by its
specification, the inner verifier accepts, `WideFirstLiveOuterClaimHolds` holds of the hop
proofs, and `WideFirstLiveOuterClaimUnchained` fails or the inner statement fails" has the
stated probability bound. -/
theorem first_spec_threeStage_multihop_liveOuterClaim_pcd_compose
    {m : ℕ} (h0 : LadderHop) {idx0 : ℕ} (hw : h0.wideIdx? = some idx0)
    (tail : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderSpecLivePcdConclusion (firstLadder h0 tail) (fun i => (firstLadder h0 tail i).spec)
      kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
      ((i : Fin (m + 1)) → Tiling2RootSpec (tail i).toCompressWrapNarrowHop.base)
      (WideFirstLiveOuterClaimHolds h0.vkBytes idx0 tail)
      (WideFirstLiveOuterClaimUnchained h0.vkBytes tail) :=
  ladder_specLive_of_spec_conclusion (firstLadder h0 tail)
    (fun cps pins vkDig cb R hMir hLive =>
      wideFirst_outerClaim_multihop_chain_sound h0 hw tail cps hMir pins vkDig cb R hLive)
    (ladder_spec_threeStage_multihop_heterogeneous_pcd_compose (firstLadder h0 tail) hInner)

/-- **The three-stage conclusion with the live event and the specifications exposed, on a
four-hop ladder whose first hop has the wide claim** (first hop, tiling2, tiling2, outer): the
shape of the shipped ladder, for any first hop `h1` with `wideIdx? = some idx1`. The four
specifications are `h1.spec` (`firstLadder_zero`; for `h1 = .stated h` the field `h.spec`) and
those of the three tiling2 hops (`firstLadder_succ`, then `spec_mixedStrictPinned` for an
Option B pinned hop and `spec_mixedStrictTransparent` or `spec_mixedStrictZk` for the terminal
one). -/
theorem first_spec_threeStage_4hop_liveOuterClaim_pcd_compose
    (h1 : LadderHop) {idx1 : ℕ} (hw : h1.wideIdx? = some idx1)
    (h2 h3 : ShippedPinnedHop) (h4 : ShippedNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderSpecLivePcdConclusion
      (firstLadder (m := 2) h1
        ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4])
      (fun i => (firstLadder (m := 2) h1
        ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4] i).spec)
      kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
      ((i : Fin 3) → Tiling2RootSpec
        ((![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4] :
          Fin 3 → ShippedMultiHop) i).toCompressWrapNarrowHop.base)
      (WideFirstLiveOuterClaimHolds h1.vkBytes idx1
        ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4])
      (WideFirstLiveOuterClaimUnchained h1.vkBytes
        ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4]) :=
  first_spec_threeStage_multihop_liveOuterClaim_pcd_compose (m := 2) h1 hw
    ![.pinnedIntermediate h2, .pinnedIntermediate h3, .terminalUnpinned h4] hInner

/-! ## Axiom fences -/

/-- info: 'Refine.EndToEnd.WideFirstHopMultiHopE2E.LadderHop.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LadderHop.spec

/-- info: 'Refine.EndToEnd.LadderSpecE2E.spec_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spec_wide

/-- info: 'Refine.EndToEnd.LadderSpecE2E.spec_mixedStrictPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spec_mixedStrictPinned

/-- info: 'Refine.EndToEnd.LadderSpecE2E.spec_mixedStrictTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spec_mixedStrictTransparent

/-- info: 'Refine.EndToEnd.LadderSpecE2E.spec_mixedStrictZk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spec_mixedStrictZk

/-- info: 'Refine.EndToEnd.LadderSpecE2E.ladder_spec_threeStage_multihop_heterogeneous_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladder_spec_threeStage_multihop_heterogeneous_pcd_compose

/-- info: 'Refine.EndToEnd.LadderSpecE2E.ladderLive_of_specLive_conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ladderLive_of_specLive_conclusion

/-- info: 'Refine.EndToEnd.LadderSpecE2E.first_spec_threeStage_4hop_liveOuterClaim_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_spec_threeStage_4hop_liveOuterClaim_pcd_compose

end Refine.EndToEnd.LadderSpecE2E
