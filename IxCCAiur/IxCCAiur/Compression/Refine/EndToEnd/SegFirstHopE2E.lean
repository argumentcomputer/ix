import IxCCAiur.Compression.Refine.EndToEnd.ShippedWideFirstHopE2E
import Ix.Cert.ProgramBridge.SegOuterPinnedSourceSound

/-!
# The shipped first hop as a stated hop: a segmented batch (`Refine.EndToEnd.SegFirstHopE2E`)

Hop 1 of the shipped `lean-tiling2-v1` ladder proves `CompressWrap::verify_root` as a SEGMENTED
BATCH at the compact multi-arity FRI profile, and hop 2 checks it with the pinned batch verifier,
which reads the `MEMSEG` boundary messages from the proof and admits from one to `2 ^ 16` shards.
`CompressWrapWidePinnedHop` is the one-shard hop with no messages and the unsegmented `OuterLink`;
the slot for any other first hop with the wide claim is `WideStatedHop`
(`WideFirstHopMultiHopE2E`). This file fills that slot from
`Ix.Cert.ProgramBridge.segOuterVerify_pinned_source_sound_bits_124`:

* `segOuterPinnedImportedSpec`: the outer specification of a pinned multi-arity batch hop. It is
  `outerPinnedImportedSpec` with another acceptance predicate: the pinned byte verifier accepts
  the proof with the messages the proof carries (`Pinned.proofMessagesBytes`), and the decoded
  preamble passes Ix's message and row policies (`segPreamblePolicyOk`);
* `CompressWrapSegPinnedHop`: the fields of `CompressWrapWidePinnedHop` with `hS16` (at most
  `2 ^ 16` shards) in place of `hS1`, without `hM0`, and with a `SegOuterLink`;
* `CompressWrapSegPinnedHop.toStated`: its `WideStatedHop`, transparent, with the load
  `transcriptLoad .v6Batch (S + 1)` and the cap `S + 1`, `S` the shard bound of the profile, and
  the 124-bit bound of `sound_124`;
* `ShippedSegPinnedHop`: the hop at the shipped program, with the Boolean `hret` in place of the
  mirror provider, as `ShippedWidePinnedHop`.

The verifier of the specification is chosen (`Classical.choose`) from the existence statement of
the per-hop theorem, as the specification is data of a `WideStatedHop`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.SegFirstHopE2E

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey PinnedBatch)
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.WideFirstHopMultiHopE2E
open Refine.EndToEnd.ShippedWideFirstHopE2E

/-! ## The outer specification of a pinned multi-arity batch hop -/

/-- **The outer specification of a pinned multi-arity batch hop** (`stage1Pinning = true`,
`key.toPinnedSystem = some sysO`, any shard bound): `outerPinnedImportedSpec` with acceptance at
the messages the proof carries and under Ix's message and row policies. -/
noncomputable def segOuterPinnedImportedSpec (P : Profile) (kO : Key)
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
    (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyBytesPinnedOf G (encodeKey (keyWith kO dO)) cp.1
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes cp.2) cp.2 = true) ∧
    segPreamblePolicyOk kO (pinnedBatchOf cp.2).batch.preamble = true
  outerAccepts_dlookup := fun dO cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨⟨G, hG, hacc⟩, hpol⟩
    · exact ⟨⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩, hpol⟩
    · exact ⟨⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩, hpol⟩
  outerAccepts_prefix_anti := fun {dO cp l₁ l₂} hpre ⟨⟨G, hG, hacc⟩, hpol⟩ =>
    ⟨⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩, hpol⟩
  OuterStmt := fun _ cp =>
    BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO TO Goldilocks.toZMod
      P.bounds (pinnedBatchOf cp.2).batch.preamble

/-- The source statement of a segmented outer preamble and the provider give the wide mirror
statement (`outerSourceHolds_to_compressWrap_wide_lenient` for a `SegOuterLink`). -/
theorem segOuterSourceHolds_to_compressWrap_wide_lenient
    {source : Aiur.Generic.Source Fp} {entry : String} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : SegOuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    (prov : WideStatementRootMirrorProvider source entry L.cert.compiled.Retained)
    {pre : BatchPreamble Goldilocks Digest} (h : SegOuterSourceHolds L pre) :
    OuterWideCompressWrapMirrorLenientHolds idx pre := by
  intro reserved stmtDig hclaims
  obtain ⟨value, heap, calls, hobs, -, hfb⟩ := h reserved stmtDig hclaims
  exact prov.refines hobs hfb

/-! ## The hop -/

/-- **A pinned multi-arity batch hop with a segmented link** (`stage1Pinning = true`,
`key.toPinnedSystem = some sys`, `pre ∈ {.balanced, .ultraZk}`, at most `2 ^ 16` shards): the
shape of hop 1 of the shipped ladder. The fields are those of `CompressWrapWidePinnedHop` with
`hS16` in place of `hS1`, without `hM0`, and with a `SegOuterLink` in place of the `OuterLink`. -/
structure CompressWrapSegPinnedHop where
  source : Aiur.Generic.Source Fp
  entry : String
  idx : ℕ
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS16 : Pf.bounds.shards ≤ 2 ^ 16
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : SegOuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
    (tupleWords (widths := [8, 8]))
  prov : WideStatementRootMirrorProvider source entry LO.cert.compiled.Retained
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

namespace CompressWrapSegPinnedHop

/-- The oracle queries of the hop's key setup. -/
noncomputable def setupQueries (h : CompressWrapSegPinnedHop) : ℕ :=
  fixedRootQueries GoldilocksExt3.starkModel h.sys h.T

/-- The oracle queries of the hop's verifier. -/
noncomputable def verifyQueries (h : CompressWrapSegPinnedHop) : ℕ :=
  fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
    ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards

/-- The per-query transcript load of the hop: that of a batch of `S` shards, `S` the shard bound
of the profile. At `S = 1` it is `transcriptLoad .v6Batch 2`, below `outerHopLoad`. -/
def load (h : CompressWrapSegPinnedHop) : DomainSep.KeyedInput → ℕ :=
  transcriptLoad .v6Batch (h.Pf.bounds.shards + 1)

theorem load_le (h : CompressWrapSegPinnedHop) (x : DomainSep.KeyedInput) :
    h.load x ≤ h.Pf.bounds.shards + 1 :=
  transcriptLoad_le .v6Batch _ x

/-- The hop's outer specification for a verifier `verifyM`, with the wide mirror statement. -/
noncomputable def specOf (h : CompressWrapSegPinnedHop)
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedCheckOf h.Pf h.key h.sys h.T)
      (fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) verifyM) :
    ThreeStageOuterSpec Digest (Digest × PinnedBatch) :=
  (segOuterPinnedImportedSpec h.Pf h.key h.sys h.T hvO).withStmt
    (fun _ cp => OuterWideCompressWrapMirrorLenientHolds h.idx
      (pinnedBatchOf cp.2).batch.preamble)

/-- **The 124-bit bound of a specification of the hop**, in the experiment of
`WideStatedHop.sound_124_of_transparent` and under the hop's load. -/
def Sound124 (h : CompressWrapSegPinnedHop)
    (spec : ThreeStageOuterSpec Digest (Digest × PinnedBatch)) : Prop :=
  ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
    (∀ vk, (adv vk).QueryBound Q) →
    (∀ vk, (adv vk).QueryCost h.load W) →
    ∀ output : A → ByteArray × ByteArray,
      prob (fun out l =>
          spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ spec.OuterStmt out.1.1 (output out.1.2))
        (byteExperiment spec.verifyO
          (spec.setupO.bind fun ko => (adv (spec.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => spec.attemptO p.1 (output p.2))) [] ≤
        (((h.setupQueries + Q) + h.verifyQueries + W : ℕ) : ℝ) / 2 ^ 124

/-- **Per-hop discharge for a segmented batch hop**: a verifier computing the hop's check, whose
specification has the 124-bit bound, from `segOuterVerify_pinned_source_sound_bits_124` and the
hop's `WideStatementRootMirrorProvider`. -/
theorem exists_sound (h : CompressWrapSegPinnedHop) :
    ∃ (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedCheckOf h.Pf h.key h.sys h.T)
        (fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
          ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) verifyM),
      h.Sound124 (h.specOf hvO) := by
  obtain ⟨vO, hvO, hObs⟩ :=
    segOuterVerify_pinned_source_sound_bits_124 h.hpre h.hS16 h.LO h.hdec h.hsys h.hkc
  refine ⟨vO, hvO, ?_⟩
  intro A adv Q W hQ hW output
  dsimp only [specOf, segOuterPinnedImportedSpec, ThreeStageOuterSpec.withStmt,
    setupQueries, verifyQueries]
  refine le_trans ?_ (hObs A adv Q W hQ hW
    (fun a => ((output a).1, Ix.Cert.MultiStark.Pinned.proofMessagesBytes (output a).2,
      (output a).2)))
  exact prob_mono (fun out l hE =>
    ⟨hE.1, fun hsrc => hE.2
      (segOuterSourceHolds_to_compressWrap_wide_lenient h.LO h.prov hsrc)⟩) _ _

/-- The hop's verifier: one computing its check with the 124-bit bound (`exists_sound`). -/
noncomputable def verifyM (h : CompressWrapSegPinnedHop) :
    Digest × PinnedBatch → OracleComp ByteAns Bool :=
  Classical.choose h.exists_sound

theorem verifyM_computes (h : CompressWrapSegPinnedHop) :
    ComputesByteVerifier (fixedCheckOf h.Pf h.key h.sys h.T)
      (fixedRootQueries GoldilocksExt3.starkModel h.sys h.T +
        ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) h.verifyM :=
  Classical.choose (Classical.choose_spec h.exists_sound)

/-- **The hop's outer specification**: `segOuterPinnedImportedSpec` at the hop's verifier, with
the wide mirror statement. -/
noncomputable def spec (h : CompressWrapSegPinnedHop) :
    ThreeStageOuterSpec Digest (Digest × PinnedBatch) :=
  h.specOf h.verifyM_computes

/-- **The hop's 124-bit bound.** -/
theorem sound_124 (h : CompressWrapSegPinnedHop) : h.Sound124 h.spec :=
  Classical.choose_spec (Classical.choose_spec h.exists_sound)

/-- **The hop as a stated hop of a ladder**: transparent, with the load of a batch of `S` shards
and the cap `S + 1`, `S` the shard bound of the hop's profile. -/
noncomputable def toStated (h : CompressWrapSegPinnedHop) : WideStatedHop :=
  WideStatedHop.ofSound124 h.idx h.vkBytes h.setupQueries h.verifyQueries h.load
    (h.Pf.bounds.shards + 1) h.load_le h.spec rfl rfl rfl h.sound_124

theorem toStated_idx (h : CompressWrapSegPinnedHop) : h.toStated.idx = h.idx := rfl

theorem toStated_vkBytes (h : CompressWrapSegPinnedHop) : h.toStated.vkBytes = h.vkBytes := rfl

theorem toStated_isTransparent (h : CompressWrapSegPinnedHop) :
    h.toStated.isTransparent = true := rfl

theorem toStated_loadCap (h : CompressWrapSegPinnedHop) :
    h.toStated.loadCap = h.Pf.bounds.shards + 1 := rfl

theorem toStated_load (h : CompressWrapSegPinnedHop) :
    h.toStated.load = transcriptLoad .v6Batch (h.Pf.bounds.shards + 1) := rfl

/-- What the hop's specification accepts: the pinned byte verifier on the proof with the messages
the proof carries, and Ix's message and row policies on the decoded preamble. -/
theorem toStated_outerAccepts (h : CompressWrapSegPinnedHop) (dO : Digest)
    (cp : ByteArray × ByteArray) (l : Log ByteAns) :
    h.toStated.spec.OuterAccepts dO cp l ↔
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        h.Pf.verifyBytesPinnedOf G (encodeKey (keyWith h.key dO)) cp.1
          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes cp.2) cp.2 = true) ∧
      segPreamblePolicyOk h.key (pinnedBatchOf cp.2).batch.preamble = true :=
  Iff.rfl

end CompressWrapSegPinnedHop

/-! ## The hop at the shipped program -/

/-- **The segmented batch hop at the shipped program**: the pinned multi-arity batch hop with the
segmented link of `CompressWrap::verify_root` of `MultiStark.compressWrapProgram`. The fields are
those of `ShippedWidePinnedHop` with `hS16` in place of `hS1`, without `hM0`, and with a
`SegOuterLink`; `hm` and `hret` are unchanged. -/
structure ShippedSegPinnedHop where
  prep : Aiur.Modules.Prepared MultiStark.compressWrapProgram
  hm : MultiStarkSource.WideCW.Matches prep
  idx : ℕ
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS16 : Pf.bounds.shards ≤ 2 ^ 16
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : SegOuterLink prep.environment.source MultiStark.compressWrapEntry key sys T idx
    (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))
  hret : retainedOkB retainedNamesRec LO.cert = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

namespace ShippedSegPinnedHop

/-- The hop package, with the mirror provider proved from `hm` and `hret`
(`wideStatementRootMirrorProvider_of_matches`, which reads the certificate only). -/
def toSegPinnedHop (h : ShippedSegPinnedHop) : CompressWrapSegPinnedHop where
  source := h.prep.environment.source
  entry := MultiStark.compressWrapEntry
  idx := h.idx
  balance := h.balance
  Pf := h.Pf
  pre := h.pre
  hpre := h.hpre
  hS16 := h.hS16
  vkBytes := h.vkBytes
  key := h.key
  sys := h.sys
  T := h.T
  LO := h.LO
  prov := wideStatementRootMirrorProvider_of_matches h.hm h.hret
  hdec := h.hdec
  hsys := h.hsys
  hkc := h.hkc

/-- **The shipped first hop as a stated hop of a ladder.** -/
noncomputable def toStated (h : ShippedSegPinnedHop) : WideStatedHop :=
  h.toSegPinnedHop.toStated

theorem toStated_idx (h : ShippedSegPinnedHop) : h.toStated.idx = h.idx := rfl

theorem toStated_vkBytes (h : ShippedSegPinnedHop) : h.toStated.vkBytes = h.vkBytes := rfl

end ShippedSegPinnedHop

/-! ## Axiom fence -/

/-- info: 'Refine.EndToEnd.SegFirstHopE2E.CompressWrapSegPinnedHop.sound_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSegPinnedHop.sound_124

/-- info: 'Refine.EndToEnd.SegFirstHopE2E.CompressWrapSegPinnedHop.toStated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSegPinnedHop.toStated

/-- info: 'Refine.EndToEnd.SegFirstHopE2E.ShippedSegPinnedHop.toStated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedSegPinnedHop.toStated

end Refine.EndToEnd.SegFirstHopE2E
