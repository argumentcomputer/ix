import Ix.Cert.ProgramBridge.OuterSourceSound
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiBaseTight
import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.TightBoundBits
import CryptixProofs.CertiFRI.P3.BitsDischarge

set_option autoImplicit false

/-! # From a pinned multi-arity outer proof to an execution of a wide entry

The first hop of the shipped `lean-tiling2-v1` shrinker ladder is a WIDE lowering (the outer
lowering of `OuterLink`: `lowerFullSystem` with unsegmented vectorized ROM circuits) of
`CompressWrap::verify_root`, proved at the compact multi-arity FRI profile under a key WITH
stage-1 pinning, and checked by the next hop with the one-shard pinned multi-arity verifier
(`Profile.verifyBytesPinnedOf`). `outerVerify_source_sound` covers a wide link only for a key
WITHOUT stage-1 pinning under the compact single-proof verifier. This file gives the pinned
counterpart, for any source and entry with two `[Field; 8]` parameters:

* `OuterLink.transport`: an outer link read on another system with the same circuits and
  fixed-trace positions, given the three bounds and the two-adicity bound at the new system's
  largest log trace height (a key's pinned and unpinned systems differ only in that height);
* `outerPinnedAccept_facts`: what acceptance by the one-shard pinned multi-arity verifier
  establishes of the decoded proof (one header, no messages, one activity flag per circuit,
  heights those of the fixed traces and at most `2 ^ sys.maxLogDegree`);
* `outerVerify_pinned_source_sound_bits_124`: for a key with stage-1 pinning whose pinned system
  is `sys`, passing CertiFRI's pinned imported key checker at the balanced or compact
  (`Preset.ultraZk`) multi-arity preset, an adversary with at most `Q` queries and transcript
  load at most `W` outputs, with probability at most
  `((N_T + Q) + (N_T + N) + W) / 2 ^ 124`, claims and a proof the pinned verifier accepts whose
  decoded preamble fails `OuterSourceHolds L`: the source statement of `outerVerify_source_sound`.

No hypothesis beyond those of the tiling2 pinned-hop theorems is taken: the link is the wide
`OuterLink` in place of an `OuterTiling2SingleLink`.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Cryptix.CertiFRI.P3.ByteLinkPinned
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Aiur
open Aiur.Generic.SourceSemantics (Call ObsFn CallsInROM FieldArgsBoundedOn)

/-! ## A link on another system with the same circuits -/

/-- **An outer link read on another system with the same circuits and fixed-trace positions.**
The semantic fields move by `keyGraphSem_congr_sys` and `fixedTableSem_congr_sys`; the three
bounds and the two-adicity bound are those of the new system, at its own largest log trace
height. The key parameter of a link is not read by any field. -/
def OuterLink.transport {source : Aiur.Generic.Source Fp} {entry : String} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ} {Pub : Type}
    {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : OuterLink source entry key sys T idx argsOf wordsOf) (key' : Key)
    {sys' : System Goldilocks Digest}
    (hc : sys.circuits = sys'.circuits) (hi : sys.preprocessedIndices = sys'.preprocessedIndices)
    (hrows : sys'.circuits.size * 2 ^ sys'.maxLogDegree ≤ 2 ^ 39)
    (hrom : romLanesSum L.romWidths * 2 ^ sys'.maxLogDegree ≤ 2 ^ 39)
    (hlk : sysLookups sys' * 2 ^ sys'.maxLogDegree + 1 < 2 ^ 63)
    (htwo : sys'.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) :
    OuterLink source entry key' sys' T idx argsOf wordsOf where
  logBlowup := L.logBlowup
  id := L.id
  cert := L.cert
  callableId := L.callableId
  idOk := L.idOk
  fixedMaps := L.fixedMaps
  romWidths := L.romWidths
  names := L.names
  romNodup := L.romNodup
  romWidthsLt := L.romWidthsLt
  memWidth := L.memWidth
  enables := L.enables
  sem := keyGraphSem_congr_sys hc L.sem
  fixedSem := fixedTableSem_congr_sys hc hi L.fixedSem
  rowsBound := hrows
  romBound := hrom
  lookupBound := hlk
  twoMax := htwo
  root := L.root

/-- **An outer link on the same system with another commitment to its fixed traces.** -/
def OuterLink.withFixedCommit {source : Aiur.Generic.Source Fp} {entry : String} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ} {Pub : Type}
    {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : OuterLink source entry key sys T idx argsOf wordsOf) (d : Digest) :
    OuterLink source entry key (sys.withFixedCommit d) T idx argsOf wordsOf :=
  L.transport key rfl rfl L.rowsBound L.romBound L.lookupBound L.twoMax

/-! ## What pinned acceptance establishes of the decoded proof -/

/-- **An accepted one-shard pinned multi-arity proof is one shard of the key's circuits**: under
a profile of one shard and no messages, the preamble of the decoded batch has one header and no
messages; the header has one activity flag per circuit; every active circuit's log trace height
is at most `sys.maxLogDegree`, and its height is that of its fixed trace, if it has one. -/
theorem outerPinnedAccept_facts {P : Profile}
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
      (∀ q ∈ shardPairs pb.batch.preamble, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) := by
  intro pb
  obtain ⟨-, -, key', sys', expected, msgs, pb', hk', hs', -, -, -, hbp, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'; cases hk'
  rw [hsys] at hs'; cases hs'
  have hpbEq : pb = pb' := by simp [pb, pinnedBatchOf, hbp]
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨⟨hpreChk, -⟩, hvb⟩ := hchk
  unfold ByteOracle.verifyBatchPinnedOf at hvb
  have hheights' : ∀ q ∈ shardPairs pb'.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
    simpa [System.withFixedCommit] using
      Cryptix.CertiFRI.Exec.Stark.heights_of_verifyBatchPinned (sys := sys.withFixedCommit d) hvb
  obtain ⟨hcov, -, -⟩ := Profile.preambleChecks_spec hpreChk
  have hcov' := Admissible.batchCoveredOk_sound hcov
  have hshLe : pb'.batch.preamble.headers.size ≤ 1 := by
    have h1 : pb'.batch.preamble.headers.size ≤ P.bounds.toBounds.shards := hcov'.shards
    have h2 : P.bounds.toBounds.shards = 1 := hS1
    omega
  have hmsgLe : pb'.batch.preamble.messages.size ≤ 0 := by
    have h1 : pb'.batch.preamble.messages.size ≤ P.bounds.toBounds.messages := hcov'.messages
    have h2 : P.bounds.toBounds.messages = 0 := hM0
    omega
  have hmsgsEmpty : pb'.batch.preamble.messages = #[] := by
    rcases hm : pb'.batch.preamble.messages with ⟨ml⟩
    rw [hm] at hmsgLe
    cases ml with
    | nil => rfl
    | cons _ _ => simp at hmsgLe
  simp only [Stark.verifyBatchPinned, Bool.and_eq_true] at hvb
  have hne0 : pb'.batch.preamble.headers.size ≠ 0 := by
    have h := hvb.1.1.1
    simpa [bne_iff_ne] using h
  have hszEq : pb'.batch.preamble.headers.size = pb'.batch.proofs.size :=
    beq_iff_eq.mp hvb.1.1.2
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
  have hall0 := List.all_eq_true.mp hvb.2.1.2 ((hdr, prf), 0) (by
    rw [hhdrEq, hprfEq]; exact List.Mem.head _)
  simp only [Stark.shardOkPinned, Bool.and_eq_true] at hall0
  have hshape : Stark.shapeOk (sys.withFixedCommit d) prf = true := hall0.1.1.1.1
  have hactEq : hdr.active = prf.active := beq_iff_eq.mp hall0.1.1.1.2
  have hdegEq : hdr.logDegrees = prf.logDegrees := beq_iff_eq.mp hall0.1.2
  have hactSz : hdr.active.size = sys.circuits.size := by
    rw [hactEq]
    have h0 := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true] at h0
    exact beq_iff_eq.mp h0.1.1.1.1.1.1.1.1.1.1.2
  have hdegLe : ∀ q ∈ shardPairs pb'.batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree := by
    intro q hq
    obtain ⟨hhdrMem, hpair⟩ := header_mem_of_mem_shardPairs hq
    rw [hhdrEq] at hhdrMem
    have hqHdr : q.2.1 = hdr := by simpa using hhdrMem
    rw [hqHdr, hdegEq]
    have h0 := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true] at h0
    have hpair' : q.2.2 ∈ (activeIndices prf.active).zipIdx := by
      rwa [← hactEq, ← hqHdr]
    have hcheck := List.all_eq_true.mp h0.2 q.2.2 hpair'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact hcheck.1.1.1.1.1.1
  rw [hpbEq]
  exact ⟨hdr, hhdrEq, hmsgsEmpty, hactSz, hheights', hdegLe⟩

/-! ## The composition -/

/-- **A pinned multi-arity outer proof of a wide entry gives an execution of the entry, at 124
bits.** Let `key` be a key with stage-1 pinning whose pinned system is `sys`, linked to the entry
`entry` of `source` with two `[Field; 8]` parameters (`OuterLink`, the wide outer lowering), and
let CertiFRI's pinned imported key checker accept the key bytes and the fixed traces `T` at the
balanced or compact (`Preset.ultraZk`) multi-arity preset under a profile `P` of one shard and no
messages. Then an adversary with at most `Q` queries and transcript load at most `W` outputs,
with probability at most `((N_T + Q) + (N_T + N) + W) / 2 ^ 124`, claims and a proof that
`P.verifyBytesPinnedOf` accepts (against an oracle agreeing with its log) and whose decoded
preamble fails `OuterSourceHolds L`. This is `outerVerify_source_sound` for the verifier the
next hop of a multi-hop ladder runs on a wide first hop. -/
theorem outerVerify_pinned_source_sound_bits_124
    {source : Aiur.Generic.Source Fp} {entry : String} {idx : ℕ}
    {P : Profile} {pre : Preset} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hS1 : P.bounds.shards = 1) (hM0 : P.bounds.messages = 0)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : OuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
              ¬ OuterSourceHolds L (pinnedBatchOf (output out.1.2).2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N NT
  obtain ⟨k', sys', hdec', hsys', hw, hck, hT, hroot, hsysOk⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hgate : KeyChecks.pinnedGateOk P sys = true := by
    unfold Profile.keyChecksPinnedImported at hkc
    rw [hdec] at hkc; dsimp only at hkc
    rw [hsys] at hkc; dsimp only at hkc
    simp only [Bool.and_eq_true] at hkc
    exact hkc.2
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
        (Cryptix.CertiFRI.Stark.Preset.friOk_balanced hfri) hadm hpinOk hmainOk hplainC default
    · exact VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base_tight
        (sys := sys.withFixedCommit default) hw hck' (hsysW default) hT
        (Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk hfri) hadm hpinOk hmainOk hplainC default
  obtain ⟨verifyM, hvM, hbound⟩ := hcore
  have hvM' : ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM := by
    have hfeq : fixedCheckOf P key (sys.withFixedCommit default) T = fixedCheckOf P key sys T := by
      funext G p; rfl
    rwa [← hfeq]
  refine ⟨verifyM, hvM', fun A adv Q W hQ hW output => ?_⟩
  have hW' : ∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W :=
    fun vk => (hW vk).of_le fun x => by rw [hS1]
  have hB := hbound A adv Q W hQ hW'
    (fun a => ((output a).1, Wire.encodeMessages #[], (output a).2))
  have hS16 : P.bounds.shards ≤ 2 ^ 16 := by omega
  have hqLt : sys.fri.numQueries < 2 ^ 16 := by
    have hfr : sys.fri = P.fri := of_decide_eq_true
      ((Bool.and_eq_true _ _).mp hgate).2
    rw [hfr]
    rcases hpre with rfl | rfl
    · rw [Cryptix.CertiFRI.Stark.Preset.friOk_balanced hfri]; decide
    · rw [Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk hfri]; decide
  have hN48 := two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT)
    hS16 hqLt
  have hSQ := pinnedSQ_le_two_mul_16 (sys.withFixedCommit default) P.bounds NT hS16
  have h124 := tightBound_bits_124 P.bounds.shards NT N
    (P.bounds.shards * shardQueriesPinnedSponge (sys.withFixedCommit default) P.bounds.toBounds 32)
    Q W (by omega) hN48 hSQ
  have hMono :
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (Wire.encodeMessages #[]) (output out.1.2).2 = true) ∧
          ¬ OuterSourceHolds L (pinnedBatchOf (output out.1.2).2).batch.preamble)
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
    obtain ⟨hdr, hhdrEq, hmsgs, hact, hheights, hdeg⟩ :=
      outerPinnedAccept_facts hS1 hM0 (hdecK out.1.1) (hsysW out.1.1) hacc
    intro a b hclaims
    rw [← claimFpOf_digestPair] at hclaims
    obtain ⟨value, heap, calls, hobs, hrom, hbound', -⟩ :=
      outerConsumerOf_fieldPlainBase_claimed (L.withFixedCommit default) hFPB hhdrEq hmsgs hact
        hheights hdeg hclaims _
        (circuitSoundClaimedOf_true source entry (tupleArgs (widths := [8, 8])))
    rw [tupleArgs_digestPair] at hobs
    exact ⟨value, heap, calls, hobs, hrom, hbound'⟩
  exact (le_min (prob_le_one _ _ _) (hMono.trans hB)).trans (by simpa [NT, N] using h124)

/-! ## Axiom fence -/

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_pinned_source_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_pinned_source_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.outerPinnedAccept_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerPinnedAccept_facts

end Ix.Cert.ProgramBridge
