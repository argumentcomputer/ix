import Ix.Cert.ProgramBridge.SegOuterConsumer
import Ix.Cert.ProgramBridge.OuterPinnedSourceSound

set_option autoImplicit false

/-! # From a pinned multi-arity proof of a segmented batch to an execution of a wide entry

The first hop of the shipped `lean-tiling2-v1` ladder is a SEGMENTED BATCH lowering of
`CompressWrap::verify_root` at the compact multi-arity FRI profile, under a key with stage-1
pinning. The next hop checks its proof with the pinned multi-arity batch verifier
(`StarkVerifier::verify_batch`): it reads the `MEMSEG` boundary messages from the proof, admits
from one to `2 ^ 16` shards, and runs Ix's message and row policies on the batch.
`outerVerify_pinned_source_sound_bits_124` covers a first hop of ONE shard with NO messages
(`hS1`, `hM0`, the unsegmented `OuterLink`), which is not that verifier. This file gives the
theorem for it, for any source and entry with two `[Field; 8]` parameters:

* `segPreamblePolicyOk key pre`: Ix's message policy (`messagesOk`) and row bound (`batchRowsOk`)
  on a decoded preamble;
* `lookupRows_lt_of_pinningOk`: CertiFRI's pinning check bounds the lookup-row budget of the
  profile below `2 ^ 63 - 1`;
* `segOuterPinnedAccept_facts`: what acceptance by the pinned multi-arity verifier establishes of
  the decoded proof at ANY shard count and with ANY messages (heights those of the fixed traces
  and within the two-adicity, lookup rows below `2 ^ 63`);
* `segOuterVerify_pinned_source_sound_bits_124`: for a key with stage-1 pinning whose pinned
  system is `sys`, passing CertiFRI's pinned imported key checker at the balanced or compact
  (`Preset.ultraZk`) multi-arity preset under a profile of at most `2 ^ 16` shards, an adversary
  with at most `Q` queries and transcript load at most `W` outputs, with probability at most
  `((N_T + Q) + (N_T + N) + W) / 2 ^ 124`, claims, messages and a proof that the pinned verifier
  accepts, that pass `segPreamblePolicyOk`, and whose decoded preamble fails
  `SegOuterSourceHolds L`: the statement of `OuterSourceHolds`.

Against `outerVerify_pinned_source_sound_bits_124`: the conclusion and the bound are the same;
`hS1 : P.bounds.shards = 1` is replaced by `P.bounds.shards ≤ 2 ^ 16`, `hM0` is dropped, the
messages are an output of the adversary instead of the empty list, and the transcript load is
`transcriptLoad .v6Batch (P.bounds.shards + 1)`, which at one shard is the load of the wide
theorem. The two policy checks are conjuncts of the acceptance event: the verifier runs them.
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
open Ix.Cert.MultiStark.Pinned (messagesOk batchRowsOk)
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Aiur
open Aiur.Generic.SourceSemantics (Call ObsFn CallsInROM FieldArgsBoundedOn)

/-! ## The statement and the policy -/

/-- **The source statement of a segmented outer preamble** for a link of an entry with two
`[Field; 8]` parameters: `OuterSourceHolds` for a `SegOuterLink`. For every two digests whose
claim (`1`, the entry index, the words of `a`, the words of `b`) is the one claim of the preamble,
an observed derivation of the entry on them from the empty heap, its calls carried by a valid ROM
of at most `2 ^ 39` entries, with at most `2 ^ 39` distinct field values at every argument
position of every function the compilation retains. -/
def SegOuterSourceHolds {source : Aiur.Generic.Source Fp} {entry : String} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : SegOuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ a b : Digest8,
    batchClaimsFp pre = [(1 : Fp) :: (idx : Fp) :: (List.ofFn a ++ List.ofFn b)] →
    ∃ (value : SourceValue Fp) (heap : Heap Fp) (calls : List (Call Fp)),
      ObsFn source.world entry [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] []
        value heap calls ∧
      (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (L.cert.compiled.traceROM rom) calls) ∧
      FieldArgsBoundedOn L.cert.compiled.Retained calls (2 ^ 39)

/-- **Ix's batch policy on a decoded preamble**: the message policy on the messages the batch
carries, for its number of shards, and the bound on its weighted rows. -/
def segPreamblePolicyOk (key : Key) (pre : BatchPreamble Goldilocks Digest) : Bool :=
  messagesOk key pre.headers.size pre.messages && batchRowsOk key pre

/-! ## What pinned acceptance establishes of the decoded proof -/

/-- **CertiFRI's pinning check bounds the lookup-row budget below `2 ^ 63 - 1`**: its fourth
clause, `securityOk p 3 (2 * rowItemBound B)`, is `8 * 2 ^ 128 * rowItemBound B ≤ 3 * p ^ 3` with
`p ^ 3 < 2 ^ 192`, and `B.lookupRows ≤ rowItemBound B`. -/
theorem lookupRows_lt_of_pinningOk {L : ℕ} {B : BatchBounds} {sys : System Goldilocks Digest}
    (h : Admissible.pinningOk Goldilocks.order 3 L B sys = true) : B.lookupRows + 1 < 2 ^ 63 := by
  simp only [Admissible.pinningOk, Bool.and_eq_true] at h
  have h4 := h.1.1.2
  simp only [Admissible.securityOk, decide_eq_true_eq] at h4
  have hle : B.lookupRows ≤ Admissible.rowItemBound B := by
    unfold Admissible.rowItemBound
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hord : Goldilocks.order = 18446744069414584321 := by decide
  rw [hord] at h4
  omega

/-- **An accepted pinned multi-arity batch proof, at any shard count and with any messages**: every
active circuit's trace height is that of its fixed trace, if it has one, and within the
two-adicity of Goldilocks, and the lookup rows of the batch stay below `2 ^ 63`. -/
theorem segOuterPinnedAccept_facts {P : Profile} {L : ℕ}
    {k : Key} {sys : System Goldilocks Digest}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hsys : ∀ d, (keyWith k d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixed : sys.FixedOk)
    (hpin : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k d)) claimsBytes messagesBytes
      proofBytes = true) :
    (∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs (pinnedBatchOf proofBytes).batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys
      (pinnedBatchOf proofBytes).batch.preamble + 1 < 2 ^ 63 := by
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdec hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdec hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, -, -, hb, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec d] at hk'; cases hk'
  rw [hsys d] at hs'; cases hs'
  have hpb : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hlk' : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys
      pb.batch.preamble ≤ P.bounds.lookupRows := hlk
  have hlt := lookupRows_lt_of_pinningOk hpin
  refine ⟨hheights, htwo, ?_⟩
  rw [hpb]
  omega

/-! ## The composition -/

/-- **A pinned multi-arity proof of a segmented batch of a wide entry gives an execution of the
entry, at 124 bits.** Let `key` be a key with stage-1 pinning whose pinned system is `sys`, linked
to the entry `entry` of `source` with two `[Field; 8]` parameters (`SegOuterLink`, the segmented
batch lowering), and let CertiFRI's pinned imported key checker accept the key bytes and the fixed
traces `T` at the balanced or compact (`Preset.ultraZk`) multi-arity preset under a profile `P` of
at most `2 ^ 16` shards. Then an adversary with at most `Q` queries and transcript load at most `W`
(at the load of `P.bounds.shards + 1` words a query) outputs, with probability at most
`((N_T + Q) + (N_T + N) + W) / 2 ^ 124`, claims, messages and a proof that `P.verifyBytesPinnedOf`
accepts (against an oracle agreeing with its log), whose decoded preamble passes Ix's message and
row policies (`segPreamblePolicyOk`) and fails `SegOuterSourceHolds L`. -/
theorem segOuterVerify_pinned_source_sound_bits_124
    {source : Aiur.Generic.Source Fp} {entry : String} {idx : ℕ}
    {P : Profile} {pre : Preset} {balance : Bool}
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (hS16 : P.bounds.shards ≤ 2 ^ 16)
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (L : SegOuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                segPreamblePolicyOk key
                  (pinnedBatchOf (output out.1.2).2.2).batch.preamble = true) ∧
              ¬ SegOuterSourceHolds L (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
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
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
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
  have hB := hbound A adv Q W hQ hW output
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
    Q W hS16 hN48 hSQ
  have hMono :
      prob (fun out l =>
          ((∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
            segPreamblePolicyOk key
              (pinnedBatchOf (output out.1.2).2.2).batch.preamble = true) ∧
          ¬ SegOuterSourceHolds L (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key sys T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
      prob (fun out l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1))
              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
          ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel
              (sys.withFixedCommit default) T Goldilocks.toZMod P.bounds
              (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
        (byteExperiment verifyM (keyedAdversary key (sys.withFixedCommit default) T adv)
          fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] := by
    have hKeyEq : keyedAdversary key (sys.withFixedCommit default) T adv =
        keyedAdversary key sys T adv := rfl
    rw [hKeyEq]
    refine prob_mono (fun out l ⟨⟨⟨G, hG, hacc⟩, hpol⟩, hnot⟩ =>
      ⟨⟨G, hG, hacc⟩, fun hFPB => hnot ?_⟩) _ _
    obtain ⟨hheights, htwo, hlk⟩ := segOuterPinnedAccept_facts hdecK hsysW hfixed hpinOk hacc
    simp only [segPreamblePolicyOk, Bool.and_eq_true] at hpol
    intro a b hclaims
    rw [← claimFpOf_digestPair] at hclaims
    obtain ⟨value, heap, calls, hobs, hrom, hbound', -⟩ :=
      segOuterConsumerOf_fieldPlainBase_claimed (L.withFixedCommit default) hFPB hpol.1 hpol.2
        hheights htwo hlk hclaims _
        (circuitSoundClaimedOf_true source entry (tupleArgs (widths := [8, 8])))
    rw [tupleArgs_digestPair] at hobs
    exact ⟨value, heap, calls, hobs, hrom, hbound'⟩
  exact (le_min (prob_le_one _ _ _) (hMono.trans hB)).trans (by simpa [NT, N] using h124)

/-! ## Axiom fence -/

/-- info: 'Ix.Cert.ProgramBridge.segOuterVerify_pinned_source_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segOuterVerify_pinned_source_sound_bits_124

/-- info: 'Ix.Cert.ProgramBridge.segOuterPinnedAccept_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segOuterPinnedAccept_facts

end Ix.Cert.ProgramBridge
