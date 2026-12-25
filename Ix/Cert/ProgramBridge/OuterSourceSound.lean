import Ix.Cert.ProgramBridge.OuterConsumer
import Ix.Cert.ProgramBridge.MultiStarkPrograms
import Ix.Cert.MultiStark.OuterSound

set_option autoImplicit false

/-! # From the outer proof `ix verify` accepts to an execution of the recursive verifier

The 1-hop STARK shrinker proves, in one outer proof, an execution of the recursive verifier's
entry `MultiStark::verify_multi_stark_proof(system_digest, claims_digest)` on the digests of the
inner aggregate key and of the inner claims. `ix verify` checks the outer proof natively with
CertiFRI's compact single-proof verifier (`OuterCompact.outerAccepts`). This file composes:

1. CertiFRI's checked compact theorem for an imported key (`outerSoundImported_of_check`, the
   statement `OuterSoundImported` of `OuterCompact.outerVerify_sound`): except with probability at
   most `tightBound 1 N_T N SQ Q W`, an accepted compact proof satisfies the one-shard base-field
   statement `OneShardStatementHoldsFieldPlainBase` of the outer system;
2. what acceptance itself establishes of the decoded proof (`outerAccept_facts`): one shard, no
   messages, one activity flag per circuit, trace heights those of the fixed traces and at most
   `2 ^ sys.maxLogDegree`;
3. the outer link (`OuterLink`, from runnable checks by `outerRecursionLink_formalKey_of_checks`)
   and its consumer (`outerConsumerOf_fieldPlainBase_claimed`): the statement gives an observed
   derivation of the entry on the two digests the claim carries.

`outerVerify_source_sound` states the result: for the Lean-computed outer key and its fixed
traces, an adversary makes, with probability at most `tightBound 1 N_T N SQ Q W`, a compact proof
the verifier accepts whose decoded preamble does NOT satisfy `OuterSourceHolds`: "for every two
digests `a`, `b` whose claim the proof carries, some observed derivation of
`verify_multi_stark_proof [a, b]` from the empty heap exists, its calls carried by a valid ROM of
at most `2 ^ 39` entries and with at most `2 ^ 39` distinct field values at every argument
position of every retained function".

`RecursionMirrorH2` names the continuation: the refinement of such a derivation to the mirror
of `verify_multi_stark_proof` (`RecursionEntryPure.verifyMultiStarkProofPure`), stated in the
`IxCCAiur` package, which holds the mirror. `outerSource_mirror` applies it.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Aiur
open Aiur.Generic.SourceSemantics (Call ObsFn CallsInROM FieldArgsBoundedOn)

/-! ## The source statement of an outer preamble -/

/-- **The source statement of an outer preamble** for a link of an entry with two `[Field; 8]`
parameters: for every two digests whose claim (`1`, the entry index, the words of `a`, the words
of `b`) is the one claim of the preamble, an observed derivation of the entry on them from the
empty heap, its calls carried by a valid ROM of at most `2 ^ 39` entries, with at most `2 ^ 39`
distinct field values at every argument position of every function the compilation retains. -/
def OuterSourceHolds {source : Aiur.Generic.Source Fp} {entry : String} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : OuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ a b : Digest8,
    batchClaimsFp pre = [(1 : Fp) :: (idx : Fp) :: (List.ofFn a ++ List.ofFn b)] →
    ∃ (value : SourceValue Fp) (heap : Heap Fp) (calls : List (Call Fp)),
      ObsFn source.world entry [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] []
        value heap calls ∧
      (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (L.cert.compiled.traceROM rom) calls) ∧
      FieldArgsBoundedOn L.cert.compiled.Retained calls (2 ^ 39)

/-- **The one-shard statement of the outer system gives the source statement**, for a preamble
of one shard and no messages whose heights are those of the fixed traces and at most
`2 ^ sys.maxLogDegree`. -/
theorem outerSourceHolds_of_statement {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    (L : OuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) :
    OuterSourceHolds L pre := by
  intro a b hclaims
  rw [← claimFpOf_digestPair] at hclaims
  obtain ⟨value, heap, calls, hobs, hrom, hbound, -⟩ :=
    outerConsumerOf_fieldPlainBase_claimed L h hpre hmsgs hact hheights hdeg hclaims _
      (circuitSoundClaimedOf_true source entry (tupleArgs (widths := [8, 8])))
  rw [tupleArgs_digestPair] at hobs
  exact ⟨value, heap, calls, hobs, hrom, hbound⟩

/-! ## What acceptance establishes of the decoded proof -/

/-- **An accepted compact single proof is one shard of the key's circuits**: the preamble of the
decoded attempt has one header and no messages; the header has one activity flag per circuit;
every active circuit's log trace height is at most `sys.maxLogDegree`, and its height is that of
its fixed trace, if it has one. -/
theorem outerAccept_facts {P : Profile} (hma : P.multiArity = true) {k : Key}
    {sys : System Goldilocks Digest} {d : Digest}
    (hdec : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hsys : (keyWith k d).toSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k d)) claimsBytes compactBytes =
      true) :
    let a := compactSingleOf (keyWith k default).compactShape claimsBytes compactBytes
    ∃ hdr : ShardHeader Goldilocks Digest, a.preamble.headers = #[hdr] ∧
      a.preamble.messages = #[] ∧ hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs a.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs a.preamble, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) := by
  intro a
  obtain ⟨-, hchk, -⟩ := verifyCompactSingleBytesOf_singleCheck hdec hsys hacc
  rw [compactShape_keyWith] at hchk
  have hheights := heights_of_singleCheckOf (sys := sys.withFixedCommit d) hma hchk
  have hshape : shapeOk (sys.withFixedCommit d) a.proof = true := by
    have h := hchk
    simp only [Profile.singleCheckOf, Profile.verifySingleOf, hma, ↓reduceIte,
      Bool.and_eq_true] at h
    have h2 := h.2
    simp only [Stark.verifyTensorMultiArity, Bool.and_eq_true] at h2
    exact h2.1.1
  have hact : a.proof.active.size = sys.circuits.size := by
    have h0 := hshape
    simp only [Stark.shapeOk, Bool.and_eq_true] at h0
    exact beq_iff_eq.mp h0.1.1.1.1.1.1.1.1.1.1.2
  simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at hshape
  refine ⟨⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩, rfl, rfl,
    hact, hheights, ?_⟩
  intro q hq
  obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
  have hx : q.2.1 = ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩ := by
    simpa [SAttemptPruned.preamble] using hhdr
  rw [hx] at hp ⊢
  exact (hshape.2 _ hp).1.1.1.1.1.1

/-! ## The composition -/

/-- **`ix verify`'s outer acceptance gives an execution of the recursive verifier, except with
probability at most `tightBound 1 N_T N SQ Q W`.** Let `key` be an outer key with system `sys`
and fixed traces `T`, linked to `MultiStark::verify_multi_stark_proof` (`OuterLink`; built from
runnable checks by `outerRecursionLink_formalKey_of_checks`), committing to the root of `T`,
passing the key and wire checks, and let CertiFRI's bundled key checker accept the key bytes and
`T` under the profile `P` of an outer preset (`keyChecksOneShardImported`, what
`OuterCompact.outerKeyCheck` runs). Then an adversary with at most `Q` queries and transcript load
at most `W` outputs, with probability at most `tightBound 1 N_T N SQ Q W`, claims and a compact
proof that `P.verifyCompactSingleBytesOf` accepts (against an oracle agreeing with its log) and
whose decoded preamble fails `OuterSourceHolds`. -/
theorem outerVerify_source_sound {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterLink recursionSource recursionEntry key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.wireOk = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hkc : Pf.keyChecksOneShardImported pre (encodeKey key) T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterSourceHolds L
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  intro N NT SQ
  have hdecK : decodeKey (encodeKey key) = some key :=
    decodeKey_encodeKey key (Key.wireOk_spec hw) hck
  obtain ⟨k, sys', hdec, hks, hsound⟩ := outerSoundImported_of_check (outerPreset_cases hpre) hkc
  rw [hdecK] at hdec
  cases hdec
  rw [hsys] at hks
  cases hks
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ := hsound
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q W hQ hW output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  have hma : Pf.multiArity = true := by
    unfold outerProfile at hP
    split at hP <;> (try cases hP) <;> rfl
  have hwk : (keyWith key out.1.1).WireOk := keyWith_wireOk (Key.wireOk_spec hw) out.1.1
  have hckk : (keyWith key out.1.1).check = true := by
    rw [keyWith_check key out.1.1 (FixedKeygen.fixedRoot sys T), keyWith_eq_self hroot]
    exact hck
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
    outerAccept_facts hma (decodeKey_encodeKey _ hwk hckk) (toSystem_keyWith hsys hroot out.1.1) hv
  exact outerSourceHolds_of_statement L hst hpre' hmsgs hact hheights hdeg

/-! ## The continuation -/

/-- **The refinement of the recursive verifier's entry to its mirror**, the continuation of
`outerVerify_source_sound`: every observed derivation of `verify_multi_stark_proof [a, b]` from the
empty heap whose calls satisfy the field-argument bound on the retained functions `retained`
satisfies the mirror statement `Mirror a b`. In the `IxCCAiur` package, which holds the mirror,
`Mirror a b` is the acceptance by `RecursionEntryPure.verifyMultiStarkProofPure` of the system,
claims and proof bytes the derivation reads at the packed digests of `a` and `b`. -/
structure RecursionMirrorH2 (retained : String → Prop) (Mirror : Digest8 → Digest8 → Prop) :
    Prop where
  refines : ∀ (a b : Digest8) (value : SourceValue Fp) (heap : Heap Fp) (calls : List (Call Fp)),
    ObsFn recursionSource.world recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] [] value heap calls →
    FieldArgsBoundedOn retained calls (2 ^ 39) → Mirror a b

/-- The source statement of an outer preamble and the continuation give the mirror statement on
the two digests of its claim. -/
theorem outerSource_mirror {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    {L : OuterLink recursionSource recursionEntry key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))}
    {Mirror : Digest8 → Digest8 → Prop}
    (H2 : RecursionMirrorH2 L.cert.compiled.Retained Mirror)
    {pre : BatchPreamble Goldilocks Digest} (h : OuterSourceHolds L pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)]) :
    Mirror a b := by
  obtain ⟨value, heap, calls, hobs, -, hbound⟩ := h a b hclaims
  exact H2.refines a b value heap calls hobs hbound

end Ix.Cert.ProgramBridge
