import Ix.Cert.ProgramBridge.OuterZkConsumer
import Ix.Cert.MultiStark.OuterZkSound

set_option autoImplicit false

/-! # From the hiding outer proof `ix verify` accepts to an execution of the recursive verifier

The hiding counterpart of `OuterSourceSound`. `ix verify` checks a hiding outer proof natively with
CertiFRI's compact hiding verifier (`Profile.verifyCompactZkBytesOf`). This file composes:

1. CertiFRI's checked hiding theorem for an imported key
   (`verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked`, the
   statement `OuterZkSoundImported` of `OuterCompact.outerVerify_zk_sound`): except with the
   stated probability, an accepted compact hiding proof satisfies the one-shard statement
   `OneShardStatementHoldsFieldPlainFixedBaseZk` of the outer system;
2. what acceptance itself establishes of the decoded hiding proof (`outerZkAccept_facts`): one
   shard, no messages, one activity flag per circuit, trace heights those of the fixed traces
   and at most `2 ^ sys.maxLogDegree`;
3. the outer link of the hiding system (`OuterLink`, from runnable checks by
   `outerZkLink_formalKey_of_checks`) and the hiding consumer
   (`outerSourceHolds_of_zkStatement`, through
   `Ix.Cert.IxVMBridge.loweredSystemSatisfiedSharded_of_fieldPlainFixedBaseZk`).

`outerVerify_zk_source_sound` states the result with the source statement `OuterSourceHolds`
of the transparent theorem in place of the circuit statement.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.ZkKeyChecksSound
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open VerifyBytesZkSingleSound VerifyBytesZkSingleImported VerifyBytesZkSingleKeyed
  VerifyBytesZkKeyed CompactZkTransfer
open Ix.Cert.MultiStark.OuterCompact

/-- **An accepted compact hiding proof is one shard of the key's circuits**: for a hiding key
built from the template `k₀` (`KeygenZk.zkKeyWith k₀ d`), the preamble of the decoded attempt has
one header and no messages; the header has one activity flag per circuit of the template's
system `sys`; every active circuit's log trace height is at most `sys.maxLogDegree`, and its
height is that of its fixed trace, if it has one. -/
theorem outerZkAccept_facts {P : Profile} (hma : P.multiArity = true) {k₀ : ZkKey}
    {sys : System Goldilocks Digest} (hw : k₀.key.wireOk = true)
    (hrw : k₀.randomizerWidth < 65536) (hml : k₀.minLogDegree < 65536)
    (hck : (KeygenZk.zkKeyWith k₀ default).check = true)
    (hks : (KeygenZk.zkKeyWith k₀ default).toSystem = some sys)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {claimsBytes compactBytes : ByteArray}
    (hacc : P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k₀ d)) claimsBytes
      compactBytes = true) :
    let a := compactZkSingleOf (KeygenZk.zkKeyWith k₀ default).compactShape claimsBytes
      compactBytes
    ∃ hdr : ShardHeader Goldilocks Digest, a.preamble.headers = #[hdr] ∧
      a.preamble.messages = #[] ∧ hdr.active.size = sys.circuits.size ∧
      (∀ q ∈ shardPairs a.preamble,
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs a.preamble, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) := by
  intro a
  have hdec := decodeZkKey_zkKeyWith hw hrw hml hck d
  have hb := verifyBytesZkSingleOf_zkOutput (key' := KeygenZk.zkKeyWith k₀ default) hdec
    (compactZkToSingleBytes_zkKeyWith k₀ d) (fun _ : Unit => (claimsBytes, compactBytes)) ()
    hacc
  have hzo : zkSingleOf (zkOutput (KeygenZk.zkKeyWith k₀ default)
      (fun _ : Unit => (claimsBytes, compactBytes)) ()).1
      (zkOutput (KeygenZk.zkKeyWith k₀ default)
        (fun _ : Unit => (claimsBytes, compactBytes)) ()).2 = a :=
    zkSingleOf_zkOutput _ _ ()
  have hpre := verifyBytesZkSingleOf_keyed_preOk hw hrw hml hck hks hma hb
  have hhts := VerifyBytesZkSingleKeyed.verifyBytesZkSingleOf_keyed_heights hw hrw hml hck hks
    hma hb
  rw [hzo] at hpre hhts
  have hmem : (⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩ :
      ShardHeader Goldilocks Digest) ∈ a.preamble.headers := by
    simp [SAttemptPrunedZk.preamble]
  have hhdr := hpre.1.header _ hmem
  refine ⟨⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩, rfl, rfl,
    hhdr.active, fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨hh, hp⟩ := header_mem_of_mem_shardPairs hq
    exact hhts q.2.1 hh q.2.2 hp
  · obtain ⟨hh, -⟩ := header_mem_of_mem_shardPairs hq
    exact (hpre.1.header _ hh).logDegree_le _

/-- **`ix verify`'s hiding outer acceptance gives an execution of the recursive verifier, except
with the probability of CertiFRI's hiding theorem.** Let `key` be a hiding outer key with system
`sys` and fixed traces `T`, linked to `MultiStark::verify_multi_stark_proof` (`OuterLink` of
`key.key`; built from runnable checks by `outerZkLink_formalKey_of_checks`), committing to the
salted root of `T`, fitting the wire format and passing its checks, and let CertiFRI's bundled
hiding key checker accept the key bytes and `T` under the profile `Pf` of a hiding outer preset
(`zkKeyChecksSingleImported`, what `OuterCompact.outerZkKeyCheck` runs). Then an adversary with
at most `Q` queries outputs, with probability at most the bound of `OuterZkSoundImported`, claims
and a compact hiding proof that `Pf.verifyCompactZkBytesOf` accepts (against an oracle agreeing
with its log) and whose decoded preamble fails `OuterSourceHolds`. -/
theorem outerVerify_zk_source_sound {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterLink recursionSource recursionEntry key.key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.key.wireOk = true)
    (hrw : key.randomizerWidth < 65536) (hml : key.minLogDegree < 65536)
    (hroot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hkc : Pf.zkKeyChecksSingleImported pre (encodeZkKey key) T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  intro N NT SQ
  have hdecK : decodeZkKey (encodeZkKey key) = some key :=
    decodeZkKey_encodeZkKey_of_fixedRoot hw hrw hml hck hroot
  obtain ⟨k, sys', hdec, hks, -, -, hsound⟩ :=
    verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked pre hkc
  rw [hdecK] at hdec
  cases hdec
  rw [hsys] at hks
  cases hks
  obtain ⟨verifyM, hcomp, hbound⟩ := hsound
  refine ⟨verifyM, hcomp, fun A adv Q hQ output => ?_⟩
  refine le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)
  obtain ⟨hacc, hns⟩ := hE
  refine ⟨hacc, fun hst => hns ?_⟩
  obtain ⟨G, -, hv⟩ := hacc
  have hma : Pf.multiArity = true := by
    unfold outerProfile at hP
    split at hP <;> (try cases hP) <;> rfl
  have hself : KeygenZk.zkKeyWith key (KeygenZk.fixedRootZk sys T) = key := zkKeyWith_eq_self hroot
  have hck0 : (KeygenZk.zkKeyWith key default).check = true := by
    rw [zkKeyWith_check key default (KeygenZk.fixedRootZk sys T), hself]
    exact hck
  have hks0 : (KeygenZk.zkKeyWith key default).toSystem = some (sys.withFixedCommit default) :=
    toSystem_zkKeyWith hsys hroot default
  obtain ⟨hdr, hpre', hmsgs, hact, hheights, hdeg⟩ :=
    outerZkAccept_facts hma hw hrw hml hck0 hks0 hv
  exact outerSourceHolds_of_zkStatement L hst hpre' hmsgs hact hheights hdeg

/-- **123.7-bit classical soundness of `ix verify`'s hiding outer acceptance to `OuterSourceHolds`**:
in total byte-level query work `M₀ = (NT + Q) + (NT + N)`, an adversary with at most `Q` oracle
queries produces an accepted compact hiding proof whose decoded preamble violates `OuterSourceHolds`
with probability at most `M₀ / 2 ^ 123.7`. -/
theorem outerVerify_zk_source_sound_bits_123_7 {profile : String} {Pf : Profile}
    {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterLink recursionSource recursionEntry key.key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.key.wireOk = true)
    (hrw : key.randomizerWidth < 65536) (hml : key.minLogDegree < 65536)
    (hroot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hkc : Pf.zkKeyChecksSingleImported pre (encodeZkKey key) T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  intro N NT
  have hdecK : decodeZkKey (encodeZkKey key) = some key :=
    decodeZkKey_encodeZkKey_of_fixedRoot hw hrw hml hck hroot
  obtain ⟨k', sys', hH⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hkc
  have hk' : k' = key := Option.some.inj (hH.hdec.symm.trans hdecK)
  subst k'
  have hs' : sys' = sys := Option.some.inj (hH.hks.symm.trans hsys)
  subst sys'
  have hS1 : Pf.bounds.shards = 1 := outerProfile_shards_eq_one hP
  have hNT : NT ≤ 2 ^ 34 := fixedRootQueriesZk_le_of_fixedTraceOkZk hH.hT
  have hq : sys.fri.numQueries < 2 ^ 16 := by
    rw [(KeyChecksProfile.zkToSystem_params hsys).2.2]
    exact TightBound.numQueries_lt_of_wireOk hw
  have hN48 : NT + (NT + N) ≤ 2 ^ 48 :=
    TightBound.two_nt_add_byteBatchQueries_le_pow48 hNT (by omega) hq
  have hSQ : shardQueriesPrunedSponge sys Pf.bounds.toBounds 32 ≤ 2 * (NT + (NT + N)) := by
    have h1 := TightBound.unpinnedSQ_le_two_mul sys Pf.bounds NT (by omega)
    simpa only [hS1, one_mul] using h1
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_source_sound hP hpre L hsys hck hw hrw hml hroot hkc
  refine ⟨verifyM, hcomp, fun A adv Q hQ output => ?_⟩
  have hb := hbound A adv Q hQ output
  rw [outerZkBound_eq_cBoundE] at hb
  exact TightBound.prob_le_of_min_le hb
    (TightBound.cBound_bits_123_7 (ε := (3 / 4 : ℝ) / 2 ^ 128) 1 NT N
      (shardQueriesPrunedSponge sys Pf.bounds.toBounds 32) Q
      (by norm_num) (by norm_num) (by omega) hN48 hSQ)

/-- **123-bit integer-power classical soundness of `ix verify`'s hiding outer acceptance to
`OuterSourceHolds`**: same experiment as `outerVerify_zk_source_sound_bits_123_7`, bounded by
`((NT + Q) + (NT + N)) / 2 ^ 123`. -/
theorem outerVerify_zk_source_sound_bits_123 {profile : String} {Pf : Profile}
    {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterLink recursionSource recursionEntry key.key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.key.wireOk = true)
    (hrw : key.randomizerWidth < 65536) (hml : key.minLogDegree < 65536)
    (hroot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hkc : Pf.zkKeyChecksSingleImported pre (encodeZkKey key) T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterSourceHolds L
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_source_sound_bits_123_7 hP hpre L hsys hck hw hrw hml hroot hkc
  refine ⟨verifyM, hcomp, fun A adv Q hQ output => (hbound A adv Q hQ output).trans ?_⟩
  have hpow : (2 : ℝ) ^ (123 : ℝ) ≤ (2 : ℝ) ^ (123.7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _) hpow

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_source_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_source_sound

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_source_sound_bits_123_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_source_sound_bits_123_7

/-- info: 'Ix.Cert.ProgramBridge.outerVerify_zk_source_sound_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_source_sound_bits_123

end Ix.Cert.ProgramBridge
