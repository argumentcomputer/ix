import Ix.Cert.MultiStark.Verifier
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedSound
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedChecked
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixed
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedField
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixedField
import CryptixProofs.CertiFRI.Exec.Stark.StatementFieldTrim
import CryptixProofs.CertiFRI.P3.PinnedKeyCoverage
import CryptixProofs.CertiFRI.P3.Goldilocks
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedTight

/-! # Soundness of the Ix batch verifier on pinned keys (`Ix.Cert.MultiStark.PinnedSoundness`)

Random-oracle soundness statements for `Ix.Cert.MultiStark.verifyBatchBytes`, the Lean verifier
Ix runs, on keys with stage-1 pinning at the production parameters (`logBlowup 2`, at least `128`
queries, query proof of work `20`), each CertiFRI's statement (CertiFRI `e397580`) instantiated
at the key's Aiur profile (`Pinned.aiurProfile`).

## The statement a pinned batch is accepted for

On a pinned key `verifyBatchBytes` runs the pinned verifier at the messages the proof carries
(`Pinned.proofMessagesBytes`): the messages of an Aiur batch are closure pairs whose boundaries
depend on the execution, so the caller learns them from the proof, and the message policy
(`Pinned.messagesOk`) decides which are admissible (`Pinned.verifyBatchBytesPinned_messages`).
CertiFRI's pinned byte-level verifier then requires the batch to carry exactly those messages and
the expected claims.

## The field-balance statements (`soundness_verifyBatchBytes_pinned_keyed_field`, `_noFixed_field`)

The main statements. They conclude `BatchStatementHoldsFieldPlain`: the fixed columns are the
fixed traces, every constraint holds on every row, and the lookup messages of the traces balance
in the field, by fingerprint polynomial, against the claims and the batch messages, with a
leading term `5 (Q + N + 2 N_T) / 2 ^ 128` independent of the shard bound. A key with fixed
traces is generated inside the experiment from fixed traces `T` (`keyWith key d`, `d` the
oracle's root of `T`); a key without fixed traces is fixed. Every key the verifier accepts is of
one of the two kinds (`keyOk_cases`). Their hypotheses on the key are runnable: `keyOk`, the
checks every Aiur key passes (`keyedBaseOk`) and the plain-constraint check (`keyedPlainOk`).
They are about the Aiur profile the verifier runs, with no channel check on the key and no
statement check.

Under the weight check `keyedWeightOk` and batch messages of multiplicity `±1`, the field balance
is a count over the integers (`tableBalanceFp_of_field`) and integer balance of the messages up to
trailing zeros (`intBalancedTrim_of_field`).

The fixed traces `T` are a hypothesis with the runnable shape check `fixedTraceOk`: Ix keys carry
only the root of their fixed traces, which the Aiur compiler builds from the program's fixed maps
(`aiur::trace::stark::tables::fixed_tables`, mirrored by `Ix.Cert.MultiStark.FixedTables`).

## The fixed-key statement (`soundness_verifyBatchBytes_pinned_v6_569`)

`Cryptix.CertiFRI.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_final` is about a key
fixed in advance, with conclusion `BatchViolatesPinnedJ` (the batch is good for some ideal log),
under `Pinned.keyOk` only, the checks the verifier runs. It applies to every key the verifier
accepts. Its leading term grows with the shard bound: `(S + 11)(Q + N) / 2 ^ 128`.

## The integer-balance statements (`soundness_verifyBatchBytes_pinned_keyed`, `_noFixed`)

They conclude `BatchStatementHolds`, with the messages of the traces balanced over the integers
message by message, but need the channel check `keyedBalanceOk` (`Model.balanceKeyOk`), which the
IxVM, recursive verifier and aggregation keys fail, and they are about the Aiur profile with the
statement checks on (`statementProfile`); `verifyBatchBytes_statementOf` carries an acceptance by
Ix's verifier over to it for a statement that passes them (`statementOkBytes`).
-/

namespace Ix.Cert.MultiStark.Pinned

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned Encoding
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.Stark (Profile System)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)

/-- The Aiur security floor fixes binary folding and at most `32` bits of commit-phase
grinding. -/
theorem keyFloorOk_spec {p : Cryptix.CertiFRI.P3.Wire.KeyParams} (h : keyFloorOk p = true) :
    p.maxLogArity = 1 ∧ p.commitPowBits ≤ 32 := by
  simp only [keyFloorOk, Aiur.meetsSecurityFloor, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  replace h := h.1
  refine ⟨h.1.1.1.1.1.1.1.1.1.2, ?_⟩
  have := h.1.1.1.1.1.2
  simpa [Aiur.maxProofOfWorkBits] using this

/-- The Aiur profile of a key that passes the floor folds by two. -/
theorem aiurProfile_multiArity {key : Key} (h : keyFloorOk key.params = true) :
    (aiurProfile key).multiArity = false := by
  have h1 := (keyFloorOk_spec h).1
  simp [Profile.multiArity, aiurProfile, Cryptix.CertiFRI.P3.Wire.KeyParams.toFriParams, h1]

/-- **The executable verifier and the verifier of the soundness statements**: on a key with
stage-1 pinning, acceptance by `verifyBatchBytes` is acceptance by
`Profile.verifyBytesPinnedOf keyedDigest` under the key's Aiur profile, of the claims and of the
messages the proof carries. -/
theorem verifyBatchBytes_pinnedOf {vkBytes : ByteArray} {key : Key}
    (hk : decodeKey vkBytes = some key) (hpin : key.params.stage1Pinning = true)
    {claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat}
    (h : verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    (aiurProfile key).verifyBytesPinnedOf keyedDigest vkBytes claimsBytes
      (proofMessagesBytes proofBytes) proofBytes = true := by
  rw [Profile.verifyBytesPinnedOf_keyedDigest]
  exact (verifyBatchBytes_pinned_eq_true hk hpin h).2.2

/-- **Random-oracle soundness of `Ix.Cert.MultiStark.verifyBatchBytes` on a fixed pinned key.**

For a verifying key `vkBytes` that decodes to a key passing the pinned verifier's key checks
(`keyOk`), at `logBlowup 2`, at least `128` queries and query proof of work `20`: the key's
pinned system `sys` exists; every acceptance by `verifyBatchBytes` is an acceptance by
`Profile.verifyBytesPinnedOf keyedDigest` under the key's Aiur profile `P`, of the claims and the
messages the proof carries; and, with `N = pinnedBatchQueries q S` and `M = (S + 11) · (Q + N)`,
an adversary with at most `Q` queries outputs claims, messages and a proof that
`P.verifyBytesPinnedOf G` accepts, for an oracle `G` agreeing with the final log, while the
decoded batch is bad for every ideal log and oracle, with probability at most
`(M + S · shardQueriesPinnedSponge) / 2 ^ 128 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, whenever `6 · (M + S · shardQueriesPinnedSponge) ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchBytes_pinned_v6_569 {vkBytes : ByteArray} {key : Key}
    (hk : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    ∃ sys, key.toPinnedSystem = some sys ∧
      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
          (aiurProfile key).verifyBytesPinnedOf keyedDigest vkBytes claimsBytes
            (proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
      let c := P.bounds.shards + 11
      let slots := max P.fri.numQueries sys.fri.numQueries + 1
      ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
        ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
          6 * (c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32)
            ≤ 2 ^ 128 →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2.1
                    (output out.1).2.2 = true) ∧
                ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                    32 slots 64))
                  (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                    32 slots 64 x),
                  BatchViolatesPinnedJ s₀ GoldilocksExt3.starkModel sys (569 / 1024) l' f
                    (pinnedBatchOf (output out.1).2.2))
              (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2.2) [] ≤
              ((c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
                ℕ) : ℝ) / 2 ^ 128 +
                ((((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                  1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2) := by
  obtain ⟨hpin, hfloor, sys, hs, -, -, hadm, hpinOk, hmainOk⟩ := keyOk_checks hkey
  refine ⟨sys, hs, fun _ _ _ h => verifyBatchBytes_pinnedOf hk hpin h, ?_⟩
  exact VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_final hk hs
    (aiurProfile_multiArity hfloor) hbl hqn hqpow
    (by have := (keyFloorOk_spec hfloor).2; show key.params.commitPowBits ≤ 64; omega)
    hadm hpinOk hmainOk s₀

/-! ## The keyed statement -/

theorem templateKey_eq (key : Key) : templateKey key = keyWith key default := rfl

/-- The Aiur profile reads the circuits and parameters of a key, never its commitment: every
member of the family of a key with a system has the key's profile. -/
theorem aiurProfile_keyWith {key : Key} {sys : System Goldilocks Digest}
    (hs : Pinned.pinnedBuild key = some sys) (d : Digest) :
    aiurProfile (keyWith key d) = aiurProfile key := by
  have hcap : key.params.capHeight = 0 := by
    unfold Pinned.pinnedBuild Key.buildSystem at hs
    by_cases h : key.params.capHeight = 0
    · exact h
    · simp [h] at hs
  have hs' : ∃ c, Pinned.pinnedBuild key = some
      { circuits := key.circuits.map Wire.KeyCircuit.toCircuit, preprocessedCommit := c,
        preprocessedIndices := key.preprocessedIndices, fri := key.params.toFriParams,
        maxLogDegree := Wire.twoAdicity - key.params.logBlowup } := by
    unfold Pinned.pinnedBuild Key.buildSystem at hs ⊢
    cases hp : key.preprocessedCommit with
    | none => exact ⟨none, by simp [hcap]⟩
    | some cap =>
      cases hl : cap.toList with
      | nil => simp [hcap, hp, hl] at hs
      | cons x xs =>
        cases xs with
        | nil => exact ⟨some x, by simp [hcap, hl]⟩
        | cons y ys => simp [hcap, hp, hl] at hs
  obtain ⟨c, hs'⟩ := hs'
  have hd : Pinned.pinnedBuild (keyWith key d) = some
      { circuits := key.circuits.map Wire.KeyCircuit.toCircuit, preprocessedCommit := some d,
        preprocessedIndices := key.preprocessedIndices, fri := key.params.toFriParams,
        maxLogDegree := Wire.twoAdicity - key.params.logBlowup } := by
    simp [Pinned.pinnedBuild, Key.buildSystem, keyWith, hcap]
  simp only [aiurProfile, aiurBounds, hs', hd]
  rfl

/-! ## The statement checks

The Aiur profile runs no statement checks. CertiFRI's integer-balance statements are about the
profile that does (`statementProfile`): an acceptance by the Aiur profile is one by that profile
exactly when the statement passes `Model.statementOk` (`statementOkBytes`). -/

/-- The Aiur profile of a key with the statement checks on. -/
def statementProfile (key : Key) : Profile := { aiurProfile key with statementChecks := true }

/-- **Acceptance with the statement checks**: an acceptance by a profile without statement
checks, of a statement that passes them, is an acceptance by the profile with them. -/
theorem verifyBytesPinnedOf_statementChecks {P : Profile} (hP : P.statementChecks = false)
    {G : DomainSep.KeyedInput → Digest} {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes = true)
    (hs : statementOkBytes vkBytes claimsBytes messagesBytes = true) :
    { P with statementChecks := true }.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes
      proofBytes = true := by
  unfold Profile.verifyBytesPinnedOf at h ⊢
  cases hk : decodeKey vkBytes with
  | none => simp [hk] at h
  | some key =>
    cases hs' : key.toPinnedSystem with
    | none => simp [hk, hs'] at h
    | some sys =>
      cases hc : Wire.decodeClaims claimsBytes with
      | none => simp [hk, hs', hc] at h
      | some cs =>
        cases hm : Wire.decodeMessages messagesBytes with
        | none => simp [hk, hs', hc, hm] at h
        | some ms =>
          cases hb : Wire.decodeBatchPinned proofBytes with
          | none => simp [hk, hs', hc, hm, hb] at h
          | some pb =>
            have hst : Stark.Model.statementOk sys cs ms = true := by
              simpa [statementOkBytes, hk, hc, hm, hs'] using hs
            simp only [hk, hs', hc, hm, hb, Profile.statementAdmitted, hP, hst] at h ⊢
            have hpre : ({ P with statementChecks := true } : Profile).pinnedPreambleChecks sys
                pb.batch = P.pinnedPreambleChecks sys pb.batch := rfl
            have hma : ({ P with statementChecks := true } : Profile).multiArity = P.multiArity :=
              rfl
            simpa [hpre, hma] using h

/-- The Aiur profile with the statement checks on has the Aiur profile's fields otherwise. -/
theorem statementProfile_multiArity {key : Key} (h : keyFloorOk key.params = true) :
    (statementProfile key).multiArity = false :=
  aiurProfile_multiArity h

/-- **Ix's verifier and the verifier of the integer-balance statements**: on a pinned key, an
acceptance by `verifyBatchBytes` of a statement that passes the statement checks is an
acceptance by `(statementProfile key).verifyBytesPinnedOf keyedDigest`. -/
theorem verifyBatchBytes_statementOf {vkBytes : ByteArray} {key : Key}
    (hk : decodeKey vkBytes = some key) (hpin : key.params.stage1Pinning = true)
    {claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat}
    (h : verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true)
    (hs : statementOkBytes vkBytes claimsBytes (proofMessagesBytes proofBytes) = true) :
    (statementProfile key).verifyBytesPinnedOf keyedDigest vkBytes claimsBytes
      (proofMessagesBytes proofBytes) proofBytes = true :=
  verifyBytesPinnedOf_statementChecks rfl (verifyBatchBytes_pinnedOf hk hpin h) hs

/-! ## Which family a key belongs to -/

/-- **Every key the verifier accepts is of one of the two kinds**: without fixed traces, or
committing to its fixed traces by one root `d₀`, so that it is the member `keyWith key d₀` of its
family (`PinnedKeyCoverage.Key.pinned_cases`). -/
theorem keyOk_cases {vkBytes : ByteArray} {key : Key} (hk : decodeKey vkBytes = some key)
    (hkey : keyOk key = true) :
    noFixedOk key = true ∨
      ∃ d₀, key.preprocessedCommit = some #[d₀] ∧ keyWith key d₀ = key ∧
        (templateKey key).check = true := by
  obtain ⟨-, -, sys, hs, -⟩ := keyOk_checks hkey
  have hck : key.check = true := by
    unfold decodeKey at hk
    split at hk
    · split at hk
      · rename_i hc; cases hk; exact hc
      · cases hk
    · cases hk
  rcases PinnedKeyCoverage.Key.pinned_cases hck hs with hnf | ⟨d₀, hc, hkd, htc, -⟩
  · left; simp [noFixedOk, hs, hnf]
  · exact Or.inr ⟨d₀, hc, hkd, htc⟩

/-! ## The field-balance statements

CertiFRI's field-balance statements conclude `BatchStatementHoldsFieldPlain`: the fixed columns
are the fixed traces on every row, every constraint holds on every row of the fixed and main
columns, and the lookup messages of the traces balance in the field against the claims and the
batch messages, by fingerprint polynomial, across all shards. They need neither the channel
check `keyedBalanceOk` nor the statement checks, so they are about the Aiur profile the verifier
runs and apply to the IxVM, recursive verifier and aggregation keys. -/

/-- **Field-balance soundness of `verifyBatchBytes` for pinned keys generated from fixed traces.**

`key` passes the verifier's key checks (`keyOk`), the checks of the generated-key statements
(`keyedBaseOk`) and the plain-constraint check (`keyedPlainOk`), and has fixed traces; `sys` is
the pinned system of its template and `T` fixed traces of its shape (`fixedTraceOk`). With
`P = aiurProfile key`:

* for every root `d`, `verifyBatchBytes` on the bytes of `keyWith key d` accepts only what
  `P.verifyBytesPinnedOf keyedDigest` accepts, with the messages the proof carries;
* in the experiment that generates the key from `T` with the oracle and runs an adversary with at
  most `Q` queries on its bytes, the probability that `P.verifyBytesPinnedOf G` accepts the
  adversary's claims, messages and proof, for an oracle `G` agreeing with the final log, while
  the decoded preamble does not satisfy `BatchStatementHoldsFieldPlain` for `T`, is at most
  `(5 M₀ + S · shardQ) / 2 ^ 128 + 3 (c M₀ + S · shardQ + N_T) ^ 2 / 2 ^ 257
  + (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`,
  `N = pinnedBatchQueries q S`, `M₀ = (N_T + Q) + (N_T + N)`, `c = S + 11`. -/
theorem soundness_verifyBatchBytes_pinned_keyed_field {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hkey : keyOk key = true) (hbase : keyedBaseOk key = true)
    (hplain : keyedPlainOk key = true) (hfix : noFixedOk key = false)
    (hs : (templateKey key).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes maxLogDeg? = true →
          (aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey (keyWith key d))
            claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
      let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
      let c := P.bounds.shards + 11
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1)) (output out.1.2).1
                    (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                ¬ BatchStatementHoldsFieldPlain GoldilocksExt3.starkModel sys T P.bounds
                  (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
                3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                    ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                  1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                    (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨hpin, hfloor, _, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hfam : familySystem key = some sys := by simp [familySystem, hfix, hs]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hck, ⟨hadm, hpinOk⟩, hmainOk⟩ := hbase
  have hpl : Stark.Admissible.constraintsPlainOk sys = true := by
    simpa [keyedPlainOk, hfam] using hplain
  refine ⟨fun d claimsBytes proofBytes maxLogDeg? h => ?_, ?_⟩
  · have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw) hck d
    have h' := verifyBatchBytes_pinnedOf hdec (by simpa [keyWith] using hpin) h
    rwa [aiurProfile_keyWith hbs d] at h'
  · exact VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field hw hck hs
      hT (aiurProfile_multiArity hfloor) hbl hqn hqpow
      (by have := (keyFloorOk_spec hfloor).2; show key.params.commitPowBits ≤ 64; omega)
      hadm hpinOk hmainOk hpl s₀

/-- **Field-balance soundness of `verifyBatchBytes` for pinned keys without fixed traces.**

`key` decodes from `vkBytes`, passes `keyOk`, `keyedBaseOk` and `keyedPlainOk`, and has no fixed
trace (`noFixedOk`); `sys` is its pinned system. With `P = aiurProfile key`: `verifyBatchBytes`
accepts on `encodeKey key` only what `P.verifyBytesPinnedOf keyedDigest` accepts; and the
probability that an adversary with at most `Q` queries outputs claims, messages and a proof that
`P.verifyBytesPinnedOf G` accepts, for an oracle `G` agreeing with the final log, while the
decoded preamble does not satisfy `BatchStatementHoldsFieldPlain` (with no fixed columns), is at
most `(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (c (Q + N) + S · shardQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`. -/
theorem soundness_verifyBatchBytes_pinned_noFixed_field {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hnf : noFixedOk key = true) (hs : key.toPinnedSystem = some sys)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        verifyBatchBytes (encodeKey key) claimsBytes proofBytes maxLogDeg? = true →
          (aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey key) claimsBytes
            (proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
      let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
      let c := P.bounds.shards + 11
      ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey key) (output out.1).1 (output out.1).2.1
                    (output out.1).2.2 = true) ∧
                ¬ BatchStatementHoldsFieldPlain GoldilocksExt3.starkModel sys
                  (VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (pinnedBatchOf (output out.1).2.2).batch.preamble)
              (byteExperiment verifyM (adv (encodeKey key)) fun a => pinnedBatchOf (output a).2.2)
                [] ≤
              ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
                3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                  1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨hpin, hfloor, -, -, -, -, -, -, -⟩ := keyOk_checks hkey
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hck : key.check = true := by
    unfold decodeKey at hk
    split at hk
    · split at hk
      · rename_i hc; cases hk; exact hc
      · cases hk
    · cases hk
  have hfam : familySystem key = some sys := by simp [familySystem, hnf, hs]
  simp only [keyedBaseOk, hnf, Bool.true_or, hfam, Bool.true_and, Bool.and_eq_true] at hbase
  obtain ⟨⟨hadm, hpinOk⟩, hmainOk⟩ := hbase
  have hpl : Stark.Admissible.constraintsPlainOk sys = true := by
    simpa [keyedPlainOk, hfam] using hplain
  have hnf' : sys.preprocessedIndices.all Option.isNone = true := by
    simpa [noFixedOk, hs] using hnf
  have hdec : decodeKey (encodeKey key) = some key :=
    Wire.decodeKey_encodeKey key (Wire.Key.wireOk_spec hw) hck
  refine ⟨fun claimsBytes proofBytes maxLogDeg? h => verifyBatchBytes_pinnedOf hdec hpin h, ?_⟩
  exact VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field hw hck hs
    hnf' (aiurProfile_multiArity hfloor) hbl hqn hqpow
    (by have := (keyFloorOk_spec hfloor).2; show key.params.commitPowBits ≤ 64; omega)
    hadm hpinOk hmainOk hpl s₀

/-! ## The field-balance statements at the tight bound, with base-field tables

CertiFRI's base-field statements at the tight bound (CertiFRI `e397580`): the event is that an
accepted batch fails `BatchStatementHoldsFieldPlainBase` (the plain field statement, with
base-field tables for the stage-1 tuples), and the bound `tightBound S N_T N SQ Q W` charges the
adversary by its transcript load `W` instead of the shard bound:
`(5 M₀ + SQ) / 2 ^ 128 + 3 (M + SQ + N_T) ^ 2 / 2 ^ 257 + (M₀ (M₀ - 1) + M₀) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, `M₀ = (N_T + Q) + (N_T + N)`, `M = (2 N_T + N)(S + 10) + W + 9 Q`.
Every adversary with at most `Q` queries has load at most `Q (S + 1)`. The hypotheses are those of
`soundness_verifyBatchBytes_pinned_keyed_field` and `_noFixed_field`, which `ix verify` checks
(`ixVerifyAccepts_spec`, `FixedTables.programKeyCheck_spec`, CertiFRI's bundled key checker). -/

open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound in
/-- **Field-balance soundness of `verifyBatchBytes` for pinned keys generated from fixed traces,
with base-field tables, at the tight bound.** The hypotheses of
`soundness_verifyBatchBytes_pinned_keyed_field`; the bound `tightBound`. -/
theorem soundness_verifyBatchBytes_pinned_keyed_field_tight {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hkey : keyOk key = true) (hbase : keyedBaseOk key = true)
    (hplain : keyedPlainOk key = true) (hfix : noFixedOk key = false)
    (hs : (templateKey key).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes maxLogDeg? = true →
          (aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey (keyWith key d))
            claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
      let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1)) (output out.1.2).1
                    (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
                  Goldilocks.toZMod P.bounds (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
              tightBound P.bounds.shards NT N SQ Q W := by
  obtain ⟨hpin, hfloor, _, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hfam : familySystem key = some sys := by simp [familySystem, hfix, hs]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hck, ⟨hadm, hpinOk⟩, hmainOk⟩ := hbase
  have hpl : Stark.Admissible.constraintsPlainOk sys = true := by
    simpa [keyedPlainOk, hfam] using hplain
  refine ⟨fun d claimsBytes proofBytes maxLogDeg? h => ?_, ?_⟩
  · have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw) hck d
    have h' := verifyBatchBytes_pinnedOf hdec (by simpa [keyWith] using hpin) h
    rwa [aiurProfile_keyWith hbs d] at h'
  · exact VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight
      hw hck hs hT (aiurProfile_multiArity hfloor) hbl hqn hqpow
      (by have := (keyFloorOk_spec hfloor).2; show key.params.commitPowBits ≤ 64; omega)
      hadm hpinOk hmainOk hpl s₀

open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound in
/-- **Field-balance soundness of `verifyBatchBytes` for pinned keys without fixed traces, with
base-field tables, at the tight bound.** The hypotheses of
`soundness_verifyBatchBytes_pinned_noFixed_field`; the bound `tightBound S 0 N SQ Q W`. -/
theorem soundness_verifyBatchBytes_pinned_noFixed_field_tight {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hnf : noFixedOk key = true) (hs : key.toPinnedSystem = some sys)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        verifyBatchBytes (encodeKey key) claimsBytes proofBytes maxLogDeg? = true →
          (aiurProfile key).verifyBytesPinnedOf keyedDigest (encodeKey key) claimsBytes
            (proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
      let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey key) (output out.1).1 (output out.1).2.1
                    (output out.1).2.2 = true) ∧
                ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
                  (VerifyBytesPinnedNoFixed.emptyTrace sys) Goldilocks.toZMod P.bounds
                  (pinnedBatchOf (output out.1).2.2).batch.preamble)
              (byteExperiment verifyM (adv (encodeKey key)) fun a => pinnedBatchOf (output a).2.2)
                [] ≤
              tightBound P.bounds.shards 0 N SQ Q W := by
  obtain ⟨hpin, hfloor, -, -, -, -, -, -, -⟩ := keyOk_checks hkey
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hck : key.check = true := by
    unfold decodeKey at hk
    split at hk
    · split at hk
      · rename_i hc; cases hk; exact hc
      · cases hk
    · cases hk
  have hfam : familySystem key = some sys := by simp [familySystem, hnf, hs]
  simp only [keyedBaseOk, hnf, Bool.true_or, hfam, Bool.true_and, Bool.and_eq_true] at hbase
  obtain ⟨⟨hadm, hpinOk⟩, hmainOk⟩ := hbase
  have hpl : Stark.Admissible.constraintsPlainOk sys = true := by
    simpa [keyedPlainOk, hfam] using hplain
  have hnf' : sys.preprocessedIndices.all Option.isNone = true := by
    simpa [noFixedOk, hs] using hnf
  have hdec : decodeKey (encodeKey key) = some key :=
    Wire.decodeKey_encodeKey key (Wire.Key.wireOk_spec hw) hck
  refine ⟨fun claimsBytes proofBytes maxLogDeg? h => verifyBatchBytes_pinnedOf hdec hpin h, ?_⟩
  exact VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed_plain_field_base_tight
    hw hck hs hnf' (aiurProfile_multiArity hfloor) hbl hqn hqpow
    (by have := (keyFloorOk_spec hfloor).2; show key.params.commitPowBits ≤ 64; omega)
    hadm hpinOk hmainOk hpl s₀

/-! ## Counting the messages of an accepted batch

The field-balance statement gives balance by fingerprint polynomial in the field. Under the weight
check `keyedWeightOk` and with batch messages of multiplicity `±1` (`messagesUnitOk`, which the
closure pairs of an Aiur batch have), it becomes a count over the integers: the senders have an
integer lift within `balanceWeight`, their net count by fingerprint polynomial cancels against the
multiplicities of the table receivers, and the messages up to trailing zeros sent and received
are equal multisets. -/

section Counting

open Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark.Model

/-- The weight check of a key is `Model.balanceKeyOk'` on the system of its family. -/
theorem keyedWeightOk_spec {key : Key} {sys : System Goldilocks Digest}
    (hfam : familySystem key = some sys) (h : keyedWeightOk key = true) :
    balanceKeyOk' Goldilocks.order (aiurProfile key).bounds sys = true := by
  simpa [keyedWeightOk, hfam] using h

/-- The system of a key's family is that of its template for a key with fixed traces. -/
theorem familySystem_of_fixed {key : Key} {sys : System Goldilocks Digest}
    (hfix : noFixedOk key = false) (hs : (templateKey key).toPinnedSystem = some sys) :
    familySystem key = some sys := by
  simp [familySystem, hfix, hs]

/-- The system of a key's family is its own for a key without fixed traces. -/
theorem familySystem_of_noFixed {key : Key} {sys : System Goldilocks Digest}
    (hnf : noFixedOk key = true) (hs : key.toPinnedSystem = some sys) :
    familySystem key = some sys := by
  simp [familySystem, hnf, hs]

/-- **Counting by fingerprint polynomial in an accepted batch.** For a preamble satisfying the
field-balance statement of the key's family at the bounds of its profile, a key that passes
`keyedWeightOk` and batch messages of multiplicity `±1`: the witness has senders with an integer
lift `S` of total weight at most `balanceWeight`, and for every fingerprint polynomial the net
count of the senders cancels against the sum of the multiplicities of the table receivers with
that fingerprint (`TableBalanceBy hornerPoly`). -/
theorem tableBalanceFp_of_field {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {pre : Stark.BatchPreamble Goldilocks Digest}
    (hfam : familySystem key = some sys) (hW : keyedWeightOk key = true)
    (hu : messagesUnitOk pre.messages = true)
    (h : BatchStatementHoldsFieldPlain GoldilocksExt3.starkModel sys T (aiurProfile key).bounds
      pre) :
    ∃ w, FieldWitnessPlain GoldilocksExt3.starkModel sys T (aiurProfile key).bounds pre w ∧
      ∃ S : List (ℤ × List Fp3Model),
        S.map (fun it => ((it.1 : Fp3Model), it.2)) =
          sendersOf (batchItemsJT GoldilocksExt3.starkModel sys (keyRecv sys) pre w) ∧
        (S.map fun it => it.1.natAbs).sum ≤ balanceWeight (aiurProfile key).bounds sys ∧
        TableBalanceBy hornerPoly S
          (receiversOf (batchItemsJT GoldilocksExt3.starkModel sys (keyRecv sys) pre w)) := by
  have : CharP Fp3Model Goldilocks.order := Cryptix.CertiFRI.P3.Exec.charP_fp3Model
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw, hw.tableBalanceFp (keyedWeightOk_spec hfam hW) hu⟩

/-- **Integer balance up to trailing zeros in an accepted batch.** Under the hypotheses of
`tableBalanceFp_of_field`: the senders have an integer lift `S` within `balanceWeight`, table
balance holds for the messages with their trailing zeros dropped, and there are integers `R` for
the receivers, summing over the receivers of each trimmed message to their multiplicities in the
field, with which the trimmed messages sent and received are equal multisets. A message and the
same message followed by zeros are one message here: grouped circuits pad the call of a short
function with zeros up to the arity of the group. -/
theorem intBalancedTrim_of_field {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {pre : Stark.BatchPreamble Goldilocks Digest}
    (hfam : familySystem key = some sys) (hW : keyedWeightOk key = true)
    (hu : messagesUnitOk pre.messages = true)
    (h : BatchStatementHoldsFieldPlain GoldilocksExt3.starkModel sys T (aiurProfile key).bounds
      pre) :
    ∃ w, FieldWitnessPlain GoldilocksExt3.starkModel sys T (aiurProfile key).bounds pre w ∧
      ∃ S R : List (ℤ × List Fp3Model),
        S.map (fun it => ((it.1 : Fp3Model), it.2)) =
          sendersOf (batchItemsJT GoldilocksExt3.starkModel sys (keyRecv sys) pre w) ∧
        (S.map fun it => it.1.natAbs).sum ≤ balanceWeight (aiurProfile key).bounds sys ∧
        TableBalanceBy trimZeros S
          (receiversOf (batchItemsJT GoldilocksExt3.starkModel sys (keyRecv sys) pre w)) ∧
        R.map Prod.snd = (receiversOf (batchItemsJT GoldilocksExt3.starkModel sys (keyRecv sys)
          pre w)).map (fun t => trimZeros t.2) ∧
        (∀ m, ((netBy id R m : ℤ) : Fp3Model) = (((receiversOf (batchItemsJT
          GoldilocksExt3.starkModel sys (keyRecv sys) pre w)).filter
            fun t => trimZeros t.2 = m).map Prod.fst).sum) ∧
        IntBalancedBy id ((S.map fun it => (it.1, trimZeros it.2)) ++ R) ∧
        sentMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) =
          receivedMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) := by
  have : CharP Fp3Model Goldilocks.order := Cryptix.CertiFRI.P3.Exec.charP_fp3Model
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw, hw.intBalancedTrim (keyedWeightOk_spec hfam hW) hu⟩

/-- In Goldilocks, `m + 1 = 0` is `m = -1`. -/
theorem eq_neg_one_of_add_one {m : Goldilocks} (h : m.add Goldilocks.one = Goldilocks.zero) :
    m = -1 := by
  have h1 : Goldilocks.toZMod (m + 1) = Goldilocks.toZMod 0 := congrArg Goldilocks.toZMod h
  rw [Goldilocks.toZMod_add, Goldilocks.toZMod_one, Goldilocks.toZMod_zero] at h1
  have h2 : Goldilocks.toZMod m = Goldilocks.toZMod (-1) := by
    rw [Goldilocks.toZMod_neg, Goldilocks.toZMod_one]
    exact eq_neg_of_add_eq_zero_left h1
  exact of_decide_eq_true ((Goldilocks.beq_iff_toZMod m (-1)).mpr h2)

/-- **The batch messages the message policy admits have multiplicity `±1`**: the closure pairs
of `messagesOk` are pulls of multiplicity `-1` and pushes of multiplicity `1`. -/
theorem messagesUnitOk_of_messagesOk {key : Key} {shards : Nat}
    {msgs : Array (Stark.BatchMessage Goldilocks)} (h : messagesOk key shards msgs = true) :
    messagesUnitOk msgs = true := by
  simp only [messagesOk, Bool.and_eq_true] at h
  have hc := checkClosurePairs_multiplicities h.1.1
  unfold messagesUnitOk
  rw [Array.all_eq_true]
  intro i hi
  show (msgs[i].multiplicity == 1 || msgs[i].multiplicity == -1) = true
  rw [Bool.or_eq_true]
  rcases hc i (by simpa using hi) with hm | hm
  · simp only [Array.getElem_map] at hm
    exact Or.inr (decide_eq_true (eq_neg_one_of_add_one hm))
  · simp only [Array.getElem_map] at hm
    exact Or.inl (decide_eq_true hm)

/-- **An accepted pinned batch has unit messages**: the hypothesis `messagesUnitOk` of
`tableBalanceFp_of_field` and `intBalancedTrim_of_field` holds for the preamble of every batch
`verifyBatchBytesPinned` accepts. -/
theorem messagesUnitOk_of_verifyBatchBytesPinned {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true) :
    ∃ pb, Wire.decodeBatchPinned proofBytes = some pb ∧
      messagesUnitOk pb.batch.preamble.messages = true := by
  obtain ⟨_, pb, -, hb, -, hm⟩ := verifyBatchBytesPinned_messages h
  exact ⟨pb, hb, messagesUnitOk_of_messagesOk hm⟩

end Counting

/-! ## The integer-balance statements

CertiFRI's integer-balance statements conclude `BatchStatementHolds`, with the messages balanced
over the integers message by message, but need the channel check `keyedBalanceOk`, which the
IxVM, recursive verifier and aggregation keys fail, and the statement checks on the accepted
statement. -/

/-- **Integer-balance soundness of `verifyBatchBytes` for pinned keys generated from fixed
traces.**

`key` passes the verifier's key checks (`keyOk`), the checks of the generated-key statements
every Aiur key passes (`keyedBaseOk`), and the integer-balance check (`keyedBalanceOk`), and has
fixed traces; `sys` is the pinned system of its template and `T` fixed traces of its shape
(`fixedTraceOk`). With `P = statementProfile key`:

* for every root `d`, `verifyBatchBytes` on the bytes of `keyWith key d` accepts, for a statement
  that passes the statement checks (`statementOkBytes`), only what `P.verifyBytesPinnedOf
  keyedDigest` accepts, with the messages the proof carries;
* in the experiment that generates the key from `T` with the oracle and runs an adversary with at
  most `Q` queries on its bytes, the probability that `P.verifyBytesPinnedOf G` accepts the
  adversary's claims, messages and proof, for an oracle `G` agreeing with the final log, while
  the decoded preamble does not satisfy `BatchStatementHolds` for `T`, is at most CertiFRI's
  bound `(5 M₀ + S · shardQ) / 2 ^ 128 + 3 (c M₀ + S · shardQ + N_T) ^ 2 / 2 ^ 257
  + (M₀ (M₀ - 1) + M₀) / 2 ^ 256 + c M₀ (c M₀ + 1) / 2 ^ 257`, `N_T = fixedRootQueries`,
  `N = pinnedBatchQueries q S`, `M₀ = (N_T + Q) + (N_T + N)`, `c = S + 11`.

`keyedBalanceOk` fails on the IxVM, recursive verifier and aggregation keys. -/
theorem soundness_verifyBatchBytes_pinned_keyed {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hkey : keyOk key = true) (hbase : keyedBaseOk key = true)
    (hbal : keyedBalanceOk key = true) (hfix : noFixedOk key = false)
    (hs : (templateKey key).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes maxLogDeg? = true →
        statementOkBytes (encodeKey (keyWith key d)) claimsBytes (proofMessagesBytes proofBytes)
          = true →
          (statementProfile key).verifyBytesPinnedOf keyedDigest (encodeKey (keyWith key d))
            claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := statementProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
      let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
      let c := P.bounds.shards + 11
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1)) (output out.1.2).1
                    (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                ¬ BatchStatementHolds GoldilocksExt3.starkModel sys T P.bounds
                  (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
              (byteExperiment verifyM (keyedAdversary key sys T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
              ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
                3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                    ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                  1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                    (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨hpin, hfloor, sysk, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hfam : familySystem key = some sys := by simp [familySystem, hfix, hs]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hck, ⟨hadm, hpinOk⟩, hmainOk⟩ := hbase
  simp only [keyedBalanceOk, hfam] at hbal
  refine ⟨fun d claimsBytes proofBytes maxLogDeg? h hst => ?_, ?_⟩
  · have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw) hck d
    have h' := verifyBatchBytes_statementOf hdec (by simpa [keyWith] using hpin) h hst
    rwa [statementProfile, aiurProfile_keyWith hbs d] at h'
  · exact VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_checked hw hck hs hT
      (statementProfile_multiArity hfloor) hbl hqn hqpow
      (by have := (keyFloorOk_spec hfloor).2; show key.params.commitPowBits ≤ 64; omega)
      hadm hpinOk hmainOk hbal rfl s₀

/-- **Integer-balance soundness of `verifyBatchBytes` for pinned keys without fixed traces.**

`key` decodes from `vkBytes`, passes `keyOk`, `keyedBaseOk` and `keyedBalanceOk`, and has no fixed
trace (`noFixedOk`); `sys` is its pinned system. With `P = statementProfile key`:
`verifyBatchBytes` accepts on `encodeKey key`, for a statement that passes the statement checks,
only what `P.verifyBytesPinnedOf keyedDigest` accepts; and the probability that an adversary with
at most `Q` queries outputs claims, messages and a proof that `P.verifyBytesPinnedOf G` accepts,
for an oracle `G` agreeing with the final log, while the decoded preamble does not satisfy
`BatchStatementHolds` (with no fixed columns), is at most
`(5 (Q + N) + S · shardQ) / 2 ^ 128 + 3 (c (Q + N) + S · shardQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`. -/
theorem soundness_verifyBatchBytes_pinned_noFixed {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hbal : keyedBalanceOk key = true)
    (hnf : noFixedOk key = true) (hs : key.toPinnedSystem = some sys)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        verifyBatchBytes (encodeKey key) claimsBytes proofBytes maxLogDeg? = true →
        statementOkBytes (encodeKey key) claimsBytes (proofMessagesBytes proofBytes) = true →
          (statementProfile key).verifyBytesPinnedOf keyedDigest (encodeKey key) claimsBytes
            (proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := statementProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
      let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
      let c := P.bounds.shards + 11
      ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey key) (output out.1).1 (output out.1).2.1
                    (output out.1).2.2 = true) ∧
                ¬ BatchStatementHolds GoldilocksExt3.starkModel sys
                  (VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                  (pinnedBatchOf (output out.1).2.2).batch.preamble)
              (byteExperiment verifyM (adv (encodeKey key)) fun a => pinnedBatchOf (output a).2.2)
                [] ≤
              ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
                3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
                (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                  1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨hpin, hfloor, -, -, -, -, -, -, -⟩ := keyOk_checks hkey
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hck : key.check = true := by
    unfold decodeKey at hk
    split at hk
    · split at hk
      · rename_i hc; cases hk; exact hc
      · cases hk
    · cases hk
  have hfam : familySystem key = some sys := by simp [familySystem, hnf, hs]
  simp only [keyedBaseOk, hnf, Bool.true_or, hfam, Bool.true_and, Bool.and_eq_true] at hbase
  obtain ⟨⟨hadm, hpinOk⟩, hmainOk⟩ := hbase
  simp only [keyedBalanceOk, hfam] at hbal
  have hnf' : sys.preprocessedIndices.all Option.isNone = true := by
    simpa [noFixedOk, hs] using hnf
  have hdec : decodeKey (encodeKey key) = some key :=
    Wire.decodeKey_encodeKey key (Wire.Key.wireOk_spec hw) hck
  refine ⟨fun claimsBytes proofBytes maxLogDeg? h hst =>
    verifyBatchBytes_statementOf hdec hpin h hst, ?_⟩
  exact VerifyBytesPinnedNoFixed.verifyBytesPinned_soundness_v6_569_noFixed hw hck hs hnf'
    (statementProfile_multiArity hfloor) hbl hqn hqpow
    (by have := (keyFloorOk_spec hfloor).2; show key.params.commitPowBits ≤ 64; omega)
    hadm hpinOk hmainOk hbal rfl s₀

end Ix.Cert.MultiStark.Pinned
