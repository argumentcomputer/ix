import Ix.Cert.MultiStark.Verifier
import CertiFriProofs.P3.VerifyBytesPinnedSound

/-! # Soundness of the Ix batch verifier on pinned keys (`Ix.Cert.MultiStark.PinnedSoundness`)

`soundness_verifyBatchBytes_pinned_v6_569` is the random-oracle soundness statement of
`Ix.Cert.MultiStark.verifyBatchBytes`, the Lean verifier Ix runs, on every verifying key with
stage-1 pinning at the production parameters (`logBlowup 2`, at least `128` queries, query proof
of work `20`). It is CertiFRI's
`CertiFri.P3.VerifyBytesPinnedSound.verifyBytesPinned_soundness_v6_569_final` (CertiFRI `836e28d`)
instantiated at the key's Aiur profile (`Pinned.aiurProfile`), with every hypothesis that theorem
takes on the key and the profile discharged by the key checks `verifyBatchBytes` runs
(`Pinned.keyOk`):

* `decodeKey vkBytes = some key` and `key.toPinnedSystem = some sys`: the key decodes and carries
  the pinning flag (`Pinned.keyOk_checks`);
* `P.multiArity = false` and `P.fri.commitPowBits ≤ 64`: the Aiur security floor fixes binary
  folding and at most `32` bits of grinding (`keyFloorOk_spec`);
* `sys.admissible`, `Admissible.pinningOk` at `L = 5` for the profile's bounds and
  `Admissible.mainWidthOk`: key acceptance (`Pinned.keyAdmissionOk`).

The FRI parameters (`logBlowup = 2`, `128 ≤ numQueries`, `queryPowBits = 20`) are hypotheses:
the theorem is stated at the parameters CertiFRI proves. The query-bound side condition
`6 · (M + S · shardQueriesPinnedSponge) ≤ 2 ^ 128` is part of the statement, as upstream.

The link to the executable verifier is `verifyBatchBytes_pinnedOf`: whenever `verifyBatchBytes`
accepts on such a key, `Profile.verifyBytesPinnedOf keyedDigest` accepts, which is the event the
probability bound is about at the oracle `keyedDigest` (`Profile.verifyBytesPinnedOf_keyedDigest`).
The theorem has no hypothesis beyond these: no transcript-simulation or coupling statement.
-/

namespace Ix.Cert.MultiStark.Pinned

open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned Encoding
open CertiFri.Stark (Profile System)
open CertiFri.P3.Wire (Key decodeKey)

/-- The Aiur security floor fixes binary folding and at most `32` bits of commit-phase
grinding. -/
theorem keyFloorOk_spec {p : CertiFri.P3.Wire.KeyParams} (h : keyFloorOk p = true) :
    p.maxLogArity = 1 ∧ p.commitPowBits ≤ 32 := by
  simp only [keyFloorOk, Aiur.meetsSecurityFloor, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1.1.1.1.2, ?_⟩
  have := h.1.1.1.1.1.2
  simpa [Aiur.maxProofOfWorkBits] using this

/-- The Aiur profile of a key that passes the floor folds by two. -/
theorem aiurProfile_multiArity {key : Key} (h : keyFloorOk key.params = true) :
    (aiurProfile key).multiArity = false := by
  have h1 := (keyFloorOk_spec h).1
  simp [Profile.multiArity, aiurProfile, CertiFri.P3.Wire.KeyParams.toFriParams, h1]

/-- **The executable verifier and the verifier of the soundness statement**: on a key with
stage-1 pinning, acceptance by `verifyBatchBytes` is acceptance by
`Profile.verifyBytesPinnedOf keyedDigest` under the key's Aiur profile. -/
theorem verifyBatchBytes_pinnedOf {vkBytes : ByteArray} {key : Key}
    (hk : decodeKey vkBytes = some key) (hpin : key.params.stage1Pinning = true)
    {claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat}
    (h : verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    (aiurProfile key).verifyBytesPinnedOf keyedDigest vkBytes claimsBytes proofBytes = true := by
  rw [Profile.verifyBytesPinnedOf_keyedDigest]
  exact (verifyBatchBytes_pinned_eq_true hk hpin h).2.2

/-- **Random-oracle soundness of `Ix.Cert.MultiStark.verifyBatchBytes` on pinned keys.**

For a verifying key `vkBytes` that decodes to a key passing the pinned verifier's key checks
(`keyOk`, which `verifyBatchBytes` runs before accepting anything for a pinned key,
`verifyBatchBytes_pinned_eq_true`), at `logBlowup 2`, at least `128` queries and query proof of
work `20`: the key's pinned system `sys` exists; every acceptance by `verifyBatchBytes` is an
acceptance by `Profile.verifyBytesPinnedOf keyedDigest` under the key's Aiur profile `P`; and, with
`N = pinnedBatchQueries q S` (`q` the number of queries, `S = 2 ^ 16` the profile's shard bound)
and `M = (S + 11) · (Q + N)`, an adversary with at most `Q` queries outputs claims and a proof that
`P.verifyBytesPinnedOf G` accepts, for an oracle `G` agreeing with the final log, while the decoded
batch is bad for every ideal log and oracle, with probability at most
`(M + S · shardQueriesPinnedSponge) / 2 ^ 128 + ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256
+ M (M + 1) / 2 ^ 257`, whenever `6 · (M + S · shardQueriesPinnedSponge) ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchBytes_pinned_v6_569 {vkBytes : ByteArray} {key : Key}
    (hk : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    ∃ sys, key.toPinnedSystem = some sys ∧
      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
          (aiurProfile key).verifyBytesPinnedOf keyedDigest vkBytes claimsBytes proofBytes
            = true) ∧
      let P := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
      let c := P.bounds.shards + 11
      let slots := max P.fri.numQueries sys.fri.numQueries + 1
      ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
        ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
          6 * (c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32)
            ≤ 2 ^ 128 →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G vkBytes (output out.1).1 (output out.1).2 = true) ∧
                ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                    32 slots 64))
                  (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model
                    32 slots 64 x),
                  BatchViolatesPinnedJ s₀ GoldilocksExt3.starkModel sys (569 / 1024) l' f
                    (pinnedBatchOf (output out.1).2))
              (byteExperiment verifyM adv fun a => pinnedBatchOf (output a).2) [] ≤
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

end Ix.Cert.MultiStark.Pinned
