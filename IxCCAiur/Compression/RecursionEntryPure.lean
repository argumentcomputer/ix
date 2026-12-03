import IxCCAiur.Compression.CompressWrapPure

/-! # Pure mirror of the recursive verifier's entry point (`RecursionEntryPure`)

`MultiStark::verify_multi_stark_proof(system_digest, claims_digest)`
(`MultiStark/MultiStark/Modules/Recursion.lean`) is the entry point of
`MultiStark.recursionProgram`. Its public inputs are the packed BLAKE3 digests of the system
(verifying key) bytes and of the claims bytes. It

1. reads the system bytes from channel `1`, checks `pack_digest(hash(sbytes)) = system_digest`,
   decodes them with `SystemDeserialize::read_system` and rejects trailing bytes;
2. reads the claims bytes from channel `2`, checks `pack_digest(hash(cbytes)) = claims_digest`,
   decodes them with `StarkVerifier::read_claims` and rejects trailing bytes;
3. decodes the batch proof from channel `0` at the key's pinning flag, consuming exactly the
   hinted length, runs `StarkVerifier::verify_batch` and checks that the batch's claims are the
   decoded claims (`verify_batch_at`).

`verifyMultiStarkProofWithFloor` is that function over the mirror's `ByteList` ADTs, with the
three channel contents as explicit arguments. Step 3 is `verifyBatchBytesCore`, which is the body
of `CompressWrapPure.verifyRootBytesWithFloor` after its reserved-word and statement checks: the
deployed `CompressWrap::verify_root` checks those two and then calls
`verify_multi_stark_proof` on the packed key and claims digests it computed.
`verifyMultiStarkProofPure` enforces the security floor, as the deployed verifier does.
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire CompressWrapPure

namespace RecursionEntryPure

/-- `1` iff the two packed digests agree word for word, else `0`. -/
@[circuit_noinline]
def digestWordsEqNat (a b : Digest32Words) : Nat :=
  if a.w0 != b.w0 || a.w1 != b.w1 || a.w2 != b.w2 || a.w3 != b.w3 ||
     a.w4 != b.w4 || a.w5 != b.w5 || a.w6 != b.w6 || a.w7 != b.w7 then 0
  else 1

/-- Decode the system, the claims and the batch proof canonically (no trailing bytes), verify the
batch and compare its claims with the decoded claims (`read_system`, `read_claims`,
`verify_batch_at`). Returns `1` on acceptance and `0` otherwise. -/
@[circuit_noinline]
def verifyBatchBytesCore (enforceFloor : Nat) (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  let pSys := readSystem keyBytes
  if pSys.ok == 0 then 0
  else
    let pClaims := readClaims claimsBytes
    if pClaims.ok == 0 then 0
    else
      let pBatch := readBatchProof pSys.val.params.pinning proofBytes
      if pBatch.ok == 0 then 0
      else
        let vb := verifyBatchWithFloor enforceFloor pSys.val pBatch.val
        if vb.ok == 0 then 0
        else assertSameClaims vb.claims pClaims.val

/-- `MultiStark::verify_multi_stark_proof` with a configurable security-floor toggle
(`enforceFloor = 1` is the deployed verifier). -/
@[circuit_noinline]
def verifyMultiStarkProofWithFloor (enforceFloor : Nat) (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) systemDigest == 0 then 0
  else if digestWordsEqNat (packDigest (blake3HashBytes claimsBytes)) claimsDigest == 0 then 0
  else verifyBatchBytesCore enforceFloor sysBytes claimsBytes proofBytes

/-- **`MultiStark::verify_multi_stark_proof(system_digest, claims_digest)`**: returns `1` iff
1. `packDigest (BLAKE3 sysBytes) = systemDigest` and `packDigest (BLAKE3 claimsBytes) = claimsDigest`,
2. `sysBytes`, `claimsBytes` and `proofBytes` decode canonically with no trailing bytes, and
3. the batch verifies under the production security floor with claims equal to the decoded
   claims. -/
@[circuit_inline]
def verifyMultiStarkProofPure (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  verifyMultiStarkProofWithFloor 1 systemDigest claimsDigest sysBytes claimsBytes proofBytes

/-- **`Aggregation::aggr_load_sys(kind, …)` then `Aggregation::aggr_verify_child(sys, key)`**: the
child's system bytes hash to the IxVM key digest (`kind = 0`) or to the aggregator's own key
digest (`kind ≠ 0`), and the decode/verify core accepts the child's claims and proof bytes. The
claims bytes are not hashed: `verify_batch_at` compares them with the batch's claims. Returns
`1` on acceptance and `0` otherwise. -/
@[circuit_noinline]
def aggrVerifyChildBytes (kind : Nat) (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  let expected := if kind == 0 then ixvmVkDigest else selfVkDigest
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) expected == 0 then 0
  else verifyBatchBytesCore 1 sysBytes claimsBytes proofBytes

#guard digestWordsEqNat ⟨1, 2, 3, 4, 5, 6, 7, 8⟩ ⟨1, 2, 3, 4, 5, 6, 7, 8⟩ == 1
#guard digestWordsEqNat ⟨1, 2, 3, 4, 5, 6, 7, 8⟩ ⟨1, 2, 3, 4, 5, 6, 7, 9⟩ == 0
#guard verifyMultiStarkProofPure (packDigest (blake3HashBytes .nil))
  (packDigest (blake3HashBytes .nil)) .nil .nil .nil == 0

end RecursionEntryPure
