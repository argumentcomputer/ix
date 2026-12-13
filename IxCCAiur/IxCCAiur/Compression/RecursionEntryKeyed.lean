import IxCCAiur.Compression.RecursionEntryPure

/-! # Batch verification against a decoded, fixed verifying key

`verifyBatchBytesCore` decodes the verifying key from bytes on every run. When the key is a
compile-time constant `vk0`, the decode can happen once, off-circuit: if
`readSystem vk0 = ⟨1, K0, .nil⟩` then `verifyBatchBytesCore f vk0` and `verifyBatchKeyedCore f K0`
agree on every claims and proof input (`verifyBatchBytesCore_eq_keyed`).

`verifyFixedHopKeyed` is the fixed-hop verifier with both the key digest `D0` and the decoded key
`K0` as constants. Under `blake3HashBytes vk0 = D0` and the decode fact, it agrees with
`RecCEntries.verifyFixedHopWith (packDigest D0)` run on key bytes `vk0`
(`verifyFixedHopWith_eq_keyed`). The accepted statement is therefore the same, with the key
witness fixed to `vk0`.
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire CompressWrapPure

namespace RecursionEntryKeyed

/-- `verifyBatchBytesCore` with the system key already decoded. -/
@[circuit_noinline]
def verifyBatchKeyedCore (enforceFloor : Nat) (sys : SysKey) (claimsBytes proofBytes : ByteList) :
    Nat :=
  let pClaims := readClaims claimsBytes
  if pClaims.ok == 0 then 0
  else
    let pBatch := readBatchProof sys.params.pinning proofBytes
    if pBatch.ok == 0 then 0
    else
      let vb := verifyBatchWithFloor enforceFloor sys pBatch.val
      if vb.ok == 0 then 0
      else assertSameClaims vb.claims pClaims.val

theorem verifyBatchBytesCore_eq_keyed (enforceFloor : Nat) (vk0 : ByteList) (K0 : SysKey)
    (hSys : readSystem vk0 = { ok := 1, val := K0, rest := .nil })
    (claimsBytes proofBytes : ByteList) :
    RecursionEntryPure.verifyBatchBytesCore enforceFloor vk0 claimsBytes proofBytes =
      verifyBatchKeyedCore enforceFloor K0 claimsBytes proofBytes := by
  have h10 : ((1 : Nat) == 0) = false := rfl
  simp only [RecursionEntryPure.verifyBatchBytesCore, verifyBatchKeyedCore, hSys, h10,
    Bool.false_eq_true, ite_false]

/-- Fixed-hop verifier with the predecessor key digest `D0` and decoded key `K0` as constants. -/
@[circuit_noinline]
def verifyFixedHopKeyed (D0 : Digest32) (K0 : SysKey) (reserved statement : Digest32Words)
    (claims proof : ByteList) : Nat :=
  if reserved.w0 != 0 || reserved.w1 != 0 || reserved.w2 != 0 || reserved.w3 != 0 ||
     reserved.w4 != 0 || reserved.w5 != 0 || reserved.w6 != 0 || reserved.w7 != 0 then 0
  else
    let claimsDigest := blake3HashBytes claims
    let stmt := packDigest (blake3HashBytes (statementPreimage D0 claimsDigest))
    if RecursionEntryPure.digestWordsEqNat stmt statement == 0 then 0
    else verifyBatchKeyedCore 1 K0 claims proof

/-- The pinned-digest fixed hop of `rec-c` (`RecCEntries.verifyFixedHopWith`), restated here so
the equivalence does not depend on the scratch entry module. -/
def verifyFixedHopWith (pinned reserved statement : Digest32Words)
    (vk claims proof : ByteList) : Nat :=
  if reserved.w0 != 0 || reserved.w1 != 0 || reserved.w2 != 0 || reserved.w3 != 0 ||
     reserved.w4 != 0 || reserved.w5 != 0 || reserved.w6 != 0 || reserved.w7 != 0 then 0
  else
    let keyDigest := blake3HashBytes vk
    if RecursionEntryPure.digestWordsEqNat (packDigest keyDigest) pinned == 0 then 0
    else
      let claimsDigest := blake3HashBytes claims
      let stmt := packDigest (blake3HashBytes (statementPreimage keyDigest claimsDigest))
      if RecursionEntryPure.digestWordsEqNat stmt statement == 0 then 0
      else RecursionEntryPure.verifyBatchBytesCore 1 vk claims proof

theorem digestWordsEqNat_self (a : Digest32Words) : RecursionEntryPure.digestWordsEqNat a a = 1 := by
  simp [RecursionEntryPure.digestWordsEqNat]

theorem verifyFixedHopWith_eq_keyed (vk0 : ByteList) (D0 : Digest32) (K0 : SysKey)
    (hDigest : blake3HashBytes vk0 = D0)
    (hSys : readSystem vk0 = { ok := 1, val := K0, rest := .nil })
    (reserved statement : Digest32Words) (claims proof : ByteList) :
    verifyFixedHopWith (packDigest D0) reserved statement vk0 claims proof =
      verifyFixedHopKeyed D0 K0 reserved statement claims proof := by
  have h10 : ((1 : Nat) == 0) = false := rfl
  simp only [verifyFixedHopWith, verifyFixedHopKeyed, hDigest, digestWordsEqNat_self, h10,
    Bool.false_eq_true, ite_false, verifyBatchBytesCore_eq_keyed 1 vk0 K0 hSys]

end RecursionEntryKeyed
