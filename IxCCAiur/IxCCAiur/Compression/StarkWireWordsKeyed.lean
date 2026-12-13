import IxCCAiur.Compression.RecursionEntryKeyed
import IxCCAiur.Compression.StarkWireWordsBridge

/-! # Fixed-hop verifiers over the canonical-stream readers

`verifyFixedHopWith'`, `verifyBatchKeyedCore'` and `verifyFixedHopKeyed'` are the fixed-hop
verifiers of `RecursionEntryKeyed` with the claims and the batch proof decoded by the primed
readers of `StarkWireWords`. Each agrees with its unprimed definition when the claims and proof
streams are canonical, which holds for every stream the recursive entry ABI decodes.
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire CompressWrapPure

namespace RecursionEntryKeyed

/-- `verifyFixedHopWith` over `RecursionEntryPure.verifyBatchBytesCore'`. -/
@[circuit_noinline]
def verifyFixedHopWith' (pinned reserved statement : Digest32Words)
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
      else RecursionEntryPure.verifyBatchBytesCore' 1 vk claims proof

theorem verifyFixedHopWith'_eq (pinned reserved statement : Digest32Words) (vk : ByteList)
    {claims proof : ByteList} (hc : VerifierEntries.canonicalBytes claims)
    (hp : VerifierEntries.canonicalBytes proof) :
    verifyFixedHopWith' pinned reserved statement vk claims proof =
      verifyFixedHopWith pinned reserved statement vk claims proof := by
  simp only [verifyFixedHopWith', verifyFixedHopWith,
    RecursionEntryPure.verifyBatchBytesCore'_eq 1 vk
      ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hc)
      ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hp)]

/-- `verifyBatchKeyedCore` over the primed claims and batch-proof readers. -/
@[circuit_noinline]
def verifyBatchKeyedCore' (enforceFloor : Nat) (sys : SysKey) (claimsBytes proofBytes : ByteList) :
    Nat :=
  let pClaims := readClaims' claimsBytes
  if pClaims.ok == 0 then 0
  else
    let pBatch := readBatchProof' sys.params.pinning proofBytes
    if pBatch.ok == 0 then 0
    else
      let vb := verifyBatchWithFloor enforceFloor sys pBatch.val
      if vb.ok == 0 then 0
      else assertSameClaims vb.claims pClaims.val

theorem verifyBatchKeyedCore'_eq (enforceFloor : Nat) (sys : SysKey)
    {claimsBytes proofBytes : ByteList} (hc : VerifierEntries.canonicalBytes claimsBytes)
    (hp : VerifierEntries.canonicalBytes proofBytes) :
    verifyBatchKeyedCore' enforceFloor sys claimsBytes proofBytes =
      verifyBatchKeyedCore enforceFloor sys claimsBytes proofBytes := by
  simp only [verifyBatchKeyedCore', verifyBatchKeyedCore,
    readClaims'_eq ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hc),
    readBatchProof'_eq _ ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hp)]

/-- `verifyFixedHopKeyed` over `verifyBatchKeyedCore'`. -/
@[circuit_noinline]
def verifyFixedHopKeyed' (D0 : Digest32) (K0 : SysKey) (reserved statement : Digest32Words)
    (claims proof : ByteList) : Nat :=
  if reserved.w0 != 0 || reserved.w1 != 0 || reserved.w2 != 0 || reserved.w3 != 0 ||
     reserved.w4 != 0 || reserved.w5 != 0 || reserved.w6 != 0 || reserved.w7 != 0 then 0
  else
    let claimsDigest := blake3HashBytes claims
    let stmt := packDigest (blake3HashBytes (statementPreimage D0 claimsDigest))
    if RecursionEntryPure.digestWordsEqNat stmt statement == 0 then 0
    else verifyBatchKeyedCore' 1 K0 claims proof

theorem verifyFixedHopKeyed'_eq (D0 : Digest32) (K0 : SysKey) (reserved statement : Digest32Words)
    {claims proof : ByteList} (hc : VerifierEntries.canonicalBytes claims)
    (hp : VerifierEntries.canonicalBytes proof) :
    verifyFixedHopKeyed' D0 K0 reserved statement claims proof =
      verifyFixedHopKeyed D0 K0 reserved statement claims proof := by
  simp only [verifyFixedHopKeyed', verifyFixedHopKeyed, verifyBatchKeyedCore'_eq 1 K0 hc hp]

/-- The pinned fixed hop on key bytes `vk0` agrees with the keyed primed verifier on canonical
claims and proof streams. -/
theorem verifyFixedHopWith_eq_keyed' (vk0 : ByteList) (D0 : Digest32) (K0 : SysKey)
    (hDigest : blake3HashBytes vk0 = D0)
    (hSys : readSystem vk0 = { ok := 1, val := K0, rest := .nil })
    (reserved statement : Digest32Words) {claims proof : ByteList}
    (hc : VerifierEntries.canonicalBytes claims) (hp : VerifierEntries.canonicalBytes proof) :
    verifyFixedHopWith (packDigest D0) reserved statement vk0 claims proof =
      verifyFixedHopKeyed' D0 K0 reserved statement claims proof := by
  rw [verifyFixedHopWith_eq_keyed vk0 D0 K0 hDigest hSys, verifyFixedHopKeyed'_eq D0 K0 _ _ hc hp]

end RecursionEntryKeyed
