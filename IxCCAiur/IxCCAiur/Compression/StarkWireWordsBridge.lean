import IxCCAiur.Compression.StarkWireWords
import IxCCAiur.Compression.VerifierEntries

/-! # Canonical-stream readers at the verifier entry (`StarkWireWordsBridge`)

`verifyBatchBytesCore'` is `RecursionEntryPure.verifyBatchBytesCore` with the claims and the
batch proof decoded by the primed readers of `StarkWireWords`; it agrees with the unprimed core
whenever both streams are canonical (`verifyBatchBytesCore'_eq`). The entry-side byte checks
discharge canonicity: `streamFits` implies `bytesCanon` (`bytesCanon_of_streamFits`).

The entry points over the primed core are `RecursionEntryPure.verifyMultiStarkProofWithFloor'`,
`VerifierEntries.verifyRecursive'` (the recursive-verifier ABI) and
`CompressWrapPure.verifyRootBytesWithFloor'` (`CompressWrap::verify_root`). Each agrees with its
unprimed definition when the claims and proof streams are canonical (`canonicalBytes`), which
holds for every stream the recursive entry ABI decodes (`WireBridge.ofBytes`).
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire CompressWrapPure

namespace RecursionEntryPure

/-- `verifyBatchBytesCore` over the primed claims and batch-proof readers. -/
@[circuit_noinline]
def verifyBatchBytesCore' (enforceFloor : Nat) (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  let pSys := readSystem keyBytes
  if pSys.ok == 0 then 0
  else
    let pClaims := readClaims' claimsBytes
    if pClaims.ok == 0 then 0
    else
      let pBatch := readBatchProof' pSys.val.params.pinning proofBytes
      if pBatch.ok == 0 then 0
      else
        let vb := verifyBatchWithFloor enforceFloor pSys.val pBatch.val
        if vb.ok == 0 then 0
        else assertSameClaims vb.claims pClaims.val

/-- The primed core agrees with `verifyBatchBytesCore` on canonical claims and proof streams. -/
theorem verifyBatchBytesCore'_eq (enforceFloor : Nat) (keyBytes : ByteList)
    {claimsBytes proofBytes : ByteList} (hc : bytesCanon claimsBytes)
    (hp : bytesCanon proofBytes) :
    verifyBatchBytesCore' enforceFloor keyBytes claimsBytes proofBytes =
      verifyBatchBytesCore enforceFloor keyBytes claimsBytes proofBytes := by
  simp only [verifyBatchBytesCore', verifyBatchBytesCore, readClaims'_eq hc,
    readBatchProof'_eq _ hp]

end RecursionEntryPure

namespace VerifierEntries

theorem bytesCanon_iff_canonicalBytes (s : ByteList) : bytesCanon s ↔ canonicalBytes s := by
  induction s with
  | nil => exact ⟨fun _ => trivial, fun _ => bytesCanon_nil⟩
  | cons b rest ih =>
    rw [bytesCanon_cons_iff, ih]
    exact Iff.rfl

theorem bytesCanon_of_streamFits {s : ByteList} {n : Nat} (h : streamFits s n = true) :
    bytesCanon s :=
  (bytesCanon_iff_canonicalBytes s).mpr ((streamFits_iff s n).mp h).2

end VerifierEntries

namespace RecursionEntryPure

/-- `verifyMultiStarkProofWithFloor` over `verifyBatchBytesCore'`. -/
@[circuit_noinline]
def verifyMultiStarkProofWithFloor' (enforceFloor : Nat) (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) systemDigest == 0 then 0
  else if digestWordsEqNat (packDigest (blake3HashBytes claimsBytes)) claimsDigest == 0 then 0
  else verifyBatchBytesCore' enforceFloor sysBytes claimsBytes proofBytes

theorem verifyMultiStarkProofWithFloor'_eq (enforceFloor : Nat)
    (systemDigest claimsDigest : Digest32Words) (sysBytes : ByteList)
    {claimsBytes proofBytes : ByteList} (hc : VerifierEntries.canonicalBytes claimsBytes)
    (hp : VerifierEntries.canonicalBytes proofBytes) :
    verifyMultiStarkProofWithFloor' enforceFloor systemDigest claimsDigest sysBytes claimsBytes
        proofBytes =
      verifyMultiStarkProofWithFloor enforceFloor systemDigest claimsDigest sysBytes claimsBytes
        proofBytes := by
  simp only [verifyMultiStarkProofWithFloor', verifyMultiStarkProofWithFloor,
    verifyBatchBytesCore'_eq enforceFloor sysBytes
      ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hc)
      ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hp)]

end RecursionEntryPure

namespace VerifierEntries

/-- `verifyRecursive` over `verifyBatchBytesCore'`. -/
@[circuit_noinline]
def verifyRecursive' (systemDigest claimsDigest : Digest32Words)
    (vk claims proof : ByteList) : Nat :=
  RecursionEntryPure.verifyMultiStarkProofWithFloor' 1 systemDigest claimsDigest vk claims proof

theorem verifyRecursive'_eq (systemDigest claimsDigest : Digest32Words) (vk : ByteList)
    {claims proof : ByteList} (hc : canonicalBytes claims) (hp : canonicalBytes proof) :
    verifyRecursive' systemDigest claimsDigest vk claims proof =
      verifyRecursive systemDigest claimsDigest vk claims proof :=
  RecursionEntryPure.verifyMultiStarkProofWithFloor'_eq 1 systemDigest claimsDigest vk hc hp

end VerifierEntries

namespace CompressWrapPure

/-- `verifyRootBytesWithFloor` with the claims and the batch proof decoded by the primed
readers. -/
@[circuit_noinline]
def verifyRootBytesWithFloor' (enforceFloor : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  if r0 != 0 || r1 != 0 || r2 != 0 || r3 != 0 ||
     r4 != 0 || r5 != 0 || r6 != 0 || r7 != 0 then 0
  else
    let stmt := computeStatementDigest keyBytes claimsBytes
    if stmt.w0 != s0 || stmt.w1 != s1 || stmt.w2 != s2 || stmt.w3 != s3 ||
       stmt.w4 != s4 || stmt.w5 != s5 || stmt.w6 != s6 || stmt.w7 != s7 then 0
    else
      let pSys := readSystem keyBytes
      if pSys.ok == 0 then 0
      else
        let pClaims := readClaims' claimsBytes
        if pClaims.ok == 0 then 0
        else
          let pBatch := readBatchProof' pSys.val.params.pinning proofBytes
          if pBatch.ok == 0 then 0
          else
            let vb := verifyBatchWithFloor enforceFloor pSys.val pBatch.val
            if vb.ok == 0 then 0
            else assertSameClaims vb.claims pClaims.val

theorem verifyRootBytesWithFloor'_eq (enforceFloor : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes : ByteList) {claimsBytes proofBytes : ByteList}
    (hc : VerifierEntries.canonicalBytes claimsBytes)
    (hp : VerifierEntries.canonicalBytes proofBytes) :
    verifyRootBytesWithFloor' enforceFloor r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        keyBytes claimsBytes proofBytes =
      verifyRootBytesWithFloor enforceFloor r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        keyBytes claimsBytes proofBytes := by
  simp only [verifyRootBytesWithFloor', verifyRootBytesWithFloor,
    readClaims'_eq ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hc),
    readBatchProof'_eq _ ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hp)]

end CompressWrapPure
