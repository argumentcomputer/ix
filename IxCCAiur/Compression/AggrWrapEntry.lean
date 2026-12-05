import IxCCAiur.Compression.VerifierEntries

/-!
# Aggregation child-wrap sources

The public digests identify the allowed blob and the child claim. Shapes zero
and one select the IxVM and aggregation verifying keys respectively. The child
claims and proof always come from slot zero of channels two and zero.
-/

open scoped Ix.Circuit
open StarkWire AggregatePure

namespace AggrWrapEntry

@[circuit_inline] def hintIs (kind : Nat) : ByteList → Bool
  | .cons tag .nil => tag == kind
  | _ => false

theorem hintIs_iff (kind : Nat) (hint : ByteList) :
    hintIs kind hint = true ↔ hint = .cons kind .nil := by
  cases hint with
  | nil => simp [hintIs]
  | cons b tail =>
    cases tail with
    | nil => simp [hintIs]
    | cons => simp [hintIs]

@[circuit_inline] def childWitness (kind : Nat) (allowed key claims proof : ByteList) : AggrStepWitness :=
  { emptyStepWitness with
    allowedBytes := allowed
    shape := kind
    child0 := { vkBytes := key, claimsBytes := claims, proofBytes := proof } }

@[circuit_inline] def streamsFit (allowed key claims proof : ByteList) : Bool :=
  VerifierEntries.streamFits allowed VerifierEntries.streamLimit &&
    VerifierEntries.streamsFit key claims proof

/-- A wrap returns the output digest parsed from the verified child's sole claim.
For an aggregation child that claim must also contain this allowed-blob digest. -/
@[circuit_inline] def verifyWrap (kind : Nat) (ad od : Digest32Words)
    (allowed hint key claims proof : ByteList) : Nat :=
  if (kind == 0 || kind == 1) && (hintIs kind hint && streamsFit allowed key claims proof) then
    let pa := parseAllowedBlob ad allowed
    if pa.ok == 0 then 0 else
      verifyShapeWrap 1 kind pa.val ad od (childWitness kind allowed key claims proof)
  else 0

@[circuit_noinline] def verifyWrapIxvm (ad od : Digest32Words) (allowed hint key claims proof : ByteList) : Nat :=
  verifyWrap 0 ad od allowed hint key claims proof

@[circuit_noinline] def verifyWrapAggregate (ad od : Digest32Words) (allowed hint key claims proof : ByteList) : Nat :=
  verifyWrap 1 ad od allowed hint key claims proof

end AggrWrapEntry
