import IxCCAiur.Compression.RecursionEntryPure
import IxCCAiur.Compression.AggregatePure

open scoped Ix.Circuit
open StarkWire AggregatePure

namespace VerifierEntries

/-- The input stream length must fit in 40 bits. -/
@[circuit_inline] def streamLimit : Nat := 1099511627775

@[circuit_noinline]
def streamFits : ByteList → Nat → Bool
  | .nil, _ => true
  | .cons _ _, 0 => false
  | .cons b rest, n + 1 => decide (b < 256) && streamFits rest n
termination_by structural xs => xs

def canonicalBytes : ByteList → Prop
  | .nil => True
  | .cons b rest => b < 256 ∧ canonicalBytes rest

theorem streamFits_iff (xs : ByteList) (n : Nat) :
    streamFits xs n = true ↔ byteListLen xs ≤ n ∧ canonicalBytes xs := by
  induction xs generalizing n with
  | nil => simp [streamFits, byteListLen, canonicalBytes]
  | cons b rest ih =>
    cases n with
    | zero => simp [streamFits, byteListLen]
    | succ n =>
      simp only [streamFits, Bool.and_eq_true, decide_eq_true_eq, ih, byteListLen,
        canonicalBytes, Nat.one_add, Nat.succ_le_succ_iff]
      exact and_left_comm

theorem inputFits_iff (xs : ByteList) :
    streamFits xs streamLimit = true ↔ byteListLen xs < 2 ^ 40 ∧ canonicalBytes xs := by
  rw [streamFits_iff]
  have h : 2 ^ 40 = streamLimit + 1 := by decide
  simp only [h, Nat.lt_succ_iff]

theorem streamFits_of_len_lt {xs : ByteList} (hlen : byteListLen xs < 2 ^ 40)
    (hcan : canonicalBytes xs) :
    streamFits xs streamLimit = true :=
  (inputFits_iff xs).mpr ⟨hlen, hcan⟩

@[circuit_inline]
def streamsFit (vk claims proof : ByteList) : Bool :=
  streamFits vk streamLimit && streamFits claims streamLimit && streamFits proof streamLimit

@[circuit_noinline]
def verifyRecursive (systemDigest claimsDigest : Digest32Words)
    (vk claims proof : ByteList) : Nat :=
  RecursionEntryPure.verifyMultiStarkProofPure systemDigest claimsDigest vk claims proof

theorem verifyRecursive_accepts (systemDigest claimsDigest : Digest32Words)
    (vk claims proof : ByteList) :
    verifyRecursive systemDigest claimsDigest vk claims proof = 1 ↔
      RecursionEntryPure.verifyMultiStarkProofPure systemDigest claimsDigest vk claims proof = 1 :=
  Iff.rfl

@[circuit_inline]
def childStreamsFit (w : ChildProofWitness) : Bool :=
  streamsFit w.vkBytes w.claimsBytes w.proofBytes

/-- Child and range verification both absorb data supplied through private byte streams. -/
@[circuit_inline]
def aggrStreamsFit (w : AggrStepWitness) : Bool :=
  childStreamsFit w.child0 && childStreamsFit w.child1 &&
    streamsFit w.rangeVkBytes w.rangePreambleBytes w.rangeShardProofsBytes

@[circuit_noinline]
def verifyAggregation (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  if aggrStreamsFit w then verifyAggregateStep allowedDigest outClaimDigest w else 0

theorem verifyAggregation_accepts (allowedDigest outClaimDigest : Digest32Words)
    (w : AggrStepWitness) :
    verifyAggregation allowedDigest outClaimDigest w = 1 ↔ aggrStreamsFit w = true ∧
      verifyAggregateStep allowedDigest outClaimDigest w = 1 := by
  cases h : aggrStreamsFit w <;> simp [verifyAggregation, h]

end VerifierEntries
