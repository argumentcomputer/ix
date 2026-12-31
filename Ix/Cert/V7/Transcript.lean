/-
  Adaptive `CertiFRI v7` / `v7-zk` Fiat-Shamir Transcript (`Ix.Cert.V7.Transcript`).

  Bit-for-bit mirror of `Cryptix.CertiFRI.P3/V7Transcript.lean` AND Rust
  `multi_stark::p3_adapter::domain_blake2b::Blake2b512V7Challenger`:
  - `init`: `state_0 = BLAKE2b-512(absDom, 0_u64_le || 0^64 || seed)`, `round = 0`.
  - `observe`: append bytes to `pending`, invalidate buffered squeeze words.
  - `flushIfPending`: if `pending ≠ []`, `round' = round + 1`,
    `state' = BLAKE2b-512(absDom, round'_le || state || pending)`, reset `squeezeCtr = 0`.
  - `squeezeBlock`: flush if pending, compute
    `BLAKE2b-512(sqzDom, round_le || state || squeezeCtr_le)`, increment `squeezeCtr`.
  - `sampleBase`: rejection-sample canonical Goldilocks (`word < 2^64 - 2^32 + 1`).
  - `sampleExt5` / `sampleExt6`: sample 5 or 6 canonical Goldilocks coordinates sequentially.
-/

module

public import Ix.Crypto.Blake2b512
public import Ix.Cert.V7.Params

set_option autoImplicit false

@[expose] public section

namespace Ix.Cert.V7

open Ix.Crypto.Blake2b512

/-- Exact 16-byte `personal` tags matching `Cryptix.CertiFRI.P3.V7.Blake2bDomain` and
Rust `multi_stark::p3_adapter::domain_blake2b::Blake2bDomain`. -/
inductive V7Domain where
  | v7MerkleLeaf
  | v7MerkleCompress
  | v7TranscriptAbsorbSingle
  | v7TranscriptSqueezeSingle
  | v7TranscriptAbsorbBatch
  | v7TranscriptSqueezeBatch
  | v7VerifyingKey
  | v7Claim
  | v7ZkMerkleLeaf
  | v7ZkMerkleCompress
  | v7ZkTranscriptAbsorbSingle
  | v7ZkTranscriptSqueezeSingle
  | v7ZkTranscriptAbsorbBatch
  | v7ZkTranscriptSqueezeBatch
  | v7ZkVerifyingKey
  deriving BEq, DecidableEq, Repr, Inhabited

namespace V7Domain

def personalList : V7Domain → List UInt8
  | .v7MerkleLeaf                => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x6d, 0x65, 0x72, 0x6b, 0x6c, 0x65, 0x2f, 0x6c, 0x66, 0x00]
  | .v7MerkleCompress            => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x6d, 0x65, 0x72, 0x6b, 0x6c, 0x65, 0x2f, 0x6e, 0x64, 0x00]
  | .v7TranscriptAbsorbSingle    => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x73, 0x67, 0x00]
  | .v7TranscriptSqueezeSingle   => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x73, 0x67, 0x00]
  | .v7TranscriptAbsorbBatch     => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x62, 0x74, 0x00]
  | .v7TranscriptSqueezeBatch    => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x62, 0x74, 0x00]
  | .v7VerifyingKey              => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x76, 0x6b, 0x2f, 0x64, 0x69, 0x67, 0x65, 0x73, 0x74, 0x00]
  | .v7Claim                     => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x63, 0x6c, 0x61, 0x69, 0x6d, 0x2f, 0x64, 0x69, 0x67, 0x00]
  | .v7ZkMerkleLeaf              => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6c, 0x66, 0x00, 0x00]
  | .v7ZkMerkleCompress          => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6e, 0x64, 0x00, 0x00]
  | .v7ZkTranscriptAbsorbSingle  => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x73, 0x67, 0x00, 0x00]
  | .v7ZkTranscriptSqueezeSingle => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x73, 0x67, 0x00, 0x00]
  | .v7ZkTranscriptAbsorbBatch   => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x62, 0x74, 0x00, 0x00]
  | .v7ZkTranscriptSqueezeBatch  => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x62, 0x74, 0x00, 0x00]
  | .v7ZkVerifyingKey            => [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x76, 0x6b, 0x2f, 0x64, 0x69, 0x67, 0x73, 0x00]

def personal (d : V7Domain) : ByteArray :=
  ByteArray.mk d.personalList.toArray

def hashBytes (d : V7Domain) (msg : ByteArray) : Digest64 :=
  hashWithPersonal d.personal msg

def compressPair (d : V7Domain) (left right : Digest64) : Digest64 :=
  hashPair64WithSaltPersonal ByteArray.empty d.personal left right

/-- Every `V7Domain` personalization tag has exact length 16 bytes (zero silent truncation). -/
theorem personalList_length (d : V7Domain) : d.personalList.length = 16 := by
  cases d <;> rfl

/-- All 15 `V7Domain` variants map to pairwise-distinct 16-byte RFC 7693 `personal` lists. -/
theorem personalList_injective {d₁ d₂ : V7Domain}
    (h : d₁.personalList = d₂.personalList) : d₁ = d₂ := by
  cases d₁ <;> cases d₂
  all_goals first | rfl | (simp [personalList] at h)

/-- `V7Domain.v7Claim` uses the exact 16-byte RFC 7693 `personal` tag `"ix/v7/claim/dig\0"`. -/
theorem v7Claim_personal_eq :
    V7Domain.v7Claim.personal = "ix/v7/claim/dig\x00".toUTF8 := by
  decide

/-- `V7Domain.v7Claim` is strictly disjoint from every other `V7Domain` personalization tag. -/
theorem v7Claim_personal_disjoint {d : V7Domain} (h : d ≠ .v7Claim) :
    d.personal ≠ V7Domain.v7Claim.personal := by
  intro heq
  apply h
  apply personalList_injective
  have hdata := congrArg (fun b : ByteArray => b.data.toList) heq
  simpa [personal] using hdata

end V7Domain

/-- Adaptive Protocol `v7` / `v7-zk` Fiat-Shamir challenger state. -/
structure V7Challenger where
  absorbDomain : V7Domain
  squeezeDomain : V7Domain
  state : Digest64
  round : UInt64
  pending : ByteArray
  squeezeCtr : UInt64
  outWords : Array UInt64
  outPos : Nat
  deriving BEq, DecidableEq

namespace V7Challenger

def digest64Words (d : Digest64) : Array UInt64 :=
  #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

/-- Initialize: `state_0 = H_abs(0_u64_le || 0^64 || seed)`, `round = 0`. -/
def init (seed : ByteArray) (absorbDomain squeezeDomain : V7Domain) : V7Challenger :=
  let msg := (pushWord64 ByteArray.empty 0) ++ Digest64.zero.toBytes ++ seed
  let st0 := absorbDomain.hashBytes msg
  { absorbDomain, squeezeDomain, state := st0, round := 0,
    pending := ByteArray.empty, squeezeCtr := 0, outWords := #[], outPos := 8 }

/-- Observe raw bytes, invalidating buffered squeeze words and resetting `squeezeCtr = 0`. -/
def observeBytes (c : V7Challenger) (bytes : ByteArray) : V7Challenger :=
  { c with pending := c.pending ++ bytes, squeezeCtr := 0, outWords := #[], outPos := 8 }

/-- Observe a canonical Goldilocks element (`UInt64` LE). -/
def observeU64 (c : V7Challenger) (v : UInt64) : V7Challenger :=
  c.observeBytes (pushWord64 ByteArray.empty v)

/-- Observe a 64-byte `BLAKE2b-512` digest. -/
def observeDigest64 (c : V7Challenger) (d : Digest64) : V7Challenger :=
  c.observeBytes d.toBytes

/-- Flush pending observed bytes into the chained state (`round' = round + 1`). -/
def flushIfPending (c : V7Challenger) : V7Challenger :=
  if c.pending.size == 0 then c
  else
    let nextRound := c.round + 1
    let msg := (pushWord64 ByteArray.empty nextRound) ++ c.state.toBytes ++ c.pending
    let nextState := c.absorbDomain.hashBytes msg
    { c with
      state := nextState, round := nextRound, pending := ByteArray.empty,
      squeezeCtr := 0, outWords := #[], outPos := 8 }

/-- Squeeze one 64-byte (8-`UInt64`) counter-mode block. -/
def squeezeBlock (c : V7Challenger) : V7Challenger × Array UInt64 :=
  let c := c.flushIfPending
  let msg := pushWord64 (pushWord64 ByteArray.empty c.round ++ c.state.toBytes) c.squeezeCtr
  let words := digest64Words (c.squeezeDomain.hashBytes msg)
  ({ c with squeezeCtr := c.squeezeCtr + 1, outWords := words, outPos := 0 }, words)

/-- Sample the next raw `UInt64` word. -/
def sampleU64 (c : V7Challenger) : V7Challenger × UInt64 :=
  let c := c.flushIfPending
  if h : c.outPos < c.outWords.size then
    ({ c with outPos := c.outPos + 1 }, c.outWords[c.outPos])
  else
    let (c', words) := c.squeezeBlock
    ({ c' with outPos := 1 }, words.getD 0 0)

/-- Sample a canonical Goldilocks element (`word < p`) by rejection sampling. -/
def sampleBaseAux (fuel : Nat) (c : V7Challenger) : V7Challenger × Option UInt64 :=
  match fuel with
  | 0 => (c, none)
  | n + 1 =>
    let (c', w) := c.sampleU64
    if w.toNat < goldilocksOrder then (c', some w)
    else sampleBaseAux n c'

/-- Sample `count` canonical Goldilocks coordinates (5 for `Fp^5`, 6 for `Fp^6`). -/
def sampleCoordsAux (fuel : Nat) : Nat → V7Challenger → V7Challenger × Option (List UInt64)
  | 0, c => (c, some [])
  | k + 1, c =>
    let (c1, h) := sampleBaseAux fuel c
    match h with
    | none => (c1, none)
    | some x =>
      let (c2, rest) := sampleCoordsAux fuel k c1
      (c2, rest.map (x :: ·))

def sampleExt5 (c : V7Challenger) (fuel : Nat := 64) : V7Challenger × Option (List UInt64) :=
  sampleCoordsAux fuel 5 c

def sampleExt6 (c : V7Challenger) (fuel : Nat := 64) : V7Challenger × Option (List UInt64) :=
  sampleCoordsAux fuel 6 c

/-- Sample low `bits` bits of the next `UInt64` word. -/
def sampleBits (c : V7Challenger) (bits : Nat) : V7Challenger × UInt64 :=
  let (c', w) := c.sampleU64
  if bits == 0 then (c', 0)
  else (c', w &&& ((1 <<< bits.toUInt64) - 1))

/-- Verify a PoW grinding witness (`observeU64 witness; sampleBits bits == 0`). -/
def checkWitness (c : V7Challenger) (bits : Nat) (witness : UInt64) : V7Challenger × Bool :=
  let c1 := c.observeU64 witness
  if bits == 0 then (c1, true)
  else
    let (c2, sampled) := c1.sampleBits bits
    (c2, sampled == 0)

end V7Challenger

/-! ## Axiom Audit Fences -/

/-- info: 'Ix.Cert.V7.V7Domain.personalList_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.V7.V7Domain.personalList_length

/-- info: 'Ix.Cert.V7.V7Domain.personalList_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.V7.V7Domain.personalList_injective

/-- info: 'Ix.Cert.V7.V7Domain.v7Claim_personal_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.V7.V7Domain.v7Claim_personal_eq

/-- info: 'Ix.Cert.V7.V7Domain.v7Claim_personal_disjoint' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.V7.V7Domain.v7Claim_personal_disjoint

end Ix.Cert.V7
