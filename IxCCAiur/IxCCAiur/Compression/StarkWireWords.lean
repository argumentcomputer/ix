import IxCCAiur.Compression.StarkWire

/-! # Byte readers over canonical streams (`StarkWireWords`)

The readers of `StarkWire` accept arbitrary `ByteList`s, so each of them range-checks every byte
it consumes (`b / 256 == 0`) or reduces it (`b % 256`). The streams the verifier entry points
receive are already canonical: every element is `< 256` (`bytesCanon`). The primed readers below
skip that per-byte work, assemble words directly, and agree with the unprimed readers on every
canonical stream (`<r>'_eq`); each reader leaves a canonical remainder (`<r>_rest_canon`), so the
agreement threads through the whole proof parser (`readBatchProof'_eq`) and the batch-decoding
core (`verifyBatchBytesCore'_eq`, in `StarkWireWordsBridge`).

`takeU32Word'` and `takeBlock64'`, the word packing of the BLAKE3 block loop, need no hypothesis:
they reduce each byte through `byteOf`, which is `% 256` on every number, and so agree with
`takeU32Word` and `takeBlock64` on every stream (`takeU32Word_eq_takeU32Word'`,
`takeBlock64_eq_takeBlock64'`). They can therefore serve as compilation equations for the hashing
of bytes built inside the verifier, whose canonicity is not tracked.
-/

set_option autoImplicit false

open scoped Ix.Circuit

namespace StarkWire

/-- Every element of the stream is a byte (`< 256`). -/
def bytesCanon : ByteList → Prop
  | .nil => True
  | .cons b rest => b < 256 ∧ bytesCanon rest

theorem bytesCanon_nil : bytesCanon .nil := trivial

theorem bytesCanon_cons_iff {b : Nat} {rest : ByteList} :
    bytesCanon (.cons b rest) ↔ b < 256 ∧ bytesCanon rest := Iff.rfl

theorem bytesCanon_cons {b : Nat} {rest : ByteList} (hb : b < 256) (h : bytesCanon rest) :
    bytesCanon (.cons b rest) := ⟨hb, h⟩

/- Unfolding `bytesCanon` during unification forces the readers applied to a symbolic stream to
be evaluated, which does not terminate in reasonable time; the lemmas above are its interface. -/
attribute [irreducible] bytesCanon

/-! ## Primitive readers -/

/-- `readU8` without the byte-range check. -/
@[circuit_inline]
def readU8' (s : ByteList) : ParseNat :=
  match s with
  | .cons b0 rest => { ok := 1, val := b0, rest := rest }
  | _ => { ok := 0, val := 0, rest := .nil }

/-- `readU16LE` without the byte-range check. -/
@[circuit_noinline]
def readU16LE' (s : ByteList) : ParseNat :=
  match s with
  | .cons b0 (.cons b1 rest) => { ok := 1, val := b0 + b1 * 256, rest := rest }
  | _ => { ok := 0, val := 0, rest := .nil }

/-- `readU32LE` without the byte-range check. -/
@[circuit_noinline]
def readU32LE' (s : ByteList) : ParseNat :=
  match s with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    { ok := 1, val := b0 + b1 * 256 + b2 * 65536 + b3 * 16777216, rest := rest }
  | _ => { ok := 0, val := 0, rest := .nil }

/-- `readU64LE` without the byte-range check. -/
@[circuit_noinline]
def readU64LE' (s : ByteList) : ParseU64 :=
  match s with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 rest))))))) =>
    { ok := 1
      val := { b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4, b5 := b5, b6 := b6, b7 := b7 }
      rest := rest }
  | _ => { ok := 0, val := u64Zero, rest := .nil }

theorem byteOfWord1_lt (b0 : Nat) : byteOf b0 < 4294967296 := by
  simp only [byteOf_eq]; omega
theorem byteOfWord2_lt (b0 b1 : Nat) : byteOf b0 + byteOf b1 * 256 < 4294967296 := by
  simp only [byteOf_eq]; omega
theorem byteOfWord3_lt (b0 b1 b2 : Nat) :
    byteOf b0 + byteOf b1 * 256 + byteOf b2 * 65536 < 4294967296 := by
  simp only [byteOf_eq]; omega
theorem byteOfWord4_lt (b0 b1 b2 b3 : Nat) :
    byteOf b0 + byteOf b1 * 256 + byteOf b2 * 65536 + byteOf b3 * 16777216 < 4294967296 := by
  simp only [byteOf_eq]; omega

/-- `takeU32Word` with each byte reduced through `byteOf` rather than `% 256`. Both compute
`b % 256`, but the compiled `byteOf` costs nothing on a byte the compiler already bounds by 256,
while `% 256` is a division gadget. The bounds are named lemmas for the reason given at
`takeU32Word`. -/
@[circuit_noinline]
def takeU32Word' (s : ByteList) : TakeWordOut :=
  match s with
  | .nil => { word := u32Lit 0, got := 0, rest := .nil }
  | .cons b0 s1 =>
    match s1 with
    | .nil => { word := u32OfNatSmall (byteOf b0) (byteOfWord1_lt b0), got := 1, rest := .nil }
    | .cons b1 s2 =>
      match s2 with
      | .nil =>
        { word := u32OfNatSmall (byteOf b0 + byteOf b1 * 256) (byteOfWord2_lt b0 b1), got := 2,
          rest := .nil }
      | .cons b2 s3 =>
        match s3 with
        | .nil =>
          { word := u32OfNatSmall (byteOf b0 + byteOf b1 * 256 + byteOf b2 * 65536)
              (byteOfWord3_lt b0 b1 b2), got := 3, rest := .nil }
        | .cons b3 rest =>
          { word := u32OfNatSmall
              (byteOf b0 + byteOf b1 * 256 + byteOf b2 * 65536 + byteOf b3 * 16777216)
              (byteOfWord4_lt b0 b1 b2 b3), got := 4, rest := rest }

/-- Two consecutive `takeU32Word'` words. -/
structure TakeWordPairOut where
  word0 : UInt32
  word1 : UInt32
  got : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Two consecutive `takeU32Word'` words, with a direct path when 8 bytes are available: one call
per 8 bytes instead of one per 4. -/
@[circuit_noinline]
def takeU32Pair' (s : ByteList) : TakeWordPairOut :=
  match s with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 rest))))))) =>
    { word0 := u32OfNatSmall
          (byteOf b0 + byteOf b1 * 256 + byteOf b2 * 65536 + byteOf b3 * 16777216)
          (byteOfWord4_lt b0 b1 b2 b3)
      word1 := u32OfNatSmall
          (byteOf b4 + byteOf b5 * 256 + byteOf b6 * 65536 + byteOf b7 * 16777216)
          (byteOfWord4_lt b4 b5 b6 b7)
      got := 8
      rest := rest }
  | _ =>
    let t0 := takeU32Word' s
    let t1 := takeU32Word' t0.rest
    { word0 := t0.word, word1 := t1.word, got := t0.got + t1.got, rest := t1.rest }

/-- Four consecutive `takeU32Word'` words. -/
structure TakeWordQuadOut where
  word0 : UInt32
  word1 : UInt32
  word2 : UInt32
  word3 : UInt32
  got : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Four consecutive `takeU32Word'` words, with a direct path when 16 bytes are available. -/
@[circuit_noinline]
def takeU32Quad' (s : ByteList) : TakeWordQuadOut :=
  match s with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7
      (.cons b8 (.cons b9 (.cons b10 (.cons b11 (.cons b12 (.cons b13 (.cons b14 (.cons b15
      rest))))))))))))))) =>
    { word0 := u32OfNatSmall
          (byteOf b0 + byteOf b1 * 256 + byteOf b2 * 65536 + byteOf b3 * 16777216)
          (byteOfWord4_lt b0 b1 b2 b3)
      word1 := u32OfNatSmall
          (byteOf b4 + byteOf b5 * 256 + byteOf b6 * 65536 + byteOf b7 * 16777216)
          (byteOfWord4_lt b4 b5 b6 b7)
      word2 := u32OfNatSmall
          (byteOf b8 + byteOf b9 * 256 + byteOf b10 * 65536 + byteOf b11 * 16777216)
          (byteOfWord4_lt b8 b9 b10 b11)
      word3 := u32OfNatSmall
          (byteOf b12 + byteOf b13 * 256 + byteOf b14 * 65536 + byteOf b15 * 16777216)
          (byteOfWord4_lt b12 b13 b14 b15)
      got := 16
      rest := rest }
  | _ =>
    let p0 := takeU32Pair' s
    let p1 := takeU32Pair' p0.rest
    { word0 := p0.word0, word1 := p0.word1, word2 := p1.word0, word3 := p1.word1
      got := p0.got + p1.got, rest := p1.rest }

/-- `takeBlock64` over `takeU32Quad'`: four calls per 64-byte block. -/
@[circuit_noinline]
def takeBlock64' (s : ByteList) : BlockTakeResult :=
  let q0 := takeU32Quad' s
  let q1 := takeU32Quad' q0.rest
  let q2 := takeU32Quad' q1.rest
  let q3 := takeU32Quad' q2.rest
  { block :=
      { m0 := q0.word0, m1 := q0.word1, m2 := q0.word2, m3 := q0.word3
        m4 := q1.word0, m5 := q1.word1, m6 := q1.word2, m7 := q1.word3
        m8 := q2.word0, m9 := q2.word1, m10 := q2.word2, m11 := q2.word3
        m12 := q3.word0, m13 := q3.word1, m14 := q3.word2, m15 := q3.word3 }
    len := q0.got + q1.got + q2.got + q3.got
    rest := q3.rest }

@[circuit_noinline]
def readCount' (s : ByteList) : ParseNat :=
  let r := readU64LE' s
  if r.ok == 0 then { ok := 0, val := 0, rest := .nil }
  else
    let u := r.val
    if u.b4 + u.b5 + u.b6 + u.b7 == 0 then
      let n := u.b0 + 256 * u.b1 + 65536 * u.b2 + 16777216 * u.b3
      { ok := 1, val := n, rest := r.rest }
    else
      { ok := 0, val := 0, rest := .nil }

@[circuit_noinline]
def readGlCanonical' (s : ByteList) : ParseNat :=
  let r := readU64LE' s
  if r.ok * glLtPBytes r.val == 1 then
    { ok := 1, val := glValBytes r.val, rest := r.rest }
  else
    { ok := 0, val := 0, rest := .nil }

@[circuit_noinline]
def readExtGl' (s : ByteList) : ParseExt :=
  let r0 := readGlCanonical' s
  let r1 := readGlCanonical' r0.rest
  let r2 := readGlCanonical' r1.rest
  if r0.ok * r1.ok * r2.ok == 0 then { ok := 0, val := extZero, rest := .nil }
  else { ok := 1, val := { c0 := r0.val, c1 := r1.val, c2 := r2.val }, rest := r2.rest }

@[circuit_noinline]
def readDigest' (s : ByteList) : ParseDigest :=
  let r0 := readU64LE' s
  let r1 := readU64LE' r0.rest
  let r2 := readU64LE' r1.rest
  let r3 := readU64LE' r2.rest
  { ok := r0.ok * r1.ok * r2.ok * r3.ok
    val := { d0 := r0.val, d1 := r1.val, d2 := r2.val, d3 := r3.val }
    rest := r3.rest }

/-! ## Claims -/

@[circuit_noinline]
def readCanonicalU64VecN' (s : ByteList) : Nat → ParseU64List
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readU64LE' s
    if r.ok == 0 || glLtPBytes r.val == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readCanonicalU64VecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_noinline]
def readClaimsN' (s : ByteList) : Nat → ParseU64ListList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let rm := readCount' s
    if rm.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let rv := readCanonicalU64VecN' rm.rest rm.val
      if rv.ok == 0 then { ok := 0, val := .nil, rest := .nil }
      else
        let t := readClaimsN' rv.rest n
        { ok := t.ok, val := .cons rv.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_noinline]
def readClaims' (s : ByteList) : ParseU64ListList :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else
    let rc := readClaimsN' rn.rest rn.val
    if rc.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      match rc.rest with
      | .nil => rc
      | .cons _ _ => { ok := 0, val := .nil, rest := .nil }

/-! ## Batch proof -/

@[circuit_noinline]
def readU8VecN' (s : ByteList) : Nat → ParseNatList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readU8' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readU8VecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readU8Vec' (s : ByteList) : ParseNatList :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readU8VecN' rn.rest rn.val

/-- `readU64VecN` with the 8-byte read written into the loop body, so each element costs one row
of this function and no call. -/
@[circuit_noinline]
def readU64VecN' (s : ByteList) : Nat → ParseU64List
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    match s with
    | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 rest))))))) =>
      let t := readU64VecN' rest n
      { ok := t.ok
        val :=
          .cons { b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4, b5 := b5, b6 := b6, b7 := b7 }
            t.val
        rest := t.rest }
    | _ => { ok := 0, val := .nil, rest := .nil }
termination_by structural n => n

@[circuit_inline]
def readU64Vec' (s : ByteList) : ParseU64List :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readU64VecN' rn.rest rn.val

@[circuit_noinline]
def readU64VecVecN' (s : ByteList) : Nat → ParseU64ListList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readU64Vec' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readU64VecVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readU64VecVec' (s : ByteList) : ParseU64ListList :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readU64VecVecN' rn.rest rn.val

@[circuit_noinline]
def readU64VecVecVecN' (s : ByteList) : Nat → ParseU64List3
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readU64VecVec' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readU64VecVecVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readU64VecVecVec' (s : ByteList) : ParseU64List3 :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readU64VecVecVecN' rn.rest rn.val

@[circuit_noinline]
def readExtVecN' (s : ByteList) : Nat → ParseExtList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readExtGl' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readExtVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readExtVec' (s : ByteList) : ParseExtList :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readExtVecN' rn.rest rn.val

@[circuit_noinline]
def readExtVecVecN' (s : ByteList) : Nat → ParseExtListList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readExtVec' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readExtVecVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readExtVecVec' (s : ByteList) : ParseExtListList :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readExtVecVecN' rn.rest rn.val

@[circuit_noinline]
def readOpenedRoundN' (s : ByteList) : Nat → ParseOpenedRound
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readExtVecVec' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readOpenedRoundN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readOpenedRound' (s : ByteList) : ParseOpenedRound :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readOpenedRoundN' rn.rest rn.val

@[circuit_noinline]
def readDigestVecN' (s : ByteList) : Nat → ParseDigestList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readDigest' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readDigestVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readDigestVec' (s : ByteList) : ParseDigestList :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readDigestVecN' rn.rest rn.val

@[circuit_noinline]
def readMerkleCap' (s : ByteList) : ParseDigestList :=
  let rn := readCount' s
  if rn.ok == 0 || rn.val != 1 then { ok := 0, val := .nil, rest := .nil }
  else
    let rd := readDigest' rn.rest
    if rd.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else { ok := 1, val := .cons rd.val .nil, rest := rd.rest }

@[circuit_noinline]
def readMerkleCapVecN' (s : ByteList) : Nat → ParseCapList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readMerkleCap' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readMerkleCapVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readMerkleCapVec' (s : ByteList) : ParseCapList :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readMerkleCapVecN' rn.rest rn.val

@[circuit_noinline]
def readCommitments' (s : ByteList) : ParseCommitments :=
  let bad : ParseCommitments :=
    { ok := 0, val := { stage1 := .nil, stage2 := .nil, quotient := .nil }, rest := .nil }
  let r0 := readMerkleCap' s;       if r0.ok == 0 then bad else
  let r1 := readMerkleCap' r0.rest; if r1.ok == 0 then bad else
  let r2 := readMerkleCap' r1.rest; if r2.ok == 0 then bad else
  { ok := 1, val := { stage1 := r0.val, stage2 := r1.val, quotient := r2.val }, rest := r2.rest }

@[circuit_noinline]
def readBatchOpening' (s : ByteList) : ParseBatchOpening :=
  let bad : ParseBatchOpening :=
    { ok := 0, val := { openedValues := .nil, openingProof := .nil }, rest := .nil }
  let r0 := readU64VecVecVec' s;   if r0.ok == 0 then bad else
  let r1 := readDigestVec' r0.rest; if r1.ok == 0 then bad else
  { ok := 1, val := { openedValues := r0.val, openingProof := r1.val }, rest := r1.rest }

@[circuit_noinline]
def readBatchOpeningVecN' (s : ByteList) : Nat → ParseBatchOpenings
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readBatchOpening' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readBatchOpeningVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readBatchOpeningVec' (s : ByteList) : ParseBatchOpenings :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readBatchOpeningVecN' rn.rest rn.val

@[circuit_noinline]
def readCommitPhaseStep' (s : ByteList) : ParseCommitStep :=
  let bad : ParseCommitStep :=
    { ok := 0, val := { logArity := 0, siblingValues := .nil, openingProof := .nil }, rest := .nil }
  let r0 := readU8' s;              if r0.ok == 0 then bad else
  let r1 := readExtVecVec' r0.rest; if r1.ok == 0 then bad else
  let r2 := readDigestVec' r1.rest; if r2.ok == 0 then bad else
  { ok := 1
    val := { logArity := r0.val, siblingValues := r1.val, openingProof := r2.val }
    rest := r2.rest }

@[circuit_noinline]
def readCommitPhaseStepVecN' (s : ByteList) : Nat → ParseCommitSteps
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readCommitPhaseStep' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readCommitPhaseStepVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readCommitPhaseStepVec' (s : ByteList) : ParseCommitSteps :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readCommitPhaseStepVecN' rn.rest rn.val

@[circuit_noinline]
def readFriProof' (s : ByteList) : ParseFriProof :=
  let bad : ParseFriProof := { ok := 0, val := dummyFriProof, rest := .nil }
  let r0 := readMerkleCapVec' s;        if r0.ok == 0 then bad else
  let r1 := readU64Vec' r0.rest;        if r1.ok == 0 then bad else
  let r2 := readBatchOpeningVec' r1.rest; if r2.ok == 0 then bad else
  let r3 := readCommitPhaseStepVec' r2.rest; if r3.ok == 0 then bad else
  let r4 := readExtVec' r3.rest;        if r4.ok == 0 then bad else
  let r5 := readU64LE' r4.rest;         if r5.ok == 0 then bad else
  { ok := 1
    val :=
      { commitPhaseCommits := r0.val
        commitPowWitnesses := r1.val
        inputOpenings := r2.val
        commitPhaseOpenings := r3.val
        finalPoly := r4.val
        queryPowWitness := r5.val }
    rest := r5.rest }

@[circuit_noinline]
def readPreprocessedOpt' (s : ByteList) : ParsePrepOpt :=
  let rt := readU8' s
  if rt.ok == 0 then { ok := 0, val := .noPreprocessed, rest := .nil }
  else if rt.val == 0 then { ok := 1, val := .noPreprocessed, rest := rt.rest }
  else if rt.val == 1 then
    let r := readOpenedRound' rt.rest
    { ok := r.ok, val := .somePreprocessed r.val, rest := r.rest }
  else { ok := 0, val := .noPreprocessed, rest := .nil }

@[circuit_noinline]
def readShardProof' (s : ByteList) : ParseShardProof :=
  let bad : ParseShardProof :=
    { ok := 0
      val :=
        { active := .nil, commitments := { stage1 := .nil, stage2 := .nil, quotient := .nil }
          intermediateAccs := .nil, logDegrees := .nil, openingProof := dummyFriProof
          quotientOpened := .nil, preprocessedOpened := .noPreprocessed
          stage1Opened := .nil, stage2Opened := .nil }
      rest := .nil }
  let ra := readU8Vec' s;               if ra.ok == 0 then bad else
  let r0 := readCommitments' ra.rest;   if r0.ok == 0 then bad else
  let r1 := readExtVec' r0.rest;        if r1.ok == 0 then bad else
  let r2 := readU8Vec' r1.rest;         if r2.ok == 0 then bad else
  let r3 := readFriProof' r2.rest;      if r3.ok == 0 then bad else
  let r4 := readOpenedRound' r3.rest;   if r4.ok == 0 then bad else
  let r5 := readPreprocessedOpt' r4.rest; if r5.ok == 0 then bad else
  let r6 := readOpenedRound' r5.rest;   if r6.ok == 0 then bad else
  let r7 := readOpenedRound' r6.rest;   if r7.ok == 0 then bad else
  { ok := 1
    val :=
      { active := ra.val, commitments := r0.val, intermediateAccs := r1.val
        logDegrees := r2.val, openingProof := r3.val, quotientOpened := r4.val
        preprocessedOpened := r5.val, stage1Opened := r6.val, stage2Opened := r7.val }
    rest := r7.rest }

@[circuit_noinline]
def readShardProofVecN' (s : ByteList) : Nat → ParseShardProofs
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readShardProof' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readShardProofVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readShardProofVec' (s : ByteList) : ParseShardProofs :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readShardProofVecN' rn.rest rn.val

@[circuit_noinline]
def readShardHeader' (s : ByteList) : ParseShardHeader :=
  let bad : ParseShardHeader :=
    { ok := 0, val := { active := .nil, stage1 := .nil, logDegrees := .nil, claims := .nil }
      rest := .nil }
  let r0 := readU8Vec' s;           if r0.ok == 0 then bad else
  let r1 := readMerkleCap' r0.rest; if r1.ok == 0 then bad else
  let r2 := readU8Vec' r1.rest;     if r2.ok == 0 then bad else
  let r3 := readU64VecVec' r2.rest; if r3.ok == 0 then bad else
  if u64ListListAllLtP r3.val == 0 then bad else
  { ok := 1
    val := { active := r0.val, stage1 := r1.val, logDegrees := r2.val, claims := r3.val }
    rest := r3.rest }

@[circuit_noinline]
def readShardHeaderVecN' (s : ByteList) : Nat → ParseShardHeaders
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readShardHeader' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readShardHeaderVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readShardHeaderVec' (s : ByteList) : ParseShardHeaders :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readShardHeaderVecN' rn.rest rn.val

@[circuit_noinline]
def readBatchMessage' (s : ByteList) : ParseBatchMessage :=
  let bad : ParseBatchMessage :=
    { ok := 0, val := { args := .nil, multiplicity := u64Zero }, rest := .nil }
  let r0 := readU64Vec' s;     if r0.ok == 0 || u64ListAllLtP r0.val == 0 then bad else
  let r1 := readU64LE' r0.rest; if r1.ok == 0 || glLtPBytes r1.val == 0 then bad else
  { ok := 1, val := { args := r0.val, multiplicity := r1.val }, rest := r1.rest }

@[circuit_noinline]
def readBatchMessageVecN' (s : ByteList) : Nat → ParseBatchMessages
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readBatchMessage' s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let t := readBatchMessageVecN' r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readBatchMessageVec' (s : ByteList) : ParseBatchMessages :=
  let rn := readCount' s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else readBatchMessageVecN' rn.rest rn.val

@[circuit_inline]
def readPinnedValues' (pinning : Nat) (s : ByteList) : ParseOpenedRound :=
  if pinning == 1 then readOpenedRound' s
  else { ok := 1, val := .nil, rest := s }

@[circuit_noinline]
def readBatchProof' (pinning : Nat) (s : ByteList) : ParseBatchProof :=
  let bad : ParseBatchProof := { ok := 0, val := dummyBatchProof, rest := .nil }
  let r0 := readShardHeaderVec' s;      if r0.ok == 0 then bad else
  let r1 := readBatchMessageVec' r0.rest; if r1.ok == 0 then bad else
  let r2 := readShardProofVec' r1.rest; if r2.ok == 0 then bad else
  let r3 := readPinnedValues' pinning r2.rest; if r3.ok == 0 then bad else
  match r3.rest with
  | .cons _ _ => bad
  | .nil =>
    { ok := 1
      val := { headers := r0.val, messages := r1.val, proofs := r2.val, pinned := r3.val }
      rest := .nil }

/-! ## Agreement on canonical streams

`<r>_rest_canon`: the unprimed reader leaves a canonical remainder of a canonical stream.
`<r>'_eq`: the primed reader agrees with the unprimed one on a canonical stream.
`<r>'_rest_canon`: the same remainder fact for the primed reader. -/

/-- Split every `if`/`match` of the goal and close each `bytesCanon _.rest` leaf by chaining the
given remainder lemmas down to a hypothesis. Unification is reducible-only, so no reader is
evaluated on a symbolic stream. -/
syntax "canon_rest" "[" ident,* "]" : tactic
macro_rules
  | `(tactic| canon_rest [$ts,*]) => do
    let mut alt ← `(tactic| with_reducible exact bytesCanon_nil)
    for t in ts.getElems do
      alt ← `(tactic| first | with_reducible apply $t:ident | ($alt:tactic))
    `(tactic| ((repeat' split) <;> (try dsimp only) <;>
      repeat' (first | with_reducible assumption | ($alt:tactic))))

theorem readU8_rest_canon {s : ByteList} (h : bytesCanon s) : bytesCanon (readU8 s).rest := by
  cases s with
  | nil => exact bytesCanon_nil
  | cons b rest =>
    rw [bytesCanon_cons_iff] at h
    simp only [readU8]; split; exact h.2; exact bytesCanon_nil

theorem readU8'_eq {s : ByteList} (h : bytesCanon s) : readU8' s = readU8 s := by
  cases s with
  | nil => rfl
  | cons b rest => rw [bytesCanon_cons_iff] at h; simp [readU8', readU8, h.1]

theorem readU16LE_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU16LE s).rest := by
  rcases s with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  all_goals (try simp only [bytesCanon_cons_iff] at h)
  · exact bytesCanon_nil
  · exact bytesCanon_nil
  · simp only [readU16LE]; split; exact h.2.2; exact bytesCanon_nil

theorem readU16LE'_eq {s : ByteList} (h : bytesCanon s) : readU16LE' s = readU16LE s := by
  rcases s with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  all_goals (try simp only [bytesCanon_cons_iff] at h)
  · rfl
  · rfl
  · obtain ⟨h0, h1, -⟩ := h
    simp [readU16LE', readU16LE, Nat.div_eq_of_lt h0, Nat.div_eq_of_lt h1]

theorem readU32LE_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU32LE s).rest := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  all_goals (try simp only [bytesCanon_cons_iff] at h)
  any_goals exact bytesCanon_nil
  simp only [readU32LE]; split; exact h.2.2.2.2; exact bytesCanon_nil

theorem readU32LE'_eq {s : ByteList} (h : bytesCanon s) : readU32LE' s = readU32LE s := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  all_goals (try simp only [bytesCanon_cons_iff] at h)
  any_goals rfl
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  simp [readU32LE', readU32LE, Nat.div_eq_of_lt h0, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
    Nat.div_eq_of_lt h3]

theorem readU64LE_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64LE s).rest := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals (try simp only [bytesCanon_cons_iff] at h)
  any_goals exact bytesCanon_nil
  simp only [readU64LE]; split; exact h.2.2.2.2.2.2.2.2; exact bytesCanon_nil

theorem readU64LE'_eq {s : ByteList} (h : bytesCanon s) : readU64LE' s = readU64LE s := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals (try simp only [bytesCanon_cons_iff] at h)
  any_goals rfl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  simp [readU64LE', readU64LE, Nat.div_eq_of_lt h0, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
    Nat.div_eq_of_lt h3, Nat.div_eq_of_lt h4, Nat.div_eq_of_lt h5, Nat.div_eq_of_lt h6,
    Nat.div_eq_of_lt h7]

theorem takeU32Word_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (takeU32Word s).rest := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  all_goals (try simp only [bytesCanon_cons_iff] at h)
  any_goals exact bytesCanon_nil
  exact h.2.2.2.2

/-- `takeU32Word'` agrees with `takeU32Word` on every stream. -/
theorem takeU32Word_eq_takeU32Word' (s : ByteList) : takeU32Word s = takeU32Word' s := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · rfl
  all_goals simp only [takeU32Word', takeU32Word, u32OfNatSmall_eq, byteOf_eq]

theorem takeU32Word'_eq {s : ByteList} (_h : bytesCanon s) : takeU32Word' s = takeU32Word s :=
  (takeU32Word_eq_takeU32Word' s).symm

theorem takeBlock64_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (takeBlock64 s).rest := by
  simp only [takeBlock64]
  canon_rest [takeU32Word_rest_canon]

theorem takeU32Pair'_eq (s : ByteList) :
    takeU32Pair' s =
      { word0 := (takeU32Word s).word, word1 := (takeU32Word (takeU32Word s).rest).word
        got := (takeU32Word s).got + (takeU32Word (takeU32Word s).rest).got
        rest := (takeU32Word (takeU32Word s).rest).rest } := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp only [takeU32Pair', takeU32Word_eq_takeU32Word']
  simp only [takeU32Word']

theorem takeU32Quad'_eq (s : ByteList) :
    takeU32Quad' s =
      { word0 := (takeU32Pair' s).word0, word1 := (takeU32Pair' s).word1
        word2 := (takeU32Pair' (takeU32Pair' s).rest).word0
        word3 := (takeU32Pair' (takeU32Pair' s).rest).word1
        got := (takeU32Pair' s).got + (takeU32Pair' (takeU32Pair' s).rest).got
        rest := (takeU32Pair' (takeU32Pair' s).rest).rest } := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, s8⟩⟩⟩⟩⟩⟩⟩⟩
  any_goals rfl
  rcases s8 with
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, r⟩⟩⟩⟩⟩⟩⟩⟩
  any_goals rfl

/-- `takeBlock64'` agrees with `takeBlock64` on every stream. -/
theorem takeBlock64_eq_takeBlock64' (s : ByteList) : takeBlock64 s = takeBlock64' s := by
  simp only [takeBlock64, takeBlock64', takeU32Quad'_eq, takeU32Pair'_eq, Nat.add_assoc]

theorem takeBlock64'_eq {s : ByteList} (_h : bytesCanon s) : takeBlock64' s = takeBlock64 s :=
  (takeBlock64_eq_takeBlock64' s).symm

theorem readCount_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCount s).rest := by
  simp only [readCount]; canon_rest [readU64LE_rest_canon]

theorem readCount'_eq {s : ByteList} (h : bytesCanon s) : readCount' s = readCount s := by
  simp only [readCount', readCount, readU64LE'_eq h]

theorem readGlCanonical_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readGlCanonical s).rest := by
  simp only [readGlCanonical]; canon_rest [readU64LE_rest_canon]

theorem readGlCanonical'_eq {s : ByteList} (h : bytesCanon s) :
    readGlCanonical' s = readGlCanonical s := by
  simp only [readGlCanonical', readGlCanonical, readU64LE'_eq h]

theorem readExtGl_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readExtGl s).rest := by
  simp only [readExtGl]; canon_rest [readGlCanonical_rest_canon]

theorem readExtGl'_eq {s : ByteList} (h : bytesCanon s) : readExtGl' s = readExtGl s := by
  have c1 := readGlCanonical_rest_canon h
  have c2 := readGlCanonical_rest_canon c1
  simp only [readExtGl', readExtGl, readGlCanonical'_eq h, readGlCanonical'_eq c1,
    readGlCanonical'_eq c2]

theorem readDigest_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readDigest s).rest := by
  simp only [readDigest]; canon_rest [readU64LE_rest_canon]

theorem readDigest'_eq {s : ByteList} (h : bytesCanon s) : readDigest' s = readDigest s := by
  have c1 := readU64LE_rest_canon h
  have c2 := readU64LE_rest_canon c1
  have c3 := readU64LE_rest_canon c2
  simp only [readDigest', readDigest, readU64LE'_eq h, readU64LE'_eq c1, readU64LE'_eq c2,
    readU64LE'_eq c3]

theorem readCanonicalU64VecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readCanonicalU64VecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readCanonicalU64VecN s n).rest :=
      readCanonicalU64VecN_rest_canon n
    simp only [readCanonicalU64VecN]
    canon_rest [ih, readU64LE_rest_canon]

theorem readCanonicalU64VecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readCanonicalU64VecN' s n = readCanonicalU64VecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readU64LE_rest_canon h
    simp only [readCanonicalU64VecN', readCanonicalU64VecN, readU64LE'_eq h,
        readCanonicalU64VecN'_eq n c1] <;> rfl

theorem readCanonicalU64VecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCanonicalU64VecN' s n).rest := by
  rw [readCanonicalU64VecN'_eq n h]; exact readCanonicalU64VecN_rest_canon n h

theorem readClaimsN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readClaimsN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readClaimsN s n).rest :=
      readClaimsN_rest_canon n
    simp only [readClaimsN, claimsFail]
    canon_rest [ih, readCount_rest_canon, readCanonicalU64VecN_rest_canon]

theorem readClaimsN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readClaimsN' s n = readClaimsN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readCount_rest_canon h
    have c2 := readCanonicalU64VecN_rest_canon (readCount s).val c1
    simp only [readClaimsN', readClaimsN, readCount'_eq h,
        readCanonicalU64VecN'_eq (readCount s).val c1, readClaimsN'_eq n c2] <;> rfl

theorem readClaimsN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readClaimsN' s n).rest := by
  rw [readClaimsN'_eq n h]; exact readClaimsN_rest_canon n h

theorem readClaims_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readClaims s).rest := by
  simp only [readClaims, claimsFail]
  canon_rest [readClaimsN_rest_canon, readCount_rest_canon]

theorem readClaims'_eq {s : ByteList} (h : bytesCanon s) : readClaims' s = readClaims s := by
  have c1 := readCount_rest_canon h
  simp only [readClaims', readClaims, readCount'_eq h, readClaimsN'_eq (readCount s).val c1] <;> rfl

theorem readClaims'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readClaims' s).rest := by
  rw [readClaims'_eq h]; exact readClaims_rest_canon h

theorem readU8VecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readU8VecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readU8VecN s n).rest :=
      readU8VecN_rest_canon n
    simp only [readU8VecN]
    canon_rest [ih, readU8_rest_canon]

theorem readU8VecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readU8VecN' s n = readU8VecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readU8_rest_canon h
    simp only [readU8VecN', readU8VecN, readU8'_eq h, readU8VecN'_eq n c1] <;> rfl

theorem readU8VecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU8VecN' s n).rest := by
  rw [readU8VecN'_eq n h]; exact readU8VecN_rest_canon n h

theorem readU8Vec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU8Vec s).rest := by
  simp only [readU8Vec]
  canon_rest [readCount_rest_canon, readU8VecN_rest_canon]

theorem readU8Vec'_eq {s : ByteList} (h : bytesCanon s) : readU8Vec' s = readU8Vec s := by
  have c1 := readCount_rest_canon h
  simp only [readU8Vec', readU8Vec, readCount'_eq h, readU8VecN'_eq (readCount s).val c1] <;> rfl

theorem readU8Vec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU8Vec' s).rest := by
  rw [readU8Vec'_eq h]; exact readU8Vec_rest_canon h

theorem readU64VecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readU64VecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readU64VecN s n).rest :=
      readU64VecN_rest_canon n
    simp only [readU64VecN]
    canon_rest [ih, readU64LE_rest_canon]

theorem readU64VecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readU64VecN' s n = readU64VecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, r⟩⟩⟩⟩⟩⟩⟩⟩
    any_goals rfl
    simp only [bytesCanon_cons_iff] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hr⟩ := h
    simp [readU64VecN', readU64VecN, readU64LE, Nat.div_eq_of_lt h0, Nat.div_eq_of_lt h1,
      Nat.div_eq_of_lt h2, Nat.div_eq_of_lt h3, Nat.div_eq_of_lt h4, Nat.div_eq_of_lt h5,
      Nat.div_eq_of_lt h6, Nat.div_eq_of_lt h7, readU64VecN'_eq n hr]

theorem readU64VecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64VecN' s n).rest := by
  rw [readU64VecN'_eq n h]; exact readU64VecN_rest_canon n h

theorem readU64Vec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64Vec s).rest := by
  simp only [readU64Vec]
  canon_rest [readCount_rest_canon, readU64VecN_rest_canon]

theorem readU64Vec'_eq {s : ByteList} (h : bytesCanon s) : readU64Vec' s = readU64Vec s := by
  have c1 := readCount_rest_canon h
  simp only [readU64Vec', readU64Vec, readCount'_eq h, readU64VecN'_eq (readCount s).val c1] <;> rfl

theorem readU64Vec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64Vec' s).rest := by
  rw [readU64Vec'_eq h]; exact readU64Vec_rest_canon h

theorem readU64VecVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readU64VecVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readU64VecVecN s n).rest :=
      readU64VecVecN_rest_canon n
    simp only [readU64VecVecN]
    canon_rest [ih, readU64Vec_rest_canon]

theorem readU64VecVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readU64VecVecN' s n = readU64VecVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readU64Vec_rest_canon h
    simp only [readU64VecVecN', readU64VecVecN, readU64Vec'_eq h, readU64VecVecN'_eq n c1] <;> rfl

theorem readU64VecVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64VecVecN' s n).rest := by
  rw [readU64VecVecN'_eq n h]; exact readU64VecVecN_rest_canon n h

theorem readU64VecVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64VecVec s).rest := by
  simp only [readU64VecVec]
  canon_rest [readCount_rest_canon, readU64VecVecN_rest_canon]

theorem readU64VecVec'_eq {s : ByteList} (h : bytesCanon s) :
    readU64VecVec' s = readU64VecVec s := by
  have c1 := readCount_rest_canon h
  simp only [readU64VecVec', readU64VecVec, readCount'_eq h,
      readU64VecVecN'_eq (readCount s).val c1] <;> rfl

theorem readU64VecVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64VecVec' s).rest := by
  rw [readU64VecVec'_eq h]; exact readU64VecVec_rest_canon h

theorem readU64VecVecVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readU64VecVecVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readU64VecVecVecN s n).rest :=
      readU64VecVecVecN_rest_canon n
    simp only [readU64VecVecVecN]
    canon_rest [ih, readU64VecVec_rest_canon]

theorem readU64VecVecVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readU64VecVecVecN' s n = readU64VecVecVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readU64VecVec_rest_canon h
    simp only [readU64VecVecVecN', readU64VecVecVecN, readU64VecVec'_eq h,
        readU64VecVecVecN'_eq n c1] <;> rfl

theorem readU64VecVecVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64VecVecVecN' s n).rest := by
  rw [readU64VecVecVecN'_eq n h]; exact readU64VecVecVecN_rest_canon n h

theorem readU64VecVecVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64VecVecVec s).rest := by
  simp only [readU64VecVecVec]
  canon_rest [readCount_rest_canon, readU64VecVecVecN_rest_canon]

theorem readU64VecVecVec'_eq {s : ByteList} (h : bytesCanon s) :
    readU64VecVecVec' s = readU64VecVecVec s := by
  have c1 := readCount_rest_canon h
  simp only [readU64VecVecVec', readU64VecVecVec, readCount'_eq h,
      readU64VecVecVecN'_eq (readCount s).val c1] <;> rfl

theorem readU64VecVecVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64VecVecVec' s).rest := by
  rw [readU64VecVecVec'_eq h]; exact readU64VecVecVec_rest_canon h

theorem readExtVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readExtVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readExtVecN s n).rest :=
      readExtVecN_rest_canon n
    simp only [readExtVecN]
    canon_rest [ih, readExtGl_rest_canon]

theorem readExtVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readExtVecN' s n = readExtVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readExtGl_rest_canon h
    simp only [readExtVecN', readExtVecN, readExtGl'_eq h, readExtVecN'_eq n c1] <;> rfl

theorem readExtVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readExtVecN' s n).rest := by
  rw [readExtVecN'_eq n h]; exact readExtVecN_rest_canon n h

theorem readExtVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readExtVec s).rest := by
  simp only [readExtVec]
  canon_rest [readCount_rest_canon, readExtVecN_rest_canon]

theorem readExtVec'_eq {s : ByteList} (h : bytesCanon s) : readExtVec' s = readExtVec s := by
  have c1 := readCount_rest_canon h
  simp only [readExtVec', readExtVec, readCount'_eq h, readExtVecN'_eq (readCount s).val c1] <;> rfl

theorem readExtVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readExtVec' s).rest := by
  rw [readExtVec'_eq h]; exact readExtVec_rest_canon h

theorem readExtVecVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readExtVecVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readExtVecVecN s n).rest :=
      readExtVecVecN_rest_canon n
    simp only [readExtVecVecN]
    canon_rest [ih, readExtVec_rest_canon]

theorem readExtVecVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readExtVecVecN' s n = readExtVecVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readExtVec_rest_canon h
    simp only [readExtVecVecN', readExtVecVecN, readExtVec'_eq h, readExtVecVecN'_eq n c1] <;> rfl

theorem readExtVecVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readExtVecVecN' s n).rest := by
  rw [readExtVecVecN'_eq n h]; exact readExtVecVecN_rest_canon n h

theorem readExtVecVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readExtVecVec s).rest := by
  simp only [readExtVecVec]
  canon_rest [readCount_rest_canon, readExtVecVecN_rest_canon]

theorem readExtVecVec'_eq {s : ByteList} (h : bytesCanon s) :
    readExtVecVec' s = readExtVecVec s := by
  have c1 := readCount_rest_canon h
  simp only [readExtVecVec', readExtVecVec, readCount'_eq h,
      readExtVecVecN'_eq (readCount s).val c1] <;> rfl

theorem readExtVecVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readExtVecVec' s).rest := by
  rw [readExtVecVec'_eq h]; exact readExtVecVec_rest_canon h

theorem readOpenedRoundN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readOpenedRoundN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readOpenedRoundN s n).rest :=
      readOpenedRoundN_rest_canon n
    simp only [readOpenedRoundN]
    canon_rest [ih, readExtVecVec_rest_canon]

theorem readOpenedRoundN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readOpenedRoundN' s n = readOpenedRoundN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readExtVecVec_rest_canon h
    simp only [readOpenedRoundN', readOpenedRoundN, readExtVecVec'_eq h,
        readOpenedRoundN'_eq n c1] <;> rfl

theorem readOpenedRoundN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readOpenedRoundN' s n).rest := by
  rw [readOpenedRoundN'_eq n h]; exact readOpenedRoundN_rest_canon n h

theorem readOpenedRound_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readOpenedRound s).rest := by
  simp only [readOpenedRound]
  canon_rest [readCount_rest_canon, readOpenedRoundN_rest_canon]

theorem readOpenedRound'_eq {s : ByteList} (h : bytesCanon s) :
    readOpenedRound' s = readOpenedRound s := by
  have c1 := readCount_rest_canon h
  simp only [readOpenedRound', readOpenedRound, readCount'_eq h,
      readOpenedRoundN'_eq (readCount s).val c1] <;> rfl

theorem readOpenedRound'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readOpenedRound' s).rest := by
  rw [readOpenedRound'_eq h]; exact readOpenedRound_rest_canon h

theorem readDigestVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readDigestVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readDigestVecN s n).rest :=
      readDigestVecN_rest_canon n
    simp only [readDigestVecN]
    canon_rest [ih, readDigest_rest_canon]

theorem readDigestVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readDigestVecN' s n = readDigestVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readDigest_rest_canon h
    simp only [readDigestVecN', readDigestVecN, readDigest'_eq h, readDigestVecN'_eq n c1] <;> rfl

theorem readDigestVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readDigestVecN' s n).rest := by
  rw [readDigestVecN'_eq n h]; exact readDigestVecN_rest_canon n h

theorem readDigestVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readDigestVec s).rest := by
  simp only [readDigestVec]
  canon_rest [readCount_rest_canon, readDigestVecN_rest_canon]

theorem readDigestVec'_eq {s : ByteList} (h : bytesCanon s) :
    readDigestVec' s = readDigestVec s := by
  have c1 := readCount_rest_canon h
  simp only [readDigestVec', readDigestVec, readCount'_eq h,
      readDigestVecN'_eq (readCount s).val c1] <;> rfl

theorem readDigestVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readDigestVec' s).rest := by
  rw [readDigestVec'_eq h]; exact readDigestVec_rest_canon h

theorem readMerkleCap_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readMerkleCap s).rest := by
  simp only [readMerkleCap]
  canon_rest [readCount_rest_canon, readDigest_rest_canon]

theorem readMerkleCap'_eq {s : ByteList} (h : bytesCanon s) :
    readMerkleCap' s = readMerkleCap s := by
  have c1 := readCount_rest_canon h
  simp only [readMerkleCap', readMerkleCap, readCount'_eq h, readDigest'_eq c1] <;> rfl

theorem readMerkleCap'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readMerkleCap' s).rest := by
  rw [readMerkleCap'_eq h]; exact readMerkleCap_rest_canon h

theorem readMerkleCapVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readMerkleCapVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readMerkleCapVecN s n).rest :=
      readMerkleCapVecN_rest_canon n
    simp only [readMerkleCapVecN]
    canon_rest [ih, readMerkleCap_rest_canon]

theorem readMerkleCapVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readMerkleCapVecN' s n = readMerkleCapVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readMerkleCap_rest_canon h
    simp only [readMerkleCapVecN', readMerkleCapVecN, readMerkleCap'_eq h,
        readMerkleCapVecN'_eq n c1] <;> rfl

theorem readMerkleCapVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readMerkleCapVecN' s n).rest := by
  rw [readMerkleCapVecN'_eq n h]; exact readMerkleCapVecN_rest_canon n h

theorem readMerkleCapVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readMerkleCapVec s).rest := by
  simp only [readMerkleCapVec]
  canon_rest [readCount_rest_canon, readMerkleCapVecN_rest_canon]

theorem readMerkleCapVec'_eq {s : ByteList} (h : bytesCanon s) :
    readMerkleCapVec' s = readMerkleCapVec s := by
  have c1 := readCount_rest_canon h
  simp only [readMerkleCapVec', readMerkleCapVec, readCount'_eq h,
      readMerkleCapVecN'_eq (readCount s).val c1] <;> rfl

theorem readMerkleCapVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readMerkleCapVec' s).rest := by
  rw [readMerkleCapVec'_eq h]; exact readMerkleCapVec_rest_canon h

theorem readCommitments_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCommitments s).rest := by
  simp only [readCommitments]
  canon_rest [readMerkleCap_rest_canon]

theorem readCommitments'_eq {s : ByteList} (h : bytesCanon s) :
    readCommitments' s = readCommitments s := by
  have c1 := readMerkleCap_rest_canon h
  have c2 := readMerkleCap_rest_canon c1
  simp only [readCommitments', readCommitments, readMerkleCap'_eq h, readMerkleCap'_eq c1,
      readMerkleCap'_eq c2] <;> rfl

theorem readCommitments'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCommitments' s).rest := by
  rw [readCommitments'_eq h]; exact readCommitments_rest_canon h

theorem readBatchOpening_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchOpening s).rest := by
  simp only [readBatchOpening]
  canon_rest [readDigestVec_rest_canon, readU64VecVecVec_rest_canon]

theorem readBatchOpening'_eq {s : ByteList} (h : bytesCanon s) :
    readBatchOpening' s = readBatchOpening s := by
  have c1 := readU64VecVecVec_rest_canon h
  simp only [readBatchOpening', readBatchOpening, readU64VecVecVec'_eq h,
      readDigestVec'_eq c1] <;> rfl

theorem readBatchOpening'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchOpening' s).rest := by
  rw [readBatchOpening'_eq h]; exact readBatchOpening_rest_canon h

theorem readBatchOpeningVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readBatchOpeningVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readBatchOpeningVecN s n).rest :=
      readBatchOpeningVecN_rest_canon n
    simp only [readBatchOpeningVecN]
    canon_rest [ih, readBatchOpening_rest_canon]

theorem readBatchOpeningVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readBatchOpeningVecN' s n = readBatchOpeningVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readBatchOpening_rest_canon h
    simp only [readBatchOpeningVecN', readBatchOpeningVecN, readBatchOpening'_eq h,
        readBatchOpeningVecN'_eq n c1] <;> rfl

theorem readBatchOpeningVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchOpeningVecN' s n).rest := by
  rw [readBatchOpeningVecN'_eq n h]; exact readBatchOpeningVecN_rest_canon n h

theorem readBatchOpeningVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchOpeningVec s).rest := by
  simp only [readBatchOpeningVec]
  canon_rest [readBatchOpeningVecN_rest_canon, readCount_rest_canon]

theorem readBatchOpeningVec'_eq {s : ByteList} (h : bytesCanon s) :
    readBatchOpeningVec' s = readBatchOpeningVec s := by
  have c1 := readCount_rest_canon h
  simp only [readBatchOpeningVec', readBatchOpeningVec, readCount'_eq h,
      readBatchOpeningVecN'_eq (readCount s).val c1] <;> rfl

theorem readBatchOpeningVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchOpeningVec' s).rest := by
  rw [readBatchOpeningVec'_eq h]; exact readBatchOpeningVec_rest_canon h

theorem readCommitPhaseStep_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCommitPhaseStep s).rest := by
  simp only [readCommitPhaseStep]
  canon_rest [readDigestVec_rest_canon, readExtVecVec_rest_canon, readU8_rest_canon]

theorem readCommitPhaseStep'_eq {s : ByteList} (h : bytesCanon s) :
    readCommitPhaseStep' s = readCommitPhaseStep s := by
  have c1 := readU8_rest_canon h
  have c2 := readExtVecVec_rest_canon c1
  simp only [readCommitPhaseStep', readCommitPhaseStep, readU8'_eq h, readExtVecVec'_eq c1,
      readDigestVec'_eq c2] <;> rfl

theorem readCommitPhaseStep'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCommitPhaseStep' s).rest := by
  rw [readCommitPhaseStep'_eq h]; exact readCommitPhaseStep_rest_canon h

theorem readCommitPhaseStepVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readCommitPhaseStepVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readCommitPhaseStepVecN s n).rest :=
      readCommitPhaseStepVecN_rest_canon n
    simp only [readCommitPhaseStepVecN]
    canon_rest [ih, readCommitPhaseStep_rest_canon]

theorem readCommitPhaseStepVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readCommitPhaseStepVecN' s n = readCommitPhaseStepVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readCommitPhaseStep_rest_canon h
    simp only [readCommitPhaseStepVecN', readCommitPhaseStepVecN, readCommitPhaseStep'_eq h,
        readCommitPhaseStepVecN'_eq n c1] <;> rfl

theorem readCommitPhaseStepVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCommitPhaseStepVecN' s n).rest := by
  rw [readCommitPhaseStepVecN'_eq n h]; exact readCommitPhaseStepVecN_rest_canon n h

theorem readCommitPhaseStepVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCommitPhaseStepVec s).rest := by
  simp only [readCommitPhaseStepVec]
  canon_rest [readCommitPhaseStepVecN_rest_canon, readCount_rest_canon]

theorem readCommitPhaseStepVec'_eq {s : ByteList} (h : bytesCanon s) :
    readCommitPhaseStepVec' s = readCommitPhaseStepVec s := by
  have c1 := readCount_rest_canon h
  simp only [readCommitPhaseStepVec', readCommitPhaseStepVec, readCount'_eq h,
      readCommitPhaseStepVecN'_eq (readCount s).val c1] <;> rfl

theorem readCommitPhaseStepVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCommitPhaseStepVec' s).rest := by
  rw [readCommitPhaseStepVec'_eq h]; exact readCommitPhaseStepVec_rest_canon h

theorem readFriProof_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readFriProof s).rest := by
  simp only [readFriProof]
  canon_rest [readBatchOpeningVec_rest_canon, readCommitPhaseStepVec_rest_canon,
      readExtVec_rest_canon, readMerkleCapVec_rest_canon, readU64LE_rest_canon,
      readU64Vec_rest_canon]

theorem readFriProof'_eq {s : ByteList} (h : bytesCanon s) : readFriProof' s = readFriProof s := by
  have c1 := readMerkleCapVec_rest_canon h
  have c2 := readU64Vec_rest_canon c1
  have c3 := readBatchOpeningVec_rest_canon c2
  have c4 := readCommitPhaseStepVec_rest_canon c3
  have c5 := readExtVec_rest_canon c4
  simp only [readFriProof', readFriProof, readMerkleCapVec'_eq h, readU64Vec'_eq c1,
      readBatchOpeningVec'_eq c2, readCommitPhaseStepVec'_eq c3, readExtVec'_eq c4,
      readU64LE'_eq c5] <;> rfl

theorem readFriProof'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readFriProof' s).rest := by
  rw [readFriProof'_eq h]; exact readFriProof_rest_canon h

theorem readPreprocessedOpt_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readPreprocessedOpt s).rest := by
  simp only [readPreprocessedOpt]
  canon_rest [readOpenedRound_rest_canon, readU8_rest_canon]

theorem readPreprocessedOpt'_eq {s : ByteList} (h : bytesCanon s) :
    readPreprocessedOpt' s = readPreprocessedOpt s := by
  have c1 := readU8_rest_canon h
  simp only [readPreprocessedOpt', readPreprocessedOpt, readU8'_eq h,
      readOpenedRound'_eq c1] <;> rfl

theorem readPreprocessedOpt'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readPreprocessedOpt' s).rest := by
  rw [readPreprocessedOpt'_eq h]; exact readPreprocessedOpt_rest_canon h

theorem readShardProof_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardProof s).rest := by
  simp only [readShardProof]
  canon_rest [readCommitments_rest_canon, readExtVec_rest_canon, readFriProof_rest_canon,
      readOpenedRound_rest_canon, readPreprocessedOpt_rest_canon, readU8Vec_rest_canon]

theorem readShardProof'_eq {s : ByteList} (h : bytesCanon s) :
    readShardProof' s = readShardProof s := by
  have c1 := readU8Vec_rest_canon h
  have c2 := readCommitments_rest_canon c1
  have c3 := readExtVec_rest_canon c2
  have c4 := readU8Vec_rest_canon c3
  have c5 := readFriProof_rest_canon c4
  have c6 := readOpenedRound_rest_canon c5
  have c7 := readPreprocessedOpt_rest_canon c6
  have c8 := readOpenedRound_rest_canon c7
  simp only [readShardProof', readShardProof, readU8Vec'_eq h, readCommitments'_eq c1,
      readExtVec'_eq c2, readU8Vec'_eq c3, readFriProof'_eq c4, readOpenedRound'_eq c5,
      readPreprocessedOpt'_eq c6, readOpenedRound'_eq c7, readOpenedRound'_eq c8] <;> rfl

theorem readShardProof'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardProof' s).rest := by
  rw [readShardProof'_eq h]; exact readShardProof_rest_canon h

theorem readShardProofVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readShardProofVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readShardProofVecN s n).rest :=
      readShardProofVecN_rest_canon n
    simp only [readShardProofVecN]
    canon_rest [ih, readShardProof_rest_canon]

theorem readShardProofVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readShardProofVecN' s n = readShardProofVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readShardProof_rest_canon h
    simp only [readShardProofVecN', readShardProofVecN, readShardProof'_eq h,
        readShardProofVecN'_eq n c1] <;> rfl

theorem readShardProofVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardProofVecN' s n).rest := by
  rw [readShardProofVecN'_eq n h]; exact readShardProofVecN_rest_canon n h

theorem readShardProofVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardProofVec s).rest := by
  simp only [readShardProofVec]
  canon_rest [readCount_rest_canon, readShardProofVecN_rest_canon]

theorem readShardProofVec'_eq {s : ByteList} (h : bytesCanon s) :
    readShardProofVec' s = readShardProofVec s := by
  have c1 := readCount_rest_canon h
  simp only [readShardProofVec', readShardProofVec, readCount'_eq h,
      readShardProofVecN'_eq (readCount s).val c1] <;> rfl

theorem readShardProofVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardProofVec' s).rest := by
  rw [readShardProofVec'_eq h]; exact readShardProofVec_rest_canon h

theorem readShardHeader_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardHeader s).rest := by
  simp only [readShardHeader]
  canon_rest [readMerkleCap_rest_canon, readU64VecVec_rest_canon, readU8Vec_rest_canon]

theorem readShardHeader'_eq {s : ByteList} (h : bytesCanon s) :
    readShardHeader' s = readShardHeader s := by
  have c1 := readU8Vec_rest_canon h
  have c2 := readMerkleCap_rest_canon c1
  have c3 := readU8Vec_rest_canon c2
  simp only [readShardHeader', readShardHeader, readU8Vec'_eq h, readMerkleCap'_eq c1,
      readU8Vec'_eq c2, readU64VecVec'_eq c3] <;> rfl

theorem readShardHeader'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardHeader' s).rest := by
  rw [readShardHeader'_eq h]; exact readShardHeader_rest_canon h

theorem readShardHeaderVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readShardHeaderVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readShardHeaderVecN s n).rest :=
      readShardHeaderVecN_rest_canon n
    simp only [readShardHeaderVecN]
    canon_rest [ih, readShardHeader_rest_canon]

theorem readShardHeaderVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readShardHeaderVecN' s n = readShardHeaderVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readShardHeader_rest_canon h
    simp only [readShardHeaderVecN', readShardHeaderVecN, readShardHeader'_eq h,
        readShardHeaderVecN'_eq n c1] <;> rfl

theorem readShardHeaderVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardHeaderVecN' s n).rest := by
  rw [readShardHeaderVecN'_eq n h]; exact readShardHeaderVecN_rest_canon n h

theorem readShardHeaderVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardHeaderVec s).rest := by
  simp only [readShardHeaderVec]
  canon_rest [readCount_rest_canon, readShardHeaderVecN_rest_canon]

theorem readShardHeaderVec'_eq {s : ByteList} (h : bytesCanon s) :
    readShardHeaderVec' s = readShardHeaderVec s := by
  have c1 := readCount_rest_canon h
  simp only [readShardHeaderVec', readShardHeaderVec, readCount'_eq h,
      readShardHeaderVecN'_eq (readCount s).val c1] <;> rfl

theorem readShardHeaderVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readShardHeaderVec' s).rest := by
  rw [readShardHeaderVec'_eq h]; exact readShardHeaderVec_rest_canon h

theorem readBatchMessage_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchMessage s).rest := by
  simp only [readBatchMessage]
  canon_rest [readU64LE_rest_canon, readU64Vec_rest_canon]

theorem readBatchMessage'_eq {s : ByteList} (h : bytesCanon s) :
    readBatchMessage' s = readBatchMessage s := by
  have c1 := readU64Vec_rest_canon h
  simp only [readBatchMessage', readBatchMessage, readU64Vec'_eq h, readU64LE'_eq c1] <;> rfl

theorem readBatchMessage'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchMessage' s).rest := by
  rw [readBatchMessage'_eq h]; exact readBatchMessage_rest_canon h

theorem readBatchMessageVecN_rest_canon : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    bytesCanon (readBatchMessageVecN s n).rest
  | 0, _, h => h
  | n + 1, _, h => by
    have ih : ∀ {s : ByteList}, bytesCanon s → bytesCanon (readBatchMessageVecN s n).rest :=
      readBatchMessageVecN_rest_canon n
    simp only [readBatchMessageVecN]
    canon_rest [ih, readBatchMessage_rest_canon]

theorem readBatchMessageVecN'_eq : ∀ (n : Nat) {s : ByteList}, bytesCanon s →
    readBatchMessageVecN' s n = readBatchMessageVecN s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have c1 := readBatchMessage_rest_canon h
    simp only [readBatchMessageVecN', readBatchMessageVecN, readBatchMessage'_eq h,
        readBatchMessageVecN'_eq n c1] <;> rfl

theorem readBatchMessageVecN'_rest_canon (n : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchMessageVecN' s n).rest := by
  rw [readBatchMessageVecN'_eq n h]; exact readBatchMessageVecN_rest_canon n h

theorem readBatchMessageVec_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchMessageVec s).rest := by
  simp only [readBatchMessageVec]
  canon_rest [readBatchMessageVecN_rest_canon, readCount_rest_canon]

theorem readBatchMessageVec'_eq {s : ByteList} (h : bytesCanon s) :
    readBatchMessageVec' s = readBatchMessageVec s := by
  have c1 := readCount_rest_canon h
  simp only [readBatchMessageVec', readBatchMessageVec, readCount'_eq h,
      readBatchMessageVecN'_eq (readCount s).val c1] <;> rfl

theorem readBatchMessageVec'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchMessageVec' s).rest := by
  rw [readBatchMessageVec'_eq h]; exact readBatchMessageVec_rest_canon h

theorem readU8'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU8' s).rest := by
  rw [readU8'_eq h]; exact readU8_rest_canon h

theorem readU16LE'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU16LE' s).rest := by
  rw [readU16LE'_eq h]; exact readU16LE_rest_canon h

theorem readU32LE'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU32LE' s).rest := by
  rw [readU32LE'_eq h]; exact readU32LE_rest_canon h

theorem readU64LE'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readU64LE' s).rest := by
  rw [readU64LE'_eq h]; exact readU64LE_rest_canon h

theorem takeU32Word'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (takeU32Word' s).rest := by
  rw [takeU32Word'_eq h]; exact takeU32Word_rest_canon h

theorem takeBlock64'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (takeBlock64' s).rest := by
  rw [takeBlock64'_eq h]; exact takeBlock64_rest_canon h

theorem readCount'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readCount' s).rest := by
  rw [readCount'_eq h]; exact readCount_rest_canon h

theorem readGlCanonical'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readGlCanonical' s).rest := by
  rw [readGlCanonical'_eq h]; exact readGlCanonical_rest_canon h

theorem readExtGl'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readExtGl' s).rest := by
  rw [readExtGl'_eq h]; exact readExtGl_rest_canon h

theorem readDigest'_rest_canon {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readDigest' s).rest := by
  rw [readDigest'_eq h]; exact readDigest_rest_canon h

theorem readPinnedValues_rest_canon (pinning : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readPinnedValues pinning s).rest := by
  simp only [readPinnedValues]
  canon_rest [readOpenedRound_rest_canon]

theorem readPinnedValues'_eq (pinning : Nat) {s : ByteList} (h : bytesCanon s) :
    readPinnedValues' pinning s = readPinnedValues pinning s := by
  simp only [readPinnedValues', readPinnedValues, readOpenedRound'_eq h]

/-- `readBatchProof` consumes the whole stream or fails, so its remainder is always empty. -/
theorem readBatchProof_rest_canon (pinning : Nat) (s : ByteList) :
    bytesCanon (readBatchProof pinning s).rest := by
  simp only [readBatchProof]
  canon_rest []

/-- The primed batch-proof parser agrees with `readBatchProof` on every canonical stream. -/
theorem readBatchProof'_eq (pinning : Nat) {s : ByteList} (h : bytesCanon s) :
    readBatchProof' pinning s = readBatchProof pinning s := by
  have c1 := readShardHeaderVec_rest_canon h
  have c2 := readBatchMessageVec_rest_canon c1
  have c3 := readShardProofVec_rest_canon c2
  simp only [readBatchProof', readBatchProof, readShardHeaderVec'_eq h,
    readBatchMessageVec'_eq c1, readShardProofVec'_eq c2, readPinnedValues'_eq _ c3] <;> rfl

theorem readBatchProof'_rest_canon (pinning : Nat) {s : ByteList} (h : bytesCanon s) :
    bytesCanon (readBatchProof' pinning s).rest := by
  rw [readBatchProof'_eq pinning h]; exact readBatchProof_rest_canon pinning s

end StarkWire
