import IxCCAiur.Compression.StarkWireWords

/-! # 8-byte-packed canonical stream readers for batch proofs (`StarkWireStream8`)

`ByteList` stores one byte per `<ROM:3>` cell and shares its Ixon constructor address with
`BitList` and `NatList`, forcing `ShapeInfer` to widen its head to `BigNat`. `Bytes8` packs eight
checked bytes into one `cons8` node (with `cons1` for the final `< 8` tail bytes), so a fresh
inductive avoids constructor-address aliasing, cuts proof-stream ROM allocations by `8x`, and lets
`readU64LE8` decode a 64-bit word from one `cons8` load when aligned (two when crossing a boundary).

Every reader agrees unconditionally with the corresponding `StarkWireWords` reader on
`Stream8.toByteList`, and `readBatchProof8_eq` composes that agreement with `readBatchProof'_eq`
and `bytes8Canon_toByteList` to yield `StarkWire.readBatchProof`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped Ix.Circuit

namespace StarkWire

/-- Packed byte list: eight bytes per `cons8` cell, with `cons1` for trailing bytes. -/
inductive Bytes8 where
  | nil
  | cons8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (rest : Bytes8)
  | cons1 (b0 : Nat) (rest : Bytes8)
  deriving BEq, DecidableEq, Repr

/-- Flatten a packed `Bytes8` stream into a plain `ByteList`. -/
def Bytes8.toByteList : Bytes8 → ByteList
  | .nil => .nil
  | .cons8 b0 b1 b2 b3 b4 b5 b6 b7 r =>
    .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 r.toByteList)))))))
  | .cons1 b r => .cons b r.toByteList

/-- Every byte stored in a `Bytes8` stream is `< 256`. -/
def bytes8Canon : Bytes8 → Prop
  | .nil => True
  | .cons8 b0 b1 b2 b3 b4 b5 b6 b7 r =>
    b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
    b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧ bytes8Canon r
  | .cons1 b r => b < 256 ∧ bytes8Canon r

theorem bytes8Canon_toByteList : ∀ {b : Bytes8}, bytes8Canon b → bytesCanon b.toByteList
  | .nil, _ => bytesCanon_nil
  | .cons1 _ _, ⟨hb, hr⟩ => bytesCanon_cons hb (bytes8Canon_toByteList hr)
  | .cons8 _ _ _ _ _ _ _ _ _, ⟨h0, h1, h2, h3, h4, h5, h6, h7, hr⟩ =>
    bytesCanon_cons h0 <| bytesCanon_cons h1 <| bytesCanon_cons h2 <| bytesCanon_cons h3 <|
    bytesCanon_cons h4 <| bytesCanon_cons h5 <| bytesCanon_cons h6 <| bytesCanon_cons h7 <|
    bytes8Canon_toByteList hr

/-- Cursor into a `Bytes8` stream. For `cur = cons8 ..`, `k` indexes the next byte (`0..6`, with
any value `≥ 7` reading `b7`); for `nil` and `cons1`, `k` is ignored. -/
structure Stream8 where
  k : Nat
  cur : Bytes8
  deriving BEq, DecidableEq, Repr

def Stream8.empty : Stream8 := { k := 0, cur := .nil }

def Stream8.ofBytes8 (b : Bytes8) : Stream8 := { k := 0, cur := b }

def Stream8.toByteList (s : Stream8) : ByteList :=
  match s.cur with
  | .nil => .nil
  | .cons1 b r => .cons b r.toByteList
  | .cons8 b0 b1 b2 b3 b4 b5 b6 b7 r =>
    let t := r.toByteList
    match s.k with
    | 0 => .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 t)))))))
    | 1 => .cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 t))))))
    | 2 => .cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 t)))))
    | 3 => .cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 t))))
    | 4 => .cons b4 (.cons b5 (.cons b6 (.cons b7 t)))
    | 5 => .cons b5 (.cons b6 (.cons b7 t))
    | 6 => .cons b6 (.cons b7 t)
    | _ => .cons b7 t

@[simp] theorem Stream8.toByteList_empty : Stream8.empty.toByteList = .nil := rfl
@[simp] theorem Stream8.toByteList_ofBytes8 (b : Bytes8) :
    (Stream8.ofBytes8 b).toByteList = b.toByteList := by
  cases b <;> rfl

/-! ## Parse results -/

local macro "mkParse8 " name:ident ty:term : command =>
  `(structure $name where
      ok : Nat
      val : $ty
      rest : Stream8
      deriving BEq, DecidableEq, Repr)

mkParse8 Parse8Nat Nat
mkParse8 Parse8U64 U64Bytes
mkParse8 Parse8Ext ExtGl
mkParse8 Parse8Digest DigestBytes
mkParse8 Parse8NatList NatList
mkParse8 Parse8U64List U64List
mkParse8 Parse8U64ListList U64ListList
mkParse8 Parse8U64List3 U64List3
mkParse8 Parse8ExtList ExtGlList
mkParse8 Parse8ExtListList ExtGlListList
mkParse8 Parse8OpenedRound OpenedRound
mkParse8 Parse8DigestList DigestBytesList
mkParse8 Parse8CapList MerkleCapList
mkParse8 Parse8Commitments Commitments
mkParse8 Parse8BatchOpening BatchMultiOpening
mkParse8 Parse8BatchOpenings BatchMultiOpeningList
mkParse8 Parse8CommitStep CommitPhaseMultiStep
mkParse8 Parse8CommitSteps CommitPhaseMultiStepList
mkParse8 Parse8FriProof FriProof
mkParse8 Parse8PrepOpt PreprocessedOpt
mkParse8 Parse8ShardProof ShardProof
mkParse8 Parse8ShardProofs ShardProofList
mkParse8 Parse8ShardHeader ShardHeader
mkParse8 Parse8ShardHeaders ShardHeaderList
mkParse8 Parse8BatchMessage BatchMessage
mkParse8 Parse8BatchMessages BatchMessageList
mkParse8 Parse8BatchProof BatchProof

/-! ## Primitive readers -/

@[circuit_noinline]
def readU8_8 (s : Stream8) : Parse8Nat :=
  match s.cur with
  | .nil => { ok := 0, val := 0, rest := .empty }
  | .cons1 b r => { ok := 1, val := b, rest := { k := 0, cur := r } }
  | .cons8 b0 b1 b2 b3 b4 b5 b6 b7 r =>
    match s.k with
    | 0 => { ok := 1, val := b0, rest := { k := 1, cur := s.cur } }
    | 1 => { ok := 1, val := b1, rest := { k := 2, cur := s.cur } }
    | 2 => { ok := 1, val := b2, rest := { k := 3, cur := s.cur } }
    | 3 => { ok := 1, val := b3, rest := { k := 4, cur := s.cur } }
    | 4 => { ok := 1, val := b4, rest := { k := 5, cur := s.cur } }
    | 5 => { ok := 1, val := b5, rest := { k := 6, cur := s.cur } }
    | 6 => { ok := 1, val := b6, rest := { k := 7, cur := s.cur } }
    | _ => { ok := 1, val := b7, rest := { k := 0, cur := r } }

@[circuit_noinline]
def readU64LE8Slow (s : Stream8) : Parse8U64 :=
  let bad : Parse8U64 := { ok := 0, val := u64Zero, rest := .empty }
  let r0 := readU8_8 s;       if r0.ok == 0 then bad else
  let r1 := readU8_8 r0.rest; if r1.ok == 0 then bad else
  let r2 := readU8_8 r1.rest; if r2.ok == 0 then bad else
  let r3 := readU8_8 r2.rest; if r3.ok == 0 then bad else
  let r4 := readU8_8 r3.rest; if r4.ok == 0 then bad else
  let r5 := readU8_8 r4.rest; if r5.ok == 0 then bad else
  let r6 := readU8_8 r5.rest; if r6.ok == 0 then bad else
  let r7 := readU8_8 r6.rest; if r7.ok == 0 then bad else
  { ok := 1
    val := { b0 := r0.val, b1 := r1.val, b2 := r2.val, b3 := r3.val,
             b4 := r4.val, b5 := r5.val, b6 := r6.val, b7 := r7.val }
    rest := r7.rest }

@[circuit_noinline]
def readU64LE8 (s : Stream8) : Parse8U64 :=
  match s.cur with
  | .cons8 b0 b1 b2 b3 b4 b5 b6 b7 r =>
    match s.k with
    | 0 =>
      { ok := 1
        val := { b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4, b5 := b5, b6 := b6, b7 := b7 }
        rest := { k := 0, cur := r } }
    | k =>
      match r with
      | .cons8 c0 c1 c2 c3 c4 c5 c6 _ _ =>
        match k with
        | 1 => { ok := 1, val := { b0 := b1, b1 := b2, b2 := b3, b3 := b4, b4 := b5, b5 := b6, b6 := b7, b7 := c0 }, rest := { k := 1, cur := r } }
        | 2 => { ok := 1, val := { b0 := b2, b1 := b3, b2 := b4, b3 := b5, b4 := b6, b5 := b7, b6 := c0, b7 := c1 }, rest := { k := 2, cur := r } }
        | 3 => { ok := 1, val := { b0 := b3, b1 := b4, b2 := b5, b3 := b6, b4 := b7, b5 := c0, b6 := c1, b7 := c2 }, rest := { k := 3, cur := r } }
        | 4 => { ok := 1, val := { b0 := b4, b1 := b5, b2 := b6, b3 := b7, b4 := c0, b5 := c1, b6 := c2, b7 := c3 }, rest := { k := 4, cur := r } }
        | 5 => { ok := 1, val := { b0 := b5, b1 := b6, b2 := b7, b3 := c0, b4 := c1, b5 := c2, b6 := c3, b7 := c4 }, rest := { k := 5, cur := r } }
        | 6 => { ok := 1, val := { b0 := b6, b1 := b7, b2 := c0, b3 := c1, b4 := c2, b5 := c3, b6 := c4, b7 := c5 }, rest := { k := 6, cur := r } }
        | _ => { ok := 1, val := { b0 := b7, b1 := c0, b2 := c1, b3 := c2, b4 := c3, b5 := c4, b6 := c5, b7 := c6 }, rest := { k := 7, cur := r } }
      | _ => readU64LE8Slow s
  | _ => readU64LE8Slow s

@[circuit_noinline]
def readCount8 (s : Stream8) : Parse8Nat :=
  let r := readU64LE8 s
  if r.ok == 0 then { ok := 0, val := 0, rest := .empty }
  else
    let u := r.val
    if u.b4 + u.b5 + u.b6 + u.b7 == 0 then
      let n := u.b0 + 256 * u.b1 + 65536 * u.b2 + 16777216 * u.b3
      { ok := 1, val := n, rest := r.rest }
    else { ok := 0, val := 0, rest := .empty }

@[circuit_noinline]
def readGlCanonical8 (s : Stream8) : Parse8Nat :=
  let r := readU64LE8 s
  if r.ok * glLtPBytes r.val == 1 then { ok := 1, val := glValBytes r.val, rest := r.rest }
  else { ok := 0, val := 0, rest := .empty }

@[circuit_noinline]
def readExtGl8 (s : Stream8) : Parse8Ext :=
  let r0 := readGlCanonical8 s
  let r1 := readGlCanonical8 r0.rest
  let r2 := readGlCanonical8 r1.rest
  if r0.ok * r1.ok * r2.ok == 0 then { ok := 0, val := extZero, rest := .empty }
  else { ok := 1, val := { c0 := r0.val, c1 := r1.val, c2 := r2.val }, rest := r2.rest }

@[circuit_noinline]
def readDigest8 (s : Stream8) : Parse8Digest :=
  let r0 := readU64LE8 s
  let r1 := readU64LE8 r0.rest
  let r2 := readU64LE8 r1.rest
  let r3 := readU64LE8 r2.rest
  { ok := r0.ok * r1.ok * r2.ok * r3.ok
    val := { d0 := r0.val, d1 := r1.val, d2 := r2.val, d3 := r3.val }
    rest := r3.rest }

/-! ## Batch proof readers -/

@[circuit_noinline]
def readU8VecN8 (s : Stream8) : Nat → Parse8NatList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readU8_8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readU8VecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readU8Vec8 (s : Stream8) : Parse8NatList :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty } else readU8VecN8 rn.rest rn.val

@[circuit_noinline]
def readU64VecN8Step (s : Stream8) : Nat → Parse8U64List
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readU64LE8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readU64VecN8Step r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_noinline]
def readU64VecN8Aligned4 (b : Bytes8) : Nat → Parse8U64List
  | n + 4 =>
    match b with
    | .cons8 a0 a1 a2 a3 a4 a5 a6 a7 (.cons8 b0 b1 b2 b3 b4 b5 b6 b7
        (.cons8 c0 c1 c2 c3 c4 c5 c6 c7 (.cons8 d0 d1 d2 d3 d4 d5 d6 d7 rest))) =>
      let t := readU64VecN8Aligned4 rest n
      let u0 : U64Bytes := { b0 := a0, b1 := a1, b2 := a2, b3 := a3, b4 := a4, b5 := a5, b6 := a6, b7 := a7 }
      let u1 : U64Bytes := { b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4, b5 := b5, b6 := b6, b7 := b7 }
      let u2 : U64Bytes := { b0 := c0, b1 := c1, b2 := c2, b3 := c3, b4 := c4, b5 := c5, b6 := c6, b7 := c7 }
      let u3 : U64Bytes := { b0 := d0, b1 := d1, b2 := d2, b3 := d3, b4 := d4, b5 := d5, b6 := d6, b7 := d7 }
      { ok := t.ok, val := .cons u0 (.cons u1 (.cons u2 (.cons u3 t.val))), rest := t.rest }
    | _ => readU64VecN8Step { k := 0, cur := b } (n + 4)
  | n => readU64VecN8Step { k := 0, cur := b } n
termination_by structural n => n

local macro "mkReadU64VecN8K " name:ident kVal:num pick:ident : command =>
  `(@[circuit_noinline]
    def $name (cur : Bytes8) : Nat → Parse8U64List
      | n + 4 =>
        match cur with
        | .cons8 a0 a1 a2 a3 a4 a5 a6 a7 (.cons8 b0 b1 b2 b3 b4 b5 b6 b7
            (.cons8 c0 c1 c2 c3 c4 c5 c6 c7 (.cons8 d0 d1 d2 d3 d4 d5 d6 d7 dRest))) =>
          match dRest with
          | .cons8 e0 e1 e2 e3 e4 e5 e6 _ _ =>
            let t := $name dRest n
            let u0 := $pick a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6
            let u1 := $pick b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6
            let u2 := $pick c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6
            let u3 := $pick d0 d1 d2 d3 d4 d5 d6 d7 e0 e1 e2 e3 e4 e5 e6
            { ok := t.ok, val := .cons u0 (.cons u1 (.cons u2 (.cons u3 t.val))), rest := t.rest }
          | _ => readU64VecN8Step { k := $kVal, cur := cur } (n + 4)
        | _ => readU64VecN8Step { k := $kVal, cur := cur } (n + 4)
      | n => readU64VecN8Step { k := $kVal, cur := cur } n
    termination_by structural n => n)

@[circuit_inline] private def pickU64K1 (_ x1 x2 x3 x4 x5 x6 x7 y0 _ _ _ _ _ _ : Nat) : U64Bytes :=
  { b0 := x1, b1 := x2, b2 := x3, b3 := x4, b4 := x5, b5 := x6, b6 := x7, b7 := y0 }
@[circuit_inline] private def pickU64K2 (_ _ x2 x3 x4 x5 x6 x7 y0 y1 _ _ _ _ _ : Nat) : U64Bytes :=
  { b0 := x2, b1 := x3, b2 := x4, b3 := x5, b4 := x6, b5 := x7, b6 := y0, b7 := y1 }
@[circuit_inline] private def pickU64K3 (_ _ _ x3 x4 x5 x6 x7 y0 y1 y2 _ _ _ _ : Nat) : U64Bytes :=
  { b0 := x3, b1 := x4, b2 := x5, b3 := x6, b4 := x7, b5 := y0, b6 := y1, b7 := y2 }
@[circuit_inline] private def pickU64K4 (_ _ _ _ x4 x5 x6 x7 y0 y1 y2 y3 _ _ _ : Nat) : U64Bytes :=
  { b0 := x4, b1 := x5, b2 := x6, b3 := x7, b4 := y0, b5 := y1, b6 := y2, b7 := y3 }
@[circuit_inline] private def pickU64K5 (_ _ _ _ _ x5 x6 x7 y0 y1 y2 y3 y4 _ _ : Nat) : U64Bytes :=
  { b0 := x5, b1 := x6, b2 := x7, b3 := y0, b4 := y1, b5 := y2, b6 := y3, b7 := y4 }
@[circuit_inline] private def pickU64K6 (_ _ _ _ _ _ x6 x7 y0 y1 y2 y3 y4 y5 _ : Nat) : U64Bytes :=
  { b0 := x6, b1 := x7, b2 := y0, b3 := y1, b4 := y2, b5 := y3, b6 := y4, b7 := y5 }
@[circuit_inline] private def pickU64K7 (_ _ _ _ _ _ _ x7 y0 y1 y2 y3 y4 y5 y6 : Nat) : U64Bytes :=
  { b0 := x7, b1 := y0, b2 := y1, b3 := y2, b4 := y3, b5 := y4, b6 := y5, b7 := y6 }

mkReadU64VecN8K readU64VecN8K1 1 pickU64K1
mkReadU64VecN8K readU64VecN8K2 2 pickU64K2
mkReadU64VecN8K readU64VecN8K3 3 pickU64K3
mkReadU64VecN8K readU64VecN8K4 4 pickU64K4
mkReadU64VecN8K readU64VecN8K5 5 pickU64K5
mkReadU64VecN8K readU64VecN8K6 6 pickU64K6
mkReadU64VecN8K readU64VecN8K7 7 pickU64K7

@[circuit_inline]
def readU64VecN8 (s : Stream8) (n : Nat) : Parse8U64List :=
  match s.k with
  | 0 => readU64VecN8Aligned4 s.cur n
  | 1 => readU64VecN8K1 s.cur n
  | 2 => readU64VecN8K2 s.cur n
  | 3 => readU64VecN8K3 s.cur n
  | 4 => readU64VecN8K4 s.cur n
  | 5 => readU64VecN8K5 s.cur n
  | 6 => readU64VecN8K6 s.cur n
  | _ => readU64VecN8K7 s.cur n

@[circuit_inline]
def readU64Vec8 (s : Stream8) : Parse8U64List :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty } else readU64VecN8 rn.rest rn.val

@[circuit_noinline]
def readU64VecVecN8 (s : Stream8) : Nat → Parse8U64ListList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readU64Vec8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readU64VecVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readU64VecVec8 (s : Stream8) : Parse8U64ListList :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty } else readU64VecVecN8 rn.rest rn.val

@[circuit_noinline]
def readU64VecVecVecN8 (s : Stream8) : Nat → Parse8U64List3
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readU64VecVec8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readU64VecVecVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readU64VecVecVec8 (s : Stream8) : Parse8U64List3 :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty } else readU64VecVecVecN8 rn.rest rn.val

@[circuit_noinline]
def readExtVecN8 (s : Stream8) : Nat → Parse8ExtList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readExtGl8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readExtVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readExtVec8 (s : Stream8) : Parse8ExtList :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty } else readExtVecN8 rn.rest rn.val

@[circuit_noinline]
def readExtVecVecN8 (s : Stream8) : Nat → Parse8ExtListList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readExtVec8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readExtVecVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readExtVecVec8 (s : Stream8) : Parse8ExtListList :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty } else readExtVecVecN8 rn.rest rn.val

@[circuit_noinline]
def readOpenedRoundN8 (s : Stream8) : Nat → Parse8OpenedRound
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readExtVecVec8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readOpenedRoundN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readOpenedRound8 (s : Stream8) : Parse8OpenedRound :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty } else readOpenedRoundN8 rn.rest rn.val

@[circuit_noinline]
def readDigestVecN8 (s : Stream8) : Nat → Parse8DigestList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readDigest8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readDigestVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readDigestVec8 (s : Stream8) : Parse8DigestList :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty } else readDigestVecN8 rn.rest rn.val

@[circuit_noinline]
def readMerkleCap8 (s : Stream8) : Parse8DigestList :=
  let rn := readCount8 s
  if rn.ok == 0 || rn.val != 1 then { ok := 0, val := .nil, rest := .empty }
  else
    let rd := readDigest8 rn.rest
    if rd.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else { ok := 1, val := .cons rd.val .nil, rest := rd.rest }

@[circuit_noinline]
def readMerkleCapVecN8 (s : Stream8) : Nat → Parse8CapList
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readMerkleCap8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readMerkleCapVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readMerkleCapVec8 (s : Stream8) : Parse8CapList :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty } else readMerkleCapVecN8 rn.rest rn.val

@[circuit_noinline]
def readCommitments8 (s : Stream8) : Parse8Commitments :=
  let bad : Parse8Commitments :=
    { ok := 0, val := { stage1 := .nil, stage2 := .nil, quotient := .nil }, rest := .empty }
  let r0 := readMerkleCap8 s;       if r0.ok == 0 then bad else
  let r1 := readMerkleCap8 r0.rest; if r1.ok == 0 then bad else
  let r2 := readMerkleCap8 r1.rest; if r2.ok == 0 then bad else
  { ok := 1, val := { stage1 := r0.val, stage2 := r1.val, quotient := r2.val }, rest := r2.rest }

@[circuit_noinline]
def readBatchOpening8 (s : Stream8) : Parse8BatchOpening :=
  let bad : Parse8BatchOpening :=
    { ok := 0, val := { openedValues := .nil, openingProof := .nil }, rest := .empty }
  let r0 := readU64VecVecVec8 s;   if r0.ok == 0 then bad else
  let r1 := readDigestVec8 r0.rest; if r1.ok == 0 then bad else
  { ok := 1, val := { openedValues := r0.val, openingProof := r1.val }, rest := r1.rest }

@[circuit_noinline]
def readBatchOpeningVecN8 (s : Stream8) : Nat → Parse8BatchOpenings
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readBatchOpening8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readBatchOpeningVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readBatchOpeningVec8 (s : Stream8) : Parse8BatchOpenings :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty }
  else readBatchOpeningVecN8 rn.rest rn.val

@[circuit_noinline]
def readCommitPhaseStep8 (s : Stream8) : Parse8CommitStep :=
  let bad : Parse8CommitStep :=
    { ok := 0, val := { logArity := 0, siblingValues := .nil, openingProof := .nil }, rest := .empty }
  let r0 := readU8_8 s;              if r0.ok == 0 then bad else
  let r1 := readExtVecVec8 r0.rest;  if r1.ok == 0 then bad else
  let r2 := readDigestVec8 r1.rest;  if r2.ok == 0 then bad else
  { ok := 1
    val := { logArity := r0.val, siblingValues := r1.val, openingProof := r2.val }
    rest := r2.rest }

@[circuit_noinline]
def readCommitPhaseStepVecN8 (s : Stream8) : Nat → Parse8CommitSteps
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readCommitPhaseStep8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readCommitPhaseStepVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readCommitPhaseStepVec8 (s : Stream8) : Parse8CommitSteps :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty }
  else readCommitPhaseStepVecN8 rn.rest rn.val

@[circuit_noinline]
def readFriProof8 (s : Stream8) : Parse8FriProof :=
  let bad : Parse8FriProof := { ok := 0, val := dummyFriProof, rest := .empty }
  let r0 := readMerkleCapVec8 s;          if r0.ok == 0 then bad else
  let r1 := readU64Vec8 r0.rest;          if r1.ok == 0 then bad else
  let r2 := readBatchOpeningVec8 r1.rest; if r2.ok == 0 then bad else
  let r3 := readCommitPhaseStepVec8 r2.rest; if r3.ok == 0 then bad else
  let r4 := readExtVec8 r3.rest;          if r4.ok == 0 then bad else
  let r5 := readU64LE8 r4.rest;           if r5.ok == 0 then bad else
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
def readPreprocessedOpt8 (s : Stream8) : Parse8PrepOpt :=
  let rt := readU8_8 s
  if rt.ok == 0 then { ok := 0, val := .noPreprocessed, rest := .empty }
  else if rt.val == 0 then { ok := 1, val := .noPreprocessed, rest := rt.rest }
  else if rt.val == 1 then
    let r := readOpenedRound8 rt.rest
    { ok := r.ok, val := .somePreprocessed r.val, rest := r.rest }
  else { ok := 0, val := .noPreprocessed, rest := .empty }

@[circuit_noinline]
def readShardProof8 (s : Stream8) : Parse8ShardProof :=
  let bad : Parse8ShardProof :=
    { ok := 0
      val :=
        { active := .nil, commitments := { stage1 := .nil, stage2 := .nil, quotient := .nil }
          intermediateAccs := .nil, logDegrees := .nil, openingProof := dummyFriProof
          quotientOpened := .nil, preprocessedOpened := .noPreprocessed
          stage1Opened := .nil, stage2Opened := .nil }
      rest := .empty }
  let ra := readU8Vec8 s;                 if ra.ok == 0 then bad else
  let r0 := readCommitments8 ra.rest;     if r0.ok == 0 then bad else
  let r1 := readExtVec8 r0.rest;          if r1.ok == 0 then bad else
  let r2 := readU8Vec8 r1.rest;           if r2.ok == 0 then bad else
  let r3 := readFriProof8 r2.rest;        if r3.ok == 0 then bad else
  let r4 := readOpenedRound8 r3.rest;     if r4.ok == 0 then bad else
  let r5 := readPreprocessedOpt8 r4.rest; if r5.ok == 0 then bad else
  let r6 := readOpenedRound8 r5.rest;     if r6.ok == 0 then bad else
  let r7 := readOpenedRound8 r6.rest;     if r7.ok == 0 then bad else
  { ok := 1
    val :=
      { active := ra.val, commitments := r0.val, intermediateAccs := r1.val
        logDegrees := r2.val, openingProof := r3.val, quotientOpened := r4.val
        preprocessedOpened := r5.val, stage1Opened := r6.val, stage2Opened := r7.val }
    rest := r7.rest }

@[circuit_noinline]
def readShardProofVecN8 (s : Stream8) : Nat → Parse8ShardProofs
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readShardProof8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readShardProofVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readShardProofVec8 (s : Stream8) : Parse8ShardProofs :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty }
  else readShardProofVecN8 rn.rest rn.val

@[circuit_noinline]
def readShardHeader8 (s : Stream8) : Parse8ShardHeader :=
  let bad : Parse8ShardHeader :=
    { ok := 0, val := { active := .nil, stage1 := .nil, logDegrees := .nil, claims := .nil }
      rest := .empty }
  let r0 := readU8Vec8 s;           if r0.ok == 0 then bad else
  let r1 := readMerkleCap8 r0.rest; if r1.ok == 0 then bad else
  let r2 := readU8Vec8 r1.rest;     if r2.ok == 0 then bad else
  let r3 := readU64VecVec8 r2.rest; if r3.ok == 0 then bad else
  if u64ListListAllLtP r3.val == 0 then bad else
  { ok := 1
    val := { active := r0.val, stage1 := r1.val, logDegrees := r2.val, claims := r3.val }
    rest := r3.rest }

@[circuit_noinline]
def readShardHeaderVecN8 (s : Stream8) : Nat → Parse8ShardHeaders
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readShardHeader8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readShardHeaderVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readShardHeaderVec8 (s : Stream8) : Parse8ShardHeaders :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty }
  else readShardHeaderVecN8 rn.rest rn.val

@[circuit_noinline]
def readBatchMessage8 (s : Stream8) : Parse8BatchMessage :=
  let bad : Parse8BatchMessage :=
    { ok := 0, val := { args := .nil, multiplicity := u64Zero }, rest := .empty }
  let r0 := readU64Vec8 s;      if r0.ok == 0 || u64ListAllLtP r0.val == 0 then bad else
  let r1 := readU64LE8 r0.rest; if r1.ok == 0 || glLtPBytes r1.val == 0 then bad else
  { ok := 1, val := { args := r0.val, multiplicity := r1.val }, rest := r1.rest }

@[circuit_noinline]
def readBatchMessageVecN8 (s : Stream8) : Nat → Parse8BatchMessages
  | 0 => { ok := 1, val := .nil, rest := s }
  | n + 1 =>
    let r := readBatchMessage8 s
    if r.ok == 0 then { ok := 0, val := .nil, rest := .empty }
    else
      let t := readBatchMessageVecN8 r.rest n
      { ok := t.ok, val := .cons r.val t.val, rest := t.rest }
termination_by structural n => n

@[circuit_inline]
def readBatchMessageVec8 (s : Stream8) : Parse8BatchMessages :=
  let rn := readCount8 s
  if rn.ok == 0 then { ok := 0, val := .nil, rest := .empty }
  else readBatchMessageVecN8 rn.rest rn.val

@[circuit_inline]
def readPinnedValues8 (pinning : Nat) (s : Stream8) : Parse8OpenedRound :=
  if pinning == 1 then readOpenedRound8 s else { ok := 1, val := .nil, rest := s }

@[circuit_noinline]
def readBatchProof8 (pinning : Nat) (b : Bytes8) : Parse8BatchProof :=
  let s := Stream8.ofBytes8 b
  let bad : Parse8BatchProof := { ok := 0, val := dummyBatchProof, rest := .empty }
  let r0 := readShardHeaderVec8 s;       if r0.ok == 0 then bad else
  let r1 := readBatchMessageVec8 r0.rest; if r1.ok == 0 then bad else
  let r2 := readShardProofVec8 r1.rest;  if r2.ok == 0 then bad else
  let r3 := readPinnedValues8 pinning r2.rest; if r3.ok == 0 then bad else
  match r3.rest.cur with
  | .nil =>
    { ok := 1
      val := { headers := r0.val, messages := r1.val, proofs := r2.val, pinned := r3.val }
      rest := .empty }
  | _ => bad

/-! ## Agreement with `StarkWireWords` -/

private def pRel {α : Type} (ok1 ok2 : Nat) (v1 v2 : α) (r1 : Stream8) (r2 : ByteList) : Prop :=
  ok1 = ok2 ∧ v1 = v2 ∧ r1.toByteList = r2

private theorem readU8_8_rel (s : Stream8) :
    pRel (readU8_8 s).ok (readU8' s.toByteList).ok
      (readU8_8 s).val (readU8' s.toByteList).val
      (readU8_8 s).rest (readU8' s.toByteList).rest := by
  rcases s with ⟨k, cur⟩
  cases cur with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons1 b r => exact ⟨rfl, rfl, by simp [readU8_8, readU8', Stream8.toByteList]; cases r <;> rfl⟩
  | cons8 b0 b1 b2 b3 b4 b5 b6 b7 r =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact ⟨rfl, rfl, rfl⟩
    | _ + 7 => exact ⟨rfl, rfl, by simp [readU8_8, readU8', Stream8.toByteList]; cases r <;> rfl⟩

private theorem readU8_8_eq (s : Stream8) :
    (readU8_8 s).ok = (readU8' s.toByteList).ok ∧
    (readU8_8 s).val = (readU8' s.toByteList).val ∧
    (readU8_8 s).rest.toByteList = (readU8' s.toByteList).rest := readU8_8_rel s

private theorem readU8_8_ok_of_cons {s : Stream8} {b : Nat} {t : ByteList}
    (h : s.toByteList = .cons b t) :
    (readU8_8 s).ok = 1 ∧ (readU8_8 s).val = b ∧ (readU8_8 s).rest.toByteList = t := by
  have hr := readU8_8_eq s; rw [h] at hr; exact hr

private theorem readU8_8_fail_of_nil {s : Stream8} (h : s.toByteList = .nil) :
    (readU8_8 s).ok = 0 := by
  have hr := (readU8_8_eq s).1; rw [h] at hr; exact hr

private theorem readU64LE8Slow_eq (s : Stream8) :
    let r := readU64LE8Slow s; let q := readU64LE' s.toByteList
    r.ok = q.ok ∧ r.val = q.val ∧ r.rest.toByteList = q.rest := by
  cases h0 : s.toByteList with
  | nil => simp [readU64LE8Slow, readU64LE', readU8_8_fail_of_nil h0]
  | cons b0 t0 =>
    obtain ⟨ok0, v0, s0⟩ := readU8_8_ok_of_cons h0
    cases h1 : t0 with
    | nil => simp [readU64LE8Slow, readU64LE', ok0, readU8_8_fail_of_nil (s0.trans h1)]
    | cons b1 t1 =>
      obtain ⟨ok1, v1, s1⟩ := readU8_8_ok_of_cons (s0.trans h1)
      cases h2 : t1 with
      | nil => simp [readU64LE8Slow, readU64LE', ok0, ok1, readU8_8_fail_of_nil (s1.trans h2)]
      | cons b2 t2 =>
        obtain ⟨ok2, v2, s2⟩ := readU8_8_ok_of_cons (s1.trans h2)
        cases h3 : t2 with
        | nil => simp [readU64LE8Slow, readU64LE', ok0, ok1, ok2, readU8_8_fail_of_nil (s2.trans h3)]
        | cons b3 t3 =>
          obtain ⟨ok3, v3, s3⟩ := readU8_8_ok_of_cons (s2.trans h3)
          cases h4 : t3 with
          | nil => simp [readU64LE8Slow, readU64LE', ok0, ok1, ok2, ok3, readU8_8_fail_of_nil (s3.trans h4)]
          | cons b4 t4 =>
            obtain ⟨ok4, v4, s4⟩ := readU8_8_ok_of_cons (s3.trans h4)
            cases h5 : t4 with
            | nil => simp [readU64LE8Slow, readU64LE', ok0, ok1, ok2, ok3, ok4, readU8_8_fail_of_nil (s4.trans h5)]
            | cons b5 t5 =>
              obtain ⟨ok5, v5, s5⟩ := readU8_8_ok_of_cons (s4.trans h5)
              cases h6 : t5 with
              | nil => simp [readU64LE8Slow, readU64LE', ok0, ok1, ok2, ok3, ok4, ok5, readU8_8_fail_of_nil (s5.trans h6)]
              | cons b6 t6 =>
                obtain ⟨ok6, v6, s6⟩ := readU8_8_ok_of_cons (s5.trans h6)
                cases h7 : t6 with
                | nil => simp [readU64LE8Slow, readU64LE', ok0, ok1, ok2, ok3, ok4, ok5, ok6, readU8_8_fail_of_nil (s6.trans h7)]
                | cons b7 t7 =>
                  obtain ⟨ok7, v7, s7⟩ := readU8_8_ok_of_cons (s6.trans h7)
                  simp [readU64LE8Slow, readU64LE', ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7,
                        v0, v1, v2, v3, v4, v5, v6, v7, s7]

private theorem readU64LE8_eq (s : Stream8) :
    (readU64LE8 s).ok = (readU64LE' s.toByteList).ok ∧
    (readU64LE8 s).val = (readU64LE' s.toByteList).val ∧
    (readU64LE8 s).rest.toByteList = (readU64LE' s.toByteList).rest := by
  rcases s with ⟨k, cur⟩
  cases cur with
  | nil | cons1 _ _ => exact readU64LE8Slow_eq _
  | cons8 b0 b1 b2 b3 b4 b5 b6 b7 r =>
    cases k with
    | zero => exact ⟨rfl, rfl, Stream8.toByteList_ofBytes8 r⟩
    | succ k' =>
      cases r with
      | nil | cons1 _ _ => exact readU64LE8Slow_eq _
      | cons8 c0 c1 c2 c3 c4 c5 c6 c7 r2 =>
        match k' with
        | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 =>
          exact ⟨rfl, rfl, rfl⟩

private theorem readCount8_eq (s : Stream8) :
    (readCount8 s).ok = (readCount' s.toByteList).ok ∧
    (readCount8 s).val = (readCount' s.toByteList).val ∧
    (readCount8 s).rest.toByteList = (readCount' s.toByteList).rest := by
  obtain ⟨h1, h2, h3⟩ := readU64LE8_eq s
  simp only [readCount8, readCount', h1, h2]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> simp only [h3, Stream8.toByteList_empty, and_self]

private theorem readGlCanonical8_eq (s : Stream8) :
    (readGlCanonical8 s).ok = (readGlCanonical' s.toByteList).ok ∧
    (readGlCanonical8 s).val = (readGlCanonical' s.toByteList).val ∧
    (readGlCanonical8 s).rest.toByteList = (readGlCanonical' s.toByteList).rest := by
  obtain ⟨h1, h2, h3⟩ := readU64LE8_eq s
  simp only [readGlCanonical8, readGlCanonical', h1, h2]
  split <;> simp only [h3, Stream8.toByteList_empty, and_self]

private theorem readExtGl8_eq (s : Stream8) :
    (readExtGl8 s).ok = (readExtGl' s.toByteList).ok ∧
    (readExtGl8 s).val = (readExtGl' s.toByteList).val ∧
    (readExtGl8 s).rest.toByteList = (readExtGl' s.toByteList).rest := by
  obtain ⟨a0, b0, c0⟩ := readGlCanonical8_eq s
  obtain ⟨a1, b1, c1⟩ := readGlCanonical8_eq (readGlCanonical8 s).rest
  rw [c0] at a1 b1 c1
  obtain ⟨a2, b2, c2⟩ := readGlCanonical8_eq (readGlCanonical8 (readGlCanonical8 s).rest).rest
  rw [c1] at a2 b2 c2
  simp only [readExtGl8, readExtGl', a0, b0, a1, b1, a2, b2]
  split <;> simp only [c2, Stream8.toByteList_empty, and_self]

private theorem readDigest8_eq (s : Stream8) :
    (readDigest8 s).ok = (readDigest' s.toByteList).ok ∧
    (readDigest8 s).val = (readDigest' s.toByteList).val ∧
    (readDigest8 s).rest.toByteList = (readDigest' s.toByteList).rest := by
  obtain ⟨a0, b0, c0⟩ := readU64LE8_eq s
  obtain ⟨a1, b1, c1⟩ := readU64LE8_eq (readU64LE8 s).rest
  obtain ⟨a2, b2, c2⟩ := readU64LE8_eq (readU64LE8 (readU64LE8 s).rest).rest
  obtain ⟨a3, b3, c3⟩ := readU64LE8_eq (readU64LE8 (readU64LE8 (readU64LE8 s).rest).rest).rest
  simp only [readDigest8, readDigest', a0, b0, a1, b1, a2, b2, a3, b3, c0, c1, c2, c3, and_self]

local macro "prove_vecN8 " f8:ident fp:ident e8:ident eqE:ident : tactic =>
  `(tactic| (
    intro s n
    induction n generalizing s with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := $eqE s
      simp only [$f8:ident, $fp:ident, h1]
      split
      · exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨t1, t2, t3⟩ := ih ($e8 s).rest
        rw [h3] at t1 t2 t3
        exact ⟨t1, by rw [h2, t2], t3⟩))

local macro "prove_vec8 " f8:ident fp:ident eqN:ident : tactic =>
  `(tactic| (
    intro s
    obtain ⟨h1, h2, h3⟩ := readCount8_eq s
    simp only [$f8:ident, $fp:ident, h1, h2]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · have ht := $eqN (readCount8 s).rest (readCount' s.toByteList).val
      rw [h3] at ht; exact ht))

private theorem readU8VecN8_eq : ∀ s n,
    (readU8VecN8 s n).ok = (readU8VecN' s.toByteList n).ok ∧
    (readU8VecN8 s n).val = (readU8VecN' s.toByteList n).val ∧
    (readU8VecN8 s n).rest.toByteList = (readU8VecN' s.toByteList n).rest := by
  prove_vecN8 readU8VecN8 readU8VecN' readU8_8 readU8_8_eq

private theorem readU8Vec8_eq : ∀ s,
    (readU8Vec8 s).ok = (readU8Vec' s.toByteList).ok ∧
    (readU8Vec8 s).val = (readU8Vec' s.toByteList).val ∧
    (readU8Vec8 s).rest.toByteList = (readU8Vec' s.toByteList).rest := by
  prove_vec8 readU8Vec8 readU8Vec' readU8VecN8_eq

private theorem readU64VecN8Step_eq : ∀ s n,
    (readU64VecN8Step s n).ok = (readU64VecN' s.toByteList n).ok ∧
    (readU64VecN8Step s n).val = (readU64VecN' s.toByteList n).val ∧
    (readU64VecN8Step s n).rest.toByteList = (readU64VecN' s.toByteList n).rest := by
  intro s n
  induction n generalizing s with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := readU64LE8_eq s
    cases hb : s.toByteList with
    | nil => simp [readU64VecN8Step, readU64VecN', readU64LE', hb] at h1 ⊢; simp [h1]
    | cons b0 t0 =>
    cases t0 with
    | nil => simp [readU64VecN8Step, readU64VecN', readU64LE', hb] at h1 ⊢; simp [h1]
    | cons b1 t1 =>
    cases t1 with
    | nil => simp [readU64VecN8Step, readU64VecN', readU64LE', hb] at h1 ⊢; simp [h1]
    | cons b2 t2 =>
    cases t2 with
    | nil => simp [readU64VecN8Step, readU64VecN', readU64LE', hb] at h1 ⊢; simp [h1]
    | cons b3 t3 =>
    cases t3 with
    | nil => simp [readU64VecN8Step, readU64VecN', readU64LE', hb] at h1 ⊢; simp [h1]
    | cons b4 t4 =>
    cases t4 with
    | nil => simp [readU64VecN8Step, readU64VecN', readU64LE', hb] at h1 ⊢; simp [h1]
    | cons b5 t5 =>
    cases t5 with
    | nil => simp [readU64VecN8Step, readU64VecN', readU64LE', hb] at h1 ⊢; simp [h1]
    | cons b6 t6 =>
    cases t6 with
    | nil => simp [readU64VecN8Step, readU64VecN', readU64LE', hb] at h1 ⊢; simp [h1]
    | cons b7 t7 =>
      simp only [readU64LE', hb] at h1 h2 h3
      obtain ⟨r1, r2, r3⟩ := ih (readU64LE8 s).rest
      rw [h3] at r1 r2 r3
      simp only [readU64VecN8Step, readU64VecN', h1, h2, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte,
        r1, r2, r3, and_self]

private theorem readU64VecN8Aligned4_eq (n : Nat) : ∀ b,
    readU64VecN8Aligned4 b n = readU64VecN8Step { k := 0, cur := b } n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | m + 4 =>
      match b with
      | .cons8 a0 a1 a2 a3 a4 a5 a6 a7 (.cons8 b0 b1 b2 b3 b4 b5 b6 b7
          (.cons8 c0 c1 c2 c3 c4 c5 c6 c7 (.cons8 d0 d1 d2 d3 d4 d5 d6 d7 rest))) =>
        simp only [readU64VecN8Aligned4, readU64VecN8Step, readU64LE8, beq_iff_eq,
          Nat.one_ne_zero, ↓reduceIte, ih m (by omega) rest]
      | .nil | .cons1 _ _ | .cons8 _ _ _ _ _ _ _ _ .nil | .cons8 _ _ _ _ _ _ _ _ (.cons1 _ _)
      | .cons8 _ _ _ _ _ _ _ _ (.cons8 _ _ _ _ _ _ _ _ .nil)
      | .cons8 _ _ _ _ _ _ _ _ (.cons8 _ _ _ _ _ _ _ _ (.cons1 _ _))
      | .cons8 _ _ _ _ _ _ _ _ (.cons8 _ _ _ _ _ _ _ _ (.cons8 _ _ _ _ _ _ _ _ .nil))
      | .cons8 _ _ _ _ _ _ _ _ (.cons8 _ _ _ _ _ _ _ _ (.cons8 _ _ _ _ _ _ _ _ (.cons1 _ _))) =>
        rfl

private theorem stream8_toByteList_k7 (k : Nat) (hk : k ≥ 7) (cur : Bytes8) :
    Stream8.toByteList { k := k, cur := cur } = Stream8.toByteList { k := 7, cur := cur } := by
  cases cur with
  | nil | cons1 _ _ => rfl
  | cons8 _ _ _ _ _ _ _ _ _ =>
    match k, hk with
    | _ + 7, _ => rfl

private theorem readU64VecN8Step_cons8 (k : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (r2 : Bytes8) (n : Nat) (u : U64Bytes) (k' : Nat)
    (hu : readU64LE8 { k := k, cur := .cons8 a0 a1 a2 a3 a4 a5 a6 a7 (.cons8 b0 b1 b2 b3 b4 b5 b6 b7 r2) } =
      { ok := 1, val := u, rest := { k := k', cur := .cons8 b0 b1 b2 b3 b4 b5 b6 b7 r2 } }) :
    readU64VecN8Step { k := k, cur := .cons8 a0 a1 a2 a3 a4 a5 a6 a7 (.cons8 b0 b1 b2 b3 b4 b5 b6 b7 r2) } (n + 1) =
      let t := readU64VecN8Step { k := k', cur := .cons8 b0 b1 b2 b3 b4 b5 b6 b7 r2 } n
      { ok := t.ok, val := .cons u t.val, rest := t.rest } := by
  simp only [readU64VecN8Step, hu, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]

local macro "proveReadU64VecN8K " thm:ident fn:ident kVal:num pick:ident : command =>
  `(private theorem $thm (n : Nat) : ∀ cur,
      $fn cur n = readU64VecN8Step { k := $kVal, cur := cur } n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro cur
      cases n with | zero => rfl | succ n1 =>
      cases n1 with | zero => rfl | succ n2 =>
      cases n2 with | zero => rfl | succ n3 =>
      cases n3 with | zero => rfl | succ m =>
      cases cur with | nil => rfl | cons1 _ _ => rfl | cons8 a0 a1 a2 a3 a4 a5 a6 a7 r1 =>
      cases r1 with | nil => rfl | cons1 _ _ => rfl | cons8 b0 b1 b2 b3 b4 b5 b6 b7 r2 =>
      cases r2 with | nil => rfl | cons1 _ _ => rfl | cons8 c0 c1 c2 c3 c4 c5 c6 c7 r3 =>
      cases r3 with | nil => rfl | cons1 _ _ => rfl | cons8 d0 d1 d2 d3 d4 d5 d6 d7 r4 =>
      cases r4 with | nil => rfl | cons1 _ _ => rfl | cons8 e0 e1 e2 e3 e4 e5 e6 _ _ =>
      rw [readU64VecN8Step_cons8 (u := $pick a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6) (k' := $kVal) (hu := rfl),
          readU64VecN8Step_cons8 (u := $pick b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6) (k' := $kVal) (hu := rfl),
          readU64VecN8Step_cons8 (u := $pick c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6) (k' := $kVal) (hu := rfl),
          readU64VecN8Step_cons8 (u := $pick d0 d1 d2 d3 d4 d5 d6 d7 e0 e1 e2 e3 e4 e5 e6) (k' := $kVal) (hu := rfl)]
      rw [$fn:ident]
      dsimp only
      rw [ih m (by omega)])

proveReadU64VecN8K readU64VecN8K1_eq readU64VecN8K1 1 pickU64K1
proveReadU64VecN8K readU64VecN8K2_eq readU64VecN8K2 2 pickU64K2
proveReadU64VecN8K readU64VecN8K3_eq readU64VecN8K3 3 pickU64K3
proveReadU64VecN8K readU64VecN8K4_eq readU64VecN8K4 4 pickU64K4
proveReadU64VecN8K readU64VecN8K5_eq readU64VecN8K5 5 pickU64K5
proveReadU64VecN8K readU64VecN8K6_eq readU64VecN8K6 6 pickU64K6
proveReadU64VecN8K readU64VecN8K7_eq readU64VecN8K7 7 pickU64K7

private theorem readU64VecN8_eq : ∀ s n,
    (readU64VecN8 s n).ok = (readU64VecN' s.toByteList n).ok ∧
    (readU64VecN8 s n).val = (readU64VecN' s.toByteList n).val ∧
    (readU64VecN8 s n).rest.toByteList = (readU64VecN' s.toByteList n).rest := by
  intro ⟨k, cur⟩ n
  match k with
  | 0 => simp only [readU64VecN8, readU64VecN8Aligned4_eq]; exact readU64VecN8Step_eq _ n
  | 1 => simp only [readU64VecN8, readU64VecN8K1_eq]; exact readU64VecN8Step_eq _ n
  | 2 => simp only [readU64VecN8, readU64VecN8K2_eq]; exact readU64VecN8Step_eq _ n
  | 3 => simp only [readU64VecN8, readU64VecN8K3_eq]; exact readU64VecN8Step_eq _ n
  | 4 => simp only [readU64VecN8, readU64VecN8K4_eq]; exact readU64VecN8Step_eq _ n
  | 5 => simp only [readU64VecN8, readU64VecN8K5_eq]; exact readU64VecN8Step_eq _ n
  | 6 => simp only [readU64VecN8, readU64VecN8K6_eq]; exact readU64VecN8Step_eq _ n
  | k' + 7 =>
    simp only [readU64VecN8, readU64VecN8K7_eq, stream8_toByteList_k7 (k' + 7) (by omega) cur]
    exact readU64VecN8Step_eq { k := 7, cur := cur } n

private theorem readU64Vec8_eq : ∀ s,
    (readU64Vec8 s).ok = (readU64Vec' s.toByteList).ok ∧
    (readU64Vec8 s).val = (readU64Vec' s.toByteList).val ∧
    (readU64Vec8 s).rest.toByteList = (readU64Vec' s.toByteList).rest := by
  prove_vec8 readU64Vec8 readU64Vec' readU64VecN8_eq

private theorem readU64VecVecN8_eq : ∀ s n,
    (readU64VecVecN8 s n).ok = (readU64VecVecN' s.toByteList n).ok ∧
    (readU64VecVecN8 s n).val = (readU64VecVecN' s.toByteList n).val ∧
    (readU64VecVecN8 s n).rest.toByteList = (readU64VecVecN' s.toByteList n).rest := by
  prove_vecN8 readU64VecVecN8 readU64VecVecN' readU64Vec8 readU64Vec8_eq

private theorem readU64VecVec8_eq : ∀ s,
    (readU64VecVec8 s).ok = (readU64VecVec' s.toByteList).ok ∧
    (readU64VecVec8 s).val = (readU64VecVec' s.toByteList).val ∧
    (readU64VecVec8 s).rest.toByteList = (readU64VecVec' s.toByteList).rest := by
  prove_vec8 readU64VecVec8 readU64VecVec' readU64VecVecN8_eq

private theorem readU64VecVecVecN8_eq : ∀ s n,
    (readU64VecVecVecN8 s n).ok = (readU64VecVecVecN' s.toByteList n).ok ∧
    (readU64VecVecVecN8 s n).val = (readU64VecVecVecN' s.toByteList n).val ∧
    (readU64VecVecVecN8 s n).rest.toByteList = (readU64VecVecVecN' s.toByteList n).rest := by
  prove_vecN8 readU64VecVecVecN8 readU64VecVecVecN' readU64VecVec8 readU64VecVec8_eq

private theorem readU64VecVecVec8_eq : ∀ s,
    (readU64VecVecVec8 s).ok = (readU64VecVecVec' s.toByteList).ok ∧
    (readU64VecVecVec8 s).val = (readU64VecVecVec' s.toByteList).val ∧
    (readU64VecVecVec8 s).rest.toByteList = (readU64VecVecVec' s.toByteList).rest := by
  prove_vec8 readU64VecVecVec8 readU64VecVecVec' readU64VecVecVecN8_eq

private theorem readExtVecN8_eq : ∀ s n,
    (readExtVecN8 s n).ok = (readExtVecN' s.toByteList n).ok ∧
    (readExtVecN8 s n).val = (readExtVecN' s.toByteList n).val ∧
    (readExtVecN8 s n).rest.toByteList = (readExtVecN' s.toByteList n).rest := by
  prove_vecN8 readExtVecN8 readExtVecN' readExtGl8 readExtGl8_eq

private theorem readExtVec8_eq : ∀ s,
    (readExtVec8 s).ok = (readExtVec' s.toByteList).ok ∧
    (readExtVec8 s).val = (readExtVec' s.toByteList).val ∧
    (readExtVec8 s).rest.toByteList = (readExtVec' s.toByteList).rest := by
  prove_vec8 readExtVec8 readExtVec' readExtVecN8_eq

private theorem readExtVecVecN8_eq : ∀ s n,
    (readExtVecVecN8 s n).ok = (readExtVecVecN' s.toByteList n).ok ∧
    (readExtVecVecN8 s n).val = (readExtVecVecN' s.toByteList n).val ∧
    (readExtVecVecN8 s n).rest.toByteList = (readExtVecVecN' s.toByteList n).rest := by
  prove_vecN8 readExtVecVecN8 readExtVecVecN' readExtVec8 readExtVec8_eq

private theorem readExtVecVec8_eq : ∀ s,
    (readExtVecVec8 s).ok = (readExtVecVec' s.toByteList).ok ∧
    (readExtVecVec8 s).val = (readExtVecVec' s.toByteList).val ∧
    (readExtVecVec8 s).rest.toByteList = (readExtVecVec' s.toByteList).rest := by
  prove_vec8 readExtVecVec8 readExtVecVec' readExtVecVecN8_eq

private theorem readOpenedRoundN8_eq : ∀ s n,
    (readOpenedRoundN8 s n).ok = (readOpenedRoundN' s.toByteList n).ok ∧
    (readOpenedRoundN8 s n).val = (readOpenedRoundN' s.toByteList n).val ∧
    (readOpenedRoundN8 s n).rest.toByteList = (readOpenedRoundN' s.toByteList n).rest := by
  prove_vecN8 readOpenedRoundN8 readOpenedRoundN' readExtVecVec8 readExtVecVec8_eq

private theorem readOpenedRound8_eq : ∀ s,
    (readOpenedRound8 s).ok = (readOpenedRound' s.toByteList).ok ∧
    (readOpenedRound8 s).val = (readOpenedRound' s.toByteList).val ∧
    (readOpenedRound8 s).rest.toByteList = (readOpenedRound' s.toByteList).rest := by
  prove_vec8 readOpenedRound8 readOpenedRound' readOpenedRoundN8_eq

private theorem readDigestVecN8_eq : ∀ s n,
    (readDigestVecN8 s n).ok = (readDigestVecN' s.toByteList n).ok ∧
    (readDigestVecN8 s n).val = (readDigestVecN' s.toByteList n).val ∧
    (readDigestVecN8 s n).rest.toByteList = (readDigestVecN' s.toByteList n).rest := by
  prove_vecN8 readDigestVecN8 readDigestVecN' readDigest8 readDigest8_eq

private theorem readDigestVec8_eq : ∀ s,
    (readDigestVec8 s).ok = (readDigestVec' s.toByteList).ok ∧
    (readDigestVec8 s).val = (readDigestVec' s.toByteList).val ∧
    (readDigestVec8 s).rest.toByteList = (readDigestVec' s.toByteList).rest := by
  prove_vec8 readDigestVec8 readDigestVec' readDigestVecN8_eq

private theorem readMerkleCap8_eq (s : Stream8) :
    (readMerkleCap8 s).ok = (readMerkleCap' s.toByteList).ok ∧
    (readMerkleCap8 s).val = (readMerkleCap' s.toByteList).val ∧
    (readMerkleCap8 s).rest.toByteList = (readMerkleCap' s.toByteList).rest := by
  obtain ⟨h1, h2, h3⟩ := readCount8_eq s
  simp only [readMerkleCap8, readMerkleCap', h1, h2]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨d1, d2, d3⟩ := readDigest8_eq (readCount8 s).rest
    rw [h3] at d1 d2 d3
    simp only [d1, d2]; split <;> simp [d3]

private theorem readMerkleCapVecN8_eq : ∀ s n,
    (readMerkleCapVecN8 s n).ok = (readMerkleCapVecN' s.toByteList n).ok ∧
    (readMerkleCapVecN8 s n).val = (readMerkleCapVecN' s.toByteList n).val ∧
    (readMerkleCapVecN8 s n).rest.toByteList = (readMerkleCapVecN' s.toByteList n).rest := by
  prove_vecN8 readMerkleCapVecN8 readMerkleCapVecN' readMerkleCap8 readMerkleCap8_eq

private theorem readMerkleCapVec8_eq : ∀ s,
    (readMerkleCapVec8 s).ok = (readMerkleCapVec' s.toByteList).ok ∧
    (readMerkleCapVec8 s).val = (readMerkleCapVec' s.toByteList).val ∧
    (readMerkleCapVec8 s).rest.toByteList = (readMerkleCapVec' s.toByteList).rest := by
  prove_vec8 readMerkleCapVec8 readMerkleCapVec' readMerkleCapVecN8_eq

private theorem readCommitments8_eq (s : Stream8) :
    (readCommitments8 s).ok = (readCommitments' s.toByteList).ok ∧
    (readCommitments8 s).val = (readCommitments' s.toByteList).val ∧
    (readCommitments8 s).rest.toByteList = (readCommitments' s.toByteList).rest := by
  obtain ⟨a0, b0, c0⟩ := readMerkleCap8_eq s
  simp only [readCommitments8, readCommitments', a0, b0]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a1, b1, c1⟩ := readMerkleCap8_eq (readMerkleCap8 s).rest
    rw [c0] at a1 b1 c1; simp only [a1, b1]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨a2, b2, c2⟩ := readMerkleCap8_eq (readMerkleCap8 (readMerkleCap8 s).rest).rest
      rw [c1] at a2 b2 c2; simp only [a2, b2]
      split <;> simp [c2]

private theorem readBatchOpening8_eq (s : Stream8) :
    (readBatchOpening8 s).ok = (readBatchOpening' s.toByteList).ok ∧
    (readBatchOpening8 s).val = (readBatchOpening' s.toByteList).val ∧
    (readBatchOpening8 s).rest.toByteList = (readBatchOpening' s.toByteList).rest := by
  obtain ⟨a0, b0, c0⟩ := readU64VecVecVec8_eq s
  simp only [readBatchOpening8, readBatchOpening', a0, b0]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a1, b1, c1⟩ := readDigestVec8_eq (readU64VecVecVec8 s).rest
    rw [c0] at a1 b1 c1; simp only [a1, b1]
    split <;> simp [c1]

private theorem readBatchOpeningVecN8_eq : ∀ s n,
    (readBatchOpeningVecN8 s n).ok = (readBatchOpeningVecN' s.toByteList n).ok ∧
    (readBatchOpeningVecN8 s n).val = (readBatchOpeningVecN' s.toByteList n).val ∧
    (readBatchOpeningVecN8 s n).rest.toByteList = (readBatchOpeningVecN' s.toByteList n).rest := by
  prove_vecN8 readBatchOpeningVecN8 readBatchOpeningVecN' readBatchOpening8 readBatchOpening8_eq

private theorem readBatchOpeningVec8_eq : ∀ s,
    (readBatchOpeningVec8 s).ok = (readBatchOpeningVec' s.toByteList).ok ∧
    (readBatchOpeningVec8 s).val = (readBatchOpeningVec' s.toByteList).val ∧
    (readBatchOpeningVec8 s).rest.toByteList = (readBatchOpeningVec' s.toByteList).rest := by
  prove_vec8 readBatchOpeningVec8 readBatchOpeningVec' readBatchOpeningVecN8_eq

private theorem readCommitPhaseStep8_eq (s : Stream8) :
    (readCommitPhaseStep8 s).ok = (readCommitPhaseStep' s.toByteList).ok ∧
    (readCommitPhaseStep8 s).val = (readCommitPhaseStep' s.toByteList).val ∧
    (readCommitPhaseStep8 s).rest.toByteList = (readCommitPhaseStep' s.toByteList).rest := by
  obtain ⟨a0, b0, c0⟩ := readU8_8_eq s
  simp only [readCommitPhaseStep8, readCommitPhaseStep', a0, b0]
  split
  · exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨a1, b1, c1⟩ := readExtVecVec8_eq (readU8_8 s).rest
    rw [c0] at a1 b1 c1; simp only [a1, b1]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨a2, b2, c2⟩ := readDigestVec8_eq (readExtVecVec8 (readU8_8 s).rest).rest
      rw [c1] at a2 b2 c2; simp only [a2, b2]
      split <;> simp [c2]

private theorem readCommitPhaseStepVecN8_eq : ∀ s n,
    (readCommitPhaseStepVecN8 s n).ok = (readCommitPhaseStepVecN' s.toByteList n).ok ∧
    (readCommitPhaseStepVecN8 s n).val = (readCommitPhaseStepVecN' s.toByteList n).val ∧
    (readCommitPhaseStepVecN8 s n).rest.toByteList = (readCommitPhaseStepVecN' s.toByteList n).rest := by
  prove_vecN8 readCommitPhaseStepVecN8 readCommitPhaseStepVecN' readCommitPhaseStep8 readCommitPhaseStep8_eq

private theorem readCommitPhaseStepVec8_eq : ∀ s,
    (readCommitPhaseStepVec8 s).ok = (readCommitPhaseStepVec' s.toByteList).ok ∧
    (readCommitPhaseStepVec8 s).val = (readCommitPhaseStepVec' s.toByteList).val ∧
    (readCommitPhaseStepVec8 s).rest.toByteList = (readCommitPhaseStepVec' s.toByteList).rest := by
  prove_vec8 readCommitPhaseStepVec8 readCommitPhaseStepVec' readCommitPhaseStepVecN8_eq

private theorem readFriProof8_eq (s : Stream8) :
    (readFriProof8 s).ok = (readFriProof' s.toByteList).ok ∧
    (readFriProof8 s).val = (readFriProof' s.toByteList).val ∧
    (readFriProof8 s).rest.toByteList = (readFriProof' s.toByteList).rest := by
  simp only [readFriProof8, readFriProof']
  obtain ⟨a0, b0, c0⟩ := readMerkleCapVec8_eq s; simp only [a0, b0]; split; · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a1, b1, c1⟩ := readU64Vec8_eq (readMerkleCapVec8 s).rest; rw [c0] at a1 b1 c1; simp only [a1, b1]; split; · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a2, b2, c2⟩ := readBatchOpeningVec8_eq _; rw [c1] at a2 b2 c2; simp only [a2, b2]; split; · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a3, b3, c3⟩ := readCommitPhaseStepVec8_eq _; rw [c2] at a3 b3 c3; simp only [a3, b3]; split; · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a4, b4, c4⟩ := readExtVec8_eq _; rw [c3] at a4 b4 c4; simp only [a4, b4]; split; · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a5, b5, c5⟩ := readU64LE8_eq _; rw [c4] at a5 b5 c5; simp only [a5, b5]; split <;> simp [c5]

private theorem readPreprocessedOpt8_eq (s : Stream8) :
    (readPreprocessedOpt8 s).ok = (readPreprocessedOpt' s.toByteList).ok ∧
    (readPreprocessedOpt8 s).val = (readPreprocessedOpt' s.toByteList).val ∧
    (readPreprocessedOpt8 s).rest.toByteList = (readPreprocessedOpt' s.toByteList).rest := by
  obtain ⟨a0, b0, c0⟩ := readU8_8_eq s
  simp only [readPreprocessedOpt8, readPreprocessedOpt', a0, b0]
  split; · exact ⟨rfl, rfl, rfl⟩
  split; · exact ⟨rfl, rfl, c0⟩
  split
  · obtain ⟨a1, b1, c1⟩ := readOpenedRound8_eq (readU8_8 s).rest
    rw [c0] at a1 b1 c1; exact ⟨a1, by rw [b1], c1⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem readShardProof8_eq (s : Stream8) :
    (readShardProof8 s).ok = (readShardProof' s.toByteList).ok ∧
    (readShardProof8 s).val = (readShardProof' s.toByteList).val ∧
    (readShardProof8 s).rest.toByteList = (readShardProof' s.toByteList).rest := by
  unfold readShardProof8 readShardProof'
  dsimp only
  obtain ⟨aa, ba, ca⟩ := readU8Vec8_eq s
  cases ha : ((readU8Vec' s.toByteList).ok == 0) <;> simp only [aa, ha, ↓reduceIte, Bool.false_eq_true]
  · obtain ⟨a0, b0, c0⟩ := readCommitments8_eq (readU8Vec8 s).rest
    rw [ca] at a0 b0 c0
    cases h0 : ((readCommitments' _).ok == 0) <;> simp only [a0, h0, ↓reduceIte, Bool.false_eq_true]
    · obtain ⟨a1, b1, c1⟩ := readExtVec8_eq _
      rw [c0] at a1 b1 c1
      cases h1 : ((readExtVec' _).ok == 0) <;> simp only [a1, h1, ↓reduceIte, Bool.false_eq_true]
      · obtain ⟨a2, b2, c2⟩ := readU8Vec8_eq _
        rw [c1] at a2 b2 c2
        cases h2 : ((readU8Vec' _).ok == 0) <;> simp only [a2, h2, ↓reduceIte, Bool.false_eq_true]
        · obtain ⟨a3, b3, c3⟩ := readFriProof8_eq _
          rw [c2] at a3 b3 c3
          cases h3 : ((readFriProof' _).ok == 0) <;> simp only [a3, h3, ↓reduceIte, Bool.false_eq_true]
          · obtain ⟨a4, b4, c4⟩ := readOpenedRound8_eq _
            rw [c3] at a4 b4 c4
            cases h4 : ((readOpenedRound' _).ok == 0) <;> simp only [a4, h4, ↓reduceIte, Bool.false_eq_true]
            · obtain ⟨a5, b5, c5⟩ := readPreprocessedOpt8_eq _
              rw [c4] at a5 b5 c5
              cases h5 : ((readPreprocessedOpt' _).ok == 0) <;> simp only [a5, h5, ↓reduceIte, Bool.false_eq_true]
              · obtain ⟨a6, b6, c6⟩ := readOpenedRound8_eq _
                rw [c5] at a6 b6 c6
                cases h6 : ((readOpenedRound' _).ok == 0) <;> simp only [a6, h6, ↓reduceIte, Bool.false_eq_true]
                · obtain ⟨a7, b7, c7⟩ := readOpenedRound8_eq _
                  rw [c6] at a7 b7 c7
                  cases h7 : ((readOpenedRound' _).ok == 0) <;> simp only [a7, h7, ↓reduceIte, Bool.false_eq_true]
                  · exact ⟨trivial, by rw [ba, b0, b1, b2, b3, b4, b5, b6, b7], c7⟩
                  · exact ⟨trivial, trivial, rfl⟩
                · exact ⟨trivial, trivial, rfl⟩
              · exact ⟨trivial, trivial, rfl⟩
            · exact ⟨trivial, trivial, rfl⟩
          · exact ⟨trivial, trivial, rfl⟩
        · exact ⟨trivial, trivial, rfl⟩
      · exact ⟨trivial, trivial, rfl⟩
    · exact ⟨trivial, trivial, rfl⟩
  · exact ⟨trivial, trivial, rfl⟩

private theorem readShardProofVecN8_eq : ∀ s n,
    (readShardProofVecN8 s n).ok = (readShardProofVecN' s.toByteList n).ok ∧
    (readShardProofVecN8 s n).val = (readShardProofVecN' s.toByteList n).val ∧
    (readShardProofVecN8 s n).rest.toByteList = (readShardProofVecN' s.toByteList n).rest := by
  prove_vecN8 readShardProofVecN8 readShardProofVecN' readShardProof8 readShardProof8_eq

private theorem readShardProofVec8_eq : ∀ s,
    (readShardProofVec8 s).ok = (readShardProofVec' s.toByteList).ok ∧
    (readShardProofVec8 s).val = (readShardProofVec' s.toByteList).val ∧
    (readShardProofVec8 s).rest.toByteList = (readShardProofVec' s.toByteList).rest := by
  prove_vec8 readShardProofVec8 readShardProofVec' readShardProofVecN8_eq

private theorem readShardHeader8_eq (s : Stream8) :
    (readShardHeader8 s).ok = (readShardHeader' s.toByteList).ok ∧
    (readShardHeader8 s).val = (readShardHeader' s.toByteList).val ∧
    (readShardHeader8 s).rest.toByteList = (readShardHeader' s.toByteList).rest := by
  simp only [readShardHeader8, readShardHeader']
  obtain ⟨a0, b0, c0⟩ := readU8Vec8_eq s; simp only [a0, b0]; split; · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a1, b1, c1⟩ := readMerkleCap8_eq _; rw [c0] at a1 b1 c1; simp only [a1, b1]; split; · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a2, b2, c2⟩ := readU8Vec8_eq _; rw [c1] at a2 b2 c2; simp only [a2, b2]; split; · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a3, b3, c3⟩ := readU64VecVec8_eq _; rw [c2] at a3 b3 c3; simp only [a3, b3]; split; · exact ⟨rfl, rfl, rfl⟩
  split <;> simp [c3]

private theorem readShardHeaderVecN8_eq : ∀ s n,
    (readShardHeaderVecN8 s n).ok = (readShardHeaderVecN' s.toByteList n).ok ∧
    (readShardHeaderVecN8 s n).val = (readShardHeaderVecN' s.toByteList n).val ∧
    (readShardHeaderVecN8 s n).rest.toByteList = (readShardHeaderVecN' s.toByteList n).rest := by
  prove_vecN8 readShardHeaderVecN8 readShardHeaderVecN' readShardHeader8 readShardHeader8_eq

private theorem readShardHeaderVec8_eq : ∀ s,
    (readShardHeaderVec8 s).ok = (readShardHeaderVec' s.toByteList).ok ∧
    (readShardHeaderVec8 s).val = (readShardHeaderVec' s.toByteList).val ∧
    (readShardHeaderVec8 s).rest.toByteList = (readShardHeaderVec' s.toByteList).rest := by
  prove_vec8 readShardHeaderVec8 readShardHeaderVec' readShardHeaderVecN8_eq

private theorem readBatchMessage8_eq (s : Stream8) :
    (readBatchMessage8 s).ok = (readBatchMessage' s.toByteList).ok ∧
    (readBatchMessage8 s).val = (readBatchMessage' s.toByteList).val ∧
    (readBatchMessage8 s).rest.toByteList = (readBatchMessage' s.toByteList).rest := by
  simp only [readBatchMessage8, readBatchMessage']
  obtain ⟨a0, b0, c0⟩ := readU64Vec8_eq s; simp only [a0, b0]; split; · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a1, b1, c1⟩ := readU64LE8_eq _; rw [c0] at a1 b1 c1; simp only [a1, b1]; split <;> simp [c1]

private theorem readBatchMessageVecN8_eq : ∀ s n,
    (readBatchMessageVecN8 s n).ok = (readBatchMessageVecN' s.toByteList n).ok ∧
    (readBatchMessageVecN8 s n).val = (readBatchMessageVecN' s.toByteList n).val ∧
    (readBatchMessageVecN8 s n).rest.toByteList = (readBatchMessageVecN' s.toByteList n).rest := by
  prove_vecN8 readBatchMessageVecN8 readBatchMessageVecN' readBatchMessage8 readBatchMessage8_eq

private theorem readBatchMessageVec8_eq : ∀ s,
    (readBatchMessageVec8 s).ok = (readBatchMessageVec' s.toByteList).ok ∧
    (readBatchMessageVec8 s).val = (readBatchMessageVec' s.toByteList).val ∧
    (readBatchMessageVec8 s).rest.toByteList = (readBatchMessageVec' s.toByteList).rest := by
  prove_vec8 readBatchMessageVec8 readBatchMessageVec' readBatchMessageVecN8_eq

private theorem readPinnedValues8_eq (pinning : Nat) (s : Stream8) :
    (readPinnedValues8 pinning s).ok = (readPinnedValues' pinning s.toByteList).ok ∧
    (readPinnedValues8 pinning s).val = (readPinnedValues' pinning s.toByteList).val ∧
    (readPinnedValues8 pinning s).rest.toByteList = (readPinnedValues' pinning s.toByteList).rest := by
  simp only [readPinnedValues8, readPinnedValues']
  split
  · exact readOpenedRound8_eq s
  · exact ⟨rfl, rfl, rfl⟩

/-- `readBatchProof8` agrees with `readBatchProof'` on any `Bytes8` stream. -/
theorem readBatchProof8_eq_primed (pinning : Nat) (b : Bytes8) :
    (readBatchProof8 pinning b).ok = (readBatchProof' pinning b.toByteList).ok ∧
    (readBatchProof8 pinning b).val = (readBatchProof' pinning b.toByteList).val := by
  rw [← Stream8.toByteList_ofBytes8 b]
  simp only [readBatchProof8, readBatchProof']
  obtain ⟨a0, b0, c0⟩ := readShardHeaderVec8_eq (Stream8.ofBytes8 b); simp only [a0, b0]; split; · exact ⟨rfl, rfl⟩
  obtain ⟨a1, b1, c1⟩ := readBatchMessageVec8_eq _; rw [c0] at a1 b1 c1; simp only [a1, b1]; split; · exact ⟨rfl, rfl⟩
  obtain ⟨a2, b2, c2⟩ := readShardProofVec8_eq _; rw [c1] at a2 b2 c2; simp only [a2, b2]; split; · exact ⟨rfl, rfl⟩
  obtain ⟨a3, b3, c3⟩ := readPinnedValues8_eq pinning _; rw [c2] at a3 b3 c3; simp only [a3, b3]; split; · exact ⟨rfl, rfl⟩
  rw [← c3]
  generalize (readPinnedValues8 pinning (readShardProofVec8 (readBatchMessageVec8 (readShardHeaderVec8 (Stream8.ofBytes8 b)).rest).rest).rest).rest = rem
  rcases rem with ⟨rk, rcur⟩
  cases rcur with
  | nil => exact ⟨rfl, rfl⟩
  | cons1 _ _ => exact ⟨rfl, rfl⟩
  | cons8 _ _ _ _ _ _ _ _ _ =>
    match rk with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => exact ⟨rfl, rfl⟩

/-- On a canonical `Bytes8` stream, `readBatchProof8` agrees with `StarkWire.readBatchProof`. -/
theorem readBatchProof8_eq (pinning : Nat) {b : Bytes8} (hb : bytes8Canon b) :
    (readBatchProof8 pinning b).ok = (readBatchProof pinning b.toByteList).ok ∧
    (readBatchProof8 pinning b).val = (readBatchProof pinning b.toByteList).val := by
  have h1 := readBatchProof8_eq_primed pinning b
  have h2 := readBatchProof'_eq pinning (bytes8Canon_toByteList hb)
  rw [h2] at h1
  exact h1

/-- Convert a list of bytes into a canonical `Bytes8` stream. -/
def Bytes8.ofUInt8List : List UInt8 → Bytes8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r =>
    .cons8 b0.toNat b1.toNat b2.toNat b3.toNat b4.toNat b5.toNat b6.toNat b7.toNat (ofUInt8List r)
  | b :: r => .cons1 b.toNat (ofUInt8List r)
  | [] => .nil

theorem bytes8Canon_ofUInt8List : ∀ bs : List UInt8, bytes8Canon (Bytes8.ofUInt8List bs)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r =>
    ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt,
     b4.toNat_lt, b5.toNat_lt, b6.toNat_lt, b7.toNat_lt, bytes8Canon_ofUInt8List r⟩
  | [b] => ⟨b.toNat_lt, trivial⟩
  | [b0, b1] => ⟨b0.toNat_lt, b1.toNat_lt, trivial⟩
  | [b0, b1, b2] => ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, trivial⟩
  | [b0, b1, b2, b3] => ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt, trivial⟩
  | [b0, b1, b2, b3, b4] => ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt, b4.toNat_lt, trivial⟩
  | [b0, b1, b2, b3, b4, b5] => ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt, b4.toNat_lt, b5.toNat_lt, trivial⟩
  | [b0, b1, b2, b3, b4, b5, b6] => ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt, b4.toNat_lt, b5.toNat_lt, b6.toNat_lt, trivial⟩
  | [] => trivial

/-- info: 'StarkWire.readBatchProof8_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readBatchProof8_eq

end StarkWire
