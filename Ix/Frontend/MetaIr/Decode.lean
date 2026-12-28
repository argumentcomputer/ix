/-
  Ix.Frontend.MetaIr.Decode: Canonical `B2M16`-Authenticated `IrBundleV1` Wire Codec.

  Provides:
  - Pure structural merge sort of `IrDecl`s by `IrName.cmp` (zero `WellFounded.fix`,
    zero `Array.qsort`).
  - Domain-separated 64-byte `B2M16` content-addressable digests for individual
    declarations (`declDigestV1`) and canonical binary Merkle roots (`bundleMerkleRootV1`).
  - Canonical little-endian binary wire encoding & fail-closed decoding for `IrBundleV1`
    with magic header `"IRB1"`, format version `1`, strict sortedness & duplicate checks,
    per-decl digest authentication, root authentication, trailing-byte rejection, and
    RC-free enforcement.

  Zero `sorry`, zero `partial`, zero `unsafe`, zero `WellFounded.fix`, 100% first-order.
-/
module

public import IxCK.Address.Core
public import Ix.Address.B2M16
public import Ix.Frontend.MetaIr.IR

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.MetaIr

open _root_.Ix

/-! ## Section 1: Low-Level Binary Encoding Helpers -/

def pushU8 (bs : ByteArray) (v : UInt8) : ByteArray :=
  bs.push v

def pushBool (bs : ByteArray) (b : Bool) : ByteArray :=
  bs.push (if b then 1 else 0)

def pushU32LE (bs : ByteArray) (v : UInt32) : ByteArray :=
  let b := bs.push v.toUInt8
  let b := b.push (v >>> 8).toUInt8
  let b := b.push (v >>> 16).toUInt8
  b.push (v >>> 24).toUInt8

def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  let b := bs.push v.toUInt8
  let b := b.push (v >>> 8).toUInt8
  let b := b.push (v >>> 16).toUInt8
  let b := b.push (v >>> 24).toUInt8
  let b := b.push (v >>> 32).toUInt8
  let b := b.push (v >>> 40).toUInt8
  let b := b.push (v >>> 48).toUInt8
  b.push (v >>> 56).toUInt8

/-- Encode arbitrary-precision `Nat` as length-prefixed little-endian limbs (`UInt64`),
    handling arbitrarily large `Nat` literals deterministically. -/
def pushNatBytesAux : Nat → Nat → ByteArray → ByteArray
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n == 0 then acc
    else pushNatBytesAux fuel (n / 256) (acc.push (n % 256).toUInt8)

/-- Exact byte-length bound for encoding `n` in base 256 using structural `Nat` fuel. -/
def natByteFuel : Nat → Nat
  | 0 => 0
  | n => n.log2 / 8 + 2

def pushNat (bs : ByteArray) (n : Nat) : ByteArray :=
  if n < 0x80 then
    -- Fast 1-byte varint for small naturals 0..127 (register indices, small tags, lengths).
    bs.push n.toUInt8
  else if n < 0x100000000 then
    -- Tag 0x84 + 4-byte LE uint32
    pushU32LE (bs.push 0x84) n.toUInt32
  else if n < 0x10000000000000000 then
    -- Tag 0x88 + 8-byte LE uint64
    pushU64LE (bs.push 0x88) n.toUInt64
  else
    -- Tag 0xFF + uint32 byte-length + little-endian bytes
    let raw := pushNatBytesAux (natByteFuel n) n ByteArray.empty
    pushU32LE (bs.push 0xFF) raw.size.toUInt32 ++ raw

def pushBytes (bs : ByteArray) (data : ByteArray) : ByteArray :=
  pushNat bs data.size ++ data

def pushString (bs : ByteArray) (s : String) : ByteArray :=
  pushBytes bs s.toUTF8

/-! ## Section 2: `IrDecl` Canonical Binary Encoder -/

def encodeIrNameAux (bs : ByteArray) : IrName → ByteArray
  | .anonymous => bs.push 0
  | .str p s => pushString (encodeIrNameAux (bs.push 1) p) s
  | .num p n => pushNat (encodeIrNameAux (bs.push 2) p) n

def encodeIrArg (bs : ByteArray) : IrArg → ByteArray
  | .erased => bs.push 0
  | .var id => pushNat (bs.push 1) id

def encodeIrArgArrayAux (args : Array IrArg) : Nat → Nat → ByteArray → ByteArray
  | 0, _, bs => bs
  | rem + 1, i, bs =>
    if h : i < args.size then
      encodeIrArgArrayAux args rem (i + 1) (encodeIrArg bs (args[i]'h))
    else bs

def encodeIrArgArray (bs : ByteArray) (args : Array IrArg) : ByteArray :=
  encodeIrArgArrayAux args args.size 0 (pushNat bs args.size)

def encodeIrParam (bs : ByteArray) (p : IrParam) : ByteArray :=
  pushU8 (pushBool (pushNat bs p.x) p.borrow) p.ty.toU8

def encodeIrParamArrayAux (ps : Array IrParam) : Nat → Nat → ByteArray → ByteArray
  | 0, _, bs => bs
  | rem + 1, i, bs =>
    if h : i < ps.size then
      encodeIrParamArrayAux ps rem (i + 1) (encodeIrParam bs (ps[i]'h))
    else bs

def encodeIrParamArray (bs : ByteArray) (ps : Array IrParam) : ByteArray :=
  encodeIrParamArrayAux ps ps.size 0 (pushNat bs ps.size)

def encodeIrCtorInfo (bs : ByteArray) (info : IrCtorInfo) : ByteArray :=
  let b := encodeIrNameAux bs info.name
  let b := pushNat b info.cidx
  let b := pushNat b info.size
  let b := pushNat b info.usize
  pushNat b info.ssize

def encodeIrLitVal (bs : ByteArray) : IrLitVal → ByteArray
  | .num v => pushNat (bs.push 0) v
  | .str s => pushString (bs.push 1) s

def encodeIrExpr (bs : ByteArray) : IrExpr → ByteArray
  | .ctor info args => encodeIrArgArray (encodeIrCtorInfo (bs.push 0) info) args
  | .reset n x => pushNat (pushNat (bs.push 1) n) x
  | .reuse x info upd args =>
    encodeIrArgArray (pushBool (encodeIrCtorInfo (pushNat (bs.push 2) x) info) upd) args
  | .proj i x => pushNat (pushNat (bs.push 3) i) x
  | .uproj i x => pushNat (pushNat (bs.push 4) i) x
  | .sproj n off x => pushNat (pushNat (pushNat (bs.push 5) n) off) x
  | .fap fn args => encodeIrArgArray (encodeIrNameAux (bs.push 6) fn) args
  | .pap fn args => encodeIrArgArray (encodeIrNameAux (bs.push 7) fn) args
  | .ap x args => encodeIrArgArray (pushNat (bs.push 8) x) args
  | .box ty x => pushNat (pushU8 (bs.push 9) ty.toU8) x
  | .unbox x => pushNat (bs.push 10) x
  | .lit v => encodeIrLitVal (bs.push 11) v
  | .isShared x => pushNat (bs.push 12) x

mutual
  def encodeIrBodyAux (bs : ByteArray) : IrBody → ByteArray
    | .vdecl x ty e b =>
      let b1 := encodeIrExpr (pushU8 (pushNat (bs.push 0) x) ty.toU8) e
      encodeIrBodyAux b1 b
    | .jdecl j xs v b =>
      let b1 := encodeIrParamArray (pushNat (bs.push 1) j) xs
      let b2 := encodeIrBodyAux b1 v
      encodeIrBodyAux b2 b
    | .set x i y b =>
      let b1 := encodeIrArg (pushNat (pushNat (bs.push 2) x) i) y
      encodeIrBodyAux b1 b
    | .setTag x cidx b =>
      encodeIrBodyAux (pushNat (pushNat (bs.push 3) x) cidx) b
    | .uset x i y b =>
      encodeIrBodyAux (pushNat (pushNat (pushNat (bs.push 4) x) i) y) b
    | .sset x n off y ty b =>
      let b1 := pushU8 (pushNat (pushNat (pushNat (pushNat (bs.push 5) x) n) off) y) ty.toU8
      encodeIrBodyAux b1 b
    | .inc x n c p b =>
      encodeIrBodyAux (pushBool (pushBool (pushNat (pushNat (bs.push 6) x) n) c) p) b
    | .dec x n c p b =>
      encodeIrBodyAux (pushBool (pushBool (pushNat (pushNat (bs.push 7) x) n) c) p) b
    | .del x b =>
      encodeIrBodyAux (pushNat (bs.push 8) x) b
    | .case tid x xTy alts =>
      let b1 := pushNat (pushU8 (pushNat (encodeIrNameAux (bs.push 9) tid) x) xTy.toU8) alts.length
      encodeIrAltsAux b1 alts
    | .ret a => encodeIrArg (bs.push 10) a
    | .jmp j ys => encodeIrArgArray (pushNat (bs.push 11) j) ys
    | .unreachable => bs.push 12

  def encodeIrAltAux (bs : ByteArray) : IrAlt → ByteArray
    | .ctor info b => encodeIrBodyAux (encodeIrCtorInfo (bs.push 0) info) b
    | .default b => encodeIrBodyAux (bs.push 1) b

  def encodeIrAltsAux (bs : ByteArray) : IrAlts → ByteArray
    | .nil => bs
    | .cons a rest => encodeIrAltsAux (encodeIrAltAux bs a) rest
end

def encodeStringArrayAux (arr : Array String) : Nat → Nat → ByteArray → ByteArray
  | 0, _, bs => bs
  | rem + 1, i, bs =>
    if h : i < arr.size then
      encodeStringArrayAux arr rem (i + 1) (pushString bs (arr[i]'h))
    else bs

def encodeOptIrName (bs : ByteArray) : Option IrName → ByteArray
  | none => bs.push 0
  | some n => encodeIrNameAux (bs.push 1) n

def encodeIrDecl (d : IrDecl) : ByteArray :=
  match d with
  | .fdecl name params retType body sorryDep? =>
    let b := encodeIrNameAux (ByteArray.empty.push 0) name
    let b := encodeIrParamArray b params
    let b := pushU8 b retType.toU8
    let b := encodeOptIrName b sorryDep?
    encodeIrBodyAux b body
  | .extern name params retType syms =>
    let b := encodeIrNameAux (ByteArray.empty.push 1) name
    let b := encodeIrParamArray b params
    let b := pushU8 b retType.toU8
    encodeStringArrayAux syms syms.size 0 (pushNat b syms.size)

/-! ## Section 3: Fail-Closed Binary Decoder -/

inductive IrDecodeError where
  | unexpectedEof (pos : Nat) (needed : Nat)
  | invalidMagic
  | unsupportedVersion (ver : UInt8)
  | invalidTag (kind : String) (tag : UInt8) (pos : Nat)
  | invalidUtf8 (pos : Nat)
  | fuelExhausted
  | trailingBytes (consumed : Nat) (total : Nat)
  | duplicateDeclName (name : String)
  | unsortedBundle (prev : String) (curr : String)
  | declDigestMismatch (name : String)
  | bundleRootMismatch
  | rcOpsNotStripped (name : String)
  | declNameMismatch (headerName : String) (declName : String)
  deriving BEq, DecidableEq, Repr, Inhabited

structure Cursor where
  bytes : ByteArray
  pos   : Nat
  deriving Inhabited

def readU8 (c : Cursor) : Except IrDecodeError (UInt8 × Cursor) :=
  if h : c.pos < c.bytes.size then
    .ok (c.bytes.data[c.pos]'h, { c with pos := c.pos + 1 })
  else
    .error (.unexpectedEof c.pos 1)

def readBool (c : Cursor) : Except IrDecodeError (Bool × Cursor) :=
  match readU8 c with
  | .error e => .error e
  | .ok (0, c1) => .ok (false, c1)
  | .ok (1, c1) => .ok (true, c1)
  | .ok (b, _) => .error (.invalidTag "Bool" b c.pos)

def readU32LE (c : Cursor) : Except IrDecodeError (UInt32 × Cursor) :=
  if h : c.pos + 4 ≤ c.bytes.data.size then
    let b0 := (c.bytes.data[c.pos]'(by omega)).toUInt32
    let b1 := (c.bytes.data[c.pos + 1]'(by omega)).toUInt32
    let b2 := (c.bytes.data[c.pos + 2]'(by omega)).toUInt32
    let b3 := (c.bytes.data[c.pos + 3]'(by omega)).toUInt32
    let v := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
    .ok (v, { c with pos := c.pos + 4 })
  else
    .error (.unexpectedEof c.pos 4)

def readU64LE (c : Cursor) : Except IrDecodeError (UInt64 × Cursor) :=
  if h : c.pos + 8 ≤ c.bytes.data.size then
    let b0 := (c.bytes.data[c.pos]'(by omega)).toUInt64
    let b1 := (c.bytes.data[c.pos + 1]'(by omega)).toUInt64
    let b2 := (c.bytes.data[c.pos + 2]'(by omega)).toUInt64
    let b3 := (c.bytes.data[c.pos + 3]'(by omega)).toUInt64
    let b4 := (c.bytes.data[c.pos + 4]'(by omega)).toUInt64
    let b5 := (c.bytes.data[c.pos + 5]'(by omega)).toUInt64
    let b6 := (c.bytes.data[c.pos + 6]'(by omega)).toUInt64
    let b7 := (c.bytes.data[c.pos + 7]'(by omega)).toUInt64
    let v := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
             (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)
    .ok (v, { c with pos := c.pos + 8 })
  else
    .error (.unexpectedEof c.pos 8)

def readBytesN (c : Cursor) (len : Nat) : Except IrDecodeError (ByteArray × Cursor) :=
  if c.pos + len ≤ c.bytes.size then
    .ok (c.bytes.extract c.pos (c.pos + len), { c with pos := c.pos + len })
  else
    .error (.unexpectedEof c.pos len)

def natFromLEBytesAux (bs : ByteArray) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, i, shift, acc =>
    if h : i < bs.size then
      let byte := (bs.data[i]'h).toNat
      natFromLEBytesAux bs rem (i + 1) (shift * 256) (acc + byte * shift)
    else acc

def readNat (c : Cursor) : Except IrDecodeError (Nat × Cursor) :=
  match readU8 c with
  | .error e => .error e
  | .ok (tag, c1) =>
    if tag < 0x80 then
      .ok (tag.toNat, c1)
    else if tag == 0x84 then
      match readU32LE c1 with
      | .error e => .error e
      | .ok (v, c2) => .ok (v.toNat, c2)
    else if tag == 0x88 then
      match readU64LE c1 with
      | .error e => .error e
      | .ok (v, c2) => .ok (v.toNat, c2)
    else if tag == 0xFF then
      match readU32LE c1 with
      | .error e => .error e
      | .ok (len, c2) =>
        match readBytesN c2 len.toNat with
        | .error e => .error e
        | .ok (raw, c3) => .ok (natFromLEBytesAux raw raw.size 0 1 0, c3)
    else
      .error (.invalidTag "Nat" tag c.pos)

def readBytes (c : Cursor) : Except IrDecodeError (ByteArray × Cursor) :=
  match readNat c with
  | .error e => .error e
  | .ok (len, c1) => readBytesN c1 len

def readString (c : Cursor) : Except IrDecodeError (String × Cursor) :=
  match readBytes c with
  | .error e => .error e
  | .ok (bs, c1) =>
    match String.fromUTF8? bs with
    | some s => .ok (s, c1)
    | none => .error (.invalidUtf8 c.pos)

def readIrType (c : Cursor) : Except IrDecodeError (IrType × Cursor) :=
  match readU8 c with
  | .error e => .error e
  | .ok (b, c1) =>
    match IrType.ofU8? b with
    | some ty => .ok (ty, c1)
    | none => .error (.invalidTag "IrType" b c.pos)

def readIrNameAux : Nat → Cursor → Except IrDecodeError (IrName × Cursor)
  | 0, _ => .error .fuelExhausted
  | fuel + 1, c =>
    match readU8 c with
    | .error e => .error e
    | .ok (0, c1) => .ok (.anonymous, c1)
    | .ok (1, c1) =>
      match readIrNameAux fuel c1 with
      | .error e => .error e
      | .ok (p, c2) =>
        match readString c2 with
        | .error e => .error e
        | .ok (s, c3) => .ok (.str p s, c3)
    | .ok (2, c1) =>
      match readIrNameAux fuel c1 with
      | .error e => .error e
      | .ok (p, c2) =>
        match readNat c2 with
        | .error e => .error e
        | .ok (n, c3) => .ok (.num p n, c3)
    | .ok (b, _) => .error (.invalidTag "IrName" b c.pos)

def readIrArg (c : Cursor) : Except IrDecodeError (IrArg × Cursor) :=
  match readU8 c with
  | .error e => .error e
  | .ok (0, c1) => .ok (.erased, c1)
  | .ok (1, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (id, c2) => .ok (.var id, c2)
  | .ok (b, _) => .error (.invalidTag "IrArg" b c.pos)

def readIrArgArrayAux : Nat → Cursor → Array IrArg → Except IrDecodeError (Array IrArg × Cursor)
  | 0, c, acc => .ok (acc, c)
  | rem + 1, c, acc =>
    match readIrArg c with
    | .error e => .error e
    | .ok (a, c1) => readIrArgArrayAux rem c1 (acc.push a)

def readIrArgArray (c : Cursor) : Except IrDecodeError (Array IrArg × Cursor) :=
  match readNat c with
  | .error e => .error e
  | .ok (n, c1) => readIrArgArrayAux n c1 #[]

def readIrParam (c : Cursor) : Except IrDecodeError (IrParam × Cursor) :=
  match readNat c with
  | .error e => .error e
  | .ok (x, c1) =>
    match readBool c1 with
    | .error e => .error e
    | .ok (borrow, c2) =>
      match readIrType c2 with
      | .error e => .error e
      | .ok (ty, c3) => .ok ({ x, borrow, ty }, c3)

def readIrParamArrayAux : Nat → Cursor → Array IrParam → Except IrDecodeError (Array IrParam × Cursor)
  | 0, c, acc => .ok (acc, c)
  | rem + 1, c, acc =>
    match readIrParam c with
    | .error e => .error e
    | .ok (p, c1) => readIrParamArrayAux rem c1 (acc.push p)

def readIrParamArray (c : Cursor) : Except IrDecodeError (Array IrParam × Cursor) :=
  match readNat c with
  | .error e => .error e
  | .ok (n, c1) => readIrParamArrayAux n c1 #[]

def readIrCtorInfo (fuel : Nat) (c : Cursor) : Except IrDecodeError (IrCtorInfo × Cursor) :=
  match readIrNameAux fuel c with
  | .error e => .error e
  | .ok (name, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (cidx, c2) =>
      match readNat c2 with
      | .error e => .error e
      | .ok (size, c3) =>
        match readNat c3 with
        | .error e => .error e
        | .ok (usize, c4) =>
          match readNat c4 with
          | .error e => .error e
          | .ok (ssize, c5) => .ok ({ name, cidx, size, usize, ssize }, c5)

def readIrLitVal (c : Cursor) : Except IrDecodeError (IrLitVal × Cursor) :=
  match readU8 c with
  | .error e => .error e
  | .ok (0, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (v, c2) => .ok (.num v, c2)
  | .ok (1, c1) =>
    match readString c1 with
    | .error e => .error e
    | .ok (s, c2) => .ok (.str s, c2)
  | .ok (b, _) => .error (.invalidTag "IrLitVal" b c.pos)

def readIrExpr (fuel : Nat) (c : Cursor) : Except IrDecodeError (IrExpr × Cursor) :=
  match readU8 c with
  | .error e => .error e
  | .ok (0, c1) =>
    match readIrCtorInfo fuel c1 with
    | .error e => .error e
    | .ok (info, c2) =>
      match readIrArgArray c2 with
      | .error e => .error e
      | .ok (args, c3) => .ok (.ctor info args, c3)
  | .ok (1, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (n, c2) =>
      match readNat c2 with
      | .error e => .error e
      | .ok (x, c3) => .ok (.reset n x, c3)
  | .ok (2, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (x, c2) =>
      match readIrCtorInfo fuel c2 with
      | .error e => .error e
      | .ok (info, c3) =>
        match readBool c3 with
        | .error e => .error e
        | .ok (upd, c4) =>
          match readIrArgArray c4 with
          | .error e => .error e
          | .ok (args, c5) => .ok (.reuse x info upd args, c5)
  | .ok (3, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (i, c2) =>
      match readNat c2 with
      | .error e => .error e
      | .ok (x, c3) => .ok (.proj i x, c3)
  | .ok (4, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (i, c2) =>
      match readNat c2 with
      | .error e => .error e
      | .ok (x, c3) => .ok (.uproj i x, c3)
  | .ok (5, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (n, c2) =>
      match readNat c2 with
      | .error e => .error e
      | .ok (off, c3) =>
        match readNat c3 with
        | .error e => .error e
        | .ok (x, c4) => .ok (.sproj n off x, c4)
  | .ok (6, c1) =>
    match readIrNameAux fuel c1 with
    | .error e => .error e
    | .ok (fn, c2) =>
      match readIrArgArray c2 with
      | .error e => .error e
      | .ok (args, c3) => .ok (.fap fn args, c3)
  | .ok (7, c1) =>
    match readIrNameAux fuel c1 with
    | .error e => .error e
    | .ok (fn, c2) =>
      match readIrArgArray c2 with
      | .error e => .error e
      | .ok (args, c3) => .ok (.pap fn args, c3)
  | .ok (8, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (x, c2) =>
      match readIrArgArray c2 with
      | .error e => .error e
      | .ok (args, c3) => .ok (.ap x args, c3)
  | .ok (9, c1) =>
    match readIrType c1 with
    | .error e => .error e
    | .ok (ty, c2) =>
      match readNat c2 with
      | .error e => .error e
      | .ok (x, c3) => .ok (.box ty x, c3)
  | .ok (10, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (x, c2) => .ok (.unbox x, c2)
  | .ok (11, c1) =>
    match readIrLitVal c1 with
    | .error e => .error e
    | .ok (v, c2) => .ok (.lit v, c2)
  | .ok (12, c1) =>
    match readNat c1 with
    | .error e => .error e
    | .ok (x, c2) => .ok (.isShared x, c2)
  | .ok (b, _) => .error (.invalidTag "IrExpr" b c.pos)

mutual
  def readIrBodyAux : Nat → Cursor → Except IrDecodeError (IrBody × Cursor)
    | 0, _ => .error .fuelExhausted
    | fuel + 1, c =>
      match readU8 c with
    | .error e => .error e
    | .ok (0, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (x, c2) =>
        match readIrType c2 with
        | .error e => .error e
        | .ok (ty, c3) =>
          match readIrExpr fuel c3 with
          | .error e => .error e
          | .ok (e, c4) =>
            match readIrBodyAux fuel c4 with
            | .error err => .error err
            | .ok (b, c5) => .ok (.vdecl x ty e b, c5)
    | .ok (1, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (j, c2) =>
        match readIrParamArray c2 with
        | .error e => .error e
        | .ok (xs, c3) =>
          match readIrBodyAux fuel c3 with
          | .error e => .error e
          | .ok (v, c4) =>
            match readIrBodyAux fuel c4 with
            | .error e => .error e
            | .ok (b, c5) => .ok (.jdecl j xs v b, c5)
    | .ok (2, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (x, c2) =>
        match readNat c2 with
        | .error e => .error e
        | .ok (i, c3) =>
          match readIrArg c3 with
          | .error e => .error e
          | .ok (y, c4) =>
            match readIrBodyAux fuel c4 with
            | .error e => .error e
            | .ok (b, c5) => .ok (.set x i y b, c5)
    | .ok (3, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (x, c2) =>
        match readNat c2 with
        | .error e => .error e
        | .ok (cidx, c3) =>
          match readIrBodyAux fuel c3 with
          | .error e => .error e
          | .ok (b, c4) => .ok (.setTag x cidx b, c4)
    | .ok (4, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (x, c2) =>
        match readNat c2 with
        | .error e => .error e
        | .ok (i, c3) =>
          match readNat c3 with
          | .error e => .error e
          | .ok (y, c4) =>
            match readIrBodyAux fuel c4 with
            | .error e => .error e
            | .ok (b, c5) => .ok (.uset x i y b, c5)
    | .ok (5, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (x, c2) =>
        match readNat c2 with
        | .error e => .error e
        | .ok (n, c3) =>
          match readNat c3 with
          | .error e => .error e
          | .ok (off, c4) =>
            match readNat c4 with
            | .error e => .error e
            | .ok (y, c5) =>
              match readIrType c5 with
              | .error e => .error e
              | .ok (ty, c6) =>
                match readIrBodyAux fuel c6 with
                | .error e => .error e
                | .ok (b, c7) => .ok (.sset x n off y ty b, c7)
    | .ok (6, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (x, c2) =>
        match readNat c2 with
        | .error e => .error e
        | .ok (n, c3) =>
          match readBool c3 with
          | .error e => .error e
          | .ok (chk, c4) =>
            match readBool c4 with
            | .error e => .error e
            | .ok (pers, c5) =>
              match readIrBodyAux fuel c5 with
              | .error e => .error e
              | .ok (b, c6) => .ok (.inc x n chk pers b, c6)
    | .ok (7, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (x, c2) =>
        match readNat c2 with
        | .error e => .error e
        | .ok (n, c3) =>
          match readBool c3 with
          | .error e => .error e
          | .ok (chk, c4) =>
            match readBool c4 with
            | .error e => .error e
            | .ok (pers, c5) =>
              match readIrBodyAux fuel c5 with
              | .error e => .error e
              | .ok (b, c6) => .ok (.dec x n chk pers b, c6)
    | .ok (8, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (x, c2) =>
        match readIrBodyAux fuel c2 with
        | .error e => .error e
        | .ok (b, c3) => .ok (.del x b, c3)
    | .ok (9, c1) =>
      match readIrNameAux fuel c1 with
      | .error e => .error e
      | .ok (tid, c2) =>
        match readNat c2 with
        | .error e => .error e
        | .ok (x, c3) =>
          match readIrType c3 with
          | .error e => .error e
          | .ok (xTy, c4) =>
            match readNat c4 with
            | .error e => .error e
            | .ok (nAlts, c5) =>
              match readIrAltsAux fuel nAlts c5 with
              | .error e => .error e
              | .ok (alts, c6) => .ok (.case tid x xTy alts, c6)
    | .ok (10, c1) =>
      match readIrArg c1 with
      | .error e => .error e
      | .ok (a, c2) => .ok (.ret a, c2)
    | .ok (11, c1) =>
      match readNat c1 with
      | .error e => .error e
      | .ok (j, c2) =>
        match readIrArgArray c2 with
        | .error e => .error e
        | .ok (ys, c3) => .ok (.jmp j ys, c3)
    | .ok (12, c1) => .ok (.unreachable, c1)
    | .ok (b, _) => .error (.invalidTag "IrBody" b c.pos)

  def readIrAltsAux : Nat → Nat → Cursor → Except IrDecodeError (IrAlts × Cursor)
    | 0, 0, c => .ok (.nil, c)
    | 0, _ + 1, _ => .error .fuelExhausted
    | _ + 1, 0, c => .ok (.nil, c)
    | fuel + 1, rem + 1, c =>
      match readU8 c with
      | .error e => .error e
      | .ok (0, c1) =>
        match readIrCtorInfo fuel c1 with
        | .error e => .error e
        | .ok (info, c2) =>
          match readIrBodyAux fuel c2 with
          | .error e => .error e
          | .ok (body, c3) =>
            match readIrAltsAux fuel rem c3 with
            | .error e => .error e
            | .ok (rest, c4) => .ok (.cons (.ctor info body) rest, c4)
      | .ok (1, c1) =>
        match readIrBodyAux fuel c1 with
        | .error e => .error e
        | .ok (body, c2) =>
          match readIrAltsAux fuel rem c2 with
          | .error e => .error e
          | .ok (rest, c3) => .ok (.cons (.default body) rest, c3)
      | .ok (b, _) => .error (.invalidTag "IrAlt" b c.pos)
end

def readStringArrayAux : Nat → Cursor → Array String → Except IrDecodeError (Array String × Cursor)
  | 0, c, acc => .ok (acc, c)
  | rem + 1, c, acc =>
    match readString c with
    | .error e => .error e
    | .ok (s, c1) => readStringArrayAux rem c1 (acc.push s)

def readOptIrName (fuel : Nat) (c : Cursor) : Except IrDecodeError (Option IrName × Cursor) :=
  match readU8 c with
  | .error e => .error e
  | .ok (0, c1) => .ok (none, c1)
  | .ok (1, c1) =>
    match readIrNameAux fuel c1 with
    | .error e => .error e
    | .ok (n, c2) => .ok (some n, c2)
  | .ok (b, _) => .error (.invalidTag "Option IrName" b c.pos)

def decodeIrDecl (bs : ByteArray) (fuel : Nat := 100000) : Except IrDecodeError IrDecl :=
  let c : Cursor := { bytes := bs, pos := 0 }
  match readU8 c with
  | .error e => .error e
  | .ok (0, c1) =>
    match readIrNameAux fuel c1 with
    | .error e => .error e
    | .ok (name, c2) =>
      match readIrParamArray c2 with
      | .error e => .error e
      | .ok (params, c3) =>
        match readIrType c3 with
        | .error e => .error e
        | .ok (retType, c4) =>
          match readOptIrName fuel c4 with
          | .error e => .error e
          | .ok (sorryDep?, c5) =>
            match readIrBodyAux fuel c5 with
            | .error e => .error e
            | .ok (body, c6) =>
              if c6.pos != bs.size then .error (.trailingBytes c6.pos bs.size)
              else .ok (.fdecl name params retType body sorryDep?)
  | .ok (1, c1) =>
    match readIrNameAux fuel c1 with
    | .error e => .error e
    | .ok (name, c2) =>
      match readIrParamArray c2 with
      | .error e => .error e
      | .ok (params, c3) =>
        match readIrType c3 with
        | .error e => .error e
        | .ok (retType, c4) =>
          match readNat c4 with
          | .error e => .error e
          | .ok (nSyms, c5) =>
            match readStringArrayAux nSyms c5 #[] with
            | .error e => .error e
            | .ok (syms, c6) =>
              if c6.pos != bs.size then .error (.trailingBytes c6.pos bs.size)
              else .ok (.extern name params retType syms)
  | .ok (b, _) => .error (.invalidTag "IrDecl" b c.pos)

/-! ## Section 4: `B2M16` Content-Addressable `IrBundleV1` & Pure Structural Merge Sort -/

def b2m16Pure (payload : ByteArray) : AddressV1 :=
  ⟨(Ix.Address.B2M16.root payload).toBytes⟩

def hashDomainV1 (domain : String) (payload : ByteArray) : AddressV1 :=
  b2m16Pure (pushString ByteArray.empty domain ++ payload)

/-- Canonical 64-byte `B2M16` content address of a single `IrDecl`. -/
def declDigestV1 (d : IrDecl) : AddressV1 :=
  hashDomainV1 "ix/metair/decl/v1\x00" (encodeIrDecl d)

/-- Content-addressed bundle entry for one IR declaration. -/
structure IrBundleEntry where
  name       : IrName
  decl       : IrDecl
  declDigest : AddressV1
  deriving BEq, Inhabited

/-- Leaf digest of a bundle entry binding both `name` and `declDigest`. -/
def bundleLeafDigest (e : IrBundleEntry) : AddressV1 :=
  hashDomainV1 "ix/metair/leaf/v1\x00" (encodeIrNameAux ByteArray.empty e.name ++ e.declDigest.hash)

def zeroDigest64 : AddressV1 :=
  ⟨⟨Array.replicate 64 0⟩⟩

def merkleNodeV1 (l r : AddressV1) : AddressV1 :=
  b2m16Pure ((ByteArray.empty.push 0x01) ++ l.hash ++ r.hash)

def merkleReduceLevelAux (level : Array AddressV1) : Nat → Nat → Array AddressV1 → Array AddressV1
  | 0, _, acc => acc
  | rem + 1, k, acc =>
    let li := 2 * k
    let ri := 2 * k + 1
    let l := if h : li < level.size then level[li]'h else zeroDigest64
    let r := if h : ri < level.size then level[ri]'h else zeroDigest64
    merkleReduceLevelAux level rem (k + 1) (acc.push (merkleNodeV1 l r))

def merkleBuildAux : Nat → Array AddressV1 → AddressV1
  | 0, level => if h : 0 < level.size then level[0]'h else zeroDigest64
  | fuel + 1, level =>
    if level.size ≤ 1 then
      if h : 0 < level.size then level[0]'h else zeroDigest64
    else
      let pairs := (level.size + 1) / 2
      merkleBuildAux fuel (merkleReduceLevelAux level pairs 0 #[])

def mapLeafDigestsAux (entries : Array IrBundleEntry) :
    Nat → Nat → Array AddressV1 → Array AddressV1
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < entries.size then
      mapLeafDigestsAux entries rem (i + 1) (acc.push (bundleLeafDigest (entries[i]'h)))
    else acc

/-- Canonical 64-byte `B2M16` Merkle root over sorted `IrBundleEntry`s (odd levels padded
    with `zeroDigest64`; empty bundle hashed with dedicated domain tag). -/
def bundleMerkleRootV1 (entries : Array IrBundleEntry) : AddressV1 :=
  if entries.isEmpty then
    hashDomainV1 "ix/metair/bundle/empty/v1" ByteArray.empty
  else
    let leaves := mapLeafDigestsAux entries entries.size 0 #[]
    merkleBuildAux (leaves.size + 2) leaves

/-- Pure structural merge sort of `List IrBundleEntry` by `IrName.cmp` (zero `WellFounded.fix`). -/
def mergeEntriesAux : Nat → List IrBundleEntry → List IrBundleEntry → List IrBundleEntry
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    match IrName.cmp x.name y.name with
    | .gt => y :: mergeEntriesAux fuel (x :: xs) ys
    | _   => x :: mergeEntriesAux fuel xs (y :: ys)

def splitList : List IrBundleEntry → List IrBundleEntry × List IrBundleEntry
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (ls, rs) := splitList rest
    (x :: ls, y :: rs)

def mergeSortAux : Nat → List IrBundleEntry → List IrBundleEntry
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let (ls, rs) := splitList xs
    let s1 := mergeSortAux fuel ls
    let s2 := mergeSortAux fuel rs
    mergeEntriesAux (s1.length + s2.length + 1) s1 s2

def sortBundleEntries (entries : Array IrBundleEntry) : Array IrBundleEntry :=
  let lst := entries.toList
  Array.mk (mergeSortAux (lst.length + 1) lst)

/-- Check strict ascending `IrName.cmp` order on `entries`. -/
def checkSortedEntriesAux (entries : Array IrBundleEntry) : Nat → Nat → Except IrDecodeError Unit
  | 0, _ => .ok ()
  | rem + 1, i =>
    if h1 : i < entries.size then
      if h2 : i + 1 < entries.size then
        let prev := entries[i]'h1
        let curr := entries[i + 1]'h2
        match IrName.cmp prev.name curr.name with
        | .lt => checkSortedEntriesAux entries rem (i + 1)
        | .eq => .error (.duplicateDeclName curr.name.toString)
        | .gt => .error (.unsortedBundle prev.name.toString curr.name.toString)
      else .ok ()
    else .ok ()

/-- `B2M16`-authenticated `IrBundleV1`: sorted by `IrName`, content-addressable decls,
    optionally RC-stripped (`rcStripped = true` by default). -/
structure IrBundleV1 where
  rcStripped : Bool := true
  entries    : Array IrBundleEntry
  bundleRoot : AddressV1
  deriving BEq, Inhabited

/-- Construct a canonical, sorted, `B2M16`-authenticated `IrBundleV1` from raw `IrDecl`s.
    Strips RC ops (`inc`/`dec`/`del`) and lowers `reset`/`reuse` to pure `ctor` by default. -/
def buildEntriesAux (decls : Array IrDecl) (stripRc : Bool) :
    Nat → Nat → Array IrBundleEntry → Array IrBundleEntry
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < decls.size then
      let raw := decls[i]'h
      let d := if stripRc then stripRcDecl raw else raw
      let entry : IrBundleEntry := {
        name := d.name
        decl := d
        declDigest := declDigestV1 d
      }
      buildEntriesAux decls stripRc rem (i + 1) (acc.push entry)
    else acc

def mkIrBundleV1 (decls : Array IrDecl) (stripRc : Bool := true) : Except IrDecodeError IrBundleV1 :=
  let rawEntries := buildEntriesAux decls stripRc decls.size 0 #[]
  let sorted := sortBundleEntries rawEntries
  match checkSortedEntriesAux sorted sorted.size 0 with
  | .error e => .error e
  | .ok () =>
    .ok {
      rcStripped := stripRc
      entries := sorted
      bundleRoot := bundleMerkleRootV1 sorted
    }

/-- Magic 4-byte wire header `"IRB1"` (`0x49 0x52 0x42 0x31`) + version byte `0x01`. -/
def IR_BUNDLE_V1_MAGIC : ByteArray := ⟨#[0x49, 0x52, 0x42, 0x31]⟩
def IR_BUNDLE_V1_VERSION : UInt8 := 0x01

def encodeBundleEntriesAux (entries : Array IrBundleEntry) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, bs => bs
  | rem + 1, i, bs =>
    if h : i < entries.size then
      let e := entries[i]'h
      let b1 := encodeIrNameAux bs e.name
      let b2 := b1 ++ e.declDigest.hash
      let b3 := pushBytes b2 (encodeIrDecl e.decl)
      encodeBundleEntriesAux entries rem (i + 1) b3
    else bs

/-- Encode an `IrBundleV1` into its canonical wire format. -/
def encodeIrBundleV1 (bundle : IrBundleV1) : ByteArray :=
  let b := IR_BUNDLE_V1_MAGIC.push IR_BUNDLE_V1_VERSION
  let b := pushBool b bundle.rcStripped
  let b := b ++ bundle.bundleRoot.hash
  let b := pushNat b bundle.entries.size
  encodeBundleEntriesAux bundle.entries bundle.entries.size 0 b

def decodeBundleEntriesAux (fuel : Nat) (rcStripped : Bool) :
    Nat → Cursor → Array IrBundleEntry → Except IrDecodeError (Array IrBundleEntry × Cursor)
  | 0, c, acc => .ok (acc, c)
  | rem + 1, c, acc =>
    match readIrNameAux fuel c with
    | .error e => .error e
    | .ok (hdrName, c1) =>
      match readBytesN c1 64 with
      | .error e => .error e
      | .ok (digestBytes, c2) =>
        let expectedDigest : AddressV1 := ⟨digestBytes⟩
        match readBytes c2 with
        | .error e => .error e
        | .ok (declBytes, c3) =>
          match decodeIrDecl declBytes fuel with
          | .error e => .error e
          | .ok decl =>
            if decl.name != hdrName then
              .error (.declNameMismatch hdrName.toString decl.name.toString)
            else if rcStripped && !declIsPureRcFree decl then
              .error (.rcOpsNotStripped decl.name.toString)
            else
              let actualDigest := declDigestV1 decl
              if actualDigest != expectedDigest then
                .error (.declDigestMismatch decl.name.toString)
              else
                let entry : IrBundleEntry := {
                  name := hdrName
                  decl := decl
                  declDigest := expectedDigest
                }
                decodeBundleEntriesAux fuel rcStripped rem c3 (acc.push entry)

/-- Decode and cryptographically authenticate an `IrBundleV1` wire image.
    Verifies magic, version, sortedness, uniqueness, RC-free invariant (if flagged),
    every per-decl `B2M16` digest, overall `B2M16` Merkle `bundleRoot`, and zero trailing bytes. -/
def decodeIrBundleV1 (bytes : ByteArray) (fuel : Nat := 100000) : Except IrDecodeError IrBundleV1 :=
  let c0 : Cursor := { bytes, pos := 0 }
  match readBytesN c0 4 with
  | .error e => .error e
  | .ok (magic, c1) =>
    if magic != IR_BUNDLE_V1_MAGIC then .error .invalidMagic
    else
      match readU8 c1 with
      | .error e => .error e
      | .ok (ver, c2) =>
        if ver != IR_BUNDLE_V1_VERSION then .error (.unsupportedVersion ver)
        else
          match readBool c2 with
          | .error e => .error e
          | .ok (rcStripped, c3) =>
            match readBytesN c3 64 with
            | .error e => .error e
            | .ok (rootBytes, c4) =>
              let expectedRoot : AddressV1 := ⟨rootBytes⟩
              match readNat c4 with
              | .error e => .error e
              | .ok (count, c5) =>
                match decodeBundleEntriesAux fuel rcStripped count c5 #[] with
                | .error e => .error e
                | .ok (entries, c6) =>
                  if c6.pos != bytes.size then
                    .error (.trailingBytes c6.pos bytes.size)
                  else
                    match checkSortedEntriesAux entries entries.size 0 with
                    | .error e => .error e
                    | .ok () =>
                      let actualRoot := bundleMerkleRootV1 entries
                      if actualRoot != expectedRoot then
                        .error .bundleRootMismatch
                      else
                        .ok { rcStripped, entries, bundleRoot := expectedRoot }

/-- Decode an `IrBundleV1` and verify its `B2M16` root matches `expectedRoot`. -/
def verifyIrBundleV1 (bytes : ByteArray) (expectedRoot : AddressV1) (fuel : Nat := 100000) :
    Except IrDecodeError IrBundleV1 :=
  match decodeIrBundleV1 bytes fuel with
  | .error e => .error e
  | .ok bundle =>
    if bundle.bundleRoot == expectedRoot then .ok bundle
    else .error .bundleRootMismatch

/-! ## Section 5: Content-Addressed Lookup & Flattening from `IrBundleV1` -/

def lookupEntryByNameAux (entries : Array IrBundleEntry) (target : IrName) :
    Nat → Nat → Nat → Option IrBundleEntry
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := lo + (hi - lo) / 2
      if h : mid < entries.size then
        let e := entries[mid]'h
        match IrName.cmp e.name target with
        | .eq => some e
        | .lt => lookupEntryByNameAux entries target fuel (mid + 1) hi
        | .gt => lookupEntryByNameAux entries target fuel lo mid
      else none

def IrBundleV1.lookupByName? (bundle : IrBundleV1) (name : IrName) : Option IrBundleEntry :=
  lookupEntryByNameAux bundle.entries name (bundle.entries.size + 1) 0 bundle.entries.size

def lookupEntryByDigestAux (entries : Array IrBundleEntry) (digest : AddressV1) :
    Nat → Nat → Option IrBundleEntry
  | 0, _ => none
  | rem + 1, i =>
    if h : i < entries.size then
      let e := entries[i]'h
      if e.declDigest == digest then some e
      else lookupEntryByDigestAux entries digest rem (i + 1)
    else none

def IrBundleV1.lookupByDigest? (bundle : IrBundleV1) (digest : AddressV1) : Option IrBundleEntry :=
  lookupEntryByDigestAux bundle.entries digest bundle.entries.size 0

def extractDeclsAux (entries : Array IrBundleEntry) : Nat → Nat → Array IrDecl → Array IrDecl
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < entries.size then
      extractDeclsAux entries rem (i + 1) (acc.push (entries[i]'h).decl)
    else acc

/-- Compile an authenticated `IrBundleV1` directly into a flat `IrProg`. -/
def IrBundleV1.toIrProg (bundle : IrBundleV1) : IrProg :=
  compileDecls (extractDeclsAux bundle.entries bundle.entries.size 0 #[])

/-- Security theorem: `verifyIrBundleV1` rejects any wire image whose authenticated `B2M16`
    Merkle root differs from `expectedRoot`. -/
theorem verifyIrBundleV1_rejects_wrong_root
    (bytes : ByteArray) (expectedRoot : AddressV1) (fuel : Nat) (b : IrBundleV1)
    (hDec : decodeIrBundleV1 bytes fuel = .ok b)
    (hNe : (b.bundleRoot == expectedRoot) = false) :
    verifyIrBundleV1 bytes expectedRoot fuel = .error .bundleRootMismatch := by
  unfold verifyIrBundleV1
  simp [hDec, hNe]

/-- Security theorem: `decodeIrBundleV1` fails closed on invalid 4-byte magic headers. -/
theorem decodeIrBundleV1_rejects_bad_magic
    (bytes : ByteArray) (fuel : Nat)
    (hSz : 4 ≤ bytes.size)
    (hBad : (bytes.extract 0 4 != IR_BUNDLE_V1_MAGIC) = true) :
    decodeIrBundleV1 bytes fuel = .error .invalidMagic := by
  unfold decodeIrBundleV1 readBytesN
  simp [hSz, hBad]

end Ix.Frontend.MetaIr
