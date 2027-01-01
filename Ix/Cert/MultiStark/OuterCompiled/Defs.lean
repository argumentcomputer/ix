import Ix.Cert.MultiStark.OuterCompact

/-! # Compiled x86-64 Twin of the Endpoint 1 Balanced Outer Verifier — Definitions (`Ix.Cert.MultiStark.OuterCompiled.Defs`)

Monomorphized, first-order, structurally-recursive twin of the transparent Endpoint 1 compact
outer verifier (`Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced"` /
`Cryptix.CertiFRI.Stark.Profile.verifyCompactSingleBytes`), designed for certified IxCC compilation
under `--rc on` with **zero new trust** (Path 1A):

1. Every `Goldilocks` field element (`F32`) is stored directly as a single raw `UInt64` word
   (`val : UInt64`), eliminating the pre-W2 two-half `(lo, hi : UInt32)` workaround and keeping
   all field arithmetic (`add`, `sub`, `neg`, `mul`, `reduce128`, `inv`) directly in 64-bit registers.
2. All 6 big-`Nat` (`≥ 2^63`) sites in `Cryptix.CertiFRI.P3` (`uLE`/`u64`/`felt`/`vec`/`encU64`/`encFelt`,
   large graph constants, `sampleBits`, `ofNat`) are replaced with pure `UInt32`/`UInt64`
   word operations and overflow-safe bounds checks.
3. `"multi-stark/v6".toUTF8` is replaced with a literal `ByteArray`, avoiding `rt.string`.
4. `Goldilocks.invLoop`, `Nat.log2`, `Nat.nextPowerOfTwo`, `Array.ofFn`, and `List.mergeSort`
   are replaced with bounded-fuel or direct structural recursion (eliminating `WellFounded.fix`).
5. `KeyCircuit.contextsOk`, `KeyCircuit.lookupDegree`, and `Key.trailerOk` are written as plain
   structural recursion (eliminating `Id.run do` / `for` / `let mut` / `Range.forIn'.loop`).
6. All field, extension, challenger, BLAKE3, Merkle, FRI, and STARK loops are monomorphized and
   first-order (zero typeclass dictionaries or closure dispatchers).
7. Input is framed as a single `ByteArray` (`[u32 vkLen][vk][u32 claimsLen][claims][u32 compactLen][compact]`),
   avoiding any `String` argument.

`verifyEp1BalancedCompiled_eq` (in `Ix.Cert.MultiStark.OuterCompiled.ProofsStark`) proves exact semantic equality against
`OuterCompact.outerAccepts false "balanced"` for every input `ByteArray`, with standard axioms only. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Section 1: Basic Structural-Recursion Primitives -/

/-- Bounded-fuel `Nat.log2` (exact for all `n < 2^64`). -/
def natLog2Fuel : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, x, acc => if x ≤ 1 then acc else natLog2Fuel fuel (x / 2) (acc + 1)

def natLog2 (n : Nat) : Nat := natLog2Fuel 64 n 0

/-- Bounded-fuel `Nat.nextPowerOfTwo` (exact for all `n ≤ 2^64`). -/
def nextPow2Fuel : Nat → Nat → Nat → Nat
  | 0, _, p => p
  | fuel + 1, n, p => if n ≤ p then p else nextPow2Fuel fuel n (p * 2)

def nextPow2 (n : Nat) : Nat := nextPow2Fuel 64 n 1

/-- Append `rem` bytes from `b` starting at offset `i` onto `acc` using only grounded
`Array` primitives (`push`, `size`, `getD`). -/
def appendBytesLoop (b : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | _, 0, acc => acc
  | i, rem + 1, acc => appendBytesLoop b (i + 1) rem (acc.push (b.data.getD i 0))

/-- Concatenate two `ByteArray`s using only grounded `Array` primitives. -/
@[inline] def appendBytes (a b : ByteArray) : ByteArray :=
  appendBytesLoop b 0 b.size a

/-- Extract `len` bytes from `bs` starting at offset `start` using only grounded `Array` primitives. -/
@[inline] def extractBytes (bs : ByteArray) (start len : Nat) : ByteArray :=
  appendBytesLoop bs start len (ByteArray.emptyWithCapacity len)

/-- Byte equality loop over `0 .. rem - 1`. -/
def bytesEqLoop (a b : ByteArray) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h1 : i < a.size then
      if h2 : i < b.size then
        if a.get i h1 == b.get i h2 then bytesEqLoop a b (i + 1) rem else false
      else false
    else false

/-- Exact byte-for-byte equality of two `ByteArray`s. -/
def bytesEq (a b : ByteArray) : Bool :=
  if a.size == b.size then bytesEqLoop a b 0 a.size else false

/-- Byte at index `i`, or `0` past the end. -/
@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b.get i h else 0

/-- 32-bit little-endian word from `b` at byte offset `i`, zero-padded past the end. -/
@[inline] def word32At (b : ByteArray) (i : Nat) : UInt32 :=
  (byteAt b i).toUInt32 ||| ((byteAt b (i + 1)).toUInt32 <<< 8) |||
    ((byteAt b (i + 2)).toUInt32 <<< 16) ||| ((byteAt b (i + 3)).toUInt32 <<< 24)

/-- Append one `UInt32` in little-endian byte order. -/
@[inline] def pushU32W (buf : ByteArray) (w : UInt32) : ByteArray :=
  (((buf.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

/-- Append one byte (`n % 256`). -/
@[inline] def pushU8 (buf : ByteArray) (n : Nat) : ByteArray :=
  buf.push (UInt8.ofNat n)

/-- Append two little-endian bytes of `n`. -/
@[inline] def pushU16 (buf : ByteArray) (n : Nat) : ByteArray :=
  (buf.push (UInt8.ofNat n)).push (UInt8.ofNat (n / 256))

/-- Append four little-endian bytes of `n` (`n < 2^32`). -/
@[inline] def pushU32 (buf : ByteArray) (n : Nat) : ByteArray :=
  pushU32W buf (UInt32.ofNat n)

/-- Append eight little-endian bytes of a small `Nat` (`n < 2^63`). -/
@[inline] def pushU64Nat (buf : ByteArray) (n : Nat) : ByteArray :=
  pushU32W (pushU32W buf (UInt32.ofNat n)) (UInt32.ofNat (n >>> 32))

/-- Exact structural equality of two 32-byte digests. -/
@[inline] def digestBeq (a b : Digest) : Bool :=
  a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3 &&
  a.w4 == b.w4 && a.w5 == b.w5 && a.w6 == b.w6 && a.w7 == b.w7

/-- Append a 32-byte digest in little-endian word order. -/
def pushDigest (buf : ByteArray) (d : Digest) : ByteArray :=
  pushU32W (pushU32W (pushU32W (pushU32W
    (pushU32W (pushU32W (pushU32W (pushU32W buf d.w0) d.w1) d.w2) d.w3)
    d.w4) d.w5) d.w6) d.w7

/-- Convert a 32-byte digest into a 32-byte `ByteArray`. -/
def digestToBytes (d : Digest) : ByteArray :=
  pushDigest (ByteArray.emptyWithCapacity 32) d

/-- Replicate `Bool` into an `Array Bool` of length `n` via structural recursion. -/
def repBoolLoop : Nat → Bool → Array Bool → Array Bool
  | 0, _, acc => acc
  | n + 1, v, acc => repBoolLoop n v (acc.push v)

def replicateBool (n : Nat) (v : Bool) : Array Bool :=
  repBoolLoop n v (Array.emptyWithCapacity n)

/-! ## Section 2: `F32` (2×`UInt32` Goldilocks) and `E32` (Cubic Extension `X^3 - X - 1`) -/

/-- Goldilocks field element stored directly as a single raw 64-bit word (`< p = 2^64 - 2^32 + 1`).
Eliminates the legacy `(lo, hi : UInt32)` split-word `checked64` workaround (`W2` deletion). -/
structure F32 where
  val : UInt64
  deriving DecidableEq, Inhabited

namespace F32

/-- Compatibility low-32-bit view of a raw 64-bit `F32` word. -/
@[inline] def lo (a : F32) : UInt32 := a.val.toUInt32

/-- Compatibility high-32-bit view of a raw 64-bit `F32` word. -/
@[inline] def hi (a : F32) : UInt32 := (a.val >>> 32).toUInt32

def zero : F32 := ⟨0⟩
def one : F32 := ⟨1⟩
def generator : F32 := ⟨7⟩

@[inline] def beq (a b : F32) : Bool :=
  a.val == b.val

/-- Canonical deserialization from two 32-bit words (`< p = 2^64 - 2^32 + 1`) into raw `UInt64`. -/
@[inline] def ofCanonical? (lo hi : UInt32) : Option F32 :=
  if hi == 0xFFFFFFFF && lo != 0 then none
  else some ⟨lo.toUInt64 ||| (hi.toUInt64 <<< 32)⟩

/-- Reduce a raw `UInt64` modulo `p = 2^64 - 2^32 + 1`. -/
@[inline] def ofU64 (x : UInt64) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  ⟨if x < p64 then x else x - p64⟩

def add (a b : F32) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  let nb : UInt64 := p64 - b.val
  ofU64 (if nb ≤ a.val then a.val - nb else a.val + b.val)

def sub (a b : F32) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  ofU64 (if b.val ≤ a.val then a.val - b.val else a.val + (p64 - b.val))

def neg (a : F32) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  ofU64 (p64 - a.val)

def mul (a b : F32) : F32 :=
  let eps : UInt64 := 0xFFFFFFFF
  let a0 : UInt64 := a.val &&& eps
  let a1 : UInt64 := a.val >>> 32
  let b0 : UInt64 := b.val &&& eps
  let b1 : UInt64 := b.val >>> 32
  let mid : UInt64 := a0 * b1 + ((a0 * b0) >>> 32)
  let mid2 : UInt64 := a1 * b0 + (mid &&& eps)
  let hi : UInt64 := a1 * b1 + (mid >>> 32) + (mid2 >>> 32)
  let lo : UInt64 := a.val * b.val
  let hh : UInt64 := hi >>> 32
  let hl : UInt64 := hi &&& eps
  let t0 : UInt64 := if lo < hh then lo - hh - eps else lo - hh
  let t1 : UInt64 := hl * eps
  let t2 : UInt64 := t0 + t1
  ofU64 (if t2 < t1 then t2 + eps else t2)

/-- Bounded-fuel extended Euclidean inverse on raw `UInt64` registers (128 steps; Lamé's
theorem guarantees termination in at most 93 steps for all inputs `< 2^64`). -/
def invLoop : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Bool → F32
  | 0, _, _, _, _, _ => ⟨0⟩
  | fuel + 1, r0, r1, t0, t1, odd =>
    let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
    if r1 ≤ 1 then
      if r1 == 1 then
        ofU64 (if odd then p64 - t1 else t1)
      else ⟨0⟩
    else
      invLoop fuel r1 (r0 % r1) t1 (t0 + (r0 / r1) * t1) (!odd)

def inv (a : F32) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  invLoop 128 p64 a.val 0 1 false

/-- Append the 8 little-endian bytes of `a`. -/
@[inline] def pushBytes (buf : ByteArray) (a : F32) : ByteArray :=
  pushU32W (pushU32W buf a.lo) a.hi

/-- Two-adic generators of Goldilocks for `bits ≤ 32`, stored directly as raw `UInt64` values. -/
def twoAdicGenerator : Nat → F32
  | 0  => ⟨0x0000000000000001⟩
  | 1  => ⟨0xffffffff00000000⟩
  | 2  => ⟨0x0001000000000000⟩
  | 3  => ⟨0xfffffffeff000001⟩
  | 4  => ⟨0xefffffff00000001⟩
  | 5  => ⟨0x00003fffffffc000⟩
  | 6  => ⟨0x0000008000000000⟩
  | 7  => ⟨0xf80007ff08000001⟩
  | 8  => ⟨0xbf79143ce60ca966⟩
  | 9  => ⟨0x1905d02a5c411f4e⟩
  | 10 => ⟨0x9d8f2ad78bfed972⟩
  | 11 => ⟨0x0653b4801da1c8cf⟩
  | 12 => ⟨0xf2c35199959dfcb6⟩
  | 13 => ⟨0x1544ef2335d17997⟩
  | 14 => ⟨0xe0ee099310bba1e2⟩
  | 15 => ⟨0xf6b2cffe2306baac⟩
  | 16 => ⟨0x54df9630bf79450e⟩
  | 17 => ⟨0xabd0a6e8aa3d8a0e⟩
  | 18 => ⟨0x81281a7b05f9beac⟩
  | 19 => ⟨0xfbd41c6b8caa3302⟩
  | 20 => ⟨0x30ba2ecd5e93e76d⟩
  | 21 => ⟨0xf502aef532322654⟩
  | 22 => ⟨0x4b2a18ade67246b5⟩
  | 23 => ⟨0xea9d5a1336fbc98b⟩
  | 24 => ⟨0x86cdcc31c307e171⟩
  | 25 => ⟨0x4bbaf5976ecfefd8⟩
  | 26 => ⟨0xed41d05b78d6e286⟩
  | 27 => ⟨0x10d78dd8915a171d⟩
  | 28 => ⟨0x59049500004a4485⟩
  | 29 => ⟨0xdfa8c93ba46d2666⟩
  | 30 => ⟨0x7e9bd009b86a0845⟩
  | 31 => ⟨0x400a7f755588e659⟩
  | 32 => ⟨0x185629dcda58878c⟩
  | _  => ⟨0⟩

def powBits (x : F32) : Nat → Nat → F32
  | 0, _ => one
  | bits + 1, n =>
    let half := powBits x bits (n / 2)
    let sq := mul half half
    if n % 2 == 0 then sq else mul sq x

def pow (x : F32) (n : Nat) : F32 :=
  powBits x (natLog2 n + 1) n

def ofNatBits : Nat → Nat → F32
  | 0, _ => zero
  | bits + 1, n =>
    let half := ofNatBits bits (n / 2)
    let dbl := add half half
    if n % 2 == 0 then dbl else add dbl one

def ofNat (n : Nat) : F32 :=
  ofNatBits (natLog2 n + 1) n

end F32

/-- Cubic trinomial extension `Goldilocks[X] / (X^3 - X - 1)` over `F32`. -/
structure E32 where
  c0 : F32
  c1 : F32
  c2 : F32
  deriving DecidableEq, Inhabited

namespace E32

def zero : E32 := ⟨F32.zero, F32.zero, F32.zero⟩
def one : E32 := ⟨F32.one, F32.zero, F32.zero⟩

@[inline] def beq (a b : E32) : Bool :=
  F32.beq a.c0 b.c0 && F32.beq a.c1 b.c1 && F32.beq a.c2 b.c2

@[inline] def embed (a : F32) : E32 := ⟨a, F32.zero, F32.zero⟩

def add (a b : E32) : E32 :=
  ⟨F32.add a.c0 b.c0, F32.add a.c1 b.c1, F32.add a.c2 b.c2⟩

def sub (a b : E32) : E32 :=
  ⟨F32.sub a.c0 b.c0, F32.sub a.c1 b.c1, F32.sub a.c2 b.c2⟩

def neg (a : E32) : E32 :=
  ⟨F32.neg a.c0, F32.neg a.c1, F32.neg a.c2⟩

def mul (a b : E32) : E32 :=
  let p0 := F32.mul a.c0 b.c0
  let p1 := F32.mul a.c1 b.c1
  let p2 := F32.mul a.c2 b.c2
  let p01 := F32.sub (F32.mul (F32.add a.c0 a.c1) (F32.add b.c0 b.c1)) (F32.add p0 p1)
  let p02 := F32.sub (F32.mul (F32.add a.c0 a.c2) (F32.add b.c0 b.c2)) (F32.add p0 p2)
  let p12 := F32.sub (F32.mul (F32.add a.c1 a.c2) (F32.add b.c1 b.c2)) (F32.add p1 p2)
  ⟨F32.add p0 p12, F32.add (F32.add p01 p12) p2, F32.add (F32.add p02 p1) p2⟩

def adjugate (a : E32) : E32 :=
  let a02 := F32.add a.c0 a.c2
  let s0 := F32.sub (F32.mul a02 a02) (F32.mul a.c1 (F32.add a.c1 a.c2))
  let s1 := F32.sub (F32.mul a.c2 a.c2) (F32.mul a.c0 a.c1)
  let s2 := F32.sub (F32.mul a.c1 a.c1) (F32.mul a.c2 a02)
  ⟨s0, s1, s2⟩

def inv (a : E32) : E32 :=
  let adj := adjugate a
  let n := F32.add (F32.add (F32.mul a.c0 adj.c0) (F32.mul a.c2 adj.c1)) (F32.mul a.c1 adj.c2)
  if F32.beq n F32.zero then zero
  else
    let invN := F32.inv n
    ⟨F32.mul adj.c0 invN, F32.mul adj.c1 invN, F32.mul adj.c2 invN⟩

def pushBytes (buf : ByteArray) (a : E32) : ByteArray :=
  F32.pushBytes (F32.pushBytes (F32.pushBytes buf a.c0) a.c1) a.c2

def powTwo (x : E32) : Nat → E32
  | 0 => x
  | k + 1 =>
    let y := powTwo x k
    mul y y

end E32

/-! ## Section 3: Defunctionalized Pure-`UInt32` BLAKE3 (`v6` Domains) -/

/-- Defunctionalized BLAKE3 block source (avoids closure arguments in Merkle & transcript hashing). -/
inductive B3Src where
  | bytes (bs : ByteArray)
  | f32Row (row : Array F32)
  | e32Row (row : Array E32)

/-- BLAKE3 pending compression node with `UInt32` counter halves (zero `UInt64` in heap). -/
structure B3Node where
  cv : Digest
  block : Blake3.Block
  counterLo : UInt32
  counterHi : UInt32
  blockLen : UInt32
  flags : UInt32

@[inline] def b3F32Word (row : Array F32) (i : Nat) : F32 :=
  if h : i < row.size then row[i] else F32.zero

@[inline] def b3E32Word (row : Array E32) (k : Nat) : F32 :=
  let idx := k / 3
  if h : idx < row.size then
    let e := row[idx]
    match k % 3 with
    | 0 => e.c0
    | 1 => e.c1
    | _ => e.c2
  else F32.zero

def b3BlockOf : B3Src → Nat → Blake3.Block
  | .bytes bs, i =>
    let base := 64 * i
    ⟨word32At bs base, word32At bs (base + 4), word32At bs (base + 8), word32At bs (base + 12),
     word32At bs (base + 16), word32At bs (base + 20), word32At bs (base + 24), word32At bs (base + 28),
     word32At bs (base + 32), word32At bs (base + 36), word32At bs (base + 40), word32At bs (base + 44),
     word32At bs (base + 48), word32At bs (base + 52), word32At bs (base + 56), word32At bs (base + 60)⟩
  | .f32Row row, i =>
    let j := 8 * i
    let e0 := b3F32Word row j
    let e1 := b3F32Word row (j + 1)
    let e2 := b3F32Word row (j + 2)
    let e3 := b3F32Word row (j + 3)
    let e4 := b3F32Word row (j + 4)
    let e5 := b3F32Word row (j + 5)
    let e6 := b3F32Word row (j + 6)
    let e7 := b3F32Word row (j + 7)
    ⟨e0.lo, e0.hi, e1.lo, e1.hi, e2.lo, e2.hi, e3.lo, e3.hi,
     e4.lo, e4.hi, e5.lo, e5.hi, e6.lo, e6.hi, e7.lo, e7.hi⟩
  | .e32Row row, i =>
    let j := 8 * i
    let e0 := b3E32Word row j
    let e1 := b3E32Word row (j + 1)
    let e2 := b3E32Word row (j + 2)
    let e3 := b3E32Word row (j + 3)
    let e4 := b3E32Word row (j + 4)
    let e5 := b3E32Word row (j + 5)
    let e6 := b3E32Word row (j + 6)
    let e7 := b3E32Word row (j + 7)
    ⟨e0.lo, e0.hi, e1.lo, e1.hi, e2.lo, e2.hi, e3.lo, e3.hi,
     e4.lo, e4.hi, e5.lo, e5.hi, e6.lo, e6.hi, e7.lo, e7.hi⟩

def b3Compress (cv : Digest) (m : Blake3.Block) (counterLo counterHi blockLen flags : UInt32) : Digest :=
  let s := Blake3.rounds 7
    ⟨cv.w0, cv.w1, cv.w2, cv.w3, cv.w4, cv.w5, cv.w6, cv.w7,
     0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
     counterLo, counterHi, blockLen, flags⟩ m
  ⟨s.v0 ^^^ s.v8, s.v1 ^^^ s.v9, s.v2 ^^^ s.v10, s.v3 ^^^ s.v11,
   s.v4 ^^^ s.v12, s.v5 ^^^ s.v13, s.v6 ^^^ s.v14, s.v7 ^^^ s.v15⟩

@[inline] def b3ChainingValue (n : B3Node) : Digest :=
  b3Compress n.cv n.block n.counterLo n.counterHi n.blockLen n.flags

@[inline] def b3RootDigest (n : B3Node) : Digest :=
  b3Compress n.cv n.block n.counterLo n.counterHi n.blockLen (n.flags ||| 8)

@[inline] def b3ParentNode (key : Digest) (flags : UInt32) (left right : Digest) : B3Node :=
  { cv := key, block := Blake3.pairBlock left right, counterLo := 0, counterHi := 0,
    blockLen := 64, flags := 4 ||| flags }

def b3ChainBlocks (flags : UInt32) (src : B3Src) (first : Nat) (cLo cHi : UInt32) :
    Nat → Nat → Digest → Digest
  | 0, _, cv => cv
  | count + 1, j, cv =>
    b3ChainBlocks flags src first cLo cHi count (j + 1)
      (b3Compress cv (b3BlockOf src (first + j)) cLo cHi 64 (flags ||| if j == 0 then 1 else 0))

def b3ChunkNode (key : Digest) (flags : UInt32) (len : Nat) (src : B3Src) (chunk : Nat) : B3Node :=
  let chunkLen := min 1024 (len - 1024 * chunk)
  let blocks := max 1 ((chunkLen + 63) / 64)
  let cLo : UInt32 := chunk.toUInt32
  let cHi : UInt32 := (chunk >>> 32).toUInt32
  { cv := b3ChainBlocks flags src (16 * chunk) cLo cHi (blocks - 1) 0 key
    block := b3BlockOf src (16 * chunk + (blocks - 1))
    counterLo := cLo
    counterHi := cHi
    blockLen := (chunkLen - 64 * (blocks - 1)).toUInt32
    flags := flags ||| if blocks == 1 then 3 else 2 }

def b3PushChunk (key : Digest) (flags : UInt32) : List Digest → Digest → Nat → List Digest
  | [], cv, _ => [cv]
  | top :: stack, cv, total =>
    if total % 2 == 0 then
      b3PushChunk key flags stack (b3ChainingValue (b3ParentNode key flags top cv)) (total / 2)
    else cv :: top :: stack

def b3PushChunks (key : Digest) (flags : UInt32) (len : Nat) (src : B3Src) :
    Nat → Nat → List Digest → List Digest
  | 0, _, stack => stack
  | count + 1, chunk, stack =>
    b3PushChunks key flags len src count (chunk + 1)
      (b3PushChunk key flags stack (b3ChainingValue (b3ChunkNode key flags len src chunk)) (chunk + 1))

def b3Finish (key : Digest) (flags : UInt32) : List Digest → B3Node → B3Node
  | [], node => node
  | top :: stack, node => b3Finish key flags stack (b3ParentNode key flags top (b3ChainingValue node))

def b3HashWith (key : Digest) (flags : UInt32) (len : Nat) (src : B3Src) : Digest :=
  let chunks := max 1 ((len + 1023) / 1024)
  b3RootDigest (b3Finish key flags
    (b3PushChunks key flags len src (chunks - 1) 0 [])
    (b3ChunkNode key flags len src (chunks - 1)))

/-- Single-block 2-to-1 compression under `v6MerkleCompressKey` and `flagDeriveKeyMaterial`. -/
def b3CompressMerklePair (left right : Digest) : Digest :=
  b3Compress v6MerkleCompressKey (Blake3.pairBlock left right) 0 0 64 75

/-- Hash a `ByteArray` under `v6VkKey` (`derive_key("multi-stark/v6/vk")`). -/
def b3HashVk (bs : ByteArray) : Digest :=
  b3HashWith v6VkKey 64 bs.size (.bytes bs)

/-- Hash a `ByteArray` under `v6TranscriptSingleKey` (`derive_key("multi-stark/v6/transcript/single")`). -/
def b3HashTranscriptSingle (bs : ByteArray) : ByteArray :=
  digestToBytes (b3HashWith v6TranscriptSingleKey 64 bs.size (.bytes bs))

/-- Hash a base-field Merkle leaf row under `v6MerkleLeafKey`. -/
def b3HashLeafF32 (row : Array F32) : Digest :=
  b3HashWith v6MerkleLeafKey 64 (8 * row.size) (.f32Row row)

/-- Hash a cubic-extension Merkle leaf row under `v6MerkleLeafKey`. -/
def b3HashLeafE32 (row : Array E32) : Digest :=
  b3HashWith v6MerkleLeafKey 64 (24 * row.size) (.e32Row row)

/-! ## Section 4: Indexed `ByteArray` Wire Decoders & Encoders (Key, Claims, Compact Proof) -/

structure KeyCircuit32 where
  mainWidth : Nat
  preprocessedWidth : Nat
  preprocessedHeight : Nat
  maxConstraintDegree : Nat
  lookupGroupSize : Nat
  lookupPrefixLen : Nat
  graph : Graph F32
  deriving Inhabited

structure Key32 where
  vkDigest : Digest
  params : KeyParams
  circuits : Array KeyCircuit32
  preprocessedCommit : Option (Array Digest)
  preprocessedIndices : Array (Option Nat)
  deriving Inhabited

/-- 2D matrix of `F32` rows wrapped in a 1-field structure so nested arrays stay ≤ 2D for `SrcShape`. -/
structure MatF32 where
  rows : Array (Array F32)
  deriving Inhabited

def MatF32.empty : MatF32 := ⟨#[]⟩

/-- 2D matrix of `E32` rows wrapped in a 1-field structure so nested arrays stay ≤ 2D for `SrcShape`. -/
structure MatE32 where
  rows : Array (Array E32)
  deriving Inhabited

def MatE32.empty : MatE32 := ⟨#[]⟩

/-- Monomorphic `BatchOpening` using `Array MatF32` (≤ 2D arrays). -/
structure BatchOpening32 where
  openedValues : Array MatF32
  openingProof : PrunedPaths Digest

/-- Monomorphic `FriProof` using `Array BatchOpening32` (≤ 2D arrays). -/
structure FriProof32 where
  commitPhaseCommits : Array Digest
  commitPhaseOpenings : Array (CommitPhaseStep E32 (PrunedPaths Digest))
  commitPowWitnesses : Array F32
  queryPowWitness : F32
  finalPoly : Array E32
  inputOpenings : Array BatchOpening32

/-- Monomorphic `Proof` using `Array MatE32` and `FriProof32` (≤ 2D arrays). -/
structure ShardProof32 where
  active : Array Bool
  stage1Commit : Digest
  stage2Commit : Digest
  quotientCommit : Digest
  intermediateAccumulators : Array E32
  logDegrees : Array Nat
  quotientOpened : Array MatE32
  preprocessedOpened : Array MatE32
  stage1Opened : Array MatE32
  stage2Opened : Array MatE32
  openingProof : FriProof32

/-- Structural `List.getD` on `List Nat` without `GetElem?` / `panicWithPosWithDecl`. -/
def listGetDNat : List Nat → Nat → Nat → Nat
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetDNat xs n d

/-- Structural `List.getD` on `ClaimShape` (`List (List MatrixShape)`). -/
def listGetDMatShapes : List (List MatrixShape) → Nat → List MatrixShape → List MatrixShape
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetDMatShapes xs n d

/-- Structural `List.getD` on `List (Array E32)`. -/
def listGetDE32Arr : List (Array E32) → Nat → Array E32 → Array E32
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetDE32Arr xs n d

/-- Grounded `Array.toList` for `Array Dimensions` using only `Array.size` and `Array.getInternal`. -/
def arrayToListDimsRev (xs : Array Dimensions) : Nat → List Dimensions → List Dimensions
  | 0, acc => acc
  | rem + 1, acc =>
    if h : rem < xs.size then arrayToListDimsRev xs rem (xs[rem] :: acc)
    else arrayToListDimsRev xs rem acc

@[inline] def arrayToListDims (xs : Array Dimensions) : List Dimensions :=
  arrayToListDimsRev xs xs.size []

/-- Grounded `Array.toList` for `Array Digest` using only `Array.size` and `Array.getInternal`. -/
def arrayToListDigestRev (xs : Array Digest) : Nat → List Digest → List Digest
  | 0, acc => acc
  | rem + 1, acc =>
    if h : rem < xs.size then arrayToListDigestRev xs rem (xs[rem] :: acc)
    else arrayToListDigestRev xs rem acc

@[inline] def arrayToListDigest (xs : Array Digest) : List Digest :=
  arrayToListDigestRev xs xs.size []

/-- Grounded `Array.toList` for `Array (Array F32)` using only `Array.size` and `Array.getInternal`. -/
def arrayToListF32RowsRev (xs : Array (Array F32)) : Nat → List (Array F32) → List (Array F32)
  | 0, acc => acc
  | rem + 1, acc =>
    if h : rem < xs.size then arrayToListF32RowsRev xs rem (xs[rem] :: acc)
    else arrayToListF32RowsRev xs rem acc

@[inline] def arrayToListF32Rows (xs : Array (Array F32)) : List (Array F32) :=
  arrayToListF32RowsRev xs xs.size []

/-- Grounded `Array.toList` for `Array (Array E32)` using only `Array.size` and `Array.getInternal`. -/
def arrayToListE32RowsRev (xs : Array (Array E32)) : Nat → List (Array E32) → List (Array E32)
  | 0, acc => acc
  | rem + 1, acc =>
    if h : rem < xs.size then arrayToListE32RowsRev xs rem (xs[rem] :: acc)
    else arrayToListE32RowsRev xs rem acc

@[inline] def arrayToListE32Rows (xs : Array (Array E32)) : List (Array E32) :=
  arrayToListE32RowsRev xs xs.size []

/-- Exact key parameters admitted by `OuterCompact.outerAccepts false "balanced"`. -/
def balancedKeyParams : KeyParams where
  logBlowup := 4
  capHeight := 0
  logFinalPolyLen := 8
  maxLogArity := 3
  numQueries := 58
  commitPowBits := 0
  queryPowBits := 28
  stage1Pinning := false

@[inline] def keyParamsBeq (a b : KeyParams) : Bool :=
  a.logBlowup == b.logBlowup && a.capHeight == b.capHeight &&
  a.logFinalPolyLen == b.logFinalPolyLen && a.maxLogArity == b.maxLogArity &&
  a.numQueries == b.numQueries && a.commitPowBits == b.commitPowBits &&
  a.queryPowBits == b.queryPowBits && a.stage1Pinning == b.stage1Pinning

@[inline] def readU8 (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if h : pos < bs.size then some ((bs.get pos h).toNat, pos + 1) else none

@[inline] def readU16 (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  if h : pos + 1 < bs.size then
    let b0 := (bs.get pos (Nat.lt_of_succ_lt h)).toNat
    let b1 := (bs.get (pos + 1) h).toNat
    some (b0 + 256 * b1, pos + 2)
  else none

@[inline] def readU32W (bs : ByteArray) (pos : Nat) : Option (UInt32 × Nat) :=
  if h : pos + 3 < bs.size then
    let b0 := (bs.get pos (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h)))).toUInt32
    let b1 := (bs.get (pos + 1) (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h))).toUInt32
    let b2 := (bs.get (pos + 2) (Nat.lt_of_succ_lt h)).toUInt32
    let b3 := (bs.get (pos + 3) h).toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24), pos + 4)
  else none

@[inline] def readU32 (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  match readU32W bs pos with
  | some (w, p) => some (w.toNat, p)
  | none => none

/-- Read a bincode `u64` vector length whose elements each consume at least 1 byte,
failing immediately if the length exceeds the remaining byte count `bs.size - (pos + 8)`.
For any `bs.size < 2^63`, the returned `Nat` is guaranteed `< 2^63`. -/
def readVecLen (bs : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  match readU32W bs pos with
  | none => none
  | some (lo, p1) =>
    match readU32W bs p1 with
    | none => none
    | some (hi, p2) =>
      let rem := bs.size - p2
      let remHi := rem / 4294967296
      let remLo := rem % 4294967296
      if hi.toNat > remHi then none
      else if hi.toNat == remHi && lo.toNat > remLo then none
      else some (lo.toNat + 4294967296 * hi.toNat, p2)

@[inline] def readF32 (bs : ByteArray) (pos : Nat) : Option (F32 × Nat) :=
  match readU32W bs pos with
  | none => none
  | some (lo, p1) =>
    match readU32W bs p1 with
    | none => none
    | some (hi, p2) =>
      match F32.ofCanonical? lo hi with
      | some f => some (f, p2)
      | none => none

@[inline] def readE32 (bs : ByteArray) (pos : Nat) : Option (E32 × Nat) :=
  match readF32 bs pos with
  | none => none
  | some (c0, p1) =>
    match readF32 bs p1 with
    | none => none
    | some (c1, p2) =>
      match readF32 bs p2 with
      | none => none
      | some (c2, p3) => some (⟨c0, c1, c2⟩, p3)

def readDigest (bs : ByteArray) (pos : Nat) : Option (Digest × Nat) :=
  if pos + 32 ≤ bs.size then
    some (⟨word32At bs pos, word32At bs (pos + 4), word32At bs (pos + 8), word32At bs (pos + 12),
           word32At bs (pos + 16), word32At bs (pos + 20), word32At bs (pos + 24), word32At bs (pos + 28)⟩,
          pos + 32)
  else none

def readManyU8 (bs : ByteArray) : Nat → Nat → Array Nat → Option (Array Nat × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readU8 bs pos with
    | some (v, p) => readManyU8 bs n p (acc.push v)
    | none => none

def readManyU16 (bs : ByteArray) : Nat → Nat → Array Nat → Option (Array Nat × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readU16 bs pos with
    | some (v, p) => readManyU16 bs n p (acc.push v)
    | none => none

def readManyF32 (bs : ByteArray) : Nat → Nat → Array F32 → Option (Array F32 × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readF32 bs pos with
    | some (v, p) => readManyF32 bs n p (acc.push v)
    | none => none

def readManyE32 (bs : ByteArray) : Nat → Nat → Array E32 → Option (Array E32 × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readE32 bs pos with
    | some (v, p) => readManyE32 bs n p (acc.push v)
    | none => none

def readManyDigest (bs : ByteArray) : Nat → Nat → Array Digest → Option (Array Digest × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readDigest bs pos with
    | some (v, p) => readManyDigest bs n p (acc.push v)
    | none => none

/-! ### Claims Decoder -/

def readClaimVec (bs : ByteArray) : Nat → Nat → Array (Array F32) → Option (Array (Array F32) × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readVecLen bs pos with
    | none => none
    | some (m, p1) =>
      if m * 8 > bs.size - p1 then none
      else
        match readManyF32 bs m p1 (Array.emptyWithCapacity m) with
        | some (c, p2) => readClaimVec bs n p2 (acc.push c)
        | none => none

def decodeClaims32 (bs : ByteArray) : Option (Array (Array F32)) :=
  match readVecLen bs 0 with
  | none => none
  | some (n, p1) =>
    if n * 8 > bs.size - p1 then none
    else
      match readClaimVec bs n p1 (Array.emptyWithCapacity n) with
      | some (cs, p2) => if p2 == bs.size then some cs else none
      | none => none

/-! ### Key Decoder & Structural Validation -/

def readNode32 (bs : ByteArray) (pos : Nat) : Option (Node F32 × Nat) :=
  match readU8 bs pos with
  | none => none
  | some (tag, p1) =>
    if tag == 0 then
      match readU16 bs p1 with
      | some (v, p2) => some (.const ⟨UInt64.ofNat v⟩, p2)
      | none => none
    else if tag == 1 then
      match readU32W bs p1 with
      | none => none
      | some (lo, p2) =>
        match readU32W bs p2 with
        | none => none
        | some (hi, p3) =>
          if hi == 0 && lo < 65536 then none
          else
            match F32.ofCanonical? lo hi with
            | some a => some (.const a, p3)
            | none => none
    else if tag == 2 then
      match readU8 bs p1 with
      | some (i, p2) => some (.pub i, p2)
      | none => none
    else if tag == 3 then some (.isFirstRow, p1)
    else if tag == 4 then some (.isLastRow, p1)
    else if tag == 5 then some (.isTransition, p1)
    else if tag == 6 then
      match readU16 bs p1 with
      | none => none
      | some (a, p2) =>
        match readU16 bs p2 with
        | some (b, p3) => some (.add a b, p3)
        | none => none
    else if tag == 7 then
      match readU16 bs p1 with
      | none => none
      | some (a, p2) =>
        match readU16 bs p2 with
        | some (b, p3) => some (.sub a b, p3)
        | none => none
    else if tag == 8 then
      match readU16 bs p1 with
      | none => none
      | some (a, p2) =>
        match readU16 bs p2 with
        | some (b, p3) => some (.mul a b, p3)
        | none => none
    else if tag == 9 then
      match readU16 bs p1 with
      | some (a, p2) => some (.neg a, p2)
      | none => none
    else if 10 ≤ tag && tag ≤ 15 then
      match readU16 bs p1 with
      | none => none
      | some (col, p2) =>
        let code := tag - 10
        let src : Source :=
          match code / 2 with
          | 0 => .preprocessed
          | 1 => .main
          | _ => .stage2
        some (.var ⟨src, code % 2 == 1, col⟩, p2)
    else none

def readManyNode32 (bs : ByteArray) : Nat → Nat → Array (Node F32) → Option (Array (Node F32) × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readNode32 bs pos with
    | some (nd, p) => readManyNode32 bs n p (acc.push nd)
    | none => none

def readLookup32 (bs : ByteArray) (pos : Nat) : Option (Lookup × Nat) :=
  match readU16 bs pos with
  | none => none
  | some (mult, p1) =>
    match readU16 bs p1 with
    | none => none
    | some (n, p2) =>
      if n * 2 > bs.size - p2 then none
      else
        match readManyU16 bs n p2 (Array.emptyWithCapacity n) with
        | some (args, p3) => some ({ multiplicity := mult, args }, p3)
        | none => none

def readManyLookup32 (bs : ByteArray) : Nat → Nat → Array Lookup → Option (Array Lookup × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readLookup32 bs pos with
    | some (l, p) => readManyLookup32 bs n p (acc.push l)
    | none => none

def readKeyCircuit32 (bs : ByteArray) (pos : Nat) : Option (KeyCircuit32 × Nat) :=
  match readU16 bs pos with
  | none => none
  | some (mainWidth, p1) =>
  match readU16 bs p1 with
  | none => none
  | some (preprocessedWidth, p2) =>
  match readU32 bs p2 with
  | none => none
  | some (preprocessedHeight, p3) =>
  match readU16 bs p3 with
  | none => none
  | some (maxConstraintDegree, p4) =>
  match readU8 bs p4 with
  | none => none
  | some (lookupGroupSize, p5) =>
  match readU16 bs p5 with
  | none => none
  | some (nodeCount, p6) =>
  match readU16 bs p6 with
  | none => none
  | some (lookupPrefixLen, p7) =>
    if nodeCount > bs.size - p7 then none
    else
      match readManyNode32 bs nodeCount p7 (Array.emptyWithCapacity nodeCount) with
      | none => none
      | some (nodes, p8) =>
      match readU16 bs p8 with
      | none => none
      | some (zeroCount, p9) =>
        if zeroCount * 2 > bs.size - p9 then none
        else
          match readManyU16 bs zeroCount p9 (Array.emptyWithCapacity zeroCount) with
          | none => none
          | some (zeros, p10) =>
          match readU16 bs p10 with
          | none => none
          | some (lookupCount, p11) =>
            if lookupCount * 4 > bs.size - p11 then none
            else
              match readManyLookup32 bs lookupCount p11 (Array.emptyWithCapacity lookupCount) with
              | none => none
              | some (lookups, p12) =>
                some (⟨mainWidth, preprocessedWidth, preprocessedHeight, maxConstraintDegree,
                       lookupGroupSize, lookupPrefixLen, ⟨nodes, zeros, lookups⟩⟩, p12)

def readManyKeyCircuit32 (bs : ByteArray) :
    Nat → Nat → Array KeyCircuit32 → Option (Array KeyCircuit32 × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readKeyCircuit32 bs pos with
    | some (c, p) => readManyKeyCircuit32 bs n p (acc.push c)
    | none => none

def readFlag16 (bs : ByteArray) (pos : Nat) : Option (Bool × Nat) :=
  match readU16 bs pos with
  | none => none
  | some (v, p) =>
    if v == 0 then some (false, p)
    else if v == 1 then some (true, p)
    else none

def readKeyParams32 (bs : ByteArray) (pos : Nat) : Option (KeyParams × Nat) :=
  match readU16 bs pos with
  | none => none
  | some (logBlowup, p1) =>
  match readU16 bs p1 with
  | none => none
  | some (capHeight, p2) =>
  match readU16 bs p2 with
  | none => none
  | some (logFinalPolyLen, p3) =>
  match readU16 bs p3 with
  | none => none
  | some (maxLogArity, p4) =>
  match readU16 bs p4 with
  | none => none
  | some (numQueries, p5) =>
  match readU16 bs p5 with
  | none => none
  | some (commitPowBits, p6) =>
  match readU16 bs p6 with
  | none => none
  | some (queryPowBits, p7) =>
  match readFlag16 bs p7 with
  | none => none
  | some (stage1Pinning, p8) =>
    some (⟨logBlowup, capHeight, logFinalPolyLen, maxLogArity, numQueries,
           commitPowBits, queryPowBits, stage1Pinning⟩, p8)

def readKeyCommit32 (bs : ByteArray) (pos : Nat) : Option (Option (Array Digest) × Nat) :=
  match readU8 bs pos with
  | none => none
  | some (tag, p1) =>
    if tag == 0 then some (none, p1)
    else if tag == 1 then
      match readU16 bs p1 with
      | none => none
      | some (n, p2) =>
        if n * 32 > bs.size - p2 then none
        else
          match readManyDigest bs n p2 (Array.emptyWithCapacity n) with
          | some (cap, p3) => some (some cap, p3)
          | none => none
    else none

def readManyPrepIndex32 (bs : ByteArray) :
    Nat → Nat → Array (Option Nat) → Option (Array (Option Nat) × Nat)
  | 0, pos, acc => some (acc, pos)
  | n + 1, pos, acc =>
    match readU16 bs pos with
    | none => none
    | some (v, p) =>
      let idx := if v == 65535 then none else some v
      readManyPrepIndex32 bs n p (acc.push idx)

def readKeyRaw32 (bs : ByteArray) : Option Key32 :=
  match readU16 bs 0 with
  | none => none
  | some (version, p1) =>
    if version != 7 then none else
    match readU16 bs p1 with
    | none => none
    | some (extDeg, p2) =>
      if extDeg != 3 then none else
      match readU16 bs p2 with
      | none => none
      | some (batching, p3) =>
        if batching != 1 then none else
        match readDigest bs p3 with
        | none => none
        | some (vkDigest, p4) =>
        match readKeyParams32 bs p4 with
        | none => none
        | some (params, p5) =>
        match readU16 bs p5 with
        | none => none
        | some (n, p6) =>
          if n * 19 > bs.size - p6 then none else
          match readManyKeyCircuit32 bs n p6 (Array.emptyWithCapacity n) with
          | none => none
          | some (circuits, p7) =>
          match readKeyCommit32 bs p7 with
          | none => none
          | some (preprocessedCommit, p8) =>
            if n * 2 > bs.size - p8 then none else
            match readManyPrepIndex32 bs n p8 (Array.emptyWithCapacity n) with
            | none => none
            | some (preprocessedIndices, p9) =>
              if p9 == bs.size then
                some ⟨vkDigest, params, circuits, preprocessedCommit, preprocessedIndices⟩
              else none

def KeyCircuit32.lookupGroups (c : KeyCircuit32) : Nat :=
  let k := max c.lookupGroupSize 1
  max ((c.graph.lookups.size + k - 1) / k) 1

def KeyCircuit32.stage2Width (c : KeyCircuit32) : Nat :=
  c.lookupGroups * 3

def KeyCircuit32.constraintCount (c : KeyCircuit32) : Nat :=
  c.graph.zeros.size + c.lookupGroups * 3

def KeyCircuit32.quotientDegree (c : KeyCircuit32) : Nat :=
  nextPow2 (max c.maxConstraintDegree 2 - 1)

def recomputeDegreesLoop (nodes : Array (Node F32)) :
    Nat → Nat → Array Nat → Option (Array Nat)
  | _, 0, degs => some degs
  | i, rem + 1, degs =>
    if h : i < nodes.size then
      let d? : Option Nat :=
        match nodes[i] with
        | .const _ | .pub _ | .isTransition => some 0
        | .var _ | .isFirstRow | .isLastRow => some 1
        | .add a b | .sub a b =>
          if ha : a < degs.size then
            if hb : b < degs.size then some (max degs[a] degs[b])
            else none
          else none
        | .mul a b =>
          if ha : a < degs.size then
            if hb : b < degs.size then
              let s := degs[a] + degs[b]
              if s ≤ 0xFFFFFFFF then some s else none
            else none
          else none
        | .neg a =>
          if ha : a < degs.size then some degs[a] else none
      match d? with
      | some d => recomputeDegreesLoop nodes (i + 1) rem (degs.push d)
      | none => none
    else some degs

def recomputeDegrees32 (nodes : Array (Node F32)) : Option (Array Nat) :=
  recomputeDegreesLoop nodes 0 nodes.size (Array.emptyWithCapacity nodes.size)

def nodeBoundsLoop (c : KeyCircuit32) (s2w : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < c.graph.nodes.size then
      let ok :=
        match c.graph.nodes[i] with
        | .pub idx => decide (idx < 12)
        | .var col =>
          let w :=
            match col.source with
            | .preprocessed => c.preprocessedWidth
            | .main => c.mainWidth
            | .stage2 => s2w
          decide (col.index < w)
        | _ => true
      if ok == true then nodeBoundsLoop c s2w (i + 1) rem else false
    else true

def allLtNatLoop (a : Array Nat) (bound : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < a.size then
      if a[i] < bound then allLtNatLoop a bound (i + 1) rem else false
    else true

def lookupsInPrefixLoop (lookups : Array Lookup) (pref : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < lookups.size then
      let l := lookups[i]
      if l.multiplicity < pref && allLtNatLoop l.args pref 0 l.args.size then
        lookupsInPrefixLoop lookups pref (i + 1) rem
      else false
    else true

/-- Structural-recursion replacement for `KeyCircuit.contextsOk` (prefix check). -/
def contextsPrefixLoop (nodes : Array (Node F32)) : Nat → Nat → Bool
  | _, 0 => true
  | id, rem + 1 =>
    let ok :=
      if h : id < nodes.size then
        match nodes[id] with
        | .pub _ | .isFirstRow | .isLastRow | .isTransition => false
        | .var col => col.source != .stage2
        | _ => true
      else true
    if ok then contextsPrefixLoop nodes (id + 1) rem else false

/-- Mark zero root nodes in the reachability array. -/
def markZerosLoop (zeros : Array Nat) : Nat → Nat → Array Bool → Array Bool
  | _, 0, reached => reached
  | i, rem + 1, reached =>
    if h : i < zeros.size then
      markZerosLoop zeros (i + 1) rem (reached.setIfInBounds zeros[i] true)
    else reached

/-- Backward reachability sweep checking no zero-reachable node reads a `.stage2` column. -/
def contextsBackLoop (nodes : Array (Node F32)) : Nat → Nat → Array Bool → Bool
  | _, 0, _ => true
  | i, rem + 1, reached =>
    let id := nodes.size - 1 - i
    if reached.getD id false then
      if h : id < nodes.size then
        match nodes[id] with
        | .var col =>
          if col.source == .stage2 then false
          else contextsBackLoop nodes (i + 1) rem reached
        | .add a b | .sub a b | .mul a b =>
          let r' := (reached.setIfInBounds a true).setIfInBounds b true
          contextsBackLoop nodes (i + 1) rem r'
        | .neg a =>
          contextsBackLoop nodes (i + 1) rem (reached.setIfInBounds a true)
        | _ => contextsBackLoop nodes (i + 1) rem reached
      else contextsBackLoop nodes (i + 1) rem reached
    else contextsBackLoop nodes (i + 1) rem reached

def contextsOk32 (c : KeyCircuit32) : Bool :=
  if contextsPrefixLoop c.graph.nodes 0 c.lookupPrefixLen then
    let r0 := replicateBool c.graph.nodes.size false
    let r1 := markZerosLoop c.graph.zeros 0 c.graph.zeros.size r0
    contextsBackLoop c.graph.nodes 0 c.graph.nodes.size r1
  else false

def maxDegOfIndices (degrees indices : Array Nat) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < indices.size then
      maxDegOfIndices degrees indices (i + 1) rem (max acc (degrees.getD indices[i] 0))
    else acc

/-- Structural-recursion replacement for `KeyCircuit.lookupDegree`. -/
def lookupGroupArgDegs (lookups : Array Lookup) (degrees : Array Nat) :
    Nat → Nat → Nat → Array Nat → Nat × Array Nat
  | _, 0, sum, argDegs => (sum, argDegs)
  | j, rem + 1, sum, argDegs =>
    let l := lookups.getD j default
    let md := maxDegOfIndices degrees l.args 0 l.args.size 0
    lookupGroupArgDegs lookups degrees (j + 1) rem (sum + md) (argDegs.push md)

def lookupGroupMultMax (lookups : Array Lookup) (degrees argDegs : Array Nat) (start sum : Nat) :
    Nat → Nat → Nat → Nat
  | _, 0, res => res
  | off, rem + 1, res =>
    let l := lookups.getD (start + off) default
    let cand := degrees.getD l.multiplicity 0 + (sum - argDegs.getD off 0)
    lookupGroupMultMax lookups degrees argDegs start sum (off + 1) rem (max res cand)

def lookupDegreeLoop (lookups : Array Lookup) (degrees : Array Nat) (k : Nat) :
    Nat → Nat → Nat → Nat
  | _, 0, res => res
  | g, rem + 1, res =>
    let start := g * k
    let stop := min (start + k) lookups.size
    let cnt := stop - start
    let (sum, argDegs) := lookupGroupArgDegs lookups degrees start cnt 0 (Array.emptyWithCapacity cnt)
    let res1 := max res (sum + 1)
    let res2 := lookupGroupMultMax lookups degrees argDegs start sum 0 cnt res1
    lookupDegreeLoop lookups degrees k (g + 1) rem res2

def lookupDegree32 (c : KeyCircuit32) (degrees : Array Nat) : Nat :=
  let k := max c.lookupGroupSize 1
  let numGroups := (c.graph.lookups.size + k - 1) / k
  lookupDegreeLoop c.graph.lookups degrees k 0 numGroups 1

/-- Capped degree sweep (`min cap`), preventing `Nat` overflow on adversarial keys while
preserving `< cap` exactness for `quotientFits`. -/
def sweepDegCappedLoop (cap dcol dsel : Nat) (nodes : Array (Node F32)) :
    Nat → Nat → Array Nat → Array Nat
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < nodes.size then
      let d :=
        match nodes[i] with
        | .const _ | .pub _ => 0
        | .var _ => min cap dcol
        | .isFirstRow | .isLastRow => min cap dsel
        | .isTransition => min cap 1
        | .add a b | .sub a b => max (buf.getD a 0) (buf.getD b 0)
        | .mul a b => min cap (buf.getD a 0 + buf.getD b 0)
        | .neg a => buf.getD a 0
      sweepDegCappedLoop cap dcol dsel nodes (i + 1) rem (buf.push d)
    else buf

def zerosUnderCap (degs zeros : Array Nat) (cap : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < zeros.size then
      if degs.getD zeros[i] 0 < cap then zerosUnderCap degs zeros cap (i + 1) rem else false
    else true

def lookupGroupSumCapped (degs : Array Nat) (lookups : Array Lookup) (cap : Nat) :
    Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | j, rem + 1, acc =>
    let l := lookups.getD j default
    let md := maxDegOfIndices degs l.args 0 l.args.size 0
    lookupGroupSumCapped degs lookups cap (j + 1) rem (min cap (acc + md))

def lookupGroupMultUnderCap (degs : Array Nat) (lookups : Array Lookup) (s cap : Nat) :
    Nat → Nat → Bool
  | _, 0 => true
  | j, rem + 1 =>
    let l := lookups.getD j default
    let md := maxDegOfIndices degs l.args 0 l.args.size 0
    if degs.getD l.multiplicity 0 + (s - md) < cap then
      lookupGroupMultUnderCap degs lookups s cap (j + 1) rem
    else false

def lookupGroupsFitLoop (degs : Array Nat) (lookups : Array Lookup) (n cap size : Nat) :
    Nat → Nat → Bool
  | _, 0 => true
  | j, rem + 1 =>
    let start := j * size
    let stop := min (start + size) lookups.size
    let cnt := stop - start
    let s := lookupGroupSumCapped degs lookups cap start cnt 0
    if s + (n - 1) < cap && lookupGroupMultUnderCap degs lookups s cap start cnt then
      lookupGroupsFitLoop degs lookups n cap size (j + 1) rem
    else false

def quotientFitsAt32 (g : Graph F32) (quotientDegree groupSize k : Nat) : Bool :=
  let n := 2 ^ k
  let cap := (quotientDegree + 1) * n
  let degs := sweepDegCappedLoop cap (n - 1) (n - 1) g.nodes 0 g.nodes.size
    (Array.emptyWithCapacity g.nodes.size)
  let size := max groupSize 1
  let groups := max ((g.lookups.size + (size - 1)) / size) 1
  zerosUnderCap degs g.zeros cap 0 g.zeros.size &&
    lookupGroupsFitLoop degs g.lookups n cap size 0 groups

def quotientFitsLoop32 (g : Graph F32) (quotientDegree groupSize : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | k, rem + 1 =>
    if quotientFitsAt32 g quotientDegree groupSize k then
      quotientFitsLoop32 g quotientDegree groupSize (k + 1) rem
    else false

def validateCircuit32 (logBlowup : Nat) (c : KeyCircuit32) : Option Nat :=
  let h := c.preprocessedHeight
  let hOk := if h == 0 then c.preprocessedWidth == 0 else (h &&& (h - 1)) == 0
  if !hOk then none
  else if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ 8) then none
  else if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
  else
    match recomputeDegrees32 c.graph.nodes with
    | none => none
    | some degrees =>
      if !nodeBoundsLoop c c.stage2Width 0 c.graph.nodes.size then none
      else if !allLtNatLoop c.graph.zeros c.graph.nodes.size 0 c.graph.zeros.size then none
      else if !lookupsInPrefixLoop c.graph.lookups c.lookupPrefixLen 0 c.graph.lookups.size then none
      else if !contextsOk32 c then none
      else
        let userMax := maxDegOfIndices degrees c.graph.zeros 0 c.graph.zeros.size 0
        if max userMax (lookupDegree32 c degrees) != c.maxConstraintDegree then none
        else if !(c.quotientDegree ≤ 2 ^ logBlowup) then none
        else if !quotientFitsLoop32 c.graph c.quotientDegree c.lookupGroupSize 0 33 then none
        else some userMax

def validateCircuitsLoop (logBlowup : Nat) (circuits : Array KeyCircuit32) :
    Nat → Nat → Array Nat → Option (Array Nat)
  | _, 0, acc => some acc
  | i, rem + 1, acc =>
    if h : i < circuits.size then
      match validateCircuit32 logBlowup circuits[i] with
      | some um => validateCircuitsLoop logBlowup circuits (i + 1) rem (acc.push um)
      | none => none
    else some acc

def pushVkNode (buf : ByteArray) : Node F32 → ByteArray
  | .const a => F32.pushBytes (pushU8 buf 0) a
  | .var col =>
    let sc : Nat := match col.source with | .preprocessed => 0 | .main => 1 | .stage2 => 2
    pushU32 (pushU8 (pushU8 (pushU8 buf 1) sc) (if col.next then 1 else 0)) col.index
  | .pub i => pushU32 (pushU8 buf 2) i
  | .isFirstRow => pushU8 buf 3
  | .isLastRow => pushU8 buf 4
  | .isTransition => pushU8 buf 5
  | .add a b => pushU32 (pushU32 (pushU8 buf 6) a) b
  | .sub a b => pushU32 (pushU32 (pushU8 buf 7) a) b
  | .mul a b => pushU32 (pushU32 (pushU8 buf 8) a) b
  | .neg a => pushU32 (pushU8 buf 9) a

def pushVkNodesLoop (nodes : Array (Node F32)) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < nodes.size then pushVkNodesLoop nodes (i + 1) rem (pushVkNode buf nodes[i])
    else buf

def pushU32ArrayLoop (xs : Array Nat) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < xs.size then pushU32ArrayLoop xs (i + 1) rem (pushU32 buf xs[i])
    else buf

def pushVkLookupsLoop (lookups : Array Lookup) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < lookups.size then
      let l := lookups[i]
      let b1 := pushU64Nat (pushU32 buf l.multiplicity) l.args.size
      let b2 := pushU32ArrayLoop l.args 0 l.args.size b1
      pushVkLookupsLoop lookups (i + 1) rem b2
    else buf

def pushVkCircuitsLoop (circuits : Array KeyCircuit32) (userMax : Array Nat) :
    Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < circuits.size then
      let c := circuits[i]
      let b := pushU64Nat buf c.mainWidth
      let b := pushU64Nat b c.preprocessedWidth
      let b := pushU64Nat b c.preprocessedHeight
      let b := pushU64Nat b c.graph.lookups.size
      let b := pushU64Nat b c.stage2Width
      let b := pushU64Nat b 12
      let b := pushU64Nat b c.lookupGroupSize
      let b := pushU64Nat b c.constraintCount
      let b := pushU64Nat b c.maxConstraintDegree
      let b := pushU64Nat b c.lookupPrefixLen
      let b := pushU32 b (userMax.getD i 0)
      let b := pushU64Nat b c.graph.nodes.size
      let b := pushVkNodesLoop c.graph.nodes 0 c.graph.nodes.size b
      let b := pushU64Nat b c.graph.zeros.size
      let b := pushU32ArrayLoop c.graph.zeros 0 c.graph.zeros.size b
      let b := pushU64Nat b c.graph.lookups.size
      let b := pushVkLookupsLoop c.graph.lookups 0 c.graph.lookups.size b
      pushVkCircuitsLoop circuits userMax (i + 1) rem b
    else buf

def vkDigestOf32 (circuits : Array KeyCircuit32) (userMax : Array Nat) : Digest :=
  let b0 := pushU64Nat (pushU8 (pushU64Nat (ByteArray.emptyWithCapacity 256) 3) 2) circuits.size
  let pre := pushVkCircuitsLoop circuits userMax 0 circuits.size b0
  b3HashVk pre

/-- Structural-recursion replacement for `Key.trailerOk`. -/
def trailerLoop32 (k : Key32) : Nat → Nat → Nat → Nat → Bool
  | _, 0, ranked, maxPrepLog =>
    match k.preprocessedCommit with
    | none => ranked == 0
    | some cap =>
      if ranked == 0 then false
      else
        let shift := min k.params.capHeight (maxPrepLog + k.params.logBlowup)
        decide (shift < 16) && cap.size == 2 ^ shift
  | ci, rem + 1, ranked, maxPrepLog =>
    let c := k.circuits.getD ci default
    let hasPrep := c.preprocessedHeight != 0
    match k.preprocessedIndices.getD ci none with
    | none =>
      if hasPrep then false else trailerLoop32 k (ci + 1) rem ranked maxPrepLog
    | some v =>
      if !hasPrep || v != ranked then false
      else trailerLoop32 k (ci + 1) rem (ranked + 1) (max maxPrepLog (natLog2 c.preprocessedHeight))

def trailerOk32 (k : Key32) : Bool :=
  if k.preprocessedIndices.size != k.circuits.size then false
  else trailerLoop32 k 0 k.circuits.size 0 0

def keyCheck32 (k : Key32) : Bool :=
  let p := k.params
  decide (1 ≤ p.logBlowup) && decide (p.logBlowup ≤ 32) &&
  decide (p.commitPowBits ≤ 32) && decide (p.queryPowBits ≤ 32) &&
    match validateCircuitsLoop p.logBlowup k.circuits 0 k.circuits.size (Array.emptyWithCapacity k.circuits.size) with
    | none => false
    | some userMax => digestBeq k.vkDigest (vkDigestOf32 k.circuits userMax) && trailerOk32 k

def keyCircuitsToCircuits (cs : Array KeyCircuit32) :
    Nat → Nat → Array (Circuit F32) → Array (Circuit F32)
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < cs.size then
      let c := cs[i]
      let circ : Circuit F32 :=
        { graph := c.graph, mainWidth := c.mainWidth, preprocessedWidth := c.preprocessedWidth,
          preprocessedHeight := c.preprocessedHeight, stage2Width := c.stage2Width,
          lookupGroupSize := c.lookupGroupSize, constraintCount := c.constraintCount,
          maxConstraintDegree := c.maxConstraintDegree }
      keyCircuitsToCircuits cs (i + 1) rem (acc.push circ)
    else acc

def keyToSystem32 (k : Key32) : Option (System F32 Digest) :=
  if k.params.stage1Pinning || k.params.capHeight != 0 then none
  else
    let commit? : Option (Option Digest) :=
      match k.preprocessedCommit with
      | none => some none
      | some cap =>
        if cap.size == 1 then
          some (some (cap.getD 0 default))
        else none
    match commit? with
    | none => none
    | some commit =>
      some {
        circuits := keyCircuitsToCircuits k.circuits 0 k.circuits.size (Array.emptyWithCapacity k.circuits.size)
        preprocessedCommit := commit
        preprocessedIndices := k.preprocessedIndices
        fri := k.params.toFriParams
        maxLogDegree := 31 - k.params.logBlowup
      }

/-! ### Compact Proof Decoder & Canonical Re-Encoder (`decodeCompactV6`) -/

def activeIndicesLoop (active : Array Bool) : Nat → Nat → List Nat
  | _, 0 => []
  | i, rem + 1 =>
    if active.getD i false then i :: activeIndicesLoop active (i + 1) rem
    else activeIndicesLoop active (i + 1) rem

def activeIndices32 (active : Array Bool) : List Nat :=
  activeIndicesLoop active 0 active.size

def pushByteBits (b : Nat) : Nat → Nat → Array Bool → Array Bool
  | _, 0, acc => acc
  | i, rem + 1, acc => pushByteBits b (i + 1) rem (acc.push ((b >>> i) % 2 == 1))

def readActiveBitsLoop (bs : ByteArray) (n : Nat) :
    Nat → Nat → Nat → Array Bool → Option (Array Bool × Nat)
  | _, 0, pos, acc => some (acc, pos)
  | j, rem + 1, pos, acc =>
    let used := min 8 (n - 8 * j)
    match readU8 bs pos with
    | none => none
    | some (b, p1) =>
      if b < 2 ^ used then
        readActiveBitsLoop bs n (j + 1) rem p1 (pushByteBits b 0 used acc)
      else none

def readActiveBits32 (bs : ByteArray) (pos n : Nat) : Option (Array Bool × Nat) :=
  let nBytes := (n + 7) / 8
  readActiveBitsLoop bs n 0 nBytes pos (Array.emptyWithCapacity n)

def readOodMatrix (bs : ByteArray) (width : Nat) :
    Nat → Nat → Array (Array E32) → Option (Array (Array E32) × Nat)
  | 0, pos, acc => some (acc, pos)
  | pts + 1, pos, acc =>
    if width * 24 > bs.size - pos then none
    else
      match readManyE32 bs width pos (Array.emptyWithCapacity width) with
      | some (row, p1) => readOodMatrix bs width pts p1 (acc.push row)
      | none => none

def readOodRound32 (bs : ByteArray) :
    List (Nat × Nat) → Nat → Array MatE32 → Option (Array MatE32 × Nat)
  | [], pos, acc => some (acc, pos)
  | (pts, width) :: rest, pos, acc =>
    match readOodMatrix bs width pts pos (Array.emptyWithCapacity pts) with
    | some (mat, p1) => readOodRound32 bs rest p1 (acc.push ⟨mat⟩)
    | none => none

def readPrunedHashes32 (bs : ByteArray) (pos : Nat) : Option (PrunedPaths Digest × Nat) :=
  match readU32 bs pos with
  | none => none
  | some (n, p1) =>
    if n * 32 > bs.size - p1 then none
    else
      match readManyDigest bs n p1 (Array.emptyWithCapacity n) with
      | some (hs, p2) => some ({ siblingHashes := hs }, p2)
      | none => none

def readQueryInputRows (bs : ByteArray) :
    List Nat → Nat → Array (Array F32) → Option (Array (Array F32) × Nat)
  | [], pos, acc => some (acc, pos)
  | w :: rest, pos, acc =>
    if w * 8 > bs.size - pos then none
    else
      match readManyF32 bs w pos (Array.emptyWithCapacity w) with
      | some (row, p1) => readQueryInputRows bs rest p1 (acc.push row)
      | none => none

def readBatchOpeningQueries (bs : ByteArray) (ws : List Nat) :
    Nat → Nat → Array MatF32 → Option (Array MatF32 × Nat)
  | 0, pos, acc => some (acc, pos)
  | q + 1, pos, acc =>
    match readQueryInputRows bs ws pos (Array.emptyWithCapacity ws.length) with
    | some (qRows, p1) => readBatchOpeningQueries bs ws q p1 (acc.push ⟨qRows⟩)
    | none => none

def readInputOpenings32 (bs : ByteArray) (numQueries : Nat) :
    List (List Nat) → Nat → Array BatchOpening32 →
    Option (Array BatchOpening32 × Nat)
  | [], pos, acc => some (acc, pos)
  | ws :: rest, pos, acc =>
    match readBatchOpeningQueries bs ws numQueries pos (Array.emptyWithCapacity numQueries) with
    | none => none
    | some (openedValues, p1) =>
      match readPrunedHashes32 bs p1 with
      | none => none
      | some (openingProof, p2) =>
        readInputOpenings32 bs numQueries rest p2 (acc.push { openedValues, openingProof })

def readSiblingsQueries (bs : ByteArray) (sibLen : Nat) :
    Nat → Nat → Array (Array E32) → Option (Array (Array E32) × Nat)
  | 0, pos, acc => some (acc, pos)
  | q + 1, pos, acc =>
    if sibLen * 24 > bs.size - pos then none
    else
      match readManyE32 bs sibLen pos (Array.emptyWithCapacity sibLen) with
      | some (row, p1) => readSiblingsQueries bs sibLen q p1 (acc.push row)
      | none => none

def readCommitSteps32 (bs : ByteArray) (numQueries : Nat) (arities : Array Nat) :
    Nat → Nat → Nat → Array (CommitPhaseStep E32 (PrunedPaths Digest)) →
    Option (Array (CommitPhaseStep E32 (PrunedPaths Digest)) × Nat)
  | _, 0, pos, acc => some (acc, pos)
  | i, rem + 1, pos, acc =>
    if h : i < arities.size then
      let la := arities[i]
      let sibLen := 2 ^ la - 1
      match readSiblingsQueries bs sibLen numQueries pos (Array.emptyWithCapacity numQueries) with
      | none => none
      | some (siblingValues, p1) =>
        match readPrunedHashes32 bs p1 with
        | none => none
        | some (openingProof, p2) =>
          readCommitSteps32 bs numQueries arities (i + 1) rem p2
            (acc.push { logArity := la, siblingValues, openingProof })
    else some (acc, pos)

def maxNatArrLoop (a : Array Nat) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < a.size then maxNatArrLoop a (i + 1) rem (max acc a[i]) else acc

def aritiesOk32 (logBlowup logFinalPolyLen maxLogArity : Nat) (maxLogLde : Nat) :
    Array Nat → Nat → Nat → Bool
  | _, _, 0 => maxLogLde == logBlowup + logFinalPolyLen
  | arities, i, rem + 1 =>
    if h : i < arities.size then
      let la := arities[i]
      if 1 ≤ la && la ≤ maxLogArity && la ≤ maxLogLde then
        aritiesOk32 logBlowup logFinalPolyLen maxLogArity (maxLogLde - la) arities (i + 1) rem
      else false
    else maxLogLde == logBlowup + logFinalPolyLen

def stage1Shapes32 (k : Key32) : List Nat → List (Nat × Nat)
  | [] => []
  | ci :: rest => (2, (k.circuits.getD ci default).mainWidth) :: stage1Shapes32 k rest

def stage2Shapes32 (k : Key32) : List Nat → List (Nat × Nat)
  | [] => []
  | ci :: rest => (2, (k.circuits.getD ci default).stage2Width) :: stage2Shapes32 k rest

def quotientShapes32 (k : Key32) : List Nat → List (Nat × Nat)
  | [] => []
  | ci :: rest => (1, (k.circuits.getD ci default).quotientDegree * 3) :: quotientShapes32 k rest

def prepShapesLoop32 (k : Key32) (active : Array Bool) : Nat → Nat → List (Nat × Nat)
  | _, 0 => []
  | ci, rem + 1 =>
    let rest := prepShapesLoop32 k active (ci + 1) rem
    if (k.preprocessedIndices.getD ci none).isSome then
      let c := k.circuits.getD ci default
      (if active.getD ci false then 2 else 1, c.preprocessedWidth) :: rest
    else rest

def sndList : List (Nat × Nat) → List Nat
  | [] => []
  | (_, w) :: rest => w :: sndList rest

def batchWidths32 (k : Key32) (active : Array Bool) (act : List Nat) : List (List Nat) :=
  let base := [sndList (stage1Shapes32 k act), sndList (stage2Shapes32 k act), sndList (quotientShapes32 k act)]
  if k.preprocessedCommit.isSome then
    base ++ [sndList (prepShapesLoop32 k active 0 k.circuits.size)]
  else base

def readCompactProof32 (k : Key32) (bs : ByteArray) : Option ShardProof32 :=
  match readU8 bs 0 with
  | none => none
  | some (ver, p1) =>
    if ver != 1 || k.params.capHeight != 0 then none else
    match readActiveBits32 bs p1 k.circuits.size with
    | none => none
    | some (active, p2) =>
      let act := activeIndices32 active
      let m := act.length
      if m == 0 then none else
      if m > bs.size - p2 then none else
      match readManyU8 bs m p2 (Array.emptyWithCapacity m) with
      | none => none
      | some (logDegrees, p3) =>
      if m * 24 > bs.size - p3 then none else
      match readManyE32 bs m p3 (Array.emptyWithCapacity m) with
      | none => none
      | some (accs, p4) =>
      match readDigest bs p4 with
      | none => none
      | some (stage1Commit, p5) =>
      match readDigest bs p5 with
      | none => none
      | some (stage2Commit, p6) =>
      match readDigest bs p6 with
      | none => none
      | some (quotientCommit, p7) =>
      match readOodRound32 bs (stage1Shapes32 k act) p7 #[] with
      | none => none
      | some (stage1Opened, p8) =>
      match readOodRound32 bs (stage2Shapes32 k act) p8 #[] with
      | none => none
      | some (stage2Opened, p9) =>
      match readOodRound32 bs (quotientShapes32 k act) p9 #[] with
      | none => none
      | some (quotientOpened, p10) =>
      let prepRes :=
        if k.preprocessedCommit.isSome then
          readOodRound32 bs (prepShapesLoop32 k active 0 k.circuits.size) p10 #[]
        else some (#[], p10)
      match prepRes with
      | none => none
      | some (preprocessedOpened, p11) =>
      match readU8 bs p11 with
      | none => none
      | some (rounds, p12) =>
      if rounds > bs.size - p12 then none else
      match readManyU8 bs rounds p12 (Array.emptyWithCapacity rounds) with
      | none => none
      | some (arities, p13) =>
      let maxLogLde := maxNatArrLoop logDegrees 0 logDegrees.size 0 + k.params.logBlowup
      if !aritiesOk32 k.params.logBlowup k.params.logFinalPolyLen k.params.maxLogArity
          maxLogLde arities 0 arities.size then none
      else if rounds * 32 > bs.size - p13 then none else
      match readManyDigest bs rounds p13 (Array.emptyWithCapacity rounds) with
      | none => none
      | some (commits, p14) =>
      if rounds * 8 > bs.size - p14 then none else
      match readManyF32 bs rounds p14 (Array.emptyWithCapacity rounds) with
      | none => none
      | some (pows, p15) =>
      match readF32 bs p15 with
      | none => none
      | some (queryPow, p16) =>
      let fpLen := 2 ^ k.params.logFinalPolyLen
      if fpLen * 24 > bs.size - p16 then none else
      match readManyE32 bs fpLen p16 (Array.emptyWithCapacity fpLen) with
      | none => none
      | some (finalPoly, p17) =>
      match readInputOpenings32 bs k.params.numQueries (batchWidths32 k active act) p17 #[] with
      | none => none
      | some (inputs, p18) =>
      match readCommitSteps32 bs k.params.numQueries arities 0 arities.size p18
          (Array.emptyWithCapacity arities.size) with
      | none => none
      | some (steps, p19) =>
        if p19 == bs.size then
          some {
            active, stage1Commit, stage2Commit, quotientCommit,
            intermediateAccumulators := accs, logDegrees,
            quotientOpened, preprocessedOpened, stage1Opened, stage2Opened,
            openingProof := {
              commitPhaseCommits := commits, commitPowWitnesses := pows,
              inputOpenings := inputs, commitPhaseOpenings := steps,
              finalPoly, queryPowWitness := queryPow
            }
          }
        else none

/-! ### Canonical Compact Re-Encoder (`ByteArray` Direct) -/

def packActiveByte (active : Array Bool) (base : Nat) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    let idx := base + i
    if idx < active.size then
      let acc' := if active.getD idx false then acc + 2 ^ i else acc
      packActiveByte active base (i + 1) rem acc'
    else acc

def pushActiveLoop (active : Array Bool) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | j, rem + 1, buf =>
    pushActiveLoop active (j + 1) rem (pushU8 buf (packActiveByte active (8 * j) 0 8 0))

def pushU8ArrayLoop (xs : Array Nat) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < xs.size then pushU8ArrayLoop xs (i + 1) rem (pushU8 buf xs[i]) else buf

def pushF32ArrayLoop (xs : Array F32) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < xs.size then pushF32ArrayLoop xs (i + 1) rem (F32.pushBytes buf xs[i]) else buf

def pushE32ArrayLoop (xs : Array E32) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < xs.size then pushE32ArrayLoop xs (i + 1) rem (E32.pushBytes buf xs[i]) else buf

def pushDigestArrayLoop (xs : Array Digest) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < xs.size then pushDigestArrayLoop xs (i + 1) rem (pushDigest buf xs[i]) else buf

def pushE32MatLoop (mat : Array (Array E32)) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < mat.size then
      let row := mat[i]
      pushE32MatLoop mat (i + 1) rem (pushE32ArrayLoop row 0 row.size buf)
    else buf

def pushOodRoundLoop (r : Array MatE32) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < r.size then
      let mat := r[i].rows
      pushOodRoundLoop r (i + 1) rem (pushE32MatLoop mat 0 mat.size buf)
    else buf

def pushF32MatLoop (mat : Array (Array F32)) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < mat.size then
      let row := mat[i]
      pushF32MatLoop mat (i + 1) rem (pushF32ArrayLoop row 0 row.size buf)
    else buf

def pushF32CubeLoop (cube : Array MatF32) : Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < cube.size then
      let mat := cube[i].rows
      pushF32CubeLoop cube (i + 1) rem (pushF32MatLoop mat 0 mat.size buf)
    else buf

def pushPruned32 (buf : ByteArray) (p : PrunedPaths Digest) : ByteArray :=
  pushDigestArrayLoop p.siblingHashes 0 p.siblingHashes.size (pushU32 buf p.siblingHashes.size)

def pushStepAritiesLoop (steps : Array (CommitPhaseStep E32 (PrunedPaths Digest))) :
    Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < steps.size then pushStepAritiesLoop steps (i + 1) rem (pushU8 buf steps[i].logArity)
    else buf

def pushInputOpeningsLoop (ops : Array BatchOpening32) :
    Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < ops.size then
      let o := ops[i]
      let b1 := pushF32CubeLoop o.openedValues 0 o.openedValues.size buf
      pushInputOpeningsLoop ops (i + 1) rem (pushPruned32 b1 o.openingProof)
    else buf

def pushCommitStepsLoop (steps : Array (CommitPhaseStep E32 (PrunedPaths Digest))) :
    Nat → Nat → ByteArray → ByteArray
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < steps.size then
      let s := steps[i]
      let b1 := pushE32MatLoop s.siblingValues 0 s.siblingValues.size buf
      pushCommitStepsLoop steps (i + 1) rem (pushPruned32 b1 s.openingProof)
    else buf

def encodeCompactV6_32 (p : ShardProof32) : ByteArray :=
  let f := p.openingProof
  let b := pushU8 (ByteArray.emptyWithCapacity 1024) 1
  let b := pushActiveLoop p.active 0 ((p.active.size + 7) / 8) b
  let b := pushU8ArrayLoop p.logDegrees 0 p.logDegrees.size b
  let b := pushE32ArrayLoop p.intermediateAccumulators 0 p.intermediateAccumulators.size b
  let b := pushDigest b p.stage1Commit
  let b := pushDigest b p.stage2Commit
  let b := pushDigest b p.quotientCommit
  let b := pushOodRoundLoop p.stage1Opened 0 p.stage1Opened.size b
  let b := pushOodRoundLoop p.stage2Opened 0 p.stage2Opened.size b
  let b := pushOodRoundLoop p.quotientOpened 0 p.quotientOpened.size b
  let b := pushOodRoundLoop p.preprocessedOpened 0 p.preprocessedOpened.size b
  let b := pushU8 b f.commitPhaseOpenings.size
  let b := pushStepAritiesLoop f.commitPhaseOpenings 0 f.commitPhaseOpenings.size b
  let b := pushDigestArrayLoop f.commitPhaseCommits 0 f.commitPhaseCommits.size b
  let b := pushF32ArrayLoop f.commitPowWitnesses 0 f.commitPowWitnesses.size b
  let b := F32.pushBytes b f.queryPowWitness
  let b := pushE32ArrayLoop f.finalPoly 0 f.finalPoly.size b
  let b := pushInputOpeningsLoop f.inputOpenings 0 f.inputOpenings.size b
  pushCommitStepsLoop f.commitPhaseOpenings 0 f.commitPhaseOpenings.size b

def decodeCompactV6_32 (k : Key32) (bs : ByteArray) : Option ShardProof32 :=
  match readCompactProof32 k bs with
  | some p => if bytesEq (encodeCompactV6_32 p) bs then some p else none
  | none => none

/-! ## Section 5: Monomorphic `v6` Single-Proof BLAKE3 Challenger -/

/-- ASCII bytes of `"multi-stark/v6"` (14 bytes), avoiding `String.toUTF8` / `rt.string`. -/
def v6SeedPrefix : ByteArray :=
  ByteArray.mk #[0x6d, 0x75, 0x6c, 0x74, 0x69, 0x2d, 0x73, 0x74, 0x61, 0x72, 0x6b, 0x2f, 0x76, 0x36]

def v6Seed32 (p : KeyParams) : ByteArray :=
  let b := pushU64Nat v6SeedPrefix 3
  let b := pushU64Nat b 2
  let b := pushU64Nat b 0
  let b := pushU64Nat b 1
  let b := pushU64Nat b p.logBlowup
  let b := pushU64Nat b p.capHeight
  let b := pushU64Nat b p.logFinalPolyLen
  let b := pushU64Nat b p.maxLogArity
  let b := pushU64Nat b p.numQueries
  let b := pushU64Nat b p.commitPowBits
  let b := pushU64Nat b p.queryPowBits
  if p.stage1Pinning then pushU64Nat b 1 else b

@[inline] def chalObserveBytes (s : ChallengerState) (bytes : ByteArray) : ChallengerState :=
  { s with input := appendBytes s.input bytes, output := [] }

@[inline] def chalObserveBase (s : ChallengerState) (a : F32) : ChallengerState :=
  chalObserveBytes s (F32.pushBytes (ByteArray.emptyWithCapacity 8) a)

@[inline] def chalObserveExt (s : ChallengerState) (e : E32) : ChallengerState :=
  chalObserveBytes s (E32.pushBytes (ByteArray.emptyWithCapacity 24) e)

@[inline] def chalObserveDigest (s : ChallengerState) (d : Digest) : ChallengerState :=
  chalObserveBytes s (digestToBytes d)

@[inline] def chalObserveNat (s : ChallengerState) (n : Nat) : ChallengerState :=
  chalObserveBase s (F32.ofNat n)

def v6SingleInit32 (k : Key32) : ChallengerState :=
  let s0 : ChallengerState := { input := v6Seed32 k.params, output := [], exhausted := false }
  let s1 := chalObserveNat s0 3
  let s2 := chalObserveNat s1 2
  chalObserveDigest s2 k.vkDigest

/-- Reverse bytes of a `ByteArray` into a `List UInt8` (last byte first). -/
def bytesRevToListLoop (b : ByteArray) : Nat → Nat → List UInt8 → List UInt8
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < b.size then bytesRevToListLoop b (i + 1) rem (b.get i h :: acc)
    else acc

def chalSampleByte (s : ChallengerState) : UInt8 × ChallengerState :=
  match s.output with
  | byte :: output => (byte, { s with output := output })
  | [] =>
    let digest := b3HashTranscriptSingle s.input
    match bytesRevToListLoop digest 0 digest.size [] with
    | byte :: output => (byte, { input := digest, output := output, exhausted := false })
    | [] => (0, { input := digest, output := [], exhausted := false })

/-- Sampled 64-bit word returned as two `UInt32` halves + updated challenger state (zero `UInt64`
boxed in heap constructors). -/
structure SampledWord32 where
  lo : UInt32
  hi : UInt32
  st : ChallengerState

def chalSampleU32 (s : ChallengerState) : UInt32 × ChallengerState :=
  let (b0, s1) := chalSampleByte s
  let (b1, s2) := chalSampleByte s1
  let (b2, s3) := chalSampleByte s2
  let (b3, s4) := chalSampleByte s3
  let w : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
  (w, s4)

def chalSampleWord (s : ChallengerState) : SampledWord32 :=
  let (lo, s1) := chalSampleU32 s
  let (hi, s2) := chalSampleU32 s1
  ⟨lo, hi, s2⟩

def chalSampleBaseLoop : Nat → ChallengerState → Option (F32 × ChallengerState)
  | 0, _ => none
  | fuel + 1, s =>
    if s.exhausted then none
    else
      let sw := chalSampleWord s
      match F32.ofCanonical? sw.lo sw.hi with
      | some a => some (a, sw.st)
      | none => chalSampleBaseLoop fuel sw.st

def chalSampleExt3 (s : ChallengerState) : E32 × ChallengerState :=
  match chalSampleBaseLoop 256 s with
  | none => (E32.zero, { s with output := [], exhausted := true })
  | some (c0, s1) =>
    match chalSampleBaseLoop 256 s1 with
    | none => (E32.zero, { s with output := [], exhausted := true })
    | some (c1, s2) =>
      match chalSampleBaseLoop 256 s2 with
      | none => (E32.zero, { s with output := [], exhausted := true })
      | some (c2, s3) => (⟨c0, c1, c2⟩, s3)

/-- Sample low `bits` bits of one word without overflowing 63-bit `Nat` for all `bits ≤ 32`. -/
def chalSampleBits (s : ChallengerState) (bits : Nat) : Nat × ChallengerState :=
  let sw := chalSampleWord s
  let val :=
    if bits == 0 then 0
    else if bits < 32 then (sw.lo &&& (((1 : UInt32) <<< bits.toUInt32) - 1)).toNat
    else if bits == 32 then sw.lo.toNat
    else if bits < 64 then
      let hiMask := sw.hi &&& (((1 : UInt32) <<< (bits - 32).toUInt32) - 1)
      sw.lo.toNat + 4294967296 * hiMask.toNat
    else sw.lo.toNat + 4294967296 * sw.hi.toNat
  (val, sw.st)

def chalCheckWitness (s : ChallengerState) (bits : Nat) (witness : F32) : Bool × ChallengerState :=
  if s.exhausted then (false, s)
  else if bits == 0 then (true, s)
  else
    let s1 := chalObserveBase s witness
    let (v, s2) := chalSampleBits s1 bits
    (!s2.exhausted && v == 0, s2)

def chalSampleIndices (bits : Nat) : Nat → ChallengerState → Array Nat → Array Nat
  | 0, _, acc => acc
  | count + 1, s, acc =>
    let (v, s1) := chalSampleBits s bits
    chalSampleIndices bits count s1 (acc.push v)

/-! ## Section 6: Monomorphic Pruned Merkle Multi-Openings (`F32` Input & `E32` FRI) -/

def dimsMaxLogHeight : List Dimensions → Nat
  | [] => 0
  | d :: dims => max d.logHeight (dimsMaxLogHeight dims)

def dimsHasHeight (h : Nat) : List Dimensions → Bool
  | [] => false
  | d :: dims => if d.logHeight == h then true else dimsHasHeight h dims

@[inline] def merkleParent32 (index : Nat) (digest sibling : Digest) : Digest :=
  if index % 2 == 0 then b3CompressMerklePair digest sibling
  else b3CompressMerklePair sibling digest

def addSibling32 (sibling : Digest) : List (Nat × List Digest) → List (Nat × List Digest)
  | [] => []
  | (idx, path) :: rest => (idx, sibling :: path) :: addSibling32 sibling rest

def lookupPath32 (key : Nat) : List (Nat × List Digest) → Option (List Digest)
  | [] => none
  | (k, path) :: rest => if k == key then some path else lookupPath32 key rest

/-! ### `F32` Input MMCS -/

structure PrunedNodeF32 where
  index : Nat
  digest : Digest
  rows : List (Array F32)
  below : List (Nat × List Digest)

def widthsMatchF32 : List Dimensions → List (Array F32) → Bool
  | [], [] => true
  | d :: dims, row :: rows => row.size == d.width && widthsMatchF32 dims rows
  | _, _ => false

def pushGroupRowsF32 : List Dimensions → List (Array F32) → Nat → Array F32 → Array F32
  | d :: dims, row :: rows, h, acc =>
    if d.logHeight == h then
      let acc' := pushF32s row 0 row.size acc
      pushGroupRowsF32 dims rows h acc'
    else pushGroupRowsF32 dims rows h acc
  | _, _, _, acc => acc
where
  pushF32s (row : Array F32) : Nat → Nat → Array F32 → Array F32
    | _, 0, acc => acc
    | i, rem + 1, acc =>
      if hi : i < row.size then pushF32s row (i + 1) rem (acc.push row[i]) else acc

def groupDigestF32 (dims : List Dimensions) (rows : List (Array F32)) (h : Nat) : Digest :=
  b3HashLeafF32 (pushGroupRowsF32 dims rows h #[])

def injectF32 (dims : List Dimensions) (rows : List (Array F32)) (h : Nat) (digest : Digest) : Digest :=
  if dimsHasHeight h dims then b3CompressMerklePair digest (groupDigestF32 dims rows h) else digest

def climbF32 (dims : List Dimensions) (rows : List (Array F32)) :
    Nat → Nat → Digest → List Digest → Digest
  | _, _, digest, [] => digest
  | h, index, digest, sibling :: path =>
    climbF32 dims rows (h - 1) (index / 2)
      (injectF32 dims rows (h - 1) (merkleParent32 index digest sibling)) path

def insertQueryF32 (x : Nat × List (Array F32)) :
    List (Nat × List (Array F32)) → List (Nat × List (Array F32))
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertQueryF32 x ys

def sortQueriesF32 : List (Nat × List (Array F32)) → List (Nat × List (Array F32))
  | [] => []
  | x :: xs => insertQueryF32 x (sortQueriesF32 xs)

def eraseRepsF32 : List (Nat × List (Array F32)) → List (Nat × List (Array F32))
  | [] => []
  | x :: xs => x :: eraseRepsF32Aux x.1 xs
where
  eraseRepsF32Aux (prev : Nat) : List (Nat × List (Array F32)) → List (Nat × List (Array F32))
    | [] => []
    | y :: ys => if prev == y.1 then eraseRepsF32Aux y.1 ys else y :: eraseRepsF32Aux y.1 ys

def makeLeavesF32 (dims : List Dimensions) (top : Nat) :
    List (Nat × List (Array F32)) → List PrunedNodeF32
  | [] => []
  | (index, rows) :: rest =>
    { index, rows, digest := groupDigestF32 dims rows top, below := [(index, [])] } ::
      makeLeavesF32 dims top rest

def zipQueriesF32 (indices : Array Nat) (openedRows : Array MatF32) :
    Nat → Nat → List (Nat × List (Array F32))
  | _, 0 => []
  | q, rem + 1 =>
    if h1 : q < indices.size then
      if h2 : q < openedRows.size then
        (indices[q], arrayToListF32Rows openedRows[q].rows) :: zipQueriesF32 indices openedRows (q + 1) rem
      else []
    else []

def parentNodeF32 (dims : List Dimensions) (h : Nat) (node : PrunedNodeF32)
    (sibling : Digest) (belowSibling : List (Nat × List Digest)) : PrunedNodeF32 where
  index := node.index / 2
  digest := injectF32 dims node.rows h (merkleParent32 node.index node.digest sibling)
  rows := node.rows
  below := addSibling32 sibling node.below ++ belowSibling

def ascendF32Fuel (dims : List Dimensions) (h : Nat) :
    Nat → List PrunedNodeF32 → List Digest → Option (List PrunedNodeF32 × List Digest)
  | _, [], supplied => some ([], supplied)
  | 0, _, _ => none
  | fuel + 1, node :: nodes, supplied =>
    match nodes with
    | next :: rest =>
      if node.index / 2 == next.index / 2 then
        match ascendF32Fuel dims h fuel rest supplied with
        | none => none
        | some (parents, sup') =>
          let below := addSibling32 node.digest next.below
          some (parentNodeF32 dims h node next.digest below :: parents, sup')
      else
        match supplied with
        | [] => none
        | sibling :: sup1 =>
          match ascendF32Fuel dims h fuel nodes sup1 with
          | none => none
          | some (parents, sup2) => some (parentNodeF32 dims h node sibling [] :: parents, sup2)
    | [] =>
      match supplied with
      | [] => none
      | sibling :: sup1 => some ([parentNodeF32 dims h node sibling []], sup1)

def walkF32 (dims : List Dimensions) :
    Nat → List PrunedNodeF32 → List Digest → Option (List PrunedNodeF32 × List Digest)
  | 0, nodes, supplied => some (nodes, supplied)
  | h + 1, nodes, supplied =>
    match ascendF32Fuel dims h nodes.length nodes supplied with
    | none => none
    | some (parents, sup') => walkF32 dims h parents sup'

def flattenBelowF32 : List PrunedNodeF32 → List (Nat × List Digest)
  | [] => []
  | nd :: rest => nd.below ++ flattenBelowF32 rest

def verifyOpeningsF32Loop (root : Digest) (dimsList : List Dimensions) (top : Nat)
    (indices : Array Nat) (openedRows : Array MatF32)
    (found : List (Nat × List Digest)) : Nat → Nat → Bool
  | _, 0 => true
  | q, rem + 1 =>
    if h1 : q < indices.size then
      if h2 : q < openedRows.size then
        let index := indices[q]
        match lookupPath32 index found with
        | none => false
        | some revPath =>
          let path := revPath.reverse
          let rowsList := arrayToListF32Rows openedRows[q].rows
          let ok := widthsMatchF32 dimsList rowsList && path.length == top &&
            decide (index < 2 ^ top) &&
            digestBeq (climbF32 dimsList rowsList top index (groupDigestF32 dimsList rowsList top) path) root
          if ok then verifyOpeningsF32Loop root dimsList top indices openedRows found (q + 1) rem
          else false
      else false
    else false

def verifyInputMmcs32 (root : Digest) (dims : Array Dimensions) (indices : Array Nat)
    (openedRows : Array MatF32) (proof : PrunedPaths Digest) : Bool :=
  if dims.size == 0 || openedRows.size != indices.size then false
  else
    let dimsList := arrayToListDims dims
    let top := dimsMaxLogHeight dimsList
    let queries := zipQueriesF32 indices openedRows 0 indices.size
    let leaves := makeLeavesF32 dimsList top (eraseRepsF32 (sortQueriesF32 queries))
    match walkF32 dimsList top leaves (arrayToListDigest proof.siblingHashes) with
    | some (nodes, []) =>
      let found := flattenBelowF32 nodes
      verifyOpeningsF32Loop root dimsList top indices openedRows found 0 indices.size
    | _ => false

/-! ### `E32` FRI MMCS -/

structure PrunedNodeE32 where
  index : Nat
  digest : Digest
  rows : List (Array E32)
  below : List (Nat × List Digest)

def widthsMatchE32 : List Dimensions → List (Array E32) → Bool
  | [], [] => true
  | d :: dims, row :: rows => row.size == d.width && widthsMatchE32 dims rows
  | _, _ => false

def pushGroupRowsE32 : List Dimensions → List (Array E32) → Nat → Array E32 → Array E32
  | d :: dims, row :: rows, h, acc =>
    if d.logHeight == h then
      let acc' := pushE32s row 0 row.size acc
      pushGroupRowsE32 dims rows h acc'
    else pushGroupRowsE32 dims rows h acc
  | _, _, _, acc => acc
where
  pushE32s (row : Array E32) : Nat → Nat → Array E32 → Array E32
    | _, 0, acc => acc
    | i, rem + 1, acc =>
      if hi : i < row.size then pushE32s row (i + 1) rem (acc.push row[i]) else acc

def groupDigestE32 (dims : List Dimensions) (rows : List (Array E32)) (h : Nat) : Digest :=
  b3HashLeafE32 (pushGroupRowsE32 dims rows h #[])

def injectE32 (dims : List Dimensions) (rows : List (Array E32)) (h : Nat) (digest : Digest) : Digest :=
  if dimsHasHeight h dims then b3CompressMerklePair digest (groupDigestE32 dims rows h) else digest

def climbE32 (dims : List Dimensions) (rows : List (Array E32)) :
    Nat → Nat → Digest → List Digest → Digest
  | _, _, digest, [] => digest
  | h, index, digest, sibling :: path =>
    climbE32 dims rows (h - 1) (index / 2)
      (injectE32 dims rows (h - 1) (merkleParent32 index digest sibling)) path

def insertQueryE32 (x : Nat × List (Array E32)) :
    List (Nat × List (Array E32)) → List (Nat × List (Array E32))
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertQueryE32 x ys

def sortQueriesE32 : List (Nat × List (Array E32)) → List (Nat × List (Array E32))
  | [] => []
  | x :: xs => insertQueryE32 x (sortQueriesE32 xs)

def eraseRepsE32 : List (Nat × List (Array E32)) → List (Nat × List (Array E32))
  | [] => []
  | x :: xs => x :: eraseRepsE32Aux x.1 xs
where
  eraseRepsE32Aux (prev : Nat) : List (Nat × List (Array E32)) → List (Nat × List (Array E32))
    | [] => []
    | y :: ys => if prev == y.1 then eraseRepsE32Aux y.1 ys else y :: eraseRepsE32Aux y.1 ys

def makeLeavesE32 (dims : List Dimensions) (top : Nat) :
    List (Nat × List (Array E32)) → List PrunedNodeE32
  | [] => []
  | (index, rows) :: rest =>
    { index, rows, digest := groupDigestE32 dims rows top, below := [(index, [])] } ::
      makeLeavesE32 dims top rest

def zipQueriesE32 (indices : Array Nat) (openedRows : Array MatE32) :
    Nat → Nat → List (Nat × List (Array E32))
  | _, 0 => []
  | q, rem + 1 =>
    if h1 : q < indices.size then
      if h2 : q < openedRows.size then
        (indices[q], arrayToListE32Rows openedRows[q].rows) :: zipQueriesE32 indices openedRows (q + 1) rem
      else []
    else []

def parentNodeE32 (dims : List Dimensions) (h : Nat) (node : PrunedNodeE32)
    (sibling : Digest) (belowSibling : List (Nat × List Digest)) : PrunedNodeE32 where
  index := node.index / 2
  digest := injectE32 dims node.rows h (merkleParent32 node.index node.digest sibling)
  rows := node.rows
  below := addSibling32 sibling node.below ++ belowSibling

def ascendE32Fuel (dims : List Dimensions) (h : Nat) :
    Nat → List PrunedNodeE32 → List Digest → Option (List PrunedNodeE32 × List Digest)
  | _, [], supplied => some ([], supplied)
  | 0, _, _ => none
  | fuel + 1, node :: nodes, supplied =>
    match nodes with
    | next :: rest =>
      if node.index / 2 == next.index / 2 then
        match ascendE32Fuel dims h fuel rest supplied with
        | none => none
        | some (parents, sup') =>
          let below := addSibling32 node.digest next.below
          some (parentNodeE32 dims h node next.digest below :: parents, sup')
      else
        match supplied with
        | [] => none
        | sibling :: sup1 =>
          match ascendE32Fuel dims h fuel nodes sup1 with
          | none => none
          | some (parents, sup2) => some (parentNodeE32 dims h node sibling [] :: parents, sup2)
    | [] =>
      match supplied with
      | [] => none
      | sibling :: sup1 => some ([parentNodeE32 dims h node sibling []], sup1)

def walkE32 (dims : List Dimensions) :
    Nat → List PrunedNodeE32 → List Digest → Option (List PrunedNodeE32 × List Digest)
  | 0, nodes, supplied => some (nodes, supplied)
  | h + 1, nodes, supplied =>
    match ascendE32Fuel dims h nodes.length nodes supplied with
    | none => none
    | some (parents, sup') => walkE32 dims h parents sup'

def flattenBelowE32 : List PrunedNodeE32 → List (Nat × List Digest)
  | [] => []
  | nd :: rest => nd.below ++ flattenBelowE32 rest

def verifyOpeningsE32Loop (root : Digest) (dimsList : List Dimensions) (top : Nat)
    (indices : Array Nat) (openedRows : Array MatE32)
    (found : List (Nat × List Digest)) : Nat → Nat → Bool
  | _, 0 => true
  | q, rem + 1 =>
    if h1 : q < indices.size then
      if h2 : q < openedRows.size then
        let index := indices[q]
        match lookupPath32 index found with
        | none => false
        | some revPath =>
          let path := revPath.reverse
          let rowsList := arrayToListE32Rows openedRows[q].rows
          let ok := widthsMatchE32 dimsList rowsList && path.length == top &&
            decide (index < 2 ^ top) &&
            digestBeq (climbE32 dimsList rowsList top index (groupDigestE32 dimsList rowsList top) path) root
          if ok then verifyOpeningsE32Loop root dimsList top indices openedRows found (q + 1) rem
          else false
      else false
    else false

def verifyFriMmcs32 (root : Digest) (dims : Array Dimensions) (indices : Array Nat)
    (openedRows : Array MatE32) (proof : PrunedPaths Digest) : Bool :=
  if dims.size == 0 || openedRows.size != indices.size then false
  else
    let dimsList := arrayToListDims dims
    let top := dimsMaxLogHeight dimsList
    let queries := zipQueriesE32 indices openedRows 0 indices.size
    let leaves := makeLeavesE32 dimsList top (eraseRepsE32 (sortQueriesE32 queries))
    match walkE32 dimsList top leaves (arrayToListDigest proof.siblingHashes) with
    | some (nodes, []) =>
      let found := flattenBelowE32 nodes
      verifyOpeningsE32Loop root dimsList top indices openedRows found 0 indices.size
    | _ => false

/-! ## Section 7: Monomorphic Multi-Arity Tensor-Batched FRI Verifier -/

def reverseBitsLen32 (x bits : Nat) : Nat :=
  go bits x 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | b + 1, v, acc => go b (v / 2) (2 * acc + v % 2)

def domainPoint32 (n j index : Nat) : F32 :=
  F32.pow (F32.pow (F32.twoAdicGenerator n) (2 ^ j)) (reverseBitsLen32 index (n - j))

def cosetPoint32 (n j index : Nat) : E32 :=
  E32.embed (F32.mul F32.generator (domainPoint32 n j index))

def hornerLoop32 (coeffs : Array E32) (x : E32) : Nat → E32 → E32
  | 0, acc => acc
  | i + 1, acc =>
    let c := coeffs.getD i E32.zero
    hornerLoop32 coeffs x i (E32.add (E32.mul acc x) c)

def horner32 (coeffs : Array E32) (x : E32) : E32 :=
  hornerLoop32 coeffs x coeffs.size E32.zero

/-! ### Shape, Schedule, and Tensor Batching Helpers -/

def claimedWidth32 (m : MatrixOpening E32) : Nat :=
  if h : 0 < m.points.size then m.points[0].values.size else 0

def matsShape32 (ms : Array (MatrixOpening E32)) : Nat → Nat → List MatrixShape
  | _, 0 => []
  | i, rem + 1 =>
    if h : i < ms.size then
      let m := ms[i]
      ⟨m.logDegree, claimedWidth32 m, m.points.size⟩ :: matsShape32 ms (i + 1) rem
    else []

def claimShape32Loop (claims : Array (CommitmentOpening E32 Digest)) :
    Nat → Nat → ClaimShape
  | _, 0 => []
  | i, rem + 1 =>
    if h : i < claims.size then
      let c := claims[i]
      matsShape32 c.matrices 0 c.matrices.size :: claimShape32Loop claims (i + 1) rem
    else []

def claimShape32 (claims : Array (CommitmentOpening E32 Digest)) : ClaimShape :=
  claimShape32Loop claims 0 claims.size

def widthsUniformPoints (ps : Array (PointOpening E32)) (w : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < ps.size then
      if ps[i].values.size == w then widthsUniformPoints ps w (i + 1) rem else false
    else true

def widthsUniformMats (ms : Array (MatrixOpening E32)) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < ms.size then
      let m := ms[i]
      if widthsUniformPoints m.points (claimedWidth32 m) 0 m.points.size then
        widthsUniformMats ms (i + 1) rem
      else false
    else true

def widthsUniform32Loop (claims : Array (CommitmentOpening E32 Digest)) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < claims.size then
      let c := claims[i]
      if widthsUniformMats c.matrices 0 c.matrices.size then
        widthsUniform32Loop claims (i + 1) rem
      else false
    else true

def collectCommitments32 (claims : Array (CommitmentOpening E32 Digest)) :
    Nat → Nat → Array Digest → Array Digest
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < claims.size then
      collectCommitments32 claims (i + 1) rem (acc.push claims[i].commitment)
    else acc

def collectPointsOfPts (ps : Array (PointOpening E32)) : Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < ps.size then collectPointsOfPts ps (i + 1) rem (acc.push ps[i].point) else acc

def collectPointsOfMats (ms : Array (MatrixOpening E32)) : Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < ms.size then
      let acc' := collectPointsOfPts ms[i].points 0 ms[i].points.size acc
      collectPointsOfMats ms (i + 1) rem acc'
    else acc

def collectClaimPoints32 (claims : Array (CommitmentOpening E32 Digest)) :
    Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < claims.size then
      let acc' := collectPointsOfMats claims[i].matrices 0 claims[i].matrices.size acc
      collectClaimPoints32 claims (i + 1) rem acc'
    else acc

def pushE32Arr (src : Array E32) : Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < src.size then pushE32Arr src (i + 1) rem (acc.push src[i]) else acc

def collectValuesOfPts (ps : Array (PointOpening E32)) : Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < ps.size then
      let acc' := pushE32Arr ps[i].values 0 ps[i].values.size acc
      collectValuesOfPts ps (i + 1) rem acc'
    else acc

def collectValuesOfMats (ms : Array (MatrixOpening E32)) : Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < ms.size then
      let acc' := collectValuesOfPts ms[i].points 0 ms[i].points.size acc
      collectValuesOfMats ms (i + 1) rem acc'
    else acc

def collectClaimValues32 (claims : Array (CommitmentOpening E32 Digest)) :
    Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < claims.size then
      let acc' := collectValuesOfMats claims[i].matrices 0 claims[i].matrices.size acc
      collectClaimValues32 claims (i + 1) rem acc'
    else acc

def flattenShape32 : ClaimShape → List MatrixShape
  | [] => []
  | ms :: rest => ms ++ flattenShape32 rest

def replicatePointRef (p : PointRef) : Nat → List PointRef
  | 0 => []
  | n + 1 => p :: replicatePointRef p n

def pointRefsMats32 (logBlowup batch : Nat) : Nat → List MatrixShape → List PointRef
  | _, [] => []
  | mat, m :: rest =>
    replicatePointRef ⟨batch, mat, m.logDegree + logBlowup, m.width⟩ m.numPoints ++
      pointRefsMats32 logBlowup batch (mat + 1) rest

def pointRefsLoop32 (logBlowup : Nat) : Nat → ClaimShape → List PointRef
  | _, [] => []
  | batch, mats :: rest =>
    pointRefsMats32 logBlowup batch 0 mats ++ pointRefsLoop32 logBlowup (batch + 1) rest

def pointRefs32 (logBlowup : Nat) (shape : ClaimShape) : List PointRef :=
  pointRefsLoop32 logBlowup 0 shape

def claimCount32 : List PointRef → Nat
  | [] => 0
  | p :: ps => p.width + claimCount32 ps

def openingRefsGo32 : List PointRef → Nat → Nat → List OpeningRef
  | [], _, _ => []
  | p :: ps, pointIdx, valueStart =>
    ⟨p.batch, p.matrix, p.logHeight, p.width, pointIdx, valueStart⟩ ::
      openingRefsGo32 ps (pointIdx + 1) (valueStart + p.width)

def openingRefs32 (logBlowup : Nat) (shape : ClaimShape) : List OpeningRef :=
  openingRefsGo32 (pointRefs32 logBlowup shape) 0 0

def filterLevelOpenings (n j : Nat) : List OpeningRef → List OpeningRef
  | [] => []
  | o :: rest =>
    if o.logHeight + j == n then o :: filterLevelOpenings n j rest
    else filterLevelOpenings n j rest

def logMaxHeightMats (logBlowup : Nat) : List MatrixShape → Nat
  | [] => 0
  | m :: ms => max (m.logDegree + logBlowup) (logMaxHeightMats logBlowup ms)

def logMaxHeight32 (logBlowup : Nat) (shape : ClaimShape) : Nat :=
  logMaxHeightMats logBlowup (flattenShape32 shape)

def maxWidthMats : List MatrixShape → Nat
  | [] => 0
  | m :: ms => max m.width (maxWidthMats ms)

def maxWidth32 (shape : ClaimShape) : Nat :=
  maxWidthMats (flattenShape32 shape)

def countHeightPts (h : Nat) : List PointRef → Nat
  | [] => 0
  | p :: ps => (if p.logHeight == h then 1 else 0) + countHeightPts h ps

def maxOpeningsPtsLoop (all : List PointRef) : List PointRef → Nat
  | [] => 0
  | p :: ps => max (countHeightPts p.logHeight all) (maxOpeningsPtsLoop all ps)

def maxOpeningsPerHeight32 (logBlowup : Nat) (shape : ClaimShape) : Nat :=
  let ps := pointRefs32 logBlowup shape
  maxOpeningsPtsLoop ps ps

def insertDesc32 (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if y < x then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertDesc32 x ys

def distinctLogHeightsMats (logBlowup : Nat) : List MatrixShape → List Nat
  | [] => []
  | m :: ms => insertDesc32 (m.logDegree + logBlowup) (distinctLogHeightsMats logBlowup ms)

def logArityForRound32 (logHeight : Nat) (nextInput : Option Nat)
    (logFinalHeight maxLogArity : Nat) : Nat :=
  let toTarget := logHeight - logFinalHeight
  let maxFold :=
    match nextInput with
    | none => toTarget
    | some next => min (logHeight - next) toTarget
  min maxFold maxLogArity

def foldScheduleFrom32 (logFinalHeight maxLogArity : Nat) :
    Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, logHeight, pending =>
    if logHeight ≤ logFinalHeight then []
    else
      let nh := match pending with | [] => none | x :: _ => some x
      let la := logArityForRound32 logHeight nh logFinalHeight maxLogArity
      let folded := logHeight - la
      let pending' :=
        match pending with
        | x :: xs => if x == folded then xs else x :: xs
        | [] => []
      la :: foldScheduleFrom32 logFinalHeight maxLogArity fuel folded pending'

def scheduleOfShape32 (params : FriParams) (shape : ClaimShape) : List Nat :=
  match distinctLogHeightsMats params.logBlowup (flattenShape32 shape) with
  | [] => []
  | tallest :: rest =>
    let logFinal := params.logBlowup + params.logFinalPolyLen
    foldScheduleFrom32 logFinal params.maxLogArity (tallest - logFinal) tallest rest

def cumLogArity32 : List Nat → Nat → Nat
  | _, 0 => 0
  | [], _ => 0
  | a :: as, i + 1 => a + cumLogArity32 as i

def sumNatList : List Nat → Nat
  | [] => 0
  | a :: as => a + sumNatList as

def aritiesBoundsOk32 (maxLogArity : Nat) : List Nat → Bool
  | [] => true
  | a :: as => decide (1 ≤ a) && decide (a ≤ maxLogArity) && aritiesBoundsOk32 maxLogArity as

def hitsRoundBoundary (arities : List Nat) (h n : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | r, rem + 1 =>
    if h + cumLogArity32 arities r == n then true
    else hitsRoundBoundary arities h n (r + 1) rem

def allMatsHitBoundary (logBlowup n : Nat) (arities : List Nat) : List MatrixShape → Bool
  | [] => true
  | m :: ms =>
    if hitsRoundBoundary arities (m.logDegree + logBlowup) n 0 (arities.length + 1) then
      allMatsHitBoundary logBlowup n arities ms
    else false

def scheduleValid32 (params : FriParams) (shape : ClaimShape) (arities : List Nat) : Bool :=
  let n := logMaxHeight32 params.logBlowup shape
  aritiesBoundsOk32 params.maxLogArity arities &&
    sumNatList arities + (params.logBlowup + params.logFinalPolyLen) == n &&
    allMatsHitBoundary params.logBlowup n arities (flattenShape32 shape)

def tensorNumChallenges32 (count : Nat) : Nat :=
  if count ≤ 1 then 0 else natLog2 (count - 1) + 1

def mapMulE32 (r : E32) : List E32 → List E32
  | [] => []
  | w :: ws => E32.mul r w :: mapMulE32 r ws

def takeListE32 : Nat → List E32 → List E32
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: takeListE32 n xs

def tensorWeightsFold (len : Nat) : List E32 → List E32 → List E32
  | [], acc => acc
  | r :: rs, acc => tensorWeightsFold len rs (takeListE32 len (acc ++ mapMulE32 r acc))

def tensorWeights32 (challenges : List E32) (len : Nat) : Array E32 :=
  if len == 0 then #[] else (tensorWeightsFold len challenges [E32.one]).toArray

def sampleExtMany32 : Nat → ChallengerState → List E32 × ChallengerState
  | 0, s => ([], s)
  | n + 1, s =>
    let (r, s1) := chalSampleExt3 s
    let (rs, s2) := sampleExtMany32 n s1
    (r :: rs, s2)

def sampleTensorSchedule32 (s : ChallengerState) (maxW maxO : Nat) :
    TensorSchedule E32 × ChallengerState :=
  let kCol := tensorNumChallenges32 maxW
  let kOpen := tensorNumChallenges32 maxO
  let p1 := sampleExtMany32 kCol s
  let p2 := sampleExtMany32 kOpen p1.2
  ({ colChallenges := p1.1.toArray
     openChallenges := p2.1.toArray
     colWeights := tensorWeights32 p1.1 maxW
     openWeights := tensorWeights32 p2.1 maxO }, p2.2)

def observeE32Array (xs : Array E32) : Nat → Nat → ChallengerState → ChallengerState
  | _, 0, s => s
  | i, rem + 1, s =>
    if h : i < xs.size then observeE32Array xs (i + 1) rem (chalObserveExt s xs[i]) else s

def observeArities32 : List Nat → ChallengerState → ChallengerState
  | [], s => s
  | a :: as, s => observeArities32 as (chalObserveNat s a)

def commitPhase32 (commitPowBits : Nat) (commits : Array Digest) (witnesses : Array F32) :
    Nat → ChallengerState → Array E32 × Bool × ChallengerState
  | 0, s => (#[], true, s)
  | i + 1, s =>
    let (betas, ok, s0) := commitPhase32 commitPowBits commits witnesses i s
    let s1 := chalObserveDigest s0 (commits.getD i default)
    let (pok, s2) := chalCheckWitness s1 commitPowBits (witnesses.getD i F32.zero)
    let (beta, s3) := chalSampleExt3 s2
    (betas.push beta, ok && pok, s3)

def transcriptFromTensorMulti32 (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (arities : List Nat) (values : Array E32)
    (proof : FriProof32) :
    TensorChallenges E32 :=
  let n := logMaxHeight32 params.logBlowup shape
  let s0 := observeE32Array values 0 values.size s
  let pSched := sampleTensorSchedule32 s0 (maxWidth32 shape)
    (maxOpeningsPerHeight32 params.logBlowup shape)
  let pCommit := commitPhase32 params.commitPowBits proof.commitPhaseCommits
    proof.commitPowWitnesses arities.length pSched.2
  let s3 := observeArities32 arities (observeE32Array proof.finalPoly 0 proof.finalPoly.size pCommit.2.2)
  let pQuery := chalCheckWitness s3 params.queryPowBits proof.queryPowWitness
  { schedule := pSched.1
    betas := pCommit.1
    powOk := pCommit.2.1 && pQuery.1
    indices := chalSampleIndices n params.numQueries pQuery.2 (Array.emptyWithCapacity params.numQueries) }

/-! ### Query Arithmetic & Folding -/

def tensorColAccLoop (colWeights values : Array E32) (opened : Array F32) (valStart : Nat) :
    Nat → Nat → E32 → E32
  | _, 0, acc => acc
  | c, rem + 1, acc =>
    let cw := colWeights.getD c E32.zero
    let cv := values.getD (valStart + c) E32.zero
    let ov := E32.embed (opened.getD c F32.zero)
    let term := E32.mul cw (E32.sub cv ov)
    tensorColAccLoop colWeights values opened valStart (c + 1) rem (E32.add acc term)

def reducedOpeningOpsLoop (sched : TensorSchedule E32) (points values : Array E32)
    (proof : FriProof32) (t : Nat) (x : E32) :
    List OpeningRef → Nat → E32 → E32
  | [], _, acc => acc
  | o :: rest, oIdx, acc =>
    let z := points.getD o.pointIdx E32.zero
    let opened :=
      if hb : o.batch < proof.inputOpenings.size then
        (proof.inputOpenings[o.batch].openedValues.getD t MatF32.empty).rows.getD o.matrix #[]
      else #[]
    let n := min o.width opened.size
    let colAcc := tensorColAccLoop sched.colWeights values opened o.valueStart 0 n E32.zero
    let ow := sched.openWeights.getD oIdx E32.zero
    let term := E32.mul (E32.mul ow colAcc) (E32.inv (E32.sub z x))
    reducedOpeningOpsLoop sched points values proof t x rest (oIdx + 1) (E32.add acc term)

def buildLevelArr32 (logBlowup n : Nat) (shape : ClaimShape) (arities : List Nat) :
    Nat → Nat → Array (List OpeningRef) → Array (List OpeningRef)
  | _, 0, acc => acc
  | r, rem + 1, acc =>
    let os := filterLevelOpenings n (cumLogArity32 arities r) (openingRefs32 logBlowup shape)
    buildLevelArr32 logBlowup n shape arities (r + 1) rem (acc.push os)

def buildReducedOpenings32 (n : Nat) (arities : List Nat) (levelArr : Array (List OpeningRef))
    (sched : TensorSchedule E32) (points values : Array E32)
    (proof : FriProof32) (t index : Nat) :
    Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | r, rem + 1, acc =>
    let j := cumLogArity32 arities r
    let x := cosetPoint32 n j (index >>> j)
    let ops := levelArr.getD r []
    let ro := reducedOpeningOpsLoop sched points values proof t x ops 0 E32.zero
    buildReducedOpenings32 n arities levelArr sched points values proof t index (r + 1) rem (acc.push ro)

def foldRow32 (beta : E32) (x : F32) (e0 e1 : E32) : E32 :=
  E32.add e0 (E32.mul (E32.mul (E32.sub beta (E32.embed x)) (E32.sub e1 e0))
    (E32.inv (E32.embed (F32.sub (F32.neg x) x))))

def placeRowMultiLoop (arity : Nat) (folded : E32) (siblings : Array E32) (indexInGroup : Nat) :
    Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | j, rem + 1, acc =>
    let v :=
      if j == indexInGroup then folded
      else if j < indexInGroup then siblings.getD j E32.zero
      else siblings.getD (j - 1) E32.zero
    placeRowMultiLoop arity folded siblings indexInGroup (j + 1) rem (acc.push v)

def placeRowMulti32 (arity : Nat) (folded : E32) (siblings : Array E32)
    (indexInGroup : Nat) : Array E32 :=
  placeRowMultiLoop arity folded siblings indexInGroup 0 arity (Array.emptyWithCapacity arity)

def foldRowStepLoop (n curLevel groupIdx a : Nat) (beta : E32) (evals : Array E32) :
    Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | r, rem + 1, acc =>
    let x := domainPoint32 n curLevel (2 * (groupIdx * 2 ^ a + r))
    let e0 := evals.getD (2 * r) E32.zero
    let e1 := evals.getD (2 * r + 1) E32.zero
    foldRowStepLoop n curLevel groupIdx a beta evals (r + 1) rem (acc.push (foldRow32 beta x e0 e1))

def foldRowMulti32 (n : Nat) : Nat → Nat → Nat → E32 → Array E32 → E32
  | 0, _, _, _, evals => evals.getD 0 E32.zero
  | a + 1, curLevel, groupIdx, beta, evals =>
    let half := 2 ^ a
    let next := foldRowStepLoop n curLevel groupIdx a beta evals 0 half (Array.emptyWithCapacity half)
    foldRowMulti32 n a (curLevel + 1) groupIdx (E32.mul beta beta) next

def siblingsMulti32 (proof : FriProof32) (i t : Nat) : Array E32 :=
  if hi : i < proof.commitPhaseOpenings.size then
    proof.commitPhaseOpenings[i].siblingValues.getD t #[]
  else #[]

def foldChainMulti32 (n : Nat) (arities : List Nat) (ros : Array E32)
    (proof : FriProof32)
    (betas : Array E32) (t index : Nat) : Nat → E32 × List (Array E32)
  | 0 => (ros.getD 0 E32.zero, [])
  | i + 1 =>
    let (prevVal, prevRows) := foldChainMulti32 n arities ros proof betas t index i
    let a := listGetDNat arities i 1
    let cum := cumLogArity32 arities i
    let groupIdx := index >>> (cum + a)
    let idxInGroup := (index >>> cum) % 2 ^ a
    let row := placeRowMulti32 (2 ^ a) prevVal (siblingsMulti32 proof i t) idxInGroup
    let beta := betas.getD i E32.zero
    let folded := E32.add (foldRowMulti32 n a cum groupIdx beta row)
      (E32.mul (E32.powTwo beta a) (ros.getD (i + 1) E32.zero))
    (folded, prevRows ++ [row])

def openingWidthsOkLoop (proof : FriProof32)
    (t : Nat) : List OpeningRef → Bool
  | [] => true
  | o :: rest =>
    let opened :=
      if hb : o.batch < proof.inputOpenings.size then
        (proof.inputOpenings[o.batch].openedValues.getD t MatF32.empty).rows.getD o.matrix #[]
      else #[]
    if opened.size == o.width then openingWidthsOkLoop proof t rest else false

def pointsDistinctLoop (n index : Nat) (points : Array E32) : List PointRef → Nat → Bool
  | [], _ => true
  | p :: rest, pointIdx =>
    let diff := E32.sub (points.getD pointIdx E32.zero)
      (cosetPoint32 n (n - p.logHeight) (index >>> (n - p.logHeight)))
    if E32.beq diff E32.zero then false else pointsDistinctLoop n index points rest (pointIdx + 1)

def checkQueryTensorMulti32 (params : FriParams) (shape : ClaimShape) (arities : List Nat)
    (levelArr : Array (List OpeningRef)) (points values : Array E32)
    (proof : FriProof32)
    (ch : TensorChallenges E32) (t index : Nat) : QueryResultMulti E32 :=
  let n := logMaxHeight32 params.logBlowup shape
  let rounds := arities.length
  let ros := buildReducedOpenings32 n arities levelArr ch.schedule points values proof t index
    0 (rounds + 1) (Array.emptyWithCapacity (rounds + 1))
  let (chainVal, chainRows) := foldChainMulti32 n arities ros proof ch.betas t index rounds
  let widthsOk := openingWidthsOkLoop proof t (openingRefs32 params.logBlowup shape)
  let distinct := pointsDistinctLoop n index points (pointRefs32 params.logBlowup shape) 0
  let constOk := params.logFinalPolyLen != 0 || E32.beq (ros.getD rounds E32.zero) E32.zero
  let arSum := sumNatList arities
  let finalOk := E32.beq chainVal
    (horner32 proof.finalPoly (E32.embed (domainPoint32 n arSum (index >>> arSum))))
  { ok := widthsOk && distinct && constOk && finalOk, rows := chainRows }

def checkAllQueriesLoop (params : FriParams) (shape : ClaimShape) (arities : List Nat)
    (levelArr : Array (List OpeningRef)) (points values : Array E32)
    (proof : FriProof32)
    (ch : TensorChallenges E32) :
    Nat → Nat → Array (QueryResultMulti E32) → Array (QueryResultMulti E32)
  | _, 0, acc => acc
  | t, rem + 1, acc =>
    let res := checkQueryTensorMulti32 params shape arities levelArr points values proof ch t
      (ch.indices.getD t 0)
    checkAllQueriesLoop params shape arities levelArr points values proof ch (t + 1) rem (acc.push res)

def allQueriesOkLoop (results : Array (QueryResultMulti E32)) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < results.size then
      if results[i].ok then allQueriesOkLoop results (i + 1) rem else false
    else true

def indicesBoundLoop (indices : Array Nat) (bound : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | t, rem + 1 =>
    if indices.getD t 0 < bound then indicesBoundLoop indices bound (t + 1) rem else false

def batchDimsLoop (logBlowup : Nat) : List MatrixShape → Array Dimensions → Array Dimensions
  | [], acc => acc
  | m :: ms, acc => batchDimsLoop logBlowup ms (acc.push ⟨m.width, m.logDegree + logBlowup⟩)

def shiftIndicesLoop (indices : Array Nat) (shift : Nat) :
    Nat → Nat → Array Nat → Array Nat
  | _, 0, acc => acc
  | t, rem + 1, acc =>
    shiftIndicesLoop indices shift (t + 1) rem (acc.push (indices.getD t 0 >>> shift))

def inputChecksLoop32 (params : FriParams) (shape : ClaimShape) (n : Nat)
    (commitments : Array Digest) (inputOpenings : Array BatchOpening32)
    (indices : Array Nat) : Nat → Nat → Bool
  | _, 0 => true
  | b, rem + 1 =>
    if h1 : b < commitments.size then
      if h2 : b < inputOpenings.size then
        let root := commitments[b]
        let opening := inputOpenings[b]
        let dims := batchDimsLoop params.logBlowup (listGetDMatShapes shape b []) #[]
        let shift := n - dimsMaxLogHeight (arrayToListDims dims)
        let shifted := shiftIndicesLoop indices shift 0 params.numQueries
          (Array.emptyWithCapacity params.numQueries)
        if verifyInputMmcs32 root dims shifted opening.openedValues opening.openingProof then
          inputChecksLoop32 params shape n commitments inputOpenings indices (b + 1) rem
        else false
      else false
    else false

def collectRoundRows (results : Array (QueryResultMulti E32)) (round : Nat) :
    Nat → Nat → Array MatE32 → Array MatE32
  | _, 0, acc => acc
  | t, rem + 1, acc =>
    let row := listGetDE32Arr (results.getD t { ok := false, rows := [] }).rows round #[]
    collectRoundRows results round (t + 1) rem (acc.push ⟨#[row]⟩)

def commitChecksMultiLoop32 (numQueries n : Nat) (arities : List Nat) (commits : Array Digest)
    (openings : Array (CommitPhaseStep E32 (PrunedPaths Digest)))
    (indices : Array Nat) (results : Array (QueryResultMulti E32)) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h1 : i < commits.size then
      if h2 : i < openings.size then
        let root := commits[i]
        let opening := openings[i]
        let a := listGetDNat arities i 1
        let cumNext := cumLogArity32 arities (i + 1)
        let shifted := shiftIndicesLoop indices cumNext 0 numQueries (Array.emptyWithCapacity numQueries)
        let roundRows := collectRoundRows results i 0 numQueries (Array.emptyWithCapacity numQueries)
        if verifyFriMmcs32 root #[⟨2 ^ a, n - cumNext⟩] shifted roundRows opening.openingProof then
          commitChecksMultiLoop32 numQueries n arities commits openings indices results (i + 1) rem
        else false
      else false
    else false

def friMatsOk (logBlowup logFinalHeight : Nat) : List MatrixShape → Bool
  | [] => true
  | m :: ms =>
    if m.numPoints != 0 && logFinalHeight ≤ m.logDegree + logBlowup then
      friMatsOk logBlowup logFinalHeight ms
    else false

def allSibSizesOk (sibs : Array (Array E32)) (want : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < sibs.size then
      if sibs[i].size == want then allSibSizesOk sibs want (i + 1) rem else false
    else true

def commitOpeningsShapeOk (arities : List Nat) (numQueries : Nat)
    (openings : Array (CommitPhaseStep E32 (PrunedPaths Digest))) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if hi : i < openings.size then
      let o := openings[i]
      let a := listGetDNat arities i 1
      if o.logArity == a && o.siblingValues.size == numQueries &&
          allSibSizesOk o.siblingValues (2 ^ a - 1) 0 o.siblingValues.size then
        commitOpeningsShapeOk arities numQueries openings (i + 1) rem
      else false
    else false

def allOpenedMatCountsOk (vals : Array MatF32) (want : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < vals.size then
      if vals[i].rows.size == want then allOpenedMatCountsOk vals want (i + 1) rem else false
    else true

def inputOpeningsShapeOk (shape : ClaimShape) (numQueries : Nat)
    (openings : Array BatchOpening32) : Nat → Nat → Bool
  | _, 0 => true
  | b, rem + 1 =>
    if hb : b < openings.size then
      let o := openings[b]
      if o.openedValues.size == numQueries &&
          allOpenedMatCountsOk o.openedValues (listGetDMatShapes shape b []).length 0 o.openedValues.size then
        inputOpeningsShapeOk shape numQueries openings (b + 1) rem
      else false
    else false

def shapeOkMultiArity32 (arities : List Nat) (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest) (points values : Array E32)
    (proof : FriProof32) : Bool :=
  let n := logMaxHeight32 params.logBlowup shape
  let rounds := arities.length
  let flat := flattenShape32 shape
  let logFinal := params.logBlowup + params.logFinalPolyLen
  let prs := pointRefs32 params.logBlowup shape
  params.numQueries != 0 && params.maxLogArity != 0 &&
    !flat.isEmpty &&
    friMatsOk params.logBlowup logFinal flat &&
    decide (n ≤ 32) &&
    scheduleValid32 params shape arities &&
    commitments.size == shape.length &&
    points.size == prs.length &&
    values.size == claimCount32 prs &&
    proof.commitPhaseCommits.size == rounds &&
    proof.commitPowWitnesses.size == rounds &&
    proof.commitPhaseOpenings.size == rounds &&
    commitOpeningsShapeOk arities params.numQueries proof.commitPhaseOpenings 0 rounds &&
    proof.finalPoly.size == 2 ^ params.logFinalPolyLen &&
    proof.inputOpenings.size == shape.length &&
    inputOpeningsShapeOk shape params.numQueries proof.inputOpenings 0 shape.length

def verifyClaimsFromTensorMultiArity32 (s : ChallengerState) (params : FriParams)
    (claims : Array (CommitmentOpening E32 Digest))
    (proof : FriProof32) : Bool :=
  if !widthsUniform32Loop claims 0 claims.size then false
  else
    let shape := claimShape32 claims
    let commitments := collectCommitments32 claims 0 claims.size (Array.emptyWithCapacity claims.size)
    let points := collectClaimPoints32 claims 0 claims.size #[]
    let values := collectClaimValues32 claims 0 claims.size #[]
    let arities := scheduleOfShape32 params shape
    if !shapeOkMultiArity32 arities params shape commitments points values proof then false
    else
      let ch := transcriptFromTensorMulti32 s params shape arities values proof
      let n := logMaxHeight32 params.logBlowup shape
      let rounds := arities.length
      let levelArr := buildLevelArr32 params.logBlowup n shape arities 0 (rounds + 1)
        (Array.emptyWithCapacity (rounds + 1))
      let results := checkAllQueriesLoop params shape arities levelArr points values proof ch
        0 params.numQueries (Array.emptyWithCapacity params.numQueries)
      ch.powOk && ch.indices.size == params.numQueries &&
        indicesBoundLoop ch.indices (2 ^ n) 0 params.numQueries &&
        inputChecksLoop32 params shape n commitments proof.inputOpenings ch.indices 0 shape.length &&
        allQueriesOkLoop results 0 results.size &&
        commitChecksMultiLoop32 params.numQueries n arities proof.commitPhaseCommits
          proof.commitPhaseOpenings ch.indices results 0 rounds

/-! ## Section 8: Monomorphic Single-Proof Multi-Arity Tensor STARK Verifier -/

def rowsOk32Loop (rows : Array (Array E32)) (width : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < rows.size then
      if rows[i].size == width then rowsOk32Loop rows width (i + 1) rem else false
    else true

def rowsOk32 (rows : Array (Array E32)) (count width : Nat) : Bool :=
  rows.size == count && rowsOk32Loop rows width 0 rows.size

def preprocessedRows32 (sys : System F32 Digest) (proof : ShardProof32) (ci : Nat) :
    Array (Array E32) :=
  match sys.preprocessedIndices.getD ci none with
  | some slot => (proof.preprocessedOpened.getD slot MatE32.empty).rows
  | none => #[]

def countSomePrepLoop (ps : Array (Option Nat)) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < ps.size then
      countSomePrepLoop ps (i + 1) rem (if ps[i].isSome then acc + 1 else acc)
    else acc

def inactivePrepShapeLoop (sys : System F32 Digest) (proof : ShardProof32) : Nat → Nat → Bool
  | _, 0 => true
  | ci, rem + 1 =>
    let ok :=
      proof.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone ||
        rowsOk32 (preprocessedRows32 sys proof ci) 1 (sys.circuits.getD ci default).preprocessedWidth
    if ok then inactivePrepShapeLoop sys proof (ci + 1) rem else false

def activeShapeLoop (sys : System F32 Digest) (proof : ShardProof32) : List Nat → Nat → Bool
  | [], _ => true
  | ci :: rest, pos =>
    let c := sys.circuits.getD ci default
    let k := proof.logDegrees.getD pos 0
    let qd := nextPow2 (max c.maxConstraintDegree 2 - 1)
    let ok :=
      decide (k ≤ sys.maxLogDegree) &&
      decide (k + natLog2 qd ≤ sys.maxLogDegree) &&
      (c.preprocessedHeight == 0 || 2 ^ k == c.preprocessedHeight) &&
      rowsOk32 (proof.stage1Opened.getD pos MatE32.empty).rows 2 c.mainWidth &&
      rowsOk32 (proof.stage2Opened.getD pos MatE32.empty).rows 2 c.stage2Width &&
      ((sys.preprocessedIndices.getD ci none).isNone ||
        rowsOk32 (preprocessedRows32 sys proof ci) 2 c.preprocessedWidth) &&
      rowsOk32 (proof.quotientOpened.getD pos MatE32.empty).rows 1 (qd * 3)
    if ok then activeShapeLoop sys proof rest (pos + 1) else false

def shapeOkStark32 (sys : System F32 Digest) (proof : ShardProof32) : Bool :=
  let act := activeIndices32 proof.active
  let numPrep := countSomePrepLoop sys.preprocessedIndices 0 sys.preprocessedIndices.size 0
  sys.circuits.size != 0 &&
    proof.active.size == sys.circuits.size &&
    !act.isEmpty &&
    proof.logDegrees.size == act.length &&
    sys.preprocessedCommit.isNone == (numPrep == 0) &&
    proof.preprocessedOpened.size == numPrep &&
    proof.stage1Opened.size == act.length &&
    proof.stage2Opened.size == act.length &&
    proof.quotientOpened.size == act.length &&
    proof.intermediateAccumulators.size == act.length &&
    inactivePrepShapeLoop sys proof 0 sys.circuits.size &&
    activeShapeLoop sys proof act 0

def residual32 (proof : ShardProof32) : E32 :=
  if h : 0 < proof.intermediateAccumulators.size then
    proof.intermediateAccumulators[proof.intermediateAccumulators.size - 1]'(Nat.sub_lt h Nat.zero_lt_one)
  else E32.zero

def observeCircuitsShape (cs : Array (Circuit F32)) :
    Nat → Nat → ChallengerState → ChallengerState
  | _, 0, s => s
  | i, rem + 1, s =>
    if h : i < cs.size then
      let c := cs[i]
      let s := chalObserveNat s c.constraintCount
      let s := chalObserveNat s c.maxConstraintDegree
      let s := chalObserveNat s c.preprocessedHeight
      let s := chalObserveNat s c.preprocessedWidth
      let s := chalObserveNat s c.mainWidth
      let s := chalObserveNat s c.stage2Width
      let s := chalObserveNat s c.lookupGroupSize
      observeCircuitsShape cs (i + 1) rem s
    else s

def observeActive32 (active : Array Bool) : Nat → Nat → ChallengerState → ChallengerState
  | _, 0, s => s
  | i, rem + 1, s =>
    if h : i < active.size then
      observeActive32 active (i + 1) rem (chalObserveBase s (if active[i] then F32.one else F32.zero))
    else s

def observeNatArr32 (xs : Array Nat) : Nat → Nat → ChallengerState → ChallengerState
  | _, 0, s => s
  | i, rem + 1, s =>
    if h : i < xs.size then observeNatArr32 xs (i + 1) rem (chalObserveNat s xs[i]) else s

def observeF32Arr32 (xs : Array F32) : Nat → Nat → ChallengerState → ChallengerState
  | _, 0, s => s
  | i, rem + 1, s =>
    if h : i < xs.size then observeF32Arr32 xs (i + 1) rem (chalObserveBase s xs[i]) else s

def observeClaims32 (claims : Array (Array F32)) : Nat → Nat → ChallengerState → ChallengerState
  | _, 0, s => s
  | i, rem + 1, s =>
    if h : i < claims.size then
      let cl := claims[i]
      let s1 := chalObserveNat s cl.size
      let s2 := observeF32Arr32 cl 0 cl.size s1
      observeClaims32 claims (i + 1) rem s2
    else s

def observeFirstMessage32 (s : ChallengerState) (sys : System F32 Digest)
    (proof : ShardProof32) (claims : Array (Array F32)) : ChallengerState :=
  let s := chalObserveNat s sys.circuits.size
  let s := observeCircuitsShape sys.circuits 0 sys.circuits.size s
  let s := observeActive32 proof.active 0 proof.active.size s
  let s := match sys.preprocessedCommit with | some c => chalObserveDigest s c | none => s
  let s := chalObserveDigest s proof.stage1Commit
  let s := observeNatArr32 proof.logDegrees 0 proof.logDegrees.size s
  let s := chalObserveNat s claims.size
  observeClaims32 claims 0 claims.size s

def lookupChallenges32 (s : ChallengerState) : E32 × E32 × ChallengerState :=
  let (beta, s1) := chalSampleExt3 s
  let s2 := chalObserveExt s1 beta
  let (gamma, s3) := chalSampleExt3 s2
  (beta, gamma, chalObserveExt s3 gamma)

def fingerprintLoop32 (gamma : E32) (args : Array F32) : Nat → E32 → E32
  | 0, acc => acc
  | i + 1, acc =>
    let a := args.getD i F32.zero
    fingerprintLoop32 gamma args i (E32.add (E32.mul acc gamma) (E32.embed a))

def claimsAccumulatorLoop32 (beta gamma : E32) (claims : Array (Array F32)) :
    Nat → Nat → Bool → E32 → Bool × E32
  | _, 0, ok, total => (ok, total)
  | i, rem + 1, ok, total =>
    if h : i < claims.size then
      let cl := claims[i]
      let fp := fingerprintLoop32 gamma cl cl.size E32.zero
      let denom := E32.add beta fp
      let ok' := ok && !E32.beq denom E32.zero
      let total' := E32.add total (E32.mul (E32.inv denom) (E32.embed F32.one))
      claimsAccumulatorLoop32 beta gamma claims (i + 1) rem ok' total'
    else (ok, total)

def mainChallenges32 (s : ChallengerState) (proof : ShardProof32) :
    Cryptix.CertiFRI.Stark.Challenges ChallengerState E32 :=
  let s1 := chalObserveDigest s proof.stage2Commit
  let s2 := observeE32Array proof.intermediateAccumulators 0 proof.intermediateAccumulators.size s1
  let (alpha, s3) := chalSampleExt3 s2
  let s4 := chalObserveDigest s3 proof.quotientCommit
  let (zeta, s5) := chalSampleExt3 s4
  { alpha, zeta, state := s5 }

def nextPoint32 (k : Nat) (zeta : E32) : E32 :=
  E32.mul zeta (E32.embed (F32.twoAdicGenerator k))

def matrixOpening1 (k : Nat) (p0 : E32) (rows : Array (Array E32)) : MatrixOpening E32 :=
  let pts :=
    if h : 0 < rows.size then #[{ point := p0, values := rows[0] }] else #[]
  { logDegree := k, points := pts }

def matrixOpening2 (k : Nat) (p0 p1 : E32) (rows : Array (Array E32)) : MatrixOpening E32 :=
  let pts :=
    if h1 : 1 < rows.size then
      #[{ point := p0, values := rows[0]'(Nat.lt_trans Nat.zero_lt_one h1) }, { point := p1, values := rows[1] }]
    else if h0 : 0 < rows.size then
      #[{ point := p0, values := rows[0] }]
    else #[]
  { logDegree := k, points := pts }

def traceOpeningsTwo (logDegrees : Array Nat) (opened : Array MatE32) (zeta : E32) :
    Nat → Nat → Array (MatrixOpening E32) → Array (MatrixOpening E32)
  | _, 0, acc => acc
  | pos, rem + 1, acc =>
    let k := logDegrees.getD pos 0
    let m := matrixOpening2 k zeta (nextPoint32 k zeta) (opened.getD pos MatE32.empty).rows
    traceOpeningsTwo logDegrees opened zeta (pos + 1) rem (acc.push m)

def traceOpeningsOne (logDegrees : Array Nat) (opened : Array MatE32) (zeta : E32) :
    Nat → Nat → Array (MatrixOpening E32) → Array (MatrixOpening E32)
  | _, 0, acc => acc
  | pos, rem + 1, acc =>
    let k := logDegrees.getD pos 0
    let m := matrixOpening1 k zeta (opened.getD pos MatE32.empty).rows
    traceOpeningsOne logDegrees opened zeta (pos + 1) rem (acc.push m)

def idxOfNat (target : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, pos => if x == target then some pos else idxOfNat target xs (pos + 1)

def fixedOpeningsLoop (sys : System F32 Digest) (proof : ShardProof32) (act : List Nat) (zeta : E32) :
    Nat → Nat → Array (MatrixOpening E32) → Array (MatrixOpening E32)
  | _, 0, acc => acc
  | ci, rem + 1, acc =>
    if (sys.preprocessedIndices.getD ci none).isNone then
      fixedOpeningsLoop sys proof act zeta (ci + 1) rem acc
    else
      let rows := preprocessedRows32 sys proof ci
      let m :=
        match idxOfNat ci act 0 with
        | some pos =>
          let k := proof.logDegrees.getD pos 0
          matrixOpening2 k zeta (nextPoint32 k zeta) rows
        | none =>
          matrixOpening1 (natLog2 (sys.circuits.getD ci default).preprocessedHeight) zeta rows
      fixedOpeningsLoop sys proof act zeta (ci + 1) rem (acc.push m)

def openingClaims32 (sys : System F32 Digest) (proof : ShardProof32) (zeta : E32) :
    Array (CommitmentOpening E32 Digest) :=
  let act := activeIndices32 proof.active
  let m := act.length
  let c0 : CommitmentOpening E32 Digest :=
    { commitment := proof.stage1Commit
      matrices := traceOpeningsTwo proof.logDegrees proof.stage1Opened zeta 0 m (Array.emptyWithCapacity m) }
  let c1 : CommitmentOpening E32 Digest :=
    { commitment := proof.stage2Commit
      matrices := traceOpeningsTwo proof.logDegrees proof.stage2Opened zeta 0 m (Array.emptyWithCapacity m) }
  let c2 : CommitmentOpening E32 Digest :=
    { commitment := proof.quotientCommit
      matrices := traceOpeningsOne proof.logDegrees proof.quotientOpened zeta 0 m (Array.emptyWithCapacity m) }
  match sys.preprocessedCommit with
  | some c =>
    let fixed := fixedOpeningsLoop sys proof act zeta 0 sys.circuits.size #[]
    #[c0, c1, c2, { commitment := c, matrices := fixed }]
  | none => #[c0, c1, c2]

def zetaOkLoop32 (logDegrees : Array Nat) (zeta : E32) : Nat → Nat → Bool
  | _, 0 => true
  | pos, rem + 1 =>
    if E32.beq (E32.powTwo zeta (logDegrees.getD pos 0)) E32.one then false
    else zetaOkLoop32 logDegrees zeta (pos + 1) rem

def zetaOk32 (proof : ShardProof32) (zeta : E32) : Bool :=
  !E32.beq zeta E32.zero && zetaOkLoop32 proof.logDegrees zeta 0 (activeIndices32 proof.active).length

def tensorCapOk32 (params : FriParams) (shape : ClaimShape) : Bool :=
  let kCol := tensorNumChallenges32 (maxWidth32 shape)
  let kOpen := tensorNumChallenges32 (maxOpeningsPerHeight32 params.logBlowup shape)
  let h := logMaxHeight32 params.logBlowup shape
  decide (h ≤ 32) && decide (kCol + kOpen ≤ 32)

/-! ### Circuit Constraints & Cubic-Extension LogUp -/

def basisE0 : E32 := ⟨F32.one, F32.zero, F32.zero⟩
def basisE1 : E32 := ⟨F32.zero, F32.one, F32.zero⟩
def basisE2 : E32 := ⟨F32.zero, F32.zero, F32.one⟩

/-- Exact structure-constant table for `Goldilocks[X] / (X^3 - X - 1)`, entry `(i*3 + j)*3 + k`. -/
def basisTableEntry (i j k : Nat) : E32 :=
  let bi := match i with | 0 => basisE0 | 1 => basisE1 | 2 => basisE2 | _ => E32.zero
  let bj := match j with | 0 => basisE0 | 1 => basisE1 | 2 => basisE2 | _ => E32.zero
  let prod := E32.mul bi bj
  match k with
  | 0 => E32.embed prod.c0
  | 1 => E32.embed prod.c1
  | 2 => E32.embed prod.c2
  | _ => E32.zero

def coordMulEntry (a b : Array E32) (k : Nat) : E32 :=
  let a0 := a.getD 0 E32.zero
  let a1 := a.getD 1 E32.zero
  let a2 := a.getD 2 E32.zero
  let b0 := b.getD 0 E32.zero
  let b1 := b.getD 1 E32.zero
  let b2 := b.getD 2 E32.zero
  let row0 :=
    E32.add (E32.add (E32.add E32.zero (E32.mul (E32.mul a0 b0) (basisTableEntry 0 0 k)))
      (E32.mul (E32.mul a0 b1) (basisTableEntry 0 1 k)))
      (E32.mul (E32.mul a0 b2) (basisTableEntry 0 2 k))
  let row1 :=
    E32.add (E32.add (E32.add E32.zero (E32.mul (E32.mul a1 b0) (basisTableEntry 1 0 k)))
      (E32.mul (E32.mul a1 b1) (basisTableEntry 1 1 k)))
      (E32.mul (E32.mul a1 b2) (basisTableEntry 1 2 k))
  let row2 :=
    E32.add (E32.add (E32.add E32.zero (E32.mul (E32.mul a2 b0) (basisTableEntry 2 0 k)))
      (E32.mul (E32.mul a2 b1) (basisTableEntry 2 1 k)))
      (E32.mul (E32.mul a2 b2) (basisTableEntry 2 2 k))
  E32.add (E32.add (E32.add E32.zero row0) row1) row2

def coordMul32 (a b : Array E32) : Array E32 :=
  #[coordMulEntry a b 0, coordMulEntry a b 1, coordMulEntry a b 2]

def coordOne32 : Array E32 := #[E32.one, E32.zero, E32.zero]

def lookupMessageArgsLoop (gamma buf : Array E32) (args : Array Nat) : Nat → Array E32 → Array E32
  | 0, acc => acc
  | i + 1, acc =>
    let arg := args.getD i 0
    let shifted := coordMul32 acc gamma
    let next : Array E32 :=
      #[E32.add (shifted.getD 0 E32.zero) (buf.getD arg E32.zero),
        shifted.getD 1 E32.zero,
        shifted.getD 2 E32.zero]
    lookupMessageArgsLoop gamma buf args i next

def lookupMessage32 (beta gamma buf : Array E32) (l : Lookup) : Array E32 :=
  let fp := lookupMessageArgsLoop gamma buf l.args l.args.size #[E32.zero, E32.zero, E32.zero]
  #[E32.add (fp.getD 0 E32.zero) (beta.getD 0 E32.zero),
    E32.add (fp.getD 1 E32.zero) (beta.getD 1 E32.zero),
    E32.add (fp.getD 2 E32.zero) (beta.getD 2 E32.zero)]

def buildChunkMsgs (beta gamma buf : Array E32) (lookups : Array Lookup) :
    Nat → Nat → Array (Array E32) → Array (Array E32)
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < lookups.size then
      buildChunkMsgs beta gamma buf lookups (i + 1) rem (acc.push (lookupMessage32 beta gamma buf lookups[i]))
    else acc

def buildChunkMults (buf : Array E32) (lookups : Array Lookup) :
    Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < lookups.size then
      buildChunkMults buf lookups (i + 1) rem (acc.push (buf.getD lookups[i].multiplicity E32.zero))
    else acc

def prodAllMsgs (msgs : Array (Array E32)) : Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < msgs.size then prodAllMsgs msgs (i + 1) rem (coordMul32 acc msgs[i]) else acc

def prodOtherMsgs (msgs : Array (Array E32)) (skip : Nat) : Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    let acc' := if i == skip then acc else coordMul32 acc (msgs.getD i #[])
    prodOtherMsgs msgs skip (i + 1) rem acc'

def groupSubLoop (msgs : Array (Array E32)) (mults : Array E32) :
    Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | j, rem + 1, acc =>
    let others := prodOtherMsgs msgs j 0 msgs.size coordOne32
    let mj := mults.getD j E32.zero
    let next : Array E32 :=
      #[E32.sub (acc.getD 0 E32.zero) (E32.mul (others.getD 0 E32.zero) mj),
        E32.sub (acc.getD 1 E32.zero) (E32.mul (others.getD 1 E32.zero) mj),
        E32.sub (acc.getD 2 E32.zero) (E32.mul (others.getD 2 E32.zero) mj)]
    groupSubLoop msgs mults (j + 1) rem next

def groupConstraint32 (msgs : Array (Array E32)) (mults diff : Array E32) : Array E32 :=
  let all := prodAllMsgs msgs 0 msgs.size coordOne32
  let init := coordMul32 all diff
  groupSubLoop msgs mults 0 msgs.size init

def logupGroupsLoop (lookups : Array Lookup) (buf stage2 beta gamma wrap : Array E32)
    (size groups : Nat) : Nat → Nat → Array E32 → Array E32
  | _, 0, out => out
  | g, rem + 1, out =>
    let start := g * size
    let stop := min ((g + 1) * size) lookups.size
    let cnt := stop - start
    let msgs := buildChunkMsgs beta gamma buf lookups start cnt (Array.emptyWithCapacity cnt)
    let mults := buildChunkMults buf lookups start cnt (Array.emptyWithCapacity cnt)
    let d0 := E32.sub (if g + 1 < groups then stage2.getD ((g + 1) * 3) E32.zero else wrap.getD 0 E32.zero)
      (stage2.getD (g * 3) E32.zero)
    let d1 := E32.sub (if g + 1 < groups then stage2.getD ((g + 1) * 3 + 1) E32.zero else wrap.getD 1 E32.zero)
      (stage2.getD (g * 3 + 1) E32.zero)
    let d2 := E32.sub (if g + 1 < groups then stage2.getD ((g + 1) * 3 + 2) E32.zero else wrap.getD 2 E32.zero)
      (stage2.getD (g * 3 + 2) E32.zero)
    let gc := groupConstraint32 msgs mults #[d0, d1, d2]
    let out' := ((out.push (gc.getD 0 E32.zero)).push (gc.getD 1 E32.zero)).push (gc.getD 2 E32.zero)
    logupGroupsLoop lookups buf stage2 beta gamma wrap size groups (g + 1) rem out'

def rowVar32 (v : RowValues E32) (col : ColRef) : E32 :=
  let row :=
    match col.source, col.next with
    | .preprocessed, false => v.preprocessed
    | .preprocessed, true => v.preprocessedNext
    | .main, false => v.main
    | .main, true => v.mainNext
    | .stage2, false => v.stage2
    | .stage2, true => v.stage2Next
  row.getD col.index E32.zero

def evalNode32 (v : RowValues E32) (buf : Array E32) : Node F32 → E32
  | .const c => E32.embed c
  | .var col => rowVar32 v col
  | .pub idx => v.publics.getD idx E32.zero
  | .isFirstRow => v.isFirstRow
  | .isLastRow => v.isLastRow
  | .isTransition => v.isTransition
  | .add a b => E32.add (buf.getD a E32.zero) (buf.getD b E32.zero)
  | .sub a b => E32.sub (buf.getD a E32.zero) (buf.getD b E32.zero)
  | .mul a b => E32.mul (buf.getD a E32.zero) (buf.getD b E32.zero)
  | .neg a => E32.neg (buf.getD a E32.zero)

def graphSweepLoop32 (nodes : Array (Node F32)) (v : RowValues E32) :
    Nat → Nat → Array E32 → Array E32
  | _, 0, buf => buf
  | i, rem + 1, buf =>
    if h : i < nodes.size then
      graphSweepLoop32 nodes v (i + 1) rem (buf.push (evalNode32 v buf nodes[i]))
    else buf

def collectZeroValsLoop (zeros : Array Nat) (buf : Array E32) :
    Nat → Nat → Array E32 → Array E32
  | _, 0, acc => acc
  | i, rem + 1, acc =>
    if h : i < zeros.size then
      collectZeroValsLoop zeros buf (i + 1) rem (acc.push (buf.getD zeros[i] E32.zero))
    else acc

def foldCompositionLoop (vals : Array E32) (alpha : E32) : Nat → Nat → E32 → E32
  | _, 0, folded => folded
  | i, rem + 1, folded =>
    if h : i < vals.size then
      foldCompositionLoop vals alpha (i + 1) rem (E32.add (E32.mul folded alpha) vals[i])
    else folded

def fromExtBasis3 (row : Array E32) (base : Nat) : E32 :=
  let s0 := E32.zero
  let s1 := if base < row.size then E32.add s0 (E32.mul (row.getD base E32.zero) basisE0) else s0
  let s2 := if base + 1 < row.size then E32.add s1 (E32.mul (row.getD (base + 1) E32.zero) basisE1) else s1
  if base + 2 < row.size then E32.add s2 (E32.mul (row.getD (base + 2) E32.zero) basisE2) else s2

def quotientValueLoop32 (zetaPowN : E32) (row : Array E32) : Nat → Nat → E32 → E32 → E32
  | _, 0, acc, _ => acc
  | i, rem + 1, acc, pow =>
    let chunk := fromExtBasis3 row (i * 3)
    quotientValueLoop32 zetaPowN row (i + 1) rem (E32.add acc (E32.mul pow chunk)) (E32.mul pow zetaPowN)

def circuitOk32 (c : Circuit F32) (k : Nat) (beta gamma acc nextAcc alpha zeta : E32)
    (preprocessed main stage2 : Array (Array E32)) (quotientRow : Array E32) : Bool :=
  let zetaPow := E32.powTwo zeta k
  let vanishing := E32.sub zetaPow E32.one
  let gInv := F32.inv (F32.twoAdicGenerator k)
  let last := E32.embed gInv
  let isFirstRow := E32.mul vanishing (E32.inv (E32.sub zeta E32.one))
  let isLastRow := E32.mul vanishing (E32.inv (E32.sub zeta last))
  let isTransition := E32.sub zeta last
  let invVanishing := E32.inv vanishing
  let publics : Array E32 :=
    #[E32.embed beta.c0, E32.embed beta.c1, E32.embed beta.c2,
      E32.embed gamma.c0, E32.embed gamma.c1, E32.embed gamma.c2,
      E32.embed acc.c0, E32.embed acc.c1, E32.embed acc.c2,
      E32.embed nextAcc.c0, E32.embed nextAcc.c1, E32.embed nextAcc.c2]
  let view : RowValues E32 :=
    { preprocessed := preprocessed.getD 0 #[]
      preprocessedNext := preprocessed.getD 1 #[]
      main := main.getD 0 #[]
      mainNext := main.getD 1 #[]
      stage2 := stage2.getD 0 #[]
      stage2Next := stage2.getD 1 #[]
      publics := publics
      isFirstRow, isLastRow, isTransition }
  let buf := graphSweepLoop32 c.graph.nodes view 0 c.graph.nodes.size
    (Array.emptyWithCapacity c.graph.nodes.size)
  let lastRowVal := F32.mul (F32.ofNat (2 ^ k)) (F32.twoAdicGenerator k)
  let invLastRow := E32.embed (F32.inv lastRowVal)
  let ds0 := E32.mul (E32.sub (publics.getD 9 E32.zero) (publics.getD 6 E32.zero)) invLastRow
  let ds1 := E32.mul (E32.sub (publics.getD 10 E32.zero) (publics.getD 7 E32.zero)) invLastRow
  let ds2 := E32.mul (E32.sub (publics.getD 11 E32.zero) (publics.getD 8 E32.zero)) invLastRow
  let wrap : Array E32 :=
    #[E32.add (view.stage2Next.getD 0 E32.zero) (E32.mul isLastRow ds0),
      E32.add (view.stage2Next.getD 1 E32.zero) (E32.mul isLastRow ds1),
      E32.add (view.stage2Next.getD 2 E32.zero) (E32.mul isLastRow ds2)]
  let betaArr : Array E32 := #[publics.getD 0 E32.zero, publics.getD 1 E32.zero, publics.getD 2 E32.zero]
  let gammaArr : Array E32 := #[publics.getD 3 E32.zero, publics.getD 4 E32.zero, publics.getD 5 E32.zero]
  let size := max c.lookupGroupSize 1
  let groups := max ((c.graph.lookups.size + (size - 1)) / size) 1
  let vals0 := collectZeroValsLoop c.graph.zeros buf 0 c.graph.zeros.size
    (Array.emptyWithCapacity (c.graph.zeros.size + groups * 3))
  let vals := logupGroupsLoop c.graph.lookups buf view.stage2 betaArr gammaArr wrap size groups
    0 groups vals0
  let comp := foldCompositionLoop vals alpha 0 vals.size E32.zero
  let qd := nextPow2 (max c.maxConstraintDegree 2 - 1)
  let qVal := quotientValueLoop32 zetaPow quotientRow 0 qd E32.zero E32.one
  E32.beq (E32.mul comp invVanishing) qVal

def constraintsOkLoop32 (sys : System F32 Digest) (proof : ShardProof32)
    (beta gamma acc alpha zeta : E32) : List Nat → Nat → Bool
  | [], _ => true
  | ci :: rest, pos =>
    let inAcc := if pos == 0 then acc else proof.intermediateAccumulators.getD (pos - 1) E32.zero
    let outAcc := proof.intermediateAccumulators.getD pos E32.zero
    let ok := circuitOk32 (sys.circuits.getD ci default) (proof.logDegrees.getD pos 0)
      beta gamma inAcc outAcc alpha zeta
      (preprocessedRows32 sys proof ci) (proof.stage1Opened.getD pos MatE32.empty).rows
      (proof.stage2Opened.getD pos MatE32.empty).rows ((proof.quotientOpened.getD pos MatE32.empty).rows.getD 0 #[])
    if ok then constraintsOkLoop32 sys proof beta gamma acc alpha zeta rest (pos + 1) else false

def verifyTensorMultiArity32 (init : ChallengerState) (sys : System F32 Digest)
    (claims : Array (Array F32)) (proof : ShardProof32) : Bool :=
  if !shapeOkStark32 sys proof then false
  else if !E32.beq (residual32 proof) E32.zero then false
  else
    let s1 := observeFirstMessage32 init sys proof claims
    let (beta, gamma, s2) := lookupChallenges32 s1
    let (accOk, accVal) := claimsAccumulatorLoop32 beta gamma claims 0 claims.size true E32.zero
    if !accOk then false
    else
      let ch := mainChallenges32 s2 proof
      let oClaims := openingClaims32 sys proof ch.zeta
      zetaOk32 proof ch.zeta &&
        tensorCapOk32 sys.fri (claimShape32 oClaims) &&
        verifyClaimsFromTensorMultiArity32 ch.state sys.fri oClaims proof.openingProof &&
        constraintsOkLoop32 sys proof beta gamma accVal ch.alpha ch.zeta
          (activeIndices32 proof.active) 0

/-! ## Section 9: Framed Entry Point (`verifyEp1BalancedCompiled`) & Spec -/

def allClaimsLenLe (claims : Array (Array F32)) (maxLen : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < claims.size then
      if claims[i].size ≤ maxLen then allClaimsLenLe claims maxLen (i + 1) rem else false
    else true

def allZeroF32Loop (xs : Array F32) : Nat → Nat → Bool
  | _, 0 => true
  | i, rem + 1 =>
    if h : i < xs.size then
      if F32.beq xs[i] F32.zero then allZeroF32Loop xs (i + 1) rem else false
    else true

/-- Transparent Endpoint 1 compact outer verifier for the `"balanced"` profile,
taking raw `(vkBytes, claimsBytes, compactBytes)`. -/
def verifyCompactBalanced32 (vkBytes claimsBytes compactBytes : ByteArray) : Bool :=
  match readKeyRaw32 vkBytes with
  | none => false
  | some key =>
    if !keyParamsBeq key.params balancedKeyParams then false
    else if !keyCheck32 key then false
    else
      match keyToSystem32 key with
      | none => false
      | some sys =>
        match decodeClaims32 claimsBytes, decodeCompactV6_32 key compactBytes with
        | some claims, some p =>
          decide (claims.size ≤ 4) &&
            allClaimsLenLe claims 64 0 claims.size &&
            allZeroF32Loop p.openingProof.commitPowWitnesses 0 p.openingProof.commitPowWitnesses.size &&
            verifyTensorMultiArity32 (v6SingleInit32 key) sys claims p
        | _, _ => false

/-- Parse a length-prefixed `(vkBytes, claimsBytes, compactBytes)` frame:
`[u32 LE vkLen][vkBytes][u32 LE claimsLen][claimsBytes][u32 LE compactLen][compactBytes]`
with exact EOF. -/
def decodeEp1Frame (bs : ByteArray) : Option (ByteArray × ByteArray × ByteArray) :=
  match readU32 bs 0 with
  | none => none
  | some (vkLen, p1) =>
    if vkLen > bs.size - p1 then none
    else
      let vkBytes := extractBytes bs p1 vkLen
      let p2 := p1 + vkLen
      match readU32 bs p2 with
      | none => none
      | some (claimsLen, p3) =>
        if claimsLen > bs.size - p3 then none
        else
          let claimsBytes := extractBytes bs p3 claimsLen
          let p4 := p3 + claimsLen
          match readU32 bs p4 with
          | none => none
          | some (compactLen, p5) =>
            if compactLen != bs.size - p5 then none
            else
              let compactBytes := extractBytes bs p5 compactLen
              some (vkBytes, claimsBytes, compactBytes)

/-- Encode `(vkBytes, claimsBytes, compactBytes)` into the canonical length-prefixed frame. -/
def encodeEp1Frame (vkBytes claimsBytes compactBytes : ByteArray) : ByteArray :=
  let b := pushU32 (ByteArray.emptyWithCapacity (12 + vkBytes.size + claimsBytes.size + compactBytes.size)) vkBytes.size
  let b := appendBytes b vkBytes
  let b := pushU32 b claimsBytes.size
  let b := appendBytes b claimsBytes
  let b := pushU32 b compactBytes.size
  appendBytes b compactBytes

/-- **Compiled Endpoint 1 transparent `"balanced"` outer verifier entry point**:
parses a single length-prefixed `ByteArray` frame `(vkBytes, claimsBytes, compactBytes)`
and runs the monomorphized IxCC-friendly verifier twin. -/
def verifyEp1BalancedCompiled (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    verifyCompactBalanced32 vkBytes claimsBytes compactBytes

/-- **Reference specification** for `verifyEp1BalancedCompiled`: parses the exact same frame
and delegates to `Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced"`. -/
def verifyEp1BalancedSpec (bs : ByteArray) : Bool :=
  match decodeEp1Frame bs with
  | none => false
  | some (vkBytes, claimsBytes, compactBytes) =>
    Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced" vkBytes claimsBytes compactBytes

end Ix.Cert.MultiStark.OuterCompiled
