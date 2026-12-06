import Ix.Cert.MultiStark.OuterCompact

/-! # Compiled x86-64 Twin of the Endpoint 1 Balanced Outer Verifier (`Ix.Cert.MultiStark.OuterCompiled`)

Monomorphized, first-order, structurally-recursive twin of the transparent Endpoint 1 compact
outer verifier (`Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced"` /
`CertiFri.Stark.Profile.verifyCompactSingleBytes`), designed for certified IxCC compilation
under `--rc on` with **zero new trust** (Path 1A):

1. Every `Goldilocks` field element stored inside heap structures, options, pairs, graph nodes,
   or arrays is represented as two `UInt32` halves `(lo hi : UInt32)` (`F32`), each `< 2^32 < 2^63`,
   so `LowerRaw.toTagged` never triggers `checked64` `natOverflow`. Arithmetic unpacks into raw
   `UInt64` registers (`add`, `sub`, `neg`, `mul`, `reduce128`, `inv`) and repacks to `(lo, hi)`.
2. All 6 big-`Nat` (`≥ 2^63`) sites in `CertiFriP3` (`uLE`/`u64`/`felt`/`vec`/`encU64`/`encFelt`,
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

`verifyEp1BalancedCompiled_eq` proves exact semantic equality against
`OuterCompact.outerAccepts false "balanced"` for every input `ByteArray`, with standard axioms only. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.OuterCompiled

open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire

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

/-- Goldilocks field element stored in heap objects as two `UInt32` halves `(lo, hi)`.
Both halves are `< 2^32 < 2^63`, so `LowerRaw.toTagged` never triggers `checked64` `natOverflow`. -/
structure F32 where
  lo : UInt32
  hi : UInt32
  deriving DecidableEq, Inhabited

namespace F32

def zero : F32 := ⟨0, 0⟩
def one : F32 := ⟨1, 0⟩
def generator : F32 := ⟨7, 0⟩

@[inline] def beq (a b : F32) : Bool :=
  a.lo == b.lo && a.hi == b.hi

/-- Canonical deserialization from two 32-bit words (`< p = 2^64 - 2^32 + 1`). -/
@[inline] def ofCanonical? (lo hi : UInt32) : Option F32 :=
  if hi == 0xFFFFFFFF && lo != 0 then none else some ⟨lo, hi⟩

/-- Reduce a raw `UInt64` modulo `p = 2^64 - 2^32 + 1` and split into `(lo, hi)`. -/
def ofU64 (x : UInt64) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  let r : UInt64 := if x < p64 then x else x - p64
  ⟨r.toUInt32, (r >>> 32).toUInt32⟩

def add (a b : F32) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  let av : UInt64 := a.lo.toUInt64 ||| (a.hi.toUInt64 <<< 32)
  let bv : UInt64 := b.lo.toUInt64 ||| (b.hi.toUInt64 <<< 32)
  let nb : UInt64 := p64 - bv
  let sum : UInt64 := if nb ≤ av then av - nb else av + bv
  let r : UInt64 := if sum < p64 then sum else sum - p64
  ⟨r.toUInt32, (r >>> 32).toUInt32⟩

def sub (a b : F32) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  let av : UInt64 := a.lo.toUInt64 ||| (a.hi.toUInt64 <<< 32)
  let bv : UInt64 := b.lo.toUInt64 ||| (b.hi.toUInt64 <<< 32)
  let diff : UInt64 := if bv ≤ av then av - bv else av + (p64 - bv)
  let r : UInt64 := if diff < p64 then diff else diff - p64
  ⟨r.toUInt32, (r >>> 32).toUInt32⟩

def neg (a : F32) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  let av : UInt64 := a.lo.toUInt64 ||| (a.hi.toUInt64 <<< 32)
  let d : UInt64 := p64 - av
  let r : UInt64 := if d < p64 then d else d - p64
  ⟨r.toUInt32, (r >>> 32).toUInt32⟩

def mul (a b : F32) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  let eps : UInt64 := 0xFFFFFFFF
  let a0 : UInt64 := a.lo.toUInt64
  let a1 : UInt64 := a.hi.toUInt64
  let b0 : UInt64 := b.lo.toUInt64
  let b1 : UInt64 := b.hi.toUInt64
  let mid : UInt64 := a0 * b1 + ((a0 * b0) >>> 32)
  let mid2 : UInt64 := a1 * b0 + (mid &&& eps)
  let hi : UInt64 := a1 * b1 + (mid >>> 32) + (mid2 >>> 32)
  let av : UInt64 := a0 ||| (a1 <<< 32)
  let bv : UInt64 := b0 ||| (b1 <<< 32)
  let lo : UInt64 := av * bv
  let hh : UInt64 := hi >>> 32
  let hl : UInt64 := hi &&& eps
  let t0 : UInt64 := if lo < hh then lo - hh - eps else lo - hh
  let t1 : UInt64 := hl * eps
  let t2 : UInt64 := t0 + t1
  let u : UInt64 := if t2 < t1 then t2 + eps else t2
  let r : UInt64 := if u < p64 then u else u - p64
  ⟨r.toUInt32, (r >>> 32).toUInt32⟩

/-- Bounded-fuel extended Euclidean inverse on raw `UInt64` registers (128 steps; Lamé's
theorem guarantees termination in at most 93 steps for all inputs `< 2^64`). -/
def invLoop : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Bool → F32
  | 0, _, _, _, _, _ => ⟨0, 0⟩
  | fuel + 1, r0, r1, t0, t1, odd =>
    let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
    if r1 ≤ 1 then
      if r1 == 1 then
        let u : UInt64 := if odd then p64 - t1 else t1
        let r : UInt64 := if u < p64 then u else u - p64
        ⟨r.toUInt32, (r >>> 32).toUInt32⟩
      else ⟨0, 0⟩
    else
      invLoop fuel r1 (r0 % r1) t1 (t0 + (r0 / r1) * t1) (!odd)

def inv (a : F32) : F32 :=
  let p64 : UInt64 := (0 : UInt64) - (0xFFFFFFFF : UInt64)
  let av : UInt64 := a.lo.toUInt64 ||| (a.hi.toUInt64 <<< 32)
  invLoop 128 p64 av 0 1 false

/-- Append the 8 little-endian bytes of `a`. -/
@[inline] def pushBytes (buf : ByteArray) (a : F32) : ByteArray :=
  pushU32W (pushU32W buf a.lo) a.hi

/-- Two-adic generators of Goldilocks for `bits ≤ 32`, stored directly as `(lo, hi : UInt32)`. -/
def twoAdicGenerator : Nat → F32
  | 0  => ⟨0x00000001, 0x00000000⟩
  | 1  => ⟨0x00000000, 0xffffffff⟩
  | 2  => ⟨0x00000000, 0x00010000⟩
  | 3  => ⟨0xff000001, 0xfffffffe⟩
  | 4  => ⟨0x00000001, 0xefffffff⟩
  | 5  => ⟨0xffffc000, 0x00003fff⟩
  | 6  => ⟨0x00000000, 0x00000080⟩
  | 7  => ⟨0x08000001, 0xf80007ff⟩
  | 8  => ⟨0xe60ca966, 0xbf79143c⟩
  | 9  => ⟨0x5c411f4e, 0x1905d02a⟩
  | 10 => ⟨0x8bfed972, 0x9d8f2ad7⟩
  | 11 => ⟨0x1da1c8cf, 0x0653b480⟩
  | 12 => ⟨0x959dfcb6, 0xf2c35199⟩
  | 13 => ⟨0x35d17997, 0x1544ef23⟩
  | 14 => ⟨0x10bba1e2, 0xe0ee0993⟩
  | 15 => ⟨0x2306baac, 0xf6b2cffe⟩
  | 16 => ⟨0xbf79450e, 0x54df9630⟩
  | 17 => ⟨0xaa3d8a0e, 0xabd0a6e8⟩
  | 18 => ⟨0x05f9beac, 0x81281a7b⟩
  | 19 => ⟨0x8caa3302, 0xfbd41c6b⟩
  | 20 => ⟨0x5e93e76d, 0x30ba2ecd⟩
  | 21 => ⟨0x32322654, 0xf502aef5⟩
  | 22 => ⟨0xe67246b5, 0x4b2a18ad⟩
  | 23 => ⟨0x36fbc98b, 0xea9d5a13⟩
  | 24 => ⟨0xc307e171, 0x86cdcc31⟩
  | 25 => ⟨0x6ecfefd8, 0x4bbaf597⟩
  | 26 => ⟨0x78d6e286, 0xed41d05b⟩
  | 27 => ⟨0x915a171d, 0x10d78dd8⟩
  | 28 => ⟨0x004a4485, 0x59049500⟩
  | 29 => ⟨0xa46d2666, 0xdfa8c93b⟩
  | 30 => ⟨0xb86a0845, 0x7e9bd009⟩
  | 31 => ⟨0x5588e659, 0x400a7f75⟩
  | 32 => ⟨0xda58878c, 0x185629dc⟩
  | _  => ⟨0, 0⟩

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
      | some (v, p2) => some (.const ⟨v.toUInt32, 0⟩, p2)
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
    CertiFri.Stark.Challenges ChallengerState E32 :=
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
          decide (claims.size ≤ 1) &&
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

/-! ## Section 10: Exact Semantic Equality Proof (`verifyEp1BalancedCompiled_eq`) -/

section Proofs

/-! ### 10.1 Basic Arithmetic, `ByteArray`, and `Array` Helpers -/

private theorem natLog2Fuel_eq : ∀ (fuel x acc : Nat), x < 2 ^ fuel →
    natLog2Fuel fuel x acc = Nat.log2 x + acc
  | 0, x, acc, hx => by
    have hx0 : x = 0 := by omega
    subst hx0
    have h0 : Nat.log2 0 = 0 := by decide
    simp [natLog2Fuel, h0]
  | fuel + 1, x, acc, hx => by
    unfold natLog2Fuel
    by_cases hle : x ≤ 1
    · simp only [hle, ↓reduceIte]
      have hlog : Nat.log2 x = 0 := by
        cases x with
        | zero => decide
        | succ n =>
          have hn : n = 0 := by omega
          subst hn; decide
      omega
    · simp only [hle, ↓reduceIte]
      have hge : 2 ≤ x := by omega
      have hlt : x / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
        omega
      rw [natLog2Fuel_eq fuel (x / 2) (acc + 1) hlt]
      have hxlog : x.log2 = (x / 2).log2 + 1 := by
        rw [Nat.log2_def]; simp only [hge, ↓reduceIte]
      omega

private theorem natLog2_eq {n : Nat} (hn : n < 2 ^ 64) : natLog2 n = Nat.log2 n := by
  unfold natLog2
  rw [natLog2Fuel_eq 64 n 0 hn, Nat.add_zero]

private theorem two_pow_unique {a b n : Nat} (ha1 : n ≤ 2 ^ a) (ha2 : 2 ^ a < 2 * n)
    (hb1 : n ≤ 2 ^ b) (hb2 : 2 ^ b < 2 * n) : 2 ^ a = 2 ^ b := by
  by_cases h : a = b
  · rw [h]
  · exfalso
    rcases Nat.lt_or_gt_of_ne h with hlt | hgt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hlt
      rw [Nat.pow_succ] at this; omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hgt
      rw [Nat.pow_succ] at this; omega

private theorem nextPow2Fuel_spec :
    ∀ (fuel n k : Nat),
      n ≤ 2 ^ k * 2 ^ fuel →
      (k = 0 ∨ 2 ^ (k - 1) < n) →
      ∃ m, nextPow2Fuel fuel n (2 ^ k) = 2 ^ m ∧ n ≤ 2 ^ m ∧ (m = 0 ∨ 2 ^ (m - 1) < n)
  | 0, n, k, hle, hprev => by
    simp only [Nat.pow_zero, Nat.mul_one] at hle
    exact ⟨k, rfl, hle, hprev⟩
  | fuel + 1, n, k, hle, hprev => by
    unfold nextPow2Fuel
    by_cases hnk : n ≤ 2 ^ k
    · simp only [hnk, ↓reduceIte]
      exact ⟨k, rfl, hnk, hprev⟩
    · simp only [hnk, ↓reduceIte]
      have hpow : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
      rw [hpow]
      have hle' : n ≤ 2 ^ (k + 1) * 2 ^ fuel := by
        rw [Nat.pow_succ, ← Nat.mul_assoc] at hle
        rw [Nat.pow_succ]
        have : 2 ^ k * 2 ^ fuel * 2 = 2 ^ k * 2 * 2 ^ fuel := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ fuel) 2, ← Nat.mul_assoc]
        omega
      exact nextPow2Fuel_spec fuel n (k + 1) hle' (Or.inr (by simpa using Nat.lt_of_not_ge hnk))

private theorem nextPow2_eq {n : Nat} (hn : n ≤ 2 ^ 64) : nextPow2 n = Nat.nextPowerOfTwo n := by
  by_cases hn0 : n ≤ 1
  · cases n with
    | zero =>
      have h1 : nextPow2 0 = 1 := rfl
      have hle : Nat.nextPowerOfTwo 0 ≤ 1 := Nat.nextPowerOfTwo_le (by omega) ⟨0, rfl⟩
      obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo 0
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      have h1 : nextPow2 1 = 1 := rfl
      have h2 : Nat.nextPowerOfTwo 1 = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
      rw [h1, h2]
  · have hpos : 1 < n := by omega
    obtain ⟨m, hmEq, hmLe, hmPrev⟩ :=
      nextPow2Fuel_spec 64 n 0 (by simpa using hn) (Or.inl rfl)
    have hnpEq : nextPow2 n = 2 ^ m := hmEq
    have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hmLe; omega
    have hmLt : 2 ^ m < 2 * n := by
      rcases hmPrev with rfl | hlt
      · exact absurd rfl hm0
      · have : m = (m - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
    obtain ⟨j, hjEq⟩ := Nat.isPowerOfTwo_nextPowerOfTwo n
    have hjLe : n ≤ 2 ^ j := hjEq ▸ Nat.le_nextPowerOfTwo n
    have hjLeM : 2 ^ j ≤ 2 ^ m := hjEq ▸ Nat.nextPowerOfTwo_le hmLe ⟨m, rfl⟩
    have hjLt : 2 ^ j < 2 * n := by omega
    rw [hnpEq, hjEq]
    exact two_pow_unique hmLe hmLt hjLe hjLt

private theorem appendBytesLoop_data (b : ByteArray) :
    ∀ (rem i : Nat) (acc : ByteArray), i + rem ≤ b.size →
      (appendBytesLoop b i rem acc).data.toList = acc.data.toList ++ (b.data.toList.drop i).take rem
  | 0, _, acc, _ => by simp [appendBytesLoop]
  | rem + 1, i, acc, h => by
    unfold appendBytesLoop
    have hi : i < b.data.size := by simp only [ByteArray.size] at h; omega
    have hiL : i < b.data.toList.length := by simpa using hi
    rw [appendBytesLoop_data b rem (i + 1) _ (by omega)]
    rw [List.drop_eq_getElem_cons hiL, List.take_succ_cons]
    simp only [ByteArray.push, Array.toList_push, Array.getD, hi, ↓reduceDIte,
      Array.getElem_toList, List.append_assoc, List.singleton_append]
    rfl

private theorem appendBytes_eq (a b : ByteArray) : appendBytes a b = a ++ b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  unfold appendBytes
  have h1 := appendBytesLoop_data b b.size 0 a (by omega)
  have hsz : b.size = b.data.toList.length := Array.length_toList.symm
  rw [List.drop_zero, hsz, List.take_length] at h1
  rw [ByteArray.toList_data_append, hsz]
  exact h1

private theorem listGetDNat_eq : ∀ (xs : List Nat) (i d : Nat), listGetDNat xs i d = xs.getD i d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, d => listGetDNat_eq xs n d

private theorem listGetDMatShapes_eq :
    ∀ (xs : List (List MatrixShape)) (i : Nat) (d : List MatrixShape),
      listGetDMatShapes xs i d = xs.getD i d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, d => listGetDMatShapes_eq xs n d

private theorem listGetDE32Arr_eq :
    ∀ (xs : List (Array E32)) (i : Nat) (d : Array E32),
      listGetDE32Arr xs i d = xs.getD i d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, d => listGetDE32Arr_eq xs n d

private theorem arrayToListRev_aux {α : Type} (loop : Array α → Nat → List α → List α)
    (h0 : ∀ xs acc, loop xs 0 acc = acc)
    (hs : ∀ xs rem acc, loop xs (rem + 1) acc =
      if h : rem < xs.size then loop xs rem (xs[rem] :: acc) else loop xs rem acc)
    (xs : Array α) : ∀ (rem : Nat) (acc : List α), rem ≤ xs.size →
      loop xs rem acc = xs.toList.take rem ++ acc
  | 0, acc, _ => by rw [h0]; simp
  | rem + 1, acc, hle => by
    rw [hs]
    have hr : rem < xs.size := by omega
    have hrL : rem < xs.toList.length := by simpa using hr
    simp only [hr, ↓reduceDIte]
    rw [arrayToListRev_aux loop h0 hs xs rem _ (by omega), List.take_succ_eq_append_getElem hrL]
    simp [List.append_assoc]

private theorem arrayToListDims_eq (xs : Array Dimensions) : arrayToListDims xs = xs.toList := by
  unfold arrayToListDims
  rw [arrayToListRev_aux arrayToListDimsRev (fun _ _ => rfl) (fun _ _ _ => rfl) xs xs.size [] (Nat.le_refl _)]
  simp [← Array.length_toList]

private theorem arrayToListDigest_eq (xs : Array Digest) : arrayToListDigest xs = xs.toList := by
  unfold arrayToListDigest
  rw [arrayToListRev_aux arrayToListDigestRev (fun _ _ => rfl) (fun _ _ _ => rfl) xs xs.size [] (Nat.le_refl _)]
  simp [← Array.length_toList]

private theorem arrayToListF32Rows_eq (xs : Array (Array F32)) : arrayToListF32Rows xs = xs.toList := by
  unfold arrayToListF32Rows
  rw [arrayToListRev_aux arrayToListF32RowsRev (fun _ _ => rfl) (fun _ _ _ => rfl) xs xs.size [] (Nat.le_refl _)]
  simp [← Array.length_toList]

private theorem arrayToListE32Rows_eq (xs : Array (Array E32)) : arrayToListE32Rows xs = xs.toList := by
  unfold arrayToListE32Rows
  rw [arrayToListRev_aux arrayToListE32RowsRev (fun _ _ => rfl) (fun _ _ _ => rfl) xs xs.size [] (Nat.le_refl _)]
  simp [← Array.length_toList]

private theorem bytesEqLoop_eq (a b : ByteArray) :
    ∀ (rem i : Nat), i + rem ≤ a.size → i + rem ≤ b.size →
      (bytesEqLoop a b i rem = true ↔
        ∀ k, i ≤ k → k < i + rem → a.data[k]? = b.data[k]?)
  | 0, i, _, _ => by
    simp only [bytesEqLoop, true_iff]
    intro k h1 h2; omega
  | rem + 1, i, ha, hb => by
    unfold bytesEqLoop
    have hi1 : i < a.size := by omega
    have hi2 : i < b.size := by omega
    simp only [hi1, hi2, ↓reduceDIte]
    have hget1 : a.data[i]? = some (a.get i hi1) := by
      simp [ByteArray.get, Array.getElem?_eq_getElem hi1]
    have hget2 : b.data[i]? = some (b.get i hi2) := by
      simp [ByteArray.get, Array.getElem?_eq_getElem hi2]
    by_cases heq : a.get i hi1 == b.get i hi2
    · simp only [heq, ↓reduceIte]
      rw [bytesEqLoop_eq a b rem (i + 1) (by omega) (by omega)]
      have heqv : a.get i hi1 = b.get i hi2 := beq_iff_eq.mp heq
      constructor
      · intro h k h1 h2
        by_cases hki : k = i
        · subst hki; rw [hget1, hget2, heqv]
        · exact h k (by omega) (by omega)
      · intro h k h1 h2; exact h k (by omega) (by omega)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have hi := hall i (Nat.le_refl _) (by omega)
      rw [hget1, hget2, Option.some.injEq] at hi
      exact heq (beq_iff_eq.mpr hi)

private theorem bytesEq_eq (a b : ByteArray) :
    bytesEq a b = (a.data.toList == b.data.toList) := by
  apply Bool.eq_iff_iff.mpr
  unfold bytesEq
  by_cases hsz : a.size == b.size
  · simp only [hsz, ↓reduceIte, beq_iff_eq]
    have hsz' : a.size = b.size := beq_iff_eq.mp hsz
    rw [bytesEqLoop_eq a b a.size 0 (by omega) (by omega)]
    constructor
    · intro h
      apply List.ext_getElem
      · change a.size = b.size; exact hsz'
      · intro k hk1 hk2
        have hka : k < a.data.size := by simpa [Array.length_toList] using hk1
        have hkb : k < b.data.size := by simpa [Array.length_toList] using hk2
        have hk := h k (Nat.zero_le _) (by change k < 0 + a.data.size; omega)
        rw [Array.getElem?_eq_getElem hka, Array.getElem?_eq_getElem hkb, Option.some.injEq] at hk
        exact hk
    · intro hlist k _ hk
      have hka : k < a.data.size := by rw [Nat.zero_add] at hk; exact hk
      have hkb : k < b.data.size := by
        have : a.data.size = b.data.size := hsz'
        omega
      rw [Array.getElem?_eq_getElem hka, Array.getElem?_eq_getElem hkb, Option.some.injEq]
      have hget := congrArg (fun l => l[k]?) hlist
      rw [Array.getElem?_toList, Array.getElem?_toList,
        Array.getElem?_eq_getElem hka, Array.getElem?_eq_getElem hkb, Option.some.injEq] at hget
      exact hget
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, false_iff]
    intro hlist
    have hlen := congrArg List.length hlist
    simp only [Array.length_toList] at hlen
    exact hsz (beq_iff_eq.mpr hlen)

private theorem byteAt_eq_byteOrZero (b : ByteArray) (i : Nat) :
    byteAt b i = LittleEndian.byteOrZero b i := rfl

private theorem word32At_eq (b : ByteArray) (i : Nat) :
    word32At b i = LittleEndian.word32 b i := rfl

private theorem pushU8_toList (buf : ByteArray) (n : Nat) :
    (pushU8 buf n).data.toList = buf.data.toList ++ [UInt8.ofNat n] := by
  simp [pushU8, ByteArray.push]

private theorem pushU16_toList (buf : ByteArray) (n : Nat) :
    (pushU16 buf n).data.toList = buf.data.toList ++ [UInt8.ofNat n, UInt8.ofNat (n / 256)] := by
  simp [pushU16, ByteArray.push, List.append_assoc]

private theorem pushU32W_toList (buf : ByteArray) (w : UInt32) :
    (pushU32W buf w).data.toList =
      buf.data.toList ++ [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
  simp [pushU32W, ByteArray.push, List.append_assoc]

private theorem uint8_ofNat_toNat_eq (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.ofNat, UInt8.toNat_ofNat]

private theorem uint32_ofNat_toNat_eq (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 := by
  simp [UInt32.ofNat, UInt32.toNat_ofNat]

private theorem uint64_ofNat_toNat_eq (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 := by
  simp [UInt64.ofNat, UInt64.toNat_ofNat]

private theorem uint8_ofNat_uint32_shift (n k : Nat) (hk : k + 8 ≤ 32) :
    (UInt32.ofNat n >>> UInt32.ofNat k).toUInt8 = UInt8.ofNat (n / 2 ^ k) := by
  apply UInt8.toNat_inj.mp
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : (UInt32.ofNat n >>> UInt32.ofNat k).toNat = (n % 2 ^ 32) / 2 ^ k := by
    rw [UInt32.toNat_shiftRight, uint32_ofNat_toNat_eq, hk32, Nat.shiftRight_eq_div_pow]
  rw [UInt32.toNat_toUInt8, h1, uint8_ofNat_toNat_eq]
  have hpow : 2 ^ 32 = 2 ^ k * (256 * 2 ^ (24 - k)) := by
    have : (256 : Nat) = 2 ^ 8 := rfl
    rw [this, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem uint8_ofNat_u32_0 (n : Nat) : (UInt32.ofNat n).toUInt8 = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, uint32_ofNat_toNat_eq, uint8_ofNat_toNat_eq]
  have : (2 ^ 32 : Nat) = 256 * 2 ^ 24 := by decide
  rw [this, Nat.mod_mul_right_mod]

private theorem uint8_ofNat_u32_8 (n : Nat) : (UInt32.ofNat n >>> 8).toUInt8 = UInt8.ofNat (n / 256) :=
  uint8_ofNat_uint32_shift n 8 (by omega)

private theorem uint8_ofNat_u32_16 (n : Nat) : (UInt32.ofNat n >>> 16).toUInt8 = UInt8.ofNat (n / 65536) :=
  uint8_ofNat_uint32_shift n 16 (by omega)

private theorem uint8_ofNat_u32_24 (n : Nat) : (UInt32.ofNat n >>> 24).toUInt8 = UInt8.ofNat (n / 16777216) :=
  uint8_ofNat_uint32_shift n 24 (by omega)

private theorem encLE_4 (n : Nat) :
    encLE 4 n = [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216)] := by
  simp only [encLE, Nat.div_div_eq_div_mul]

private theorem encLE_8 (n : Nat) :
    encLE 8 n =
      [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216),
       UInt8.ofNat (n / 2 ^ 32), UInt8.ofNat (n / 2 ^ 40), UInt8.ofNat (n / 2 ^ 48), UInt8.ofNat (n / 2 ^ 56)] := by
  simp only [encLE, Nat.div_div_eq_div_mul]

private theorem pushU32_toList (buf : ByteArray) (n : Nat) :
    (pushU32 buf n).data.toList = buf.data.toList ++ encU32 n := by
  unfold pushU32 encU32
  rw [pushU32W_toList, encLE_4, uint8_ofNat_u32_0, uint8_ofNat_u32_8, uint8_ofNat_u32_16, uint8_ofNat_u32_24]

private theorem pushU64Nat_toList (buf : ByteArray) (n : Nat) :
    (pushU64Nat buf n).data.toList = buf.data.toList ++ encU64 n := by
  unfold pushU64Nat encU64
  rw [pushU32W_toList, pushU32W_toList, List.append_assoc, encLE_8]
  rw [uint8_ofNat_u32_0, uint8_ofNat_u32_8, uint8_ofNat_u32_16, uint8_ofNat_u32_24]
  rw [uint8_ofNat_u32_0, uint8_ofNat_u32_8, uint8_ofNat_u32_16, uint8_ofNat_u32_24]
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, List.cons_append, List.nil_append]

private theorem digestBeq_eq (a b : Digest) : digestBeq a b = (a == b) := by
  cases a; cases b
  unfold digestBeq
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, Digest.mk.injEq]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  · intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

private theorem emptyWithCapacity_eq_empty (c : Nat) :
    ByteArray.emptyWithCapacity c = ByteArray.empty := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [ByteArray.emptyWithCapacity, ByteArray.empty]

private theorem pushU32W_eq_pushU32 (buf : ByteArray) (w : UInt32) :
    pushU32W buf w = pushU32 buf w.toNat := by
  unfold pushU32
  have hw : UInt32.ofNat w.toNat = w := UInt32.ofNat_toNat
  rw [hw]

private theorem pushDigest_toList (buf : ByteArray) (d : Digest) :
    (pushDigest buf d).data.toList = buf.data.toList ++ encDigest d := by
  unfold pushDigest encDigest
  simp only [pushU32W_eq_pushU32, pushU32_toList, List.append_assoc]

private theorem digestToBytes_eq (d : Digest) : digestToBytes d = d.toBytes := rfl

private theorem repBoolLoop_toList : ∀ (n : Nat) (v : Bool) (acc : Array Bool),
    (repBoolLoop n v acc).toList = acc.toList ++ List.replicate n v
  | 0, _, acc => by simp [repBoolLoop]
  | n + 1, v, acc => by
    simp only [repBoolLoop, repBoolLoop_toList, Array.toList_push, List.replicate_succ,
      List.append_assoc, List.singleton_append]

private theorem replicateBool_eq (n : Nat) (v : Bool) :
    replicateBool n v = Array.replicate n v := by
  apply Array.toList_inj.mp
  simp [replicateBool, repBoolLoop_toList, Array.emptyWithCapacity]

/-! ### 10.2 `F32` ↔ `Goldilocks` and `E32` ↔ `GoldilocksExt3` -/

private def ofG (a : Goldilocks) : F32 :=
  ⟨a.val.toUInt32, (a.val >>> 32).toUInt32⟩

private def ofE (e : GoldilocksExt3) : E32 :=
  ⟨ofG e.c0, ofG e.c1, ofG e.c2⟩

private def packU64 (a : F32) : UInt64 :=
  a.lo.toUInt64 ||| (a.hi.toUInt64 <<< 32)

private theorem nat_or_shiftLeft_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · have hnot : ¬ (k ≤ i) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hd : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      have hm : k - i = (k - i - 1) + 1 := by omega
      calc 2 ^ (k - i) = 2 ^ ((k - i - 1) + 1) := congrArg (2 ^ ·) hm
        _ = 2 * 2 ^ (k - i - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : b * 2 ^ k = 2 ^ i * (2 * (b * 2 ^ (k - i - 1))) := by
      rw [hd, h2]
      have h1 : b * (2 ^ i * (2 * 2 ^ (k - i - 1))) = 2 ^ i * (b * (2 * 2 ^ (k - i - 1))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc]
      have h2' : b * (2 * 2 ^ (k - i - 1)) = 2 * (b * 2 ^ (k - i - 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      rw [h1, h2']
    rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    simp [Nat.add_mul_mod_self_left]
  · have hge : k ≤ i := by omega
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
    simp only [ha0, hge, decide_true, Bool.true_and, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hd : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hd, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem u64_pack_toNat (lo hi : UInt32) :
    (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
  have hlo : lo.toNat < 2 ^ 32 := lo.toNat_lt
  have hhi : hi.toNat < 2 ^ 32 := hi.toNat_lt
  have hsh : (hi.toUInt64 <<< 32).toNat = hi.toNat <<< 32 := by
    rw [UInt64.toNat_shiftLeft]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, UInt32.toNat_toUInt64, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_or, UInt32.toNat_toUInt64, hsh]
  exact nat_or_shiftLeft_eq_add lo.toNat hi.toNat 32 hlo

private theorem packU64_ofG (a : Goldilocks) : packU64 (ofG a) = a.val := by
  apply UInt64.toNat_inj.mp
  unfold packU64 ofG
  rw [u64_pack_toNat]
  have h1 : a.val.toUInt32.toNat = a.val.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 a.val
  have h2 : (a.val >>> 32).toUInt32.toNat = a.val.toNat / 2 ^ 32 := by
    have hv := a.val.toNat_lt
    have hsh : (a.val >>> 32).toNat = a.val.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]
      have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
      rw [h32, Nat.shiftRight_eq_div_pow]
    rw [UInt64.toNat_toUInt32, hsh]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  have := Nat.div_add_mod a.val.toNat (2 ^ 32)
  omega

private theorem ofG_inj {a b : Goldilocks} (h : ofG a = ofG b) : a = b := by
  apply Goldilocks.ext
  rw [← packU64_ofG a, ← packU64_ofG b, h]

private theorem goldilocks_zero_val : Goldilocks.zero.val = 0 := by
  unfold Goldilocks.zero Goldilocks.ofUInt64
  have h : (0 : UInt64) < 0xFFFFFFFF00000001 := by decide
  simp [h]

private theorem goldilocks_one_val : Goldilocks.one.val = 1 := by
  unfold Goldilocks.one Goldilocks.ofUInt64
  have h : (1 : UInt64) < 0xFFFFFFFF00000001 := by decide
  simp [h]

private theorem goldilocks_generator_val : Goldilocks.generator.val = 7 := by
  unfold Goldilocks.generator Goldilocks.ofUInt64
  have h : (7 : UInt64) < 0xFFFFFFFF00000001 := by decide
  simp [h]

private theorem ofG_zero : ofG Goldilocks.zero = F32.zero := by
  unfold ofG F32.zero; rw [goldilocks_zero_val]; decide

private theorem ofG_one : ofG Goldilocks.one = F32.one := by
  unfold ofG F32.one; rw [goldilocks_one_val]; decide

private theorem ofG_generator : ofG Goldilocks.generator = F32.generator := by
  unfold ofG F32.generator; rw [goldilocks_generator_val]; decide

private theorem p64_eq : ((0 : UInt64) - (0xFFFFFFFF : UInt64)) = (0xFFFFFFFF00000001 : UInt64) := by
  decide

private theorem F32.beq_ofG (a b : Goldilocks) : F32.beq (ofG a) (ofG b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [F32.beq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro ⟨h1, h2⟩
    apply ofG_inj
    cases ha : ofG a; cases hb : ofG b
    simp only [ha, hb] at h1 h2
    simp [h1, h2]
  · intro h; subst h; exact ⟨rfl, rfl⟩

private theorem F32.ofU64_eq (x : UInt64) : F32.ofU64 x = ofG (Goldilocks.ofUInt64 x) := by
  unfold F32.ofU64 Goldilocks.ofUInt64 ofG
  dsimp only
  rw [p64_eq]
  by_cases h : x < 0xFFFFFFFF00000001
  · simp [h]
  · simp [h]

private theorem F32.ofCanonical?_eq (lo hi : UInt32) :
    F32.ofCanonical? lo hi =
      (Goldilocks.ofCanonical? (lo.toUInt64 ||| (hi.toUInt64 <<< 32))).map ofG := by
  unfold F32.ofCanonical? Goldilocks.ofCanonical?
  have hpack := u64_pack_toNat lo hi
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  have hlt_iff : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) < (0xFFFFFFFF00000001 : UInt64) ↔
      !(hi == 0xFFFFFFFF && lo != 0) := by
    rw [UInt64.lt_iff_toNat_lt, hpack]
    have hp : (0xFFFFFFFF00000001 : UInt64).toNat = 0xFFFFFFFF00000001 := rfl
    have hff : (hi == 0xFFFFFFFF) = (hi.toNat == 4294967295) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, ← UInt32.toNat_inj]
      rfl
    have hz : (lo != 0) = (lo.toNat != 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq, ← UInt32.toNat_inj]
      rfl
    rw [hp, hff, hz]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      bne_eq_false_iff_eq]
    omega
  by_cases hc : (hi == 0xFFFFFFFF && lo != 0) = true
  · have hnot : ¬ ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) < 0xFFFFFFFF00000001) := by
      rw [hlt_iff, hc]; decide
    simp [hc, hnot]
  · have hlt : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) < 0xFFFFFFFF00000001 := by
      rw [hlt_iff]; simp [hc]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, Option.map_some, Option.some.injEq]
    unfold ofG
    congr 1
    · apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, hpack]; omega
    · apply UInt32.toNat_inj.mp
      have hsh : ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toNat = hi.toNat := by
        rw [UInt64.toNat_shiftRight]
        have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
        rw [h32, Nat.shiftRight_eq_div_pow, hpack]; omega
      rw [UInt64.toNat_toUInt32, hsh, Nat.mod_eq_of_lt hhi]

private theorem F32.add_ofG (a b : Goldilocks) :
    F32.add (ofG a) (ofG b) = ofG (a.add b) := by
  unfold F32.add Goldilocks.add
  dsimp only
  have ha : (ofG a).lo.toUInt64 ||| ((ofG a).hi.toUInt64 <<< 32) = a.val := packU64_ofG a
  have hb : (ofG b).lo.toUInt64 ||| ((ofG b).hi.toUInt64 <<< 32) = b.val := packU64_ofG b
  rw [p64_eq, ha, hb]
  by_cases h : 0xFFFFFFFF00000001 - b.val ≤ a.val
  · simp only [h, ↓reduceIte]; exact F32.ofU64_eq _
  · simp only [h, ↓reduceIte]; exact F32.ofU64_eq _

private theorem F32.sub_ofG (a b : Goldilocks) :
    F32.sub (ofG a) (ofG b) = ofG (a.sub b) := by
  unfold F32.sub Goldilocks.sub
  dsimp only
  have ha : (ofG a).lo.toUInt64 ||| ((ofG a).hi.toUInt64 <<< 32) = a.val := packU64_ofG a
  have hb : (ofG b).lo.toUInt64 ||| ((ofG b).hi.toUInt64 <<< 32) = b.val := packU64_ofG b
  rw [p64_eq, ha, hb]
  by_cases h : b.val ≤ a.val
  · simp only [h, ↓reduceIte]; exact F32.ofU64_eq _
  · simp only [h, ↓reduceIte]; exact F32.ofU64_eq _

private theorem F32.neg_ofG (a : Goldilocks) :
    F32.neg (ofG a) = ofG a.neg := by
  unfold F32.neg Goldilocks.neg
  dsimp only
  have ha : (ofG a).lo.toUInt64 ||| ((ofG a).hi.toUInt64 <<< 32) = a.val := packU64_ofG a
  rw [p64_eq, ha]
  exact F32.ofU64_eq _

private theorem u64_lo_eq (x : UInt64) : x.toUInt32.toUInt64 = x &&& (0xFFFFFFFF : UInt64) := by
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_and]
  have heps : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  rw [heps, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_hi_eq (x : UInt64) : (x >>> 32).toUInt32.toUInt64 = x >>> 32 := by
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  have hx := x.toNat_lt
  have hsh : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftRight_eq_div_pow]
  rw [hsh]; exact Nat.mod_eq_of_lt (by omega)

private theorem F32.mul_ofG (a b : Goldilocks) :
    F32.mul (ofG a) (ofG b) = ofG (a.mul b) := by
  unfold F32.mul Goldilocks.mul Goldilocks.reduce128 Goldilocks.mulHigh
  dsimp only
  have ha : (ofG a).lo.toUInt64 ||| ((ofG a).hi.toUInt64 <<< 32) = a.val := packU64_ofG a
  have hb : (ofG b).lo.toUInt64 ||| ((ofG b).hi.toUInt64 <<< 32) = b.val := packU64_ofG b
  have ha0 : (ofG a).lo.toUInt64 = a.val &&& 0xFFFFFFFF := u64_lo_eq a.val
  have ha1 : (ofG a).hi.toUInt64 = a.val >>> 32 := u64_hi_eq a.val
  have hb0 : (ofG b).lo.toUInt64 = b.val &&& 0xFFFFFFFF := u64_lo_eq b.val
  have hb1 : (ofG b).hi.toUInt64 = b.val >>> 32 := u64_hi_eq b.val
  rw [p64_eq, ha, hb, ha0, ha1, hb0, hb1]
  exact F32.ofU64_eq _

/-- Tail-recursive Fibonacci pair for Lamé's bound on Euclidean inversion steps. -/
private def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => let (a, b) := fibPair n; (b, a + b)

private def fib (n : Nat) : Nat := (fibPair n).1

private theorem fib_succ_succ (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := by
  simp only [fib, fibPair]
  omega

/-- Contrapositive Lamé's theorem: if `F32.invLoop` differs from `Goldilocks.invLoop`
after `fuel` steps with `r1 < r0`, then `fib (fuel + 1) ≤ r1` and `fib (fuel + 2) ≤ r0`. -/
private theorem invLoop_lame :
    ∀ (fuel : Nat) (r0 r1 t0 t1 : UInt64) (odd : Bool),
      r1.toNat < r0.toNat →
      F32.invLoop fuel r0 r1 t0 t1 odd ≠ ofG (Goldilocks.invLoop r0 r1 t0 t1 odd) →
      fib (fuel + 1) ≤ r1.toNat ∧ fib (fuel + 2) ≤ r0.toNat
  | 0, r0, r1, t0, t1, odd, hlt, hne => by
    have hr1 : r1.toNat ≠ 0 := by
      intro hz
      have hr10 : r1 = 0 := UInt64.toNat_inj.mp hz
      subst hr10
      apply hne
      unfold F32.invLoop
      rw [Goldilocks.invLoop.eq_def]
      have hle : (0 : UInt64) ≤ 1 := by decide
      have hne1 : (0 : UInt64) ≠ 1 := by decide
      simp only [hle, hne1, ↓reduceDIte, ↓reduceIte]
      exact ofG_zero.symm
    change fib 1 ≤ r1.toNat ∧ fib 2 ≤ r0.toNat
    have h1 : fib 1 = 1 := rfl
    have h2 : fib 2 = 1 := rfl
    omega
  | fuel + 1, r0, r1, t0, t1, odd, hlt, hne => by
    unfold F32.invLoop at hne
    rw [Goldilocks.invLoop.eq_def] at hne
    dsimp only at hne
    rw [p64_eq] at hne
    by_cases hle : r1 ≤ 1
    · exfalso
      apply hne
      simp only [hle, ↓reduceIte, ↓reduceDIte]
      by_cases h1 : r1 = 1
      · subst h1
        have hb1 : ((1 : UInt64) == 1) = true := by decide
        simp only [hb1, ↓reduceIte]
        cases odd
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact F32.ofU64_eq t1
        · simp only [↓reduceIte]; exact F32.ofU64_eq (0xFFFFFFFF00000001 - t1)
      · have hb : (r1 == 1) = false := beq_false_of_ne h1
        simp only [hb, Bool.false_eq_true, h1, ↓reduceIte]
        exact ofG_zero.symm
    · simp only [hle, ↓reduceIte, ↓reduceDIte] at hne
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hr1_gt1 : 1 < r1.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hle; omega
      have hmod_lt : (r0 % r1).toNat < r1.toNat := by
        rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by omega)
      have ⟨ih1, ih2⟩ := invLoop_lame fuel r1 (r0 % r1) t1 (t0 + r0 / r1 * t1) (!odd) hmod_lt hne
      have hdm : r0.toNat = r1.toNat * (r0.toNat / r1.toNat) + r0.toNat % r1.toNat :=
        (Nat.div_add_mod r0.toNat r1.toNat).symm
      have hq : 1 ≤ r0.toNat / r1.toNat := Nat.div_pos (by omega) (by omega)
      have hmod_eq : (r0 % r1).toNat = r0.toNat % r1.toNat := UInt64.toNat_mod r0 r1
      have hmul : r1.toNat ≤ r1.toNat * (r0.toNat / r1.toNat) := Nat.le_mul_of_pos_right _ (by omega)
      have hfib : fib (fuel + 3) = fib (fuel + 2) + fib (fuel + 1) := fib_succ_succ (fuel + 1)
      change fib (fuel + 2) ≤ r1.toNat ∧ fib (fuel + 3) ≤ r0.toNat
      omega

private theorem fib_130_gt : 2 ^ 64 < fib 130 := by decide

private theorem F32.inv_ofG (a : Goldilocks) : F32.inv (ofG a) = ofG a.inv := by
  unfold F32.inv Goldilocks.inv
  dsimp only
  have ha : (ofG a).lo.toUInt64 ||| ((ofG a).hi.toUInt64 <<< 32) = a.val := packU64_ofG a
  rw [p64_eq, ha]
  by_cases heq : F32.invLoop 128 0xFFFFFFFF00000001 a.val 0 1 false =
      ofG (Goldilocks.invLoop 0xFFFFFFFF00000001 a.val 0 1 false)
  · exact heq
  · exfalso
    have hlt : a.val.toNat < (0xFFFFFFFF00000001 : UInt64).toNat :=
      UInt64.lt_iff_toNat_lt.mp a.canonical
    have ⟨_, hbig⟩ := invLoop_lame 128 0xFFFFFFFF00000001 a.val 0 1 false hlt heq
    have hbig' : fib 130 ≤ (0xFFFFFFFF00000001 : UInt64).toNat := hbig
    have h130 := fib_130_gt
    have hp : (0xFFFFFFFF00000001 : UInt64).toNat < 2 ^ 64 := by decide
    omega

private theorem u64_lo_shift_byte (w : UInt64) (k : Nat) (hk : k + 8 ≤ 32) :
    (w.toUInt32 >>> UInt32.ofNat k).toUInt8 = (w >>> UInt64.ofNat k).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hk64 : (UInt64.ofNat k).toNat % 64 = k := by
    rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : (w.toUInt32 >>> UInt32.ofNat k).toNat = (w.toNat % 2 ^ 32) / 2 ^ k := by
    rw [UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, hk32, Nat.shiftRight_eq_div_pow]
  have h2 : (w >>> UInt64.ofNat k).toNat = w.toNat / 2 ^ k := by
    rw [UInt64.toNat_shiftRight, hk64, Nat.shiftRight_eq_div_pow]
  rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, h1, h2]
  have hpow : 2 ^ 32 = 2 ^ k * (256 * 2 ^ (24 - k)) := by
    have : (256 : Nat) = 2 ^ 8 := rfl
    rw [this, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem u64_hi_shift_byte (w : UInt64) (k : Nat) (hk : k + 8 ≤ 32) :
    ((w >>> 32).toUInt32 >>> UInt32.ofNat k).toUInt8 = (w >>> UInt64.ofNat (32 + k)).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have hw := w.toNat_lt
  have h32 : (w >>> 32).toNat = w.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]
    have : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [this, Nat.shiftRight_eq_div_pow]
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hk64 : (UInt64.ofNat (32 + k)).toNat % 64 = 32 + k := by
    rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : ((w >>> 32).toUInt32 >>> UInt32.ofNat k).toNat = (w.toNat / 2 ^ 32) / 2 ^ k := by
    rw [UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, h32, Nat.mod_eq_of_lt (by omega),
      hk32, Nat.shiftRight_eq_div_pow]
  have h2 : (w >>> UInt64.ofNat (32 + k)).toNat = w.toNat / 2 ^ (32 + k) := by
    rw [UInt64.toNat_shiftRight, hk64, Nat.shiftRight_eq_div_pow]
  rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt8, h1, h2, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem F32.pushBytes_ofG (buf : ByteArray) (a : Goldilocks) :
    F32.pushBytes buf (ofG a) = a.pushBytes buf := by
  unfold F32.pushBytes Goldilocks.pushBytes pushU32W ofG
  dsimp only
  have h0 : a.val.toUInt32.toUInt8 = a.val.toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt32, UInt64.toNat_toUInt8]
    have : (2 ^ 32 : Nat) = 2 ^ 8 * 2 ^ 24 := by decide
    rw [this, Nat.mod_mul_right_mod]
  have h1 : (a.val.toUInt32 >>> 8).toUInt8 = (a.val >>> 8).toUInt8 := u64_lo_shift_byte a.val 8 (by omega)
  have h2 : (a.val.toUInt32 >>> 16).toUInt8 = (a.val >>> 16).toUInt8 := u64_lo_shift_byte a.val 16 (by omega)
  have h3 : (a.val.toUInt32 >>> 24).toUInt8 = (a.val >>> 24).toUInt8 := u64_lo_shift_byte a.val 24 (by omega)
  have h4 : (a.val >>> 32).toUInt32.toUInt8 = (a.val >>> 32).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt32, UInt64.toNat_toUInt8]
    have : (2 ^ 32 : Nat) = 2 ^ 8 * 2 ^ 24 := by decide
    rw [this, Nat.mod_mul_right_mod]
  have h5 : ((a.val >>> 32).toUInt32 >>> 8).toUInt8 = (a.val >>> 40).toUInt8 := u64_hi_shift_byte a.val 8 (by omega)
  have h6 : ((a.val >>> 32).toUInt32 >>> 16).toUInt8 = (a.val >>> 48).toUInt8 := u64_hi_shift_byte a.val 16 (by omega)
  have h7 : ((a.val >>> 32).toUInt32 >>> 24).toUInt8 = (a.val >>> 56).toUInt8 := u64_hi_shift_byte a.val 24 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem F32.twoAdicGenerator_eq (k : Nat) :
    F32.twoAdicGenerator k = ofG (Goldilocks.twoAdicGenerator k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16
  | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 =>
    unfold F32.twoAdicGenerator Goldilocks.twoAdicGenerator Goldilocks.ofUInt64 ofG
    decide
  | n + 33 =>
    unfold F32.twoAdicGenerator Goldilocks.twoAdicGenerator
    have hsz : Goldilocks.twoAdicGenerators.size = 33 := rfl
    have hnone : Goldilocks.twoAdicGenerators[n + 33]? = none :=
      Array.getElem?_eq_none (by omega)
    rw [hnone]; exact ofG_zero.symm

private theorem F32.powBits_ofG (x : Goldilocks) :
    ∀ (bits n : Nat), F32.powBits (ofG x) bits n = ofG (fieldPowBits x bits n)
  | 0, _ => by unfold F32.powBits fieldPowBits; exact ofG_one.symm
  | bits + 1, n => by
    unfold F32.powBits fieldPowBits
    dsimp only
    rw [F32.powBits_ofG x bits (n / 2)]
    by_cases h : n % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]; exact F32.mul_ofG _ _
    · have hb : (n % 2 == 0) = false := beq_false_of_ne h
      simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
      rw [F32.mul_ofG, F32.mul_ofG]; rfl

private theorem F32.pow_ofG (x : Goldilocks) {n : Nat} (hn : n < 2 ^ 64) :
    F32.pow (ofG x) n = ofG (fieldPow x n) := by
  unfold F32.pow fieldPow
  rw [natLog2_eq hn]
  exact F32.powBits_ofG x _ n

private theorem F32.ofNatBits_eq :
    ∀ (bits n : Nat), F32.ofNatBits bits n = ofG (fieldOfNatBits (F := Goldilocks) bits n)
  | 0, _ => by unfold F32.ofNatBits fieldOfNatBits; exact ofG_zero.symm
  | bits + 1, n => by
    unfold F32.ofNatBits fieldOfNatBits
    dsimp only
    rw [F32.ofNatBits_eq bits (n / 2)]
    by_cases h : n % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]; exact F32.add_ofG _ _
    · have hb : (n % 2 == 0) = false := beq_false_of_ne h
      simp only [h, hb, Bool.false_eq_true, ↓reduceIte]
      rw [F32.add_ofG, ← ofG_one, F32.add_ofG]; rfl

private theorem F32.ofNat_eq {n : Nat} (hn : n < 2 ^ 64) :
    F32.ofNat n = ofG (fieldOfNat (F := Goldilocks) n) := by
  unfold F32.ofNat fieldOfNat
  rw [natLog2_eq hn]
  exact F32.ofNatBits_eq _ n

private theorem ofE_zero : ofE GoldilocksExt3.zero = E32.zero := by
  unfold ofE E32.zero GoldilocksExt3.zero; simp only [ofG_zero]

private theorem ofE_one : ofE GoldilocksExt3.one = E32.one := by
  unfold ofE E32.one GoldilocksExt3.one; simp only [ofG_one, ofG_zero]

private theorem E32.beq_ofE (a b : GoldilocksExt3) : E32.beq (ofE a) (ofE b) = (a == b) := by
  cases a; cases b
  unfold E32.beq ofE
  rw [F32.beq_ofG, F32.beq_ofG, F32.beq_ofG]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq, GoldilocksExt3.mk.injEq]
  constructor
  · intro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, h2⟩
  · intro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, h2⟩

private theorem E32.embed_ofG (a : Goldilocks) : E32.embed (ofG a) = ofE (GoldilocksExt3.embed a) := by
  unfold E32.embed ofE GoldilocksExt3.embed; simp only [ofG_zero]

private theorem E32.add_ofE (a b : GoldilocksExt3) : E32.add (ofE a) (ofE b) = ofE (a.add b) := by
  unfold E32.add GoldilocksExt3.add ofE; simp only [F32.add_ofG]

private theorem E32.sub_ofE (a b : GoldilocksExt3) : E32.sub (ofE a) (ofE b) = ofE (a.sub b) := by
  unfold E32.sub GoldilocksExt3.sub ofE; simp only [F32.sub_ofG]

private theorem E32.neg_ofE (a : GoldilocksExt3) : E32.neg (ofE a) = ofE a.neg := by
  unfold E32.neg GoldilocksExt3.neg ofE; simp only [F32.neg_ofG]

private theorem E32.mul_ofE (a b : GoldilocksExt3) : E32.mul (ofE a) (ofE b) = ofE (a.mul b) := by
  unfold E32.mul GoldilocksExt3.mul ofE
  simp only [F32.mul_ofG, F32.add_ofG, F32.sub_ofG]

private theorem E32.adjugate_ofE (a : GoldilocksExt3) :
    E32.adjugate (ofE a) = ofE a.adjugate := by
  unfold E32.adjugate GoldilocksExt3.adjugate ofE
  simp only [F32.mul_ofG, F32.add_ofG, F32.sub_ofG]

private theorem E32.inv_ofE (a : GoldilocksExt3) : E32.inv (ofE a) = ofE a.inv := by
  unfold E32.inv GoldilocksExt3.inv GoldilocksExt3.inv?
  dsimp only
  rw [E32.adjugate_ofE]
  simp only [ofE, F32.mul_ofG, F32.add_ofG, ← ofG_zero, F32.beq_ofG]
  split
  · exact ofE_zero.symm
  · simp only [Option.getD_some, F32.inv_ofG, F32.mul_ofG]

private theorem E32.pushBytes_ofE (buf : ByteArray) (a : GoldilocksExt3) :
    E32.pushBytes buf (ofE a) = a.pushBytes buf := by
  unfold E32.pushBytes GoldilocksExt3.pushBytes ofE
  simp only [F32.pushBytes_ofG]

private theorem E32.powTwo_ofE (x : GoldilocksExt3) :
    ∀ k : Nat, E32.powTwo (ofE x) k = ofE (fieldPowTwo x k)
  | 0 => rfl
  | k + 1 => by
    unfold E32.powTwo fieldPowTwo
    dsimp only
    rw [E32.powTwo_ofE x k]
    exact E32.mul_ofE _ _

/-! ### 10.3 BLAKE3 `B3` ↔ `CertiFri.P3.Blake3` & `DomainSep` -/

private def toB3Node (n : Blake3.Node) : B3Node where
  cv := n.cv
  block := n.block
  counterLo := n.counter.toUInt32
  counterHi := (n.counter >>> 32).toUInt32
  blockLen := n.blockLen
  flags := n.flags

private theorem b3Compress_eq (cv : Digest) (m : Blake3.Block) (c : UInt64) (bl fl : UInt32) :
    b3Compress cv m c.toUInt32 (c >>> 32).toUInt32 bl fl = Blake3.compress cv m c bl fl := rfl

private theorem b3ChainingValue_eq (n : Blake3.Node) :
    b3ChainingValue (toB3Node n) = n.chainingValue := rfl

private theorem b3RootDigest_eq (n : Blake3.Node) :
    b3RootDigest (toB3Node n) = n.rootDigest := rfl

private theorem b3ParentNode_eq (key : Digest) (flags : UInt32) (l r : Digest) :
    b3ParentNode key flags l r = toB3Node (Blake3.parentNodeWith key flags l r) := by
  unfold b3ParentNode toB3Node Blake3.parentNodeWith
  have hlo : (0 : UInt64).toUInt32 = 0 := by decide
  have hhi : ((0 : UInt64) >>> 32).toUInt32 = 0 := by decide
  have hfp : Blake3.flagParent = 4 := rfl
  rw [hlo, hhi, hfp]

private theorem nat_toUInt64_lo (chunk : Nat) :
    chunk.toUInt64.toUInt32 = chunk.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32]
  change (UInt64.ofNat chunk).toNat % 2 ^ 32 = (UInt32.ofNat chunk).toNat
  rw [uint64_ofNat_toNat_eq, uint32_ofNat_toNat_eq]
  have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [hpow, Nat.mod_mul_right_mod]

private theorem nat_toUInt64_hi (chunk : Nat) :
    (chunk.toUInt64 >>> 32).toUInt32 = (chunk >>> 32).toUInt32 := by
  apply UInt32.toNat_inj.mp
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow]
  change (UInt64.ofNat chunk).toNat / 2 ^ 32 % 2 ^ 32 = (UInt32.ofNat (chunk >>> 32)).toNat
  rw [uint64_ofNat_toNat_eq, uint32_ofNat_toNat_eq, Nat.shiftRight_eq_div_pow]
  have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod]

private theorem b3ChainBlocks_eq (flags : UInt32) (src : B3Src) (blockFn : Nat → Blake3.Block)
    (hblk : ∀ i, b3BlockOf src i = blockFn i) (first : Nat) (c : UInt64) :
    ∀ (count j : Nat) (cv : Digest),
      b3ChainBlocks flags src first c.toUInt32 (c >>> 32).toUInt32 count j cv =
        Blake3.chainBlocksWith flags blockFn first c count j cv
  | 0, _, _ => rfl
  | count + 1, j, cv => by
    unfold b3ChainBlocks Blake3.chainBlocksWith
    rw [hblk, b3Compress_eq]
    by_cases h0 : j = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte]
      exact b3ChainBlocks_eq flags src blockFn hblk first c count 1 _
    · have hf : (j == 0) = false := beq_false_of_ne h0
      simp only [h0, hf, Bool.false_eq_true, ↓reduceIte]
      exact b3ChainBlocks_eq flags src blockFn hblk first c count (j + 1) _

private theorem b3ChunkNode_eq (key : Digest) (flags : UInt32) (len : Nat) (src : B3Src)
    (blockFn : Nat → Blake3.Block) (hblk : ∀ i, b3BlockOf src i = blockFn i) (chunk : Nat) :
    b3ChunkNode key flags len src chunk = toB3Node (Blake3.chunkNodeWith key flags len blockFn chunk) := by
  unfold b3ChunkNode Blake3.chunkNodeWith toB3Node
  dsimp only
  simp only [← nat_toUInt64_lo chunk, ← nat_toUInt64_hi chunk,
    b3ChainBlocks_eq flags src blockFn hblk, hblk]
  congr 1
  by_cases hb : max 1 ((min 1024 (len - 1024 * chunk) + 63) / 64) = 1
  · simp only [hb, beq_self_eq_true, ↓reduceIte]; rfl
  · have hbf : (max 1 ((min 1024 (len - 1024 * chunk) + 63) / 64) == 1) = false := beq_false_of_ne hb
    simp only [hb, hbf, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem b3PushChunk_eq (key : Digest) (flags : UInt32) :
    ∀ (stack : List Digest) (cv : Digest) (total : Nat),
      b3PushChunk key flags stack cv total = Blake3.pushChunkWith key flags stack cv total
  | [], _, _ => rfl
  | top :: stack, cv, total => by
    unfold b3PushChunk Blake3.pushChunkWith
    by_cases h : total % 2 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte, b3ParentNode_eq, b3ChainingValue_eq]
      exact b3PushChunk_eq key flags stack _ _
    · have hf : (total % 2 == 0) = false := beq_false_of_ne h
      simp [h, hf]

private theorem b3PushChunks_eq (key : Digest) (flags : UInt32) (len : Nat) (src : B3Src)
    (blockFn : Nat → Blake3.Block) (hblk : ∀ i, b3BlockOf src i = blockFn i) :
    ∀ (count chunk : Nat) (stack : List Digest),
      b3PushChunks key flags len src count chunk stack =
        Blake3.pushChunksWith key flags len blockFn count chunk stack
  | 0, _, _ => rfl
  | count + 1, chunk, stack => by
    unfold b3PushChunks Blake3.pushChunksWith
    rw [b3ChunkNode_eq key flags len src blockFn hblk, b3ChainingValue_eq, b3PushChunk_eq]
    exact b3PushChunks_eq key flags len src blockFn hblk count (chunk + 1) _

private theorem b3Finish_eq (key : Digest) (flags : UInt32) :
    ∀ (stack : List Digest) (node : Blake3.Node),
      b3Finish key flags stack (toB3Node node) = toB3Node (Blake3.finishNodeWith key flags stack node)
  | [], _ => rfl
  | top :: stack, node => by
    unfold b3Finish Blake3.finishNodeWith
    rw [b3ChainingValue_eq, b3ParentNode_eq]
    exact b3Finish_eq key flags stack _

private theorem b3HashWith_eq (key : Digest) (flags : UInt32) (len : Nat) (src : B3Src)
    (blockFn : Nat → Blake3.Block) (hblk : ∀ i, b3BlockOf src i = blockFn i) :
    b3HashWith key flags len src = Blake3.hashBlocksWith key flags len blockFn := by
  unfold b3HashWith Blake3.hashBlocksWith Blake3.rootNodeWith
  dsimp only
  rw [b3PushChunks_eq key flags len src blockFn hblk,
    b3ChunkNode_eq key flags len src blockFn hblk,
    b3Finish_eq, b3RootDigest_eq]

private theorem b3BlockOf_bytes (bs : ByteArray) (i : Nat) :
    b3BlockOf (.bytes bs) i = Blake3.bytesBlock bs i := by
  unfold b3BlockOf Blake3.bytesBlock
  rfl

private theorem b3F32Word_map (row : Array Goldilocks) (i : Nat) :
    b3F32Word (row.map ofG) i =
      ⟨(Hashers.wordOrZero row i).toUInt32, ((Hashers.wordOrZero row i) >>> 32).toUInt32⟩ := by
  unfold b3F32Word Hashers.wordOrZero
  simp only [Array.size_map]
  split
  · next h => simp [Array.getElem_map, ofG]
  · unfold F32.zero; decide

private theorem b3BlockOf_f32Row (row : Array Goldilocks) (i : Nat) :
    b3BlockOf (.f32Row (row.map ofG)) i = Hashers.rowBlock row i := by
  unfold b3BlockOf Hashers.rowBlock Hashers.wordsBlock
  simp only [b3F32Word_map]

private theorem b3E32Word_map (row : Array GoldilocksExt3) (k : Nat) :
    b3E32Word (row.map ofE) k =
      ⟨(Hashers.ext3WordOrZero row k).toUInt32, ((Hashers.ext3WordOrZero row k) >>> 32).toUInt32⟩ := by
  unfold b3E32Word Hashers.ext3WordOrZero
  dsimp only
  simp only [Array.size_map]
  split
  · next h =>
    simp only [Array.getElem_map, Array.getElem?_eq_getElem h, Option.getD_some, ofE]
    cases k % 3 with
    | zero => rfl
    | succ m => cases m <;> rfl
  · next h =>
    have hnone : row[k / 3]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt h)
    simp only [hnone, Option.getD_none]
    have hd0 : (default : GoldilocksExt3).c0.val = 0 := goldilocks_zero_val
    have hd1 : (default : GoldilocksExt3).c1.val = 0 := goldilocks_zero_val
    have hd2 : (default : GoldilocksExt3).c2.val = 0 := goldilocks_zero_val
    have hz : F32.zero = ⟨(0 : UInt64).toUInt32, ((0 : UInt64) >>> 32).toUInt32⟩ := by decide
    cases k % 3 with
    | zero => rw [hd0]; exact hz
    | succ m => cases m with
      | zero => rw [hd1]; exact hz
      | succ _ => rw [hd2]; exact hz

private theorem b3BlockOf_e32Row (row : Array GoldilocksExt3) (i : Nat) :
    b3BlockOf (.e32Row (row.map ofE)) i = Hashers.ext3RowBlock row i := by
  unfold b3BlockOf Hashers.ext3RowBlock Hashers.wordsBlock
  simp only [b3E32Word_map]

private theorem b3CompressMerklePair_eq (l r : Digest) :
    b3CompressMerklePair l r = Blake3.deriveKeyPair v6MerkleCompressKey l r := by
  have hfl : Blake3.flagChunkStart ||| Blake3.flagChunkEnd ||| Blake3.flagRoot ||| Blake3.flagDeriveKeyMaterial = 75 := by
    decide
  have hlo : (0 : UInt64).toUInt32 = 0 := by decide
  have hhi : ((0 : UInt64) >>> 32).toUInt32 = 0 := by decide
  unfold b3CompressMerklePair Blake3.deriveKeyPair
  rw [hfl, ← b3Compress_eq, hlo, hhi]

private theorem b3HashVk_eq (bs : ByteArray) :
    b3HashVk bs = Blake3Domain.verifyingKey.hash bs := by
  unfold b3HashVk Blake3Domain.hash
  exact b3HashWith_eq v6VkKey 64 bs.size (.bytes bs) (Blake3.bytesBlock bs) (b3BlockOf_bytes bs)

private theorem b3HashTranscriptSingle_eq (bs : ByteArray) :
    b3HashTranscriptSingle bs = blake3Transcript .v6Single bs := by
  unfold b3HashTranscriptSingle blake3Transcript Blake3.deriveKeyWithKey Blake3.deriveKeyBlocks
  rw [digestToBytes_eq]
  exact congrArg Digest.toBytes
    (b3HashWith_eq v6TranscriptSingleKey 64 bs.size (.bytes bs) (Blake3.bytesBlock bs) (b3BlockOf_bytes bs))

private theorem b3HashLeafF32_eq (row : Array Goldilocks) :
    b3HashLeafF32 (row.map ofG) = (baseHasherSep .v6Batch).hashRows row := by
  unfold b3HashLeafF32 baseHasherSep Blake3.deriveKeyBlocks
  simp only [Array.size_map]
  exact b3HashWith_eq v6MerkleLeafKey 64 (8 * row.size) (.f32Row (row.map ofG))
    (Hashers.rowBlock row) (b3BlockOf_f32Row row)

private theorem b3HashLeafE32_eq (row : Array GoldilocksExt3) :
    b3HashLeafE32 (row.map ofE) = (ext3HasherSep .v6Batch).hashRows row := by
  unfold b3HashLeafE32 ext3HasherSep Blake3.deriveKeyBlocks
  simp only [Array.size_map]
  exact b3HashWith_eq v6MerkleLeafKey 64 (24 * row.size) (.e32Row (row.map ofE))
    (Hashers.ext3RowBlock row) (b3BlockOf_e32Row row)

/-! ### 10.4 Monomorphic `v6` Single-Proof BLAKE3 Challenger -/

private theorem v6SeedPrefix_eq : v6SeedPrefix = "multi-stark/v6".toUTF8 := by
  apply ByteArray.ext
  decide

private theorem byteArray_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList :=
  ByteArray.toList_data_append

private theorem v6Seed32_eq (p : KeyParams) : v6Seed32 p = v6Seed p := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  unfold v6Seed32 v6Seed
  dsimp only
  rw [v6SeedPrefix_eq]
  cases hp : p.stage1Pinning
  · simp only [Bool.false_eq_true, ↓reduceIte, pushU64Nat_toList, byteArray_append_toList,
      List.append_assoc, List.append_nil]
  · simp only [↓reduceIte, pushU64Nat_toList, byteArray_append_toList, List.append_assoc]

private theorem chalObserveBytes_eq (s : ChallengerState) (bs : ByteArray) :
    chalObserveBytes s bs = s.observeBytes bs := by
  unfold chalObserveBytes ChallengerState.observeBytes
  rw [appendBytes_eq]

private theorem chalObserveBase_eq (s : ChallengerState) (a : Goldilocks) :
    chalObserveBase s (ofG a) = challenger3V6Single.observe s (.base a) := by
  unfold chalObserveBase challenger3V6Single challenger3Sep challenger3With ChallengerState.observe3
  dsimp only
  rw [chalObserveBytes_eq, F32.pushBytes_ofG, emptyWithCapacity_eq_empty]

private theorem chalObserveExt_eq (s : ChallengerState) (e : GoldilocksExt3) :
    chalObserveExt s (ofE e) = challenger3V6Single.observe s (.ext e) := by
  unfold chalObserveExt challenger3V6Single challenger3Sep challenger3With ChallengerState.observe3
  dsimp only
  rw [chalObserveBytes_eq, E32.pushBytes_ofE, emptyWithCapacity_eq_empty]

private theorem chalObserveDigest_eq (s : ChallengerState) (d : Digest) :
    chalObserveDigest s d = challenger3V6Single.observe s (.digest d) := by
  unfold chalObserveDigest challenger3V6Single challenger3Sep challenger3With ChallengerState.observe3
  dsimp only
  rw [chalObserveBytes_eq, digestToBytes_eq]

private theorem chalObserveNat_eq (s : ChallengerState) {n : Nat} (hn : n < 2 ^ 64) :
    chalObserveNat s n = challenger3V6Single.observe s (CertiFri.Stark.observeNat n) := by
  unfold chalObserveNat CertiFri.Stark.observeNat
  rw [F32.ofNat_eq hn, chalObserveBase_eq]

private theorem bytesRevToListLoop_eq (b : ByteArray) :
    ∀ (rem i : Nat) (acc : List UInt8), i + rem = b.size →
      bytesRevToListLoop b i rem acc = (b.data.toList.drop i).reverse ++ acc
  | 0, i, acc, h => by
    have hge : b.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_eq h.symm
    simp [bytesRevToListLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold bytesRevToListLoop
    have hi : i < b.size := by omega
    simp only [hi, ↓reduceDIte]
    rw [bytesRevToListLoop_eq b rem (i + 1) _ (by omega)]
    have hdrop : b.data.toList.drop i = b.get i hi :: b.data.toList.drop (i + 1) := by
      have hi' : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
      rw [List.drop_eq_getElem_cons hi']
      rfl
    rw [hdrop, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem byteArray_toList_eq_data (b : ByteArray) : b.toList = b.data.toList := by
  unfold ByteArray.toList
  have hloop : ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro i
    induction hrem : b.size - i generalizing i with
    | zero =>
      intro r
      unfold ByteArray.toList.loop
      have hge : ¬ (i < b.size) := by omega
      have hle : b.data.toList.length ≤ i := by
        rw [Array.length_toList]; change b.size ≤ i; omega
      simp [hge, List.drop_eq_nil_of_le hle]
    | succ rem ih =>
      intro r
      unfold ByteArray.toList.loop
      have hi : i < b.size := by omega
      simp only [hi, ↓reduceIte]
      rw [ih (i + 1) (by omega) (b.get! i :: r)]
      have hi' : i < b.data.toList.length := by rw [Array.length_toList]; exact hi
      have hget : b.get! i = b.data.toList[i]'hi' := by
        simp [ByteArray.get!, hi]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
        ← List.drop_eq_getElem_cons hi']
  simpa using hloop 0 []

private theorem chalSampleByte_eq (s : ChallengerState) :
    chalSampleByte s = ChallengerState.sampleByte (blake3Transcript .v6Single) s := by
  unfold chalSampleByte ChallengerState.sampleByte
  cases hs : s.output with
  | cons b out => rfl
  | nil =>
    dsimp only
    rw [b3HashTranscriptSingle_eq]
    rw [bytesRevToListLoop_eq _ _ 0 [] (Nat.zero_add _)]
    simp only [List.drop_zero, List.append_nil, byteArray_toList_eq_data]
    cases (blake3Transcript .v6Single s.input).data.toList.reverse <;> rfl

private theorem u32_combine4_toNat (x0 x1 x2 x3 : UInt8) :
    (x0.toUInt32 ||| (x1.toUInt32 <<< 8) ||| (x2.toUInt32 <<< 16) ||| (x3.toUInt32 <<< 24)).toNat =
      x0.toNat + 256 * x1.toNat + 65536 * x2.toNat + 16777216 * x3.toNat := by
  have hx0 := x0.toNat_lt; have hx1 := x1.toNat_lt; have hx2 := x2.toNat_lt; have hx3 := x3.toNat_lt
  have s8 : (x1.toUInt32 <<< 8).toNat = x1.toNat <<< 8 := by
    rw [UInt32.toNat_shiftLeft]
    have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
    rw [h8, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s16 : (x2.toUInt32 <<< 16).toNat = x2.toNat <<< 16 := by
    rw [UInt32.toNat_shiftLeft]
    have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
    rw [h16, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have s24 : (x3.toUInt32 <<< 24).toNat = x3.toNat <<< 24 := by
    rw [UInt32.toNat_shiftLeft]
    have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
    rw [h24, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, UInt8.toNat_toUInt32, s8, s16, s24]
  rw [nat_or_shiftLeft_eq_add x0.toNat x1.toNat 8 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ x2.toNat 16 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ x3.toNat 24 (by omega)]
  omega

private theorem u64_or_shift_combine (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let lo : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    let hi : UInt32 := b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)
    lo.toUInt64 ||| (hi.toUInt64 <<< 32) =
      ((((((((((0 : UInt64) ||| (b0.toUInt64 <<< 0)) ||| (b1.toUInt64 <<< 8)) ||| (b2.toUInt64 <<< 16)) |||
        (b3.toUInt64 <<< 24)) ||| (b4.toUInt64 <<< 32)) ||| (b5.toUInt64 <<< 40)) |||
        (b6.toUInt64 <<< 48)) ||| (b7.toUInt64 <<< 56))) := by
  intro lo hi
  apply UInt64.toNat_inj.mp
  rw [u64_pack_toNat, u32_combine4_toNat b0 b1 b2 b3, u32_combine4_toNat b4 b5 b6 b7]
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hb4 := b4.toNat_lt; have hb5 := b5.toNat_lt; have hb6 := b6.toNat_lt; have hb7 := b7.toNat_lt
  have hsh64 : ∀ (x : UInt8) (k : Nat), k ≤ 56 → (x.toUInt64 <<< UInt64.ofNat k).toNat = x.toNat <<< k := by
    intro x k hk
    have hx := x.toNat_lt
    rw [UInt64.toNat_shiftLeft]
    have hk64 : (UInt64.ofNat k).toNat % 64 = k := by
      rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hk64, UInt8.toNat_toUInt64, Nat.shiftLeft_eq]
    have hle : x.toNat * 2 ^ k < 2 ^ 64 := by
      have : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hk
      have : x.toNat * 2 ^ k ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) this
      omega
    exact Nat.mod_eq_of_lt hle
  simp only [UInt64.toNat_or]
  have s0 : (b0.toUInt64 <<< 0).toNat = b0.toNat <<< 0 := hsh64 b0 0 (by omega)
  have s8 : (b1.toUInt64 <<< 8).toNat = b1.toNat <<< 8 := hsh64 b1 8 (by omega)
  have s16 : (b2.toUInt64 <<< 16).toNat = b2.toNat <<< 16 := hsh64 b2 16 (by omega)
  have s24 : (b3.toUInt64 <<< 24).toNat = b3.toNat <<< 24 := hsh64 b3 24 (by omega)
  have s32 : (b4.toUInt64 <<< 32).toNat = b4.toNat <<< 32 := hsh64 b4 32 (by omega)
  have s40 : (b5.toUInt64 <<< 40).toNat = b5.toNat <<< 40 := hsh64 b5 40 (by omega)
  have s48 : (b6.toUInt64 <<< 48).toNat = b6.toNat <<< 48 := hsh64 b6 48 (by omega)
  have s56 : (b7.toUInt64 <<< 56).toNat = b7.toNat <<< 56 := hsh64 b7 56 (by omega)
  rw [s0, s8, s16, s24, s32, s40, s48, s56]
  have hz : (0 : UInt64).toNat = 0 := rfl
  rw [hz, Nat.zero_or, Nat.shiftLeft_zero]
  rw [nat_or_shiftLeft_eq_add b0.toNat b1.toNat 8 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b2.toNat 16 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b3.toNat 24 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b4.toNat 32 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b5.toNat 40 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b6.toNat 48 (by omega)]
  rw [nat_or_shiftLeft_eq_add _ b7.toNat 56 (by omega)]
  omega

private theorem chalSampleWord_eq (s : ChallengerState) :
    let sw := chalSampleWord s
    let sp := ChallengerState.sampleWord (blake3Transcript .v6Single) s
    (sw.lo.toUInt64 ||| (sw.hi.toUInt64 <<< 32)) = sp.1 ∧ sw.st = sp.2 := by
  simp only [chalSampleWord, chalSampleU32, ChallengerState.sampleWord, ChallengerState.sampleBytes,
    chalSampleByte_eq]
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s = p0
  rcases p0 with ⟨b0, s1⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s1 = p1
  rcases p1 with ⟨b1, s2⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s2 = p2
  rcases p2 with ⟨b2, s3⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s3 = p3
  rcases p3 with ⟨b3, s4⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s4 = p4
  rcases p4 with ⟨b4, s5⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s5 = p5
  rcases p5 with ⟨b5, s6⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s6 = p6
  rcases p6 with ⟨b6, s7⟩
  generalize ChallengerState.sampleByte (blake3Transcript .v6Single) s7 = p7
  rcases p7 with ⟨b7, s8⟩
  exact ⟨u64_or_shift_combine b0 b1 b2 b3 b4 b5 b6 b7, trivial⟩

private theorem chalSampleBaseLoop_eq :
    ∀ (fuel : Nat) (s : ChallengerState),
      chalSampleBaseLoop fuel s =
        (ChallengerState.sampleBaseWith (blake3Transcript .v6Single) fuel s).map
          fun (a, s') => (ofG a, s')
  | 0, _ => rfl
  | fuel + 1, s => by
    unfold chalSampleBaseLoop ChallengerState.sampleBaseWith
    by_cases he : s.exhausted
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      have ⟨hw, hst⟩ := chalSampleWord_eq s
      rw [F32.ofCanonical?_eq, hw, hst]
      cases Goldilocks.ofCanonical? (ChallengerState.sampleWord (blake3Transcript .v6Single) s).1 with
      | some a => rfl
      | none => exact chalSampleBaseLoop_eq fuel _

private theorem chalSampleExt3_eq (s : ChallengerState) :
    let (e, s') := chalSampleExt3 s
    let (eSpec, sSpec) := challenger3V6Single.sampleExt s
    e = ofE eSpec ∧ s' = sSpec := by
  unfold chalSampleExt3 challenger3V6Single challenger3Sep challenger3With
    ChallengerState.sampleExt3 ChallengerState.sampleExt3? ChallengerState.sampleBase
    ChallengerState.rejectionFuel
  dsimp only
  rw [chalSampleBaseLoop_eq]
  cases ChallengerState.sampleBaseWith (blake3Transcript .v6Single) 256 s with
  | none => exact ⟨ofE_zero.symm, rfl⟩
  | some p0 =>
    rcases p0 with ⟨c0, s1⟩
    simp only [Option.map_some]
    rw [chalSampleBaseLoop_eq]
    cases ChallengerState.sampleBaseWith (blake3Transcript .v6Single) 256 s1 with
    | none => exact ⟨ofE_zero.symm, rfl⟩
    | some p1 =>
      rcases p1 with ⟨c1, s2⟩
      simp only [Option.map_some]
      rw [chalSampleBaseLoop_eq]
      cases ChallengerState.sampleBaseWith (blake3Transcript .v6Single) 256 s2 with
      | none => exact ⟨ofE_zero.symm, rfl⟩
      | some p2 =>
        rcases p2 with ⟨c2, s3⟩
        exact ⟨rfl, rfl⟩

private theorem u32_mask_toNat (w : UInt32) {k : Nat} (hk : k < 32) :
    (w &&& (((1 : UInt32) <<< k.toUInt32) - 1)).toNat = w.toNat % 2 ^ k := by
  have hk32 : k.toUInt32.toNat % 32 = k := by
    have : k.toUInt32.toNat = k % 2 ^ 32 := uint32_ofNat_toNat_eq k
    rw [this, Nat.mod_eq_of_lt (a := k) (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt hk]
  have hsh : ((1 : UInt32) <<< k.toUInt32).toNat = 2 ^ k := by
    rw [UInt32.toNat_shiftLeft, hk32]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)
  have hsub : (((1 : UInt32) <<< k.toUInt32) - 1).toNat = 2 ^ k - 1 := by
    have hle : (1 : UInt32) ≤ (1 : UInt32) <<< k.toUInt32 := by
      rw [UInt32.le_iff_toNat_le, hsh]; exact Nat.two_pow_pos k
    rw [UInt32.toNat_sub_of_le _ _ hle, hsh]; rfl
  rw [UInt32.toNat_and, hsub, Nat.and_two_pow_sub_one_eq_mod]

private theorem chalSampleBits_eq (s : ChallengerState) (bits : Nat) :
    chalSampleBits s bits = challenger3V6Single.sampleBits s bits := by
  unfold chalSampleBits challenger3V6Single challenger3Sep challenger3With ChallengerState.sampleBits
  dsimp only
  have ⟨hw, hst⟩ := chalSampleWord_eq s
  have hpack := u64_pack_toNat (chalSampleWord s).lo (chalSampleWord s).hi
  have hlo := (chalSampleWord s).lo.toNat_lt
  have hhi := (chalSampleWord s).hi.toNat_lt
  have hsp : (ChallengerState.sampleWord (blake3Transcript .v6Single) s).1.toNat =
      (chalSampleWord s).lo.toNat + (chalSampleWord s).hi.toNat * 2 ^ 32 := by
    rw [← hw, hpack]
  rw [hst, hsp]
  congr 1
  by_cases h0 : bits = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Nat.pow_zero, Nat.mod_one]
  · have h0f : (bits == 0) = false := beq_false_of_ne h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt32 : bits < 32
    · simp only [hlt32, ↓reduceIte, u32_mask_toNat _ hlt32]
      have hpow : 2 ^ 32 = 2 ^ bits * 2 ^ (32 - bits) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (chalSampleWord s).hi.toNat (2 ^ bits), Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
    · simp only [hlt32, ↓reduceIte]
      by_cases h32 : bits = 32
      · subst h32; simp only [beq_self_eq_true, ↓reduceIte]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
      · have h32f : (bits == 32) = false := beq_false_of_ne h32
        simp only [h32f, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt64 : bits < 64
        · simp only [hlt64, ↓reduceIte, u32_mask_toNat _ (by omega : bits - 32 < 32)]
          have hpow : 2 ^ bits = 2 ^ 32 * 2 ^ (bits - 32) := by rw [← Nat.pow_add]; congr 1; omega
          have h42 : (4294967296 : Nat) = 2 ^ 32 := rfl
          rw [h42, hpow]
          have hrem : ((chalSampleWord s).lo.toNat + (chalSampleWord s).hi.toNat * 2 ^ 32) %
              (2 ^ 32 * 2 ^ (bits - 32)) =
              (chalSampleWord s).lo.toNat + ((chalSampleWord s).hi.toNat % 2 ^ (bits - 32)) * 2 ^ 32 := by
            have hq := Nat.div_add_mod (chalSampleWord s).hi.toNat (2 ^ (bits - 32))
            have hm := Nat.mod_lt (chalSampleWord s).hi.toNat (Nat.two_pow_pos (bits - 32))
            have hrewrite : (chalSampleWord s).lo.toNat + (chalSampleWord s).hi.toNat * 2 ^ 32 =
                ((chalSampleWord s).lo.toNat + ((chalSampleWord s).hi.toNat % 2 ^ (bits - 32)) * 2 ^ 32) +
                (2 ^ 32 * 2 ^ (bits - 32)) * ((chalSampleWord s).hi.toNat / 2 ^ (bits - 32)) := by
              have hmul : (chalSampleWord s).hi.toNat * 2 ^ 32 =
                  ((chalSampleWord s).hi.toNat % 2 ^ (bits - 32)) * 2 ^ 32 +
                  (2 ^ 32 * 2 ^ (bits - 32)) * ((chalSampleWord s).hi.toNat / 2 ^ (bits - 32)) := by
                have h1 := congrArg (· * 2 ^ 32) hq
                rw [Nat.add_mul] at h1
                have h2 : 2 ^ (bits - 32) * ((chalSampleWord s).hi.toNat / 2 ^ (bits - 32)) * 2 ^ 32 =
                    (2 ^ 32 * 2 ^ (bits - 32)) * ((chalSampleWord s).hi.toNat / 2 ^ (bits - 32)) := by
                  rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ (bits - 32)) (2 ^ 32)]
                rw [h2, Nat.add_comm] at h1
                exact h1.symm
              omega
            rw [hrewrite, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
            have hle : ((chalSampleWord s).hi.toNat % 2 ^ (bits - 32) + 1) * 2 ^ 32 ≤
                2 ^ (bits - 32) * 2 ^ 32 := Nat.mul_le_mul_right _ hm
            have : 2 ^ 32 * 2 ^ (bits - 32) = 2 ^ (bits - 32) * 2 ^ 32 := Nat.mul_comm _ _
            omega
          rw [hrem, Nat.mul_comm (2 ^ 32)]
        · simp only [hlt64, ↓reduceIte]
          have hge64 : 64 ≤ bits := by omega
          have hpow : 2 ^ 64 ≤ 2 ^ bits := Nat.pow_le_pow_right (by omega) hge64
          have h42 : (4294967296 : Nat) = 2 ^ 32 := rfl
          rw [h42, Nat.mul_comm (2 ^ 32), Nat.mod_eq_of_lt (by omega)]

private theorem chalCheckWitness_eq (s : ChallengerState) (bits : Nat) (w : Goldilocks) :
    chalCheckWitness s bits (ofG w) = challenger3V6Single.checkWitness s bits w := by
  unfold chalCheckWitness Challenger.checkWitness
  have hok : ∀ st : ChallengerState, challenger3V6Single.ok st = !st.exhausted := fun _ => rfl
  rw [hok s]
  by_cases hex : s.exhausted
  · simp [hex]
  · simp only [hex, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : bits = 0
    · subst h0; simp
    · have h0f : (bits == 0) = false := beq_false_of_ne h0
      simp only [h0, h0f, Bool.false_eq_true, ↓reduceIte]
      rw [chalObserveBase_eq, chalSampleBits_eq, hok]

private theorem chalSampleIndices_eq (bits : Nat) :
    ∀ (count : Nat) (s : ChallengerState) (acc : Array Nat),
      (chalSampleIndices bits count s acc).toList =
        acc.toList ++ challenger3V6Single.sampleIndices bits count s
  | 0, _, acc => by simp [chalSampleIndices, Challenger.sampleIndices]
  | count + 1, s, acc => by
    unfold chalSampleIndices Challenger.sampleIndices
    rw [chalSampleBits_eq]
    rw [chalSampleIndices_eq bits count _ _]
    simp [Array.toList_push, List.append_assoc]

/-! ### 10.5 Wire Decoders & Claims -/

private instance : LawfulMonad Decoder where
  map_const := by intros; rfl
  id_map := by
    intro α x; funext bs
    change (match x bs with | some (a, rest) => some (a, rest) | none => none) = x bs
    cases x bs <;> rfl
  seqLeft_eq := by
    intro α β x y; funext bs
    simp only [SeqLeft.seqLeft, Seq.seq, Functor.map, Decoder.bind, Decoder.pure, Function.comp]
    cases x bs with | none => rfl | some p => rcases p with ⟨a, r1⟩; cases y r1 <;> rfl
  seqRight_eq := by
    intro α β x y; funext bs
    simp only [SeqRight.seqRight, Seq.seq, Functor.map, Decoder.bind, Decoder.pure, Function.comp, Function.const]
    cases x bs with
    | none => rfl
    | some p =>
      rcases p with ⟨a, r1⟩; dsimp only
      cases y r1 with | none => rfl | some q => rcases q with ⟨b, r2⟩; rfl
  pure_seq := by
    intro α β g x; funext bs
    simp only [Seq.seq, Functor.map, pure, Decoder.bind, Decoder.pure, Function.comp]
  bind_pure_comp := by
    intro α β f x; funext bs
    simp only [Functor.map, bind, pure, Decoder.bind, Decoder.pure, Function.comp]
  bind_map := by
    intro α β f x; funext bs
    simp only [Seq.seq, Functor.map, bind, Decoder.bind, Decoder.pure, Function.comp]
  pure_bind := by intro α β a f; rfl
  bind_assoc := by
    intro α β γ x f g; funext bs
    simp only [bind, Decoder.bind]
    cases x bs <;> rfl

private def suf (bs : ByteArray) (pos : Nat) : List UInt8 :=
  bs.data.toList.drop pos

private theorem suf_length (bs : ByteArray) (pos : Nat) :
    (suf bs pos).length = bs.size - pos := by
  unfold suf ByteArray.size
  rw [List.length_drop, Array.length_toList]

private theorem suf_cons (bs : ByteArray) {pos : Nat} (h : pos < bs.size) :
    suf bs pos = bs.get pos h :: suf bs (pos + 1) := by
  unfold suf
  have hi : pos < bs.data.toList.length := by
    rw [Array.length_toList]; exact h
  rw [List.drop_eq_getElem_cons hi]
  rfl

private theorem suf_eq_nil_of_ge (bs : ByteArray) {pos : Nat} (h : bs.size ≤ pos) :
    suf bs pos = [] := by
  unfold suf
  apply List.drop_eq_nil_of_le
  rw [Array.length_toList]; exact h

private theorem suf_eq_nil_iff (bs : ByteArray) {pos : Nat} (h : pos ≤ bs.size) :
    suf bs pos = [] ↔ pos = bs.size := by
  constructor
  · intro hnil
    have hlen := congrArg List.length hnil
    rw [suf_length] at hlen; simp at hlen; omega
  · intro heq; subst heq; exact suf_eq_nil_of_ge bs (Nat.le_refl _)

private def DecAt {α β : Type} (emb : β → α) (bs : ByteArray) (pos : Nat)
    (res : Option (α × Nat)) (spec : Option (β × List UInt8)) : Prop :=
  match res, spec with
  | none, none => True
  | some (a, p), some (b, rest) => a = emb b ∧ pos ≤ p ∧ p ≤ bs.size ∧ rest = suf bs p
  | _, _ => False

private def DecRel {α β : Type} (emb : β → α)
    (f : ByteArray → Nat → Option (α × Nat)) (d : Wire.Decoder β) : Prop :=
  ∀ (bs : ByteArray) (pos : Nat), DecAt emb bs pos (f bs pos) (d (suf bs pos))

private theorem decAt_step {α₁ β₁ α₂ β₂ : Type} {emb₁ : β₁ → α₁} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos : Nat}
    {r₁ : Option (α₁ × Nat)} {d₁ : Decoder β₁}
    {res : Option (α₂ × Nat)} {k₂ : β₁ → Decoder β₂}
    (h₁ : DecAt emb₁ bs pos r₁ (d₁ (suf bs pos)))
    (hNone : r₁ = none → res = none)
    (hSome : ∀ b p, pos ≤ p → p ≤ bs.size → r₁ = some (emb₁ b, p) →
      DecAt emb₂ bs p res (k₂ b (suf bs p))) :
    DecAt emb₂ bs pos res ((d₁ >>= k₂) (suf bs pos)) := by
  dsimp only [bind, Decoder.bind]
  cases hr : r₁ with
  | none =>
    rw [hr] at h₁
    rw [hNone hr]
    cases hs : d₁ (suf bs pos) with
    | none => trivial
    | some _ => rw [hs] at h₁; exact False.elim h₁
  | some ap =>
    rcases ap with ⟨a, p⟩; rw [hr] at h₁
    cases hs : d₁ (suf bs pos) with
    | none => rw [hs] at h₁; exact False.elim h₁
    | some br =>
      rcases br with ⟨b, rest⟩; rw [hs] at h₁
      rcases h₁ with ⟨rfl, hpos, hle, rfl⟩
      dsimp only
      have hsub := hSome b p hpos hle hr
      cases hres : res with
      | none =>
        rw [hres] at hsub
        cases hk2 : k₂ b (suf bs p) with
        | none => trivial
        | some _ => rw [hk2] at hsub; exact False.elim hsub
      | some ap2 =>
        rcases ap2 with ⟨a2, p2⟩; rw [hres] at hsub
        cases hk2 : k₂ b (suf bs p) with
        | none => rw [hk2] at hsub; exact False.elim hsub
        | some br2 =>
          rcases br2 with ⟨b2, rest2⟩; rw [hk2] at hsub
          rcases hsub with ⟨rfl, hp2, hle2, rfl⟩
          exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

private theorem decAt_pure {α β : Type} {emb : β → α} {bs : ByteArray} {pos : Nat}
    (hle : pos ≤ bs.size) (b : β) :
    DecAt emb bs pos (some (emb b, pos)) ((pure b : Decoder β) (suf bs pos)) :=
  ⟨rfl, Nat.le_refl _, hle, rfl⟩

private def finishDec {α : Type} (bs : ByteArray) : Option (α × Nat) → Option α
  | some (a, p) => if p == bs.size then some a else none
  | none => none

private theorem decAt_run {α β : Type} (emb : β → α) (bs : ByteArray)
    {res : Option (α × Nat)} {d : Decoder β} :
    DecAt emb bs 0 res (d (suf bs 0)) →
    finishDec bs res = (Decoder.run d bs).map emb := by
  intro h
  unfold finishDec Decoder.run Decoder.runList
  have hsuf0 : suf bs 0 = bs.data.toList := rfl
  rw [hsuf0] at h
  cases res with
  | none =>
    cases hs : d bs.data.toList with
    | none => rfl
    | some _ => rw [hs] at h; exact False.elim h
  | some ap =>
    rcases ap with ⟨a, p⟩
    cases hs : d bs.data.toList with
    | none => rw [hs] at h; exact False.elim h
    | some br =>
      rcases br with ⟨b, rest⟩
      rw [hs] at h
      rcases h with ⟨rfl, _, hle, rfl⟩
      by_cases hp : p = bs.size
      · subst hp
        rw [suf_eq_nil_of_ge bs (Nat.le_refl _)]
        simp
      · have hne : suf bs p ≠ [] := fun hn => hp ((suf_eq_nil_iff bs hle).mp hn)
        have hbf : (p == bs.size) = false := beq_false_of_ne hp
        cases hsp : suf bs p with
        | nil => exact absurd hsp hne
        | cons _ _ => simp [hbf]

private theorem uLEAux_minBytes :
    ∀ (k : Nat) (l : List UInt8) (n : Nat) (rest : List UInt8),
      uLEAux k l = some (n, rest) → rest.length + k = l.length
  | 0, l, _, rest, h => by simp [uLEAux] at h; rcases h with ⟨_, rfl⟩; simp
  | k + 1, [], _, _, h => by simp [uLEAux] at h
  | k + 1, b :: bs, n, rest, h => by
    simp only [uLEAux] at h
    cases hu : uLEAux k bs with
    | none => rw [hu] at h; cases h
    | some nr =>
      rw [hu] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have ih := uLEAux_minBytes k bs nr.1 nr.2 hu
      simp only [List.length_cons]; omega

private theorem manyAux_minBytes {α : Type} {d : Decoder α} {k : Nat}
    (hk : ∀ l a rest, d l = some (a, rest) → rest.length + k ≤ l.length) :
    ∀ (n : Nat) (acc : Array α) (l : List UInt8) (out : Array α) (rest : List UInt8),
      manyAux d n acc l = some (out, rest) → rest.length + n * k ≤ l.length
  | 0, _, l, _, rest, h => by
    simp [manyAux] at h; rcases h with ⟨_, rfl⟩; simp
  | n + 1, acc, l, out, rest, h => by
    simp only [manyAux] at h
    cases hd : d l with
    | none => rw [hd] at h; cases h
    | some ar =>
      rw [hd] at h
      have h1 := hk l ar.1 ar.2 hd
      have h2 := manyAux_minBytes hk n (acc.push ar.1) ar.2 out rest h
      have : (n + 1) * k = n * k + k := by rw [Nat.succ_mul]
      omega

private theorem manyAux_none_of_short {α : Type} {d : Decoder α} {k : Nat}
    (hk : ∀ l a rest, d l = some (a, rest) → rest.length + k ≤ l.length)
    (n : Nat) (acc : Array α) (l : List UInt8) (hshort : n * k > l.length) :
    manyAux d n acc l = none := by
  cases hm : manyAux d n acc l with
  | none => rfl
  | some or =>
    have := manyAux_minBytes hk n acc l or.1 or.2 hm
    omega

private theorem readU8_decRel : DecRel id readU8 Wire.u8 := by
  intro bs pos
  unfold readU8 Wire.u8 uLE
  by_cases h : pos < bs.size
  · simp only [h, ↓reduceDIte]
    rw [suf_cons bs h]
    simp only [uLEAux, Nat.mul_zero, Nat.add_zero]
    exact ⟨rfl, by omega, by omega, rfl⟩
  · simp only [h, ↓reduceDIte]
    rw [suf_eq_nil_of_ge bs (by omega)]
    trivial

private theorem readU16_decRel : DecRel id readU16 Wire.u16 := by
  intro bs pos
  unfold readU16 Wire.u16 uLE
  by_cases h : pos + 1 < bs.size
  · simp only [h, ↓reduceDIte]
    have h0 : pos < bs.size := by omega
    rw [suf_cons bs h0, suf_cons bs h]
    simp only [uLEAux, Nat.mul_zero, Nat.add_zero]
    exact ⟨rfl, by omega, by omega, rfl⟩
  · simp only [h, ↓reduceDIte]
    by_cases h0 : pos < bs.size
    · rw [suf_cons bs h0, suf_eq_nil_of_ge bs (by omega)]
      trivial
    · rw [suf_eq_nil_of_ge bs (by omega)]
      trivial

private theorem readU32W_decRel : DecRel UInt32.ofNat readU32W Wire.u32 := by
  intro bs pos
  unfold readU32W Wire.u32 uLE
  by_cases h : pos + 3 < bs.size
  · simp only [h, ↓reduceDIte]
    have h0 : pos < bs.size := by omega
    have h1 : pos + 1 < bs.size := by omega
    have h2 : pos + 2 < bs.size := by omega
    rw [suf_cons bs h0, suf_cons bs h1, suf_cons bs h2, suf_cons bs h]
    simp only [uLEAux, Nat.mul_zero, Nat.add_zero]
    refine ⟨?_, by omega, by omega, rfl⟩
    apply UInt32.toNat_inj.mp
    rw [u32_combine4_toNat, uint32_ofNat_toNat_eq]
    have hb0 := (bs.get pos h0).toNat_lt
    have hb1 := (bs.get (pos + 1) h1).toNat_lt
    have hb2 := (bs.get (pos + 2) h2).toNat_lt
    have hb3 := (bs.get (pos + 3) h).toNat_lt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, ↓reduceDIte]
    by_cases h0 : pos < bs.size
    · rw [suf_cons bs h0]
      by_cases h1 : pos + 1 < bs.size
      · rw [suf_cons bs h1]
        by_cases h2 : pos + 2 < bs.size
        · rw [suf_cons bs h2, suf_eq_nil_of_ge bs (by omega)]
          trivial
        · rw [suf_eq_nil_of_ge bs (by omega)]; trivial
      · rw [suf_eq_nil_of_ge bs (by omega)]; trivial
    · rw [suf_eq_nil_of_ge bs (by omega)]; trivial

private theorem uLE4_lt (l : List UInt8) (n : Nat) (rest : List UInt8)
    (h : uLEAux 4 l = some (n, rest)) : n < 2 ^ 32 := by
  cases l with
  | nil => simp [uLEAux] at h
  | cons b0 l1 =>
    cases l1 with
    | nil => simp [uLEAux] at h
    | cons b1 l2 =>
      cases l2 with
      | nil => simp [uLEAux] at h
      | cons b2 l3 =>
        cases l3 with
        | nil => simp [uLEAux] at h
        | cons b3 l4 =>
          simp only [uLEAux, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
          omega

private theorem uLE2_lt (l : List UInt8) (n : Nat) (rest : List UInt8)
    (h : uLEAux 2 l = some (n, rest)) : n < 2 ^ 16 := by
  cases l with
  | nil => simp [uLEAux] at h
  | cons b0 l1 =>
    cases l1 with
    | nil => simp [uLEAux] at h
    | cons b1 l2 =>
      simp only [uLEAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      have := b0.toNat_lt; have := b1.toNat_lt
      omega

private theorem uLE8_eq_split (l : List UInt8) :
    uLEAux 8 l =
      match uLEAux 4 l with
      | none => none
      | some (lo, r1) =>
        match uLEAux 4 r1 with
        | none => none
        | some (hi, r2) => some (lo + 4294967296 * hi, r2) := by
  cases l with
  | nil => rfl
  | cons b0 l1 =>
    cases l1 with
    | nil => rfl
    | cons b1 l2 =>
      cases l2 with
      | nil => rfl
      | cons b2 l3 =>
        cases l3 with
        | nil => rfl
        | cons b3 l4 =>
          cases l4 with
          | nil => rfl
          | cons b4 l5 =>
            cases l5 with
            | nil => rfl
            | cons b5 l6 =>
              cases l6 with
              | nil => rfl
              | cons b6 l7 =>
                cases l7 with
                | nil => rfl
                | cons b7 l8 =>
                  simp only [uLEAux, Option.some.injEq, Prod.mk.injEq]
                  exact ⟨by omega, trivial⟩

private theorem decAt_step_u32W {α₂ β₂ : Type} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos : Nat}
    {res : Option (α₂ × Nat)} {k₂ : Nat → Decoder β₂}
    (hNone : readU32W bs pos = none → res = none)
    (hSome : ∀ n p, n < 2 ^ 32 → pos ≤ p → p ≤ bs.size → readU32W bs pos = some (UInt32.ofNat n, p) →
      DecAt emb₂ bs p res (k₂ n (suf bs p))) :
    DecAt emb₂ bs pos res ((Wire.u32 >>= k₂) (suf bs pos)) := by
  dsimp only [bind, Decoder.bind]
  have h1 := readU32W_decRel bs pos
  cases hr : readU32W bs pos with
  | none =>
    rw [hr] at h1; rw [hNone hr]
    cases hs : Wire.u32 (suf bs pos) with | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
  | some wp =>
    rcases wp with ⟨w, p⟩; rw [hr] at h1
    cases hs : Wire.u32 (suf bs pos) with
    | none => rw [hs] at h1; exact False.elim h1
    | some nr =>
      rcases nr with ⟨n, rest⟩; rw [hs] at h1
      rcases h1 with ⟨rfl, hpos, hle, rfl⟩
      dsimp only
      have hsub := hSome n p (uLE4_lt _ _ _ hs) hpos hle hr
      cases hres : res with
      | none =>
        rw [hres] at hsub
        cases hk2 : k₂ n (suf bs p) with | none => trivial | some _ => rw [hk2] at hsub; exact False.elim hsub
      | some ap2 =>
        rcases ap2 with ⟨a2, p2⟩; rw [hres] at hsub
        cases hk2 : k₂ n (suf bs p) with
        | none => rw [hk2] at hsub; exact False.elim hsub
        | some br2 =>
          rcases br2 with ⟨b2, rest2⟩; rw [hk2] at hsub
          rcases hsub with ⟨rfl, hp2, hle2, rfl⟩
          exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

private theorem decAt_step_id {β₁ α₂ β₂ : Type} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos : Nat}
    {r₁ : Option (β₁ × Nat)} {d₁ : Decoder β₁}
    {res : Option (α₂ × Nat)} {k₂ : β₁ → Decoder β₂}
    (h₁ : DecAt id bs pos r₁ (d₁ (suf bs pos)))
    (hNone : r₁ = none → res = none)
    (hSome : ∀ b p, pos ≤ p → p ≤ bs.size → r₁ = some (b, p) →
      DecAt emb₂ bs p res (k₂ b (suf bs p))) :
    DecAt emb₂ bs pos res ((d₁ >>= k₂) (suf bs pos)) :=
  decAt_step h₁ hNone hSome

private theorem decAt_step_u16 {α₂ β₂ : Type} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos : Nat}
    {res : Option (α₂ × Nat)} {k₂ : Nat → Decoder β₂}
    (hNone : readU16 bs pos = none → res = none)
    (hSome : ∀ n p, n < 2 ^ 16 → pos ≤ p → p ≤ bs.size → readU16 bs pos = some (n, p) →
      DecAt emb₂ bs p res (k₂ n (suf bs p))) :
    DecAt emb₂ bs pos res ((Wire.u16 >>= k₂) (suf bs pos)) := by
  dsimp only [bind, Decoder.bind]
  have h1 := readU16_decRel bs pos
  cases hr : readU16 bs pos with
  | none =>
    rw [hr] at h1; rw [hNone hr]
    cases hs : Wire.u16 (suf bs pos) with | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
  | some np =>
    rcases np with ⟨n, p⟩; rw [hr] at h1
    cases hs : Wire.u16 (suf bs pos) with
    | none => rw [hs] at h1; exact False.elim h1
    | some nr =>
      rcases nr with ⟨n', rest⟩; rw [hs] at h1
      rcases h1 with ⟨rfl, hpos, hle, rfl⟩
      dsimp only
      have hsub := hSome n p (uLE2_lt _ _ _ hs) hpos hle hr
      cases hres : res with
      | none =>
        rw [hres] at hsub
        cases hk2 : k₂ n (suf bs p) with | none => trivial | some _ => rw [hk2] at hsub; exact False.elim hsub
      | some ap2 =>
        rcases ap2 with ⟨a2, p2⟩; rw [hres] at hsub
        cases hk2 : k₂ n (suf bs p) with
        | none => rw [hk2] at hsub; exact False.elim hsub
        | some br2 =>
          rcases br2 with ⟨b2, rest2⟩; rw [hk2] at hsub
          rcases hsub with ⟨rfl, hp2, hle2, rfl⟩
          exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

private theorem readU32_decRel : DecRel id readU32 Wire.u32 := by
  intro bs pos
  unfold readU32
  have h := readU32W_decRel bs pos
  cases hr : readU32W bs pos with
  | none =>
    rw [hr] at h
    cases hs : Wire.u32 (suf bs pos) with
    | none => trivial
    | some _ => rw [hs] at h; exact False.elim h
  | some wp =>
    rcases wp with ⟨w, p⟩; rw [hr] at h
    cases hs : Wire.u32 (suf bs pos) with
    | none => rw [hs] at h; exact False.elim h
    | some nr =>
      rcases nr with ⟨n, rest⟩; rw [hs] at h
      rcases h with ⟨rfl, h1, h2, rfl⟩
      have hlt : n < 2 ^ 32 := uLE4_lt _ _ _ hs
      exact ⟨by rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hlt]; rfl, h1, h2, rfl⟩

private theorem feltOfNat?_u64 (lo hi : UInt32) :
    feltOfNat? (lo.toNat + 4294967296 * hi.toNat) =
      Goldilocks.ofCanonical? (lo.toUInt64 ||| (hi.toUInt64 <<< 32)) := by
  unfold feltOfNat? Goldilocks.ofCanonical?
  have hpack := u64_pack_toNat lo hi
  have h42 : (4294967296 : Nat) = 2 ^ 32 := rfl
  have hval : (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toNat = lo.toNat + 4294967296 * hi.toNat := by
    rw [hpack, h42, Nat.mul_comm]
  have hlt64 : lo.toNat + 4294967296 * hi.toNat < 2 ^ 64 := by
    have := lo.toNat_lt; have := hi.toNat_lt; omega
  have hu64 : UInt64.ofNat (lo.toNat + 4294967296 * hi.toNat) = lo.toUInt64 ||| (hi.toUInt64 <<< 32) := by
    apply UInt64.toNat_inj.mp
    rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt hlt64, hval]
  have hord : Goldilocks.order = (0xFFFFFFFF00000001 : UInt64).toNat := by decide
  rw [hu64]
  by_cases hlt : lo.toUInt64 ||| (hi.toUInt64 <<< 32) < (0xFFFFFFFF00000001 : UInt64)
  · have hltNat : lo.toNat + 4294967296 * hi.toNat < Goldilocks.order := by
      rw [hord, ← hval]; exact UInt64.lt_iff_toNat_lt.mp hlt
    simp [hlt, hltNat]
  · have hgeNat : ¬ (lo.toNat + 4294967296 * hi.toNat < Goldilocks.order) := by
      rw [hord, ← hval]
      intro hltN; exact hlt (UInt64.lt_iff_toNat_lt.mpr hltN)
    simp [hlt, hgeNat]

private theorem u64_eq_split_bind {α : Type} (k : Nat → Decoder α) (l : List UInt8) :
    (Wire.u64 >>= k) l =
      (Wire.u32 >>= fun lo => Wire.u32 >>= fun hi => k (lo + 4294967296 * hi)) l := by
  simp only [bind, Decoder.bind, Wire.u64, Wire.u32, uLE, uLE8_eq_split]
  cases uLEAux 4 l with
  | none => rfl
  | some p1 =>
    rcases p1 with ⟨lo, r1⟩; dsimp only
    cases uLEAux 4 r1 with
    | none => rfl
    | some p2 => rcases p2 with ⟨hi, r2⟩; rfl

private theorem readF32_decRel : DecRel ofG readF32 Wire.felt := by
  intro bs pos
  unfold readF32 Wire.felt
  rw [u64_eq_split_bind]
  refine decAt_step_u32W (fun h => by rw [h]) fun loN p1 hloLt _ _ h1 => ?_
  rw [h1]; dsimp only
  refine decAt_step_u32W (fun h => by rw [h]) fun hiN p2 hhiLt _ hp2 h2 => ?_
  rw [h2]; dsimp only
  have hloNat : (UInt32.ofNat loN).toNat = loN := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hloLt]
  have hhiNat : (UInt32.ofNat hiN).toNat = hiN := by
    rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hhiLt]
  rw [F32.ofCanonical?_eq, ← feltOfNat?_u64, hloNat, hhiNat]
  cases feltOfNat? (loN + 4294967296 * hiN) with
  | none => trivial
  | some g => exact decAt_pure hp2 g

private theorem readE32_decRel : DecRel ofE readE32 Wire.ext3 := by
  intro bs pos
  unfold readE32 Wire.ext3
  refine decAt_step (readF32_decRel bs pos) (fun h => by rw [h]) fun c0 p1 _ _ h1 => ?_
  rw [h1]; dsimp only
  refine decAt_step (readF32_decRel bs p1) (fun h => by rw [h]) fun c1 p2 _ _ h2 => ?_
  rw [h2]; dsimp only
  refine decAt_step (readF32_decRel bs p2) (fun h => by rw [h]) fun c2 p3 _ hp3 h3 => ?_
  rw [h3]; dsimp only
  exact decAt_pure hp3 ({ c0, c1, c2 } : GoldilocksExt3)

private theorem word32At_eq_uLE4 (bs : ByteArray) {pos : Nat} (h : pos + 3 < bs.size) :
    ∃ n, Wire.u32 (suf bs pos) = some (n, suf bs (pos + 4)) ∧ word32At bs pos = UInt32.ofNat n := by
  have hrel := readU32W_decRel bs pos
  have hread : readU32W bs pos = some (word32At bs pos, pos + 4) := by
    unfold readU32W word32At byteAt
    have h0 : pos < bs.size := by omega
    have h1 : pos + 1 < bs.size := by omega
    have h2 : pos + 2 < bs.size := by omega
    simp [h, h0, h1, h2]
  rw [hread] at hrel
  cases hu : Wire.u32 (suf bs pos) with
  | none => rw [hu] at hrel; exact False.elim hrel
  | some nr =>
    rcases nr with ⟨n, rest⟩; rw [hu] at hrel
    rcases hrel with ⟨hw, _, _, rfl⟩
    exact ⟨n, rfl, hw⟩

private theorem readDigest_decRel : DecRel id readDigest Wire.digest := by
  intro bs pos
  unfold readDigest Wire.digest
  simp only [bind, Decoder.bind, pure, Decoder.pure]
  by_cases h : pos + 32 ≤ bs.size
  · simp only [h, ↓reduceIte]
    obtain ⟨n0, hs0, hw0⟩ := word32At_eq_uLE4 bs (pos := pos) (by omega)
    obtain ⟨n1, hs1, hw1⟩ := word32At_eq_uLE4 bs (pos := pos + 4) (by omega)
    obtain ⟨n2, hs2, hw2⟩ := word32At_eq_uLE4 bs (pos := pos + 8) (by omega)
    obtain ⟨n3, hs3, hw3⟩ := word32At_eq_uLE4 bs (pos := pos + 12) (by omega)
    obtain ⟨n4, hs4, hw4⟩ := word32At_eq_uLE4 bs (pos := pos + 16) (by omega)
    obtain ⟨n5, hs5, hw5⟩ := word32At_eq_uLE4 bs (pos := pos + 20) (by omega)
    obtain ⟨n6, hs6, hw6⟩ := word32At_eq_uLE4 bs (pos := pos + 24) (by omega)
    obtain ⟨n7, hs7, hw7⟩ := word32At_eq_uLE4 bs (pos := pos + 28) (by omega)
    rw [hs0]; dsimp only
    rw [hs1]; dsimp only
    rw [hs2]; dsimp only
    rw [hs3]; dsimp only
    rw [hs4]; dsimp only
    rw [hs5]; dsimp only
    rw [hs6]; dsimp only
    rw [hs7]; dsimp only
    exact ⟨by simp [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7], by omega, h, rfl⟩
  · simp only [h, ↓reduceIte]
    have hlen : (suf bs pos).length < 32 := by rw [suf_length]; omega
    cases s0 : Wire.u32 (suf bs pos) with
    | none => trivial
    | some p0 =>
      rcases p0 with ⟨_, r0⟩; dsimp only; have l0 := uLEAux_minBytes 4 _ _ _ s0
      cases s1 : Wire.u32 r0 with
      | none => trivial
      | some p1 =>
        rcases p1 with ⟨_, r1⟩; dsimp only; have l1 := uLEAux_minBytes 4 _ _ _ s1
        cases s2 : Wire.u32 r1 with
        | none => trivial
        | some p2 =>
          rcases p2 with ⟨_, r2⟩; dsimp only; have l2 := uLEAux_minBytes 4 _ _ _ s2
          cases s3 : Wire.u32 r2 with
          | none => trivial
          | some p3 =>
            rcases p3 with ⟨_, r3⟩; dsimp only; have l3 := uLEAux_minBytes 4 _ _ _ s3
            cases s4 : Wire.u32 r3 with
            | none => trivial
            | some p4 =>
              rcases p4 with ⟨_, r4⟩; dsimp only; have l4 := uLEAux_minBytes 4 _ _ _ s4
              cases s5 : Wire.u32 r4 with
              | none => trivial
              | some p5 =>
                rcases p5 with ⟨_, r5⟩; dsimp only; have l5 := uLEAux_minBytes 4 _ _ _ s5
                cases s6 : Wire.u32 r5 with
                | none => trivial
                | some p6 =>
                  rcases p6 with ⟨_, r6⟩; dsimp only; have l6 := uLEAux_minBytes 4 _ _ _ s6
                  cases s7 : Wire.u32 r6 with
                  | none => trivial
                  | some p7 =>
                    rcases p7 with ⟨_, r7⟩; dsimp only; have l7 := uLEAux_minBytes 4 _ _ _ s7
                    omega

private theorem felt_minBytes (l : List UInt8) (a : Goldilocks) (rest : List UInt8)
    (h : Wire.felt l = some (a, rest)) : rest.length + 8 ≤ l.length := by
  unfold Wire.felt at h
  simp only [bind, Decoder.bind] at h
  cases hu : Wire.u64 l with
  | none => rw [hu] at h; cases h
  | some nr =>
    rcases nr with ⟨n, r0⟩; rw [hu] at h; dsimp only at h
    have hlen := uLEAux_minBytes 8 l n r0 hu
    cases hf : feltOfNat? n with
    | none => rw [hf] at h; cases h
    | some g =>
      rw [hf] at h; injection h with h'; injection h' with _ hr; subst hr
      omega

private theorem ext3_minBytes (l : List UInt8) (e : GoldilocksExt3) (rest : List UInt8)
    (h : Wire.ext3 l = some (e, rest)) : rest.length + 24 ≤ l.length := by
  unfold Wire.ext3 at h
  simp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h0 : Wire.felt l with
  | none => rw [h0] at h; cases h
  | some p0 =>
    rcases p0 with ⟨_, r0⟩; rw [h0] at h; dsimp only at h; have l0 := felt_minBytes _ _ _ h0
    cases h1 : Wire.felt r0 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨_, r1⟩; rw [h1] at h; dsimp only at h; have l1 := felt_minBytes _ _ _ h1
      cases h2 : Wire.felt r1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨_, r2⟩; rw [h2] at h; dsimp only at h; have l2 := felt_minBytes _ _ _ h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; omega

private theorem digest_minBytes (l : List UInt8) (d : Digest) (rest : List UInt8)
    (h : Wire.digest l = some (d, rest)) : rest.length + 32 ≤ l.length := by
  unfold Wire.digest at h
  simp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h0 : Wire.u32 l with
  | none => rw [h0] at h; cases h
  | some p0 =>
    rcases p0 with ⟨_, r0⟩; rw [h0] at h; dsimp only at h; have l0 := uLEAux_minBytes 4 _ _ _ h0
    cases h1 : Wire.u32 r0 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨_, r1⟩; rw [h1] at h; dsimp only at h; have l1 := uLEAux_minBytes 4 _ _ _ h1
      cases h2 : Wire.u32 r1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨_, r2⟩; rw [h2] at h; dsimp only at h; have l2 := uLEAux_minBytes 4 _ _ _ h2
        cases h3 : Wire.u32 r2 with
        | none => rw [h3] at h; cases h
        | some p3 =>
          rcases p3 with ⟨_, r3⟩; rw [h3] at h; dsimp only at h; have l3 := uLEAux_minBytes 4 _ _ _ h3
          cases h4 : Wire.u32 r3 with
          | none => rw [h4] at h; cases h
          | some p4 =>
            rcases p4 with ⟨_, r4⟩; rw [h4] at h; dsimp only at h; have l4 := uLEAux_minBytes 4 _ _ _ h4
            cases h5 : Wire.u32 r4 with
            | none => rw [h5] at h; cases h
            | some p5 =>
              rcases p5 with ⟨_, r5⟩; rw [h5] at h; dsimp only at h; have l5 := uLEAux_minBytes 4 _ _ _ h5
              cases h6 : Wire.u32 r5 with
              | none => rw [h6] at h; cases h
              | some p6 =>
                rcases p6 with ⟨_, r6⟩; rw [h6] at h; dsimp only at h; have l6 := uLEAux_minBytes 4 _ _ _ h6
                cases h7 : Wire.u32 r6 with
                | none => rw [h7] at h; cases h
                | some p7 =>
                  rcases p7 with ⟨_, r7⟩; rw [h7] at h; dsimp only at h; have l7 := uLEAux_minBytes 4 _ _ _ h7
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩; omega

private theorem readMany_decAt_generic {α β : Type} (emb : β → α)
    (readOne : ByteArray → Nat → Option (α × Nat)) (decOne : Decoder β)
    (hOne : DecRel emb readOne decOne)
    (readMany : ByteArray → Nat → Nat → Array α → Option (Array α × Nat))
    (hZero : ∀ bs pos acc, readMany bs 0 pos acc = some (acc, pos))
    (hNone : ∀ bs n pos acc, readOne bs pos = none → readMany bs (n + 1) pos acc = none)
    (hSome : ∀ bs n pos acc v p, readOne bs pos = some (v, p) →
      readMany bs (n + 1) pos acc = readMany bs n p (acc.push v)) :
    ∀ (bs : ByteArray) (n pos : Nat) (acc : Array β), pos ≤ bs.size →
      DecAt (Array.map emb) bs pos (readMany bs n pos (acc.map emb))
        (manyAux decOne n acc (suf bs pos))
  | bs, 0, pos, acc, hle => by
    rw [hZero]; simp only [manyAux]
    exact ⟨rfl, Nat.le_refl _, hle, rfl⟩
  | bs, n + 1, pos, acc, hle => by
    simp only [manyAux]
    have h1 := hOne bs pos
    cases hr : readOne bs pos with
    | none =>
      rw [hr] at h1; rw [hNone bs n pos _ hr]
      cases hs : decOne (suf bs pos) with | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
    | some vp =>
      rcases vp with ⟨v, p⟩; rw [hr] at h1
      cases hs : decOne (suf bs pos) with
      | none => rw [hs] at h1; exact False.elim h1
      | some br =>
        rcases br with ⟨b, rest⟩; rw [hs] at h1
        rcases h1 with ⟨rfl, hpos, hple, rfl⟩
        rw [hSome bs n pos _ _ _ hr]; dsimp only
        have hpush : (acc.map emb).push (emb b) = (acc.push b).map emb := by simp [Array.map_push]
        rw [hpush]
        have ih := readMany_decAt_generic emb readOne decOne hOne readMany hZero hNone hSome bs n p (acc.push b) hple
        cases hm : readMany bs n p ((acc.push b).map emb) with
        | none =>
          rw [hm] at ih
          cases hms : manyAux decOne n (acc.push b) (suf bs p) with | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
        | some or =>
          rcases or with ⟨out, p'⟩; rw [hm] at ih
          cases hms : manyAux decOne n (acc.push b) (suf bs p) with
          | none => rw [hms] at ih; exact False.elim ih
          | some sr =>
            rcases sr with ⟨sout, srest⟩; rw [hms] at ih
            rcases ih with ⟨rfl, hp', hple', rfl⟩
            exact ⟨rfl, Nat.le_trans hpos hp', hple', rfl⟩

private theorem array_emptyWithCapacity_map {α β : Type} (f : α → β) (n : Nat) :
    Array.emptyWithCapacity n = (#[] : Array α).map f := by
  apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]

private theorem array_map_id_eq {α : Type} : (Array.map (id : α → α)) = id := by
  funext a; exact Array.map_id a

private theorem readManyU8_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt id bs pos (readManyU8 bs n pos (Array.emptyWithCapacity n)) (many Wire.u8 n (suf bs pos)) := by
  have h := readMany_decAt_generic id readU8 Wire.u8 readU8_decRel readManyU8
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyU8; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyU8; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map id n, array_map_id_eq] at h
  exact h

private theorem readManyU16_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt id bs pos (readManyU16 bs n pos (Array.emptyWithCapacity n)) (many Wire.u16 n (suf bs pos)) := by
  have h := readMany_decAt_generic id readU16 Wire.u16 readU16_decRel readManyU16
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyU16; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyU16; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map id n, array_map_id_eq] at h
  exact h

private theorem readManyF32_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofG) bs pos (readManyF32 bs n pos (Array.emptyWithCapacity n))
      (many Wire.felt n (suf bs pos)) := by
  have h := readMany_decAt_generic ofG readF32 Wire.felt readF32_decRel readManyF32
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyF32; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyF32; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map ofG n] at h
  exact h

private theorem readManyE32_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofE) bs pos (readManyE32 bs n pos (Array.emptyWithCapacity n))
      (many Wire.ext3 n (suf bs pos)) := by
  have h := readMany_decAt_generic ofE readE32 Wire.ext3 readE32_decRel readManyE32
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyE32; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyE32; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map ofE n] at h
  exact h

private theorem readManyDigest_decRel (n : Nat) (bs : ByteArray) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt id bs pos (readManyDigest bs n pos (Array.emptyWithCapacity n))
      (many Wire.digest n (suf bs pos)) := by
  have h := readMany_decAt_generic id readDigest Wire.digest readDigest_decRel readManyDigest
    (fun _ _ _ => rfl) (fun _ _ _ _ h => by unfold readManyDigest; rw [h])
    (fun _ _ _ _ _ _ h => by conv => lhs; unfold readManyDigest; rw [h]) bs n pos #[] hle
  rw [← array_emptyWithCapacity_map id n, array_map_id_eq] at h
  exact h

private theorem readVecLen_spec (bs : ByteArray) (pos : Nat) :
    match readVecLen bs pos, Wire.u64 (suf bs pos) with
    | none, none => True
    | none, some (n, rest) => n > rest.length
    | some (n, p), some (n', rest) => n = n' ∧ pos ≤ p ∧ p ≤ bs.size ∧ rest = suf bs p ∧ n ≤ bs.size - p
    | some _, none => False := by
  unfold readVecLen Wire.u64 uLE
  rw [uLE8_eq_split]
  have h1 := readU32W_decRel bs pos
  unfold Wire.u32 uLE at h1
  cases hr1 : readU32W bs pos with
  | none =>
    rw [hr1] at h1
    cases hs1 : uLEAux 4 (suf bs pos) with
    | none => trivial
    | some _ => rw [hs1] at h1; exact False.elim h1
  | some p1 =>
    rcases p1 with ⟨lo, pos1⟩; rw [hr1] at h1
    cases hs1 : uLEAux 4 (suf bs pos) with
    | none => rw [hs1] at h1; exact False.elim h1
    | some sr1 =>
      rcases sr1 with ⟨loN, rest1⟩; rw [hs1] at h1
      rcases h1 with ⟨rfl, hpos1, hle1, rfl⟩
      dsimp only
      have hloLt : loN < 2 ^ 32 := uLE4_lt _ _ _ hs1
      have hloNat : (UInt32.ofNat loN).toNat = loN := by
        rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hloLt]
      have h2 := readU32W_decRel bs pos1
      unfold Wire.u32 uLE at h2
      cases hr2 : readU32W bs pos1 with
      | none =>
        rw [hr2] at h2
        cases hs2 : uLEAux 4 (suf bs pos1) with
        | none => trivial
        | some _ => rw [hs2] at h2; exact False.elim h2
      | some p2 =>
        rcases p2 with ⟨hi, pos2⟩; rw [hr2] at h2
        cases hs2 : uLEAux 4 (suf bs pos1) with
        | none => rw [hs2] at h2; exact False.elim h2
        | some sr2 =>
          rcases sr2 with ⟨hiN, rest2⟩; rw [hs2] at h2
          rcases h2 with ⟨rfl, hpos2, hle2, rfl⟩
          have hhiLt : hiN < 2 ^ 32 := uLE4_lt _ _ _ hs2
          have hhiNat : (UInt32.ofNat hiN).toNat = hiN := by
            rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hhiLt]
          dsimp only
          rw [hloNat, hhiNat]
          have hlen : (suf bs pos2).length = bs.size - pos2 := suf_length bs pos2
          by_cases hgt : hiN > (bs.size - pos2) / 4294967296
          · simp only [hgt, ↓reduceIte]; omega
          · simp only [hgt, ↓reduceIte]
            by_cases heq : hiN = (bs.size - pos2) / 4294967296 ∧ loN > (bs.size - pos2) % 4294967296
            · have hb : ((hiN == (bs.size - pos2) / 4294967296) && decide (loN > (bs.size - pos2) % 4294967296)) = true := by
                simp [heq.1, heq.2]
              simp only [hb, ↓reduceIte]; omega
            · have hb : ((hiN == (bs.size - pos2) / 4294967296) && decide (loN > (bs.size - pos2) % 4294967296)) = false := by
                cases h1 : (hiN == (bs.size - pos2) / 4294967296)
                · rfl
                · have heq1 : hiN = (bs.size - pos2) / 4294967296 := beq_iff_eq.mp h1
                  simp only [Bool.true_and, decide_eq_false_iff_not]; omega
              simp only [hb, Bool.false_eq_true, ↓reduceIte]
              exact ⟨trivial, by omega, hle2, trivial, by omega⟩

private theorem vecFelt_minBytes (l : List UInt8) (a : Array Goldilocks) (rest : List UInt8)
    (h : Wire.vec Wire.felt l = some (a, rest)) : rest.length + 8 ≤ l.length := by
  unfold Wire.vec at h
  simp only [bind, Decoder.bind] at h
  cases hu : Wire.u64 l with
  | none => rw [hu] at h; cases h
  | some nr =>
    rcases nr with ⟨n, r⟩; rw [hu] at h; dsimp only at h
    have l1 := uLEAux_minBytes 8 l n r hu
    have l2 := manyAux_minBytes felt_minBytes n #[] r a rest h
    omega

private theorem decAt_vecLen_many {α β : Type} {emb : β → α}
    {bs : ByteArray} {pos k : Nat} (hkpos : 1 ≤ k)
    {readMany : Nat → Nat → Option (Array α × Nat)} {d : Decoder β}
    (hk : ∀ l b rest, d l = some (b, rest) → rest.length + k ≤ l.length)
    (hmany : ∀ n p, p ≤ bs.size → DecAt (Array.map emb) bs p (readMany n p) (many d n (suf bs p))) :
    DecAt (Array.map emb) bs pos
      (match readVecLen bs pos with
       | none => none
       | some (n, p1) => if n * k > bs.size - p1 then none else readMany n p1)
      (Wire.vec d (suf bs pos)) := by
  unfold Wire.vec
  simp only [bind, Decoder.bind]
  have hvl := readVecLen_spec bs pos
  cases hr : readVecLen bs pos with
  | none =>
    rw [hr] at hvl
    cases hu : Wire.u64 (suf bs pos) with
    | none => trivial
    | some nr =>
      rcases nr with ⟨n, r⟩; rw [hu] at hvl; dsimp only
      have hmul : n * k ≥ n := by
        have := Nat.mul_le_mul_left n hkpos; simpa using this
      have hnone : many d n r = none :=
        manyAux_none_of_short hk n #[] r (by omega)
      rw [hnone]; trivial
  | some np =>
    rcases np with ⟨n, p1⟩; rw [hr] at hvl
    cases hu : Wire.u64 (suf bs pos) with
    | none => rw [hu] at hvl; exact False.elim hvl
    | some nr =>
      rcases nr with ⟨n', rest1⟩; rw [hu] at hvl
      rcases hvl with ⟨rfl, hp1, hle1, rfl, _⟩
      dsimp only
      by_cases hshort : n * k > bs.size - p1
      · simp only [hshort, ↓reduceIte]
        have hnone : many d n (suf bs p1) = none :=
          manyAux_none_of_short hk n #[] (suf bs p1) (by rw [suf_length]; omega)
        rw [hnone]; trivial
      · simp only [hshort, ↓reduceIte]
        have hm := hmany n p1 hle1
        cases r2 : readMany n p1 with
        | none =>
          rw [r2] at hm
          cases s2 : many d n (suf bs p1) with | none => trivial | some _ => rw [s2] at hm; exact False.elim hm
        | some cp =>
          rcases cp with ⟨c, p2⟩; rw [r2] at hm
          cases s2 : many d n (suf bs p1) with
          | none => rw [s2] at hm; exact False.elim hm
          | some cr =>
            rcases cr with ⟨c', rest2⟩; rw [s2] at hm
            rcases hm with ⟨rfl, hp2, hle2, rfl⟩
            exact ⟨rfl, by omega, hle2, rfl⟩

private theorem readClaimOne_decRel :
    DecRel (Array.map ofG)
      (fun bs pos =>
        match readVecLen bs pos with
        | none => none
        | some (m, p1) =>
          if m * 8 > bs.size - p1 then none
          else readManyF32 bs m p1 (Array.emptyWithCapacity m))
      (Wire.vec Wire.felt) :=
  fun bs pos => decAt_vecLen_many (k := 8) (by omega) felt_minBytes (fun m _ hp => readManyF32_decRel m bs hp)

private theorem decodeClaims32_eq (bs : ByteArray) :
    decodeClaims32 bs = (Wire.decodeClaims bs).map (Array.map (Array.map ofG)) := by
  unfold decodeClaims32 Wire.decodeClaims Wire.claims
  have hmany : ∀ n p, p ≤ bs.size →
      DecAt (Array.map (Array.map ofG)) bs p
        (readClaimVec bs n p (Array.emptyWithCapacity n))
        (many (Wire.vec Wire.felt) n (suf bs p)) := by
    intro n p hp
    have h := readMany_decAt_generic (Array.map ofG) _ (Wire.vec Wire.felt) readClaimOne_decRel
      readClaimVec (fun _ _ _ => rfl)
      (fun bs n pos acc h => by
        conv => lhs; unfold readClaimVec
        cases hr : readVecLen bs pos with
        | none => rfl
        | some mp =>
          rcases mp with ⟨m, p1⟩; rw [hr] at h; dsimp only at h ⊢
          by_cases hs : m * 8 > bs.size - p1
          · simp [hs]
          · simp only [hs, ↓reduceIte] at h ⊢; rw [h])
      (fun bs n pos acc v p h => by
        conv => lhs; unfold readClaimVec
        cases hr : readVecLen bs pos with
        | none => rw [hr] at h; cases h
        | some mp =>
          rcases mp with ⟨m, p1⟩; rw [hr] at h; dsimp only at h ⊢
          by_cases hs : m * 8 > bs.size - p1
          · simp [hs] at h
          · simp only [hs, ↓reduceIte] at h ⊢; rw [h])
      bs n p #[] hp
    rw [← array_emptyWithCapacity_map (Array.map ofG) n] at h
    exact h
  have hdec := decAt_vecLen_many (bs := bs) (pos := 0) (k := 8) (by omega) vecFelt_minBytes hmany
  have hrun := decAt_run (Array.map (Array.map ofG)) bs hdec
  have heq : (match readVecLen bs 0 with
      | none => none
      | some (n, p1) => if n * 8 > bs.size - p1 then none
        else match readClaimVec bs n p1 (Array.emptyWithCapacity n) with
          | some (cs, p2) => if p2 == bs.size then some cs else none | none => none) =
      finishDec bs (match readVecLen bs 0 with
        | none => none
        | some (n, p1) => if n * 8 > bs.size - p1 then none else readClaimVec bs n p1 (Array.emptyWithCapacity n)) := by
    cases readVecLen bs 0 with | none => rfl | some np =>
    rcases np with ⟨n, p1⟩; dsimp only; split
    · rfl
    · cases readClaimVec bs n p1 (Array.emptyWithCapacity n) with | none => rfl | some cp => rcases cp with ⟨cs, p2⟩; rfl
  rw [heq]; exact hrun

/-! ### 10.6 Key Decoding, Validation & System Construction -/

private def ofNode : Node Goldilocks → Node F32
  | .const a => .const (ofG a)
  | .var c => .var c
  | .pub i => .pub i
  | .isFirstRow => .isFirstRow
  | .isLastRow => .isLastRow
  | .isTransition => .isTransition
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .neg a => .neg a

private def ofGraph (g : Graph Goldilocks) : Graph F32 where
  nodes := g.nodes.map ofNode
  zeros := g.zeros
  lookups := g.lookups

private def ofKeyCircuit (c : KeyCircuit) : KeyCircuit32 where
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  maxConstraintDegree := c.maxConstraintDegree
  lookupGroupSize := c.lookupGroupSize
  lookupPrefixLen := c.lookupPrefixLen
  graph := ofGraph c.graph

private def ofKey (k : Key) : Key32 where
  vkDigest := k.vkDigest
  params := k.params
  circuits := k.circuits.map ofKeyCircuit
  preprocessedCommit := k.preprocessedCommit
  preprocessedIndices := k.preprocessedIndices

private def ofCircuit (c : Circuit Goldilocks) : Circuit F32 where
  graph := ofGraph c.graph
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  stage2Width := c.stage2Width
  lookupGroupSize := c.lookupGroupSize
  constraintCount := c.constraintCount
  maxConstraintDegree := c.maxConstraintDegree

private def ofSystem (s : System Goldilocks Digest) : System F32 Digest where
  circuits := s.circuits.map ofCircuit
  preprocessedCommit := s.preprocessedCommit
  preprocessedIndices := s.preprocessedIndices
  fri := s.fri
  maxLogDegree := s.maxLogDegree

private def KeySmall (k : Key) : Prop :=
  ∀ c ∈ k.circuits.toList, c.maxConstraintDegree < 2 ^ 16 ∧ c.preprocessedHeight < 2 ^ 32

private theorem decAt_step_short_many {α β α₂ β₂ : Type} {emb : β → α} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos n k : Nat}
    {readMany : Option (Array α × Nat)} {d : Decoder β}
    {res : Option (α₂ × Nat)} {k₂ : Array β → Decoder β₂}
    (hk : ∀ l b rest, d l = some (b, rest) → rest.length + k ≤ l.length)
    (hmany : DecAt (Array.map emb) bs pos readMany (many d n (suf bs pos)))
    (hShort : n * k > bs.size - pos → res = none)
    (hNone : ¬ (n * k > bs.size - pos) → readMany = none → res = none)
    (hSome : ∀ arr p, ¬ (n * k > bs.size - pos) → pos ≤ p → p ≤ bs.size →
      readMany = some (arr.map emb, p) → DecAt emb₂ bs p res (k₂ arr (suf bs p))) :
    DecAt emb₂ bs pos res ((many d n >>= k₂) (suf bs pos)) := by
  by_cases hshort : n * k > bs.size - pos
  · rw [hShort hshort]
    have hnone : many d n (suf bs pos) = none :=
      manyAux_none_of_short hk n #[] (suf bs pos) (by rw [suf_length]; omega)
    simp only [bind, Decoder.bind, hnone]; trivial
  · exact decAt_step hmany (hNone hshort) (fun arr p hp1 hp2 hr => hSome arr p hshort hp1 hp2 hr)

private theorem decAt_step_short_many_id {α α₂ β₂ : Type} {emb₂ : β₂ → α₂}
    {bs : ByteArray} {pos n k : Nat}
    {readMany : Option (Array α × Nat)} {d : Decoder α}
    {res : Option (α₂ × Nat)} {k₂ : Array α → Decoder β₂}
    (hk : ∀ l b rest, d l = some (b, rest) → rest.length + k ≤ l.length)
    (hmany : DecAt id bs pos readMany (many d n (suf bs pos)))
    (hShort : n * k > bs.size - pos → res = none)
    (hNone : ¬ (n * k > bs.size - pos) → readMany = none → res = none)
    (hSome : ∀ arr p, ¬ (n * k > bs.size - pos) → pos ≤ p → p ≤ bs.size →
      readMany = some (arr, p) → DecAt emb₂ bs p res (k₂ arr (suf bs p))) :
    DecAt emb₂ bs pos res ((many d n >>= k₂) (suf bs pos)) := by
  by_cases hshort : n * k > bs.size - pos
  · rw [hShort hshort]
    have hnone : many d n (suf bs pos) = none :=
      manyAux_none_of_short hk n #[] (suf bs pos) (by rw [suf_length]; omega)
    simp only [bind, Decoder.bind, hnone]; trivial
  · exact decAt_step_id hmany (hNone hshort) (fun arr p hp1 hp2 hr => hSome arr p hshort hp1 hp2 hr)

private theorem decAt_step_ensure {α β : Type} {emb : β → α} {bs : ByteArray} {pos : Nat}
    (b : Bool) {res : Option (α × Nat)} {k : Decoder β}
    (hFalse : b = false → res = none)
    (hTrue : b = true → DecAt emb bs pos res (k (suf bs pos))) :
    DecAt emb bs pos res ((Decoder.ensure b >>= fun _ => k) (suf bs pos)) := by
  cases b with
  | false => rw [hFalse rfl]; simp only [Decoder.ensure, bind, Decoder.bind, Bool.false_eq_true, ↓reduceIte]; trivial
  | true => simp only [Decoder.ensure, bind, Decoder.bind, ↓reduceIte]; exact hTrue rfl

private theorem readNode32_decRel : DecRel ofNode readNode32 Wire.node := by
  intro bs pos
  unfold readNode32 Wire.node
  refine decAt_step_id (readU8_decRel bs pos) (fun h => by rw [h]) fun tag p1 _ hl1 h1 => ?_
  rw [h1]; dsimp only
  by_cases h0 : tag = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    refine decAt_step_u16 (fun h => by rw [h]) fun v p2 hvlt _ hl2 h2 => ?_
    rw [h2]; dsimp only
    have hord : v < Goldilocks.order := by
      have : (2 ^ 16 : Nat) < Goldilocks.order := by decide
      omega
    have hltP : UInt64.ofNat v < (0xFFFFFFFF00000001 : UInt64) := UInt64.lt_iff_toNat_lt.mpr (by
      rw [uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega)]
      have : (0xFFFFFFFF00000001 : UInt64).toNat = Goldilocks.order := by decide
      omega)
    have hfelt : feltOfNat? v = some ⟨UInt64.ofNat v, hltP⟩ := by
      unfold feltOfNat? Goldilocks.ofCanonical?; simp [hord, hltP]
    rw [hfelt]
    refine ⟨?_, Nat.le_refl _, hl2, rfl⟩
    simp only [ofNode, Node.const.injEq, ofG, F32.mk.injEq]
    constructor
    · apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, uint64_ofNat_toNat_eq]
      change (UInt32.ofNat v).toNat = _
      rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    · apply UInt32.toNat_inj.mp
      have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
      rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow,
        uint64_ofNat_toNat_eq, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      rfl
  · have h0b : (tag == 0) = false := beq_false_of_ne h0
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : tag = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [u64_eq_split_bind]
      refine decAt_step_u32W (fun h => by rw [h]) fun loN p2 hloLt _ _ h2 => ?_
      rw [h2]; dsimp only
      refine decAt_step_u32W (fun h => by rw [h]) fun hiN p3 hhiLt _ hl3 h3 => ?_
      rw [h3]; dsimp only
      have hloNat : (UInt32.ofNat loN).toNat = loN := by rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hloLt]
      have hhiNat : (UInt32.ofNat hiN).toNat = hiN := by rw [uint32_ofNat_toNat_eq, Nat.mod_eq_of_lt hhiLt]
      have hsm : ((UInt32.ofNat hiN == 0) && decide (UInt32.ofNat loN < 65536)) =
          decide (loN + 4294967296 * hiN < 65536) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj]
        rw [hhiNat, hloNat]
        have hz : (0 : UInt32).toNat = 0 := rfl
        have h65 : (65536 : UInt32).toNat = 65536 := by decide
        rw [hz, h65]; omega
      rw [hsm]
      by_cases hlt65 : loN + 4294967296 * hiN < 65536
      · simp only [hlt65, decide_true, ↓reduceIte, Decoder.fail]; trivial
      · simp only [hlt65, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [F32.ofCanonical?_eq, ← feltOfNat?_u64, hloNat, hhiNat]
        cases feltOfNat? (loN + 4294967296 * hiN) with
        | none => trivial
        | some g => exact decAt_pure hl3 (Node.const g)
    · have h1b : (tag == 1) = false := beq_false_of_ne h1
      simp only [h1, h1b, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : tag = 2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte]
        refine decAt_step_id (readU8_decRel bs p1) (fun h => by rw [h]) fun i p2 _ hl2 h2 => ?_
        rw [h2]; exact decAt_pure hl2 (Node.pub i)
      · have h2b : (tag == 2) = false := beq_false_of_ne h2
        simp only [h2, h2b, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : tag = 3
        · subst h3; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl1 (Node.isFirstRow : Node Goldilocks)
        · have h3b : (tag == 3) = false := beq_false_of_ne h3
          simp only [h3, h3b, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : tag = 4
          · subst h4; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl1 (Node.isLastRow : Node Goldilocks)
          · have h4b : (tag == 4) = false := beq_false_of_ne h4
            simp only [h4, h4b, Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : tag = 5
            · subst h5; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl1 (Node.isTransition : Node Goldilocks)
            · have h5b : (tag == 5) = false := beq_false_of_ne h5
              simp only [h5, h5b, Bool.false_eq_true, ↓reduceIte]
              by_cases h6 : tag = 6
              · subst h6; simp only [beq_self_eq_true, ↓reduceIte]
                refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun a p2 _ _ h2 => ?_
                rw [h2]; dsimp only
                refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun b p3 _ hl3 h3 => ?_
                rw [h3]; exact decAt_pure hl3 (Node.add a b : Node Goldilocks)
              · have h6b : (tag == 6) = false := beq_false_of_ne h6
                simp only [h6, h6b, Bool.false_eq_true, ↓reduceIte]
                by_cases h7 : tag = 7
                · subst h7; simp only [beq_self_eq_true, ↓reduceIte]
                  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun a p2 _ _ h2 => ?_
                  rw [h2]; dsimp only
                  refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun b p3 _ hl3 h3 => ?_
                  rw [h3]; exact decAt_pure hl3 (Node.sub a b : Node Goldilocks)
                · have h7b : (tag == 7) = false := beq_false_of_ne h7
                  simp only [h7, h7b, Bool.false_eq_true, ↓reduceIte]
                  by_cases h8 : tag = 8
                  · subst h8; simp only [beq_self_eq_true, ↓reduceIte]
                    refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun a p2 _ _ h2 => ?_
                    rw [h2]; dsimp only
                    refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun b p3 _ hl3 h3 => ?_
                    rw [h3]; exact decAt_pure hl3 (Node.mul a b : Node Goldilocks)
                  · have h8b : (tag == 8) = false := beq_false_of_ne h8
                    simp only [h8, h8b, Bool.false_eq_true, ↓reduceIte]
                    by_cases h9 : tag = 9
                    · subst h9; simp only [beq_self_eq_true, ↓reduceIte]
                      refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun a p2 _ hl2 h2 => ?_
                      rw [h2]; exact decAt_pure hl2 (Node.neg a : Node Goldilocks)
                    · have h9b : (tag == 9) = false := beq_false_of_ne h9
                      simp only [h9, h9b, Bool.false_eq_true, ↓reduceIte]
                      by_cases hv : 10 ≤ tag ∧ tag ≤ 15
                      · simp only [hv, decide_true, Bool.true_and, ↓reduceIte]
                        refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun col p2 _ hl2 h2 => ?_
                        rw [h2]
                        exact decAt_pure hl2 (Node.var ⟨sourceOfCode ((tag - 10) / 2), (tag - 10) % 2 == 1, col⟩ : Node Goldilocks)
                      · have hvb : (decide (10 ≤ tag) && decide (tag ≤ 15)) = false := by
                          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                        simp only [hv, hvb, Bool.false_eq_true, ↓reduceIte, Decoder.fail]; trivial

private theorem node_minBytes (l : List UInt8) (nd : Node Goldilocks) (rest : List UInt8)
    (h : Wire.node l = some (nd, rest)) : rest.length + 1 ≤ l.length := by
  unfold Wire.node at h
  simp only [bind, pure] at h
  dsimp only [Decoder.bind] at h
  cases ht : Wire.u8 l with
  | none => rw [ht] at h; cases h
  | some tp =>
    rcases tp with ⟨tag, r0⟩; rw [ht] at h; dsimp only at h
    have lt := uLEAux_minBytes 1 l tag r0 ht
    have hge : rest.length ≤ r0.length := by
      by_cases h0 : tag = 0
      · simp only [h0, ↓reduceIte, Decoder.bind] at h
        cases hu : Wire.u16 r0 with
        | none => rw [hu] at h; cases h
        | some vp =>
          rcases vp with ⟨v, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
          cases hf : feltOfNat? v with
          | none => rw [hf] at h; cases h
          | some _ => rw [hf] at h; injection h with h'; injection h' with _ hr; subst hr; omega
      · simp only [h0, ↓reduceIte] at h
        by_cases h1 : tag = 1
        · simp only [h1, ↓reduceIte, Decoder.bind] at h
          cases hu : Wire.u64 r0 with
          | none => rw [hu] at h; cases h
          | some vp =>
            rcases vp with ⟨v, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 8 _ _ _ hu
            by_cases hsm : v < 65536
            · simp only [hsm, ↓reduceIte] at h; cases h
            · simp only [hsm, ↓reduceIte] at h
              cases hf : feltOfNat? v with
              | none => rw [hf] at h; cases h
              | some _ => rw [hf] at h; injection h with h'; injection h' with _ hr; subst hr; omega
        · simp only [h1, ↓reduceIte] at h
          by_cases h2 : tag = 2
          · simp only [h2, ↓reduceIte, Decoder.bind] at h
            cases hu : Wire.u8 r0 with
            | none => rw [hu] at h; cases h
            | some vp => rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 1 _ _ _ hu; injection h with h'; injection h' with _ hr; subst hr; omega
          · simp only [h2, ↓reduceIte] at h
            by_cases h3 : tag = 3
            · simp only [h3, ↓reduceIte] at h; injection h with h'; injection h' with _ hr; subst hr; omega
            · simp only [h3, ↓reduceIte] at h
              by_cases h4 : tag = 4
              · simp only [h4, ↓reduceIte] at h; injection h with h'; injection h' with _ hr; subst hr; omega
              · simp only [h4, ↓reduceIte] at h
                by_cases h5 : tag = 5
                · simp only [h5, ↓reduceIte] at h; injection h with h'; injection h' with _ hr; subst hr; omega
                · simp only [h5, ↓reduceIte] at h
                  by_cases h6 : tag = 6
                  · simp only [h6, ↓reduceIte, Decoder.bind] at h
                    cases hu : Wire.u16 r0 with
                    | none => rw [hu] at h; cases h
                    | some vp =>
                      rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
                      cases hv : Wire.u16 r1 with
                      | none => rw [hv] at h; cases h
                      | some wp => rcases wp with ⟨_, r2⟩; rw [hv] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ hv; injection h with h'; injection h' with _ hr; subst hr; omega
                  · simp only [h6, ↓reduceIte] at h
                    by_cases h7 : tag = 7
                    · simp only [h7, ↓reduceIte, Decoder.bind] at h
                      cases hu : Wire.u16 r0 with
                      | none => rw [hu] at h; cases h
                      | some vp =>
                        rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
                        cases hv : Wire.u16 r1 with
                        | none => rw [hv] at h; cases h
                        | some wp => rcases wp with ⟨_, r2⟩; rw [hv] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ hv; injection h with h'; injection h' with _ hr; subst hr; omega
                    · simp only [h7, ↓reduceIte] at h
                      by_cases h8 : tag = 8
                      · simp only [h8, ↓reduceIte, Decoder.bind] at h
                        cases hu : Wire.u16 r0 with
                        | none => rw [hu] at h; cases h
                        | some vp =>
                          rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
                          cases hv : Wire.u16 r1 with
                          | none => rw [hv] at h; cases h
                          | some wp => rcases wp with ⟨_, r2⟩; rw [hv] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ hv; injection h with h'; injection h' with _ hr; subst hr; omega
                      · simp only [h8, ↓reduceIte] at h
                        by_cases h9 : tag = 9
                        · simp only [h9, ↓reduceIte, Decoder.bind] at h
                          cases hu : Wire.u16 r0 with
                          | none => rw [hu] at h; cases h
                          | some vp => rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu; injection h with h'; injection h' with _ hr; subst hr; omega
                        · simp only [h9, ↓reduceIte] at h
                          by_cases h10 : 10 ≤ tag ∧ tag ≤ 15
                          · simp only [h10, and_self, ↓reduceIte, Decoder.bind] at h
                            cases hu : Wire.u16 r0 with
                            | none => rw [hu] at h; cases h
                            | some vp => rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu; injection h with h'; injection h' with _ hr; subst hr; omega
                          · simp only [h10, ↓reduceIte] at h; cases h
    omega

private theorem u16_minBytes (l : List UInt8) (a : Nat) (rest : List UInt8)
    (h : Wire.u16 l = some (a, rest)) : rest.length + 2 ≤ l.length := by
  have := uLEAux_minBytes 2 l a rest h; omega

private theorem readLookup32_decRel : DecRel id readLookup32 Wire.lookup := by
  intro bs pos
  unfold readLookup32 Wire.lookup
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun mult p1 _ _ h1 => ?_
  rw [h1]; dsimp only
  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun n p2 _ hl2 h2 => ?_
  rw [h2]; dsimp only
  refine decAt_step_short_many_id (k := 2) u16_minBytes (readManyU16_decRel n bs hl2)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun args p3 hs _ hl3 h3 => ?_
  simp only [hs, ↓reduceIte, h3]
  exact decAt_pure hl3 ({ multiplicity := mult, args } : Lookup)

private theorem lookup_minBytes (l : List UInt8) (lk : Lookup) (rest : List UInt8)
    (h : Wire.lookup l = some (lk, rest)) : rest.length + 4 ≤ l.length := by
  unfold Wire.lookup at h
  dsimp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h1 : Wire.u16 l with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨_, r1⟩; rw [h1] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ h1
    cases h2 : Wire.u16 r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨n, r2⟩; rw [h2] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ h2
      cases h3 : many Wire.u16 n r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨_, r3⟩; rw [h3] at h; dsimp only at h
        have l3 := manyAux_minBytes u16_minBytes n #[] r2 _ r3 h3
        injection h with h'; injection h' with _ hr; subst hr; omega

private theorem readKeyCircuit32_decRel : DecRel ofKeyCircuit readKeyCircuit32 Wire.keyCircuit := by
  intro bs pos
  unfold readKeyCircuit32 Wire.keyCircuit
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun mw p1 _ _ h1 => ?_; rw [h1]; dsimp only
  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun pw p2 _ _ h2 => ?_; rw [h2]; dsimp only
  refine decAt_step_id (readU32_decRel bs p2) (fun h => by rw [h]) fun ph p3 _ _ h3 => ?_; rw [h3]; dsimp only
  refine decAt_step_id (readU16_decRel bs p3) (fun h => by rw [h]) fun md p4 _ _ h4 => ?_; rw [h4]; dsimp only
  refine decAt_step_id (readU8_decRel bs p4) (fun h => by rw [h]) fun lgs p5 _ _ h5 => ?_; rw [h5]; dsimp only
  refine decAt_step_id (readU16_decRel bs p5) (fun h => by rw [h]) fun nc p6 _ _ h6 => ?_; rw [h6]; dsimp only
  refine decAt_step_id (readU16_decRel bs p6) (fun h => by rw [h]) fun lpl p7 _ hl7 h7 => ?_; rw [h7]; dsimp only
  have hnodes : DecAt (Array.map ofNode) bs p7
      (readManyNode32 bs nc p7 (Array.emptyWithCapacity nc)) (many Wire.node nc (suf bs p7)) := by
    have h := readMany_decAt_generic ofNode readNode32 Wire.node readNode32_decRel readManyNode32
      (fun _ _ _ => rfl) (fun _ _ _ _ hh => by unfold readManyNode32; rw [hh])
      (fun _ _ _ _ _ _ hh => by conv => lhs; unfold readManyNode32; rw [hh]) bs nc p7 #[] hl7
    rw [← array_emptyWithCapacity_map ofNode nc] at h; exact h
  refine decAt_step_short_many (emb := ofNode) (k := 1) node_minBytes hnodes
    (fun hs => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, hn]) fun nodes p8 hs _ _ h8 => ?_
  simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, h8]
  refine decAt_step_id (readU16_decRel bs p8) (fun h => by rw [h]) fun zc p9 _ hl9 h9 => ?_; rw [h9]; dsimp only
  refine decAt_step_short_many_id (k := 2) u16_minBytes (readManyU16_decRel zc bs hl9)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun zeros p10 hs _ _ h10 => ?_
  simp only [hs, ↓reduceIte, h10]
  refine decAt_step_id (readU16_decRel bs p10) (fun h => by rw [h]) fun lc p11 _ hl11 h11 => ?_; rw [h11]; dsimp only
  have hlookups : DecAt id bs p11
      (readManyLookup32 bs lc p11 (Array.emptyWithCapacity lc)) (many Wire.lookup lc (suf bs p11)) := by
    have h := readMany_decAt_generic id readLookup32 Wire.lookup readLookup32_decRel readManyLookup32
      (fun _ _ _ => rfl) (fun _ _ _ _ hh => by unfold readManyLookup32; rw [hh])
      (fun _ _ _ _ _ _ hh => by conv => lhs; unfold readManyLookup32; rw [hh]) bs lc p11 #[] hl11
    rw [← array_emptyWithCapacity_map id lc, array_map_id_eq] at h; exact h
  refine decAt_step_short_many_id (k := 4) lookup_minBytes hlookups
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun lookups p12 hs _ hl12 h12 => ?_
  simp only [hs, ↓reduceIte, h12]
  exact decAt_pure (emb := ofKeyCircuit) hl12 ⟨mw, pw, ph, md, lgs, lpl, ⟨nodes, zeros, lookups⟩⟩

private theorem keyCircuit_minBytes_and_small (l : List UInt8) (c : KeyCircuit) (rest : List UInt8)
    (h : Wire.keyCircuit l = some (c, rest)) :
    rest.length + 19 ≤ l.length ∧ c.maxConstraintDegree < 2 ^ 16 ∧ c.preprocessedHeight < 2 ^ 32 := by
  unfold Wire.keyCircuit at h
  dsimp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h1 : Wire.u16 l with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨_, r1⟩; rw [h1] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ h1
    cases h2 : Wire.u16 r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨_, r2⟩; rw [h2] at h; dsimp only at h; have l2 := uLEAux_minBytes 2 _ _ _ h2
      cases h3 : Wire.u32 r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨ph, r3⟩; rw [h3] at h; dsimp only at h; have l3 := uLEAux_minBytes 4 _ _ _ h3; have hph := uLE4_lt _ _ _ h3
        cases h4 : Wire.u16 r3 with
        | none => rw [h4] at h; cases h
        | some p4 =>
          rcases p4 with ⟨md, r4⟩; rw [h4] at h; dsimp only at h; have l4 := uLEAux_minBytes 2 _ _ _ h4; have hmd := uLE2_lt _ _ _ h4
          cases h5 : Wire.u8 r4 with
          | none => rw [h5] at h; cases h
          | some p5 =>
            rcases p5 with ⟨_, r5⟩; rw [h5] at h; dsimp only at h; have l5 := uLEAux_minBytes 1 _ _ _ h5
            cases h6 : Wire.u16 r5 with
            | none => rw [h6] at h; cases h
            | some p6 =>
              rcases p6 with ⟨nc, r6⟩; rw [h6] at h; dsimp only at h; have l6 := uLEAux_minBytes 2 _ _ _ h6
              cases h7 : Wire.u16 r6 with
              | none => rw [h7] at h; cases h
              | some p7 =>
                rcases p7 with ⟨_, r7⟩; rw [h7] at h; dsimp only at h; have l7 := uLEAux_minBytes 2 _ _ _ h7
                cases h8 : many Wire.node nc r7 with
                | none => rw [h8] at h; cases h
                | some p8 =>
                  rcases p8 with ⟨_, r8⟩; rw [h8] at h; dsimp only at h; have l8 := manyAux_minBytes node_minBytes nc #[] r7 _ r8 h8
                  cases h9 : Wire.u16 r8 with
                  | none => rw [h9] at h; cases h
                  | some p9 =>
                    rcases p9 with ⟨zc, r9⟩; rw [h9] at h; dsimp only at h; have l9 := uLEAux_minBytes 2 _ _ _ h9
                    cases h10 : many Wire.u16 zc r9 with
                    | none => rw [h10] at h; cases h
                    | some p10 =>
                      rcases p10 with ⟨_, r10⟩; rw [h10] at h; dsimp only at h
                      have l10 := manyAux_minBytes u16_minBytes zc #[] r9 _ r10 h10
                      cases h11 : Wire.u16 r10 with
                      | none => rw [h11] at h; cases h
                      | some p11 =>
                        rcases p11 with ⟨lc, r11⟩; rw [h11] at h; dsimp only at h; have l11 := uLEAux_minBytes 2 _ _ _ h11
                        cases h12 : many Wire.lookup lc r11 with
                        | none => rw [h12] at h; cases h
                        | some p12 =>
                          rcases p12 with ⟨_, r12⟩; rw [h12] at h; dsimp only at h
                          have l12 := manyAux_minBytes lookup_minBytes lc #[] r11 _ r12 h12
                          injection h with h'; injection h' with hc hr; subst hc; subst hr
                          exact ⟨by omega, hmd, hph⟩

private theorem manyAux_prop {α : Type} {d : Decoder α} {P : α → Prop}
    (hP : ∀ l a r, d l = some (a, r) → P a) :
    ∀ (n : Nat) (acc : Array α) (l : List UInt8) (out : Array α) (rest : List UInt8),
      (∀ x ∈ acc.toList, P x) → manyAux d n acc l = some (out, rest) → ∀ x ∈ out.toList, P x
  | 0, acc, _, _, _, hacc, hm => by simp [manyAux] at hm; rcases hm with ⟨rfl, _⟩; exact hacc
  | n + 1, acc, l, out, rest, hacc, hm => by
    simp only [manyAux] at hm
    cases hd : d l with
    | none => rw [hd] at hm; cases hm
    | some ar =>
      rw [hd] at hm
      apply manyAux_prop hP n (acc.push ar.1) ar.2 out rest _ hm
      intro x hx
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hacc x hx
      · exact hP l ar.1 ar.2 hd

private theorem readFlag16_decRel : DecRel id readFlag16 Wire.flag16 := by
  intro bs pos
  unfold readFlag16 Wire.flag16
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun v p _ hl h1 => ?_
  rw [h1]; dsimp only
  by_cases h0 : v = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl false
  · have h0b : (v == 0) = false := beq_false_of_ne h0
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : v = 1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl true
    · have h1b : (v == 1) = false := beq_false_of_ne h1
      simp only [h1, h1b, Bool.false_eq_true, ↓reduceIte, Decoder.fail]; trivial

private theorem readKeyParams32_decRel : DecRel id readKeyParams32 Wire.keyParams := by
  intro bs pos
  unfold readKeyParams32 Wire.keyParams
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun a p1 _ _ h1 => ?_; rw [h1]; dsimp only
  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun b p2 _ _ h2 => ?_; rw [h2]; dsimp only
  refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun c p3 _ _ h3 => ?_; rw [h3]; dsimp only
  refine decAt_step_id (readU16_decRel bs p3) (fun h => by rw [h]) fun d p4 _ _ h4 => ?_; rw [h4]; dsimp only
  refine decAt_step_id (readU16_decRel bs p4) (fun h => by rw [h]) fun e p5 _ _ h5 => ?_; rw [h5]; dsimp only
  refine decAt_step_id (readU16_decRel bs p5) (fun h => by rw [h]) fun f p6 _ _ h6 => ?_; rw [h6]; dsimp only
  refine decAt_step_id (readU16_decRel bs p6) (fun h => by rw [h]) fun g p7 _ _ h7 => ?_; rw [h7]; dsimp only
  refine decAt_step_id (readFlag16_decRel bs p7) (fun h => by rw [h]) fun fl p8 _ hl8 h8 => ?_; rw [h8]; dsimp only
  exact decAt_pure hl8 ({ logBlowup := a, capHeight := b, logFinalPolyLen := c, maxLogArity := d, numQueries := e, commitPowBits := f, queryPowBits := g, stage1Pinning := fl } : KeyParams)

private theorem readKeyCommit32_decRel : DecRel id readKeyCommit32 Wire.keyCommit := by
  intro bs pos
  unfold readKeyCommit32 Wire.keyCommit
  refine decAt_step_id (readU8_decRel bs pos) (fun h => by rw [h]) fun tag p1 _ hl1 h1 => ?_
  rw [h1]; dsimp only
  by_cases h0 : tag = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl1 (none : Option (Array Digest))
  · have h0b : (tag == 0) = false := beq_false_of_ne h0
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : tag = 1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
      refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun n p2 _ hl2 h2 => ?_
      rw [h2]; dsimp only
      refine decAt_step_short_many_id (k := 32) digest_minBytes (readManyDigest_decRel n bs hl2)
        (fun hs => by simp only [hs, ↓reduceIte])
        (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun cap p3 hs _ hl3 h3 => ?_
      simp only [hs, ↓reduceIte, h3]
      exact decAt_pure hl3 (some cap)
    · have h1b : (tag == 1) = false := beq_false_of_ne h1
      simp only [h1, h1b, Bool.false_eq_true, ↓reduceIte, Decoder.fail]; trivial

private theorem prepIndex_decRel :
    DecRel id
      (fun bs pos =>
        match readU16 bs pos with
        | none => none
        | some (v, p) => some (if v == 65535 then none else some v, p))
      Wire.prepIndex := by
  intro bs pos
  dsimp only
  unfold Wire.prepIndex
  refine decAt_step_id (readU16_decRel bs pos) (fun h => by rw [h]) fun v p _ hl h1 => ?_
  rw [h1]; dsimp only
  by_cases hv : v = 65535
  · subst hv; simp only [beq_self_eq_true, ↓reduceIte]; exact decAt_pure hl (none : Option Nat)
  · have hvb : (v == 65535) = false := beq_false_of_ne hv
    simp only [hv, hvb, Bool.false_eq_true, ↓reduceIte]; exact decAt_pure hl (some v)

private theorem prepIndex_minBytes (l : List UInt8) (o : Option Nat) (rest : List UInt8)
    (h : Wire.prepIndex l = some (o, rest)) : rest.length + 2 ≤ l.length := by
  unfold Wire.prepIndex at h
  dsimp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases hu : Wire.u16 l with
  | none => rw [hu] at h; cases h
  | some vp =>
    rcases vp with ⟨_, r1⟩; rw [hu] at h; dsimp only at h; have l1 := uLEAux_minBytes 2 _ _ _ hu
    injection h with h'; injection h' with _ hr; subst hr; omega

private theorem readKeyRaw32_decAt (bs : ByteArray) :
    DecAt ofKey bs 0
      (match readU16 bs 0 with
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
                  some (⟨vkDigest, params, circuits, preprocessedCommit, preprocessedIndices⟩, p9))
      (Wire.key (suf bs 0)) := by
  unfold Wire.key keyVersion
  refine decAt_step_id (readU16_decRel bs 0) (fun h => by rw [h]) fun ver p1 _ _ h1 => ?_; rw [h1]; dsimp only
  refine decAt_step_ensure (ver == 7) (fun hf => by simp only [bne, hf, Bool.not_false, ↓reduceIte]) fun ht => ?_; simp only [bne, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_id (readU16_decRel bs p1) (fun h => by rw [h]) fun ed p2 _ _ h2 => ?_; rw [h2]; dsimp only
  refine decAt_step_ensure (ed == 3) (fun hf => by simp only [hf, Bool.not_false, ↓reduceIte]) fun ht => ?_; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_id (readU16_decRel bs p2) (fun h => by rw [h]) fun ba p3 _ _ h3 => ?_; rw [h3]; dsimp only
  refine decAt_step_ensure (ba == 1) (fun hf => by simp only [hf, Bool.not_false, ↓reduceIte]) fun ht => ?_; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_id (readDigest_decRel bs p3) (fun h => by rw [h]) fun vkd p4 _ _ h4 => ?_; rw [h4]; dsimp only
  refine decAt_step_id (readKeyParams32_decRel bs p4) (fun h => by rw [h]) fun params p5 _ _ h5 => ?_; rw [h5]; dsimp only
  refine decAt_step_id (readU16_decRel bs p5) (fun h => by rw [h]) fun n p6 _ hl6 h6 => ?_; rw [h6]; dsimp only
  have hcs : DecAt (Array.map ofKeyCircuit) bs p6
      (readManyKeyCircuit32 bs n p6 (Array.emptyWithCapacity n)) (many Wire.keyCircuit n (suf bs p6)) := by
    have h := readMany_decAt_generic ofKeyCircuit readKeyCircuit32 Wire.keyCircuit readKeyCircuit32_decRel
      readManyKeyCircuit32 (fun _ _ _ => rfl) (fun _ _ _ _ hh => by unfold readManyKeyCircuit32; rw [hh])
      (fun _ _ _ _ _ _ hh => by conv => lhs; unfold readManyKeyCircuit32; rw [hh]) bs n p6 #[] hl6
    rw [← array_emptyWithCapacity_map ofKeyCircuit n] at h; exact h
  refine decAt_step_short_many (emb := ofKeyCircuit) (k := 19)
    (fun l c r hc => (keyCircuit_minBytes_and_small l c r hc).1) hcs
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun circuits p7 hs _ _ h7 => ?_
  simp only [hs, ↓reduceIte, h7]
  refine decAt_step_id (readKeyCommit32_decRel bs p7) (fun h => by rw [h]) fun pc p8 _ hl8 h8 => ?_; rw [h8]; dsimp only
  have hpi : DecAt id bs p8
      (readManyPrepIndex32 bs n p8 (Array.emptyWithCapacity n)) (many Wire.prepIndex n (suf bs p8)) := by
    have h := readMany_decAt_generic id _ Wire.prepIndex prepIndex_decRel
      readManyPrepIndex32 (fun _ _ _ => rfl)
      (fun bs n pos acc hh => by
        conv => lhs; unfold readManyPrepIndex32
        cases hr : readU16 bs pos with
        | none => rfl
        | some vp => rcases vp with ⟨v, p⟩; rw [hr] at hh; cases hh)
      (fun bs n pos acc v p hh => by
        conv => lhs; unfold readManyPrepIndex32
        cases hr : readU16 bs pos with
        | none => rw [hr] at hh; cases hh
        | some vp =>
          rcases vp with ⟨v0, p0⟩; rw [hr] at hh
          injection hh with h'; injection h' with hv hp
          rw [← hv, ← hp])
      bs n p8 #[] hl8
    rw [← array_emptyWithCapacity_map id n, array_map_id_eq] at h; exact h
  refine decAt_step_short_many_id (k := 2) prepIndex_minBytes hpi
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun pi p9 hs _ hl9 h9 => ?_
  simp only [hs, ↓reduceIte, h9]
  exact decAt_pure (emb := ofKey) hl9 ⟨vkd, params, circuits, pc, pi⟩

private theorem readKeyRaw32_eq (bs : ByteArray) :
    readKeyRaw32 bs = (Decoder.run Wire.key bs).map ofKey ∧
      ∀ k, Decoder.run Wire.key bs = some k → KeySmall k := by
  have hsmall : ∀ k, Decoder.run Wire.key bs = some k → KeySmall k := by
    intro k hk
    unfold Decoder.run Decoder.runList Wire.key at hk
    simp only [bind, Decoder.bind, Decoder.ensure, pure, Decoder.pure] at hk
    cases h1 : Wire.u16 bs.data.toList with
    | none => rw [h1] at hk; cases hk
    | some p1 =>
      rcases p1 with ⟨v1, r1⟩; rw [h1] at hk; dsimp only at hk
      by_cases e1 : (v1 == keyVersion) = true
      · simp only [e1, ↓reduceIte] at hk
        cases h2 : Wire.u16 r1 with
        | none => rw [h2] at hk; cases hk
        | some p2 =>
          rcases p2 with ⟨v2, r2⟩; rw [h2] at hk; dsimp only at hk
          by_cases e2 : (v2 == 3) = true
          · simp only [e2, ↓reduceIte] at hk
            cases h3 : Wire.u16 r2 with
            | none => rw [h3] at hk; cases hk
            | some p3 =>
              rcases p3 with ⟨v3, r3⟩; rw [h3] at hk; dsimp only at hk
              by_cases e3 : (v3 == 1) = true
              · simp only [e3, ↓reduceIte] at hk
                cases h4 : Wire.digest r3 with
                | none => rw [h4] at hk; cases hk
                | some p4 =>
                  rcases p4 with ⟨_, r4⟩; rw [h4] at hk; dsimp only at hk
                  cases h5 : Wire.keyParams r4 with
                  | none => rw [h5] at hk; cases hk
                  | some p5 =>
                    rcases p5 with ⟨_, r5⟩; rw [h5] at hk; dsimp only at hk
                    cases h6 : Wire.u16 r5 with
                    | none => rw [h6] at hk; cases hk
                    | some p6 =>
                      rcases p6 with ⟨n, r6⟩; rw [h6] at hk; dsimp only at hk
                      cases h7 : many Wire.keyCircuit n r6 with
                      | none => rw [h7] at hk; cases hk
                      | some p7 =>
                        rcases p7 with ⟨cs, r7⟩; rw [h7] at hk; dsimp only at hk
                        cases h8 : Wire.keyCommit r7 with
                        | none => rw [h8] at hk; cases hk
                        | some p8 =>
                          rcases p8 with ⟨_, r8⟩; rw [h8] at hk; dsimp only at hk
                          cases h9 : many Wire.prepIndex n r8 with
                          | none => rw [h9] at hk; cases hk
                          | some p9 =>
                            rcases p9 with ⟨_, r9⟩; rw [h9] at hk; dsimp only at hk
                            cases hr9 : r9 with
                            | cons _ _ => rw [hr9] at hk; cases hk
                            | nil =>
                              rw [hr9] at hk; simp at hk; subst hk
                              exact manyAux_prop (fun l c r hc =>
                                let ⟨_, hmd, hph⟩ := keyCircuit_minBytes_and_small l c r hc
                                ⟨hmd, hph⟩) n #[] r6 cs r7 (by simp) h7
              · simp [e3] at hk
          · simp [e2] at hk
      · simp [e1] at hk
  refine ⟨?_, hsmall⟩
  have hrun := decAt_run ofKey bs (readKeyRaw32_decAt bs)
  have heq : readKeyRaw32 bs =
      finishDec bs (match readU16 bs 0 with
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
                  some (⟨vkDigest, params, circuits, preprocessedCommit, preprocessedIndices⟩, p9)) := by
    unfold readKeyRaw32
    cases readU16 bs 0 with | none => rfl | some p1 =>
    rcases p1 with ⟨ver, pos1⟩; dsimp only; split
    · rfl
    · cases readU16 bs pos1 with | none => rfl | some p2 =>
      rcases p2 with ⟨ed, pos2⟩; dsimp only; split
      · rfl
      · cases readU16 bs pos2 with | none => rfl | some p3 =>
        rcases p3 with ⟨ba, pos3⟩; dsimp only; split
        · rfl
        · cases readDigest bs pos3 with | none => rfl | some p4 =>
          rcases p4 with ⟨vkd, pos4⟩; dsimp only
          cases readKeyParams32 bs pos4 with | none => rfl | some p5 =>
          rcases p5 with ⟨params, pos5⟩; dsimp only
          cases readU16 bs pos5 with | none => rfl | some p6 =>
          rcases p6 with ⟨n, pos6⟩; dsimp only; split
          · rfl
          · cases readManyKeyCircuit32 bs n pos6 (Array.emptyWithCapacity n) with | none => rfl | some p7 =>
            rcases p7 with ⟨cs, pos7⟩; dsimp only
            cases readKeyCommit32 bs pos7 with | none => rfl | some p8 =>
            rcases p8 with ⟨pc, pos8⟩; dsimp only; split
            · rfl
            · cases readManyPrepIndex32 bs n pos8 (Array.emptyWithCapacity n) with
              | none => rfl | some p9 => rcases p9 with ⟨pi, pos9⟩; rfl
  rw [heq]; exact hrun

/-! ### Key Structural Checks Equivalence -/

private def nodeDegOpt (degs : Array Nat) : Node Goldilocks → Option Nat
  | .const _ | .pub _ | .isTransition => some 0
  | .var _ | .isFirstRow | .isLastRow => some 1
  | .add a b | .sub a b => do let da ← degs[a]?; let db ← degs[b]?; some (max da db)
  | .mul a b => do let da ← degs[a]?; let db ← degs[b]?; if da + db ≤ maxNodeDegree then some (da + db) else none
  | .neg a => degs[a]?

private theorem recomputeDegreesLoop_eq (nodes : Array (Node Goldilocks)) :
    ∀ (rem i : Nat) (degs : Array Nat), i + rem = nodes.size →
      recomputeDegreesLoop (nodes.map ofNode) i rem degs =
        (nodes.toList.drop i).foldlM (init := degs) fun degs nd =>
          (nodeDegOpt degs nd).bind fun d => some (degs.push d)
  | 0, i, degs, h => by
    have hge : nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [recomputeDegreesLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, degs, h => by
    unfold recomputeDegreesLoop
    have hi : i < nodes.size := by omega
    have hiM : i < (nodes.map ofNode).size := by simpa using hi
    have hiL : i < nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.foldlM_cons]
    simp only [Array.getElem_toList]
    have hstep :
        (match ofNode nodes[i] with
          | .const _ | .pub _ | .isTransition => some 0
          | .var _ | .isFirstRow | .isLastRow => some 1
          | .add a b | .sub a b =>
            if ha : a < degs.size then
              if hb : b < degs.size then some (max degs[a] degs[b]) else none
            else none
          | .mul a b =>
            if ha : a < degs.size then
              if hb : b < degs.size then
                let s := degs[a] + degs[b]
                if s ≤ 0xFFFFFFFF then some s else none
              else none
            else none
          | .neg a => if ha : a < degs.size then some degs[a] else none) =
        nodeDegOpt degs nodes[i] := by
      cases nodes[i] with
      | const _ | pub _ | isTransition | var _ | isFirstRow | isLastRow => rfl
      | add a b | sub a b =>
        by_cases ha : a < degs.size
        · by_cases hb : b < degs.size
          · simp [ofNode, nodeDegOpt, ha, hb]
          · simp [ofNode, nodeDegOpt, ha, hb]
        · simp [ofNode, nodeDegOpt, ha]
      | mul a b =>
        by_cases ha : a < degs.size
        · by_cases hb : b < degs.size
          · simp only [ofNode, nodeDegOpt, ha, hb, ↓reduceDIte, Array.getElem?_eq_getElem, maxNodeDegree, bind, Option.bind]
            rfl
          · simp [ofNode, nodeDegOpt, ha, hb]
        · simp [ofNode, nodeDegOpt, ha]
      | neg a =>
        by_cases ha : a < degs.size
        · simp [ofNode, nodeDegOpt, ha]
        · simp [ofNode, nodeDegOpt, ha]
    rw [hstep]
    cases nodeDegOpt degs nodes[i] with
    | none => rfl
    | some d =>
      dsimp only [bind, Option.bind]
      exact recomputeDegreesLoop_eq nodes rem (i + 1) (degs.push d) (by omega)

private theorem recomputeDegrees32_eq (nodes : Array (Node Goldilocks)) :
    recomputeDegrees32 (nodes.map ofNode) = recomputeDegrees? nodes := by
  unfold recomputeDegrees32 recomputeDegrees?
  rw [Array.size_map, array_emptyWithCapacity_map id nodes.size, Array.map_id]
  rw [recomputeDegreesLoop_eq nodes nodes.size 0 #[] (Nat.zero_add _), List.drop_zero, ← Array.foldlM_toList]
  congr 1
  funext degs nd
  cases nd with
  | const _ | pub _ | isTransition | var _ | isFirstRow | isLastRow => rfl
  | add a b | sub a b =>
    unfold nodeDegOpt; dsimp only
    cases degs[a]? with | none => rfl | some _ => cases degs[b]? <;> rfl
  | mul a b =>
    unfold nodeDegOpt; dsimp only
    cases degs[a]? with
    | none => rfl
    | some da =>
      cases degs[b]? with
      | none => rfl
      | some db => by_cases h : da + db ≤ maxNodeDegree <;> simp only [bind, Option.bind, h, ↓reduceIte] <;> rfl
  | neg a => unfold nodeDegOpt; dsimp only; cases degs[a]? <;> rfl

private theorem nodeBoundsLoop_eq (c : KeyCircuit) :
    ∀ (rem i : Nat), i + rem = c.graph.nodes.size →
      nodeBoundsLoop (ofKeyCircuit c) (ofKeyCircuit c).stage2Width i rem =
        (c.graph.nodes.toList.drop i).all fun nd =>
          match nd with
          | .pub idx => decide (idx < numPublics)
          | .var col =>
            let width := match col.source with
              | .preprocessed => c.preprocessedWidth
              | .main => c.mainWidth
              | .stage2 => c.stage2Width
            decide (col.index < width)
          | _ => true
  | 0, i, h => by
    have hge : c.graph.nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [nodeBoundsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold nodeBoundsLoop
    have hi : i < c.graph.nodes.size := by omega
    have hiM : i < (ofKeyCircuit c).graph.nodes.size := by simpa [ofKeyCircuit, ofGraph] using hi
    have hiL : i < c.graph.nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.all_cons]
    simp only [Array.getElem_toList]
    have hs2 : (ofKeyCircuit c).stage2Width = c.stage2Width := rfl
    have hnd : (ofKeyCircuit c).graph.nodes[i]'hiM = ofNode c.graph.nodes[i] := by
      simp [ofKeyCircuit, ofGraph]
    rw [hnd, hs2]
    have hok :
        (match ofNode c.graph.nodes[i] with
          | .pub idx => decide (idx < 12)
          | .var col =>
            let w := match col.source with
              | .preprocessed => (ofKeyCircuit c).preprocessedWidth
              | .main => (ofKeyCircuit c).mainWidth
              | .stage2 => c.stage2Width
            decide (col.index < w)
          | _ => true) =
        (match c.graph.nodes[i] with
          | .pub idx => decide (idx < numPublics)
          | .var col =>
            let width := match col.source with
              | .preprocessed => c.preprocessedWidth
              | .main => c.mainWidth
              | .stage2 => c.stage2Width
            decide (col.index < width)
          | _ => true) := by
      cases c.graph.nodes[i] <;> rfl
    change (if _ == true then _ else false) = _
    rw [hok]
    cases (match c.graph.nodes[i] with
      | .pub idx => decide (idx < numPublics)
      | .var col =>
        let width := match col.source with
          | .preprocessed => c.preprocessedWidth
          | .main => c.mainWidth
          | .stage2 => c.stage2Width
        decide (col.index < width)
      | _ => true) with
    | false => rfl
    | true =>
      simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
      exact nodeBoundsLoop_eq c rem (i + 1) (by omega)

private theorem allLtNatLoop_eq (a : Array Nat) (bound : Nat) :
    ∀ (rem i : Nat), i + rem = a.size →
      allLtNatLoop a bound i rem = (a.toList.drop i).all (· < bound)
  | 0, i, h => by
    have hge : a.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [allLtNatLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold allLtNatLoop
    have hi : i < a.size := by omega
    have hiL : i < a.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.all_cons]
    simp only [Array.getElem_toList]
    by_cases hlt : a[i] < bound
    · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte]
      exact allLtNatLoop_eq a bound rem (i + 1) (by omega)
    · simp [hlt]

private theorem lookupsInPrefixLoop_eq (lookups : Array Lookup) (pref : Nat) :
    ∀ (rem i : Nat), i + rem = lookups.size →
      lookupsInPrefixLoop lookups pref i rem =
        (lookups.toList.drop i).all (fun l => (lookupRoots l).all (· < pref))
  | 0, i, h => by
    have hge : lookups.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [lookupsInPrefixLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold lookupsInPrefixLoop
    have hi : i < lookups.size := by omega
    have hiL : i < lookups.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.all_cons, lookupRoots, List.all_cons]
    simp only [Array.getElem_toList]
    rw [allLtNatLoop_eq lookups[i].args pref lookups[i].args.size 0 (Nat.zero_add _), List.drop_zero]
    cases (decide (lookups[i].multiplicity < pref) && lookups[i].args.toList.all (· < pref)) with
    | false => rfl
    | true => simpa using lookupsInPrefixLoop_eq lookups pref rem (i + 1) (by omega)

private theorem contextsPrefixLoop_eq (nodes : Array (Node Goldilocks)) :
    ∀ (rem id : Nat),
      (Id.run (forIn (m := Id) (List.range' id rem 1) (none, PUnit.unit) fun (k : Nat) _ =>
        match nodes[k]? with
        | some (.pub _) | some .isFirstRow | some .isLastRow | some .isTransition =>
          pure (ForInStep.done (some false, PUnit.unit))
        | some (.var col) =>
          if col.source == .stage2 then pure (ForInStep.done (some false, PUnit.unit))
          else pure (ForInStep.yield (none, PUnit.unit))
        | _ => pure (ForInStep.yield (none, PUnit.unit)))).1 =
      if contextsPrefixLoop (nodes.map ofNode) id rem then none else some false
  | 0, _ => rfl
  | rem + 1, id => by
    rw [List.range'_succ]
    unfold contextsPrefixLoop
    simp only [List.forIn_cons, Id.run_bind]
    by_cases hid : id < nodes.size
    · have hidM : id < (nodes.map ofNode).size := by simpa using hid
      simp only [hidM, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hid]
      cases hnd : nodes[id] with
      | pub _ | isFirstRow | isLastRow | isTransition => rfl
      | const _ | add _ _ | sub _ _ | mul _ _ | neg _ =>
        exact contextsPrefixLoop_eq nodes rem (id + 1)
      | var col =>
        cases hsrc : col.source == .stage2
        · simp only [ofNode, bne, hsrc, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact contextsPrefixLoop_eq nodes rem (id + 1)
        · simp [ofNode, bne, hsrc]
    · have hidM : ¬ (id < (nodes.map ofNode).size) := by simpa using hid
      simp only [hidM, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hid)]
      exact contextsPrefixLoop_eq nodes rem (id + 1)

private theorem markZerosLoop_eq (zeros : Array Nat) :
    ∀ (rem i : Nat) (reached : Array Bool), i + rem = zeros.size →
      markZerosLoop zeros i rem reached =
        Id.run (forIn (m := Id) (zeros.toList.drop i) reached fun (z : Nat) r =>
          pure (ForInStep.yield (r.set! z true)))
  | 0, i, reached, h => by
    have hge : zeros.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [markZerosLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, reached, h => by
    unfold markZerosLoop
    have hi : i < zeros.size := by omega
    have hiL : i < zeros.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL]
    simp only [Array.getElem_toList, List.forIn_cons, Id.run_bind, Id.run_pure]
    exact markZerosLoop_eq zeros rem (i + 1) (reached.setIfInBounds zeros[i] true) (by omega)

private theorem contextsBackLoop_eq (nodes : Array (Node Goldilocks)) :
    ∀ (rem i : Nat) (reached : Array Bool),
      (Id.run (forIn (m := Id) (List.range' i rem 1) (none, reached) fun (k : Nat) st =>
        let id := nodes.size - 1 - k
        if st.2.getD id false then
          match nodes[id]? with
          | some (.var col) =>
            if col.source == .stage2 then pure (ForInStep.done (some false, st.2))
            else pure (ForInStep.yield (none, st.2))
          | some (.add a b) | some (.sub a b) | some (.mul a b) =>
            pure (ForInStep.yield (none, (st.2.set! a true).set! b true))
          | some (.neg a) => pure (ForInStep.yield (none, st.2.set! a true))
          | _ => pure (ForInStep.yield (none, st.2))
        else pure (ForInStep.yield (none, st.2)))).1 =
      if contextsBackLoop (nodes.map ofNode) i rem reached then none else some false
  | 0, _, _ => rfl
  | rem + 1, i, reached => by
    rw [List.range'_succ]
    unfold contextsBackLoop
    simp only [Array.size_map, List.forIn_cons, Id.run_bind]
    by_cases hreach : reached.getD (nodes.size - 1 - i) false = true
    · simp only [hreach, ↓reduceIte]
      by_cases hid : nodes.size - 1 - i < nodes.size
      · simp only [hid, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hid]
        cases hnd : nodes[nodes.size - 1 - i] with
        | var col =>
          cases hsrc : col.source == .stage2
          · simp only [ofNode, hsrc, Bool.false_eq_true, ↓reduceIte, Id.run_pure]
            exact contextsBackLoop_eq nodes rem (i + 1) reached
          · simp [ofNode, hsrc]
        | add a b | sub a b | mul a b =>
          simp only [ofNode, Id.run_pure]
          exact contextsBackLoop_eq nodes rem (i + 1) ((reached.setIfInBounds a true).setIfInBounds b true)
        | neg a =>
          simp only [ofNode, Id.run_pure]
          exact contextsBackLoop_eq nodes rem (i + 1) (reached.setIfInBounds a true)
        | const _ | pub _ | isFirstRow | isLastRow | isTransition =>
          simp only [ofNode, Id.run_pure]
          exact contextsBackLoop_eq nodes rem (i + 1) reached
      · simp only [hid, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hid), Id.run_pure]
        exact contextsBackLoop_eq nodes rem (i + 1) reached
    · simp only [hreach]
      exact contextsBackLoop_eq nodes rem (i + 1) reached

private theorem contextsOk32_eq (c : KeyCircuit) :
    contextsOk32 (ofKeyCircuit c) = c.contextsOk := by
  unfold contextsOk32 KeyCircuit.contextsOk
  simp only [ofKeyCircuit, ofGraph, Array.size_map, replicateBool_eq]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Id.run_bind]
  have hzero :
      Id.run (forIn (m := Id) c.graph.zeros (Array.replicate c.graph.nodes.size false)
        fun z r => pure (ForInStep.yield (r.set! z true))) =
      markZerosLoop c.graph.zeros 0 c.graph.zeros.size (Array.replicate c.graph.nodes.size false) := by
    rw [markZerosLoop_eq c.graph.zeros c.graph.zeros.size 0 _ (Nat.zero_add _), List.drop_zero,
      Array.forIn_toList]
  have hpf1 : ∀ (f : Nat → Option Bool × PUnit → Id (ForInStep (Option Bool × PUnit))),
      (∀ id s, f id s =
        match c.graph.nodes[id]? with
        | some (.pub _) | some .isFirstRow | some .isLastRow | some .isTransition =>
          pure (ForInStep.done (some false, PUnit.unit))
        | some (.var col) =>
          if col.source == .stage2 then pure (ForInStep.done (some false, PUnit.unit))
          else pure (ForInStep.yield (none, PUnit.unit))
        | _ => pure (ForInStep.yield (none, PUnit.unit))) →
      (Id.run (forIn (m := Id) (List.range' 0 c.lookupPrefixLen 1) (none, ()) f)).1 =
        if contextsPrefixLoop (c.graph.nodes.map ofNode) 0 c.lookupPrefixLen then none else some false := by
    intro f hf
    have heqf : f = fun k _ =>
        match c.graph.nodes[k]? with
        | some (.pub _) | some .isFirstRow | some .isLastRow | some .isTransition =>
          pure (ForInStep.done (some false, PUnit.unit))
        | some (.var col) =>
          if col.source == .stage2 then pure (ForInStep.done (some false, PUnit.unit))
          else pure (ForInStep.yield (none, PUnit.unit))
        | _ => pure (ForInStep.yield (none, PUnit.unit)) := funext fun k => funext fun s => hf k s
    rw [heqf]
    exact contextsPrefixLoop_eq c.graph.nodes c.lookupPrefixLen 0
  rw [hpf1 _ (fun id _ => by cases c.graph.nodes[id]? with | none => rfl | some nd => cases nd <;> rfl)]
  cases contextsPrefixLoop (c.graph.nodes.map ofNode) 0 c.lookupPrefixLen with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Id.run_bind]
    rw [hzero]
    have hpf2 : ∀ (f : Nat → Option Bool × Array Bool → Id (ForInStep (Option Bool × Array Bool))),
        (∀ k st, f k st =
          let id := c.graph.nodes.size - 1 - k
          if st.2.getD id false then
            match c.graph.nodes[id]? with
            | some (.var col) =>
              if col.source == .stage2 then pure (ForInStep.done (some false, st.2))
              else pure (ForInStep.yield (none, st.2))
            | some (.add a b) | some (.sub a b) | some (.mul a b) =>
              pure (ForInStep.yield (none, (st.2.set! a true).set! b true))
            | some (.neg a) => pure (ForInStep.yield (none, st.2.set! a true))
            | _ => pure (ForInStep.yield (none, st.2))
          else pure (ForInStep.yield (none, st.2))) →
        (Id.run (forIn (m := Id) (List.range' 0 c.graph.nodes.size 1)
          (none, markZerosLoop c.graph.zeros 0 c.graph.zeros.size (Array.replicate c.graph.nodes.size false)) f)).1 =
          if contextsBackLoop (c.graph.nodes.map ofNode) 0 c.graph.nodes.size
              (markZerosLoop c.graph.zeros 0 c.graph.zeros.size (Array.replicate c.graph.nodes.size false))
          then none else some false := by
      intro f hf
      have heqf : f = fun k st =>
          let id := c.graph.nodes.size - 1 - k
          if st.2.getD id false then
            match c.graph.nodes[id]? with
            | some (.var col) =>
              if col.source == .stage2 then pure (ForInStep.done (some false, st.2))
              else pure (ForInStep.yield (none, st.2))
            | some (.add a b) | some (.sub a b) | some (.mul a b) =>
              pure (ForInStep.yield (none, (st.2.set! a true).set! b true))
            | some (.neg a) => pure (ForInStep.yield (none, st.2.set! a true))
            | _ => pure (ForInStep.yield (none, st.2))
          else pure (ForInStep.yield (none, st.2)) := funext fun k => funext fun st => hf k st
      rw [heqf]
      exact contextsBackLoop_eq c.graph.nodes c.graph.nodes.size 0 _
    rw [hpf2 _ (fun i st => by
      dsimp only
      by_cases hr : st.2.getD (c.graph.nodes.size - 1 - i) false = true
      · simp only [hr, ↓reduceIte]
        cases c.graph.nodes[c.graph.nodes.size - 1 - i]? with
        | none => rfl | some nd => cases nd <;> rfl
      · simp only [hr, Bool.false_eq_true, ↓reduceIte])]
    cases contextsBackLoop (c.graph.nodes.map ofNode) 0 c.graph.nodes.size _ <;> rfl

private theorem maxDegOfIndices_eq (degrees indices : Array Nat) :
    ∀ (rem i acc : Nat), i + rem = indices.size →
      maxDegOfIndices degrees indices i rem acc =
        (indices.toList.drop i).foldl (fun a n => max a (degrees.getD n 0)) acc
  | 0, i, acc, h => by
    have hge : indices.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [maxDegOfIndices, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold maxDegOfIndices
    have hi : i < indices.size := by omega
    have hiL : i < indices.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.foldl_cons]
    exact maxDegOfIndices_eq degrees indices rem (i + 1) _ (by omega)

private theorem lookupGroupArgDegs_eq (lookups : Array Lookup) (degrees : Array Nat) :
    ∀ (rem j sum : Nat) (argDegs : Array Nat),
      lookupGroupArgDegs lookups degrees j rem sum argDegs =
        let r := Id.run (forIn (m := Id) (List.range' j rem 1) (argDegs, sum) fun (idx : Nat) st =>
          let l := lookups.getD idx default
          let md := l.args.foldl (fun acc n => max acc (degrees.getD n 0)) 0
          pure (ForInStep.yield (st.1.push md, st.2 + md)))
        (r.2, r.1)
  | 0, _, _, _ => rfl
  | rem + 1, j, sum, argDegs => by
    rw [List.range'_succ]
    unfold lookupGroupArgDegs
    simp only [List.forIn_cons, Id.run_bind, Id.run_pure]
    have hmd : maxDegOfIndices degrees (lookups.getD j default).args 0 (lookups.getD j default).args.size 0 =
        (lookups.getD j default).args.foldl (fun acc n => max acc (degrees.getD n 0)) 0 := by
      rw [maxDegOfIndices_eq _ _ _ 0 0 (Nat.zero_add _), List.drop_zero, Array.foldl_toList]
    rw [hmd]
    exact lookupGroupArgDegs_eq lookups degrees rem (j + 1) _ _

private theorem lookupGroupMultMax_eq (lookups : Array Lookup) (degrees argDegs : Array Nat)
    (start sum : Nat) :
    ∀ (rem off res : Nat),
      lookupGroupMultMax lookups degrees argDegs start sum off rem res =
        Id.run (forIn (m := Id) (List.range' off rem 1) res fun (o : Nat) r =>
          let l := lookups.getD (start + o) default
          pure (ForInStep.yield (max r (degrees.getD l.multiplicity 0 + (sum - argDegs.getD o 0)))))
  | 0, _, _ => rfl
  | rem + 1, off, res => by
    rw [List.range'_succ]
    unfold lookupGroupMultMax
    simp only [List.forIn_cons, Id.run_bind, Id.run_pure]
    exact lookupGroupMultMax_eq lookups degrees argDegs start sum rem (off + 1) _

private theorem lookupDegreeLoop_eq (lookups : Array Lookup) (degrees : Array Nat) (k : Nat) :
    ∀ (rem g res : Nat),
      lookupDegreeLoop lookups degrees k g rem res =
        Id.run (forIn (m := Id) (List.range' g rem 1) res fun (gr : Nat) r => do
          let start := gr * k
          let stop := min (start + k) lookups.size
          let (argDegs, sum) := Id.run (forIn (m := Id) (List.range' start (stop - start) 1) (#[], 0) fun (j : Nat) st =>
            let l := lookups.getD j default
            let md := l.args.foldl (fun acc n => max acc (degrees.getD n 0)) 0
            pure (ForInStep.yield (st.1.push md, st.2 + md)))
          let r1 := max r (sum + 1)
          let r2 := Id.run (forIn (m := Id) (List.range' 0 (stop - start) 1) r1 fun (o : Nat) acc =>
            let l := lookups.getD (start + o) default
            pure (ForInStep.yield (max acc (degrees.getD l.multiplicity 0 + (sum - argDegs.getD o 0)))))
          pure (ForInStep.yield r2))
  | 0, _, _ => rfl
  | rem + 1, g, res => by
    rw [List.range'_succ]
    unfold lookupDegreeLoop
    simp only [List.forIn_cons, Id.run_bind, Id.run_pure]
    have hemp : Array.emptyWithCapacity (min (g * k + k) lookups.size - g * k) = (#[] : Array Nat) := by
      apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
    rw [hemp, lookupGroupArgDegs_eq, lookupGroupMultMax_eq]
    exact lookupDegreeLoop_eq lookups degrees k rem (g + 1) _

private theorem lookupDegree32_eq (c : KeyCircuit) (degrees : Array Nat) :
    lookupDegree32 (ofKeyCircuit c) degrees = c.lookupDegree degrees := by
  unfold lookupDegree32 KeyCircuit.lookupDegree
  simp only [ofKeyCircuit, ofGraph, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [lookupDegreeLoop_eq]
  rfl

private theorem min_max_nat (c a b : Nat) : max (min c a) (min c b) = min c (max a b) := by
  omega

private theorem min_add_min_nat (c a b : Nat) : min c (min c a + min c b) = min c (a + b) := by
  omega

private theorem array_getD_lt {α : Type} (a : Array α) {i : Nat} (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  unfold Array.getD; simp only [h, ↓reduceDIte]; rfl

private theorem array_getD_ge {α : Type} (a : Array α) {i : Nat} (d : α) (h : ¬ (i < a.size)) :
    a.getD i d = d := by
  unfold Array.getD; simp only [h, ↓reduceDIte]

private theorem sweepDegCappedLoop_eq (cap dcol dsel : Nat) (nodes : Array (Node Goldilocks)) :
    ∀ (rem i : Nat) (bufC buf : Array Nat), i + rem = nodes.size →
      bufC.size = buf.size →
      (∀ j, bufC.getD j 0 = min cap (buf.getD j 0)) →
      let outC := sweepDegCappedLoop cap dcol dsel (nodes.map ofNode) i rem bufC
      let out := (nodes.toList.drop i).foldl (fun b nd => b.push (Admissible.nodeDeg dcol dsel b nd)) buf
      outC.size = out.size ∧ ∀ j, outC.getD j 0 = min cap (out.getD j 0)
  | 0, i, bufC, buf, h, hsz, hinv => by
    have hge : nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp only [sweepDegCappedLoop, List.drop_eq_nil_of_le hge, List.foldl_nil]
    exact ⟨hsz, hinv⟩
  | rem + 1, i, bufC, buf, h, hsz, hinv => by
    unfold sweepDegCappedLoop
    have hi : i < nodes.size := by omega
    have hiM : i < (nodes.map ofNode).size := by simpa using hi
    have hiL : i < nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    have hd :
        (match ofNode nodes[i] with
          | .const _ | .pub _ => 0
          | .var _ => min cap dcol
          | .isFirstRow | .isLastRow => min cap dsel
          | .isTransition => min cap 1
          | .add a b | .sub a b => max (bufC.getD a 0) (bufC.getD b 0)
          | .mul a b => min cap (bufC.getD a 0 + bufC.getD b 0)
          | .neg a => bufC.getD a 0) =
        min cap (Admissible.nodeDeg dcol dsel buf nodes[i]) := by
      cases nodes[i] with
      | const _ | pub _ => simp [ofNode, Admissible.nodeDeg]
      | var _ | isFirstRow | isLastRow | isTransition => rfl
      | add a b | sub a b =>
        simp only [ofNode, Admissible.nodeDeg, hinv a, hinv b]; exact min_max_nat cap _ _
      | mul a b =>
        simp only [ofNode, Admissible.nodeDeg, hinv a, hinv b]; exact min_add_min_nat cap _ _
      | neg a =>
        simp only [ofNode, Admissible.nodeDeg, hinv a]
    rw [hd]
    apply sweepDegCappedLoop_eq cap dcol dsel nodes rem (i + 1) _ _ (by omega)
    · simp [hsz]
    · intro j
      by_cases hj : j < buf.size
      · have hjC : j < bufC.size := by omega
        have hj1 : j < (buf.push (Admissible.nodeDeg dcol dsel buf nodes[i])).size := by simp; omega
        have hjC1 : j < (bufC.push (min cap (Admissible.nodeDeg dcol dsel buf nodes[i]))).size := by simp; omega
        rw [array_getD_lt _ _ hjC1, array_getD_lt _ _ hj1, Array.getElem_push_lt hjC, Array.getElem_push_lt hj]
        have h1 := hinv j
        rw [array_getD_lt _ _ hjC, array_getD_lt _ _ hj] at h1
        exact h1
      · by_cases heq : j = buf.size
        · subst heq
          have h1 : buf.size < (buf.push (Admissible.nodeDeg dcol dsel buf nodes[i])).size := by simp
          have h2 : buf.size < (bufC.push (min cap (Admissible.nodeDeg dcol dsel buf nodes[i]))).size := by simp [hsz]
          rw [array_getD_lt _ _ h2, array_getD_lt _ _ h1, Array.getElem_push_eq]
          have h3 : (bufC.push (min cap (Admissible.nodeDeg dcol dsel buf nodes[i])))[buf.size]'h2 =
              min cap (Admissible.nodeDeg dcol dsel buf nodes[i]) := by
            simp [← hsz]
          rw [h3]
        · have h1 : ¬ (j < (buf.push (Admissible.nodeDeg dcol dsel buf nodes[i])).size) := by simp; omega
          have h2 : ¬ (j < (bufC.push (min cap (Admissible.nodeDeg dcol dsel buf nodes[i]))).size) := by simp [hsz]; omega
          rw [array_getD_ge _ _ h2, array_getD_ge _ _ h1]
          simp

private theorem zerosUnderCap_eq (degsC degs zeros : Array Nat) (cap : Nat)
    (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) :
    ∀ (rem i : Nat), i + rem = zeros.size →
      zerosUnderCap degsC zeros cap i rem =
        (zeros.toList.drop i).all (fun z => decide (degs.getD z 0 < cap))
  | 0, i, h => by
    have hge : zeros.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [zerosUnderCap, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold zerosUnderCap
    have hi : i < zeros.size := by omega
    have hiL : i < zeros.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte, hinv]
    rw [List.drop_eq_getElem_cons hiL, List.all_cons]
    simp only [Array.getElem_toList]
    have hiff : (min cap (degs.getD zeros[i] 0) < cap) ↔ (degs.getD zeros[i] 0 < cap) := by omega
    by_cases hlt : degs.getD zeros[i] 0 < cap
    · have hlt' : min cap (degs.getD zeros[i] 0) < cap := hiff.mpr hlt
      simp only [hlt, hlt', decide_true, Bool.true_and, ↓reduceIte]
      exact zerosUnderCap_eq degsC degs zeros cap hinv rem (i + 1) (by omega)
    · have hlt' : ¬ (min cap (degs.getD zeros[i] 0) < cap) := fun hx => hlt (hiff.mp hx)
      simp only [hlt, hlt', decide_false, Bool.false_and, ↓reduceIte]

private theorem maxDegOfIndices_minCap (degsC degs indices : Array Nat) (cap : Nat)
    (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) :
    ∀ (rem i acc : Nat), i + rem = indices.size →
      maxDegOfIndices degsC indices i rem (min cap acc) =
        min cap (maxDegOfIndices degs indices i rem acc)
  | 0, _, _, _ => rfl
  | rem + 1, i, acc, h => by
    unfold maxDegOfIndices
    have hi : i < indices.size := by omega
    simp only [hi, ↓reduceDIte, hinv]
    rw [min_max_nat]
    exact maxDegOfIndices_minCap degsC degs indices cap hinv rem (i + 1) _ (by omega)

private theorem lookupGroupSumCapped_eq (degsC degs : Array Nat) (lookups : Array Lookup) (cap : Nat)
    (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) :
    ∀ (rem j acc : Nat),
      lookupGroupSumCapped degsC lookups cap j rem (min cap acc) =
        min cap (acc + ((List.range' j rem 1).map fun idx =>
          Model.lookupArgDeg degs (lookups.getD idx default)).sum)
  | 0, _, acc => by simp [lookupGroupSumCapped]
  | rem + 1, j, acc => by
    unfold lookupGroupSumCapped
    dsimp only
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    have hmd : maxDegOfIndices degsC (lookups.getD j default).args 0 (lookups.getD j default).args.size 0 =
        min cap (Model.lookupArgDeg degs (lookups.getD j default)) := by
      have hm := maxDegOfIndices_minCap degsC degs (lookups.getD j default).args cap hinv
        (lookups.getD j default).args.size 0 0 (Nat.zero_add _)
      simp only [Nat.min_zero] at hm
      rw [hm]
      congr 1
      rw [maxDegOfIndices_eq degs _ _ 0 0 (Nat.zero_add _), List.drop_zero,
        Model.lookupArgDeg, Array.foldl_toList]
    rw [hmd, min_add_min_nat, lookupGroupSumCapped_eq degsC degs lookups cap hinv rem (j + 1)]
    congr 1; omega

private theorem lookupGroupMultUnderCap_eq (degsC degs : Array Nat) (lookups : Array Lookup)
    (s cap : Nat) (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) (hs : s < cap) :
    ∀ (rem j : Nat),
      (∀ idx, j ≤ idx → idx < j + rem → Model.lookupArgDeg degs (lookups.getD idx default) ≤ s) →
      lookupGroupMultUnderCap degsC lookups s cap j rem =
        (List.range' j rem 1).all fun idx =>
          decide (degs.getD (lookups.getD idx default).multiplicity 0 +
            (s - Model.lookupArgDeg degs (lookups.getD idx default)) < cap)
  | 0, _, _ => rfl
  | rem + 1, j, hle => by
    unfold lookupGroupMultUnderCap
    dsimp only
    rw [List.range'_succ, List.all_cons]
    have hj : Model.lookupArgDeg degs (lookups.getD j default) ≤ s := hle j (Nat.le_refl _) (by omega)
    have hmd : maxDegOfIndices degsC (lookups.getD j default).args 0 (lookups.getD j default).args.size 0 =
        Model.lookupArgDeg degs (lookups.getD j default) := by
      have hm := maxDegOfIndices_minCap degsC degs (lookups.getD j default).args cap hinv
        (lookups.getD j default).args.size 0 0 (Nat.zero_add _)
      simp only [Nat.min_zero] at hm
      rw [hm, maxDegOfIndices_eq degs _ _ 0 0 (Nat.zero_add _), List.drop_zero]
      have hf : ((lookups.getD j default).args.toList).foldl (fun a n => max a (degs.getD n 0)) 0 =
          Model.lookupArgDeg degs (lookups.getD j default) := by
        unfold Model.lookupArgDeg; rw [Array.foldl_toList]
      rw [hf]; omega
    rw [hmd, hinv]
    have hiff : (min cap (degs.getD (lookups.getD j default).multiplicity 0) +
        (s - Model.lookupArgDeg degs (lookups.getD j default)) < cap) ↔
        (degs.getD (lookups.getD j default).multiplicity 0 +
          (s - Model.lookupArgDeg degs (lookups.getD j default)) < cap) := by omega
    by_cases hok : degs.getD (lookups.getD j default).multiplicity 0 +
        (s - Model.lookupArgDeg degs (lookups.getD j default)) < cap
    · have hok' := hiff.mpr hok
      simp only [hok, hok', decide_true, Bool.true_and, ↓reduceIte]
      exact lookupGroupMultUnderCap_eq degsC degs lookups s cap hinv hs rem (j + 1)
        (fun idx h1 h2 => hle idx (by omega) (by omega))
    · have hok' : ¬ (min cap (degs.getD (lookups.getD j default).multiplicity 0) +
        (s - Model.lookupArgDeg degs (lookups.getD j default)) < cap) := fun hx => hok (hiff.mp hx)
      simp only [hok, hok', decide_false, Bool.false_and, ↓reduceIte]

private theorem extract_getD_eq {α : Type} [Inhabited α] (a : Array α) (start stop off : Nat)
    (hoff : off < min stop a.size - start) :
    (a.extract start stop).getD off default = a.getD (start + off) default := by
  have hsz : (a.extract start stop).size = min stop a.size - start := by simp [Array.size_extract]
  have h1 : off < (a.extract start stop).size := by omega
  have h2 : start + off < a.size := by omega
  rw [array_getD_lt _ _ h1, array_getD_lt _ _ h2, Array.getElem_extract]

private theorem list_range_map_shift {α : Type} (f : Nat → α) :
    ∀ n start, (List.range n).map (fun o => f (start + o)) = (List.range' start n 1).map f
  | 0, _ => rfl
  | n + 1, start => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.range'_succ, List.map_cons, Nat.add_zero]
    congr 1
    have hcomp : ((fun o => f (start + o)) ∘ Nat.succ) = fun o => f ((start + 1) + o) := by
      funext o; show f (start + (o + 1)) = f ((start + 1) + o); congr 1; omega
    rw [hcomp]
    exact list_range_map_shift f n (start + 1)

private theorem list_sum_ge_elem (f : Nat → Nat) :
    ∀ (rem start idx : Nat), start ≤ idx → idx < start + rem →
      f idx ≤ ((List.range' start rem 1).map f).sum
  | 0, _, _, h1, h2 => by omega
  | rem + 1, start, idx, h1, h2 => by
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    by_cases heq : idx = start
    · subst heq; omega
    · have ih := list_sum_ge_elem f rem (start + 1) idx (by omega) (by omega)
      omega

private theorem lookupGroupsFitLoop_eq (degsC degs : Array Nat) (lookups : Array Lookup)
    (n cap size : Nat) (hinv : ∀ j, degsC.getD j 0 = min cap (degs.getD j 0)) :
    ∀ (rem j : Nat),
      lookupGroupsFitLoop degsC lookups n cap size j rem =
        (List.range' j rem 1).all fun g =>
          Model.lookupGroupFits degs n cap (lookups.extract (g * size) ((g + 1) * size))
  | 0, _ => rfl
  | rem + 1, j => by
    unfold lookupGroupsFitLoop
    dsimp only
    rw [List.range'_succ, List.all_cons]
    have hstop : (j + 1) * size = j * size + size := by rw [Nat.succ_mul]
    have hgsz : (lookups.extract (j * size) ((j + 1) * size)).size =
        min (j * size + size) lookups.size - j * size := by
      simp [Array.size_extract, hstop]
    let start := j * size
    let cnt := min (start + size) lookups.size - start
    have hmap :
        ((List.range (lookups.extract start ((j + 1) * size)).size).map fun o =>
          Model.lookupArgDeg degs ((lookups.extract start ((j + 1) * size)).getD o default)) =
        ((List.range' start cnt 1).map fun idx => Model.lookupArgDeg degs (lookups.getD idx default)) := by
      rw [hgsz, ← list_range_map_shift]
      apply List.map_congr_left
      intro o ho
      rw [List.mem_range] at ho
      rw [extract_getD_eq lookups start ((j + 1) * size) o (by rw [hstop]; exact ho)]
    have hsC : lookupGroupSumCapped degsC lookups cap start cnt 0 =
        min cap ((List.range' start cnt 1).map fun idx =>
          Model.lookupArgDeg degs (lookups.getD idx default)).sum := by
      have hm := lookupGroupSumCapped_eq degsC degs lookups cap hinv cnt start 0
      simp only [Nat.min_zero, Nat.zero_add] at hm
      exact hm
    let sRaw := ((List.range' start cnt 1).map fun idx =>
      Model.lookupArgDeg degs (lookups.getD idx default)).sum
    have hgroupEq :
        (decide (min cap sRaw + (n - 1) < cap) &&
          lookupGroupMultUnderCap degsC lookups (min cap sRaw) cap start cnt) =
        Model.lookupGroupFits degs n cap (lookups.extract start ((j + 1) * size)) := by
      unfold Model.lookupGroupFits
      dsimp only
      rw [hmap]
      by_cases hlt : sRaw + (n - 1) < cap
      · have hsLt : sRaw < cap := by omega
        have hmin : min cap sRaw = sRaw := by omega
        rw [hmin]
        have hltD : ((List.range' start cnt 1).map fun idx =>
            Model.lookupArgDeg degs (lookups.getD idx default)).sum + (n - 1) < cap := hlt
        simp only [hlt, hltD, decide_true, Bool.true_and]
        rw [lookupGroupMultUnderCap_eq degsC degs lookups sRaw cap hinv hsLt cnt start
          (fun idx h1 h2 => list_sum_ge_elem (fun k => Model.lookupArgDeg degs (lookups.getD k default)) cnt start idx h1 h2)]
        rw [hgsz]
        have hmap2 :
            ((List.range cnt).map fun o =>
              decide (degs.getD ((lookups.extract start ((j + 1) * size)).getD o default).multiplicity 0 +
                (sRaw - Model.lookupArgDeg degs ((lookups.extract start ((j + 1) * size)).getD o default)) < cap)) =
            ((List.range' start cnt 1).map fun idx =>
              decide (degs.getD (lookups.getD idx default).multiplicity 0 +
                (sRaw - Model.lookupArgDeg degs (lookups.getD idx default)) < cap)) := by
          rw [← list_range_map_shift]
          apply List.map_congr_left
          intro o ho
          rw [List.mem_range] at ho
          rw [extract_getD_eq lookups start ((j + 1) * size) o (by rw [hstop]; exact ho)]
        have hall_eq : ∀ {α : Type} (l1 l2 : List α) (f1 f2 : α → Bool),
            l1.map f1 = l2.map f2 → l1.all f1 = l2.all f2 := by
          intro α l1
          induction l1 with
          | nil =>
            intro l2 f1 f2 hm
            cases l2 with | nil => rfl | cons _ _ => simp at hm
          | cons x xs ih =>
            intro l2 f1 f2 hm
            cases l2 with
            | nil => simp at hm
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at hm
              simp only [List.all_cons, hm.1, ih ys f1 f2 hm.2]
        exact (hall_eq _ _ _ _ hmap2).symm
      · have hlt' : ¬ (min cap sRaw + (n - 1) < cap) := by omega
        have hltD : ¬ (((List.range' start cnt 1).map fun idx =>
            Model.lookupArgDeg degs (lookups.getD idx default)).sum + (n - 1) < cap) := hlt
        simp only [hlt', hltD, decide_false, Bool.false_and]
    dsimp only [sRaw] at hgroupEq
    change (if (decide (lookupGroupSumCapped degsC lookups cap start cnt 0 + (n - 1) < cap) &&
        lookupGroupMultUnderCap degsC lookups (lookupGroupSumCapped degsC lookups cap start cnt 0) cap start cnt) = true then _ else false) = _
    rw [hsC, hgroupEq]
    cases Model.lookupGroupFits degs n cap (lookups.extract start ((j + 1) * size)) with
    | false => rfl
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      exact lookupGroupsFitLoop_eq degsC degs lookups n cap size hinv rem (j + 1)

private theorem quotientFitsAt32_eq (g : Graph Goldilocks) (qd gs k : Nat) :
    quotientFitsAt32 (ofGraph g) qd gs k = g.quotientFitsAt qd gs k := by
  unfold quotientFitsAt32 Graph.quotientFitsAt lookupGroups
  dsimp only [ofGraph]
  let n := 2 ^ k
  let cap := (qd + 1) * n
  have hemp : Array.emptyWithCapacity g.nodes.size = (#[] : Array Nat) := by
    apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
  rw [Array.size_map, hemp]
  have ⟨_, hinv⟩ := sweepDegCappedLoop_eq cap (n - 1) (n - 1) g.nodes g.nodes.size 0 #[] #[]
    (Nat.zero_add _) rfl (fun j => by simp [Array.getD])
  have hsweep : (g.nodes.toList.drop 0).foldl (fun b nd => b.push (Admissible.nodeDeg (n - 1) (n - 1) b nd)) #[] =
      Admissible.sweepDeg (n - 1) (n - 1) g.nodes := by
    simp [Admissible.sweepDeg, Array.foldl_toList]
  rw [hsweep] at hinv
  rw [zerosUnderCap_eq _ _ g.zeros cap hinv g.zeros.size 0 (Nat.zero_add _), List.drop_zero,
    Array.all_toList]
  rw [lookupGroupsFitLoop_eq _ _ g.lookups n cap (max gs 1) hinv]
  have hrange : List.range' 0 (max ((g.lookups.size + (max gs 1 - 1)) / max gs 1) 1) 1 =
      List.range (max ((g.lookups.size + (max gs 1 - 1)) / max gs 1) 1) := by
    simp [List.range_eq_range']
  rw [hrange]

private theorem quotientFitsLoop32_eq (g : Graph Goldilocks) (qd gs : Nat) :
    ∀ (rem k : Nat),
      quotientFitsLoop32 (ofGraph g) qd gs k rem =
        (List.range' k rem 1).all fun j => g.quotientFitsAt qd gs j
  | 0, _ => rfl
  | rem + 1, k => by
    unfold quotientFitsLoop32
    rw [List.range'_succ, List.all_cons, quotientFitsAt32_eq]
    cases g.quotientFitsAt qd gs k with
    | false => rfl
    | true => simpa using quotientFitsLoop32_eq g qd gs rem (k + 1)

private theorem keyCircuit32_quotientDegree_eq (c : KeyCircuit) (hsmall : c.maxConstraintDegree < 2 ^ 16) :
    (ofKeyCircuit c).quotientDegree = c.quotientDegree := by
  unfold KeyCircuit32.quotientDegree KeyCircuit.quotientDegree
  dsimp only [ofKeyCircuit]
  exact nextPow2_eq (by omega)

private theorem validateCircuit32_eq (logBlowup : Nat) (c : KeyCircuit)
    (hsmall : c.maxConstraintDegree < 2 ^ 16) :
    validateCircuit32 logBlowup (ofKeyCircuit c) = c.validate logBlowup := by
  unfold validateCircuit32 KeyCircuit.validate
  have hqd := keyCircuit32_quotientDegree_eq c hsmall
  have hbody :
      (if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ 8) then none
       else if !(c.lookupPrefixLen ≤ (ofKeyCircuit c).graph.nodes.size) then none
       else match recomputeDegrees32 (ofKeyCircuit c).graph.nodes with
         | none => none
         | some degrees =>
           if !nodeBoundsLoop (ofKeyCircuit c) (ofKeyCircuit c).stage2Width 0 (ofKeyCircuit c).graph.nodes.size then none
           else if !allLtNatLoop c.graph.zeros (ofKeyCircuit c).graph.nodes.size 0 c.graph.zeros.size then none
           else if !lookupsInPrefixLoop c.graph.lookups c.lookupPrefixLen 0 c.graph.lookups.size then none
           else if !contextsOk32 (ofKeyCircuit c) then none
           else
             let userMax := maxDegOfIndices degrees c.graph.zeros 0 c.graph.zeros.size 0
             if max userMax (lookupDegree32 (ofKeyCircuit c) degrees) != c.maxConstraintDegree then none
             else if !decide ((ofKeyCircuit c).quotientDegree ≤ 2 ^ logBlowup) then none
             else if !quotientFitsLoop32 (ofKeyCircuit c).graph (ofKeyCircuit c).quotientDegree c.lookupGroupSize 0 33 then none
             else some userMax) =
      (if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ maxLookupGroup) then none
       else if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
       else do
         let degrees ← recomputeDegrees? c.graph.nodes
         if !c.nodeBoundsOk then none
         if !c.graph.zeros.all (· < c.graph.nodes.size) then none
         if !c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) then none
         if !c.contextsOk then none
         let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
         if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
         if !decide (c.quotientDegree ≤ 2 ^ logBlowup) then none
         if !c.graph.quotientFits c.quotientDegree c.lookupGroupSize twoAdicity then none
         some userMax) := by
    have hmlg : (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ 8)) =
        (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup)) := rfl
    rw [hmlg]
    cases (decide (1 ≤ c.lookupGroupSize) && decide (c.lookupGroupSize ≤ maxLookupGroup)) with
    | false => rfl
    | true =>
      have hsz : (ofKeyCircuit c).graph.nodes.size = c.graph.nodes.size := Array.size_map
      rw [hsz]
      cases decide (c.lookupPrefixLen ≤ c.graph.nodes.size) with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]
        have hrec : recomputeDegrees32 (ofKeyCircuit c).graph.nodes = recomputeDegrees? c.graph.nodes :=
          recomputeDegrees32_eq c.graph.nodes
        rw [hrec]
        cases recomputeDegrees? c.graph.nodes with
        | none => rfl
        | some degrees =>
          dsimp only
          have hnb : nodeBoundsLoop (ofKeyCircuit c) (ofKeyCircuit c).stage2Width 0 c.graph.nodes.size = c.nodeBoundsOk := by
            have h1 := nodeBoundsLoop_eq c c.graph.nodes.size 0 (Nat.zero_add _)
            rw [List.drop_zero, Array.all_toList] at h1
            rw [h1]; rfl
          rw [hnb]
          cases c.nodeBoundsOk with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [allLtNatLoop_eq c.graph.zeros c.graph.nodes.size c.graph.zeros.size 0 (Nat.zero_add _),
              List.drop_zero, Array.all_toList]
            cases c.graph.zeros.all (· < c.graph.nodes.size) with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [lookupsInPrefixLoop_eq c.graph.lookups c.lookupPrefixLen c.graph.lookups.size 0 (Nat.zero_add _),
                List.drop_zero, Array.all_toList]
              cases c.graph.lookups.all (fun l => (lookupRoots l).all (· < c.lookupPrefixLen)) with
              | false => rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [contextsOk32_eq]
                cases c.contextsOk with
                | false => rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [maxDegOfIndices_eq degrees c.graph.zeros c.graph.zeros.size 0 0 (Nat.zero_add _),
                    List.drop_zero, ← Array.foldl_toList]
                  rw [lookupDegree32_eq]
                  cases (max (c.graph.zeros.toList.foldl (fun a n => max a (degrees.getD n 0)) 0)
                      (c.lookupDegree degrees) != c.maxConstraintDegree) with
                  | true => rfl
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hqd]
                    cases decide (c.quotientDegree ≤ 2 ^ logBlowup) with
                    | false => rfl
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      change (if !quotientFitsLoop32 (ofGraph c.graph) c.quotientDegree c.lookupGroupSize 0 33 then none else _) = _
                      rw [quotientFitsLoop32_eq]
                      have hr : List.range' 0 33 1 = List.range (twoAdicity + 1) := by
                        simp [twoAdicity, List.range_eq_range']
                      rw [hr]; rfl
  dsimp only [ofKeyCircuit]
  cases hh0 : c.preprocessedHeight == 0 with
  | true =>
    cases hpw : c.preprocessedWidth == 0 with
    | true =>
      have hpw' : (c.preprocessedWidth != 0) = false := by simp [bne, hpw]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpw']
      exact hbody
    | false =>
      have hpw' : (c.preprocessedWidth != 0) = true := by simp [bne, hpw]
      simp [hpw']
  | false =>
    cases hpow : (c.preprocessedHeight &&& (c.preprocessedHeight - 1)) == 0 with
    | true =>
      have hpow' : ((c.preprocessedHeight &&& (c.preprocessedHeight - 1)) != 0) = false := by simp [bne, hpow]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpow']
      exact hbody
    | false =>
      have hpow' : ((c.preprocessedHeight &&& (c.preprocessedHeight - 1)) != 0) = true := by simp [bne, hpow]
      simp [hpow']

private theorem validateCircuitsLoop_eq (logBlowup : Nat) (circuits : Array KeyCircuit)
    (hsmall : ∀ c ∈ circuits.toList, c.maxConstraintDegree < 2 ^ 16) :
    ∀ (rem i : Nat) (acc : Array Nat), i + rem = circuits.size →
      validateCircuitsLoop logBlowup (circuits.map ofKeyCircuit) i rem acc =
        (circuits.toList.drop i).foldlM (init := acc) fun a c => do
          let um ← c.validate logBlowup
          some (a.push um)
  | 0, i, acc, h => by
    have hge : circuits.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [validateCircuitsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold validateCircuitsLoop
    have hi : i < circuits.size := by omega
    have hiM : i < (circuits.map ofKeyCircuit).size := by simpa using hi
    have hiL : i < circuits.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.foldlM_cons]
    simp only [Array.getElem_toList]
    have hmem : circuits[i] ∈ circuits.toList := Array.getElem_mem_toList hi
    rw [validateCircuit32_eq logBlowup circuits[i] (hsmall _ hmem)]
    cases circuits[i].validate logBlowup with
    | none => rfl
    | some um =>
      dsimp only [bind, Option.bind]
      exact validateCircuitsLoop_eq logBlowup circuits hsmall rem (i + 1) (acc.push um) (by omega)

private theorem pushVkNode_toList (buf : ByteArray) (nd : Node Goldilocks) :
    (pushVkNode buf (ofNode nd)).data.toList =
      buf.data.toList ++
        match nd with
        | .const a => encU8 0 ++ encFelt a
        | .var col => encU8 1 ++ encU8 (sourceCode col.source) ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
        | .pub i => encU8 2 ++ encU32 i
        | .isFirstRow => encU8 3
        | .isLastRow => encU8 4
        | .isTransition => encU8 5
        | .add a b => encU8 6 ++ encU32 a ++ encU32 b
        | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
        | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
        | .neg a => encU8 9 ++ encU32 a := by
  cases nd with
  | const a =>
    dsimp only [pushVkNode, ofNode]
    have hfb : ∀ b, (F32.pushBytes b (ofG a)).data.toList = b.data.toList ++ encU64 a.val.toNat := by
      intro b
      unfold F32.pushBytes ofG
      have h1 : (a.val.toUInt32).toNat = a.val.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 a.val
      have h2 : ((a.val >>> 32).toUInt32).toNat = a.val.toNat / 2 ^ 32 := by
        have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
        have hv := a.val.toNat_lt
        rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega)]
      have hl : a.val.toUInt32 = UInt32.ofNat a.val.toNat := by
        apply UInt32.toNat_inj.mp; rw [h1, uint32_ofNat_toNat_eq]
      have hh : (a.val >>> 32).toUInt32 = UInt32.ofNat (a.val.toNat >>> 32) := by
        apply UInt32.toNat_inj.mp; rw [h2, uint32_ofNat_toNat_eq, Nat.shiftRight_eq_div_pow]
        have hv := a.val.toNat_lt; rw [Nat.mod_eq_of_lt (by omega)]
      dsimp only
      rw [hl, hh]
      exact pushU64Nat_toList b a.val.toNat
    rw [hfb, pushU8_toList, List.append_assoc]; rfl
  | var col =>
    rcases col with ⟨src, nxt, idx⟩
    cases src <;> cases nxt <;>
      simp [pushVkNode, ofNode, sourceCode, pushU8_toList, pushU32_toList, encU8, encLE, List.append_assoc]
  | pub _ | isFirstRow | isLastRow | isTransition | add _ _ | sub _ _ | mul _ _ | neg _ =>
    simp [pushVkNode, ofNode, pushU8_toList, pushU32_toList, encU8, encLE, List.append_assoc]

private theorem pushVkNodesLoop_toList (nodes : Array (Node Goldilocks)) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = nodes.size →
      (pushVkNodesLoop (nodes.map ofNode) i rem buf).data.toList =
        buf.data.toList ++ (nodes.toList.drop i).flatMap fun
          | .const a => encU8 0 ++ encFelt a
          | .var col => encU8 1 ++ encU8 (sourceCode col.source) ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
          | .pub i => encU8 2 ++ encU32 i
          | .isFirstRow => encU8 3
          | .isLastRow => encU8 4
          | .isTransition => encU8 5
          | .add a b => encU8 6 ++ encU32 a ++ encU32 b
          | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
          | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
          | .neg a => encU8 9 ++ encU32 a
  | 0, i, buf, h => by
    have hge : nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushVkNodesLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushVkNodesLoop
    have hi : i < nodes.size := by omega
    have hiM : i < (nodes.map ofNode).size := by simpa using hi
    have hiL : i < nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushVkNodesLoop_toList nodes rem (i + 1) _ (by omega), pushVkNode_toList, List.append_assoc]

private theorem pushU32ArrayLoop_toList (xs : Array Nat) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushU32ArrayLoop xs i rem buf).data.toList =
        buf.data.toList ++ (xs.toList.drop i).flatMap encU32
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushU32ArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushU32ArrayLoop
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushU32ArrayLoop_toList xs rem (i + 1) _ (by omega), pushU32_toList, List.append_assoc]

private theorem pushVkLookupsLoop_toList (lookups : Array Lookup) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = lookups.size →
      (pushVkLookupsLoop lookups i rem buf).data.toList =
        buf.data.toList ++ (lookups.toList.drop i).flatMap fun l =>
          encU32 l.multiplicity ++ encU64 l.args.size ++ encMany encU32 l.args
  | 0, i, buf, h => by
    have hge : lookups.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushVkLookupsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushVkLookupsLoop
    have hi : i < lookups.size := by omega
    have hiL : i < lookups.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushVkLookupsLoop_toList lookups rem (i + 1) _ (by omega),
      pushU32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
      pushU64Nat_toList, pushU32_toList]
    simp [encMany, List.append_assoc]

private theorem pushVkCircuitsLoop_toList (circuits : Array KeyCircuit) (userMax : Array Nat) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = circuits.size →
      (pushVkCircuitsLoop (circuits.map ofKeyCircuit) userMax i rem buf).data.toList =
        buf.data.toList ++ ((circuits.toList.drop i).zipIdx i).flatMap fun (c, idx) =>
          encU64 c.mainWidth ++ encU64 c.preprocessedWidth ++ encU64 c.preprocessedHeight
            ++ encU64 c.graph.lookups.size ++ encU64 c.stage2Width ++ encU64 numPublics
            ++ encU64 c.lookupGroupSize ++ encU64 c.constraintCount ++ encU64 c.maxConstraintDegree
            ++ encU64 c.lookupPrefixLen ++ encU32 (userMax.getD idx 0)
            ++ encU64 c.graph.nodes.size
            ++ (c.graph.nodes.toList.flatMap fun
              | .const a => encU8 0 ++ encFelt a
              | .var col => encU8 1 ++ encU8 (sourceCode col.source) ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
              | .pub p => encU8 2 ++ encU32 p
              | .isFirstRow => encU8 3
              | .isLastRow => encU8 4
              | .isTransition => encU8 5
              | .add a b => encU8 6 ++ encU32 a ++ encU32 b
              | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
              | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
              | .neg a => encU8 9 ++ encU32 a)
            ++ encU64 c.graph.zeros.size ++ encMany encU32 c.graph.zeros
            ++ encU64 c.graph.lookups.size
            ++ (c.graph.lookups.toList.flatMap fun l =>
              encU32 l.multiplicity ++ encU64 l.args.size ++ encMany encU32 l.args)
  | 0, i, buf, h => by
    have hge : circuits.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushVkCircuitsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushVkCircuitsLoop
    have hi : i < circuits.size := by omega
    have hiM : i < (circuits.map ofKeyCircuit).size := by simpa using hi
    have hiL : i < circuits.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.zipIdx_cons, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushVkCircuitsLoop_toList circuits userMax rem (i + 1) _ (by omega)]
    have hszN : (ofKeyCircuit circuits[i]).graph.nodes.size = circuits[i].graph.nodes.size := Array.size_map
    have hst2 : (ofKeyCircuit circuits[i]).stage2Width = circuits[i].stage2Width := rfl
    have hcc : (ofKeyCircuit circuits[i]).constraintCount = circuits[i].constraintCount := rfl
    rw [hszN, hst2, hcc]
    dsimp only [ofKeyCircuit, ofGraph]
    rw [pushVkLookupsLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
      pushU64Nat_toList,
      pushU32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
      pushU64Nat_toList,
      pushVkNodesLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero]
    simp only [pushU64Nat_toList, pushU32_toList, encMany, numPublics, List.append_assoc]

private theorem vkDigestOf32_eq (circuits : Array KeyCircuit) (userMax : Array Nat) :
    vkDigestOf32 (circuits.map ofKeyCircuit) userMax = vkDigestOf circuits userMax := by
  unfold vkDigestOf32 vkDigestOf
  rw [b3HashVk_eq]
  congr 1
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [Array.size_map]
  rw [pushVkCircuitsLoop_toList circuits userMax circuits.size 0 _ (Nat.zero_add _), List.drop_zero]
  simp only [vkDigestPreimage, pushU64Nat_toList, pushU8_toList, emptyWithCapacity_eq_empty,
    encU8, encLE, List.append_assoc]
  rfl

private theorem trailerLoop32_eq (k : Key) (hsmall : KeySmall k) :
    ∀ (rem ci ranked maxPrepLog : Nat), ci + rem = k.circuits.size →
      trailerLoop32 (ofKey k) ci rem ranked maxPrepLog =
        let res := Id.run (forIn (m := Id) (List.range' ci rem 1) ((none : Option Bool), ranked, maxPrepLog) fun (idx : Nat) st =>
          let c := k.circuits.getD idx default
          let hasPrep := c.preprocessedHeight != 0
          match k.preprocessedIndices.getD idx none with
          | none => if hasPrep then pure (ForInStep.done (some false, st.2.1, st.2.2)) else pure (ForInStep.yield (none, st.2.1, st.2.2))
          | some v =>
            if !hasPrep || v != st.2.1 then pure (ForInStep.done (some false, st.2.1, st.2.2))
            else pure (ForInStep.yield (none, st.2.1 + 1, max st.2.2 (Nat.log2 c.preprocessedHeight))))
        match res.1 with
        | some r => r
        | none =>
          match k.preprocessedCommit with
          | none => res.2.1 == 0
          | some cap =>
            if res.2.1 == 0 then false
            else
              let shift := min k.params.capHeight (res.2.2 + k.params.logBlowup)
              decide (shift < 16) && cap.size == 2 ^ shift
  | 0, _, _, _, _ => rfl
  | rem + 1, ci, ranked, maxPrepLog, h => by
    rw [List.range'_succ]
    unfold trailerLoop32
    simp only [List.forIn_cons, Id.run_bind]
    have hci : ci < k.circuits.size := by omega
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    have hget : (ofKey k).circuits.getD ci default = ofKeyCircuit (k.circuits.getD ci default) := by
      dsimp only [ofKey]
      rw [array_getD_lt _ _ hciM, array_getD_lt _ _ hci, Array.getElem_map]
    rw [hget]
    have hmem : k.circuits.getD ci default ∈ k.circuits.toList := by
      rw [array_getD_lt _ _ hci]
      exact Array.getElem_mem_toList hci
    have hph : (k.circuits.getD ci default).preprocessedHeight < 2 ^ 64 := by
      have := (hsmall _ hmem).2; omega
    dsimp only [ofKey, ofKeyCircuit]
    cases hpi : k.preprocessedIndices.getD ci none with
    | none =>
      dsimp only
      by_cases hhp : ((k.circuits.getD ci default).preprocessedHeight != 0) = true
      · simp only [hhp, ↓reduceIte]; rfl
      · simp only [hhp]
        exact trailerLoop32_eq k hsmall rem (ci + 1) ranked maxPrepLog (by omega)
    | some v =>
      dsimp only
      by_cases hbad : (!((k.circuits.getD ci default).preprocessedHeight != 0) || v != ranked) = true
      · simp only [hbad, ↓reduceIte]; rfl
      · simp only [hbad]
        rw [natLog2_eq hph]
        exact trailerLoop32_eq k hsmall rem (ci + 1) (ranked + 1) _ (by omega)

private theorem trailerOk32_eq (k : Key) (hsmall : KeySmall k) :
    trailerOk32 (ofKey k) = k.trailerOk := by
  unfold trailerOk32 Key.trailerOk
  have hszEq : (ofKey k).circuits.size = k.circuits.size := Array.size_map
  have hpiEq : (ofKey k).preprocessedIndices = k.preprocessedIndices := rfl
  rw [hszEq, hpiEq]
  cases hsz : k.preprocessedIndices.size != k.circuits.size with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Id.run_bind]
    have htr := trailerLoop32_eq k hsmall k.circuits.size 0 0 0 (Nat.zero_add _)
    rw [htr]
    have hforEq : ∀ (f : Nat → Option Bool × Nat × Nat → Id (ForInStep (Option Bool × Nat × Nat))),
        (∀ idx st, f idx st =
          let c := k.circuits.getD idx default
          let hasPrep := c.preprocessedHeight != 0
          match k.preprocessedIndices.getD idx none with
          | none => if hasPrep then pure (ForInStep.done (some false, st.2.1, st.2.2)) else pure (ForInStep.yield (none, st.2.1, st.2.2))
          | some v =>
            if !hasPrep || v != st.2.1 then pure (ForInStep.done (some false, st.2.1, st.2.2))
            else pure (ForInStep.yield (none, st.2.1 + 1, max st.2.2 (Nat.log2 c.preprocessedHeight)))) →
        Id.run (forIn (m := Id) (List.range' 0 k.circuits.size 1) ((none : Option Bool), 0, 0) f) =
        Id.run (forIn (m := Id) (List.range' 0 k.circuits.size 1) ((none : Option Bool), 0, 0) fun (idx : Nat) st =>
          let c := k.circuits.getD idx default
          let hasPrep := c.preprocessedHeight != 0
          match k.preprocessedIndices.getD idx none with
          | none => if hasPrep then pure (ForInStep.done (some false, st.2.1, st.2.2)) else pure (ForInStep.yield (none, st.2.1, st.2.2))
          | some v =>
            if !hasPrep || v != st.2.1 then pure (ForInStep.done (some false, st.2.1, st.2.2))
            else pure (ForInStep.yield (none, st.2.1 + 1, max st.2.2 (Nat.log2 c.preprocessedHeight)))) := by
      intro f hf; congr 2; funext idx st; exact hf idx st
    rw [hforEq _ (fun idx st => by cases k.preprocessedIndices.getD idx none <;> rfl)]
    dsimp only
    generalize Id.run (forIn (m := Id) (List.range' 0 k.circuits.size 1) ((none : Option Bool), 0, 0) _) = res
    cases res.1 with
    | some _ => rfl
    | none =>
      cases k.preprocessedCommit with
      | none => rfl
      | some cap =>
        cases res.2.1 == 0 <;> rfl

private theorem keyCheck32_eq (k : Key) (hsmall : KeySmall k) :
    keyCheck32 (ofKey k) = k.check := by
  unfold keyCheck32 Key.check KeyParams.ok
  have h2a : decide (k.params.logBlowup ≤ 32) = decide (k.params.logBlowup ≤ twoAdicity) := rfl
  have hcp : decide (k.params.commitPowBits ≤ 32) = decide (k.params.commitPowBits ≤ maxPowBits) := rfl
  have hqp : decide (k.params.queryPowBits ≤ 32) = decide (k.params.queryPowBits ≤ maxPowBits) := rfl
  have hmc : validateCircuitsLoop k.params.logBlowup (k.circuits.map ofKeyCircuit) 0 (k.circuits.map ofKeyCircuit).size
      (Array.emptyWithCapacity (k.circuits.map ofKeyCircuit).size) = k.circuits.mapM (KeyCircuit.validate k.params.logBlowup) := by
    rw [Array.size_map]
    have hemp : Array.emptyWithCapacity k.circuits.size = (#[] : Array Nat) := by
      apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
    rw [hemp, validateCircuitsLoop_eq k.params.logBlowup k.circuits (fun c hc => (hsmall c hc).1) k.circuits.size 0 #[] (Nat.zero_add _),
      List.drop_zero, Array.mapM_eq_foldlM, Array.foldlM_toList]
    congr 1; funext a c; cases c.validate k.params.logBlowup <;> rfl
  have htr := trailerOk32_eq k hsmall
  change (decide (1 ≤ k.params.logBlowup) && decide (k.params.logBlowup ≤ 32) &&
    decide (k.params.commitPowBits ≤ 32) && decide (k.params.queryPowBits ≤ 32) &&
    match validateCircuitsLoop k.params.logBlowup (k.circuits.map ofKeyCircuit) 0 (k.circuits.map ofKeyCircuit).size
      (Array.emptyWithCapacity (k.circuits.map ofKeyCircuit).size) with
    | none => false
    | some userMax => digestBeq k.vkDigest (vkDigestOf32 (k.circuits.map ofKeyCircuit) userMax) && trailerOk32 (ofKey k)) = _
  rw [h2a, hcp, hqp, hmc, htr]
  cases k.circuits.mapM (KeyCircuit.validate k.params.logBlowup) with
  | none => rfl
  | some userMax => dsimp only; rw [digestBeq_eq, vkDigestOf32_eq]

private theorem keyCircuitsToCircuits_eq (cs : Array KeyCircuit) :
    ∀ (rem i : Nat) (acc : Array (Circuit F32)), i + rem = cs.size →
      (keyCircuitsToCircuits (cs.map ofKeyCircuit) i rem acc).toList =
        acc.toList ++ (cs.toList.drop i).map (fun c => ofCircuit c.toCircuit)
  | 0, i, acc, h => by
    have hge : cs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [keyCircuitsToCircuits, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold keyCircuitsToCircuits
    have hi : i < cs.size := by omega
    have hiM : i < (cs.map ofKeyCircuit).size := by simpa using hi
    have hiL : i < cs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Array.getElem_toList]
    rw [keyCircuitsToCircuits_eq cs rem (i + 1) _ (by omega), Array.toList_push, List.append_assoc]
    rfl

private theorem keyToSystem32_eq (k : Key) :
    keyToSystem32 (ofKey k) = k.toSystem.map ofSystem := by
  unfold keyToSystem32 Key.toSystem Key.buildSystem unpinnedMaxLogLdeHeight
  dsimp only [ofKey]
  by_cases hsp : k.params.stage1Pinning = true
  · simp [hsp]
  · have hspF : k.params.stage1Pinning = false := Bool.eq_false_iff.mpr hsp
    simp only [hspF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    by_cases hch : (k.params.capHeight != 0) = true
    · simp [hch]
    · have hchF : (k.params.capHeight != 0) = false := Bool.eq_false_iff.mpr hch
      simp only [hchF, Bool.false_eq_true, ↓reduceIte]
      have hcirc : keyCircuitsToCircuits (k.circuits.map ofKeyCircuit) 0 (k.circuits.map ofKeyCircuit).size
          (Array.emptyWithCapacity (k.circuits.map ofKeyCircuit).size) =
          (k.circuits.map KeyCircuit.toCircuit).map ofCircuit := by
        apply Array.toList_inj.mp
        rw [Array.size_map, keyCircuitsToCircuits_eq k.circuits k.circuits.size 0 _ (Nat.zero_add _),
          List.drop_zero]
        simp [Array.emptyWithCapacity, Array.toList_map]
      cases k.preprocessedCommit with
      | none =>
        rw [hcirc]; rfl
      | some cap =>
        dsimp only
        cases hcap : cap.toList with
        | nil =>
          have hsz : cap.size = 0 := by
            have := congrArg List.length hcap; simpa using this
          simp [hsz]
        | cons d rest =>
          cases rest with
          | nil =>
            have hsz : cap.size = 1 := by
              have := congrArg List.length hcap; simpa using this
            have hd0 : cap.getD 0 default = d := by
              have h0 : 0 < cap.size := by omega
              have hget : cap[0] = d := by
                have := congrArg (fun l => l[0]?) hcap
                simpa [Array.getElem?_toList, Array.getElem?_eq_getElem h0] using this
              rw [array_getD_lt _ _ h0, hget]
            rw [hcirc]
            simp only [hsz, beq_self_eq_true, ↓reduceIte, hd0]
            rfl
          | cons _ _ =>
            have hsz : cap.size ≥ 2 := by
              have := congrArg List.length hcap; simp at this; omega
            have hne : (cap.size == 1) = false := beq_false_of_ne (by omega)
            simp [hne]

/-! ### 10.7 Compact Proof Decoder & Canonical Re-Encoder -/

private def ofMatF (m : Array (Array Goldilocks)) : MatF32 :=
  ⟨m.map (Array.map ofG)⟩

private def ofMatE (m : Array (Array GoldilocksExt3)) : MatE32 :=
  ⟨m.map (Array.map ofE)⟩

private def ofBatchOpening (b : BatchOpening Goldilocks (PrunedPaths Digest)) :
    BatchOpening32 where
  openedValues := b.openedValues.map ofMatF
  openingProof := b.openingProof

private def ofCommitPhaseStep (s : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)) :
    CommitPhaseStep E32 (PrunedPaths Digest) where
  logArity := s.logArity
  siblingValues := s.siblingValues.map (Array.map ofE)
  openingProof := s.openingProof

private def ofFriProof (f : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    FriProof32 where
  commitPhaseCommits := f.commitPhaseCommits
  commitPowWitnesses := f.commitPowWitnesses.map ofG
  inputOpenings := f.inputOpenings.map ofBatchOpening
  commitPhaseOpenings := f.commitPhaseOpenings.map ofCommitPhaseStep
  finalPoly := f.finalPoly.map ofE
  queryPowWitness := ofG f.queryPowWitness

private def ofProof (p : ShardProof) : ShardProof32 where
  active := p.active
  stage1Commit := p.stage1Commit
  stage2Commit := p.stage2Commit
  quotientCommit := p.quotientCommit
  intermediateAccumulators := p.intermediateAccumulators.map ofE
  logDegrees := p.logDegrees
  quotientOpened := p.quotientOpened.map ofMatE
  preprocessedOpened := p.preprocessedOpened.map ofMatE
  stage1Opened := p.stage1Opened.map ofMatE
  stage2Opened := p.stage2Opened.map ofMatE
  openingProof := ofFriProof p.openingProof

private theorem u8_minBytes (l : List UInt8) (a : Nat) (rest : List UInt8)
    (h : Wire.u8 l = some (a, rest)) : rest.length + 1 ≤ l.length := by
  have := uLEAux_minBytes 1 l a rest h; omega

private theorem decAt_foldlM_push {γ α β : Type} (emb : β → α)
    (f32 : ByteArray → γ → Nat → Option (α × Nat)) (d : γ → Decoder β)
    (hOne : ∀ g bs pos, pos ≤ bs.size → DecAt emb bs pos (f32 bs g pos) (d g (suf bs pos)))
    (loop : ByteArray → List γ → Nat → Array α → Option (Array α × Nat))
    (hNil : ∀ bs pos acc, loop bs [] pos acc = some (acc, pos))
    (hNone : ∀ bs g gs pos acc, f32 bs g pos = none → loop bs (g :: gs) pos acc = none)
    (hSome : ∀ bs g gs pos acc v p, f32 bs g pos = some (v, p) →
      loop bs (g :: gs) pos acc = loop bs gs p (acc.push v)) :
    ∀ (bs : ByteArray) (gs : List γ) (pos : Nat) (acc : Array β), pos ≤ bs.size →
      DecAt (Array.map emb) bs pos (loop bs gs pos (acc.map emb))
        ((gs.foldlM (fun (a : Array β) g => do let y ← d g; pure (a.push y)) acc) (suf bs pos))
  | bs, [], pos, acc, hle => by
    rw [hNil, List.foldlM_nil]
    exact decAt_pure (emb := Array.map emb) hle acc
  | bs, g :: gs, pos, acc, hle => by
    rw [List.foldlM_cons]
    dsimp only [bind, Decoder.bind, pure, Decoder.pure]
    have h1 := hOne g bs pos hle
    cases hr : f32 bs g pos with
    | none =>
      rw [hr] at h1; rw [hNone bs g gs pos _ hr]
      cases hs : d g (suf bs pos) with | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
    | some vp =>
      rcases vp with ⟨v, p⟩; rw [hr] at h1
      cases hs : d g (suf bs pos) with
      | none => rw [hs] at h1; exact False.elim h1
      | some br =>
        rcases br with ⟨b, rest⟩; rw [hs] at h1
        rcases h1 with ⟨rfl, hpos, hple, rfl⟩
        rw [hSome bs g gs pos _ _ _ hr]; dsimp only
        have hpush : (acc.map emb).push (emb b) = (acc.push b).map emb := by simp [Array.map_push]
        rw [hpush]
        have ih := decAt_foldlM_push emb f32 d hOne loop hNil hNone hSome bs gs p (acc.push b) hple
        cases hm : loop bs gs p ((acc.push b).map emb) with
        | none =>
          rw [hm] at ih
          cases hms : (gs.foldlM (fun (a : Array β) g => do let y ← d g; pure (a.push y)) (acc.push b)) (suf bs p) with
          | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
        | some or =>
          rcases or with ⟨out, p'⟩; rw [hm] at ih
          cases hms : (gs.foldlM (fun (a : Array β) g => do let y ← d g; pure (a.push y)) (acc.push b)) (suf bs p) with
          | none => rw [hms] at ih; exact False.elim ih
          | some sr =>
            rcases sr with ⟨sout, srest⟩; rw [hms] at ih
            rcases ih with ⟨rfl, hp', hple', rfl⟩
            exact ⟨rfl, Nat.le_trans hpos hp', hple', rfl⟩

private theorem array_mapM_decoder_eq_foldlM {γ β : Type} (xs : Array γ) (d : γ → Decoder β) :
    xs.mapM d = xs.toList.foldlM (fun (a : Array β) g => do let y ← d g; pure (a.push y)) #[] := by
  rw [Array.mapM_eq_foldlM, Array.foldlM_toList]; congr 1

private theorem activeIndicesLoop_eq (active : Array Bool) :
    ∀ (rem i : Nat), i + rem = active.size →
      activeIndicesLoop active i rem = (List.range' i rem 1).filter (fun idx => active.getD idx false)
  | 0, _, _ => rfl
  | rem + 1, i, h => by
    unfold activeIndicesLoop
    rw [List.range'_succ, List.filter_cons]
    cases active.getD i false with
    | false => exact activeIndicesLoop_eq active rem (i + 1) (by omega)
    | true =>
      simp only [↓reduceIte]
      congr 1
      exact activeIndicesLoop_eq active rem (i + 1) (by omega)

private theorem activeIndices32_eq (active : Array Bool) :
    activeIndices32 active = activeIndices active := by
  unfold activeIndices32 activeIndices
  rw [activeIndicesLoop_eq active active.size 0 (Nat.zero_add _), List.range_eq_range']

private theorem activeIndices_lt (active : Array Bool) :
    ∀ ci ∈ activeIndices active, ci < active.size := by
  intro ci hci
  unfold activeIndices at hci
  rw [List.mem_filter, List.mem_range] at hci
  exact hci.1

private theorem nat_testBit_eq_mod2 (b i : Nat) :
    ((b >>> i) % 2 == 1) = b.testBit i := by
  unfold Nat.testBit
  rw [Nat.and_comm, Nat.and_one_is_mod]
  cases h : (b >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (b >>> i) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem pushByteBits_toList (b : Nat) :
    ∀ (rem i : Nat) (acc : Array Bool),
      (pushByteBits b i rem acc).toList = acc.toList ++ (List.range' i rem 1).map (fun k => b.testBit k)
  | 0, _, acc => by simp [pushByteBits]
  | rem + 1, i, acc => by
    unfold pushByteBits
    rw [List.range'_succ, List.map_cons, pushByteBits_toList b rem (i + 1), Array.toList_push,
      nat_testBit_eq_mod2, List.append_assoc]
    rfl

private theorem pushByteBits_eq_append (b used : Nat) (acc : Array Bool) :
    pushByteBits b 0 used acc = acc ++ (Array.range used).map (fun i => b.testBit i) := by
  apply Array.toList_inj.mp
  rw [pushByteBits_toList, Array.toList_append, Array.toList_map, Array.toList_range, List.range_eq_range']

private theorem readActiveBitsLoop_decAt (bs : ByteArray) (n : Nat) :
    ∀ (rem j pos : Nat) (acc : Array Bool), pos ≤ bs.size →
      DecAt id bs pos
        (readActiveBitsLoop bs n j rem pos acc)
        (((List.range' j rem 1).foldlM
          (fun (a : Array Bool) (k : Nat) => do
            let g ← Wire.activeByte (min 8 (n - 8 * k))
            pure (a ++ g)) acc) (suf bs pos))
  | 0, _, pos, acc, hle => by
    unfold readActiveBitsLoop; rw [List.range'_zero, List.foldlM_nil]
    exact decAt_pure (emb := id) hle acc
  | rem + 1, j, pos, acc, hle => by
    unfold readActiveBitsLoop
    rw [List.range'_succ, List.foldlM_cons]
    dsimp only [Wire.activeByte]
    rw [bind_assoc, bind_assoc]
    refine decAt_step_id (readU8_decRel bs pos) (fun h => by rw [h]) fun b p1 _ hle1 h1 => ?_
    rw [h1]; dsimp only
    rw [bind_assoc]
    refine decAt_step_ensure (decide (b < 2 ^ min 8 (n - 8 * j)))
      (fun hf => by
        have hnot : ¬ (b < 2 ^ min 8 (n - 8 * j)) := of_decide_eq_false hf
        simp only [hnot, ↓reduceIte])
      fun ht => ?_
    have hlt : b < 2 ^ min 8 (n - 8 * j) := of_decide_eq_true ht
    simp only [hlt, ↓reduceIte, pure_bind]
    rw [pushByteBits_eq_append]
    exact readActiveBitsLoop_decAt bs n rem (j + 1) p1 _ hle1

private theorem foldlM_append_eq_mapM_foldl {γ α : Type} (d : γ → Decoder (Array α)) :
    ∀ (gs : List γ) (acc : Array α),
      (gs.foldlM (fun (a : Array α) g => do let y ← d g; pure (a ++ y)) acc) =
      (do let ys ← gs.foldlM (fun (a : Array (Array α)) g => do let y ← d g; pure (a.push y)) #[]; pure (ys.foldl (· ++ ·) acc))
  | [], acc => by simp only [List.foldlM_nil, pure_bind, Array.foldl_empty]
  | g :: gs, acc => by
    have hstep : ∀ (hs : List γ) (a0 : Array α) (as : Array (Array α)),
        (do let ys ← hs.foldlM (fun (a : Array (Array α)) h => do let z ← d h; pure (a.push z)) as; pure (ys.foldl (· ++ ·) a0)) =
        (do let ys ← hs.foldlM (fun (a : Array (Array α)) h => do let z ← d h; pure (a.push z)) #[]; pure (ys.foldl (· ++ ·) (as.foldl (· ++ ·) a0))) := by
      intro hs
      induction hs with
      | nil => intro a0 as; simp only [List.foldlM_nil, pure_bind, Array.foldl_empty]
      | cons h hs' ih =>
        intro a0 as
        funext l
        rw [List.foldlM_cons, List.foldlM_cons, bind_assoc, bind_assoc]
        dsimp only [bind, Decoder.bind, pure, Decoder.pure]
        cases d h l with
        | none => rfl
        | some p =>
          rcases p with ⟨z, r⟩; dsimp only
          have h1 := congrFun (ih a0 (as.push z)) r
          have h2 := congrFun (ih (as.foldl (· ++ ·) a0) (#[].push z)) r
          have hfz : (#[].push z).foldl (· ++ ·) (as.foldl (· ++ ·) a0) = (as.push z).foldl (· ++ ·) a0 := by
            simp only [Array.foldl_push, Array.foldl_empty]
          rw [hfz] at h2
          dsimp only [bind, Decoder.bind, pure, Decoder.pure] at h1 h2 ⊢
          rw [h1, ← h2]
    funext l
    rw [List.foldlM_cons, List.foldlM_cons, bind_assoc, bind_assoc]
    dsimp only [bind, Decoder.bind, pure, Decoder.pure]
    cases d g l with
    | none => rfl
    | some p =>
      rcases p with ⟨y, r⟩; dsimp only
      have ih := congrFun (foldlM_append_eq_mapM_foldl d gs (acc ++ y)) r
      have hs := congrFun (hstep gs acc (#[].push y)) r
      have hfy : (#[].push y).foldl (· ++ ·) acc = acc ++ y := by
        simp only [Array.foldl_push, Array.foldl_empty]
      rw [hfy] at hs
      dsimp only [bind, Decoder.bind, pure, Decoder.pure] at ih hs ⊢
      rw [ih, ← hs]

private theorem readActiveBits32_decAt (bs : ByteArray) {pos : Nat} (n : Nat) (hle : pos ≤ bs.size) :
    DecAt id bs pos (readActiveBits32 bs pos n) (Wire.activeBits n (suf bs pos)) := by
  unfold readActiveBits32 Wire.activeBits
  rw [array_mapM_decoder_eq_foldlM, Array.toList_range, List.range_eq_range', ← foldlM_append_eq_mapM_foldl]
  have hemp : Array.emptyWithCapacity n = (#[] : Array Bool) := by
    apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
  rw [hemp]
  exact readActiveBitsLoop_decAt bs n ((n + 7) / 8) 0 pos #[] hle

private theorem activeByte_size (used : Nat) (l : List UInt8) (arr : Array Bool) (rest : List UInt8)
    (h : Wire.activeByte used l = some (arr, rest)) : arr.size = used := by
  unfold Wire.activeByte at h
  dsimp only [bind, Decoder.bind, Decoder.ensure, pure, Decoder.pure, Decoder.fail] at h
  cases hu : Wire.u8 l with
  | none => rw [hu] at h; cases h
  | some bp =>
    rcases bp with ⟨b, r1⟩; rw [hu] at h; dsimp only at h
    by_cases hlt : b < 2 ^ used
    · simp only [hlt, decide_true, ↓reduceIte] at h
      injection h with h'; injection h' with ha _; subst ha; simp
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem readActiveBitsLoop_size (bs : ByteArray) (n : Nat) :
    ∀ (rem j pos : Nat) (acc out : Array Bool) (p : Nat),
      readActiveBitsLoop bs n j rem pos acc = some (out, p) →
      out.size = acc.size + ((List.range' j rem 1).map fun k => min 8 (n - 8 * k)).sum
  | 0, _, _, acc, out, _, h => by
    unfold readActiveBitsLoop at h; injection h with h'; injection h' with ho _; subst ho; simp
  | rem + 1, j, pos, acc, out, p, h => by
    unfold readActiveBitsLoop at h
    cases hu : readU8 bs pos with
    | none => rw [hu] at h; cases h
    | some bp =>
      rcases bp with ⟨b, p1⟩; rw [hu] at h; dsimp only at h
      by_cases hlt : b < 2 ^ min 8 (n - 8 * j)
      · simp only [hlt, ↓reduceIte] at h
        have ih := readActiveBitsLoop_size bs n rem (j + 1) p1 _ out p h
        rw [List.range'_succ, List.map_cons, List.sum_cons, ih, pushByteBits_eq_append]
        simp; omega
      · simp only [hlt, ↓reduceIte] at h; cases h

private theorem sum_min8_blocks (n : Nat) :
    ∀ (rem j : Nat), 8 * (j + rem) ≥ n → 8 * j ≤ n →
      ((List.range' j rem 1).map fun k => min 8 (n - 8 * k)).sum = n - 8 * j
  | 0, j, hge, hle => by simp; omega
  | rem + 1, j, hge, hle => by
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    by_cases h8 : 8 * (j + 1) ≤ n
    · have ih := sum_min8_blocks n rem (j + 1) (by omega) h8
      rw [ih]; omega
    · have hzero : ∀ (r k : Nat), n ≤ 8 * k →
          ((List.range' k r 1).map fun m => min 8 (n - 8 * m)).sum = 0 := by
        intro r
        induction r with
        | zero => intro _ _; rfl
        | succ r' ih' =>
          intro k hk
          rw [List.range'_succ, List.map_cons, List.sum_cons, ih' (k + 1) (by omega)]
          omega
      rw [hzero rem (j + 1) (by omega)]; omega

private theorem readActiveBits32_size (bs : ByteArray) (pos n : Nat) (active : Array Bool) (p : Nat)
    (h : readActiveBits32 bs pos n = some (active, p)) : active.size = n := by
  unfold readActiveBits32 at h
  have hs := readActiveBitsLoop_size bs n ((n + 7) / 8) 0 pos _ active p h
  rw [sum_min8_blocks n ((n + 7) / 8) 0 (by omega) (by omega)] at hs
  simp [Array.emptyWithCapacity] at hs
  exact hs

private theorem readOodMatrix_decAt_aux (bs : ByteArray) (width : Nat) :
    ∀ (pts pos : Nat) (acc : Array (Array GoldilocksExt3)), pos ≤ bs.size →
      DecAt (Array.map (Array.map ofE)) bs pos
        (readOodMatrix bs width pts pos (acc.map (Array.map ofE)))
        (manyAux (many Wire.ext3 width) pts acc (suf bs pos))
  | 0, pos, acc, hle => by
    unfold readOodMatrix manyAux; exact decAt_pure hle acc
  | pts + 1, pos, acc, hle => by
    unfold readOodMatrix manyAux
    by_cases hshort : width * 24 > bs.size - pos
    · simp only [hshort, ↓reduceIte]
      have hnone : many Wire.ext3 width (suf bs pos) = none :=
        manyAux_none_of_short ext3_minBytes width #[] (suf bs pos) (by rw [suf_length]; omega)
      rw [hnone]; trivial
    · simp only [hshort, ↓reduceIte]
      have h1 := readManyE32_decRel width bs hle
      cases hr : readManyE32 bs width pos (Array.emptyWithCapacity width) with
      | none =>
        rw [hr] at h1
        cases hs : many Wire.ext3 width (suf bs pos) with
        | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
      | some vp =>
        rcases vp with ⟨v, p1⟩; rw [hr] at h1
        cases hs : many Wire.ext3 width (suf bs pos) with
        | none => rw [hs] at h1; exact False.elim h1
        | some br =>
          rcases br with ⟨b, rest⟩; rw [hs] at h1
          rcases h1 with ⟨rfl, hpos, hle1, rfl⟩
          dsimp only
          have hpush : (acc.map (Array.map ofE)).push (b.map ofE) = (acc.push b).map (Array.map ofE) := by
            simp [Array.map_push]
          rw [hpush]
          have ih := readOodMatrix_decAt_aux bs width pts p1 (acc.push b) hle1
          cases hm : readOodMatrix bs width pts p1 ((acc.push b).map (Array.map ofE)) with
          | none =>
            rw [hm] at ih
            cases hms : manyAux (many Wire.ext3 width) pts (acc.push b) (suf bs p1) with
            | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
          | some or =>
            rcases or with ⟨out, p2⟩; rw [hm] at ih
            cases hms : manyAux (many Wire.ext3 width) pts (acc.push b) (suf bs p1) with
            | none => rw [hms] at ih; exact False.elim ih
            | some sr =>
              rcases sr with ⟨sout, srest⟩; rw [hms] at ih
              rcases ih with ⟨rfl, hp2, hle2, rfl⟩
              exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

private theorem readOodMatrix_decAt (bs : ByteArray) (width pts pos : Nat) (hle : pos ≤ bs.size) :
    DecAt (Array.map (Array.map ofE)) bs pos
      (readOodMatrix bs width pts pos (Array.emptyWithCapacity pts))
      (many (many Wire.ext3 width) pts (suf bs pos)) := by
  have h := readOodMatrix_decAt_aux bs width pts pos #[] hle
  rw [← array_emptyWithCapacity_map (Array.map ofE) pts] at h
  exact h

private theorem readOodRound32_decAt (bs : ByteArray) (shapes : List (Nat × Nat)) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofMatE) bs pos
      (readOodRound32 bs shapes pos #[])
      (Wire.oodRound shapes (suf bs pos)) := by
  unfold Wire.oodRound
  rw [array_mapM_decoder_eq_foldlM, List.toList_toArray]
  have h := decAt_foldlM_push ofMatE
    (fun bs s p => (readOodMatrix bs s.2 s.1 p (Array.emptyWithCapacity s.1)).map fun vp => (⟨vp.1⟩, vp.2))
    (fun s => many (many Wire.ext3 s.2) s.1)
    (fun s bs p hp => by
      have hm := readOodMatrix_decAt bs s.2 s.1 p hp
      cases hr : readOodMatrix bs s.2 s.1 p (Array.emptyWithCapacity s.1) with
      | none =>
        rw [hr] at hm; simp only [Option.map_none]
        cases hs : many (many Wire.ext3 s.2) s.1 (suf bs p) with
        | none => trivial | some _ => rw [hs] at hm; exact False.elim hm
      | some vp =>
        rcases vp with ⟨v, p1⟩; rw [hr] at hm; simp only [Option.map_some]
        cases hs : many (many Wire.ext3 s.2) s.1 (suf bs p) with
        | none => rw [hs] at hm; exact False.elim hm
        | some br =>
          rcases br with ⟨b, rest⟩; rw [hs] at hm
          rcases hm with ⟨rfl, hpos, hle1, rfl⟩
          exact ⟨rfl, hpos, hle1, rfl⟩)
    readOodRound32 (fun _ _ _ => rfl)
    (fun bs s gs p acc hh => by
      conv => lhs; unfold readOodRound32
      cases hr : readOodMatrix bs s.2 s.1 p (Array.emptyWithCapacity s.1) with
      | none => rfl
      | some vp => rw [hr] at hh; cases hh)
    (fun bs s gs p acc v p1 hh => by
      conv => lhs; unfold readOodRound32
      cases hr : readOodMatrix bs s.2 s.1 p (Array.emptyWithCapacity s.1) with
      | none => rw [hr] at hh; cases hh
      | some vp =>
        rcases vp with ⟨mat, p1'⟩; rw [hr] at hh; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
        rcases hh with ⟨rfl, rfl⟩; rfl)
    bs shapes pos #[] hle
  simpa using h

private theorem readPrunedHashes32_decRel :
    DecRel id readPrunedHashes32 Wire.prunedHashes := by
  intro bs pos
  unfold readPrunedHashes32 Wire.prunedHashes
  refine decAt_step_id (readU32_decRel bs pos) (fun h => by rw [h]) fun n p1 _ hle1 h1 => ?_
  rw [h1]; dsimp only
  refine decAt_step_short_many_id (k := 32) digest_minBytes (readManyDigest_decRel n bs hle1)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun hsArr p2 hs _ hle2 h2 => ?_
  simp only [hs, ↓reduceIte, h2]
  exact decAt_pure hle2 ({ siblingHashes := hsArr } : PrunedPaths Digest)

private theorem readQueryInputRows_decAt (bs : ByteArray) (ws : List Nat) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map (Array.map ofG)) bs pos
      (readQueryInputRows bs ws pos (Array.emptyWithCapacity ws.length))
      ((ws.toArray.mapM fun w => many Wire.felt w) (suf bs pos)) := by
  rw [array_mapM_decoder_eq_foldlM, List.toList_toArray]
  have h := decAt_foldlM_push (Array.map ofG)
    (fun bs w p => if w * 8 > bs.size - p then none else readManyF32 bs w p (Array.emptyWithCapacity w))
    (fun w => many Wire.felt w)
    (fun w bs p hp => by
      by_cases hshort : w * 8 > bs.size - p
      · simp only [hshort, ↓reduceIte]
        have hnone : many Wire.felt w (suf bs p) = none :=
          manyAux_none_of_short felt_minBytes w #[] (suf bs p) (by rw [suf_length]; omega)
        rw [hnone]; trivial
      · simp only [hshort, ↓reduceIte]; exact readManyF32_decRel w bs hp)
    readQueryInputRows (fun _ _ _ => rfl)
    (fun bs w gs p acc hh => by
      conv => lhs; unfold readQueryInputRows
      by_cases hs : w * 8 > bs.size - p
      · simp [hs]
      · simp only [hs, ↓reduceIte] at hh ⊢; rw [hh])
    (fun bs w gs p acc v p1 hh => by
      conv => lhs; unfold readQueryInputRows
      by_cases hs : w * 8 > bs.size - p
      · simp [hs] at hh
      · simp only [hs, ↓reduceIte] at hh ⊢; rw [hh])
    bs ws pos #[] hle
  rw [← array_emptyWithCapacity_map (Array.map ofG) ws.length] at h
  exact h

private theorem readBatchOpeningQueries_decAt_direct (bs : ByteArray) (ws : List Nat) :
    ∀ (q pos : Nat) (acc : Array (Array (Array Goldilocks))), pos ≤ bs.size →
      DecAt (Array.map ofMatF) bs pos
        (readBatchOpeningQueries bs ws q pos (acc.map ofMatF))
        (manyAux (ws.toArray.mapM fun w => many Wire.felt w) q acc (suf bs pos))
  | 0, pos, acc, hle => by
    unfold readBatchOpeningQueries manyAux; exact decAt_pure hle acc
  | q + 1, pos, acc, hle => by
    unfold readBatchOpeningQueries manyAux
    have h1 := readQueryInputRows_decAt bs ws hle
    cases hr : readQueryInputRows bs ws pos (Array.emptyWithCapacity ws.length) with
    | none =>
      rw [hr] at h1
      cases hs : (ws.toArray.mapM fun w => many Wire.felt w) (suf bs pos) with
      | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
    | some vp =>
      rcases vp with ⟨v, p1⟩; rw [hr] at h1
      cases hs : (ws.toArray.mapM fun w => many Wire.felt w) (suf bs pos) with
      | none => rw [hs] at h1; exact False.elim h1
      | some br =>
        rcases br with ⟨b, rest⟩; rw [hs] at h1
        rcases h1 with ⟨rfl, hpos, hle1, rfl⟩
        dsimp only
        have hpush : (acc.map ofMatF).push ⟨b.map (Array.map ofG)⟩ =
            (acc.push b).map ofMatF := by simp [Array.map_push, ofMatF]
        rw [hpush]
        have ih := readBatchOpeningQueries_decAt_direct bs ws q p1 (acc.push b) hle1
        cases hm : readBatchOpeningQueries bs ws q p1 ((acc.push b).map ofMatF) with
        | none =>
          rw [hm] at ih
          cases hms : manyAux (ws.toArray.mapM fun w => many Wire.felt w) q (acc.push b) (suf bs p1) with
          | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
        | some or =>
          rcases or with ⟨out, p2⟩; rw [hm] at ih
          cases hms : manyAux (ws.toArray.mapM fun w => many Wire.felt w) q (acc.push b) (suf bs p1) with
          | none => rw [hms] at ih; exact False.elim ih
          | some sr =>
            rcases sr with ⟨sout, srest⟩; rw [hms] at ih
            rcases ih with ⟨rfl, hp2, hle2, rfl⟩
            exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

private theorem readInputOpenings32_decAt (bs : ByteArray) (numQueries : Nat)
    (bws : List (List Nat)) {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofBatchOpening) bs pos
      (readInputOpenings32 bs numQueries bws pos #[])
      ((bws.toArray.mapM fun (ws : List Nat) => do
        let openedValues ← many (ws.toArray.mapM fun w => many Wire.felt w) numQueries
        let openingProof ← Wire.prunedHashes
        pure ({ openedValues, openingProof } : BatchOpening Goldilocks (PrunedPaths Digest))) (suf bs pos)) := by
  rw [array_mapM_decoder_eq_foldlM, List.toList_toArray]
  have hOne : ∀ (ws : List Nat) bs p, p ≤ bs.size →
      DecAt ofBatchOpening bs p
        (match readBatchOpeningQueries bs ws numQueries p (Array.emptyWithCapacity numQueries) with
         | none => none
         | some (openedValues, p1) =>
           match readPrunedHashes32 bs p1 with
           | none => none
           | some (openingProof, p2) => some ({ openedValues, openingProof }, p2))
        ((do
          let openedValues ← many (ws.toArray.mapM fun w => many Wire.felt w) numQueries
          let openingProof ← Wire.prunedHashes
          pure ({ openedValues, openingProof } : BatchOpening Goldilocks (PrunedPaths Digest))) (suf bs p)) := by
    intro ws bs' p' hp'
    have hq := readBatchOpeningQueries_decAt_direct bs' ws numQueries p' #[] hp'
    rw [← array_emptyWithCapacity_map ofMatF numQueries] at hq
    refine decAt_step hq (fun h => by rw [h]) fun ov p1 _ _ h1 => ?_
    rw [h1]; dsimp only
    refine decAt_step_id (readPrunedHashes32_decRel bs' p1) (fun h => by rw [h]) fun op p2 _ hle2 h2 => ?_
    rw [h2]; dsimp only
    exact decAt_pure (emb := ofBatchOpening) hle2 { openedValues := ov, openingProof := op }
  have h := decAt_foldlM_push ofBatchOpening _ _ hOne
    (fun bs gs p acc => readInputOpenings32 bs numQueries gs p acc)
    (fun _ _ _ => rfl)
    (fun bs ws gs p acc hh => by
      conv => lhs; unfold readInputOpenings32
      cases hq : readBatchOpeningQueries bs ws numQueries p (Array.emptyWithCapacity numQueries) with
      | none => rfl
      | some ovp =>
        rcases ovp with ⟨ov, p1⟩; rw [hq] at hh; dsimp only at hh ⊢
        cases hp : readPrunedHashes32 bs p1 with
        | none => rfl
        | some opp => rcases opp with ⟨op, p2⟩; rw [hp] at hh; cases hh)
    (fun bs ws gs p acc v p2 hh => by
      conv => lhs; unfold readInputOpenings32
      cases hq : readBatchOpeningQueries bs ws numQueries p (Array.emptyWithCapacity numQueries) with
      | none => rw [hq] at hh; cases hh
      | some ovp =>
        rcases ovp with ⟨ov, p1⟩; rw [hq] at hh; dsimp only at hh ⊢
        cases hp : readPrunedHashes32 bs p1 with
        | none => rw [hp] at hh; cases hh
        | some opp =>
          rcases opp with ⟨op, p2'⟩; rw [hp] at hh; dsimp only at hh ⊢
          injection hh with h'; injection h' with hv hp2; subst hv; subst hp2; rfl)
    bs bws pos #[] hle
  simpa using h

private theorem readSiblingsQueries_decAt (bs : ByteArray) (sibLen : Nat) :
    ∀ (q pos : Nat) (acc : Array (Array GoldilocksExt3)), pos ≤ bs.size →
      DecAt (Array.map (Array.map ofE)) bs pos
        (readSiblingsQueries bs sibLen q pos (acc.map (Array.map ofE)))
        (manyAux (many Wire.ext3 sibLen) q acc (suf bs pos))
  | 0, pos, acc, hle => by
    unfold readSiblingsQueries manyAux; exact decAt_pure hle acc
  | q + 1, pos, acc, hle => by
    unfold readSiblingsQueries manyAux
    by_cases hshort : sibLen * 24 > bs.size - pos
    · simp only [hshort, ↓reduceIte]
      have hnone : many Wire.ext3 sibLen (suf bs pos) = none :=
        manyAux_none_of_short ext3_minBytes sibLen #[] (suf bs pos) (by rw [suf_length]; omega)
      rw [hnone]; trivial
    · simp only [hshort, ↓reduceIte]
      have h1 := readManyE32_decRel sibLen bs hle
      cases hr : readManyE32 bs sibLen pos (Array.emptyWithCapacity sibLen) with
      | none =>
        rw [hr] at h1
        cases hs : many Wire.ext3 sibLen (suf bs pos) with
        | none => trivial | some _ => rw [hs] at h1; exact False.elim h1
      | some vp =>
        rcases vp with ⟨v, p1⟩; rw [hr] at h1
        cases hs : many Wire.ext3 sibLen (suf bs pos) with
        | none => rw [hs] at h1; exact False.elim h1
        | some br =>
          rcases br with ⟨b, rest⟩; rw [hs] at h1
          rcases h1 with ⟨rfl, hpos, hle1, rfl⟩
          dsimp only
          have hpush : (acc.map (Array.map ofE)).push (b.map ofE) = (acc.push b).map (Array.map ofE) := by
            simp [Array.map_push]
          rw [hpush]
          have ih := readSiblingsQueries_decAt bs sibLen q p1 (acc.push b) hle1
          cases hm : readSiblingsQueries bs sibLen q p1 ((acc.push b).map (Array.map ofE)) with
          | none =>
            rw [hm] at ih
            cases hms : manyAux (many Wire.ext3 sibLen) q (acc.push b) (suf bs p1) with
            | none => trivial | some _ => rw [hms] at ih; exact False.elim ih
          | some or =>
            rcases or with ⟨out, p2⟩; rw [hm] at ih
            cases hms : manyAux (many Wire.ext3 sibLen) q (acc.push b) (suf bs p1) with
            | none => rw [hms] at ih; exact False.elim ih
            | some sr =>
              rcases sr with ⟨sout, srest⟩; rw [hms] at ih
              rcases ih with ⟨rfl, hp2, hle2, rfl⟩
              exact ⟨rfl, Nat.le_trans hpos hp2, hle2, rfl⟩

private theorem readCommitSteps32_loop_decAt (bs : ByteArray) (numQueries : Nat) (arities : Array Nat) :
    ∀ (rem i pos : Nat) (acc : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))),
      i + rem = arities.size → pos ≤ bs.size →
      DecAt (Array.map ofCommitPhaseStep) bs pos
        (readCommitSteps32 bs numQueries arities i rem pos (acc.map ofCommitPhaseStep))
        (((arities.toList.drop i).foldlM (fun (a : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) la => do
          let siblingValues ← many (many Wire.ext3 (2 ^ la - 1)) numQueries
          let openingProof ← Wire.prunedHashes
          pure (a.push ({ logArity := la, siblingValues, openingProof } : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)))) acc) (suf bs pos))
  | 0, i, pos, acc, h, hle => by
    have hge : arities.toList.length ≤ i := by rw [Array.length_toList]; omega
    unfold readCommitSteps32; rw [List.drop_eq_nil_of_le hge, List.foldlM_nil]
    exact decAt_pure hle acc
  | rem + 1, i, pos, acc, h, hle => by
    unfold readCommitSteps32
    have hi : i < arities.size := by omega
    have hiL : i < arities.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.foldlM_cons]
    simp only [Array.getElem_toList]
    let la := arities[i]
    have hsib := readSiblingsQueries_decAt bs (2 ^ la - 1) numQueries pos #[] hle
    rw [← array_emptyWithCapacity_map (Array.map ofE) numQueries] at hsib
    rw [bind_assoc]
    refine decAt_step hsib (fun h1 => by rw [h1]) fun sv p1 _ _ h1 => ?_
    rw [h1]; dsimp only
    rw [bind_assoc]
    refine decAt_step_id (readPrunedHashes32_decRel bs p1) (fun h2 => by rw [h2]) fun op p2 _ hle2 h2 => ?_
    rw [h2]; dsimp only
    rw [pure_bind]
    have hpush : (acc.map ofCommitPhaseStep).push ({ logArity := la, siblingValues := sv.map (Array.map ofE), openingProof := op }) =
        (acc.push ({ logArity := la, siblingValues := sv, openingProof := op })).map ofCommitPhaseStep := by
      simp [Array.map_push, ofCommitPhaseStep]
    rw [hpush]
    exact readCommitSteps32_loop_decAt bs numQueries arities rem (i + 1) p2 _ (by omega) hle2

private theorem readCommitSteps32_decAt (bs : ByteArray) (numQueries : Nat) (arities : Array Nat)
    {pos : Nat} (hle : pos ≤ bs.size) :
    DecAt (Array.map ofCommitPhaseStep) bs pos
      (readCommitSteps32 bs numQueries arities 0 arities.size pos (Array.emptyWithCapacity arities.size))
      ((arities.mapM fun la => do
        let siblingValues ← many (many Wire.ext3 (2 ^ la - 1)) numQueries
        let openingProof ← Wire.prunedHashes
        pure ({ logArity := la, siblingValues, openingProof } : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (suf bs pos)) := by
  have h := readCommitSteps32_loop_decAt bs numQueries arities arities.size 0 pos #[] (Nat.zero_add _) hle
  rw [← array_emptyWithCapacity_map ofCommitPhaseStep arities.size, List.drop_zero] at h
  rw [array_mapM_decoder_eq_foldlM]
  have hfn : (fun (a : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (g : Nat) =>
      (many (many Wire.ext3 (2 ^ g - 1)) numQueries >>= fun siblingValues =>
        Wire.prunedHashes >>= fun openingProof =>
        pure ({ logArity := g, siblingValues, openingProof } : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) >>= fun y =>
      pure (a.push y)) =
      (fun (a : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (la : Nat) =>
        many (many Wire.ext3 (2 ^ la - 1)) numQueries >>= fun siblingValues =>
        Wire.prunedHashes >>= fun openingProof =>
        pure (a.push ({ logArity := la, siblingValues, openingProof } : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)))) := by
    funext a la; simp only [bind_assoc, pure_bind]
  rw [hfn]; exact h

private theorem maxNatArrLoop_eq (a : Array Nat) :
    ∀ (rem i acc : Nat), i + rem = a.size →
      maxNatArrLoop a i rem acc = (a.toList.drop i).foldl max acc
  | 0, i, acc, h => by
    have hge : a.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [maxNatArrLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold maxNatArrLoop
    have hi : i < a.size := by omega
    have hiL : i < a.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact maxNatArrLoop_eq a rem (i + 1) (max acc a[i]) (by omega)

private theorem aritiesOk32_eq (sh : CompactShape) (arities : Array Nat) :
    ∀ (rem i maxLogLde : Nat), i + rem = arities.size →
      aritiesOk32 sh.logBlowup sh.logFinalPolyLen sh.maxLogArity maxLogLde arities i rem =
        sh.aritiesOk maxLogLde (arities.toList.drop i)
  | 0, i, maxLogLde, h => by
    have hge : arities.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [aritiesOk32, CompactShape.aritiesOk, List.drop_eq_nil_of_le hge]
  | rem + 1, i, maxLogLde, h => by
    unfold aritiesOk32
    have hi : i < arities.size := by omega
    have hiL : i < arities.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, CompactShape.aritiesOk]
    simp only [Array.getElem_toList]
    cases (decide (1 ≤ arities[i]) && decide (arities[i] ≤ sh.maxLogArity) && decide (arities[i] ≤ maxLogLde)) with
    | false => rfl
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      exact aritiesOk32_eq sh arities rem (i + 1) (maxLogLde - arities[i]) (by omega)

private theorem compactShape_circuit_lt (k : Key) {ci : Nat} (hci : ci < k.circuits.size) :
    k.compactShape.circuit ci =
      { mainWidth := k.circuits[ci].mainWidth
        stage2Width := k.circuits[ci].stage2Width
        quotientWidth := k.circuits[ci].quotientDegree * 3
        preprocessedWidth := k.circuits[ci].preprocessedWidth
        hasPreprocessed := (k.preprocessedIndices.getD ci none).isSome } := by
  unfold CompactShape.circuit Key.compactShape
  have hlt : ci < (k.circuits.zipIdx.map fun (x : KeyCircuit × Nat) =>
      ({ mainWidth := x.1.mainWidth, stage2Width := x.1.stage2Width, quotientWidth := x.1.quotientDegree * 3,
         preprocessedWidth := x.1.preprocessedWidth, hasPreprocessed := (k.preprocessedIndices.getD x.2 none).isSome } : CompactCircuit)).size := by
    simp [hci]
  rw [array_getD_lt _ _ hlt, Array.getElem_map, Array.getElem_zipIdx]
  simp only [Nat.zero_add]

private theorem stage1Shapes32_eq (k : Key) :
    ∀ (act : List Nat), (∀ ci ∈ act, ci < k.circuits.size) →
      stage1Shapes32 (ofKey k) act = k.compactShape.stage1Shapes act
  | [], _ => rfl
  | ci :: rest, hact => by
    unfold stage1Shapes32 CompactShape.stage1Shapes
    have hci : ci < k.circuits.size := hact ci List.mem_cons_self
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    rw [List.map_cons, compactShape_circuit_lt k hci]
    congr 1
    · dsimp only [ofKey]
      rw [array_getD_lt _ _ hciM, Array.getElem_map]; rfl
    · exact stage1Shapes32_eq k rest (fun x hx => hact x (List.mem_cons_of_mem _ hx))

private theorem stage2Shapes32_eq (k : Key) :
    ∀ (act : List Nat), (∀ ci ∈ act, ci < k.circuits.size) →
      stage2Shapes32 (ofKey k) act = k.compactShape.stage2Shapes act
  | [], _ => by simp [stage2Shapes32, CompactShape.stage2Shapes, Key.compactShape]
  | ci :: rest, hact => by
    unfold stage2Shapes32 CompactShape.stage2Shapes
    have hci : ci < k.circuits.size := hact ci List.mem_cons_self
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    have hmask : k.compactShape.stage2Mask = false := rfl
    simp only [hmask, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [List.map_cons, compactShape_circuit_lt k hci]
    congr 1
    · dsimp only [ofKey]
      rw [array_getD_lt _ _ hciM, Array.getElem_map]; rfl
    · have ih := stage2Shapes32_eq k rest (fun x hx => hact x (List.mem_cons_of_mem _ hx))
      unfold CompactShape.stage2Shapes at ih
      simp only [hmask, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil] at ih
      exact ih

private theorem quotientShapes32_eq (k : Key) (hsmall : KeySmall k) :
    ∀ (act : List Nat), (∀ ci ∈ act, ci < k.circuits.size) →
      quotientShapes32 (ofKey k) act = k.compactShape.quotientShapes act
  | [], _ => by simp [quotientShapes32, CompactShape.quotientShapes, Key.compactShape]
  | ci :: rest, hact => by
    unfold quotientShapes32 CompactShape.quotientShapes
    have hci : ci < k.circuits.size := hact ci List.mem_cons_self
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    have hrand : k.compactShape.quotientRandomizer = none := rfl
    simp only [hrand, List.append_nil]
    rw [List.map_cons, compactShape_circuit_lt k hci]
    congr 1
    · dsimp only [ofKey]
      rw [array_getD_lt _ _ hciM, Array.getElem_map]
      have hmem : k.circuits[ci] ∈ k.circuits.toList := Array.getElem_mem_toList hci
      rw [keyCircuit32_quotientDegree_eq k.circuits[ci] (hsmall _ hmem).1]
    · have ih := quotientShapes32_eq k hsmall rest (fun x hx => hact x (List.mem_cons_of_mem _ hx))
      unfold CompactShape.quotientShapes at ih
      simp only [hrand, List.append_nil] at ih
      exact ih

private theorem prepShapesLoop32_eq (k : Key) (active : Array Bool) :
    ∀ (rem ci : Nat), ci + rem = k.circuits.size →
      prepShapesLoop32 (ofKey k) active ci rem =
        (List.range' ci rem 1).filterMap fun idx =>
          let c := k.compactShape.circuit idx
          if c.hasPreprocessed then
            some (if active.getD idx false then c.preprocessedPoints else k.compactShape.inactivePreprocessedPoints,
              c.preprocessedWidth)
          else none
  | 0, _, _ => rfl
  | rem + 1, ci, h => by
    unfold prepShapesLoop32
    have hci : ci < k.circuits.size := by omega
    have hciM : ci < (k.circuits.map ofKeyCircuit).size := by simpa using hci
    rw [List.range'_succ, List.filterMap_cons, compactShape_circuit_lt k hci,
      prepShapesLoop32_eq k active rem (ci + 1) (by omega)]
    dsimp only [ofKey]
    by_cases hp : (k.preprocessedIndices.getD ci none).isSome = true
    · simp only [hp, ↓reduceIte]
      rw [array_getD_lt _ _ hciM, Array.getElem_map]; rfl
    · have hpF : (k.preprocessedIndices.getD ci none).isSome = false := Bool.eq_false_iff.mpr hp
      simp only [hpF, Bool.false_eq_true, ↓reduceIte]

private theorem sndList_eq (l : List (Nat × Nat)) : sndList l = l.map (·.2) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨a, b⟩; simp [sndList, ih]

private theorem batchWidths32_eq (k : Key) (hsmall : KeySmall k) (active : Array Bool)
    (hsz : active.size = k.circuits.size) :
    batchWidths32 (ofKey k) active (activeIndices32 active) = k.compactShape.batchWidths active := by
  unfold batchWidths32 CompactShape.batchWidths
  rw [activeIndices32_eq]
  have hact : ∀ ci ∈ activeIndices active, ci < k.circuits.size := fun ci hci =>
    hsz ▸ activeIndices_lt active ci hci
  rw [stage1Shapes32_eq k _ hact, stage2Shapes32_eq k _ hact, quotientShapes32_eq k hsmall _ hact,
    sndList_eq, sndList_eq, sndList_eq]
  have hszM : (ofKey k).circuits.size = k.circuits.size := Array.size_map
  have hszSh : k.compactShape.circuits.size = k.circuits.size := by simp [Key.compactShape]
  have hpcEq : (ofKey k).preprocessedCommit.isSome = k.compactShape.hasPreprocessedCommit := rfl
  rw [hpcEq]
  by_cases hpc : k.compactShape.hasPreprocessedCommit = true
  · simp only [hpc, ↓reduceIte]
    rw [hszM, sndList_eq, prepShapesLoop32_eq k active k.circuits.size 0 (Nat.zero_add _)]
    unfold CompactShape.preprocessedShapes
    rw [hszSh, List.range_eq_range']
  · have hpcF : k.compactShape.hasPreprocessedCommit = false := Bool.eq_false_iff.mpr hpc
    simp only [hpcF, Bool.false_eq_true, ↓reduceIte, List.append_nil]

private theorem readCompactProof32_decAt (k : Key) (hsmall : KeySmall k) (bs : ByteArray) :
    DecAt ofProof bs 0
      (match readU8 bs 0 with
      | none => none
      | some (ver, p1) =>
        if ver != 1 || k.params.capHeight != 0 then none else
        match readActiveBits32 bs p1 (ofKey k).circuits.size with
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
          match readOodRound32 bs (stage1Shapes32 (ofKey k) act) p7 #[] with
          | none => none
          | some (stage1Opened, p8) =>
          match readOodRound32 bs (stage2Shapes32 (ofKey k) act) p8 #[] with
          | none => none
          | some (stage2Opened, p9) =>
          match readOodRound32 bs (quotientShapes32 (ofKey k) act) p9 #[] with
          | none => none
          | some (quotientOpened, p10) =>
          let prepRes :=
            if (ofKey k).preprocessedCommit.isSome then
              readOodRound32 bs (prepShapesLoop32 (ofKey k) active 0 (ofKey k).circuits.size) p10 #[]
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
          match readInputOpenings32 bs k.params.numQueries (batchWidths32 (ofKey k) active act) p17 #[] with
          | none => none
          | some (inputs, p18) =>
          match readCommitSteps32 bs k.params.numQueries arities 0 arities.size p18
              (Array.emptyWithCapacity arities.size) with
          | none => none
          | some (steps, p19) =>
            some ({
              active, stage1Commit, stage2Commit, quotientCommit,
              intermediateAccumulators := accs, logDegrees,
              quotientOpened, preprocessedOpened, stage1Opened, stage2Opened,
              openingProof := {
                commitPhaseCommits := commits, commitPowWitnesses := pows,
                inputOpenings := inputs, commitPhaseOpenings := steps,
                finalPoly, queryPowWitness := queryPow
              }
            }, p19))
      (Wire.compactProof k.compactShape Wire.prunedHashes Wire.prunedHashes (suf bs 0)) := by
  unfold Wire.compactProof compactVersion
  have hszM : (ofKey k).circuits.size = k.circuits.size := Array.size_map
  have hszSh : k.compactShape.circuits.size = k.circuits.size := by simp [Key.compactShape]
  refine decAt_step_id (readU8_decRel bs 0) (fun h => by rw [h]) fun ver p1 _ hl1 h1 => ?_; rw [h1]; dsimp only
  refine decAt_step_ensure (ver == 1) (fun hf => by simp only [bne, hf, Bool.not_false, Bool.true_or, ↓reduceIte]) fun ht => ?_
  simp only [bne, ht, Bool.not_true, Bool.false_or]
  have hcapEq : k.compactShape.capHeight = k.params.capHeight := rfl
  rw [hcapEq]
  refine decAt_step_ensure (k.params.capHeight == 0) (fun hf => by simp only [hf, Bool.not_false, ↓reduceIte]) fun ht2 => ?_
  simp only [ht2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hszM, hszSh]
  refine decAt_step_id (readActiveBits32_decAt bs k.circuits.size hl1) (fun h => by rw [h]) fun active p2 _ hl2 h2 => ?_
  rw [h2]; dsimp only
  have hactSz : active.size = k.circuits.size := readActiveBits32_size bs p1 k.circuits.size active p2 h2
  have hactLt : ∀ ci ∈ activeIndices active, ci < k.circuits.size := fun ci hci =>
    hactSz ▸ activeIndices_lt active ci hci
  rw [activeIndices32_eq]
  have hneEq : ((activeIndices active).length == 0) = (activeIndices active).isEmpty := by
    cases activeIndices active <;> rfl
  refine decAt_step_ensure (!(activeIndices active).isEmpty)
    (fun hf => by
      have hem : (activeIndices active).isEmpty = true := by cases h : (activeIndices active).isEmpty <;> simp_all
      rw [hneEq, hem]; rfl)
    fun ht3 => ?_
  have hnem : (activeIndices active).isEmpty = false := by cases h : (activeIndices active).isEmpty <;> simp_all
  simp only [hneEq, hnem, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_short_many_id (k := 1) u8_minBytes (readManyU8_decRel (activeIndices active).length bs hl2)
    (fun hs => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, hn]) fun logDegrees p3 hs _ hl3 h3 => ?_
  simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, h3]
  refine decAt_step_short_many (emb := ofE) (k := 24) ext3_minBytes (readManyE32_decRel (activeIndices active).length bs hl3)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun accs p4 hs _ hl4 h4 => ?_
  simp only [hs, ↓reduceIte, h4]
  refine decAt_step_id (readDigest_decRel bs p4) (fun h => by rw [h]) fun s1c p5 _ _ h5 => ?_; rw [h5]; dsimp only
  refine decAt_step_id (readDigest_decRel bs p5) (fun h => by rw [h]) fun s2c p6 _ _ h6 => ?_; rw [h6]; dsimp only
  refine decAt_step_id (readDigest_decRel bs p6) (fun h => by rw [h]) fun qc p7 _ hl7 h7 => ?_; rw [h7]; dsimp only
  rw [stage1Shapes32_eq k _ hactLt]
  refine decAt_step (readOodRound32_decAt bs _ hl7) (fun h => by rw [h]) fun s1o p8 _ hl8 h8 => ?_; rw [h8]; dsimp only
  rw [stage2Shapes32_eq k _ hactLt]
  refine decAt_step (readOodRound32_decAt bs _ hl8) (fun h => by rw [h]) fun s2o p9 _ hl9 h9 => ?_; rw [h9]; dsimp only
  rw [quotientShapes32_eq k hsmall _ hactLt]
  refine decAt_step (readOodRound32_decAt bs _ hl9) (fun h => by rw [h]) fun qo p10 _ hl10 h10 => ?_; rw [h10]; dsimp only
  have hprepDec : DecAt (Array.map ofMatE) bs p10
      (if (ofKey k).preprocessedCommit.isSome then
         readOodRound32 bs (prepShapesLoop32 (ofKey k) active 0 k.circuits.size) p10 #[]
       else some (#[], p10))
      ((if k.compactShape.hasPreprocessedCommit then Wire.oodRound (k.compactShape.preprocessedShapes active) else pure #[]) (suf bs p10)) := by
    have hpc : (ofKey k).preprocessedCommit.isSome = k.compactShape.hasPreprocessedCommit := rfl
    rw [hpc]
    cases k.compactShape.hasPreprocessedCommit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 := decAt_pure (emb := Array.map ofMatE) hl10 (#[] : Array (Array (Array GoldilocksExt3)))
      simpa using h0
    | true =>
      simp only [↓reduceIte]
      rw [prepShapesLoop32_eq k active k.circuits.size 0 (Nat.zero_add _)]
      unfold CompactShape.preprocessedShapes
      rw [hszSh, List.range_eq_range']
      exact readOodRound32_decAt bs _ hl10
  have hprepBind : ∀ {α : Type} (f : Array (Array (Array GoldilocksExt3)) → Decoder α),
      (if k.compactShape.hasPreprocessedCommit then
        Wire.oodRound (k.compactShape.preprocessedShapes active) >>= f
      else pure #[] >>= f) (suf bs p10) =
      (((if k.compactShape.hasPreprocessedCommit then
          Wire.oodRound (k.compactShape.preprocessedShapes active) else pure #[]) >>= f) (suf bs p10)) := by
    intro α f; cases k.compactShape.hasPreprocessedCommit <;> rfl
  have hprepJp : ∀ {α : Type} (f : Array (Array (Array GoldilocksExt3)) → Decoder α),
      (let __do_jp := f; if k.compactShape.hasPreprocessedCommit then
        Wire.oodRound (k.compactShape.preprocessedShapes active) >>= __do_jp
      else pure #[] >>= __do_jp) (suf bs p10) =
      (((if k.compactShape.hasPreprocessedCommit then
          Wire.oodRound (k.compactShape.preprocessedShapes active) else pure #[]) >>= f) (suf bs p10)) := by
    intro α f; exact hprepBind f
  rw [hprepJp]
  refine decAt_step hprepDec (fun h => by rw [h]) fun po p11 _ hl11 h11 => ?_; rw [h11]; dsimp only
  refine decAt_step_id (readU8_decRel bs p11) (fun h => by rw [h]) fun rounds p12 _ hl12 h12 => ?_; rw [h12]; dsimp only
  refine decAt_step_short_many_id (k := 1) u8_minBytes (readManyU8_decRel rounds bs hl12)
    (fun hs => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, hn]) fun arities p13 hs _ hl13 h13 => ?_
  simp only [Nat.mul_one] at hs; simp only [hs, ↓reduceIte, h13]
  have hmaxEq : maxNatArrLoop logDegrees 0 logDegrees.size 0 + k.params.logBlowup =
      logDegrees.foldl max 0 + k.compactShape.ldeShift + k.compactShape.logBlowup := by
    rw [maxNatArrLoop_eq logDegrees logDegrees.size 0 0 (Nat.zero_add _), List.drop_zero, ← Array.foldl_toList]
    have hsh : k.compactShape.ldeShift = 0 := rfl
    have hlb : k.compactShape.logBlowup = k.params.logBlowup := rfl
    rw [hsh, hlb, Nat.add_zero]
  have harEq : aritiesOk32 k.params.logBlowup k.params.logFinalPolyLen k.params.maxLogArity
      (maxNatArrLoop logDegrees 0 logDegrees.size 0 + k.params.logBlowup) arities 0 arities.size =
      k.compactShape.aritiesOk (logDegrees.foldl max 0 + k.compactShape.ldeShift + k.compactShape.logBlowup) arities.toList := by
    rw [hmaxEq]
    have h := aritiesOk32_eq k.compactShape arities arities.size 0
      (logDegrees.foldl max 0 + k.compactShape.ldeShift + k.compactShape.logBlowup) (Nat.zero_add _)
    rw [List.drop_zero] at h
    exact h
  rw [harEq]
  refine decAt_step_ensure (k.compactShape.aritiesOk (logDegrees.foldl max 0 + k.compactShape.ldeShift + k.compactShape.logBlowup) arities.toList)
    (fun hf => by simp only [hf, Bool.not_false, ↓reduceIte]) fun ht4 => ?_
  simp only [ht4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine decAt_step_short_many_id (k := 32) digest_minBytes (readManyDigest_decRel rounds bs hl13)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun commits p14 hs _ hl14 h14 => ?_
  simp only [hs, ↓reduceIte, h14]
  refine decAt_step_short_many (emb := ofG) (k := 8) felt_minBytes (readManyF32_decRel rounds bs hl14)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun pows p15 hs _ hl15 h15 => ?_
  simp only [hs, ↓reduceIte, h15]
  refine decAt_step (readF32_decRel bs p15) (fun h => by rw [h]) fun qpow p16 _ hl16 h16 => ?_; rw [h16]; dsimp only
  have hlfp : k.compactShape.logFinalPolyLen = k.params.logFinalPolyLen := rfl
  rw [hlfp]
  refine decAt_step_short_many (emb := ofE) (k := 24) ext3_minBytes (readManyE32_decRel (2 ^ k.params.logFinalPolyLen) bs hl16)
    (fun hs => by simp only [hs, ↓reduceIte])
    (fun hs hn => by simp only [hs, ↓reduceIte, hn]) fun finalPoly p17 hs _ hl17 h17 => ?_
  simp only [hs, ↓reduceIte, h17]
  have hbw : batchWidths32 (ofKey k) active (activeIndices active) = k.compactShape.batchWidths active := by
    rw [← activeIndices32_eq active]
    exact batchWidths32_eq k hsmall active hactSz
  rw [hbw]
  have hnq : k.compactShape.numQueries = k.params.numQueries := rfl
  rw [hnq]
  refine decAt_step (readInputOpenings32_decAt bs k.params.numQueries _ hl17) (fun h => by rw [h]) fun inputs p18 _ hl18 h18 => ?_
  rw [h18]; dsimp only
  refine decAt_step (readCommitSteps32_decAt bs k.params.numQueries arities hl18) (fun h => by rw [h]) fun steps p19 _ hl19 h19 => ?_
  rw [h19]; dsimp only
  exact decAt_pure (emb := ofProof) hl19
    { active, stage1Commit := s1c, stage2Commit := s2c, quotientCommit := qc,
      intermediateAccumulators := accs, logDegrees,
      quotientOpened := qo, preprocessedOpened := po, stage1Opened := s1o, stage2Opened := s2o,
      openingProof := {
        commitPhaseCommits := commits, commitPowWitnesses := pows,
        inputOpenings := inputs, commitPhaseOpenings := steps,
        finalPoly, queryPowWitness := qpow
      } }

private theorem readCompactProof32_eq (k : Key) (hsmall : KeySmall k) (bs : ByteArray) :
    readCompactProof32 (ofKey k) bs =
      (Decoder.run (Wire.compactProof k.compactShape Wire.prunedHashes Wire.prunedHashes) bs).map ofProof := by
  have hrun := decAt_run ofProof bs (readCompactProof32_decAt k hsmall bs)
  have heq : readCompactProof32 (ofKey k) bs = finishDec bs (match readU8 bs 0 with
      | none => none
      | some (ver, p1) =>
        if ver != 1 || k.params.capHeight != 0 then none else
        match readActiveBits32 bs p1 (ofKey k).circuits.size with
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
          match readOodRound32 bs (stage1Shapes32 (ofKey k) act) p7 #[] with
          | none => none
          | some (stage1Opened, p8) =>
          match readOodRound32 bs (stage2Shapes32 (ofKey k) act) p8 #[] with
          | none => none
          | some (stage2Opened, p9) =>
          match readOodRound32 bs (quotientShapes32 (ofKey k) act) p9 #[] with
          | none => none
          | some (quotientOpened, p10) =>
          let prepRes :=
            if (ofKey k).preprocessedCommit.isSome then
              readOodRound32 bs (prepShapesLoop32 (ofKey k) active 0 (ofKey k).circuits.size) p10 #[]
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
          match readInputOpenings32 bs k.params.numQueries (batchWidths32 (ofKey k) active act) p17 #[] with
          | none => none
          | some (inputs, p18) =>
          match readCommitSteps32 bs k.params.numQueries arities 0 arities.size p18
              (Array.emptyWithCapacity arities.size) with
          | none => none
          | some (steps, p19) =>
            some ({
              active, stage1Commit, stage2Commit, quotientCommit,
              intermediateAccumulators := accs, logDegrees,
              quotientOpened, preprocessedOpened, stage1Opened, stage2Opened,
              openingProof := {
                commitPhaseCommits := commits, commitPowWitnesses := pows,
                inputOpenings := inputs, commitPhaseOpenings := steps,
                finalPoly, queryPowWitness := queryPow
              }
            }, p19)) := by
    unfold readCompactProof32
    have hpar : (ofKey k).params = k.params := rfl
    rw [hpar]
    have hite : ∀ {α : Type} (c : Prop) [Decidable c] (t : Option (α × Nat)),
        finishDec bs (if c then none else t) = if c then none else finishDec bs t := by
      intro α c _ t; by_cases h : c <;> simp [h, finishDec]
    cases readU8 bs 0 with | none => rfl | some p1 =>
    rcases p1 with ⟨ver, pos1⟩; dsimp only; rw [hite]; congr 1
    cases readActiveBits32 bs pos1 (ofKey k).circuits.size with | none => rfl | some p2 =>
    rcases p2 with ⟨active, pos2⟩; dsimp only; rw [hite]; congr 1; rw [hite]; congr 1
    cases readManyU8 bs (activeIndices32 active).length pos2 (Array.emptyWithCapacity (activeIndices32 active).length) with | none => rfl | some p3 =>
    rcases p3 with ⟨ld, pos3⟩; dsimp only; rw [hite]; congr 1
    cases readManyE32 bs (activeIndices32 active).length pos3 (Array.emptyWithCapacity (activeIndices32 active).length) with | none => rfl | some p4 =>
    rcases p4 with ⟨accs, pos4⟩; dsimp only
    cases readDigest bs pos4 with | none => rfl | some p5 =>
    rcases p5 with ⟨s1c, pos5⟩; dsimp only
    cases readDigest bs pos5 with | none => rfl | some p6 =>
    rcases p6 with ⟨s2c, pos6⟩; dsimp only
    cases readDigest bs pos6 with | none => rfl | some p7 =>
    rcases p7 with ⟨qc, pos7⟩; dsimp only
    cases readOodRound32 bs (stage1Shapes32 (ofKey k) (activeIndices32 active)) pos7 #[] with | none => rfl | some p8 =>
    rcases p8 with ⟨s1o, pos8⟩; dsimp only
    cases readOodRound32 bs (stage2Shapes32 (ofKey k) (activeIndices32 active)) pos8 #[] with | none => rfl | some p9 =>
    rcases p9 with ⟨s2o, pos9⟩; dsimp only
    cases readOodRound32 bs (quotientShapes32 (ofKey k) (activeIndices32 active)) pos9 #[] with | none => rfl | some p10 =>
    rcases p10 with ⟨qo, pos10⟩; dsimp only
    cases (if (ofKey k).preprocessedCommit.isSome then readOodRound32 bs (prepShapesLoop32 (ofKey k) active 0 (ofKey k).circuits.size) pos10 #[] else some (#[], pos10)) with
    | none => rfl | some p11 =>
    rcases p11 with ⟨po, pos11⟩; dsimp only
    cases readU8 bs pos11 with | none => rfl | some p12 =>
    rcases p12 with ⟨rounds, pos12⟩; dsimp only; rw [hite]; congr 1
    cases readManyU8 bs rounds pos12 (Array.emptyWithCapacity rounds) with | none => rfl | some p13 =>
    rcases p13 with ⟨arities, pos13⟩; dsimp only; rw [hite]; congr 1; rw [hite]; congr 1
    cases readManyDigest bs rounds pos13 (Array.emptyWithCapacity rounds) with | none => rfl | some p14 =>
    rcases p14 with ⟨commits, pos14⟩; dsimp only; rw [hite]; congr 1
    cases readManyF32 bs rounds pos14 (Array.emptyWithCapacity rounds) with | none => rfl | some p15 =>
    rcases p15 with ⟨pows, pos15⟩; dsimp only
    cases readF32 bs pos15 with | none => rfl | some p16 =>
    rcases p16 with ⟨qpow, pos16⟩; dsimp only; rw [hite]; congr 1
    cases readManyE32 bs (2 ^ k.params.logFinalPolyLen) pos16 (Array.emptyWithCapacity (2 ^ k.params.logFinalPolyLen)) with | none => rfl | some p17 =>
    rcases p17 with ⟨fp, pos17⟩; dsimp only
    cases readInputOpenings32 bs k.params.numQueries (batchWidths32 (ofKey k) active (activeIndices32 active)) pos17 #[] with | none => rfl | some p18 =>
    rcases p18 with ⟨inputs, pos18⟩; dsimp only
    cases readCommitSteps32 bs k.params.numQueries arities 0 arities.size pos18 (Array.emptyWithCapacity arities.size) with
    | none => rfl | some p19 => rcases p19 with ⟨steps, pos19⟩; rfl
  rw [heq]; exact hrun

/-! ### Canonical Re-Encoder Equivalence -/

private theorem f32_pushBytes_toList (buf : ByteArray) (a : Goldilocks) :
    (F32.pushBytes buf (ofG a)).data.toList = buf.data.toList ++ encFelt a := by
  unfold F32.pushBytes ofG encFelt
  have h1 : (a.val.toUInt32).toNat = a.val.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 a.val
  have h2 : ((a.val >>> 32).toUInt32).toNat = a.val.toNat / 2 ^ 32 := by
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    have hv := a.val.toNat_lt
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
  have hl : a.val.toUInt32 = UInt32.ofNat a.val.toNat := by
    apply UInt32.toNat_inj.mp; rw [h1, uint32_ofNat_toNat_eq]
  have hh : (a.val >>> 32).toUInt32 = UInt32.ofNat (a.val.toNat >>> 32) := by
    apply UInt32.toNat_inj.mp; rw [h2, uint32_ofNat_toNat_eq, Nat.shiftRight_eq_div_pow]
    have hv := a.val.toNat_lt; rw [Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hl, hh]
  exact pushU64Nat_toList buf a.val.toNat

private theorem e32_pushBytes_toList (buf : ByteArray) (e : GoldilocksExt3) :
    (E32.pushBytes buf (ofE e)).data.toList = buf.data.toList ++ encExt3 e := by
  unfold E32.pushBytes ofE encExt3
  rw [f32_pushBytes_toList, f32_pushBytes_toList, f32_pushBytes_toList]
  simp only [List.append_assoc]

private theorem packActiveByte_eq (active : Array Bool) (base : Nat) :
    ∀ (rem i acc : Nat),
      packActiveByte active base i rem acc =
        acc + (((active.toList.drop (base + i)).take rem).zipIdx i |>.map fun (b, k) => if b then 2 ^ k else 0).sum
  | 0, _, acc => by simp [packActiveByte]
  | rem + 1, i, acc => by
    unfold packActiveByte
    by_cases h : base + i < active.size
    · have hL : base + i < active.toList.length := by simpa using h
      simp only [h, ↓reduceIte]
      rw [List.drop_eq_getElem_cons hL, List.take_succ_cons, List.zipIdx_cons, List.map_cons, List.sum_cons,
        array_getD_lt _ _ h, Array.getElem_toList]
      have ih := packActiveByte_eq active base rem (i + 1) (if active[base + i] then acc + 2 ^ i else acc)
      have hadd : base + i + 1 = base + (i + 1) := by omega
      rw [hadd, ih]
      cases active[base + i] <;> simp <;> omega
    · have hge : active.toList.length ≤ base + i := by rw [Array.length_toList]; omega
      simp only [h, ↓reduceIte, List.drop_eq_nil_of_le hge, List.take_nil, List.zipIdx_nil,
        List.map_nil, List.sum_nil, Nat.add_zero]

private theorem pushActiveLoop_toList (active : Array Bool) :
    ∀ (rem j : Nat) (buf : ByteArray),
      (pushActiveLoop active j rem buf).data.toList =
        buf.data.toList ++ (List.range' j rem 1).map (fun k => encActiveByte ((active.toList.drop (8 * k)).take 8))
  | 0, _, buf => by simp [pushActiveLoop]
  | rem + 1, j, buf => by
    unfold pushActiveLoop
    rw [List.range'_succ, List.map_cons, pushActiveLoop_toList active rem (j + 1), pushU8_toList,
      packActiveByte_eq active (8 * j) 8 0 0, Nat.add_zero, Nat.zero_add]
    simp only [encActiveByte, List.append_assoc, List.singleton_append]

private theorem pushU8ArrayLoop_toList (xs : Array Nat) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushU8ArrayLoop xs i rem buf).data.toList = buf.data.toList ++ (xs.toList.drop i).flatMap encU8
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushU8ArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushU8ArrayLoop
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushU8ArrayLoop_toList xs rem (i + 1) _ (by omega), pushU8_toList, List.append_assoc]; rfl

private theorem pushF32ArrayLoop_toList (xs : Array Goldilocks) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushF32ArrayLoop (xs.map ofG) i rem buf).data.toList = buf.data.toList ++ (xs.toList.drop i).flatMap encFelt
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushF32ArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushF32ArrayLoop
    have hi : i < xs.size := by omega
    have hiM : i < (xs.map ofG).size := by simpa using hi
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushF32ArrayLoop_toList xs rem (i + 1) _ (by omega), f32_pushBytes_toList, List.append_assoc]

private theorem pushE32ArrayLoop_toList (xs : Array GoldilocksExt3) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushE32ArrayLoop (xs.map ofE) i rem buf).data.toList = buf.data.toList ++ (xs.toList.drop i).flatMap encExt3
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushE32ArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushE32ArrayLoop
    have hi : i < xs.size := by omega
    have hiM : i < (xs.map ofE).size := by simpa using hi
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushE32ArrayLoop_toList xs rem (i + 1) _ (by omega), e32_pushBytes_toList, List.append_assoc]

private theorem pushDigestArrayLoop_toList (xs : Array Digest) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = xs.size →
      (pushDigestArrayLoop xs i rem buf).data.toList = buf.data.toList ++ (xs.toList.drop i).flatMap encDigest
  | 0, i, buf, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushDigestArrayLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushDigestArrayLoop
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushDigestArrayLoop_toList xs rem (i + 1) _ (by omega), pushDigest_toList, List.append_assoc]

private theorem pushE32MatLoop_toList (mat : Array (Array GoldilocksExt3)) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = mat.size →
      (pushE32MatLoop (mat.map (Array.map ofE)) i rem buf).data.toList =
        buf.data.toList ++ (mat.toList.drop i).flatMap (encMany encExt3)
  | 0, i, buf, h => by
    have hge : mat.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushE32MatLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushE32MatLoop
    have hi : i < mat.size := by omega
    have hiM : i < (mat.map (Array.map ofE)).size := by simpa using hi
    have hiL : i < mat.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList, Array.size_map]
    rw [pushE32MatLoop_toList mat rem (i + 1) _ (by omega),
      pushE32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, List.append_assoc]
    rfl

private theorem pushOodRoundLoop_toList (r : Array (Array (Array GoldilocksExt3))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = r.size →
      (pushOodRoundLoop (r.map ofMatE) i rem buf).data.toList =
        buf.data.toList ++ (r.toList.drop i).flatMap (encMany (encMany encExt3))
  | 0, i, buf, h => by
    have hge : r.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushOodRoundLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushOodRoundLoop
    have hi : i < r.size := by omega
    have hiM : i < (r.map ofMatE).size := by simpa using hi
    have hiL : i < r.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofMatE]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList, Array.size_map]
    rw [pushOodRoundLoop_toList r rem (i + 1) _ (by omega),
      pushE32MatLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, List.append_assoc]
    rfl

private theorem pushF32MatLoop_toList (mat : Array (Array Goldilocks)) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = mat.size →
      (pushF32MatLoop (mat.map (Array.map ofG)) i rem buf).data.toList =
        buf.data.toList ++ (mat.toList.drop i).flatMap (encMany encFelt)
  | 0, i, buf, h => by
    have hge : mat.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushF32MatLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushF32MatLoop
    have hi : i < mat.size := by omega
    have hiM : i < (mat.map (Array.map ofG)).size := by simpa using hi
    have hiL : i < mat.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList, Array.size_map]
    rw [pushF32MatLoop_toList mat rem (i + 1) _ (by omega),
      pushF32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, List.append_assoc]
    rfl

private theorem pushF32CubeLoop_toList (cube : Array (Array (Array Goldilocks))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = cube.size →
      (pushF32CubeLoop (cube.map ofMatF) i rem buf).data.toList =
        buf.data.toList ++ (cube.toList.drop i).flatMap (encMany (encMany encFelt))
  | 0, i, buf, h => by
    have hge : cube.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushF32CubeLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushF32CubeLoop
    have hi : i < cube.size := by omega
    have hiM : i < (cube.map ofMatF).size := by simpa using hi
    have hiL : i < cube.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofMatF]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList, Array.size_map]
    rw [pushF32CubeLoop_toList cube rem (i + 1) _ (by omega),
      pushF32MatLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, List.append_assoc]
    rfl

private theorem pushPruned32_toList (buf : ByteArray) (p : PrunedPaths Digest) :
    (pushPruned32 buf p).data.toList = buf.data.toList ++ encPrunedHashes p := by
  unfold pushPruned32 encPrunedHashes
  rw [pushDigestArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero, pushU32_toList, List.append_assoc]
  rfl

private theorem pushStepAritiesLoop_toList (steps : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = steps.size →
      (pushStepAritiesLoop (steps.map ofCommitPhaseStep) i rem buf).data.toList =
        buf.data.toList ++ (steps.toList.drop i).flatMap (fun s => encU8 s.logArity)
  | 0, i, buf, h => by
    have hge : steps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushStepAritiesLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushStepAritiesLoop
    have hi : i < steps.size := by omega
    have hiM : i < (steps.map ofCommitPhaseStep).size := by simpa using hi
    have hiL : i < steps.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushStepAritiesLoop_toList steps rem (i + 1) _ (by omega), pushU8_toList, List.append_assoc]
    rfl

private theorem pushInputOpeningsLoop_toList (ops : Array (BatchOpening Goldilocks (PrunedPaths Digest))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = ops.size →
      (pushInputOpeningsLoop (ops.map ofBatchOpening) i rem buf).data.toList =
        buf.data.toList ++ (ops.toList.drop i).flatMap (fun o =>
          encMany (encMany (encMany encFelt)) o.openedValues ++ encPrunedHashes o.openingProof)
  | 0, i, buf, h => by
    have hge : ops.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushInputOpeningsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushInputOpeningsLoop
    have hi : i < ops.size := by omega
    have hiM : i < (ops.map ofBatchOpening).size := by simpa using hi
    have hiL : i < ops.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushInputOpeningsLoop_toList ops rem (i + 1) _ (by omega)]
    dsimp only [ofBatchOpening]
    rw [pushPruned32_toList]
    simp only [Array.size_map]
    rw [pushF32CubeLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero]
    simp only [encMany, List.append_assoc]

private theorem pushCommitStepsLoop_toList (steps : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) :
    ∀ (rem i : Nat) (buf : ByteArray), i + rem = steps.size →
      (pushCommitStepsLoop (steps.map ofCommitPhaseStep) i rem buf).data.toList =
        buf.data.toList ++ (steps.toList.drop i).flatMap (fun s =>
          encMany (encMany encExt3) s.siblingValues ++ encPrunedHashes s.openingProof)
  | 0, i, buf, h => by
    have hge : steps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushCommitStepsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold pushCommitStepsLoop
    have hi : i < steps.size := by omega
    have hiM : i < (steps.map ofCommitPhaseStep).size := by simpa using hi
    have hiL : i < steps.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons]
    simp only [Array.getElem_toList]
    rw [pushCommitStepsLoop_toList steps rem (i + 1) _ (by omega)]
    dsimp only [ofCommitPhaseStep]
    rw [pushPruned32_toList]
    simp only [Array.size_map]
    rw [pushE32MatLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero]
    simp only [encMany, List.append_assoc]

private theorem encodeCompactV6_32_eq (p : ShardProof) :
    (encodeCompactV6_32 (ofProof p)).data.toList =
      encCompactProof encPrunedHashes encPrunedHashes p := by
  unfold encodeCompactV6_32 encCompactProof
  dsimp only [ofProof, ofFriProof]
  simp only [Array.size_map]
  rw [pushCommitStepsLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushInputOpeningsLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushE32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    f32_pushBytes_toList,
    pushF32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushDigestArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushStepAritiesLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushU8_toList,
    pushOodRoundLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushOodRoundLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushOodRoundLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushOodRoundLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushDigest_toList, pushDigest_toList, pushDigest_toList,
    pushE32ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushU8ArrayLoop_toList _ _ 0 _ (Nat.zero_add _), List.drop_zero,
    pushActiveLoop_toList, pushU8_toList, emptyWithCapacity_eq_empty]
  have hem : ByteArray.empty.data.toList = [] := rfl
  rw [hem, List.nil_append]
  simp only [compactVersion, encActive, encRound, encMany, encU8, encLE, List.range_eq_range',
    List.append_assoc]

private theorem decodeCompactV6_32_eq (k : Key) (hsmall : KeySmall k) (bs : ByteArray) :
    decodeCompactV6_32 (ofKey k) bs = (decodeCompactV6 k.compactShape bs).map ofProof := by
  unfold decodeCompactV6_32 decodeCompactV6 decodeCompactWith
  rw [readCompactProof32_eq k hsmall bs]
  cases Decoder.run (Wire.compactProof k.compactShape Wire.prunedHashes Wire.prunedHashes) bs with
  | none => rfl
  | some p =>
    dsimp only [Option.map_some]
    rw [bytesEq_eq, encodeCompactV6_32_eq]
    cases (encCompactProof encPrunedHashes encPrunedHashes p == bs.data.toList) <;> rfl

/-! ### 10.8 Monomorphic Pruned Merkle Multi-Openings (`F32` & `E32`) -/

private theorem dimsMaxLogHeight_eq (dims : List Dimensions) :
    dimsMaxLogHeight dims = Merkle.maxLogHeight dims := by
  induction dims with
  | nil => rfl
  | cons d ds ih => unfold dimsMaxLogHeight Merkle.maxLogHeight; rw [ih]

private theorem dimsHasHeight_eq (h : Nat) (dims : List Dimensions) :
    dimsHasHeight h dims = Merkle.hasHeight dims h := by
  induction dims with
  | nil => rfl
  | cons d ds ih =>
    unfold dimsHasHeight Merkle.hasHeight
    rw [List.any_cons]
    by_cases he : d.logHeight = h
    · simp [he]
    · have hb : (d.logHeight == h) = false := beq_false_of_ne he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, he, decide_false, Bool.false_or]
      exact ih

private theorem merkleParent32_base_eq (index : Nat) (d s : Digest) :
    merkleParent32 index d s = Merkle.parent (baseHasherSep .v6Batch) index d s := by
  unfold merkleParent32 Merkle.parent baseHasherSep
  dsimp only
  by_cases h : index % 2 = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]; exact b3CompressMerklePair_eq d s
  · have hb : (index % 2 == 0) = false := beq_false_of_ne h
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]; exact b3CompressMerklePair_eq s d

private theorem merkleParent32_ext3_eq (index : Nat) (d s : Digest) :
    merkleParent32 index d s = Merkle.parent (ext3HasherSep .v6Batch) index d s := by
  unfold merkleParent32 Merkle.parent ext3HasherSep
  dsimp only
  by_cases h : index % 2 = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]; exact b3CompressMerklePair_eq d s
  · have hb : (index % 2 == 0) = false := beq_false_of_ne h
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]; exact b3CompressMerklePair_eq s d

private theorem addSibling32_eq (sib : Digest) (below : List (Nat × List Digest)) :
    addSibling32 sib below = Pruned.addSibling sib below := by
  induction below with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨idx, path⟩
    unfold addSibling32 Pruned.addSibling
    rw [List.map_cons, ← Pruned.addSibling, ih]

private theorem lookupPath32_eq (key : Nat) (xs : List (Nat × List Digest)) :
    lookupPath32 key xs = xs.lookup key := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, path⟩
    unfold lookupPath32 List.lookup
    by_cases h : k = key
    · subst h; simp
    · have h1 : (k == key) = false := beq_false_of_ne h
      have h2 : (key == k) = false := beq_false_of_ne (Ne.symm h)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Generic insertion sort on `Nat`-keyed pairs, proved equal to `List.mergeSort (·.1 ≤ ·.1)`. -/
private def insertKey {α : Type} (x : Nat × α) : List (Nat × α) → List (Nat × α)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertKey x ys

private def insertSortKey {α : Type} : List (Nat × α) → List (Nat × α)
  | [] => []
  | x :: xs => insertKey x (insertSortKey xs)

private theorem insertKey_append {α : Type} (a : Nat × α) :
    ∀ (l1 l2 : List (Nat × α)),
      (∀ b ∈ l1, ¬ (a.1 ≤ b.1)) →
      (∀ c ∈ l2, a.1 ≤ c.1) →
      insertKey a (l1 ++ l2) = l1 ++ a :: l2
  | [], [], _, _ => rfl
  | [], c :: cs, _, h2 => by
    have hc : a.1 ≤ c.1 := h2 c List.mem_cons_self
    simp [insertKey, hc]
  | b :: bs, l2, h1, h2 => by
    have hb : ¬ (a.1 ≤ b.1) := h1 b List.mem_cons_self
    simp only [List.cons_append, insertKey, hb, ↓reduceIte]
    rw [insertKey_append a bs l2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h2]

private theorem insertSortKey_eq_mergeSort {α : Type} (l : List (Nat × α)) :
    insertSortKey l = l.mergeSort (fun a b => decide (a.1 ≤ b.1)) := by
  let le : (Nat × α) → (Nat × α) → Bool := fun a b => decide (a.1 ≤ b.1)
  have htrans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c h1 h2; simp only [le, decide_eq_true_eq] at h1 h2 ⊢; omega
  have htotal : ∀ a b, (le a b || le b a) = true := by
    intro a b; simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega
  induction l with
  | nil => simp [insertSortKey]
  | cons a xs ih =>
    unfold insertSortKey
    rw [ih]
    obtain ⟨l1, l2, h1, h2, h3⟩ := List.mergeSort_cons htrans htotal a xs
    have hpw : (List.mergeSort (a :: xs) le).Pairwise (fun x y => le x y = true) :=
      List.pairwise_mergeSort htrans htotal (a :: xs)
    rw [h1, List.pairwise_append] at hpw
    have hge : ∀ c ∈ l2, a.1 ≤ c.1 := by
      intro c hc
      have hrel := (List.pairwise_cons.mp hpw.2.1).1 c hc
      simpa [le] using hrel
    have hlt : ∀ b ∈ l1, ¬ (a.1 ≤ b.1) := by
      intro b hb
      have hne := h3 b hb
      simp only [le, Bool.not_eq_true', decide_eq_false_iff_not] at hne
      exact hne
    change insertKey a (List.mergeSort xs le) = List.mergeSort (a :: xs) le
    rw [h2, h1]
    exact insertKey_append a l1 l2 hlt hge

private def eraseRepsKeyAux {α : Type} (prev : Nat) : List (Nat × α) → List (Nat × α)
  | [] => []
  | y :: ys => if prev == y.1 then eraseRepsKeyAux y.1 ys else y :: eraseRepsKeyAux y.1 ys

private def eraseRepsKey {α : Type} : List (Nat × α) → List (Nat × α)
  | [] => []
  | x :: xs => x :: eraseRepsKeyAux x.1 xs

private theorem eraseRepsBy_loop_eq {α : Type} :
    ∀ (xs : List (Nat × α)) (a : Nat × α) (acc : List (Nat × α)),
      List.eraseRepsBy.loop (fun p q => p.1 == q.1) a xs acc =
        acc.reverse ++ a :: eraseRepsKeyAux a.1 xs
  | [], a, acc => by simp [List.eraseRepsBy.loop, eraseRepsKeyAux]
  | y :: ys, a, acc => by
    unfold List.eraseRepsBy.loop eraseRepsKeyAux
    by_cases h : a.1 = y.1
    · have hb : (a.1 == y.1) = true := beq_iff_eq.mpr h
      simp only [hb, ↓reduceIte]
      rw [eraseRepsBy_loop_eq ys a acc, h]
    · have hb : (a.1 == y.1) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [eraseRepsBy_loop_eq ys y (a :: acc), List.reverse_cons, List.append_assoc,
        List.singleton_append]

private theorem eraseRepsKey_eq {α : Type} (xs : List (Nat × α)) :
    eraseRepsKey xs = xs.eraseRepsBy (fun a b => a.1 == b.1) := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    unfold eraseRepsKey List.eraseRepsBy
    dsimp only
    rw [eraseRepsBy_loop_eq rest a [], List.reverse_nil, List.nil_append]

private theorem map_insertKey {α β : Type} (f : α → β) (x : Nat × α) :
    ∀ (xs : List (Nat × α)),
      insertKey (x.1, f x.2) (xs.map fun p => (p.1, f p.2)) =
        (insertKey x xs).map fun p => (p.1, f p.2)
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons]
    unfold insertKey
    by_cases h : x.1 ≤ y.1
    · simp [h]
    · simp only [h, ↓reduceIte, List.map_cons]
      rw [map_insertKey f x ys]

private theorem map_insertSortKey {α β : Type} (f : α → β) :
    ∀ (xs : List (Nat × α)),
      insertSortKey (xs.map fun p => (p.1, f p.2)) =
        (insertSortKey xs).map fun p => (p.1, f p.2)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons]
    unfold insertSortKey
    rw [map_insertSortKey f xs]
    exact map_insertKey f x (insertSortKey xs)

private theorem map_eraseRepsKeyAux {α β : Type} (f : α → β) :
    ∀ (prev : Nat) (xs : List (Nat × α)),
      eraseRepsKeyAux prev (xs.map fun p => (p.1, f p.2)) =
        (eraseRepsKeyAux prev xs).map fun p => (p.1, f p.2)
  | _, [] => rfl
  | prev, y :: ys => by
    simp only [List.map_cons]
    unfold eraseRepsKeyAux
    by_cases h : prev == y.1
    · simp only [h, ↓reduceIte]; exact map_eraseRepsKeyAux f y.1 ys
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      rw [map_eraseRepsKeyAux f y.1 ys]

private theorem map_eraseRepsKey {α β : Type} (f : α → β) :
    ∀ (xs : List (Nat × α)),
      eraseRepsKey (xs.map fun p => (p.1, f p.2)) =
        (eraseRepsKey xs).map fun p => (p.1, f p.2)
  | [] => rfl
  | x :: xs => by
    simp only [eraseRepsKey, List.map_cons, map_eraseRepsKeyAux]

private theorem array_mapM_option_eq_some {α β : Type} (f : α → Option β) (xs : Array α) :
    ∀ (ys : Array β),
      xs.mapM f = some ys ↔
        ys.size = xs.size ∧ ∀ i (hi : i < xs.size), f xs[i] = ys[i]? := by
  intro ys
  rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList]
  have hgen : ∀ (l : List α) (acc : Array β) (out : Array β),
      l.foldlM (fun a x => a.push <$> f x) acc = some out ↔
        ∃ tail : List β, out.toList = acc.toList ++ tail ∧ tail.length = l.length ∧
          ∀ k (hk : k < l.length), f l[k] = tail[k]? := by
    intro l
    induction l with
    | nil =>
      intro acc out
      simp only [List.foldlM_nil, pure, Option.some.injEq, List.length_nil]
      constructor
      · intro h; subst h; exact ⟨[], by simp, rfl, fun k hk => by omega⟩
      · rintro ⟨tail, hout, hlen, _⟩
        have ht : tail = [] := List.eq_nil_of_length_eq_zero hlen
        subst ht; simp only [List.append_nil] at hout; exact Array.toList_inj.mp hout.symm
    | cons x xs ih =>
      intro acc out
      rw [List.foldlM_cons]
      cases hfx : f x with
      | none =>
        have hstep : (acc.push <$> (none : Option β)) = none := rfl
        rw [hstep]
        simp only [bind, Option.bind]
        constructor
        · intro h; cases h
        · rintro ⟨tail, _, hlen, hall⟩
          have h0 := hall 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          rw [hfx] at h0
          cases tail with
          | nil => simp at hlen
          | cons _ _ => simp at h0
      | some y =>
        have hstep : (acc.push <$> (some y : Option β)) = some (acc.push y) := rfl
        rw [hstep]
        simp only [bind, Option.bind]
        rw [ih (acc.push y) out]
        constructor
        · rintro ⟨tail, hout, hlen, hall⟩
          refine ⟨y :: tail, ?_, by simp [hlen], fun k hk => ?_⟩
          · simpa [Array.toList_push, List.append_assoc] using hout
          · cases k with
            | zero => simpa using hfx
            | succ k => simpa using hall k (by simpa using hk)
        · rintro ⟨tail, hout, hlen, hall⟩
          cases tail with
          | nil => simp at hlen
          | cons y' tail' =>
            have h0 := hall 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem?_cons_zero, hfx, Option.some.injEq] at h0
            subst h0
            refine ⟨tail', ?_, by simpa using hlen, fun k hk => ?_⟩
            · simpa [Array.toList_push, List.append_assoc] using hout
            · exact hall (k + 1) (by simpa using hk)
  rw [hgen xs.toList #[] ys]
  simp only [List.nil_append, Array.length_toList]
  constructor
  · rintro ⟨tail, hys, hlen, hall⟩
    have hsz : ys.size = xs.size := by rw [← Array.length_toList, hys, hlen]
    refine ⟨hsz, fun i hi => ?_⟩
    have h := hall i hi
    simp only [Array.getElem_toList] at h
    rw [h, ← Array.getElem?_toList, hys]
  · intro ⟨hsz, hall⟩
    refine ⟨ys.toList, rfl, by rw [Array.length_toList]; exact hsz, fun i hi => ?_⟩
    rw [Array.getElem?_toList]
    exact hall i hi

private theorem array_mapM_option_isSome {α β : Type} (f : α → Option β) (xs : Array α) :
    (xs.mapM f).isSome ↔ ∀ i (hi : i < xs.size), (f xs[i]).isSome := by
  rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList]
  have hgen : ∀ (l : List α) (acc : Array β),
      (l.foldlM (fun a x => a.push <$> f x) acc).isSome ↔
        ∀ x ∈ l, (f x).isSome := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldlM_cons]
      simp only [List.mem_cons]
      cases hfx : f x with
      | none =>
        have hstep : (acc.push <$> (none : Option β)) = none := rfl
        rw [hstep]
        simp only [bind, Option.bind, Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hall
        have h0 := hall x (Or.inl rfl)
        rw [hfx] at h0; cases h0
      | some y =>
        have hstep : (acc.push <$> (some y : Option β)) = some (acc.push y) := rfl
        rw [hstep]
        simp only [bind, Option.bind]
        rw [ih (acc.push y)]
        constructor
        · intro h z hz
          rcases hz with rfl | hz
          · simp [hfx]
          · exact h z hz
        · intro h z hz; exact h z (Or.inr hz)
  rw [hgen xs.toList #[]]
  constructor
  · intro h i hi; exact h xs[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hx)
    exact h i hi

/-! #### `F32` Input MMCS -/

private def ofNodeF32 (n : Pruned.Node Goldilocks Digest) : PrunedNodeF32 where
  index := n.index
  digest := n.digest
  rows := n.rows.map (Array.map ofG)
  below := n.below

private theorem widthsMatchF32_eq :
    ∀ (dims : List Dimensions) (rows : List (Array Goldilocks)),
      widthsMatchF32 dims (rows.map (Array.map ofG)) = Merkle.widthsMatch dims rows
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | d :: dims, row :: rows => by
    simp only [List.map_cons, widthsMatchF32, Merkle.widthsMatch, Array.size_map]
    rw [widthsMatchF32_eq dims rows]

private theorem pushF32s_toList (row : Array F32) :
    ∀ (rem i : Nat) (acc : Array F32), i + rem = row.size →
      (pushGroupRowsF32.pushF32s row i rem acc).toList = acc.toList ++ row.toList.drop i
  | 0, i, acc, h => by
    have hge : row.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushGroupRowsF32.pushF32s, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold pushGroupRowsF32.pushF32s
    have hi : i < row.size := by omega
    have hiL : i < row.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [pushF32s_toList row rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL]
    simp only [Array.toList_push, Array.getElem_toList, List.append_assoc, List.singleton_append]

private theorem pushGroupRowsF32_toList :
    ∀ (dims : List Dimensions) (rows : List (Array Goldilocks)) (h : Nat) (acc : Array F32),
      (pushGroupRowsF32 dims (rows.map (Array.map ofG)) h acc).toList =
        acc.toList ++ (Merkle.groupRows dims rows h).map ofG
  | [], [], _, acc => by simp [pushGroupRowsF32, Merkle.groupRows]
  | [], _ :: _, _, acc => by simp [pushGroupRowsF32, Merkle.groupRows]
  | _ :: _, [], _, acc => by simp [pushGroupRowsF32, Merkle.groupRows]
  | d :: dims, row :: rows, h, acc => by
    simp only [List.map_cons, pushGroupRowsF32, Merkle.groupRows]
    by_cases he : d.logHeight = h
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      rw [pushGroupRowsF32_toList dims rows h _, pushF32s_toList _ _ 0 _ (Nat.zero_add _),
        List.drop_zero, Array.toList_map, List.map_append, List.append_assoc]
    · have hb : (d.logHeight == h) = false := beq_false_of_ne he
      simp only [he, hb, Bool.false_eq_true, ↓reduceIte]
      exact pushGroupRowsF32_toList dims rows h acc

private theorem groupDigestF32_eq (dims : List Dimensions) (rows : List (Array Goldilocks)) (h : Nat) :
    groupDigestF32 dims (rows.map (Array.map ofG)) h =
      Merkle.groupDigest (baseHasherSep .v6Batch) dims rows h := by
  unfold groupDigestF32 Merkle.groupDigest
  have harr : pushGroupRowsF32 dims (rows.map (Array.map ofG)) h #[] =
      (Merkle.groupRows dims rows h).toArray.map ofG := by
    apply Array.toList_inj.mp
    rw [pushGroupRowsF32_toList, Array.toList_empty, List.nil_append, Array.toList_map,
      List.toList_toArray]
  rw [harr]
  exact b3HashLeafF32_eq _

private theorem injectF32_eq (dims : List Dimensions) (rows : List (Array Goldilocks)) (h : Nat)
    (d : Digest) :
    injectF32 dims (rows.map (Array.map ofG)) h d =
      Merkle.inject (baseHasherSep .v6Batch) dims rows h d := by
  unfold injectF32 Merkle.inject
  rw [dimsHasHeight_eq]
  by_cases hh : Merkle.hasHeight dims h = true
  · simp only [hh, ↓reduceIte, groupDigestF32_eq]; exact b3CompressMerklePair_eq _ _
  · simp [hh]

private theorem climbF32_eq (dims : List Dimensions) (rows : List (Array Goldilocks)) :
    ∀ (path : List Digest) (h index : Nat) (d : Digest),
      climbF32 dims (rows.map (Array.map ofG)) h index d path =
        Merkle.climb (baseHasherSep .v6Batch) dims rows h index d path
  | [], _, _, _ => rfl
  | sib :: path, h, index, d => by
    unfold climbF32 Merkle.climb
    rw [merkleParent32_base_eq, injectF32_eq]
    exact climbF32_eq dims rows path (h - 1) (index / 2) _

private theorem sortQueriesF32_eq (xs : List (Nat × List (Array F32))) :
    sortQueriesF32 xs = insertSortKey xs := by
  have hins : ∀ x ys, insertQueryF32 x ys = insertKey x ys := by
    intro x ys; induction ys with
    | nil => rfl
    | cons y ys ih => unfold insertQueryF32 insertKey; rw [ih]
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold sortQueriesF32 insertSortKey; rw [ih, hins]

private theorem eraseRepsF32_eq (xs : List (Nat × List (Array F32))) :
    eraseRepsF32 xs = eraseRepsKey xs := by
  have haux : ∀ p ys, eraseRepsF32.eraseRepsF32Aux p ys = eraseRepsKeyAux p ys := by
    intro p ys; induction ys generalizing p with
    | nil => rfl
    | cons y ys ih => unfold eraseRepsF32.eraseRepsF32Aux eraseRepsKeyAux; rw [ih]
  cases xs with
  | nil => rfl
  | cons x xs => unfold eraseRepsF32 eraseRepsKey; dsimp only; rw [haux]

private theorem makeLeavesF32_eq (dims : List Dimensions) (top : Nat)
    (qs : List (Nat × List (Array Goldilocks))) :
    makeLeavesF32 dims top (eraseRepsF32 (sortQueriesF32 (qs.map fun p => (p.1, p.2.map (Array.map ofG))))) =
      (Pruned.leaves (baseHasherSep .v6Batch) dims top qs).map ofNodeF32 := by
  rw [sortQueriesF32_eq, eraseRepsF32_eq, map_insertSortKey, map_eraseRepsKey,
    insertSortKey_eq_mergeSort, eraseRepsKey_eq]
  unfold Pruned.leaves
  dsimp only
  generalize (qs.mergeSort (fun a b => decide (a.1 ≤ b.1))).eraseRepsBy (fun a b => a.1 == b.1) = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rcases y with ⟨idx, rows⟩
    simp only [List.map_cons, makeLeavesF32, ofNodeF32, groupDigestF32_eq]
    rw [ih]

private theorem zipQueriesF32_eq (indices : Array Nat) (openedRows : Array (Array (Array Goldilocks))) :
    ∀ (rem q : Nat), q + rem = indices.size → openedRows.size = indices.size →
      zipQueriesF32 indices (openedRows.map ofMatF) q rem =
        ((indices.toList.zip (openedRows.toList.map (·.toList))).drop q).map
          fun p => (p.1, p.2.map (Array.map ofG))
  | 0, q, hq, hsz => by
    have hge : (indices.toList.zip (openedRows.toList.map (·.toList))).length ≤ q := by
      simp [Array.length_toList, hsz]; omega
    simp [zipQueriesF32, List.drop_eq_nil_of_le hge]
  | rem + 1, q, hq, hsz => by
    unfold zipQueriesF32
    have hq1 : q < indices.size := by omega
    have hq2 : q < openedRows.size := by omega
    have hq2M : q < (openedRows.map ofMatF).size := by simpa using hq2
    simp only [hq1, hq2M, ↓reduceDIte, Array.getElem_map, ofMatF, arrayToListF32Rows_eq]
    rw [zipQueriesF32_eq indices openedRows rem (q + 1) (by omega) hsz]
    have hqL : q < (indices.toList.zip (openedRows.toList.map (·.toList))).length := by
      simp [Array.length_toList, hsz]; exact hq1
    rw [List.drop_eq_getElem_cons hqL, List.map_cons]
    simp only [List.getElem_zip, List.getElem_map, Array.getElem_toList, Array.toList_map]

private theorem parentNodeF32_eq (dims : List Dimensions) (h : Nat)
    (node : Pruned.Node Goldilocks Digest) (sib : Digest) (belowSib : List (Nat × List Digest)) :
    parentNodeF32 dims h (ofNodeF32 node) sib belowSib =
      ofNodeF32 (node.parent (baseHasherSep .v6Batch) dims h sib belowSib) := by
  unfold parentNodeF32 Pruned.Node.parent ofNodeF32
  dsimp only
  rw [merkleParent32_base_eq, injectF32_eq, addSibling32_eq]

private theorem ascendF32Fuel_eq (dims : List Dimensions) (h : Nat) :
    ∀ (fuel : Nat) (nodes : List (Pruned.Node Goldilocks Digest)) (supplied : List Digest),
      nodes.length ≤ fuel →
      ascendF32Fuel dims h fuel (nodes.map ofNodeF32) supplied =
        (Pruned.ascend (baseHasherSep .v6Batch) dims h nodes supplied).map
          fun p => (p.1.map ofNodeF32, p.2)
  | _, [], supplied, _ => by simp [ascendF32Fuel, Pruned.ascend]
  | 0, _ :: _, _, hle => by simp at hle
  | fuel + 1, [node], supplied, _ => by
    simp only [List.map_cons, List.map_nil]
    unfold ascendF32Fuel Pruned.ascend
    cases supplied with
    | nil => rfl
    | cons sib sup1 =>
      simp [pure, parentNodeF32_eq]
  | fuel + 1, node :: next :: rest, supplied, hle => by
    simp only [List.map_cons]
    conv => lhs; unfold ascendF32Fuel
    conv => rhs; unfold Pruned.ascend
    dsimp only
    have hidx : (ofNodeF32 node).index = node.index := rfl
    have hidx2 : (ofNodeF32 next).index = next.index := rfl
    have hdig : (ofNodeF32 node).digest = node.digest := rfl
    have hdig2 : (ofNodeF32 next).digest = next.digest := rfl
    have hbel2 : (ofNodeF32 next).below = next.below := rfl
    rw [hidx, hidx2]
    by_cases hpar : node.index / 2 = next.index / 2
    · simp only [hpar, beq_self_eq_true, ↓reduceIte, bind, Option.bind, pure]
      rw [ascendF32Fuel_eq dims h fuel rest supplied (by simp at hle; omega)]
      cases Pruned.ascend (baseHasherSep .v6Batch) dims h rest supplied with
      | none => rfl
      | some ps =>
        rcases ps with ⟨parents, sup'⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_cons,
          List.cons.injEq, and_true, hdig, hdig2, hbel2]
        rw [addSibling32_eq]
        exact parentNodeF32_eq dims h node next.digest _
    · have hb : (node.index / 2 == next.index / 2) = false := beq_false_of_ne hpar
      simp only [hpar, hb, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
      cases supplied with
      | nil => rfl
      | cons sib sup1 =>
        dsimp only
        have hih := ascendF32Fuel_eq dims h fuel (next :: rest) sup1 (by simp at hle; omega)
        simp only [List.map_cons] at hih
        rw [hih]
        cases Pruned.ascend (baseHasherSep .v6Batch) dims h (next :: rest) sup1 with
        | none => rfl
        | some ps =>
          rcases ps with ⟨parents, sup2⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_cons,
            List.cons.injEq, and_true]
          exact parentNodeF32_eq dims h node sib []

private theorem walkF32_eq (dims : List Dimensions) :
    ∀ (h : Nat) (nodes : List (Pruned.Node Goldilocks Digest)) (supplied : List Digest),
      walkF32 dims h (nodes.map ofNodeF32) supplied =
        (Pruned.walk (baseHasherSep .v6Batch) dims h nodes supplied).map
          fun p => (p.1.map ofNodeF32, p.2)
  | 0, _, _ => rfl
  | h + 1, nodes, supplied => by
    unfold walkF32 Pruned.walk
    rw [List.length_map, ascendF32Fuel_eq dims h nodes.length nodes supplied (Nat.le_refl _)]
    cases Pruned.ascend (baseHasherSep .v6Batch) dims h nodes supplied with
    | none => rfl
    | some ps =>
      rcases ps with ⟨parents, sup'⟩
      simp only [Option.map_some, bind, Option.bind]
      exact walkF32_eq dims h parents sup'

private theorem flattenBelowF32_eq (nodes : List (Pruned.Node Goldilocks Digest)) :
    flattenBelowF32 (nodes.map ofNodeF32) = nodes.flatMap (·.below) := by
  induction nodes with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.map_cons, flattenBelowF32, List.flatMap_cons, ofNodeF32]
    rw [ih]

private theorem verifyOpeningsF32Loop_iff (root : Digest) (dims : Array Dimensions)
    (indices : Array Nat) (openedRows : Array (Array (Array Goldilocks)))
    (found : List (Nat × List Digest)) (hdims : dims.size ≠ 0) (hsz : openedRows.size = indices.size) :
    ∀ (rem q : Nat), q + rem = indices.size →
      (verifyOpeningsF32Loop root dims.toList (Merkle.maxLogHeight dims.toList) indices
          (openedRows.map ofMatF) found q rem = true ↔
        ∀ k, q ≤ k → (hk : k < indices.size) →
          ∃ revPath, found.lookup indices[k] = some revPath ∧
            Merkle.verifyOpening (baseHasherSep .v6Batch) root dims indices[k]
              (openedRows[k]'(by omega)) revPath.reverse = true)
  | 0, q, hq => by
    simp only [verifyOpeningsF32Loop, true_iff]; intro k h1 hk; omega
  | rem + 1, q, hq => by
    unfold verifyOpeningsF32Loop
    have hq1 : q < indices.size := by omega
    have hq2 : q < openedRows.size := by omega
    have hq2M : q < (openedRows.map ofMatF).size := by simpa using hq2
    simp only [hq1, hq2M, ↓reduceDIte, Array.getElem_map, ofMatF, arrayToListF32Rows_eq, lookupPath32_eq]
    cases hlu : found.lookup indices[q] with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      obtain ⟨rp, hrp, _⟩ := hall q (Nat.le_refl _) hq1
      rw [hlu] at hrp; cases hrp
    | some revPath =>
      dsimp only
      have hopen :
          (widthsMatchF32 dims.toList (openedRows[q].map (Array.map ofG)).toList &&
            revPath.reverse.length == Merkle.maxLogHeight dims.toList &&
            decide (indices[q] < 2 ^ Merkle.maxLogHeight dims.toList) &&
            digestBeq (climbF32 dims.toList (openedRows[q].map (Array.map ofG)).toList
              (Merkle.maxLogHeight dims.toList) indices[q]
              (groupDigestF32 dims.toList (openedRows[q].map (Array.map ofG)).toList
                (Merkle.maxLogHeight dims.toList)) revPath.reverse) root) =
          Merkle.verifyOpening (baseHasherSep .v6Batch) root dims indices[q] openedRows[q] revPath.reverse := by
        unfold Merkle.verifyOpening
        have hdne : (dims.size != 0) = true := bne_iff_ne.mpr hdims
        simp only [hdne, Bool.true_and, Array.toList_map, widthsMatchF32_eq, groupDigestF32_eq,
          climbF32_eq, digestBeq_eq]
      rw [hopen]
      by_cases hok : Merkle.verifyOpening (baseHasherSep .v6Batch) root dims indices[q] openedRows[q] revPath.reverse = true
      · simp only [hok, ↓reduceIte]
        rw [verifyOpeningsF32Loop_iff root dims indices openedRows found hdims hsz rem (q + 1) (by omega)]
        constructor
        · intro hrest k hk1 hk2
          by_cases hkq : k = q
          · subst hkq; exact ⟨revPath, hlu, hok⟩
          · exact hrest k (by omega) hk2
        · intro hall k hk1 hk2; exact hall k (by omega) hk2
      · simp only [hok, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        obtain ⟨rp, hrp, hv⟩ := hall q (Nat.le_refl _) hq1
        rw [hlu, Option.some.injEq] at hrp; subst hrp
        exact hok hv

private theorem verifyInputMmcs32_eq (root : Digest) (dims : Array Dimensions)
    (indices : Array Nat) (openedRows : Array (Array (Array Goldilocks)))
    (proof : PrunedPaths Digest) :
    verifyInputMmcs32 root dims indices (openedRows.map ofMatF) proof =
      v6InputMmcs.verifyMultiBatch root dims indices openedRows proof := by
  unfold verifyInputMmcs32 v6InputMmcs prunedMmcs restorePaths
  dsimp only
  simp only [Array.size_map, arrayToListDims_eq, arrayToListDigest_eq]
  have hem : dims.isEmpty = (dims.size == 0) := by
    unfold Array.isEmpty; rfl
  by_cases hbad : (dims.size == 0 || openedRows.size != indices.size) = true
  · have hbad2 : (dims.isEmpty || openedRows.size != indices.size) = true := by rw [hem]; exact hbad
    simp [hbad, hbad2]
  · have hbadF : (dims.size == 0 || openedRows.size != indices.size) = false := Bool.eq_false_iff.mpr hbad
    have hbad2F : (dims.isEmpty || openedRows.size != indices.size) = false := by rw [hem]; exact hbadF
    simp only [hbadF, hbad2F, Bool.false_eq_true, ↓reduceIte]
    have hdims : dims.size ≠ 0 := by
      intro h0; apply hbad; simp [h0]
    have hsz : openedRows.size = indices.size := by
      by_cases h : openedRows.size = indices.size
      · exact h
      · exfalso; apply hbad; simp [bne_iff_ne, h]
    rw [dimsMaxLogHeight_eq, zipQueriesF32_eq indices openedRows indices.size 0 (Nat.zero_add _) hsz,
      List.drop_zero, makeLeavesF32_eq, walkF32_eq]
    cases Pruned.walk (baseHasherSep .v6Batch) dims.toList (Merkle.maxLogHeight dims.toList)
        (Pruned.leaves (baseHasherSep .v6Batch) dims.toList (Merkle.maxLogHeight dims.toList)
          (indices.toList.zip (openedRows.toList.map (·.toList)))) proof.siblingHashes.toList with
    | none => simp
    | some ns =>
      rcases ns with ⟨nodes, sup⟩
      cases sup with
      | cons _ _ => simp
      | nil =>
        simp only [Option.map_some, flattenBelowF32_eq]
        generalize nodes.flatMap (·.below) = found
        apply Bool.eq_iff_iff.mpr
        rw [verifyOpeningsF32Loop_iff root dims indices openedRows found hdims hsz indices.size 0 (Nat.zero_add _)]
        cases hmap : indices.mapM (fun index => (found.lookup index).map List.reverse) with
        | none =>
          simp only [Bool.false_eq_true, iff_false]
          intro hall
          have his : (indices.mapM (fun index => (found.lookup index).map List.reverse)).isSome := by
            rw [array_mapM_option_isSome]
            intro i hi
            obtain ⟨rp, hrp, _⟩ := hall i (Nat.zero_le _) hi
            simp [hrp]
          rw [hmap] at his; cases his
        | some paths =>
          obtain ⟨hpsz, hpget⟩ := (array_mapM_option_eq_some _ indices paths).mp hmap
          unfold Merkle.verifyOpenings
          simp only [hsz, hpsz, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
          constructor
          · intro hall q hq
            obtain ⟨rp, hrp, hv⟩ := hall q (Nat.zero_le _) hq
            have hq2 : q < openedRows.size := by omega
            have hq3 : q < paths.size := by omega
            have hpq := hpget q hq
            rw [hrp, Option.map_some, Array.getElem?_eq_getElem hq3, Option.some.injEq] at hpq
            simp only [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq2,
              Array.getElem?_eq_getElem hq3, ← hpq]
            exact hv
          · intro hall q _ hq
            have hq2 : q < openedRows.size := by omega
            have hq3 : q < paths.size := by omega
            have hpq := hpget q hq
            cases hlu : found.lookup indices[q] with
            | none => rw [hlu, Array.getElem?_eq_getElem hq3] at hpq; cases hpq
            | some rp =>
              rw [hlu, Option.map_some, Array.getElem?_eq_getElem hq3, Option.some.injEq] at hpq
              have hv := hall q hq
              simp only [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq2,
                Array.getElem?_eq_getElem hq3, ← hpq] at hv
              exact ⟨rp, rfl, hv⟩

/-! #### `E32` FRI MMCS -/

private def ofNodeE32 (n : Pruned.Node GoldilocksExt3 Digest) : PrunedNodeE32 where
  index := n.index
  digest := n.digest
  rows := n.rows.map (Array.map ofE)
  below := n.below

private theorem widthsMatchE32_eq :
    ∀ (dims : List Dimensions) (rows : List (Array GoldilocksExt3)),
      widthsMatchE32 dims (rows.map (Array.map ofE)) = Merkle.widthsMatch dims rows
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | d :: dims, row :: rows => by
    simp only [List.map_cons, widthsMatchE32, Merkle.widthsMatch, Array.size_map]
    rw [widthsMatchE32_eq dims rows]

private theorem pushE32s_toList (row : Array E32) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = row.size →
      (pushGroupRowsE32.pushE32s row i rem acc).toList = acc.toList ++ row.toList.drop i
  | 0, i, acc, h => by
    have hge : row.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushGroupRowsE32.pushE32s, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold pushGroupRowsE32.pushE32s
    have hi : i < row.size := by omega
    have hiL : i < row.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [pushE32s_toList row rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL]
    simp only [Array.toList_push, Array.getElem_toList, List.append_assoc, List.singleton_append]

private theorem pushGroupRowsE32_toList :
    ∀ (dims : List Dimensions) (rows : List (Array GoldilocksExt3)) (h : Nat) (acc : Array E32),
      (pushGroupRowsE32 dims (rows.map (Array.map ofE)) h acc).toList =
        acc.toList ++ (Merkle.groupRows dims rows h).map ofE
  | [], [], _, acc => by simp [pushGroupRowsE32, Merkle.groupRows]
  | [], _ :: _, _, acc => by simp [pushGroupRowsE32, Merkle.groupRows]
  | _ :: _, [], _, acc => by simp [pushGroupRowsE32, Merkle.groupRows]
  | d :: dims, row :: rows, h, acc => by
    simp only [List.map_cons, pushGroupRowsE32, Merkle.groupRows]
    by_cases he : d.logHeight = h
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      rw [pushGroupRowsE32_toList dims rows h _, pushE32s_toList _ _ 0 _ (Nat.zero_add _),
        List.drop_zero, Array.toList_map, List.map_append, List.append_assoc]
    · have hb : (d.logHeight == h) = false := beq_false_of_ne he
      simp only [he, hb, Bool.false_eq_true, ↓reduceIte]
      exact pushGroupRowsE32_toList dims rows h acc

private theorem groupDigestE32_eq (dims : List Dimensions) (rows : List (Array GoldilocksExt3)) (h : Nat) :
    groupDigestE32 dims (rows.map (Array.map ofE)) h =
      Merkle.groupDigest (ext3HasherSep .v6Batch) dims rows h := by
  unfold groupDigestE32 Merkle.groupDigest
  have harr : pushGroupRowsE32 dims (rows.map (Array.map ofE)) h #[] =
      (Merkle.groupRows dims rows h).toArray.map ofE := by
    apply Array.toList_inj.mp
    rw [pushGroupRowsE32_toList, Array.toList_empty, List.nil_append, Array.toList_map,
      List.toList_toArray]
  rw [harr]
  exact b3HashLeafE32_eq _

private theorem injectE32_eq (dims : List Dimensions) (rows : List (Array GoldilocksExt3)) (h : Nat)
    (d : Digest) :
    injectE32 dims (rows.map (Array.map ofE)) h d =
      Merkle.inject (ext3HasherSep .v6Batch) dims rows h d := by
  unfold injectE32 Merkle.inject
  rw [dimsHasHeight_eq]
  by_cases hh : Merkle.hasHeight dims h = true
  · simp only [hh, ↓reduceIte, groupDigestE32_eq]; exact b3CompressMerklePair_eq _ _
  · simp [hh]

private theorem climbE32_eq (dims : List Dimensions) (rows : List (Array GoldilocksExt3)) :
    ∀ (path : List Digest) (h index : Nat) (d : Digest),
      climbE32 dims (rows.map (Array.map ofE)) h index d path =
        Merkle.climb (ext3HasherSep .v6Batch) dims rows h index d path
  | [], _, _, _ => rfl
  | sib :: path, h, index, d => by
    unfold climbE32 Merkle.climb
    rw [merkleParent32_ext3_eq, injectE32_eq]
    exact climbE32_eq dims rows path (h - 1) (index / 2) _

private theorem sortQueriesE32_eq (xs : List (Nat × List (Array E32))) :
    sortQueriesE32 xs = insertSortKey xs := by
  have hins : ∀ x ys, insertQueryE32 x ys = insertKey x ys := by
    intro x ys; induction ys with
    | nil => rfl
    | cons y ys ih => unfold insertQueryE32 insertKey; rw [ih]
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold sortQueriesE32 insertSortKey; rw [ih, hins]

private theorem eraseRepsE32_eq (xs : List (Nat × List (Array E32))) :
    eraseRepsE32 xs = eraseRepsKey xs := by
  have haux : ∀ p ys, eraseRepsE32.eraseRepsE32Aux p ys = eraseRepsKeyAux p ys := by
    intro p ys; induction ys generalizing p with
    | nil => rfl
    | cons y ys ih => unfold eraseRepsE32.eraseRepsE32Aux eraseRepsKeyAux; rw [ih]
  cases xs with
  | nil => rfl
  | cons x xs => unfold eraseRepsE32 eraseRepsKey; dsimp only; rw [haux]

private theorem makeLeavesE32_eq (dims : List Dimensions) (top : Nat)
    (qs : List (Nat × List (Array GoldilocksExt3))) :
    makeLeavesE32 dims top (eraseRepsE32 (sortQueriesE32 (qs.map fun p => (p.1, p.2.map (Array.map ofE))))) =
      (Pruned.leaves (ext3HasherSep .v6Batch) dims top qs).map ofNodeE32 := by
  rw [sortQueriesE32_eq, eraseRepsE32_eq, map_insertSortKey, map_eraseRepsKey,
    insertSortKey_eq_mergeSort, eraseRepsKey_eq]
  unfold Pruned.leaves
  dsimp only
  generalize (qs.mergeSort (fun a b => decide (a.1 ≤ b.1))).eraseRepsBy (fun a b => a.1 == b.1) = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rcases y with ⟨idx, rows⟩
    simp only [List.map_cons, makeLeavesE32, ofNodeE32, groupDigestE32_eq]
    rw [ih]

private theorem zipQueriesE32_eq (indices : Array Nat) (openedRows : Array (Array (Array GoldilocksExt3))) :
    ∀ (rem q : Nat), q + rem = indices.size → openedRows.size = indices.size →
      zipQueriesE32 indices (openedRows.map ofMatE) q rem =
        ((indices.toList.zip (openedRows.toList.map (·.toList))).drop q).map
          fun p => (p.1, p.2.map (Array.map ofE))
  | 0, q, hq, hsz => by
    have hge : (indices.toList.zip (openedRows.toList.map (·.toList))).length ≤ q := by
      simp [Array.length_toList, hsz]; omega
    simp [zipQueriesE32, List.drop_eq_nil_of_le hge]
  | rem + 1, q, hq, hsz => by
    unfold zipQueriesE32
    have hq1 : q < indices.size := by omega
    have hq2 : q < openedRows.size := by omega
    have hq2M : q < (openedRows.map ofMatE).size := by simpa using hq2
    simp only [hq1, hq2M, ↓reduceDIte, Array.getElem_map, ofMatE, arrayToListE32Rows_eq]
    rw [zipQueriesE32_eq indices openedRows rem (q + 1) (by omega) hsz]
    have hqL : q < (indices.toList.zip (openedRows.toList.map (·.toList))).length := by
      simp [Array.length_toList, hsz]; exact hq1
    rw [List.drop_eq_getElem_cons hqL, List.map_cons]
    simp only [List.getElem_zip, List.getElem_map, Array.getElem_toList, Array.toList_map]

private theorem parentNodeE32_eq (dims : List Dimensions) (h : Nat)
    (node : Pruned.Node GoldilocksExt3 Digest) (sib : Digest) (belowSib : List (Nat × List Digest)) :
    parentNodeE32 dims h (ofNodeE32 node) sib belowSib =
      ofNodeE32 (node.parent (ext3HasherSep .v6Batch) dims h sib belowSib) := by
  unfold parentNodeE32 Pruned.Node.parent ofNodeE32
  dsimp only
  rw [merkleParent32_ext3_eq, injectE32_eq, addSibling32_eq]

private theorem ascendE32Fuel_eq (dims : List Dimensions) (h : Nat) :
    ∀ (fuel : Nat) (nodes : List (Pruned.Node GoldilocksExt3 Digest)) (supplied : List Digest),
      nodes.length ≤ fuel →
      ascendE32Fuel dims h fuel (nodes.map ofNodeE32) supplied =
        (Pruned.ascend (ext3HasherSep .v6Batch) dims h nodes supplied).map
          fun p => (p.1.map ofNodeE32, p.2)
  | _, [], supplied, _ => by simp [ascendE32Fuel, Pruned.ascend]
  | 0, _ :: _, _, hle => by simp at hle
  | fuel + 1, [node], supplied, _ => by
    simp only [List.map_cons, List.map_nil]
    unfold ascendE32Fuel Pruned.ascend
    cases supplied with
    | nil => rfl
    | cons sib sup1 =>
      simp [pure, parentNodeE32_eq]
  | fuel + 1, node :: next :: rest, supplied, hle => by
    simp only [List.map_cons]
    conv => lhs; unfold ascendE32Fuel
    conv => rhs; unfold Pruned.ascend
    dsimp only
    have hidx : (ofNodeE32 node).index = node.index := rfl
    have hidx2 : (ofNodeE32 next).index = next.index := rfl
    have hdig : (ofNodeE32 node).digest = node.digest := rfl
    have hdig2 : (ofNodeE32 next).digest = next.digest := rfl
    have hbel2 : (ofNodeE32 next).below = next.below := rfl
    rw [hidx, hidx2]
    by_cases hpar : node.index / 2 = next.index / 2
    · simp only [hpar, beq_self_eq_true, ↓reduceIte, bind, Option.bind, pure]
      rw [ascendE32Fuel_eq dims h fuel rest supplied (by simp at hle; omega)]
      cases Pruned.ascend (ext3HasherSep .v6Batch) dims h rest supplied with
      | none => rfl
      | some ps =>
        rcases ps with ⟨parents, sup'⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_cons,
          List.cons.injEq, and_true, hdig, hdig2, hbel2]
        rw [addSibling32_eq]
        exact parentNodeE32_eq dims h node next.digest _
    · have hb : (node.index / 2 == next.index / 2) = false := beq_false_of_ne hpar
      simp only [hpar, hb, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
      cases supplied with
      | nil => rfl
      | cons sib sup1 =>
        dsimp only
        have hih := ascendE32Fuel_eq dims h fuel (next :: rest) sup1 (by simp at hle; omega)
        simp only [List.map_cons] at hih
        rw [hih]
        cases Pruned.ascend (ext3HasherSep .v6Batch) dims h (next :: rest) sup1 with
        | none => rfl
        | some ps =>
          rcases ps with ⟨parents, sup2⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.map_cons,
            List.cons.injEq, and_true]
          exact parentNodeE32_eq dims h node sib []

private theorem walkE32_eq (dims : List Dimensions) :
    ∀ (h : Nat) (nodes : List (Pruned.Node GoldilocksExt3 Digest)) (supplied : List Digest),
      walkE32 dims h (nodes.map ofNodeE32) supplied =
        (Pruned.walk (ext3HasherSep .v6Batch) dims h nodes supplied).map
          fun p => (p.1.map ofNodeE32, p.2)
  | 0, _, _ => rfl
  | h + 1, nodes, supplied => by
    unfold walkE32 Pruned.walk
    rw [List.length_map, ascendE32Fuel_eq dims h nodes.length nodes supplied (Nat.le_refl _)]
    cases Pruned.ascend (ext3HasherSep .v6Batch) dims h nodes supplied with
    | none => rfl
    | some ps =>
      rcases ps with ⟨parents, sup'⟩
      simp only [Option.map_some, bind, Option.bind]
      exact walkE32_eq dims h parents sup'

private theorem flattenBelowE32_eq (nodes : List (Pruned.Node GoldilocksExt3 Digest)) :
    flattenBelowE32 (nodes.map ofNodeE32) = nodes.flatMap (·.below) := by
  induction nodes with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.map_cons, flattenBelowE32, List.flatMap_cons, ofNodeE32]
    rw [ih]

private theorem verifyOpeningsE32Loop_iff (root : Digest) (dims : Array Dimensions)
    (indices : Array Nat) (openedRows : Array (Array (Array GoldilocksExt3)))
    (found : List (Nat × List Digest)) (hdims : dims.size ≠ 0) (hsz : openedRows.size = indices.size) :
    ∀ (rem q : Nat), q + rem = indices.size →
      (verifyOpeningsE32Loop root dims.toList (Merkle.maxLogHeight dims.toList) indices
          (openedRows.map ofMatE) found q rem = true ↔
        ∀ k, q ≤ k → (hk : k < indices.size) →
          ∃ revPath, found.lookup indices[k] = some revPath ∧
            Merkle.verifyOpening (ext3HasherSep .v6Batch) root dims indices[k]
              (openedRows[k]'(by omega)) revPath.reverse = true)
  | 0, q, hq => by
    simp only [verifyOpeningsE32Loop, true_iff]; intro k h1 hk; omega
  | rem + 1, q, hq => by
    unfold verifyOpeningsE32Loop
    have hq1 : q < indices.size := by omega
    have hq2 : q < openedRows.size := by omega
    have hq2M : q < (openedRows.map ofMatE).size := by simpa using hq2
    simp only [hq1, hq2M, ↓reduceDIte, Array.getElem_map, ofMatE, arrayToListE32Rows_eq, lookupPath32_eq]
    cases hlu : found.lookup indices[q] with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      obtain ⟨rp, hrp, _⟩ := hall q (Nat.le_refl _) hq1
      rw [hlu] at hrp; cases hrp
    | some revPath =>
      dsimp only
      have hopen :
          (widthsMatchE32 dims.toList (openedRows[q].map (Array.map ofE)).toList &&
            revPath.reverse.length == Merkle.maxLogHeight dims.toList &&
            decide (indices[q] < 2 ^ Merkle.maxLogHeight dims.toList) &&
            digestBeq (climbE32 dims.toList (openedRows[q].map (Array.map ofE)).toList
              (Merkle.maxLogHeight dims.toList) indices[q]
              (groupDigestE32 dims.toList (openedRows[q].map (Array.map ofE)).toList
                (Merkle.maxLogHeight dims.toList)) revPath.reverse) root) =
          Merkle.verifyOpening (ext3HasherSep .v6Batch) root dims indices[q] openedRows[q] revPath.reverse := by
        unfold Merkle.verifyOpening
        have hdne : (dims.size != 0) = true := bne_iff_ne.mpr hdims
        simp only [hdne, Bool.true_and, Array.toList_map, widthsMatchE32_eq, groupDigestE32_eq,
          climbE32_eq, digestBeq_eq]
      rw [hopen]
      by_cases hok : Merkle.verifyOpening (ext3HasherSep .v6Batch) root dims indices[q] openedRows[q] revPath.reverse = true
      · simp only [hok, ↓reduceIte]
        rw [verifyOpeningsE32Loop_iff root dims indices openedRows found hdims hsz rem (q + 1) (by omega)]
        constructor
        · intro hrest k hk1 hk2
          by_cases hkq : k = q
          · subst hkq; exact ⟨revPath, hlu, hok⟩
          · exact hrest k (by omega) hk2
        · intro hall k hk1 hk2; exact hall k (by omega) hk2
      · simp only [hok, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        obtain ⟨rp, hrp, hv⟩ := hall q (Nat.le_refl _) hq1
        rw [hlu, Option.some.injEq] at hrp; subst hrp
        exact hok hv

private theorem verifyFriMmcs32_eq (root : Digest) (dims : Array Dimensions)
    (indices : Array Nat) (openedRows : Array (Array (Array GoldilocksExt3)))
    (proof : PrunedPaths Digest) :
    verifyFriMmcs32 root dims indices (openedRows.map ofMatE) proof =
      v6FriMmcs.verifyMultiBatch root dims indices openedRows proof := by
  unfold verifyFriMmcs32 v6FriMmcs prunedMmcs restorePaths
  dsimp only
  simp only [Array.size_map, arrayToListDims_eq, arrayToListDigest_eq]
  have hem : dims.isEmpty = (dims.size == 0) := by
    unfold Array.isEmpty; rfl
  by_cases hbad : (dims.size == 0 || openedRows.size != indices.size) = true
  · have hbad2 : (dims.isEmpty || openedRows.size != indices.size) = true := by rw [hem]; exact hbad
    simp [hbad, hbad2]
  · have hbadF : (dims.size == 0 || openedRows.size != indices.size) = false := Bool.eq_false_iff.mpr hbad
    have hbad2F : (dims.isEmpty || openedRows.size != indices.size) = false := by rw [hem]; exact hbadF
    simp only [hbadF, hbad2F, Bool.false_eq_true, ↓reduceIte]
    have hdims : dims.size ≠ 0 := by
      intro h0; apply hbad; simp [h0]
    have hsz : openedRows.size = indices.size := by
      by_cases h : openedRows.size = indices.size
      · exact h
      · exfalso; apply hbad; simp [bne_iff_ne, h]
    rw [dimsMaxLogHeight_eq, zipQueriesE32_eq indices openedRows indices.size 0 (Nat.zero_add _) hsz,
      List.drop_zero, makeLeavesE32_eq, walkE32_eq]
    cases Pruned.walk (ext3HasherSep .v6Batch) dims.toList (Merkle.maxLogHeight dims.toList)
        (Pruned.leaves (ext3HasherSep .v6Batch) dims.toList (Merkle.maxLogHeight dims.toList)
          (indices.toList.zip (openedRows.toList.map (·.toList)))) proof.siblingHashes.toList with
    | none => simp
    | some ns =>
      rcases ns with ⟨nodes, sup⟩
      cases sup with
      | cons _ _ => simp
      | nil =>
        simp only [Option.map_some, flattenBelowE32_eq]
        generalize nodes.flatMap (·.below) = found
        apply Bool.eq_iff_iff.mpr
        rw [verifyOpeningsE32Loop_iff root dims indices openedRows found hdims hsz indices.size 0 (Nat.zero_add _)]
        cases hmap : indices.mapM (fun index => (found.lookup index).map List.reverse) with
        | none =>
          simp only [Bool.false_eq_true, iff_false]
          intro hall
          have his : (indices.mapM (fun index => (found.lookup index).map List.reverse)).isSome := by
            rw [array_mapM_option_isSome]
            intro i hi
            obtain ⟨rp, hrp, _⟩ := hall i (Nat.zero_le _) hi
            simp [hrp]
          rw [hmap] at his; cases his
        | some paths =>
          obtain ⟨hpsz, hpget⟩ := (array_mapM_option_eq_some _ indices paths).mp hmap
          unfold Merkle.verifyOpenings
          simp only [hsz, hpsz, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
          constructor
          · intro hall q hq
            obtain ⟨rp, hrp, hv⟩ := hall q (Nat.zero_le _) hq
            have hq2 : q < openedRows.size := by omega
            have hq3 : q < paths.size := by omega
            have hpq := hpget q hq
            rw [hrp, Option.map_some, Array.getElem?_eq_getElem hq3, Option.some.injEq] at hpq
            simp only [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq2,
              Array.getElem?_eq_getElem hq3, ← hpq]
            exact hv
          · intro hall q _ hq
            have hq2 : q < openedRows.size := by omega
            have hq3 : q < paths.size := by omega
            have hpq := hpget q hq
            cases hlu : found.lookup indices[q] with
            | none => rw [hlu, Array.getElem?_eq_getElem hq3] at hpq; cases hpq
            | some rp =>
              rw [hlu, Option.map_some, Array.getElem?_eq_getElem hq3, Option.some.injEq] at hpq
              have hv := hall q hq
              simp only [Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hq2,
                Array.getElem?_eq_getElem hq3, ← hpq] at hv
              exact ⟨rp, rfl, hv⟩

/-! ### 10.9 Monomorphic Multi-Arity Tensor-Batched FRI Verifier -/

private theorem pushLoop_eq_ofFn_aux {α : Type} {n : Nat} (f : Fin n → α)
    (loop : Nat → Nat → Array α → Array α)
    (h0 : ∀ i acc, loop i 0 acc = acc)
    (hs : ∀ i rem acc (hi : i < n), loop i (rem + 1) acc = loop (i + 1) rem (acc.push (f ⟨i, hi⟩))) :
    ∀ (rem i : Nat) (acc : Array α), i + rem = n →
      (loop i rem acc).toList = acc.toList ++ (Array.ofFn f).toList.drop i
  | 0, i, acc, h => by
    have hge : (Array.ofFn f).toList.length ≤ i := by simp; omega
    rw [h0, List.drop_eq_nil_of_le hge, List.append_nil]
  | rem + 1, i, acc, h => by
    have hi : i < n := by omega
    rw [hs i rem acc hi, pushLoop_eq_ofFn_aux f loop h0 hs rem (i + 1) _ (by omega)]
    have hiL : i < (Array.ofFn f).toList.length := by simp; exact hi
    rw [List.drop_eq_getElem_cons hiL]
    simp only [Array.getElem_toList, Array.getElem_ofFn, Array.toList_push,
      List.append_assoc, List.singleton_append]

private theorem pushLoop_eq_ofFn {α : Type} {n : Nat} (f : Fin n → α)
    (loop : Nat → Nat → Array α → Array α)
    (h0 : ∀ i acc, loop i 0 acc = acc)
    (hs : ∀ i rem acc (hi : i < n), loop i (rem + 1) acc = loop (i + 1) rem (acc.push (f ⟨i, hi⟩)))
    (c : Nat) :
    loop 0 n (Array.emptyWithCapacity c) = Array.ofFn f := by
  apply Array.toList_inj.mp
  rw [pushLoop_eq_ofFn_aux f loop h0 hs n 0 _ (Nat.zero_add n), List.drop_zero]
  simp [Array.emptyWithCapacity]

private theorem array_map_ofFn {α β : Type} {n : Nat} (g : α → β) (f : Fin n → α) :
    (Array.ofFn f).map g = Array.ofFn (fun i => g (f i)) := by
  apply Array.ext
  · simp
  · intro i h1 h2; simp

private theorem allRangeLoop_eq_aux {n : Nat} (P : Nat → Bool)
    (loop : Nat → Nat → Bool)
    (h0 : ∀ i, loop i 0 = true)
    (hs : ∀ i rem, i < n → loop i (rem + 1) = (if P i then loop (i + 1) rem else false)) :
    ∀ (rem i : Nat), i + rem = n → loop i rem = (List.range' i rem 1).all P
  | 0, i, _ => by rw [h0]; rfl
  | rem + 1, i, h => by
    rw [hs i rem (by omega), List.range'_succ, List.all_cons, allRangeLoop_eq_aux P loop h0 hs rem (i + 1) (by omega)]
    cases P i <;> rfl

private theorem allRangeLoop_eq {n : Nat} (P : Nat → Bool)
    (loop : Nat → Nat → Bool)
    (h0 : ∀ i, loop i 0 = true)
    (hs : ∀ i rem, i < n → loop i (rem + 1) = (if P i then loop (i + 1) rem else false)) :
    loop 0 n = (List.range n).all P := by
  rw [allRangeLoop_eq_aux P loop h0 hs n 0 (Nat.zero_add n), ← List.range_eq_range']

private theorem allArrayLoop_eq_aux {α : Type} (xs : Array α) (P : α → Bool)
    (loop : Nat → Nat → Bool)
    (h0 : ∀ i, loop i 0 = true)
    (hs : ∀ i rem (hi : i < xs.size), loop i (rem + 1) = (if P xs[i] then loop (i + 1) rem else false)) :
    ∀ (rem i : Nat), i + rem = xs.size → loop i rem = (xs.toList.drop i).all P
  | 0, i, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    rw [h0, List.drop_eq_nil_of_le hge]; rfl
  | rem + 1, i, h => by
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    rw [hs i rem hi, List.drop_eq_getElem_cons hiL, List.all_cons,
      allArrayLoop_eq_aux xs P loop h0 hs rem (i + 1) (by omega)]
    simp only [Array.getElem_toList]
    cases P xs[i] <;> rfl

private theorem allArrayLoop_eq {α : Type} (xs : Array α) (P : α → Bool)
    (loop : Nat → Nat → Bool)
    (h0 : ∀ i, loop i 0 = true)
    (hs : ∀ i rem (hi : i < xs.size), loop i (rem + 1) = (if P xs[i] then loop (i + 1) rem else false)) :
    loop 0 xs.size = xs.all P := by
  rw [allArrayLoop_eq_aux xs P loop h0 hs xs.size 0 (Nat.zero_add _), List.drop_zero,
    ← Array.all_toList]

private theorem reverseBitsLen32_eq (x bits : Nat) :
    reverseBitsLen32 x bits = reverseBitsLen x bits := by
  have hgo : ∀ b v acc, reverseBitsLen32.go b v acc = reverseBitsLen.go b v acc := by
    intro b; induction b with
    | zero => intros; rfl
    | succ b ih => intros; unfold reverseBitsLen32.go reverseBitsLen.go; exact ih _ _
  exact hgo bits x 0

private theorem reverseBitsLen32_go_lt :
    ∀ (b v acc : Nat), reverseBitsLen32.go b v acc < (acc + 1) * 2 ^ b
  | 0, _, acc => by unfold reverseBitsLen32.go; simp
  | b + 1, v, acc => by
    unfold reverseBitsLen32.go
    have ih := reverseBitsLen32_go_lt b (v / 2) (2 * acc + v % 2)
    have hmod : v % 2 ≤ 1 := by omega
    have hmul : (2 * acc + v % 2 + 1) * 2 ^ b ≤ (acc + 1) * 2 ^ (b + 1) := by
      rw [Nat.pow_succ]
      have h1 : (acc + 1) * (2 ^ b * 2) = (2 * acc + 2) * 2 ^ b := by
        rw [Nat.mul_comm (2 ^ b) 2, ← Nat.mul_assoc]; congr 1; omega
      rw [h1]
      exact Nat.mul_le_mul_right (2 ^ b) (by omega)
    omega

private theorem reverseBitsLen32_lt (x b : Nat) : reverseBitsLen32 x b < 2 ^ b := by
  unfold reverseBitsLen32
  simpa using reverseBitsLen32_go_lt b x 0

private theorem domainPoint32_eq {n j : Nat} (hn : n ≤ 32) (hj : j ≤ n) (index : Nat) :
    domainPoint32 n j index = ofG (Fri.domainPoint (F := Goldilocks) n j index) := by
  unfold domainPoint32 Fri.domainPoint
  have hpow1 : 2 ^ j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : j ≤ 32)) (by decide)
  have hpow2 : reverseBitsLen32 index (n - j) < 2 ^ 64 :=
    Nat.lt_trans (reverseBitsLen32_lt index (n - j))
      (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : n - j ≤ 32)) (by decide))
  rw [F32.twoAdicGenerator_eq, F32.pow_ofG _ hpow1, F32.pow_ofG _ hpow2, reverseBitsLen32_eq]
  rfl

private theorem cosetPoint32_eq {n j : Nat} (hn : n ≤ 32) (hj : j ≤ n) (index : Nat) :
    cosetPoint32 n j index = ofE (Fri.cosetPoint (F := Goldilocks) (EF := GoldilocksExt3) n j index) := by
  unfold cosetPoint32 Fri.cosetPoint
  rw [domainPoint32_eq hn hj index, ← ofG_generator, F32.mul_ofG, E32.embed_ofG]
  rfl

private theorem hornerLoop32_eq (coeffs : Array GoldilocksExt3) (x : GoldilocksExt3) :
    ∀ (i : Nat) (acc : GoldilocksExt3), i ≤ coeffs.size →
      hornerLoop32 (coeffs.map ofE) (ofE x) i (ofE acc) =
        ofE ((coeffs.toList.take i).foldr (fun coeff a => a * x + coeff) acc)
  | 0, _, _ => rfl
  | i + 1, acc, hi => by
    unfold hornerLoop32
    dsimp only
    have hlt : i < coeffs.size := by omega
    have hltM : i < (coeffs.map ofE).size := by simpa using hlt
    have hltL : i < coeffs.toList.length := by simpa using hlt
    rw [array_getD_lt _ _ hltM, Array.getElem_map, E32.mul_ofE, E32.add_ofE]
    have hstep := hornerLoop32_eq coeffs x i (acc * x + coeffs[i]) (by omega)
    change hornerLoop32 (coeffs.map ofE) (ofE x) i (ofE (acc * x + coeffs[i])) = _
    rw [hstep, List.take_succ_eq_append_getElem hltL, List.foldr_append]
    rfl

private theorem horner32_eq (coeffs : Array GoldilocksExt3) (x : GoldilocksExt3) :
    horner32 (coeffs.map ofE) (ofE x) = ofE (horner coeffs x) := by
  unfold horner32 horner
  simp only [Array.size_map, ← ofE_zero]
  rw [hornerLoop32_eq coeffs x coeffs.size GoldilocksExt3.zero (Nat.le_refl _)]
  have htake : coeffs.toList.take coeffs.size = coeffs.toList :=
    List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_refl _)
  rw [htake, Array.foldr_toList]
  rfl

/-! #### Claim Embeddings, Shape, Schedule, and Tensor Batching -/

private def ofPointOpening (p : PointOpening GoldilocksExt3) : PointOpening E32 where
  point := ofE p.point
  values := p.values.map ofE

private def ofMatrixOpening (m : MatrixOpening GoldilocksExt3) : MatrixOpening E32 where
  logDegree := m.logDegree
  points := m.points.map ofPointOpening

private def ofCommitmentOpening (c : CommitmentOpening GoldilocksExt3 Digest) :
    CommitmentOpening E32 Digest where
  commitment := c.commitment
  matrices := c.matrices.map ofMatrixOpening

private def ofTensorSchedule (s : TensorSchedule GoldilocksExt3) : TensorSchedule E32 where
  colChallenges := s.colChallenges.map ofE
  openChallenges := s.openChallenges.map ofE
  colWeights := s.colWeights.map ofE
  openWeights := s.openWeights.map ofE

private def ofTensorChallenges (c : TensorChallenges GoldilocksExt3) : TensorChallenges E32 where
  schedule := ofTensorSchedule c.schedule
  betas := c.betas.map ofE
  powOk := c.powOk
  indices := c.indices

private def ofQueryResultMulti (q : QueryResultMulti GoldilocksExt3) : QueryResultMulti E32 where
  ok := q.ok
  rows := q.rows.map (Array.map ofE)

private theorem claimedWidth32_eq (m : MatrixOpening GoldilocksExt3) :
    claimedWidth32 (ofMatrixOpening m) = claimedWidth m := by
  unfold claimedWidth32 claimedWidth ofMatrixOpening
  dsimp only
  simp only [Array.size_map]
  by_cases h0 : 0 < m.points.size
  · simp [h0, ofPointOpening]
  · simp [h0]

private theorem matsShape32_eq (ms : Array (MatrixOpening GoldilocksExt3)) :
    ∀ (rem i : Nat), i + rem = ms.size →
      matsShape32 (ms.map ofMatrixOpening) i rem =
        (ms.toList.drop i).map fun m => ⟨m.logDegree, claimedWidth m, m.points.size⟩
  | 0, i, h => by
    have hge : ms.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [matsShape32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold matsShape32
    have hi : i < ms.size := by omega
    have hiM : i < (ms.map ofMatrixOpening).size := by simpa using hi
    have hiL : i < ms.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [matsShape32_eq ms rem (i + 1) (by omega), List.drop_eq_getElem_cons hiL, List.map_cons,
      claimedWidth32_eq]
    simp [ofMatrixOpening]

private theorem claimShape32Loop_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    ∀ (rem i : Nat), i + rem = claims.size →
      claimShape32Loop (claims.map ofCommitmentOpening) i rem =
        (claims.toList.drop i).map fun c => c.matrices.toList.map fun m =>
          ⟨m.logDegree, claimedWidth m, m.points.size⟩
  | 0, i, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [claimShape32Loop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, h => by
    unfold claimShape32Loop
    have hi : i < claims.size := by omega
    have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [claimShape32Loop_eq claims rem (i + 1) (by omega), List.drop_eq_getElem_cons hiL,
      List.map_cons]
    simp only [ofCommitmentOpening, Array.size_map, Array.getElem_toList]
    rw [matsShape32_eq claims[i].matrices claims[i].matrices.size 0 (Nat.zero_add _), List.drop_zero]

private theorem claimShape32_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    claimShape32 (claims.map ofCommitmentOpening) = claimShape claims := by
  unfold claimShape32 claimShape
  simp only [Array.size_map]
  rw [claimShape32Loop_eq claims claims.size 0 (Nat.zero_add _), List.drop_zero]

private theorem widthsUniformPoints_eq (ps : Array (PointOpening GoldilocksExt3)) (w : Nat) :
    widthsUniformPoints (ps.map ofPointOpening) w 0 ps.size =
      ps.all (fun p => p.values.size == w) :=
  allArrayLoop_eq ps (fun p => p.values.size == w) (widthsUniformPoints (ps.map ofPointOpening) w)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold widthsUniformPoints
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map, ofPointOpening])

private theorem widthsUniformMats_eq (ms : Array (MatrixOpening GoldilocksExt3)) :
    widthsUniformMats (ms.map ofMatrixOpening) 0 ms.size =
      ms.all (fun m => m.points.all (fun p => p.values.size == claimedWidth m)) :=
  allArrayLoop_eq ms (fun m => m.points.all (fun p => p.values.size == claimedWidth m))
    (widthsUniformMats (ms.map ofMatrixOpening)) (fun _ => rfl) (fun i rem hi => by
      have hiM : i < (ms.map ofMatrixOpening).size := by simpa using hi
      conv => lhs; unfold widthsUniformMats
      simp only [hiM, ↓reduceDIte, Array.getElem_map, claimedWidth32_eq]
      dsimp only [ofMatrixOpening]
      simp only [Array.size_map, widthsUniformPoints_eq])

private theorem widthsUniform32Loop_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    widthsUniform32Loop (claims.map ofCommitmentOpening) 0 claims.size = widthsUniform claims :=
  allArrayLoop_eq claims
    (fun c => c.matrices.all fun m => m.points.all fun p => p.values.size == claimedWidth m)
    (widthsUniform32Loop (claims.map ofCommitmentOpening)) (fun _ => rfl) (fun i rem hi => by
      have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
      conv => lhs; unfold widthsUniform32Loop
      simp only [hiM, ↓reduceDIte, Array.getElem_map]
      dsimp only [ofCommitmentOpening]
      simp only [Array.size_map, widthsUniformMats_eq])

private theorem collectCommitments32_toList (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    ∀ (rem i : Nat) (acc : Array Digest), i + rem = claims.size →
      (collectCommitments32 (claims.map ofCommitmentOpening) i rem acc).toList =
        acc.toList ++ (claims.toList.drop i).map (·.commitment)
  | 0, i, acc, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectCommitments32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectCommitments32
    have hi : i < claims.size := by omega
    have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofCommitmentOpening]
    rw [collectCommitments32_toList claims rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL,
      List.map_cons, Array.toList_push, List.append_assoc, List.singleton_append]
    rfl

private theorem collectCommitments32_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    collectCommitments32 (claims.map ofCommitmentOpening) 0 claims.size
        (Array.emptyWithCapacity claims.size) =
      claims.map (·.commitment) := by
  apply Array.toList_inj.mp
  rw [collectCommitments32_toList claims claims.size 0 _ (Nat.zero_add _), List.drop_zero,
    Array.toList_map]
  simp [Array.emptyWithCapacity]

private theorem collectPointsOfPts_toList (ps : Array (PointOpening GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = ps.size →
      (collectPointsOfPts (ps.map ofPointOpening) i rem acc).toList =
        acc.toList ++ ((ps.toList.drop i).map (·.point)).map ofE
  | 0, i, acc, h => by
    have hge : ps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectPointsOfPts, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectPointsOfPts
    have hi : i < ps.size := by omega
    have hiM : i < (ps.map ofPointOpening).size := by simpa using hi
    have hiL : i < ps.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofPointOpening]
    rw [collectPointsOfPts_toList ps rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL,
      List.map_cons, List.map_cons, Array.toList_push, List.append_assoc, List.singleton_append]
    rfl

private theorem collectPointsOfMats_toList (ms : Array (MatrixOpening GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = ms.size →
      (collectPointsOfMats (ms.map ofMatrixOpening) i rem acc).toList =
        acc.toList ++ ((ms.toList.drop i).flatMap fun m => m.points.toList.map (·.point)).map ofE
  | 0, i, acc, h => by
    have hge : ms.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectPointsOfMats, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectPointsOfMats
    have hi : i < ms.size := by omega
    have hiM : i < (ms.map ofMatrixOpening).size := by simpa using hi
    have hiL : i < ms.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofMatrixOpening]
    simp only [Array.size_map]
    rw [collectPointsOfMats_toList ms rem (i + 1) _ (by omega),
      collectPointsOfPts_toList ms[i].points ms[i].points.size 0 _ (Nat.zero_add _), List.drop_zero,
      List.drop_eq_getElem_cons hiL, List.flatMap_cons, List.map_append, List.append_assoc]
    rfl

private theorem collectClaimPoints32_toList (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = claims.size →
      (collectClaimPoints32 (claims.map ofCommitmentOpening) i rem acc).toList =
        acc.toList ++ ((claims.toList.drop i).flatMap fun c =>
          c.matrices.toList.flatMap fun m => m.points.toList.map (·.point)).map ofE
  | 0, i, acc, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectClaimPoints32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectClaimPoints32
    have hi : i < claims.size := by omega
    have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofCommitmentOpening]
    simp only [Array.size_map]
    rw [collectClaimPoints32_toList claims rem (i + 1) _ (by omega),
      collectPointsOfMats_toList claims[i].matrices claims[i].matrices.size 0 _ (Nat.zero_add _),
      List.drop_zero, List.drop_eq_getElem_cons hiL, List.flatMap_cons, List.map_append,
      List.append_assoc]
    rfl

private theorem collectClaimPoints32_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    collectClaimPoints32 (claims.map ofCommitmentOpening) 0 claims.size #[] =
      (claimPoints claims).map ofE := by
  apply Array.toList_inj.mp
  rw [collectClaimPoints32_toList claims claims.size 0 #[] (Nat.zero_add _), List.drop_zero,
    Array.toList_empty, List.nil_append, claimPoints, Array.toList_map, List.toList_toArray]

private theorem pushE32Arr_toList (src : Array E32) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = src.size →
      (pushE32Arr src i rem acc).toList = acc.toList ++ src.toList.drop i
  | 0, i, acc, h => by
    have hge : src.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [pushE32Arr, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold pushE32Arr
    have hi : i < src.size := by omega
    have hiL : i < src.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [pushE32Arr_toList src rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL,
      Array.toList_push, List.append_assoc, List.singleton_append]
    rfl

private theorem collectValuesOfPts_toList (ps : Array (PointOpening GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = ps.size →
      (collectValuesOfPts (ps.map ofPointOpening) i rem acc).toList =
        acc.toList ++ ((ps.toList.drop i).flatMap (·.values.toList)).map ofE
  | 0, i, acc, h => by
    have hge : ps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectValuesOfPts, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectValuesOfPts
    have hi : i < ps.size := by omega
    have hiM : i < (ps.map ofPointOpening).size := by simpa using hi
    have hiL : i < ps.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofPointOpening]
    simp only [Array.size_map]
    rw [collectValuesOfPts_toList ps rem (i + 1) _ (by omega),
      pushE32Arr_toList (ps[i].values.map ofE) ps[i].values.size 0 _ (by simp),
      List.drop_zero, Array.toList_map, List.drop_eq_getElem_cons hiL, List.flatMap_cons,
      List.map_append, List.append_assoc]
    rfl

private theorem collectValuesOfMats_toList (ms : Array (MatrixOpening GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = ms.size →
      (collectValuesOfMats (ms.map ofMatrixOpening) i rem acc).toList =
        acc.toList ++ ((ms.toList.drop i).flatMap fun m => m.points.toList.flatMap (·.values.toList)).map ofE
  | 0, i, acc, h => by
    have hge : ms.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectValuesOfMats, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectValuesOfMats
    have hi : i < ms.size := by omega
    have hiM : i < (ms.map ofMatrixOpening).size := by simpa using hi
    have hiL : i < ms.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofMatrixOpening]
    simp only [Array.size_map]
    rw [collectValuesOfMats_toList ms rem (i + 1) _ (by omega),
      collectValuesOfPts_toList ms[i].points ms[i].points.size 0 _ (Nat.zero_add _), List.drop_zero,
      List.drop_eq_getElem_cons hiL, List.flatMap_cons, List.map_append, List.append_assoc]
    rfl

private theorem collectClaimValues32_toList (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    ∀ (rem i : Nat) (acc : Array E32), i + rem = claims.size →
      (collectClaimValues32 (claims.map ofCommitmentOpening) i rem acc).toList =
        acc.toList ++ ((claims.toList.drop i).flatMap fun c =>
          c.matrices.toList.flatMap fun m => m.points.toList.flatMap (·.values.toList)).map ofE
  | 0, i, acc, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectClaimValues32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectClaimValues32
    have hi : i < claims.size := by omega
    have hiM : i < (claims.map ofCommitmentOpening).size := by simpa using hi
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    dsimp only [ofCommitmentOpening]
    simp only [Array.size_map]
    rw [collectClaimValues32_toList claims rem (i + 1) _ (by omega),
      collectValuesOfMats_toList claims[i].matrices claims[i].matrices.size 0 _ (Nat.zero_add _),
      List.drop_zero, List.drop_eq_getElem_cons hiL, List.flatMap_cons, List.map_append,
      List.append_assoc]
    rfl

private theorem collectClaimValues32_eq (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) :
    collectClaimValues32 (claims.map ofCommitmentOpening) 0 claims.size #[] =
      (claimValues claims).map ofE := by
  apply Array.toList_inj.mp
  rw [collectClaimValues32_toList claims claims.size 0 #[] (Nat.zero_add _), List.drop_zero,
    Array.toList_empty, List.nil_append, claimValues, Array.toList_map, List.toList_toArray]

private theorem flattenShape32_eq (shape : ClaimShape) :
    flattenShape32 shape = shape.flatten := by
  induction shape with
  | nil => rfl
  | cons ms rest ih => unfold flattenShape32; rw [List.flatten_cons, ih]

private theorem replicatePointRef_eq (p : PointRef) :
    ∀ n : Nat, replicatePointRef p n = List.replicate n p
  | 0 => rfl
  | n + 1 => by unfold replicatePointRef; rw [List.replicate_succ, replicatePointRef_eq p n]

private theorem pointRefsMats32_eq (logBlowup batch : Nat) :
    ∀ (mat : Nat) (ms : List MatrixShape),
      pointRefsMats32 logBlowup batch mat ms =
        (ms.zipIdx mat).flatMap fun (m, matrix) =>
          List.replicate m.numPoints ⟨batch, matrix, m.logDegree + logBlowup, m.width⟩
  | _, [] => rfl
  | mat, m :: rest => by
    unfold pointRefsMats32
    rw [List.zipIdx_cons, List.flatMap_cons, replicatePointRef_eq, pointRefsMats32_eq logBlowup batch (mat + 1) rest]

private theorem pointRefsLoop32_eq (logBlowup : Nat) :
    ∀ (batch : Nat) (shape : ClaimShape),
      pointRefsLoop32 logBlowup batch shape =
        (shape.zipIdx batch).flatMap fun (mats, b) =>
          mats.zipIdx.flatMap fun (m, matrix) =>
            List.replicate m.numPoints ⟨b, matrix, m.logDegree + logBlowup, m.width⟩
  | _, [] => rfl
  | batch, mats :: rest => by
    unfold pointRefsLoop32
    rw [List.zipIdx_cons, List.flatMap_cons, pointRefsMats32_eq logBlowup batch 0 mats,
      pointRefsLoop32_eq logBlowup (batch + 1) rest]

private theorem pointRefs32_eq (logBlowup : Nat) (shape : ClaimShape) :
    pointRefs32 logBlowup shape = pointRefs logBlowup shape :=
  pointRefsLoop32_eq logBlowup 0 shape

private theorem claimCount32_eq (logBlowup : Nat) (shape : ClaimShape) :
    claimCount32 (pointRefs logBlowup shape) = (claimRefs logBlowup shape).length := by
  unfold claimRefs
  rw [List.length_map, List.length_zipIdx]
  generalize pointRefs logBlowup shape = ps
  have haux : ∀ (l : List PointRef) (k : Nat),
      claimCount32 l = ((l.zipIdx k).flatMap fun (p, pointIdx) =>
        (List.range p.width).map fun col => (p, pointIdx, col)).length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro k
      unfold claimCount32
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map,
        List.length_range, ih (k + 1)]
  exact haux ps 0

private theorem openingRefsGo32_eq :
    ∀ (ps : List PointRef) (pi vs : Nat),
      openingRefsGo32 ps pi vs = openingRefs.go ps pi vs
  | [], _, _ => rfl
  | p :: ps, pi, vs => by
    unfold openingRefsGo32 openingRefs.go
    rw [openingRefsGo32_eq ps (pi + 1) (vs + p.width)]

private theorem openingRefs32_eq (logBlowup : Nat) (shape : ClaimShape) :
    openingRefs32 logBlowup shape = openingRefs logBlowup shape := by
  unfold openingRefs32 openingRefs
  rw [pointRefs32_eq, openingRefsGo32_eq]

private theorem filterLevelOpenings_eq (n j : Nat) (os : List OpeningRef) :
    filterLevelOpenings n j os = os.filter (fun o => o.logHeight + j == n) := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    unfold filterLevelOpenings
    rw [List.filter_cons]
    cases (o.logHeight + j == n) <;> simp [ih]

private theorem logMaxHeightMats_eq (logBlowup : Nat) (ms : List MatrixShape) :
    logMaxHeightMats logBlowup ms = (ms.map fun m => m.logDegree + logBlowup).foldr max 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih => unfold logMaxHeightMats; simp only [List.map_cons, List.foldr_cons, ih]

private theorem logMaxHeight32_eq (logBlowup : Nat) (shape : ClaimShape) :
    logMaxHeight32 logBlowup shape = logMaxHeight logBlowup shape := by
  unfold logMaxHeight32 logMaxHeight
  rw [flattenShape32_eq, logMaxHeightMats_eq]

private theorem maxWidthMats_eq (ms : List MatrixShape) :
    maxWidthMats ms = (ms.map (·.width)).foldr max 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih => unfold maxWidthMats; simp only [List.map_cons, List.foldr_cons, ih]

private theorem maxWidth32_eq (shape : ClaimShape) :
    maxWidth32 shape = maxWidth shape := by
  unfold maxWidth32 maxWidth
  rw [flattenShape32_eq, maxWidthMats_eq]

private theorem countHeightPts_eq (h : Nat) (ps : List PointRef) :
    countHeightPts h ps = (ps.filter fun q => q.logHeight == h).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold countHeightPts
    rw [List.filter_cons, ih]
    cases (p.logHeight == h) <;> simp [Nat.add_comm]

private theorem maxOpeningsPtsLoop_eq (all : List PointRef) (ps : List PointRef) :
    maxOpeningsPtsLoop all ps =
      (ps.map fun p => (all.filter fun q => q.logHeight == p.logHeight).length).foldr max 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold maxOpeningsPtsLoop
    rw [List.map_cons, List.foldr_cons, countHeightPts_eq, ih]

private theorem maxOpeningsPerHeight32_eq (logBlowup : Nat) (shape : ClaimShape) :
    maxOpeningsPerHeight32 logBlowup shape = maxOpeningsPerHeight logBlowup shape := by
  unfold maxOpeningsPerHeight32 maxOpeningsPerHeight
  rw [pointRefs32_eq, maxOpeningsPtsLoop_eq]

private theorem insertDesc32_eq (x : Nat) (xs : List Nat) :
    insertDesc32 x xs = insertDesc x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => unfold insertDesc32 insertDesc; rw [ih]

private theorem distinctLogHeightsMats_eq (logBlowup : Nat) (ms : List MatrixShape) :
    distinctLogHeightsMats logBlowup ms =
      (ms.map fun m => m.logDegree + logBlowup).foldr insertDesc [] := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold distinctLogHeightsMats
    rw [List.map_cons, List.foldr_cons, insertDesc32_eq, ih]

private theorem foldScheduleFrom32_eq (logFinal maxArity : Nat) :
    ∀ (fuel h : Nat) (pending : List Nat),
      foldScheduleFrom32 logFinal maxArity fuel h pending =
        foldScheduleFrom logFinal maxArity fuel h pending
  | 0, _, _ => rfl
  | fuel + 1, h, pending => by
    unfold foldScheduleFrom32 foldScheduleFrom
    by_cases hle : h ≤ logFinal
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have hnh : (match pending with | [] => none | x :: _ => some x) = pending.head? := by
        cases pending <;> rfl
      have hla : logArityForRound32 h pending.head? logFinal maxArity =
          logArityForRound h pending.head? logFinal maxArity := rfl
      rw [hnh, hla]
      have hp : ∀ (p : List Nat) (t : Nat),
          (match p with | x :: xs => if x == t then xs else x :: xs | [] => []) =
          (if p.head? = some t then p.tail else p) := by
        intro p t
        cases p with
        | nil => rfl
        | cons x xs =>
          simp only [List.head?_cons, List.tail_cons, Option.some.injEq]
          by_cases hx : x = t
          · subst hx; simp
          · have hb : (x == t) = false := beq_false_of_ne hx
            simp [hx, hb]
      rw [hp pending (h - logArityForRound h pending.head? logFinal maxArity),
        foldScheduleFrom32_eq logFinal maxArity fuel]

private theorem scheduleOfShape32_eq (params : FriParams) (shape : ClaimShape) :
    scheduleOfShape32 params shape = scheduleOfShape params shape := by
  unfold scheduleOfShape32 scheduleOfShape distinctLogHeights foldSchedule
  rw [flattenShape32_eq, distinctLogHeightsMats_eq]
  cases (shape.flatten.map fun m => m.logDegree + params.logBlowup).foldr insertDesc [] with
  | nil => rfl
  | cons tallest rest => exact foldScheduleFrom32_eq _ _ _ _ _

private theorem cumLogArity32_eq :
    ∀ (arities : List Nat) (i : Nat), cumLogArity32 arities i = cumLogArity arities i
  | [], 0 => rfl
  | _ :: _, 0 => rfl
  | [], _ + 1 => by simp [cumLogArity32, cumLogArity]
  | a :: as, i + 1 => by
    unfold cumLogArity32
    rw [cumLogArity_cons_succ, cumLogArity32_eq as i]

private theorem sumNatList_eq (xs : List Nat) : sumNatList xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => unfold sumNatList; rw [List.sum_cons, ih]

private theorem aritiesBoundsOk32_eq (m : Nat) (arities : List Nat) :
    aritiesBoundsOk32 m arities = arities.all (fun a => decide (1 ≤ a ∧ a ≤ m)) := by
  induction arities with
  | nil => rfl
  | cons a as ih =>
    unfold aritiesBoundsOk32
    rw [List.all_cons, ih]
    by_cases h1 : 1 ≤ a <;> by_cases h2 : a ≤ m <;> simp [h1, h2]

private theorem hitsRoundBoundary_eq (arities : List Nat) (h n : Nat) :
    ∀ (rem r : Nat),
      hitsRoundBoundary arities h n r rem =
        (List.range' r rem 1).any (fun idx => h + cumLogArity arities idx == n)
  | 0, _ => rfl
  | rem + 1, r => by
    unfold hitsRoundBoundary
    rw [List.range'_succ, List.any_cons, cumLogArity32_eq, hitsRoundBoundary_eq arities h n rem (r + 1)]
    cases (h + cumLogArity arities r == n) <;> rfl

private theorem allMatsHitBoundary_eq (logBlowup n : Nat) (arities : List Nat) (ms : List MatrixShape) :
    allMatsHitBoundary logBlowup n arities ms =
      ms.all (fun m => (List.range (arities.length + 1)).any fun r =>
        m.logDegree + logBlowup + cumLogArity arities r == n) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold allMatsHitBoundary
    rw [List.all_cons, hitsRoundBoundary_eq, ← List.range_eq_range', ih]
    cases ((List.range (arities.length + 1)).any fun r => m.logDegree + logBlowup + cumLogArity arities r == n) <;> rfl

private theorem scheduleValid32_eq (params : FriParams) (shape : ClaimShape) (arities : List Nat) :
    scheduleValid32 params shape arities = scheduleValid params shape arities := by
  unfold scheduleValid32 scheduleValid
  dsimp only
  rw [logMaxHeight32_eq, aritiesBoundsOk32_eq, sumNatList_eq, flattenShape32_eq, allMatsHitBoundary_eq]
  rfl

private theorem tensorNumChallenges32_eq {c : Nat} (hc : c < 2 ^ 64) :
    tensorNumChallenges32 c = tensorNumChallenges c := by
  unfold tensorNumChallenges32 tensorNumChallenges
  by_cases h : c ≤ 1
  · simp [h]
  · simp only [h, ↓reduceIte]; rw [natLog2_eq (by omega)]

private theorem mapMulE32_eq (r : GoldilocksExt3) (ws : List GoldilocksExt3) :
    mapMulE32 (ofE r) (ws.map ofE) = (ws.map fun w => r * w).map ofE := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, mapMulE32, E32.mul_ofE, ih]; rfl

private theorem takeListE32_eq :
    ∀ (n : Nat) (xs : List E32), takeListE32 n xs = xs.take n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => by unfold takeListE32; rw [List.take_succ_cons, takeListE32_eq n xs]

private theorem tensorWeightsFold_eq (len : Nat) :
    ∀ (chals acc : List GoldilocksExt3),
      tensorWeightsFold len (chals.map ofE) (acc.map ofE) =
        (chals.foldl (tensorStep len) acc).map ofE
  | [], _ => rfl
  | r :: rs, acc => by
    simp only [List.map_cons, tensorWeightsFold, List.foldl_cons]
    rw [mapMulE32_eq, ← List.map_append, takeListE32_eq, ← List.map_take]
    exact tensorWeightsFold_eq len rs (tensorStep len acc r)

private theorem tensorWeights32_eq (chals : List GoldilocksExt3) (len : Nat) :
    tensorWeights32 (chals.map ofE) len = (tensorWeights chals.toArray len).map ofE := by
  unfold tensorWeights32 tensorWeights tensorWeightsList
  by_cases h0 : len = 0
  · subst h0; simp
  · have hb : (len == 0) = false := beq_false_of_ne h0
    simp only [h0, hb, Bool.false_eq_true, ↓reduceIte]
    have h1 : [E32.one] = ([1] : List GoldilocksExt3).map ofE := by rw [List.map_singleton]; exact congrArg (· :: []) ofE_one.symm
    rw [h1, tensorWeightsFold_eq]
    apply Array.toList_inj.mp
    simp

private theorem sampleExtMany32_eq :
    ∀ (n : Nat) (s : ChallengerState),
      let (rs, s') := sampleExtMany32 n s
      let (rsS, sS) := sampleExtMany challenger3V6Single n s
      rs = rsS.map ofE ∧ s' = sS
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, s => by
    unfold sampleExtMany32 sampleExtMany
    dsimp only
    have h1 := chalSampleExt3_eq s
    cases hr1 : chalSampleExt3 s with
    | mk r s1 =>
      cases hr1S : challenger3V6Single.sampleExt s with
      | mk rS s1S =>
        rw [hr1, hr1S] at h1
        rcases h1 with ⟨rfl, rfl⟩
        have h2 := sampleExtMany32_eq n s1
        cases hr2 : sampleExtMany32 n s1 with
        | mk rs s2 =>
          cases hr2S : sampleExtMany challenger3V6Single n s1 with
          | mk rsS s2S =>
            rw [hr2, hr2S] at h2
            rcases h2 with ⟨rfl, rfl⟩
            simp only [hr1S, hr2S]
            exact ⟨rfl, trivial⟩

private theorem sampleTensorSchedule32_eq (s : ChallengerState) {maxW maxO : Nat}
    (hW : maxW < 2 ^ 64) (hO : maxO < 2 ^ 64) :
    let (sc, s') := sampleTensorSchedule32 s maxW maxO
    let (scS, sS) := TensorSchedule.sample challenger3V6Single s maxW maxO
    sc = ofTensorSchedule scS ∧ s' = sS := by
  unfold sampleTensorSchedule32 TensorSchedule.sample
  dsimp only
  rw [tensorNumChallenges32_eq hW, tensorNumChallenges32_eq hO]
  have h1 := sampleExtMany32_eq (tensorNumChallenges maxW) s
  generalize he1 : sampleExtMany32 (tensorNumChallenges maxW) s = p1 at h1 ⊢
  generalize he1S : sampleExtMany challenger3V6Single (tensorNumChallenges maxW) s = p1S at h1 ⊢
  rcases p1 with ⟨cc, s1⟩; rcases p1S with ⟨ccS, s1S⟩
  rcases h1 with ⟨hcc, hs1⟩; subst hcc; subst hs1
  have h2 := sampleExtMany32_eq (tensorNumChallenges maxO) s1
  generalize he2 : sampleExtMany32 (tensorNumChallenges maxO) s1 = p2 at h2 ⊢
  generalize he2S : sampleExtMany challenger3V6Single (tensorNumChallenges maxO) s1 = p2S at h2 ⊢
  rcases p2 with ⟨oc, s2⟩; rcases p2S with ⟨ocS, s2S⟩
  rcases h2 with ⟨hoc, hs2⟩; subst hoc; subst hs2
  refine ⟨?_, rfl⟩
  dsimp only [ofTensorSchedule]
  rw [tensorWeights32_eq ccS maxW, tensorWeights32_eq ocS maxO]
  congr 1 <;> (apply Array.toList_inj.mp; simp)

private theorem observeAll_append (s : ChallengerState)
    (xs ys : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    challenger3V6Single.observeAll s (xs ++ ys) =
      challenger3V6Single.observeAll (challenger3V6Single.observeAll s xs) ys := by
  simp [Challenger.observeAll, List.foldl_append]

private theorem observeE32Array_eq (xs : Array GoldilocksExt3) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = xs.size →
      observeE32Array (xs.map ofE) i rem s =
        challenger3V6Single.observeAll s ((xs.toList.drop i).map .ext)
  | 0, i, s, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeE32Array, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeE32Array
    have hi : i < xs.size := by omega
    have hiM : i < (xs.map ofE).size := by simpa using hi
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, chalObserveExt_eq]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Challenger.observeAll, List.foldl_cons, Array.getElem_toList]
    exact observeE32Array_eq xs rem (i + 1) _ (by omega)

private theorem observeArities32_eq :
    ∀ (arities : List Nat) (s : ChallengerState),
      (∀ a ∈ arities, a < 2 ^ 64) →
      observeArities32 arities s =
        challenger3V6Single.observeAll s (arities.map fun a => .base (fieldOfNat a))
  | [], s, _ => rfl
  | a :: as, s, hb => by
    unfold observeArities32
    have ha : a < 2 ^ 64 := hb a List.mem_cons_self
    rw [chalObserveNat_eq s ha, observeArities32_eq as _ (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
    simp [Challenger.observeAll, CertiFri.Stark.observeNat]

private theorem commitPhase32_eq (commitPowBits : Nat) (commits : Array Digest)
    (witnesses : Array Goldilocks) :
    ∀ (rounds : Nat) (s : ChallengerState),
      let r := commitPhase32 commitPowBits commits (witnesses.map ofG) rounds s
      let rS := commitPhase challenger3V6Single commitPowBits commits witnesses rounds s
      r.1 = rS.1.map ofE ∧ r.2.1 = rS.2.1 ∧ r.2.2 = rS.2.2
  | 0, _ => by simp [commitPhase32, commitPhase]
  | i + 1, s => by
    unfold commitPhase32 commitPhase
    dsimp only
    have hprev := commitPhase32_eq commitPowBits commits witnesses i s
    generalize hp : commitPhase32 commitPowBits commits (witnesses.map ofG) i s = prev at hprev ⊢
    generalize hpS : commitPhase challenger3V6Single commitPowBits commits witnesses i s = prevS at hprev ⊢
    rcases prev with ⟨betas, ok, s0⟩; rcases prevS with ⟨betasS, okS, s0S⟩
    rcases hprev with ⟨hb, hok, hs0⟩
    rw [hb, hok, hs0]
    dsimp only
    rw [chalObserveDigest_eq]
    have hw : (witnesses.map ofG).getD i F32.zero = ofG (witnesses.getD i 0) := by
      by_cases hi : i < witnesses.size
      · have hiM : i < (witnesses.map ofG).size := by simpa using hi
        rw [array_getD_lt _ _ hiM, array_getD_lt _ _ hi, Array.getElem_map]
      · have hiM : ¬ (i < (witnesses.map ofG).size) := by simpa using hi
        rw [array_getD_ge _ _ hiM, array_getD_ge _ _ hi]
        exact ofG_zero.symm
    rw [hw, chalCheckWitness_eq]
    generalize hcw : challenger3V6Single.checkWitness _ commitPowBits (witnesses.getD i 0) = pw
    rcases pw with ⟨pok, s2⟩
    have hse := chalSampleExt3_eq s2
    generalize hse1 : chalSampleExt3 s2 = b1 at hse ⊢
    generalize hse2 : challenger3V6Single.sampleExt s2 = b2 at hse ⊢
    rcases b1 with ⟨beta, s3⟩; rcases b2 with ⟨betaS, s3S⟩
    rcases hse with ⟨hbeta, hs3⟩
    rw [hbeta, hs3]
    refine ⟨?_, rfl, rfl⟩
    apply Array.toList_inj.mp; simp

private theorem transcriptFromTensorMulti32_eq (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (arities : List Nat) (values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hW : maxWidth shape < 2 ^ 64)
    (hO : maxOpeningsPerHeight params.logBlowup shape < 2 ^ 64)
    (hA : ∀ a ∈ arities, a < 2 ^ 64) :
    transcriptFromTensorMulti32 s params shape arities (values.map ofE) (ofFriProof proof) =
      ofTensorChallenges (transcriptFromTensorMulti challenger3V6Single s params shape arities values proof) := by
  unfold transcriptFromTensorMulti32 transcriptFromTensorMulti transcriptTailTensorMulti
  dsimp only [ofFriProof]
  simp only [Array.size_map, logMaxHeight32_eq, maxWidth32_eq, maxOpeningsPerHeight32_eq]
  rw [observeE32Array_eq values values.size 0 s (Nat.zero_add _), List.drop_zero]
  generalize challenger3V6Single.observeAll s (values.toList.map .ext) = s0
  have hsc := sampleTensorSchedule32_eq s0 hW hO
  generalize hs1 : sampleTensorSchedule32 s0 (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape) = sc1 at hsc ⊢
  generalize hs2 : TensorSchedule.sample challenger3V6Single s0 (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape) = sc2 at hsc ⊢
  rcases sc1 with ⟨sched, s1⟩; rcases sc2 with ⟨schedS, s1S⟩
  rcases hsc with ⟨hsched, hs1eq⟩; rw [hsched, hs1eq]
  have hcp := commitPhase32_eq params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses arities.length s1S
  generalize hc1 : commitPhase32 params.commitPowBits proof.commitPhaseCommits (proof.commitPowWitnesses.map ofG) arities.length s1S = cp1 at hcp ⊢
  generalize hc2 : commitPhase challenger3V6Single params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses arities.length s1S = cp2 at hcp ⊢
  rcases cp1 with ⟨betas, cOk, s2⟩; rcases cp2 with ⟨betasS, cOkS, s2S⟩
  rcases hcp with ⟨hbetas, hcok, hs2eq⟩; rw [hbetas, hcok, hs2eq]
  rw [observeE32Array_eq proof.finalPoly proof.finalPoly.size 0 s2S (Nat.zero_add _), List.drop_zero,
    observeArities32_eq arities _ hA, ← observeAll_append]
  have hcw := chalCheckWitness_eq
    (challenger3V6Single.observeAll s2S (finalMessageMulti arities proof.finalPoly))
    params.queryPowBits proof.queryPowWitness
  dsimp only [finalMessageMulti] at hcw ⊢
  rw [hcw]
  generalize challenger3V6Single.checkWitness _ params.queryPowBits proof.queryPowWitness = qp
  rcases qp with ⟨qOk, s4⟩
  dsimp only [ofTensorChallenges]
  congr 1
  apply Array.toList_inj.mp
  rw [chalSampleIndices_eq]
  simp [Array.emptyWithCapacity]

/-! #### Query Arithmetic, Multi-Arity Folding & Main FRI Equivalence -/

private theorem array_map_getD_ofE (xs : Array GoldilocksExt3) (i : Nat) :
    (xs.map ofE).getD i E32.zero = ofE (xs.getD i 0) := by
  by_cases hi : i < xs.size
  · have hiM : i < (xs.map ofE).size := by simpa using hi
    rw [array_getD_lt _ _ hiM, array_getD_lt _ _ hi, Array.getElem_map]
  · have hiM : ¬ (i < (xs.map ofE).size) := by simpa using hi
    rw [array_getD_ge _ _ hiM, array_getD_ge _ _ hi]
    exact ofE_zero.symm

private theorem array_map_getD_ofG (xs : Array Goldilocks) (i : Nat) :
    (xs.map ofG).getD i F32.zero = ofG (xs.getD i 0) := by
  by_cases hi : i < xs.size
  · have hiM : i < (xs.map ofG).size := by simpa using hi
    rw [array_getD_lt _ _ hiM, array_getD_lt _ _ hi, Array.getElem_map]
  · have hiM : ¬ (i < (xs.map ofG).size) := by simpa using hi
    rw [array_getD_ge _ _ hiM, array_getD_ge _ _ hi]
    exact ofG_zero.symm

private theorem tensorColAccLoop_eq (colWeights values : Array GoldilocksExt3)
    (opened : Array Goldilocks) (o : OpeningRef) :
    ∀ (rem c : Nat) (acc : GoldilocksExt3), c + rem = min o.width opened.size →
      tensorColAccLoop (colWeights.map ofE) (values.map ofE) (opened.map ofG) o.valueStart c rem (ofE acc) =
        ofE ((List.range' c rem 1).foldl (fun a k =>
          a + colWeights.getD k 0 * ((claimedRow values o).getD k 0 - ExtensionOps.embed (opened.getD k 0))) acc)
  | 0, _, _, _ => rfl
  | rem + 1, c, acc, h => by
    unfold tensorColAccLoop
    dsimp only
    rw [List.range'_succ, List.foldl_cons, array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofG,
      E32.embed_ofG, E32.sub_ofE, E32.mul_ofE, E32.add_ofE]
    have hc : c < o.width := by omega
    have hcl : (claimedRow values o).getD c 0 = values.getD (o.valueStart + c) 0 := by
      unfold claimedRow
      rw [array_getD_lt _ _ (by simp [hc]), Array.getElem_ofFn]
    rw [hcl]
    exact tensorColAccLoop_eq colWeights values opened o rem (c + 1) _ (by omega)

private theorem openedRow_queryRows (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (t batch mat : Nat) :
    openedRow (queryRows proof t) batch mat =
      match proof.inputOpenings[batch]? with
      | some bo => (bo.openedValues.getD t #[]).getD mat #[]
      | none => #[] := by
  unfold openedRow queryRows
  by_cases hb : batch < proof.inputOpenings.size
  · have hbM : batch < (proof.inputOpenings.map fun o => o.openedValues.getD t #[]).size := by simpa using hb
    rw [Array.getElem?_eq_getElem hb, array_getD_lt _ _ hbM, Array.getElem_map]
  · have hbM : ¬ (batch < (proof.inputOpenings.map fun o => o.openedValues.getD t #[]).size) := by simpa using hb
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hb), array_getD_ge _ _ hbM]
    rw [array_getD_ge _ _ (by simp)]

private theorem reducedOpeningOpsLoop_eq (sched : TensorSchedule GoldilocksExt3)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (t : Nat) (x : GoldilocksExt3) :
    ∀ (ops : List OpeningRef) (oIdx : Nat) (acc : GoldilocksExt3),
      reducedOpeningOpsLoop (ofTensorSchedule sched) (points.map ofE) (values.map ofE)
          (ofFriProof proof) t (ofE x) ops oIdx (ofE acc) =
        ofE (((ops.zipIdx oIdx).map fun (o, idx) =>
          (idx, points.getD o.pointIdx 0, claimedRow values o,
            openedRow (queryRows proof t) o.batch o.matrix)).foldl
          (fun a (idx, z, cl, op) =>
            a + tensorOpeningTerm sched.colWeights (sched.openWeights.getD idx 0) z x cl op) acc)
  | [], _, _ => rfl
  | o :: rest, oIdx, acc => by
    conv => lhs; unfold reducedOpeningOpsLoop
    dsimp only
    rw [List.zipIdx_cons, List.map_cons, List.foldl_cons, openedRow_queryRows]
    have hop :
        (if hb : o.batch < (ofFriProof proof).inputOpenings.size then
           ((ofFriProof proof).inputOpenings[o.batch].openedValues.getD t MatF32.empty).rows.getD o.matrix #[]
         else #[]) =
        (match proof.inputOpenings[o.batch]? with
         | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
         | none => #[]).map ofG := by
      dsimp only [ofFriProof]
      by_cases hb : o.batch < proof.inputOpenings.size
      · have hbM : o.batch < (proof.inputOpenings.map ofBatchOpening).size := by simpa using hb
        simp only [hbM, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hb]
        dsimp only [ofBatchOpening]
        by_cases ht : t < proof.inputOpenings[o.batch].openedValues.size
        · have htM : t < (proof.inputOpenings[o.batch].openedValues.map ofMatF).size := by simpa using ht
          rw [array_getD_lt _ _ ht, array_getD_lt _ _ htM, Array.getElem_map]
          dsimp only [ofMatF]
          by_cases hm : o.matrix < proof.inputOpenings[o.batch].openedValues[t].size
          · have hmM : o.matrix < (proof.inputOpenings[o.batch].openedValues[t].map (Array.map ofG)).size := by simpa using hm
            rw [array_getD_lt _ _ hm, array_getD_lt _ _ hmM, Array.getElem_map]
          · have hmM : ¬ (o.matrix < (proof.inputOpenings[o.batch].openedValues[t].map (Array.map ofG)).size) := by simpa using hm
            rw [array_getD_ge _ _ hm, array_getD_ge _ _ hmM]; simp
        · have htM : ¬ (t < (proof.inputOpenings[o.batch].openedValues.map ofMatF).size) := by simpa using ht
          rw [array_getD_ge _ _ ht, array_getD_ge _ _ htM]
          dsimp only [MatF32.empty]
          rw [array_getD_ge _ _ (by simp), array_getD_ge _ _ (by simp)]; simp
      · have hbM : ¬ (o.batch < (proof.inputOpenings.map ofBatchOpening).size) := by simpa using hb
        simp only [hbM, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hb), Array.map_empty]
    have hcw : (ofTensorSchedule sched).colWeights = sched.colWeights.map ofE := rfl
    have how : (ofTensorSchedule sched).openWeights = sched.openWeights.map ofE := rfl
    rw [hop, hcw, how, Array.size_map, array_map_getD_ofE, array_map_getD_ofE,
      ← ofE_zero, tensorColAccLoop_eq sched.colWeights values _ o _ 0 GoldilocksExt3.zero (Nat.zero_add _),
      ← List.range_eq_range', E32.sub_ofE, E32.inv_ofE, E32.mul_ofE, E32.mul_ofE, E32.add_ofE]
    have hclsz : (claimedRow values o).size = o.width := by simp [claimedRow]
    have hterm :
        acc.add (((sched.openWeights.getD oIdx 0).mul
          ((List.range (min o.width (match proof.inputOpenings[o.batch]? with
            | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
            | none => #[]).size)).foldl
            (fun a k => a + sched.colWeights.getD k 0 *
              ((claimedRow values o).getD k 0 - ExtensionOps.embed
                ((match proof.inputOpenings[o.batch]? with
                  | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
                  | none => #[]).getD k 0))) GoldilocksExt3.zero)).mul
          ((points.getD o.pointIdx 0).sub x).inv) =
        acc + tensorOpeningTerm sched.colWeights (sched.openWeights.getD oIdx 0)
          (points.getD o.pointIdx 0) x (claimedRow values o)
          (match proof.inputOpenings[o.batch]? with
            | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
            | none => #[]) := by
      unfold tensorOpeningTerm tensorColAcc; rw [hclsz]; rfl
    rw [hterm]
    exact reducedOpeningOpsLoop_eq sched points values proof t x rest (oIdx + 1) _

private theorem buildLevelArr32_eq (logBlowup n : Nat) (shape : ClaimShape) (arities : List Nat) :
    buildLevelArr32 logBlowup n shape arities 0 (arities.length + 1)
        (Array.emptyWithCapacity (arities.length + 1)) =
      Array.ofFn (n := arities.length + 1) fun r =>
        levelOpenings logBlowup shape n (cumLogArity arities r.val) :=
  pushLoop_eq_ofFn _ (buildLevelArr32 logBlowup n shape arities) (fun _ _ => rfl)
    (fun r rem acc _ => by
      conv => lhs; unfold buildLevelArr32
      dsimp only
      rw [cumLogArity32_eq, openingRefs32_eq, filterLevelOpenings_eq]; rfl) _

private theorem buildReducedOpenings32_eq (n : Nat) (arities : List Nat)
    (levelArr : Array (List OpeningRef)) (sched : TensorSchedule GoldilocksExt3)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (t index : Nat) (hn : n ≤ 32) (hsum : arities.sum ≤ n) :
    buildReducedOpenings32 n arities levelArr (ofTensorSchedule sched)
        (points.map ofE) (values.map ofE) (ofFriProof proof) t index 0 (arities.length + 1)
        (Array.emptyWithCapacity (arities.length + 1)) =
      (reducedOpeningsTensorMulti (F := Goldilocks) n arities (fun r => levelArr.getD r [])
        sched points values (queryRows proof t) index).map ofE := by
  rw [reducedOpeningsTensorMulti, array_map_ofFn]
  exact pushLoop_eq_ofFn _ (buildReducedOpenings32 n arities levelArr (ofTensorSchedule sched)
      (points.map ofE) (values.map ofE) (ofFriProof proof) t index)
    (fun _ _ => rfl) (fun r rem acc _ => by
      conv => lhs; unfold buildReducedOpenings32
      dsimp only
      have hcum : cumLogArity arities r ≤ n := Nat.le_trans (cumLogArity_le_sum arities r) hsum
      rw [cumLogArity32_eq, cosetPoint32_eq hn hcum, ← ofE_zero,
        reducedOpeningOpsLoop_eq sched points values proof t _ (levelArr.getD r []) 0 GoldilocksExt3.zero]
      rfl) _

private theorem foldRow32_eq (beta : GoldilocksExt3) (x : Goldilocks) (e0 e1 : GoldilocksExt3) :
    foldRow32 (ofE beta) (ofG x) (ofE e0) (ofE e1) = ofE (foldRow beta x e0 e1) := by
  unfold foldRow32 foldRow
  rw [F32.neg_ofG, F32.sub_ofG, E32.embed_ofG, E32.embed_ofG, E32.inv_ofE, E32.sub_ofE,
    E32.sub_ofE, E32.mul_ofE, E32.mul_ofE, E32.add_ofE]
  rfl

private theorem placeRowMulti32_eq (arity : Nat) (folded : GoldilocksExt3)
    (siblings : Array GoldilocksExt3) (indexInGroup : Nat) :
    placeRowMulti32 arity (ofE folded) (siblings.map ofE) indexInGroup =
      (placeRowMulti arity folded siblings indexInGroup).map ofE := by
  unfold placeRowMulti32 placeRowMulti
  rw [array_map_ofFn]
  exact pushLoop_eq_ofFn _ (placeRowMultiLoop arity (ofE folded) (siblings.map ofE) indexInGroup)
    (fun _ _ => rfl) (fun j rem acc _ => by
      conv => lhs; unfold placeRowMultiLoop
      dsimp only
      by_cases he : j = indexInGroup
      · simp [he]
      · have hb : (j == indexInGroup) = false := beq_false_of_ne he
        simp only [he, hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : j < indexInGroup
        · simp only [hlt, ↓reduceIte, array_map_getD_ofE]
        · simp only [hlt, ↓reduceIte, array_map_getD_ofE]) _

private theorem foldRowMulti32_eq (n : Nat) (hn : n ≤ 32) :
    ∀ (a curLevel groupIdx : Nat) (beta : GoldilocksExt3) (evals : Array GoldilocksExt3),
      curLevel + a ≤ n →
      foldRowMulti32 n a curLevel groupIdx (ofE beta) (evals.map ofE) =
        ofE (foldRowMulti (F := Goldilocks) n a curLevel groupIdx beta evals)
  | 0, _, _, _, evals, _ => by
    unfold foldRowMulti32 foldRowMulti
    exact array_map_getD_ofE evals 0
  | a + 1, curLevel, groupIdx, beta, evals, hle => by
    unfold foldRowMulti32 foldRowMulti
    dsimp only
    have hstep :
        foldRowStepLoop n curLevel groupIdx a (ofE beta) (evals.map ofE) 0 (2 ^ a)
            (Array.emptyWithCapacity (2 ^ a)) =
          (Array.ofFn (n := 2 ^ a) fun r =>
            foldRow beta (domainPoint (F := Goldilocks) n curLevel (2 * (groupIdx * 2 ^ a + r.val)))
              (evals.getD (2 * r.val) 0) (evals.getD (2 * r.val + 1) 0)).map ofE := by
      rw [array_map_ofFn]
      exact pushLoop_eq_ofFn _ (foldRowStepLoop n curLevel groupIdx a (ofE beta) (evals.map ofE))
        (fun _ _ => rfl) (fun r rem acc _ => by
          conv => lhs; unfold foldRowStepLoop
          dsimp only
          rw [domainPoint32_eq hn (by omega), array_map_getD_ofE, array_map_getD_ofE, foldRow32_eq]) _
    rw [hstep, E32.mul_ofE]
    exact foldRowMulti32_eq n hn a (curLevel + 1) groupIdx (beta * beta) _ (by omega)

private theorem siblingsMulti32_eq
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (i t : Nat) :
    siblingsMulti32 (ofFriProof proof) i t = (siblingsMulti proof i t).map ofE := by
  unfold siblingsMulti32 siblingsMulti ofFriProof
  dsimp only
  by_cases hi : i < proof.commitPhaseOpenings.size
  · have hiM : i < (proof.commitPhaseOpenings.map ofCommitPhaseStep).size := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hi]
    dsimp only [ofCommitPhaseStep]
    by_cases ht : t < proof.commitPhaseOpenings[i].siblingValues.size
    · have htM : t < (proof.commitPhaseOpenings[i].siblingValues.map (Array.map ofE)).size := by simpa using ht
      rw [array_getD_lt _ _ ht, array_getD_lt _ _ htM, Array.getElem_map]
    · have htM : ¬ (t < (proof.commitPhaseOpenings[i].siblingValues.map (Array.map ofE)).size) := by simpa using ht
      rw [array_getD_ge _ _ ht, array_getD_ge _ _ htM]; simp
  · have hiM : ¬ (i < (proof.commitPhaseOpenings.map ofCommitPhaseStep).size) := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hi), Array.map_empty]

private theorem foldChainMulti32_eq (n : Nat) (arities : List Nat) (ros : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (betas : Array GoldilocksExt3) (t index : Nat) (hn : n ≤ 32) (hsum : arities.sum ≤ n) :
    ∀ k : Nat, k ≤ arities.length →
      let r := foldChainMulti32 n arities (ros.map ofE) (ofFriProof proof) (betas.map ofE) t index k
      let rS := foldChainMulti (F := Goldilocks) n arities ros (fun i => siblingsMulti proof i t) betas index k
      r.1 = ofE rS.1 ∧ r.2 = rS.2.map (Array.map ofE)
  | 0, _ => ⟨array_map_getD_ofE ros 0, rfl⟩
  | i + 1, hi => by
    unfold foldChainMulti32 foldChainMulti
    dsimp only
    have hprev := foldChainMulti32_eq n arities ros proof betas t index hn hsum i (by omega)
    generalize hp : foldChainMulti32 n arities (ros.map ofE) (ofFriProof proof) (betas.map ofE) t index i = prev at hprev ⊢
    generalize hpS : foldChainMulti (F := Goldilocks) n arities ros (fun j => siblingsMulti proof j t) betas index i = prevS at hprev ⊢
    rcases prev with ⟨pv, pr⟩; rcases prevS with ⟨pvS, prS⟩
    rcases hprev with ⟨hpv, hpr⟩; rw [hpv, hpr]
    dsimp only
    rw [listGetDNat_eq]
    have hiL : i < arities.length := by omega
    have hget : arities.getD i 1 = arities[i] := by simp [List.getD, hiL]
    have hcum : cumLogArity arities i + arities.getD i 1 ≤ n := by
      rw [hget, ← cumLogArity_succ arities hiL]
      exact Nat.le_trans (cumLogArity_le_sum arities (i + 1)) hsum
    rw [cumLogArity32_eq, siblingsMulti32_eq, placeRowMulti32_eq, array_map_getD_ofE,
      foldRowMulti32_eq n hn _ _ _ _ _ hcum, E32.powTwo_ofE, array_map_getD_ofE,
      E32.mul_ofE, E32.add_ofE]
    refine ⟨rfl, ?_⟩
    simp [List.map_append]

private theorem openingWidthsOkLoop_eq
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (t : Nat) (os : List OpeningRef) :
    openingWidthsOkLoop (ofFriProof proof) t os =
      os.all (fun o => (openedRow (queryRows proof t) o.batch o.matrix).size == o.width) := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    conv => lhs; unfold openingWidthsOkLoop
    dsimp only
    rw [List.all_cons, openedRow_queryRows]
    have hsz :
        (if hb : o.batch < (ofFriProof proof).inputOpenings.size then
           ((ofFriProof proof).inputOpenings[o.batch].openedValues.getD t MatF32.empty).rows.getD o.matrix #[]
         else #[]).size =
        (match proof.inputOpenings[o.batch]? with
         | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
         | none => #[]).size := by
      dsimp only [ofFriProof]
      by_cases hb : o.batch < proof.inputOpenings.size
      · have hbM : o.batch < (proof.inputOpenings.map ofBatchOpening).size := by simpa using hb
        simp only [hbM, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hb]
        dsimp only [ofBatchOpening]
        by_cases ht : t < proof.inputOpenings[o.batch].openedValues.size
        · have htM : t < (proof.inputOpenings[o.batch].openedValues.map ofMatF).size := by simpa using ht
          rw [array_getD_lt _ _ ht, array_getD_lt _ _ htM, Array.getElem_map]
          dsimp only [ofMatF]
          by_cases hm : o.matrix < proof.inputOpenings[o.batch].openedValues[t].size
          · have hmM : o.matrix < (proof.inputOpenings[o.batch].openedValues[t].map (Array.map ofG)).size := by simpa using hm
            rw [array_getD_lt _ _ hm, array_getD_lt _ _ hmM, Array.getElem_map, Array.size_map]
          · have hmM : ¬ (o.matrix < (proof.inputOpenings[o.batch].openedValues[t].map (Array.map ofG)).size) := by simpa using hm
            rw [array_getD_ge _ _ hm, array_getD_ge _ _ hmM]
            rfl
        · have htM : ¬ (t < (proof.inputOpenings[o.batch].openedValues.map ofMatF).size) := by simpa using ht
          rw [array_getD_ge _ _ ht, array_getD_ge _ _ htM]
          dsimp only [MatF32.empty]
          rw [array_getD_ge _ _ (by simp), array_getD_ge _ _ (by simp)]
          rfl
      · have hbM : ¬ (o.batch < (proof.inputOpenings.map ofBatchOpening).size) := by simpa using hb
        simp only [hbM, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hb)]
        rfl
    rw [hsz, ih]
    cases ((match proof.inputOpenings[o.batch]? with
      | some bo => (bo.openedValues.getD t #[]).getD o.matrix #[]
      | none => #[]).size == o.width) <;> rfl

private theorem pointsDistinctLoop_eq (n index : Nat) (points : Array GoldilocksExt3) (hn : n ≤ 32) :
    ∀ (ps : List PointRef) (pointIdx : Nat),
      pointsDistinctLoop n index (points.map ofE) ps pointIdx =
        (ps.zipIdx pointIdx).all fun (p, idx) =>
          !(points.getD idx 0 -
            cosetPoint (F := Goldilocks) n (n - p.logHeight) (index >>> (n - p.logHeight)) == 0)
  | [], _ => rfl
  | p :: rest, pointIdx => by
    unfold pointsDistinctLoop
    dsimp only
    rw [List.zipIdx_cons, List.all_cons, array_map_getD_ofE, cosetPoint32_eq hn (Nat.sub_le _ _),
      E32.sub_ofE, ← ofE_zero, E32.beq_ofE, pointsDistinctLoop_eq n index points hn rest (pointIdx + 1)]
    cases (points.getD pointIdx 0 - cosetPoint (F := Goldilocks) n (n - p.logHeight) (index >>> (n - p.logHeight)) == 0) <;> rfl

private theorem checkQueryTensorMulti32_eq (params : FriParams) (shape : ClaimShape)
    (arities : List Nat) (levelArr : Array (List OpeningRef))
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (ch : TensorChallenges GoldilocksExt3) (t index : Nat)
    (hn : logMaxHeight params.logBlowup shape ≤ 32)
    (hsum : arities.sum ≤ logMaxHeight params.logBlowup shape) :
    checkQueryTensorMulti32 params shape arities levelArr (points.map ofE) (values.map ofE)
        (ofFriProof proof) (ofTensorChallenges ch) t index =
      ofQueryResultMulti (checkQueryTensorMulti (F := Goldilocks) params shape arities
        (fun r => levelArr.getD r []) points values proof ch t index) := by
  unfold checkQueryTensorMulti32 checkQueryTensorMulti
  dsimp only [ofTensorChallenges, ofQueryResultMulti]
  rw [logMaxHeight32_eq, buildReducedOpenings32_eq _ arities levelArr ch.schedule points values proof t index hn hsum]
  have hfc := foldChainMulti32_eq (logMaxHeight params.logBlowup shape) arities
    (reducedOpeningsTensorMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape) arities
      (fun r => levelArr.getD r []) ch.schedule points values (queryRows proof t) index)
    proof ch.betas t index hn hsum arities.length (Nat.le_refl _)
  generalize hfc1 : foldChainMulti32 (logMaxHeight params.logBlowup shape) arities _ (ofFriProof proof)
    (ch.betas.map ofE) t index arities.length = ch1 at hfc ⊢
  generalize hfc2 : foldChainMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape) arities _
    (fun i => siblingsMulti proof i t) ch.betas index arities.length = ch2 at hfc ⊢
  rcases ch1 with ⟨cv, cr⟩; rcases ch2 with ⟨cvS, crS⟩
  rcases hfc with ⟨hcv, hcr⟩; rw [hcv, hcr]
  have hfp : (ofFriProof proof).finalPoly = proof.finalPoly.map ofE := rfl
  rw [openingRefs32_eq, openingWidthsOkLoop_eq, pointRefs32_eq, pointsDistinctLoop_eq _ _ _ hn,
    array_map_getD_ofE, ← ofE_zero, E32.beq_ofE, sumNatList_eq, domainPoint32_eq hn hsum,
    E32.embed_ofG, hfp, horner32_eq, E32.beq_ofE]
  rfl

private theorem batchDimsLoop_toList (logBlowup : Nat) :
    ∀ (ms : List MatrixShape) (acc : Array Dimensions),
      (batchDimsLoop logBlowup ms acc).toList =
        acc.toList ++ ms.map fun m => ⟨m.width, m.logDegree + logBlowup⟩
  | [], acc => by simp [batchDimsLoop]
  | m :: ms, acc => by
    unfold batchDimsLoop
    rw [batchDimsLoop_toList logBlowup ms _, Array.toList_push, List.map_cons,
      List.append_assoc, List.singleton_append]

private theorem batchDimsLoop_eq (logBlowup : Nat) (ms : List MatrixShape) :
    batchDimsLoop logBlowup ms #[] = batchDims logBlowup ms := by
  apply Array.toList_inj.mp
  rw [batchDimsLoop_toList, Array.toList_empty, List.nil_append, batchDims, List.toList_toArray]

private theorem shiftIndicesLoop_eq (indices : Array Nat) (shift numQueries : Nat) :
    shiftIndicesLoop indices shift 0 numQueries (Array.emptyWithCapacity numQueries) =
      Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> shift :=
  pushLoop_eq_ofFn _ (shiftIndicesLoop indices shift) (fun _ _ => rfl) (fun _ _ _ _ => rfl) _

private theorem inputChecksLoop32_eq (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest)))
    (indices : Array Nat) :
    inputChecksLoop32 params shape (logMaxHeight params.logBlowup shape) commitments
        (inputOpenings.map ofBatchOpening) indices 0 shape.length =
      inputChecks v6InputMmcs params shape commitments inputOpenings indices := by
  have hdef : inputChecks v6InputMmcs params shape commitments inputOpenings indices =
      (List.range shape.length).all (fun b =>
        if h1 : b < commitments.size then
          if h2 : b < inputOpenings.size then
            let dims := batchDims params.logBlowup (shape.getD b [])
            v6InputMmcs.verifyMultiBatch commitments[b] dims
              (Array.ofFn (n := params.numQueries) fun t =>
                indices.getD t.val 0 >>> (logMaxHeight params.logBlowup shape - Merkle.maxLogHeight dims.toList))
              inputOpenings[b].openedValues inputOpenings[b].openingProof
          else false
        else false) := by
    unfold inputChecks
    dsimp only
    congr 1; funext b
    by_cases h1 : b < commitments.size
    · rw [Array.getElem?_eq_getElem h1]
      by_cases h2 : b < inputOpenings.size
      · have hget : @GetElem?.getElem? (Array (BatchOpening Goldilocks v6InputMmcs.MultiProof)) Nat _ _ _ inputOpenings b =
            some inputOpenings[b] :=
          Array.getElem?_eq_getElem (xs := (inputOpenings : Array (BatchOpening Goldilocks v6InputMmcs.MultiProof))) h2
        rw [hget]; simp [h1, h2]
      · have hget : @GetElem?.getElem? (Array (BatchOpening Goldilocks v6InputMmcs.MultiProof)) Nat _ _ _ inputOpenings b =
            none :=
          Array.getElem?_eq_none (xs := (inputOpenings : Array (BatchOpening Goldilocks v6InputMmcs.MultiProof))) (Nat.le_of_not_lt h2)
        rw [hget]; simp [h1, h2]
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h1)]; simp [h1]
  rw [hdef]
  refine allRangeLoop_eq _
    (inputChecksLoop32 params shape (logMaxHeight params.logBlowup shape) commitments
      (inputOpenings.map ofBatchOpening) indices)
    (fun _ => rfl) (fun b rem _ => ?_)
  conv => lhs; unfold inputChecksLoop32
  dsimp only
  by_cases h1 : b < commitments.size
  · by_cases h2 : b < inputOpenings.size
    · have hbM : b < (inputOpenings.map ofBatchOpening).size := by simpa using h2
      simp only [h1, h2, hbM, ↓reduceDIte, Array.getElem_map, ofBatchOpening,
        listGetDMatShapes_eq, batchDimsLoop_eq, arrayToListDims_eq, dimsMaxLogHeight_eq,
        shiftIndicesLoop_eq, verifyInputMmcs32_eq]
    · simp [h1, h2]
  · simp [h1]

private theorem collectRoundRows_eq (results : Array (QueryResultMulti GoldilocksExt3))
    (round numQueries : Nat) :
    collectRoundRows (results.map ofQueryResultMulti) round 0 numQueries
        (Array.emptyWithCapacity numQueries) =
      (Array.ofFn (n := numQueries) fun t =>
        #[((results.map (·.rows)).getD t.val []).getD round #[]]).map ofMatE := by
  rw [array_map_ofFn]
  exact pushLoop_eq_ofFn _ (collectRoundRows (results.map ofQueryResultMulti) round)
    (fun _ _ => rfl) (fun t rem acc _ => by
      conv => lhs; unfold collectRoundRows
      dsimp only [ofMatE]
      congr 1; congr 1
      rw [listGetDE32Arr_eq]
      have hrow : ((results.map ofQueryResultMulti).getD t { ok := false, rows := [] }).rows.getD round #[] =
          (((results.map (·.rows)).getD t []).getD round #[]).map ofE := by
        by_cases ht : t < results.size
        · have ht1 : t < (results.map ofQueryResultMulti).size := by simpa using ht
          have ht2 : t < (results.map (·.rows)).size := by simpa using ht
          rw [array_getD_lt _ _ ht1, array_getD_lt _ _ ht2, Array.getElem_map, Array.getElem_map]
          dsimp only [ofQueryResultMulti]
          by_cases hr : round < results[t].rows.length
          · simp [List.getD, hr]
          · simp [List.getD, hr]
        · have ht1 : ¬ (t < (results.map ofQueryResultMulti).size) := by simpa using ht
          have ht2 : ¬ (t < (results.map (·.rows)).size) := by simpa using ht
          rw [array_getD_ge _ _ ht1, array_getD_ge _ _ ht2]
          simp [List.getD]
      rw [hrow]
      congr 1; apply Array.toList_inj.mp; simp) _

private theorem commitChecksMultiLoop32_eq (numQueries n : Nat) (arities : List Nat)
    (commits : Array Digest) (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)))
    (indices : Array Nat) (results : Array (QueryResultMulti GoldilocksExt3)) :
    commitChecksMultiLoop32 numQueries n arities commits (openings.map ofCommitPhaseStep) indices
        (results.map ofQueryResultMulti) 0 arities.length =
      commitChecksMulti v6FriMmcs numQueries n arities commits openings indices
        (results.map (·.rows)) := by
  have hdef : commitChecksMulti v6FriMmcs numQueries n arities commits openings indices
        (results.map (·.rows)) =
      (List.range arities.length).all (fun i =>
        if h1 : i < commits.size then
          if h2 : i < openings.size then
            let a := arities.getD i 1
            let cumNext := cumLogArity arities (i + 1)
            v6FriMmcs.verifyMultiBatch commits[i] #[⟨2 ^ a, n - cumNext⟩]
              (Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> cumNext)
              (Array.ofFn (n := numQueries) fun t => #[((results.map (·.rows)).getD t.val []).getD i #[]])
              openings[i].openingProof
          else false
        else false) := by
    unfold commitChecksMulti
    dsimp only
    congr 1; funext i
    by_cases h1 : i < commits.size
    · rw [Array.getElem?_eq_getElem h1]
      by_cases h2 : i < openings.size
      · have hget : @GetElem?.getElem? (Array (CommitPhaseStep GoldilocksExt3 v6FriMmcs.MultiProof)) Nat _ _ _ openings i =
            some openings[i] :=
          Array.getElem?_eq_getElem (xs := (openings : Array (CommitPhaseStep GoldilocksExt3 v6FriMmcs.MultiProof))) h2
        rw [hget]; simp [h1, h2]
      · have hget : @GetElem?.getElem? (Array (CommitPhaseStep GoldilocksExt3 v6FriMmcs.MultiProof)) Nat _ _ _ openings i =
            none :=
          Array.getElem?_eq_none (xs := (openings : Array (CommitPhaseStep GoldilocksExt3 v6FriMmcs.MultiProof))) (Nat.le_of_not_lt h2)
        rw [hget]; simp [h1, h2]
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h1)]; simp [h1]
  rw [hdef]
  refine allRangeLoop_eq _
    (commitChecksMultiLoop32 numQueries n arities commits (openings.map ofCommitPhaseStep) indices
      (results.map ofQueryResultMulti))
    (fun _ => rfl) (fun i rem _ => ?_)
  conv => lhs; unfold commitChecksMultiLoop32
  dsimp only
  by_cases h1 : i < commits.size
  · by_cases h2 : i < openings.size
    · have hiM : i < (openings.map ofCommitPhaseStep).size := by simpa using h2
      simp only [h1, h2, hiM, ↓reduceDIte, Array.getElem_map, ofCommitPhaseStep,
        listGetDNat_eq, cumLogArity32_eq, shiftIndicesLoop_eq,
        collectRoundRows_eq, verifyFriMmcs32_eq]
    · simp [h1, h2]
  · simp [h1]

private theorem friMatsOk_eq (logBlowup logFinal : Nat) (ms : List MatrixShape) :
    friMatsOk logBlowup logFinal ms =
      ms.all (fun m => m.numPoints != 0 && decide (logFinal ≤ m.logDegree + logBlowup)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold friMatsOk
    rw [List.all_cons, ih]
    cases (m.numPoints != 0 && decide (logFinal ≤ m.logDegree + logBlowup)) <;> rfl

private theorem allSibSizesOk_eq (sibs : Array (Array GoldilocksExt3)) (want : Nat) :
    allSibSizesOk (sibs.map (Array.map ofE)) want 0 sibs.size = sibs.all (·.size == want) :=
  allArrayLoop_eq sibs (·.size == want) (allSibSizesOk (sibs.map (Array.map ofE)) want)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold allSibSizesOk
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map])

private theorem commitOpeningsShapeOk_eq (arities : List Nat) (numQueries : Nat)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) :
    commitOpeningsShapeOk arities numQueries (openings.map ofCommitPhaseStep) 0 arities.length =
      (List.range arities.length).all (fun i =>
        match openings[i]? with
        | some o =>
          let a := arities.getD i 1
          o.logArity == a && o.siblingValues.size == numQueries &&
            o.siblingValues.all (·.size == 2 ^ a - 1)
        | none => false) :=
  allRangeLoop_eq _ (commitOpeningsShapeOk arities numQueries (openings.map ofCommitPhaseStep))
    (fun _ => rfl) (fun i rem _ => by
      conv => lhs; unfold commitOpeningsShapeOk
      dsimp only
      by_cases hi : i < openings.size
      · simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hi,
          ofCommitPhaseStep, listGetDNat_eq, allSibSizesOk_eq]
      · simp [Array.size_map, hi])

private theorem allOpenedMatCountsOk_eq (vals : Array (Array (Array Goldilocks))) (want : Nat) :
    allOpenedMatCountsOk (vals.map ofMatF) want 0 vals.size =
      vals.all (·.size == want) :=
  allArrayLoop_eq vals (·.size == want)
    (allOpenedMatCountsOk (vals.map ofMatF) want)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold allOpenedMatCountsOk
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map, ofMatF])

private theorem inputOpeningsShapeOk_eq (shape : ClaimShape) (numQueries : Nat)
    (openings : Array (BatchOpening Goldilocks (PrunedPaths Digest))) :
    inputOpeningsShapeOk shape numQueries (openings.map ofBatchOpening) 0 shape.length =
      (List.range shape.length).all (fun b =>
        match openings[b]? with
        | some o => o.openedValues.size == numQueries && o.openedValues.all (·.size == (shape.getD b []).length)
        | none => false) :=
  allRangeLoop_eq _ (inputOpeningsShapeOk shape numQueries (openings.map ofBatchOpening))
    (fun _ => rfl) (fun b rem _ => by
      conv => lhs; unfold inputOpeningsShapeOk
      by_cases hb : b < openings.size
      · simp only [Array.size_map, hb, ↓reduceDIte, Array.getElem_map, Array.getElem?_eq_getElem hb,
          ofBatchOpening, listGetDMatShapes_eq, allOpenedMatCountsOk_eq]
      · simp [Array.size_map, hb])

private theorem shapeOkMultiArity32_eq (arities : List Nat) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    shapeOkMultiArity32 arities params shape commitments (points.map ofE) (values.map ofE)
        (ofFriProof proof) =
      shapeOkMultiArity (F := Goldilocks) arities params shape commitments points values proof := by
  unfold shapeOkMultiArity32 shapeOkMultiArity
  dsimp only [ofFriProof]
  have hd1 : decide (logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) =
      decide (logMaxHeight params.logBlowup shape ≤ 32) := rfl
  have hd2 : (fun m : MatrixShape => m.numPoints != 0 && decide (params.logFinalHeight ≤ m.logDegree + params.logBlowup)) =
      (fun m : MatrixShape => m.numPoints != 0 && decide (params.logBlowup + params.logFinalPolyLen ≤ m.logDegree + params.logBlowup)) := rfl
  have hd3 : params.finalPolyLen = 2 ^ params.logFinalPolyLen := rfl
  simp only [Array.size_map, logMaxHeight32_eq, flattenShape32_eq, pointRefs32_eq, claimCount32_eq,
    friMatsOk_eq, scheduleValid32_eq, commitOpeningsShapeOk_eq, inputOpeningsShapeOk_eq,
    hd1, hd2, hd3, Bool.and_assoc]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  congr 1
  · congr 1; funext i; cases proof.commitPhaseOpenings[i]? <;> rfl
  · congr 1; congr 1; congr 1; funext b; cases proof.inputOpenings[b]? <;> rfl

private theorem verifyClaimsFromTensorMultiArity32_eq (s : ChallengerState) (params : FriParams)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hW : maxWidth (claimShape claims) < 2 ^ 64)
    (hO : maxOpeningsPerHeight params.logBlowup (claimShape claims) < 2 ^ 64)
    (hM : params.maxLogArity < 2 ^ 64) :
    verifyClaimsFromTensorMultiArity32 s params (claims.map ofCommitmentOpening) (ofFriProof proof) =
      Fri.verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Single s params claims proof := by
  unfold verifyClaimsFromTensorMultiArity32 Fri.verifyClaimsFromTensorMultiArity
    Fri.verifyFromTensorMultiArity Fri.verifyFromTensorWithSchedule
  simp only [Array.size_map, widthsUniform32Loop_eq]
  cases widthsUniform claims with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      claimShape32_eq, collectCommitments32_eq, collectClaimPoints32_eq, collectClaimValues32_eq,
      scheduleOfShape32_eq, shapeOkMultiArity32_eq]
    cases hsh : shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params (claimShape claims))
        params (claimShape claims) (claims.map (·.commitment)) (claimPoints claims)
        (claimValues claims) proof with
    | false =>
      have hshR : shapeOkMultiArity (F := Goldilocks)
          (InputProof := v6InputMmcs.MultiProof) (CommitProof := v6FriMmcs.MultiProof)
          (scheduleOfShape params (claimShape claims)) params (claimShape claims)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof = false := hsh
      rw [hshR]; rfl
    | true =>
      have hshR : shapeOkMultiArity (F := Goldilocks)
          (InputProof := v6InputMmcs.MultiProof) (CommitProof := v6FriMmcs.MultiProof)
          (scheduleOfShape params (claimShape claims)) params (claimShape claims)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof = true := hsh
      rw [hshR]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      have hsh' := hsh
      unfold shapeOkMultiArity at hsh'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh'
      have hn : logMaxHeight params.logBlowup (claimShape claims) ≤ 32 := hsh'.1.1.1.1.1.1.1.1.1.1.1.2
      have hsv : scheduleValid params (claimShape claims) (scheduleOfShape params (claimShape claims)) = true :=
        hsh'.1.1.1.1.1.1.1.1.1.1.2
      unfold scheduleValid at hsv
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hsv
      have hA : ∀ a ∈ scheduleOfShape params (claimShape claims), a < 2 ^ 64 := by
        intro a ha; have := (hsv.1.1 a ha).2; omega
      have hsum : (scheduleOfShape params (claimShape claims)).sum ≤ logMaxHeight params.logBlowup (claimShape claims) := by
        omega
      unfold verifyWithTensorMulti
      rw [transcriptFromTensorMulti32_eq s params (claimShape claims) _ (claimValues claims) proof hW hO hA,
        logMaxHeight32_eq, buildLevelArr32_eq]
      let ch := transcriptFromTensorMulti challenger3V6Single s params (claimShape claims)
          (scheduleOfShape params (claimShape claims)) (claimValues claims) proof
      let levelArr := Array.ofFn (n := (scheduleOfShape params (claimShape claims)).length + 1) fun r =>
          levelOpenings params.logBlowup (claimShape claims) (logMaxHeight params.logBlowup (claimShape claims))
            (cumLogArity (scheduleOfShape params (claimShape claims)) r.val)
      have hres :
          checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
              levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
              (ofFriProof proof) (ofTensorChallenges ch) 0 params.numQueries
              (Array.emptyWithCapacity params.numQueries) =
            (Array.ofFn (n := params.numQueries) fun t =>
              checkQueryTensorMulti (F := Goldilocks) params (claimShape claims)
                (scheduleOfShape params (claimShape claims)) (fun r => levelArr.getD r [])
                (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)).map
              ofQueryResultMulti := by
        rw [array_map_ofFn]
        exact pushLoop_eq_ofFn _
          (checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
            levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
            (ofFriProof proof) (ofTensorChallenges ch))
          (fun _ _ => rfl) (fun t rem acc _ => by
            conv => lhs; unfold checkAllQueriesLoop
            have hind : (ofTensorChallenges ch).indices = ch.indices := rfl
            rw [hind, checkQueryTensorMulti32_eq params (claimShape claims) _ levelArr _ _ proof ch t _ hn hsum]) _
      change
        ((ofTensorChallenges ch).powOk && (ofTensorChallenges ch).indices.size == params.numQueries &&
          indicesBoundLoop (ofTensorChallenges ch).indices (2 ^ logMaxHeight params.logBlowup (claimShape claims)) 0 params.numQueries &&
          inputChecksLoop32 params (claimShape claims) (logMaxHeight params.logBlowup (claimShape claims))
            (claims.map (·.commitment)) (ofFriProof proof).inputOpenings (ofTensorChallenges ch).indices 0 (claimShape claims).length &&
          allQueriesOkLoop
            (checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
              levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
              (ofFriProof proof) (ofTensorChallenges ch) 0 params.numQueries
              (Array.emptyWithCapacity params.numQueries)) 0
            (checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
              levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
              (ofFriProof proof) (ofTensorChallenges ch) 0 params.numQueries
              (Array.emptyWithCapacity params.numQueries)).size &&
          commitChecksMultiLoop32 params.numQueries (logMaxHeight params.logBlowup (claimShape claims))
            (scheduleOfShape params (claimShape claims)) (ofFriProof proof).commitPhaseCommits
            (ofFriProof proof).commitPhaseOpenings (ofTensorChallenges ch).indices
            (checkAllQueriesLoop params (claimShape claims) (scheduleOfShape params (claimShape claims))
              levelArr ((claimPoints claims).map ofE) ((claimValues claims).map ofE)
              (ofFriProof proof) (ofTensorChallenges ch) 0 params.numQueries
              (Array.emptyWithCapacity params.numQueries)) 0 (scheduleOfShape params (claimShape claims)).length) =
        (ch.powOk && ch.indices.size == params.numQueries &&
          (List.range params.numQueries).all (fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup (claimShape claims))) &&
          inputChecks v6InputMmcs params (claimShape claims) (claims.map (·.commitment)) proof.inputOpenings ch.indices &&
          (Array.ofFn (n := params.numQueries) fun t =>
            checkQueryTensorMulti (F := Goldilocks) params (claimShape claims)
              (scheduleOfShape params (claimShape claims)) (fun r => levelArr.getD r [])
              (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)).all (·.ok) &&
          commitChecksMulti v6FriMmcs params.numQueries (logMaxHeight params.logBlowup (claimShape claims))
            (scheduleOfShape params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
            ((Array.ofFn (n := params.numQueries) fun t =>
              checkQueryTensorMulti (F := Goldilocks) params (claimShape claims)
                (scheduleOfShape params (claimShape claims)) (fun r => levelArr.getD r [])
                (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)).map (·.rows)))
      rw [hres]
      dsimp only [ofTensorChallenges, ofFriProof]
      simp only [Array.size_map]
      have hib : indicesBoundLoop ch.indices (2 ^ logMaxHeight params.logBlowup (claimShape claims)) 0 params.numQueries =
          (List.range params.numQueries).all fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup (claimShape claims)) :=
        allRangeLoop_eq _ (indicesBoundLoop ch.indices (2 ^ logMaxHeight params.logBlowup (claimShape claims)))
          (fun _ => rfl) (fun t rem _ => by
            conv => lhs; unfold indicesBoundLoop
            by_cases hlt : ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup (claimShape claims)
            · simp only [hlt, ↓reduceIte, decide_true]
            · simp only [hlt, ↓reduceIte, decide_false, Bool.false_eq_true])
      have haok : ∀ (rs : Array (QueryResultMulti GoldilocksExt3)),
          allQueriesOkLoop (rs.map ofQueryResultMulti) 0 rs.size = rs.all (·.ok) := fun rs =>
        allArrayLoop_eq rs (·.ok) (allQueriesOkLoop (rs.map ofQueryResultMulti))
          (fun _ => rfl) (fun i rem hi => by
            have hiM : i < (rs.map ofQueryResultMulti).size := by simpa using hi
            conv => lhs; unfold allQueriesOkLoop
            simp only [hiM, ↓reduceDIte, Array.getElem_map, ofQueryResultMulti])
      rw [hib, inputChecksLoop32_eq, haok, commitChecksMultiLoop32_eq]

/-! ### 10.10 Monomorphic Single-Proof STARK Verifier & Top-Level Equivalence -/

private def CircuitSmall (c : Circuit Goldilocks) : Prop :=
  c.mainWidth < 2 ^ 16 ∧
  c.preprocessedWidth < 2 ^ 16 ∧
  c.preprocessedHeight < 2 ^ 32 ∧
  c.maxConstraintDegree < 2 ^ 16 ∧
  c.lookupGroupSize < 2 ^ 8 ∧
  c.stage2Width < 2 ^ 32 ∧
  c.constraintCount < 2 ^ 32

private def SystemSmall (sys : System Goldilocks Digest) : Prop :=
  sys.circuits.size < 2 ^ 16 ∧
  sys.maxLogDegree ≤ 31 ∧
  sys.fri.maxLogArity < 2 ^ 64 ∧
  ∀ c ∈ sys.circuits.toList, CircuitSmall c

private theorem circuitSmall_default : CircuitSmall (default : Circuit Goldilocks) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem systemSmall_getD {sys : System Goldilocks Digest} (hsys : SystemSmall sys) (ci : Nat) :
    CircuitSmall (sys.circuits.getD ci default) := by
  by_cases h : ci < sys.circuits.size
  · rw [array_getD_lt _ _ h]
    exact hsys.2.2.2 sys.circuits[ci] (Array.getElem_mem_toList h)
  · rw [array_getD_ge _ _ h]
    exact circuitSmall_default

private theorem circuit_quotientDegree_le {c : Circuit Goldilocks} (hc : c.maxConstraintDegree < 2 ^ 16) :
    c.quotientDegree ≤ 2 ^ 16 := by
  unfold Circuit.quotientDegree
  exact Nat.nextPowerOfTwo_le (by omega) ⟨16, rfl⟩

private theorem array_map_getD_ofCircuit (cs : Array (Circuit Goldilocks)) (ci : Nat) :
    (cs.map ofCircuit).getD ci default = ofCircuit (cs.getD ci default) := by
  by_cases h : ci < cs.size
  · have hM : ci < (cs.map ofCircuit).size := by simpa using h
    rw [array_getD_lt _ _ hM, array_getD_lt _ _ h, Array.getElem_map]
  · have hM : ¬ (ci < (cs.map ofCircuit).size) := by simpa using h
    rw [array_getD_ge _ _ hM, array_getD_ge _ _ h]
    show Circuit.mk ⟨#[], #[], #[]⟩ 0 0 0 0 0 0 0 =
      ofCircuit (Circuit.mk ⟨#[], #[], #[]⟩ 0 0 0 0 0 0 0)
    simp [ofCircuit, ofGraph]

private theorem array_map_getD_matE32 (xs : Array (Array (Array GoldilocksExt3))) (i : Nat) :
    ((xs.map ofMatE).getD i MatE32.empty).rows = (xs.getD i #[]).map (Array.map ofE) := by
  by_cases h : i < xs.size
  · have hM : i < (xs.map ofMatE).size := by simpa using h
    rw [array_getD_lt _ _ hM, array_getD_lt _ _ h, Array.getElem_map]; rfl
  · have hM : ¬ (i < (xs.map ofMatE).size) := by simpa using h
    rw [array_getD_ge _ _ hM, array_getD_ge _ _ h, Array.map_empty]; rfl

private theorem array_map_getD_rowE32 (xs : Array (Array GoldilocksExt3)) (i : Nat) :
    (xs.map (Array.map ofE)).getD i #[] = (xs.getD i #[]).map ofE := by
  by_cases h : i < xs.size
  · have hM : i < (xs.map (Array.map ofE)).size := by simpa using h
    rw [array_getD_lt _ _ hM, array_getD_lt _ _ h, Array.getElem_map]
  · have hM : ¬ (i < (xs.map (Array.map ofE)).size) := by simpa using h
    rw [array_getD_ge _ _ hM, array_getD_ge _ _ h, Array.map_empty]

private theorem v6SingleInit32_eq (k : Key) :
    v6SingleInit32 (ofKey k) = v6SingleInit k := by
  unfold v6SingleInit32 v6SingleInit
  dsimp only [ofKey, Challenger.observeAll, List.foldl_cons, List.foldl_nil, ChallengerState.new]
  rw [v6Seed32_eq, chalObserveNat_eq _ (by omega), chalObserveNat_eq _ (by omega), chalObserveDigest_eq]

private theorem rowsOk32_eq (rows : Array (Array GoldilocksExt3)) (count width : Nat) :
    rowsOk32 (rows.map (Array.map ofE)) count width = rowsOk rows count width := by
  unfold rowsOk32 rowsOk
  rw [Array.size_map]
  congr 1
  exact allArrayLoop_eq rows (fun r => r.size == width) (rowsOk32Loop (rows.map (Array.map ofE)) width)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold rowsOk32Loop
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map])

private theorem preprocessedRows32_eq (sys : System Goldilocks Digest) (p : ShardProof) (ci : Nat) :
    preprocessedRows32 (ofSystem sys) (ofProof p) ci = (preprocessedRows sys p ci).map (Array.map ofE) := by
  unfold preprocessedRows32 preprocessedRows
  dsimp only [ofSystem, ofProof]
  cases sys.preprocessedIndices.getD ci none with
  | none => simp
  | some slot => exact array_map_getD_matE32 p.preprocessedOpened slot

private theorem countSomePrepLoop_eq (ps : Array (Option Nat)) :
    ∀ (rem i acc : Nat), i + rem = ps.size →
      countSomePrepLoop ps i rem acc = acc + ((ps.toList.drop i).filter Option.isSome).length
  | 0, i, acc, h => by
    have hge : ps.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [countSomePrepLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold countSomePrepLoop
    have hi : i < ps.size := by omega
    have hiL : i < ps.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [countSomePrepLoop_eq ps rem (i + 1) _ (by omega), List.drop_eq_getElem_cons hiL,
      List.filter_cons, Array.getElem_toList]
    cases ps[i].isSome <;> simp <;> omega

private theorem inactivePrepShapeLoop_eq (sys : System Goldilocks Digest) (p : ShardProof) :
    inactivePrepShapeLoop (ofSystem sys) (ofProof p) 0 sys.circuits.size =
      (List.range sys.circuits.size).all (fun ci =>
        p.active.getD ci false || (sys.preprocessedIndices.getD ci none).isNone
          || rowsOk (preprocessedRows sys p ci) 1 (sys.circuits.getD ci default).preprocessedWidth) :=
  allRangeLoop_eq _ (inactivePrepShapeLoop (ofSystem sys) (ofProof p))
    (fun _ => rfl) (fun ci rem _ => by
      conv => lhs; unfold inactivePrepShapeLoop
      rw [preprocessedRows32_eq]
      have h1 : (ofProof p).active = p.active := rfl
      have h2 : (ofSystem sys).preprocessedIndices = sys.preprocessedIndices := rfl
      have h3 : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
      rw [h1, h2, h3, array_map_getD_ofCircuit, rowsOk32_eq]
      rfl)

private theorem activeShapeLoop_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (hsys : SystemSmall sys) :
    ∀ (act : List Nat) (pos : Nat),
      activeShapeLoop (ofSystem sys) (ofProof p) act pos =
        (act.zipIdx pos).all (fun pr =>
          let c := sys.circuits.getD pr.1 default
          let k := p.logDegrees.getD pr.2 0
          decide (k ≤ sys.maxLogDegree)
            && decide (k + Nat.log2 c.quotientDegree ≤ sys.maxLogDegree)
            && (c.preprocessedHeight == 0 || 2 ^ k == c.preprocessedHeight)
            && rowsOk (p.stage1Opened.getD pr.2 #[]) 2 c.mainWidth
            && rowsOk (p.stage2Opened.getD pr.2 #[]) 2 c.stage2Width
            && ((sys.preprocessedIndices.getD pr.1 none).isNone
              || rowsOk (preprocessedRows sys p pr.1) 2 c.preprocessedWidth)
            && rowsOk (p.quotientOpened.getD pr.2 #[]) 1 (c.quotientDegree * 3))
  | [], _ => rfl
  | ci :: rest, pos => by
    unfold activeShapeLoop
    rw [List.zipIdx_cons, List.all_cons, activeShapeLoop_eq sys p hsys rest (pos + 1)]
    have ⟨_, _, _, hdeg, _, _, _⟩ := systemSmall_getD hsys ci
    have hqd_le : (sys.circuits.getD ci default).quotientDegree ≤ 2 ^ 16 :=
      circuit_quotientDegree_le hdeg
    have hqd_eq : nextPow2 (max (sys.circuits.getD ci default).maxConstraintDegree 2 - 1) =
        (sys.circuits.getD ci default).quotientDegree := by
      unfold Circuit.quotientDegree
      exact nextPow2_eq (by omega)
    have hlog_eq : natLog2 (sys.circuits.getD ci default).quotientDegree =
        Nat.log2 (sys.circuits.getD ci default).quotientDegree :=
      natLog2_eq (by omega)
    rw [preprocessedRows32_eq]
    have h1 : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
    have h2 : (ofSystem sys).preprocessedIndices = sys.preprocessedIndices := rfl
    have h3 : (ofSystem sys).maxLogDegree = sys.maxLogDegree := rfl
    have h4 : (ofProof p).logDegrees = p.logDegrees := rfl
    have h5 : (ofProof p).stage1Opened = p.stage1Opened.map ofMatE := rfl
    have h6 : (ofProof p).stage2Opened = p.stage2Opened.map ofMatE := rfl
    have h7 : (ofProof p).quotientOpened = p.quotientOpened.map ofMatE := rfl
    simp only [h1, h2, h3, h4, h5, h6, h7, array_map_getD_ofCircuit, array_map_getD_matE32,
      ofCircuit, hqd_eq, hlog_eq, rowsOk32_eq]
    cases (decide (p.logDegrees.getD pos 0 ≤ sys.maxLogDegree) &&
        decide (p.logDegrees.getD pos 0 + Nat.log2 (sys.circuits.getD ci default).quotientDegree ≤ sys.maxLogDegree) &&
        ((sys.circuits.getD ci default).preprocessedHeight == 0 ||
          2 ^ p.logDegrees.getD pos 0 == (sys.circuits.getD ci default).preprocessedHeight) &&
        rowsOk (p.stage1Opened.getD pos #[]) 2 (sys.circuits.getD ci default).mainWidth &&
        rowsOk (p.stage2Opened.getD pos #[]) 2 (sys.circuits.getD ci default).stage2Width &&
        ((sys.preprocessedIndices.getD ci none).isNone ||
          rowsOk (preprocessedRows sys p ci) 2 (sys.circuits.getD ci default).preprocessedWidth) &&
        rowsOk (p.quotientOpened.getD pos #[]) 1 ((sys.circuits.getD ci default).quotientDegree * 3)) <;> rfl

private theorem shapeOkStark32_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (hsys : SystemSmall sys) :
    shapeOkStark32 (ofSystem sys) (ofProof p) = Stark.shapeOk sys p := by
  unfold shapeOkStark32 Stark.shapeOk
  have h1 : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
  have h2 : (ofSystem sys).preprocessedIndices = sys.preprocessedIndices := rfl
  have h3 : (ofSystem sys).preprocessedCommit = sys.preprocessedCommit := rfl
  have h4 : (ofProof p).active = p.active := rfl
  have h5 : (ofProof p).logDegrees = p.logDegrees := rfl
  have h6 : (ofProof p).preprocessedOpened = p.preprocessedOpened.map ofMatE := rfl
  have h7 : (ofProof p).stage1Opened = p.stage1Opened.map ofMatE := rfl
  have h8 : (ofProof p).stage2Opened = p.stage2Opened.map ofMatE := rfl
  have h9 : (ofProof p).quotientOpened = p.quotientOpened.map ofMatE := rfl
  have h10 : (ofProof p).intermediateAccumulators = p.intermediateAccumulators.map ofE := rfl
  have hd : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
  simp only [hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Array.size_map, activeIndices32_eq,
    countSomePrepLoop_eq _ _ 0 0 (Nat.zero_add _), List.drop_zero, Nat.zero_add]
  rw [inactivePrepShapeLoop_eq, activeShapeLoop_eq sys p hsys]

private theorem residual32_eq (p : ShardProof) :
    residual32 (ofProof p) = ofE (residual p) := by
  unfold residual32 residual
  dsimp only [ofProof]
  simp only [Array.size_map]
  by_cases h : 0 < p.intermediateAccumulators.size
  · have hlt : p.intermediateAccumulators.size - 1 < p.intermediateAccumulators.size := by omega
    simp only [h, ↓reduceDIte, Array.getElem_map, Array.back?, Array.getElem?_eq_getElem hlt,
      Option.getD_some]
  · have h0 : p.intermediateAccumulators.size = 0 := by omega
    have hnone : p.intermediateAccumulators[0]? = none := Array.getElem?_eq_none (by omega)
    simp only [h, ↓reduceDIte]
    rw [Array.back?, h0, Nat.zero_sub, hnone, Option.getD_none]
    exact ofE_zero.symm

/-! #### First Message, Challenges & Public Claims Accumulator -/

private theorem observeCircuitsShape_eq (cs : Array (Circuit Goldilocks))
    (hcs : ∀ c ∈ cs.toList, CircuitSmall c) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = cs.size →
      observeCircuitsShape (cs.map ofCircuit) i rem s =
        challenger3V6Single.observeAll s ((cs.toList.drop i).flatMap fun c =>
          [observeNat c.constraintCount, observeNat c.maxConstraintDegree,
            observeNat c.preprocessedHeight, observeNat c.preprocessedWidth, observeNat c.mainWidth,
            observeNat c.stage2Width, observeNat c.lookupGroupSize])
  | 0, i, s, h => by
    have hge : cs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeCircuitsShape, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeCircuitsShape
    have hi : i < cs.size := by omega
    have hiM : i < (cs.map ofCircuit).size := by simpa using hi
    have hiL : i < cs.toList.length := by simpa using hi
    have ⟨hmw, hpw, hph, hmd, hlgs, hs2, hcc⟩ := hcs cs[i] (Array.getElem_mem_toList hi)
    simp only [hiM, ↓reduceDIte, Array.getElem_map, ofCircuit]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons, observeAll_append]
    simp only [Array.getElem_toList]
    have hstep :
        chalObserveNat (chalObserveNat (chalObserveNat (chalObserveNat (chalObserveNat
          (chalObserveNat (chalObserveNat s cs[i].constraintCount) cs[i].maxConstraintDegree)
          cs[i].preprocessedHeight) cs[i].preprocessedWidth) cs[i].mainWidth) cs[i].stage2Width)
          cs[i].lookupGroupSize =
        challenger3V6Single.observeAll s
          [observeNat cs[i].constraintCount, observeNat cs[i].maxConstraintDegree,
            observeNat cs[i].preprocessedHeight, observeNat cs[i].preprocessedWidth,
            observeNat cs[i].mainWidth, observeNat cs[i].stage2Width, observeNat cs[i].lookupGroupSize] := by
      dsimp only [Challenger.observeAll, List.foldl_cons, List.foldl_nil]
      rw [chalObserveNat_eq _ (by omega), chalObserveNat_eq _ (by omega),
        chalObserveNat_eq _ (by omega), chalObserveNat_eq _ (by omega),
        chalObserveNat_eq _ (by omega), chalObserveNat_eq _ (by omega),
        chalObserveNat_eq _ (by omega)]
    rw [hstep]
    exact observeCircuitsShape_eq cs hcs rem (i + 1) _ (by omega)

private theorem observeActive32_eq (active : Array Bool) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = active.size →
      observeActive32 active i rem s =
        challenger3V6Single.observeAll s ((active.toList.drop i).map fun a => .base (if a then 1 else 0))
  | 0, i, s, h => by
    have hge : active.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeActive32, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeActive32
    have hi : i < active.size := by omega
    have hiL : i < active.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Challenger.observeAll, List.foldl_cons, Array.getElem_toList]
    have h1 : (if active[i] = true then F32.one else F32.zero) =
        ofG (if active[i] = true then (1 : Goldilocks) else 0) := by
      cases active[i]
      · exact ofG_zero.symm
      · exact ofG_one.symm
    rw [h1, chalObserveBase_eq]
    exact observeActive32_eq active rem (i + 1) _ (by omega)

private theorem observeNatArr32_eq (xs : Array Nat) (hxs : ∀ x ∈ xs.toList, x < 2 ^ 64) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = xs.size →
      observeNatArr32 xs i rem s =
        challenger3V6Single.observeAll s ((xs.toList.drop i).map observeNat)
  | 0, i, s, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeNatArr32, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeNatArr32
    have hi : i < xs.size := by omega
    have hiL : i < xs.toList.length := by simpa using hi
    have hx := hxs xs[i] (Array.getElem_mem_toList hi)
    simp only [hi, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Challenger.observeAll, List.foldl_cons, Array.getElem_toList]
    rw [chalObserveNat_eq _ hx]
    exact observeNatArr32_eq xs hxs rem (i + 1) _ (by omega)

private theorem observeF32Arr32_eq (xs : Array Goldilocks) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = xs.size →
      observeF32Arr32 (xs.map ofG) i rem s =
        challenger3V6Single.observeAll s ((xs.toList.drop i).map .base)
  | 0, i, s, h => by
    have hge : xs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeF32Arr32, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeF32Arr32
    have hi : i < xs.size := by omega
    have hiM : i < (xs.map ofG).size := by simpa using hi
    have hiL : i < xs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons]
    simp only [Challenger.observeAll, List.foldl_cons, Array.getElem_toList]
    rw [chalObserveBase_eq]
    exact observeF32Arr32_eq xs rem (i + 1) _ (by omega)

private theorem observeClaims32_eq (claims : Array (Array Goldilocks))
    (hcl : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64) :
    ∀ (rem i : Nat) (s : ChallengerState), i + rem = claims.size →
      observeClaims32 (claims.map (Array.map ofG)) i rem s =
        challenger3V6Single.observeAll s ((claims.toList.drop i).flatMap fun cl =>
          observeNat cl.size :: cl.toList.map .base)
  | 0, i, s, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [observeClaims32, Challenger.observeAll, List.drop_eq_nil_of_le hge]
  | rem + 1, i, s, h => by
    unfold observeClaims32
    have hi : i < claims.size := by omega
    have hiL : i < claims.toList.length := by simpa using hi
    have hci := hcl claims[i] (Array.getElem_mem_toList hi)
    simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map]
    rw [List.drop_eq_getElem_cons hiL, List.flatMap_cons, observeAll_append]
    simp only [Array.getElem_toList]
    rw [chalObserveNat_eq _ hci, observeF32Arr32_eq _ _ 0 _ (Nat.zero_add _), List.drop_zero]
    have hcons :
        challenger3V6Single.observeAll (challenger3V6Single.observe s (observeNat claims[i].size))
          (claims[i].toList.map .base) =
        challenger3V6Single.observeAll s (observeNat claims[i].size :: claims[i].toList.map .base) := rfl
    rw [hcons]
    exact observeClaims32_eq claims hcl rem (i + 1) _ (by omega)

private theorem observeFirstMessage32_eq (s : ChallengerState) (sys : System Goldilocks Digest)
    (p : ShardProof) (claims : Array (Array Goldilocks))
    (hsys : SystemSmall sys)
    (hld : ∀ k ∈ p.logDegrees.toList, k < 2 ^ 64)
    (hcs : claims.size < 2 ^ 64)
    (hcl : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64) :
    observeFirstMessage32 s (ofSystem sys) (ofProof p) (claims.map (Array.map ofG)) =
      challenger3V6Single.observeAll s (Stark.firstMessage sys p claims) := by
  unfold observeFirstMessage32 Stark.firstMessage shapeMessage claimsMessage
  dsimp only [ofSystem, ofProof]
  simp only [Array.size_map]
  have hactMsg : (p.active.toList.map fun a => Observation.base (F := Goldilocks)
      (EF := GoldilocksExt3) (D := Digest) (if a then 1 else 0)) = activeMessage p.active := by
    unfold activeMessage
    congr 1
  rw [chalObserveNat_eq s (by have := hsys.1; omega),
    observeCircuitsShape_eq sys.circuits hsys.2.2.2 _ 0 _ (Nat.zero_add _), List.drop_zero,
    observeActive32_eq p.active _ 0 _ (Nat.zero_add _), List.drop_zero, hactMsg]
  have hfix :
      (match sys.preprocessedCommit with
        | some c => chalObserveDigest
            (challenger3V6Single.observeAll
              (challenger3V6Single.observeAll (challenger3V6Single.observe s (observeNat sys.circuits.size))
                (sys.circuits.toList.flatMap fun c =>
                  [observeNat c.constraintCount, observeNat c.maxConstraintDegree,
                    observeNat c.preprocessedHeight, observeNat c.preprocessedWidth,
                    observeNat c.mainWidth, observeNat c.stage2Width, observeNat c.lookupGroupSize]))
              (activeMessage p.active)) c
        | none =>
          challenger3V6Single.observeAll
            (challenger3V6Single.observeAll (challenger3V6Single.observe s (observeNat sys.circuits.size))
              (sys.circuits.toList.flatMap fun c =>
                [observeNat c.constraintCount, observeNat c.maxConstraintDegree,
                  observeNat c.preprocessedHeight, observeNat c.preprocessedWidth,
                  observeNat c.mainWidth, observeNat c.stage2Width, observeNat c.lookupGroupSize]))
            (activeMessage p.active)) =
      challenger3V6Single.observeAll
        (challenger3V6Single.observeAll
          (challenger3V6Single.observeAll (challenger3V6Single.observe s (observeNat sys.circuits.size))
            (sys.circuits.toList.flatMap fun c =>
              [observeNat c.constraintCount, observeNat c.maxConstraintDegree,
                observeNat c.preprocessedHeight, observeNat c.preprocessedWidth,
                observeNat c.mainWidth, observeNat c.stage2Width, observeNat c.lookupGroupSize]))
          (activeMessage p.active))
        (fixedMessage sys) := by
    unfold fixedMessage
    cases sys.preprocessedCommit with
    | none => rfl
    | some c => simp [Challenger.observeAll, chalObserveDigest_eq]
  rw [hfix, chalObserveDigest_eq, observeNatArr32_eq p.logDegrees hld _ 0 _ (Nat.zero_add _),
    List.drop_zero, chalObserveNat_eq _ hcs,
    observeClaims32_eq claims hcl _ 0 _ (Nat.zero_add _), List.drop_zero]
  simp only [Challenger.observeAll, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem lookupChallenges32_eq (s : ChallengerState) :
    let lc := lookupChallenges challenger3V6Single s
    lookupChallenges32 s = (ofE lc.1, ofE lc.2.1, lc.2.2) := by
  unfold lookupChallenges32 lookupChallenges
  have h1 := chalSampleExt3_eq s
  cases hr1 : chalSampleExt3 s with
  | mk b1 s1 =>
    rw [hr1] at h1
    cases hs1 : challenger3V6Single.sampleExt s with
    | mk b1S s1S =>
      rw [hs1] at h1; rcases h1 with ⟨rfl, rfl⟩
      dsimp only
      rw [chalObserveExt_eq]
      have h2 := chalSampleExt3_eq (challenger3V6Single.observe s1 (.ext b1S))
      cases hr2 : chalSampleExt3 (challenger3V6Single.observe s1 (.ext b1S)) with
      | mk g1 s3 =>
        rw [hr2] at h2
        cases hs2 : challenger3V6Single.sampleExt (challenger3V6Single.observe s1 (.ext b1S)) with
        | mk g1S s3S =>
          rw [hs2] at h2; rcases h2 with ⟨rfl, rfl⟩
          rw [chalObserveExt_eq]

private theorem fingerprintLoop32_eq (gamma : GoldilocksExt3) (args : Array Goldilocks) :
    ∀ (n : Nat) (acc : GoldilocksExt3), n ≤ args.size →
      fingerprintLoop32 (ofE gamma) (args.map ofG) n (ofE acc) =
        ofE ((args.toList.take n).foldr (fun a r => r * gamma + ExtensionOps.embed a) acc)
  | 0, _, _ => rfl
  | n + 1, acc, hle => by
    unfold fingerprintLoop32
    dsimp only
    have hn : n < args.size := by omega
    have hnL : n < args.toList.length := by simpa using hn
    rw [array_map_getD_ofG, array_getD_lt _ _ hn, E32.mul_ofE, E32.embed_ofG, E32.add_ofE]
    have hstep : ofE ((acc.mul gamma).add (GoldilocksExt3.embed args[n])) =
        ofE (acc * gamma + ExtensionOps.embed args[n]) := rfl
    rw [hstep, fingerprintLoop32_eq gamma args n _ (by omega),
      List.take_succ_eq_append_getElem hnL, List.foldr_append]
    rfl

private theorem claimsAccumulatorLoop32_eq (beta gamma : GoldilocksExt3)
    (claims : Array (Array Goldilocks)) :
    ∀ (rem i : Nat) (ok : Bool) (total : GoldilocksExt3), i + rem = claims.size →
      claimsAccumulatorLoop32 (ofE beta) (ofE gamma) (claims.map (Array.map ofG)) i rem ok (ofE total) =
        let r := ((claims.toList.drop i).map fun cl => (cl, (1 : Goldilocks))).foldl
          (fun (acc : Bool × GoldilocksExt3) (m : Array Goldilocks × Goldilocks) =>
            let denominator := beta + fingerprint gamma m.1
            (acc.1 && !(denominator == 0), acc.2 + denominator⁻¹ * ExtensionOps.embed m.2))
          (ok, total)
        (r.1, ofE r.2)
  | 0, i, ok, total, h => by
    have hge : claims.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [claimsAccumulatorLoop32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, ok, total, h => by
    unfold claimsAccumulatorLoop32
    have hi : i < claims.size := by omega
    have hiL : i < claims.toList.length := by simpa using hi
    simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map]
    have h0E : E32.zero = ofE (0 : GoldilocksExt3) := ofE_zero.symm
    rw [h0E, fingerprintLoop32_eq gamma claims[i] claims[i].size 0 (Nat.le_refl _)]
    have hfp : (claims[i].toList.take claims[i].size).foldr
        (fun a r => r * gamma + ExtensionOps.embed a) 0 = fingerprint gamma claims[i] := by
      unfold fingerprint
      rw [← Array.length_toList, List.take_length, Array.foldr_toList, Array.length_toList]
    rw [hfp, E32.add_ofE, E32.beq_ofE, E32.inv_ofE, ← ofG_one, E32.embed_ofG,
      E32.mul_ofE, E32.add_ofE]
    rw [List.drop_eq_getElem_cons hiL, List.map_cons, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact claimsAccumulatorLoop32_eq beta gamma claims rem (i + 1) _ _ (by omega)

private theorem mainChallenges32_eq (s : ChallengerState) (p : ShardProof) :
    let ch := mainChallenges challenger3V6Single s p
    mainChallenges32 s (ofProof p) = { alpha := ofE ch.alpha, zeta := ofE ch.zeta, state := ch.state } := by
  unfold mainChallenges32 mainChallenges secondMessage
  dsimp only [ofProof]
  simp only [Array.size_map]
  rw [chalObserveDigest_eq, observeE32Array_eq p.intermediateAccumulators _ 0 _ (Nat.zero_add _),
    List.drop_zero]
  have hobs :
      challenger3V6Single.observeAll (challenger3V6Single.observe s (.digest p.stage2Commit))
        (p.intermediateAccumulators.toList.map .ext) =
      challenger3V6Single.observeAll s (.digest p.stage2Commit :: p.intermediateAccumulators.toList.map .ext) := rfl
  rw [hobs]
  let s2 := challenger3V6Single.observeAll s (.digest p.stage2Commit :: p.intermediateAccumulators.toList.map .ext)
  have h1 := chalSampleExt3_eq s2
  cases hr1 : chalSampleExt3 s2 with
  | mk a1 s3 =>
    rw [hr1] at h1
    cases hs1 : challenger3V6Single.sampleExt s2 with
    | mk a1S s3S =>
      rw [hs1] at h1; rcases h1 with ⟨rfl, rfl⟩
      dsimp only
      rw [chalObserveDigest_eq]
      have h2 := chalSampleExt3_eq (challenger3V6Single.observe s3 (.digest p.quotientCommit))
      cases hr2 : chalSampleExt3 (challenger3V6Single.observe s3 (.digest p.quotientCommit)) with
      | mk z1 s5 =>
        rw [hr2] at h2
        cases hs2 : challenger3V6Single.sampleExt (challenger3V6Single.observe s3 (.digest p.quotientCommit)) with
        | mk z1S s5S =>
          rw [hs2] at h2; rcases h2 with ⟨rfl, rfl⟩
          rfl

/-! #### Opening Claims, `zetaOk`, `tensorCapOk`, and Tensor Shape Bounds -/

private theorem nextPoint32_eq (k : Nat) (zeta : GoldilocksExt3) :
    nextPoint32 k (ofE zeta) = ofE (nextPoint (F := Goldilocks) k zeta) := by
  unfold nextPoint32 nextPoint
  rw [F32.twoAdicGenerator_eq, E32.embed_ofG, E32.mul_ofE]
  rfl

private theorem matrixOpening1_eq (k : Nat) (p0 : GoldilocksExt3) (rows : Array (Array GoldilocksExt3)) :
    matrixOpening1 k (ofE p0) (rows.map (Array.map ofE)) =
      ofMatrixOpening (matrixOpening k [p0] rows) := by
  unfold matrixOpening1 matrixOpening ofMatrixOpening
  dsimp only
  congr 1
  apply Array.toList_inj.mp
  cases h : rows.toList with
  | nil =>
    have hsz : rows.size = 0 := by have := congrArg List.length h; simpa using this
    simp [hsz]
  | cons r0 rs =>
    have hsz : 0 < rows.size := by have := congrArg List.length h; simp at this; omega
    have hr0 : rows[0] = r0 := by
      have := congrArg (fun l => l[0]?) h
      simpa [Array.getElem?_toList, Array.getElem?_eq_getElem hsz] using this
    have hszM : 0 < (rows.map (Array.map ofE)).size := by simpa using hsz
    simp only [hszM, ↓reduceDIte, Array.getElem_map, hr0]
    simp [ofPointOpening]

private theorem matrixOpening2_eq (k : Nat) (p0 p1 : GoldilocksExt3) (rows : Array (Array GoldilocksExt3)) :
    matrixOpening2 k (ofE p0) (ofE p1) (rows.map (Array.map ofE)) =
      ofMatrixOpening (matrixOpening k [p0, p1] rows) := by
  unfold matrixOpening2 matrixOpening ofMatrixOpening
  dsimp only
  congr 1
  apply Array.toList_inj.mp
  cases h : rows.toList with
  | nil =>
    have hsz : rows.size = 0 := by have := congrArg List.length h; simpa using this
    simp [hsz]
  | cons r0 rs =>
    cases rs with
    | nil =>
      have hsz : rows.size = 1 := by have := congrArg List.length h; simpa using this
      have h0 : 0 < rows.size := by omega
      have h1 : ¬ (1 < rows.size) := by omega
      have hr0 : rows[0] = r0 := by
        have := congrArg (fun l => l[0]?) h
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem h0] using this
      have h0M : 0 < (rows.map (Array.map ofE)).size := by simpa using h0
      have h1M : ¬ (1 < (rows.map (Array.map ofE)).size) := by simpa using h1
      simp only [h1M, h0M, ↓reduceDIte, Array.getElem_map, hr0]
      simp [ofPointOpening]
    | cons r1 rs' =>
      have h1 : 1 < rows.size := by have := congrArg List.length h; simp at this; omega
      have h0 : 0 < rows.size := by omega
      have hr0 : rows[0] = r0 := by
        have := congrArg (fun l => l[0]?) h
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem h0] using this
      have hr1 : rows[1] = r1 := by
        have := congrArg (fun l => l[1]?) h
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem h1] using this
      have h1M : 1 < (rows.map (Array.map ofE)).size := by simpa using h1
      simp only [h1M, ↓reduceDIte, Array.getElem_map, hr0, hr1]
      simp [ofPointOpening]

private theorem zipIdx_snd_map {α β : Type} (f : Nat → β) :
    ∀ (xs : List α) (k : Nat),
      (xs.zipIdx k).map (fun pr => f pr.2) = (List.range' k xs.length 1).map f
  | [], _ => rfl
  | _ :: xs, k => by
    rw [List.zipIdx_cons, List.map_cons, List.length_cons, List.range'_succ, List.map_cons,
      zipIdx_snd_map f xs (k + 1)]

private theorem traceOpeningsTwo_eq (logDegrees : Array Nat)
    (opened : Array (Array (Array GoldilocksExt3))) (zeta : GoldilocksExt3) (m : Nat) :
    traceOpeningsTwo logDegrees (opened.map ofMatE) (ofE zeta) 0 m
        (Array.emptyWithCapacity m) =
      ((List.range m).map fun pos =>
        ofMatrixOpening (matrixOpening (logDegrees.getD pos 0)
          [zeta, nextPoint (F := Goldilocks) (logDegrees.getD pos 0) zeta]
          (opened.getD pos #[]))).toArray := by
  have haux : ∀ (rem pos : Nat) (acc : Array (MatrixOpening E32)), pos + rem = m →
      (traceOpeningsTwo logDegrees (opened.map ofMatE) (ofE zeta) pos rem acc).toList =
        acc.toList ++ (List.range' pos rem 1).map fun i =>
          ofMatrixOpening (matrixOpening (logDegrees.getD i 0)
            [zeta, nextPoint (F := Goldilocks) (logDegrees.getD i 0) zeta]
            (opened.getD i #[])) := by
    intro rem
    induction rem with
    | zero => intro pos acc _; simp [traceOpeningsTwo]
    | succ rem ih =>
      intro pos acc h
      unfold traceOpeningsTwo
      rw [ih (pos + 1) _ (by omega), List.range'_succ, List.map_cons, Array.toList_push,
        array_map_getD_matE32, nextPoint32_eq, matrixOpening2_eq, List.append_assoc,
        List.singleton_append]
  apply Array.toList_inj.mp
  rw [haux m 0 _ (Nat.zero_add m), List.range_eq_range']
  simp [Array.emptyWithCapacity]

private theorem traceOpeningsOne_eq (logDegrees : Array Nat)
    (opened : Array (Array (Array GoldilocksExt3))) (zeta : GoldilocksExt3) (m : Nat) :
    traceOpeningsOne logDegrees (opened.map ofMatE) (ofE zeta) 0 m
        (Array.emptyWithCapacity m) =
      ((List.range m).map fun pos =>
        ofMatrixOpening (matrixOpening (logDegrees.getD pos 0) [zeta] (opened.getD pos #[]))).toArray := by
  have haux : ∀ (rem pos : Nat) (acc : Array (MatrixOpening E32)), pos + rem = m →
      (traceOpeningsOne logDegrees (opened.map ofMatE) (ofE zeta) pos rem acc).toList =
        acc.toList ++ (List.range' pos rem 1).map fun i =>
          ofMatrixOpening (matrixOpening (logDegrees.getD i 0) [zeta] (opened.getD i #[])) := by
    intro rem
    induction rem with
    | zero => intro pos acc _; simp [traceOpeningsOne]
    | succ rem ih =>
      intro pos acc h
      unfold traceOpeningsOne
      rw [ih (pos + 1) _ (by omega), List.range'_succ, List.map_cons, Array.toList_push,
        array_map_getD_matE32, matrixOpening1_eq, List.append_assoc, List.singleton_append]
  apply Array.toList_inj.mp
  rw [haux m 0 _ (Nat.zero_add m), List.range_eq_range']
  simp [Array.emptyWithCapacity]

private theorem idxOfNat_eq (target : Nat) :
    ∀ (xs : List Nat) (pos : Nat),
      idxOfNat target xs pos = (xs.idxOf? target).map (· + pos)
  | [], pos => by simp [idxOfNat, List.idxOf?]
  | x :: xs, pos => by
    unfold idxOfNat
    rw [List.idxOf?_cons]
    by_cases h : x = target
    · subst h; simp
    · have hb : (x == target) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, idxOfNat_eq target xs (pos + 1),
        Option.map_map]
      cases xs.idxOf? target with
      | none => rfl
      | some k => simp only [Option.map_some, Function.comp]; congr 1; omega

private theorem fixedOpeningsLoop_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (act : List Nat) (zeta : GoldilocksExt3) (hsys : SystemSmall sys) :
    ∀ (rem ci : Nat) (acc : Array (MatrixOpening E32)), ci + rem = sys.circuits.size →
      (fixedOpeningsLoop (ofSystem sys) (ofProof p) act (ofE zeta) ci rem acc).toList =
        acc.toList ++ ((List.range' ci rem 1).filterMap fun i =>
          if (sys.preprocessedIndices.getD i none).isNone then none
          else
            let rows := preprocessedRows sys p i
            match act.idxOf? i with
            | some pos =>
              let k := p.logDegrees.getD pos 0
              some (matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] rows)
            | none =>
              some (matrixOpening (Nat.log2 (sys.circuits.getD i default).preprocessedHeight)
                [zeta] rows)).map ofMatrixOpening
  | 0, _, acc, _ => by simp [fixedOpeningsLoop]
  | rem + 1, ci, acc, h => by
    unfold fixedOpeningsLoop
    rw [List.range'_succ, List.filterMap_cons]
    have hpi : (ofSystem sys).preprocessedIndices = sys.preprocessedIndices := rfl
    rw [hpi]
    by_cases hnone : (sys.preprocessedIndices.getD ci none).isNone = true
    · simp only [hnone, ↓reduceIte]
      exact fixedOpeningsLoop_eq sys p act zeta hsys rem (ci + 1) acc (by omega)
    · have hnoneF : (sys.preprocessedIndices.getD ci none).isNone = false :=
        Bool.eq_false_iff.mpr hnone
      simp only [hnoneF, Bool.false_eq_true, ↓reduceIte]
      rw [fixedOpeningsLoop_eq sys p act zeta hsys rem (ci + 1) _ (by omega)]
      rw [preprocessedRows32_eq, idxOfNat_eq]
      have hld : (ofProof p).logDegrees = p.logDegrees := rfl
      have hcs : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
      rw [hld, hcs]
      cases act.idxOf? ci with
      | some pos =>
        simp only [Option.map_some, Nat.add_zero, List.map_cons, Array.toList_push,
          nextPoint32_eq, matrixOpening2_eq, List.append_assoc, List.singleton_append]
      | none =>
        have ⟨_, _, hphLt, _, _, _, _⟩ := systemSmall_getD hsys ci
        have hph : natLog2 (sys.circuits.getD ci default).preprocessedHeight =
            Nat.log2 (sys.circuits.getD ci default).preprocessedHeight :=
          natLog2_eq (by omega)
        simp only [Option.map_none, List.map_cons, Array.toList_push, array_map_getD_ofCircuit,
          ofCircuit, hph, matrixOpening1_eq, List.append_assoc, List.singleton_append]

private theorem openingClaims32_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (zeta : GoldilocksExt3) (hsys : SystemSmall sys) :
    openingClaims32 (ofSystem sys) (ofProof p) (ofE zeta) =
      (openingClaims sys p zeta).map ofCommitmentOpening := by
  unfold openingClaims32 openingClaims
  have hactE : (ofProof p).active = p.active := rfl
  have hcsE : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
  have hpcE : (ofSystem sys).preprocessedCommit = sys.preprocessedCommit := rfl
  have hs1c : (ofProof p).stage1Commit = p.stage1Commit := rfl
  have hs2c : (ofProof p).stage2Commit = p.stage2Commit := rfl
  have hqc : (ofProof p).quotientCommit = p.quotientCommit := rfl
  have hldE : (ofProof p).logDegrees = p.logDegrees := rfl
  have hs1o : (ofProof p).stage1Opened = p.stage1Opened.map ofMatE := rfl
  have hs2o : (ofProof p).stage2Opened = p.stage2Opened.map ofMatE := rfl
  have hqo : (ofProof p).quotientOpened = p.quotientOpened.map ofMatE := rfl
  have ht1 : traceOpeningsTwo p.logDegrees (p.stage1Opened.map ofMatE)
      (ofE zeta) 0 (activeIndices p.active).length (Array.emptyWithCapacity (activeIndices p.active).length) =
      (((activeIndices p.active).zipIdx.map fun (_, pos) =>
        let k := p.logDegrees.getD pos 0
        matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] (p.stage1Opened.getD pos #[])).toArray).map
        ofMatrixOpening := by
    rw [traceOpeningsTwo_eq]
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray, List.toList_toArray, List.map_map]
    have hfn : (ofMatrixOpening ∘ fun (pr : Nat × Nat) =>
        match pr with
        | (_, pos) =>
          let k := p.logDegrees.getD pos 0
          matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] (p.stage1Opened.getD pos #[])) =
        fun pr => ofMatrixOpening (matrixOpening (p.logDegrees.getD pr.2 0)
          [zeta, nextPoint (F := Goldilocks) (p.logDegrees.getD pr.2 0) zeta] (p.stage1Opened.getD pr.2 #[])) := by
      funext ⟨_, pos⟩; rfl
    rw [hfn, zipIdx_snd_map (f := fun pos => ofMatrixOpening (matrixOpening (p.logDegrees.getD pos 0)
      [zeta, nextPoint (F := Goldilocks) (p.logDegrees.getD pos 0) zeta] (p.stage1Opened.getD pos #[]))),
      List.range_eq_range']
  have ht2 : traceOpeningsTwo p.logDegrees (p.stage2Opened.map ofMatE)
      (ofE zeta) 0 (activeIndices p.active).length (Array.emptyWithCapacity (activeIndices p.active).length) =
      (((activeIndices p.active).zipIdx.map fun (_, pos) =>
        let k := p.logDegrees.getD pos 0
        matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] (p.stage2Opened.getD pos #[])).toArray).map
        ofMatrixOpening := by
    rw [traceOpeningsTwo_eq]
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray, List.toList_toArray, List.map_map]
    have hfn : (ofMatrixOpening ∘ fun (pr : Nat × Nat) =>
        match pr with
        | (_, pos) =>
          let k := p.logDegrees.getD pos 0
          matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] (p.stage2Opened.getD pos #[])) =
        fun pr => ofMatrixOpening (matrixOpening (p.logDegrees.getD pr.2 0)
          [zeta, nextPoint (F := Goldilocks) (p.logDegrees.getD pr.2 0) zeta] (p.stage2Opened.getD pr.2 #[])) := by
      funext ⟨_, pos⟩; rfl
    rw [hfn, zipIdx_snd_map (f := fun pos => ofMatrixOpening (matrixOpening (p.logDegrees.getD pos 0)
      [zeta, nextPoint (F := Goldilocks) (p.logDegrees.getD pos 0) zeta] (p.stage2Opened.getD pos #[]))),
      List.range_eq_range']
  have ht3 : traceOpeningsOne p.logDegrees (p.quotientOpened.map ofMatE)
      (ofE zeta) 0 (activeIndices p.active).length (Array.emptyWithCapacity (activeIndices p.active).length) =
      (((activeIndices p.active).zipIdx.map fun (_, pos) =>
        let k := p.logDegrees.getD pos 0
        matrixOpening k [zeta] (p.quotientOpened.getD pos #[])).toArray).map
        ofMatrixOpening := by
    rw [traceOpeningsOne_eq]
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray, List.toList_toArray, List.map_map]
    have hfn : (ofMatrixOpening ∘ fun (pr : Nat × Nat) =>
        match pr with
        | (_, pos) =>
          let k := p.logDegrees.getD pos 0
          matrixOpening k [zeta] (p.quotientOpened.getD pos #[])) =
        fun pr => ofMatrixOpening (matrixOpening (p.logDegrees.getD pr.2 0)
          [zeta] (p.quotientOpened.getD pr.2 #[])) := by
      funext ⟨_, pos⟩; rfl
    rw [hfn, zipIdx_snd_map (f := fun pos => ofMatrixOpening (matrixOpening (p.logDegrees.getD pos 0)
      [zeta] (p.quotientOpened.getD pos #[]))), List.range_eq_range']
  have hfix : fixedOpeningsLoop (ofSystem sys) (ofProof p) (activeIndices p.active) (ofE zeta)
      0 sys.circuits.size #[] =
      (((List.range sys.circuits.size).filterMap fun ci =>
        if (sys.preprocessedIndices.getD ci none).isNone then none
        else
          let rows := preprocessedRows sys p ci
          match (activeIndices p.active).idxOf? ci with
          | some pos =>
            let k := p.logDegrees.getD pos 0
            some (matrixOpening k [zeta, nextPoint (F := Goldilocks) k zeta] rows)
          | none =>
            some (matrixOpening (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight)
              [zeta] rows)).toArray).map ofMatrixOpening := by
    apply Array.toList_inj.mp
    rw [fixedOpeningsLoop_eq sys p (activeIndices p.active) zeta hsys sys.circuits.size 0 #[] (Nat.zero_add _),
      Array.toList_map, List.toList_toArray, List.range_eq_range']
    simp
  dsimp only
  simp only [hactE, activeIndices32_eq, hcsE, Array.size_map, hpcE, hs1c, hs2c, hqc, hldE,
    hs1o, hs2o, hqo, ht1, ht2, ht3, hfix]
  cases sys.preprocessedCommit with
  | none =>
    simp only [Array.append_empty]
    apply Array.toList_inj.mp
    simp [ofCommitmentOpening]
  | some c =>
    apply Array.toList_inj.mp
    simp only [Array.toList_append, Array.toList_map, List.map_cons, List.map_nil,
      ofCommitmentOpening, List.cons_append, List.nil_append, List.cons.injEq,
      CommitmentOpening.mk.injEq, true_and, and_true]
    congr 1

private theorem zetaOk32_eq (p : ShardProof) (zeta : GoldilocksExt3) :
    zetaOk32 (ofProof p) (ofE zeta) = zetaOk p zeta := by
  unfold zetaOk32 zetaOk
  dsimp only [ofProof]
  rw [← ofE_zero, E32.beq_ofE, activeIndices32_eq]
  congr 1
  exact allRangeLoop_eq _ (zetaOkLoop32 p.logDegrees (ofE zeta)) (fun _ => rfl)
    (fun pos rem _ => by
      conv => lhs; unfold zetaOkLoop32
      rw [E32.powTwo_ofE, ← ofE_one, E32.beq_ofE]
      cases (fieldPowTwo zeta (p.logDegrees.getD pos 0) == 1) <;> rfl)

private theorem tensorCapOk32_eq (params : FriParams) (shape : ClaimShape)
    (hW : maxWidth shape < 2 ^ 64)
    (hO : maxOpeningsPerHeight params.logBlowup shape < 2 ^ 64) :
    tensorCapOk32 params shape = tensorCapOk params shape := by
  unfold tensorCapOk32 tensorCapOk defaultTensorChallengeCap
  rw [maxWidth32_eq, maxOpeningsPerHeight32_eq, logMaxHeight32_eq,
    tensorNumChallenges32_eq hW, tensorNumChallenges32_eq hO]

private theorem list_foldr_max_lt (xs : List Nat) (bound : Nat) (h0 : 0 < bound)
    (hall : ∀ x ∈ xs, x < bound) : xs.foldr max 0 < bound := by
  induction xs with
  | nil => exact h0
  | cons x rest ih =>
    rw [List.foldr_cons]
    have hx := hall x List.mem_cons_self
    have hr := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_foldr_max_le (xs : List Nat) (bound : Nat)
    (hall : ∀ x ∈ xs, x ≤ bound) : xs.foldr max 0 ≤ bound := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    rw [List.foldr_cons]
    have hx := hall x List.mem_cons_self
    have hr := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    omega

private theorem rowsOk_getD0_size {rows : Array (Array GoldilocksExt3)} {count width : Nat}
    (h : rowsOk rows count width = true) (hpos : 0 < count) :
    (rows.getD 0 #[]).size = width := by
  unfold rowsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at h
  have h0 : 0 < rows.size := by omega
  rw [array_getD_lt _ _ h0]
  exact h.2 0 h0

private theorem matrixOpening_claimedWidth (k : Nat) (pts : List GoldilocksExt3)
    (rows : Array (Array GoldilocksExt3)) (hpts : pts ≠ []) (hrows : 0 < rows.size) :
    claimedWidth (matrixOpening k pts rows) = (rows.getD 0 #[]).size := by
  unfold claimedWidth matrixOpening
  cases pts with
  | nil => exact absurd rfl hpts
  | cons p0 ps =>
    cases hr : rows.toList with
    | nil =>
      have hlen : rows.size = 0 := by have := congrArg List.length hr; simpa using this
      omega
    | cons r0 rs =>
      have hr0 : rows[0] = r0 := by
        have := congrArg (fun l => l[0]?) hr
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem hrows] using this
      rw [array_getD_lt rows #[] hrows, hr0]
      simp [List.zip_cons_cons]

private theorem matrixOpening_points_size_le (k : Nat) (pts : List GoldilocksExt3)
    (rows : Array (Array GoldilocksExt3)) :
    (matrixOpening k pts rows).points.size ≤ pts.length := by
  unfold matrixOpening
  rw [List.size_toArray, List.length_map, List.length_zip]
  exact Nat.min_le_left _ _

private theorem list_sum_le_mul (xs : List Nat) (k : Nat) (h : ∀ x ∈ xs, x ≤ k) :
    xs.sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.sum_cons, List.length_cons]
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem list_length_filterMap_le {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.filterMap f).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.filterMap_cons, List.length_cons]
    cases f x <;> simp <;> omega

private theorem maxOpeningsPerHeight_le_pointRefs_length (logBlowup : Nat) (shape : ClaimShape) :
    maxOpeningsPerHeight logBlowup shape ≤ (pointRefs logBlowup shape).length := by
  unfold maxOpeningsPerHeight
  dsimp only
  apply list_foldr_max_le
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨p, _, rfl⟩
  exact List.length_filter_le _ _

private theorem pointRefs_length_eq_sum_numPoints (logBlowup : Nat) (shape : ClaimShape) :
    (pointRefs logBlowup shape).length = ((shape.flatten).map (·.numPoints)).sum := by
  unfold pointRefs
  have hinner : ∀ (batch mat : Nat) (mats : List MatrixShape),
      ((mats.zipIdx mat).flatMap fun (m, mi) =>
        List.replicate m.numPoints (⟨batch, mi, m.logDegree + logBlowup, m.width⟩ : PointRef)).length =
      (mats.map (·.numPoints)).sum := by
    intro batch mat mats
    induction mats generalizing mat with
    | nil => rfl
    | cons m rest ih =>
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_replicate,
        List.map_cons, List.sum_cons, ih (mat + 1)]
  have houter : ∀ (b : Nat) (sh : ClaimShape),
      ((sh.zipIdx b).flatMap fun (mats, batch) =>
        (mats.zipIdx).flatMap fun (m, mat) =>
          List.replicate m.numPoints (⟨batch, mat, m.logDegree + logBlowup, m.width⟩ : PointRef)).length =
      ((sh.flatten).map (·.numPoints)).sum := by
    intro b sh
    induction sh generalizing b with
    | nil => rfl
    | cons mats rest ih =>
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, hinner b 0 mats,
        List.flatten_cons, List.map_append, List.sum_append, ih (b + 1)]
  exact houter 0 shape

private theorem openingClaims_bounds (sys : System Goldilocks Digest) (p : ShardProof)
    (zeta : GoldilocksExt3) (hsys : SystemSmall sys) (hsh : Stark.shapeOk sys p = true) :
    maxWidth (claimShape (openingClaims sys p zeta)) < 2 ^ 64 ∧
      maxOpeningsPerHeight sys.fri.logBlowup (claimShape (openingClaims sys p zeta)) < 2 ^ 64 := by
  have hsh' := hsh
  unfold Stark.shapeOk at hsh'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsh'
  have hactSz : p.active.size = sys.circuits.size := hsh'.1.1.1.1.1.1.1.1.1.1.2
  have hinact := hsh'.1.2
  have hact := hsh'.2
  have hactLen : (activeIndices p.active).length ≤ sys.circuits.size := by
    unfold activeIndices
    calc ((List.range p.active.size).filter _).length
        ≤ (List.range p.active.size).length := List.length_filter_le _ _
      _ = sys.circuits.size := by rw [List.length_range, hactSz]
  have hallW : ∀ ms ∈ (claimShape (openingClaims sys p zeta)).flatten, ms.width < 2 ^ 32 := by
    intro ms hms
    unfold claimShape openingClaims at hms
    rw [List.mem_flatten] at hms
    rcases hms with ⟨batch, hbatch, hms⟩
    rw [List.mem_map] at hbatch
    rcases hbatch with ⟨co, hco, rfl⟩
    rw [List.mem_map] at hms
    rcases hms with ⟨mo, hmo, rfl⟩
    dsimp only
    rw [Array.toList_append] at hco
    rcases List.mem_append.mp hco with hmain | hprep
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
      rcases hmain with rfl | rfl | rfl
      · simp only [List.mem_map] at hmo
        rcases hmo with ⟨⟨ci, pos⟩, hpair, rfl⟩
        have ha := hact (ci, pos) hpair
        dsimp only at ha
        have hrok := ha.1.1.1.2
        have hsz : 0 < (p.stage1Opened.getD pos #[]).size := by
          unfold rowsOk at hrok; simp only [Bool.and_eq_true, beq_iff_eq] at hrok; omega
        rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hrok (by omega)]
        have ⟨hmw, _, _, _, _, _, _⟩ := systemSmall_getD hsys ci; omega
      · simp only [List.mem_map] at hmo
        rcases hmo with ⟨⟨ci, pos⟩, hpair, rfl⟩
        have ha := hact (ci, pos) hpair
        dsimp only at ha
        have hrok := ha.1.1.2
        have hsz : 0 < (p.stage2Opened.getD pos #[]).size := by
          unfold rowsOk at hrok; simp only [Bool.and_eq_true, beq_iff_eq] at hrok; omega
        rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hrok (by omega)]
        have ⟨_, _, _, _, _, hs2, _⟩ := systemSmall_getD hsys ci; omega
      · simp only [List.mem_map] at hmo
        rcases hmo with ⟨⟨ci, pos⟩, hpair, rfl⟩
        have ha := hact (ci, pos) hpair
        dsimp only at ha
        have hrok := ha.2
        have hsz : 0 < (p.quotientOpened.getD pos #[]).size := by
          unfold rowsOk at hrok; simp only [Bool.and_eq_true, beq_iff_eq] at hrok; omega
        rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hrok (by omega)]
        have ⟨_, _, _, hmd, _, _, _⟩ := systemSmall_getD hsys ci
        have hqd := circuit_quotientDegree_le hmd
        have hd : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
        rw [hd]; omega
    · cases hpc : sys.preprocessedCommit with
      | none => simp [hpc] at hprep
      | some c =>
        simp only [hpc, List.mem_cons, List.not_mem_nil, or_false] at hprep
        subst hprep
        simp only [List.mem_filterMap] at hmo
        rcases hmo with ⟨ci, hci, hfm⟩
        by_cases hnone : (sys.preprocessedIndices.getD ci none).isNone = true
        · simp only [hnone, ↓reduceIte] at hfm; cases hfm
        · have hnoneF : (sys.preprocessedIndices.getD ci none).isNone = false :=
            Bool.eq_false_iff.mpr hnone
          simp only [hnone] at hfm
          cases hidx : (activeIndices p.active).idxOf? ci with
          | some pos =>
            rw [hidx] at hfm; injection hfm with hmo; subst hmo
            have hlt : pos < (activeIndices p.active).length := by
              have := List.idxOf?_eq_some_iff.mp hidx; exact this.1
            have hget : (activeIndices p.active)[pos] = ci := by
              have := List.idxOf?_eq_some_iff.mp hidx; simpa using this.2.1
            have hpair : (ci, pos) ∈ (activeIndices p.active).zipIdx := by
              have hlen : pos < ((activeIndices p.active).zipIdx).length := by simpa using hlt
              have hmem := List.getElem_mem hlen
              simp only [List.getElem_zipIdx, Nat.zero_add, hget] at hmem
              exact hmem
            have ha := hact (ci, pos) hpair
            simp only [Bool.or_eq_true] at ha
            have hrok : rowsOk (preprocessedRows sys p ci) 2 (sys.circuits.getD ci default).preprocessedWidth = true := by
              rcases ha.1.2 with hcontra | hok
              · rw [hnoneF] at hcontra; cases hcontra
              · exact hok
            have hsz : 0 < (preprocessedRows sys p ci).size := by
              unfold rowsOk at hrok; simp only [Bool.and_eq_true, beq_iff_eq] at hrok; omega
            rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hrok (by omega)]
            have ⟨_, hpw, _, _, _, _, _⟩ := systemSmall_getD hsys ci; omega
          | none =>
            rw [hidx] at hfm; injection hfm with hmo; subst hmo
            have hnotmem : ci ∉ activeIndices p.active := List.idxOf?_eq_none_iff.mp hidx
            have hciLt : ci < p.active.size := by rw [hactSz]; exact List.mem_range.mp hci
            have hactF : p.active.getD ci false = false := by
              cases hget : p.active.getD ci false with
              | false => rfl
              | true =>
                exfalso; apply hnotmem
                unfold activeIndices
                rw [List.mem_filter, List.mem_range]
                exact ⟨hciLt, hget⟩
            have hi := hinact ci hci
            simp only [hactF, hnoneF, Bool.false_or] at hi
            have hsz : 0 < (preprocessedRows sys p ci).size := by
              unfold rowsOk at hi; simp only [Bool.and_eq_true, beq_iff_eq] at hi; omega
            rw [matrixOpening_claimedWidth _ _ _ (by simp) hsz, rowsOk_getD0_size hi (by omega)]
            have ⟨_, hpw, _, _, _, _, _⟩ := systemSmall_getD hsys ci; omega
  have hW : maxWidth (claimShape (openingClaims sys p zeta)) < 2 ^ 64 := by
    unfold maxWidth
    have hlt := list_foldr_max_lt (((claimShape (openingClaims sys p zeta)).flatten).map (·.width))
      (2 ^ 32) (by decide) (fun w hw => by
        rw [List.mem_map] at hw; rcases hw with ⟨ms, hms, rfl⟩; exact hallW ms hms)
    omega
  have hO : maxOpeningsPerHeight sys.fri.logBlowup (claimShape (openingClaims sys p zeta)) < 2 ^ 64 := by
    have hle1 := maxOpeningsPerHeight_le_pointRefs_length sys.fri.logBlowup (claimShape (openingClaims sys p zeta))
    rw [pointRefs_length_eq_sum_numPoints] at hle1
    have hptsLe2 : ∀ ms ∈ (claimShape (openingClaims sys p zeta)).flatten, ms.numPoints ≤ 2 := by
      intro ms hms
      unfold claimShape openingClaims at hms
      rw [List.mem_flatten] at hms
      rcases hms with ⟨batch, hbatch, hms⟩
      rw [List.mem_map] at hbatch; rcases hbatch with ⟨co, hco, rfl⟩
      rw [List.mem_map] at hms; rcases hms with ⟨mo, hmo, rfl⟩
      dsimp only
      rw [Array.toList_append] at hco
      rcases List.mem_append.mp hco with hmain | hprep
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
        rcases hmain with rfl | rfl | rfl
        · simp only [List.mem_map] at hmo
          rcases hmo with ⟨_, _, rfl⟩
          exact matrixOpening_points_size_le _ [_, _] _
        · simp only [List.mem_map] at hmo
          rcases hmo with ⟨_, _, rfl⟩
          exact matrixOpening_points_size_le _ [_, _] _
        · simp only [List.mem_map] at hmo
          rcases hmo with ⟨_, _, rfl⟩
          exact Nat.le_trans (matrixOpening_points_size_le _ [_] _) (by simp)
      · cases hpc : sys.preprocessedCommit with
        | none => simp [hpc] at hprep
        | some c =>
          simp only [hpc, List.mem_cons, List.not_mem_nil, or_false] at hprep
          subst hprep
          simp only [List.mem_filterMap] at hmo
          rcases hmo with ⟨ci, _, hfm⟩
          by_cases hnone : (sys.preprocessedIndices.getD ci none).isNone = true
          · simp only [hnone, ↓reduceIte] at hfm; cases hfm
          · simp only [hnone] at hfm
            cases hidx : (activeIndices p.active).idxOf? ci with
            | some pos =>
              rw [hidx] at hfm; injection hfm with hmo; subst hmo
              exact matrixOpening_points_size_le _ [_, _] _
            | none =>
              rw [hidx] at hfm; injection hfm with hmo; subst hmo
              exact Nat.le_trans (matrixOpening_points_size_le _ [_] _) (by simp)
    have hflatLen : ((claimShape (openingClaims sys p zeta)).flatten).length ≤ 4 * sys.circuits.size := by
      unfold claimShape openingClaims
      have hlen_map : ∀ (xs : Array (CommitmentOpening GoldilocksExt3 Digest)),
          ((xs.toList.map fun c => c.matrices.toList.map fun m =>
            ({ logDegree := m.logDegree, width := claimedWidth m, numPoints := m.points.size } : MatrixShape)).flatten).length =
          (xs.toList.map fun c => c.matrices.size).sum := by
        intro xs
        induction xs.toList with
        | nil => rfl
        | cons c cs ih =>
          rw [List.map_cons, List.flatten_cons, List.length_append, List.length_map, Array.length_toList,
            List.map_cons, List.sum_cons, ih]
      rw [hlen_map]
      cases sys.preprocessedCommit with
      | none =>
        simp only [Array.append_empty, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.size_toArray, List.length_map, List.length_zipIdx]
        omega
      | some c =>
        simp only [Array.toList_append, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.size_toArray,
          List.length_map, List.length_zipIdx]
        refine Nat.le_trans (Nat.add_le_add_left
          (Nat.add_le_add_right (list_length_filterMap_le _ _) 0) _) ?_
        rw [List.length_range]; omega
    have hsumLe := list_sum_le_mul (((claimShape (openingClaims sys p zeta)).flatten).map (·.numPoints)) 2
      (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨ms, hms, rfl⟩; exact hptsLe2 ms hms)
    rw [List.length_map] at hsumLe
    have hcsz := hsys.1
    omega
  exact ⟨hW, hO⟩

/-! #### Cubic-Extension LogUp & Circuit Constraints -/

private theorem basisE0_eq : basisE0 = ofE (basisElem Goldilocks 0) := by
  unfold basisE0 basisElem ofE
  simp only [ExtensionOps.ofBasis, ExtensionOps.degree, GoldilocksExt3.ofBasis]
  rfl

private theorem basisE1_eq : basisE1 = ofE (basisElem Goldilocks 1) := by
  unfold basisE1 basisElem ofE
  simp only [ExtensionOps.ofBasis, ExtensionOps.degree, GoldilocksExt3.ofBasis]
  rfl

private theorem basisE2_eq : basisE2 = ofE (basisElem Goldilocks 2) := by
  unfold basisE2 basisElem ofE
  simp only [ExtensionOps.ofBasis, ExtensionOps.degree, GoldilocksExt3.ofBasis]
  rfl

private theorem embed_coord_eq (e : GoldilocksExt3) :
    ∀ (k : Nat), k < 3 →
    (match k with
      | 0 => E32.embed (ofE e).c0
      | 1 => E32.embed (ofE e).c1
      | 2 => E32.embed (ofE e).c2
      | _ => E32.zero) =
    ofE (ExtensionOps.embed ((ExtensionOps.toBasis (F := Goldilocks) e).getD k 0))
  | 0, _ => by rw [show (ofE e).c0 = ofG e.c0 from rfl, E32.embed_ofG]; rfl
  | 1, _ => by rw [show (ofE e).c1 = ofG e.c1 from rfl, E32.embed_ofG]; rfl
  | 2, _ => by rw [show (ofE e).c2 = ofG e.c2 from rfl, E32.embed_ofG]; rfl
  | _ + 3, hk => by omega

private theorem basisTableEntry_eq (i j k : Nat) (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    basisTableEntry i j k = ofE ((basisTable (EF := GoldilocksExt3) Goldilocks).getD ((i * 3 + j) * 3 + k) 0) := by
  have hbt : basisTable (EF := GoldilocksExt3) Goldilocks =
      Array.ofFn (n := 3 * 3 * 3) fun t =>
        let product : GoldilocksExt3 := basisElem Goldilocks (t.val / (3 * 3)) * basisElem Goldilocks (t.val / 3 % 3)
        ExtensionOps.embed (EF := GoldilocksExt3) ((ExtensionOps.toBasis (F := Goldilocks) product).getD (t.val % 3) 0) := rfl
  have hidx : (i * 3 + j) * 3 + k < (basisTable (EF := GoldilocksExt3) Goldilocks).size := by
    rw [hbt, Array.size_ofFn]; omega
  rw [array_getD_lt _ _ hidx]
  simp only [hbt, Array.getElem_ofFn]
  unfold basisTableEntry
  have h1 : ((i * 3 + j) * 3 + k) / (3 * 3) = i := by omega
  have h2 : ((i * 3 + j) * 3 + k) / 3 % 3 = j := by omega
  have h3 : ((i * 3 + j) * 3 + k) % 3 = k := by omega
  dsimp only
  rw [h1, h2, h3]
  have hbi : ∀ (m : Nat), m < 3 →
      (match m with | 0 => basisE0 | 1 => basisE1 | 2 => basisE2 | _ => E32.zero) =
      ofE (basisElem Goldilocks m) := by
    intro m hm
    match m, hm with
    | 0, _ => exact basisE0_eq
    | 1, _ => exact basisE1_eq
    | 2, _ => exact basisE2_eq
  rw [hbi i hi, hbi j hj, E32.mul_ofE]
  exact embed_coord_eq (basisElem Goldilocks i * basisElem Goldilocks j) k hk

private theorem coordMulEntry_eq (a b : Array GoldilocksExt3) {k : Nat} (hk : k < 3) :
    coordMulEntry (a.map ofE) (b.map ofE) k =
      ofE (sumRange 3 fun i => sumRange 3 fun j =>
        a.getD i 0 * b.getD j 0 * (basisTable Goldilocks).getD ((i * 3 + j) * 3 + k) 0) := by
  unfold coordMulEntry sumRange
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  rw [hr3]
  simp only [List.foldl_cons, List.foldl_nil, array_map_getD_ofE]
  rw [basisTableEntry_eq 0 0 k (by omega) (by omega) hk,
    basisTableEntry_eq 0 1 k (by omega) (by omega) hk,
    basisTableEntry_eq 0 2 k (by omega) (by omega) hk,
    basisTableEntry_eq 1 0 k (by omega) (by omega) hk,
    basisTableEntry_eq 1 1 k (by omega) (by omega) hk,
    basisTableEntry_eq 1 2 k (by omega) (by omega) hk,
    basisTableEntry_eq 2 0 k (by omega) (by omega) hk,
    basisTableEntry_eq 2 1 k (by omega) (by omega) hk,
    basisTableEntry_eq 2 2 k (by omega) (by omega) hk,
    ← ofE_zero]
  simp only [E32.mul_ofE, E32.add_ofE]
  rfl

private theorem coordMul32_eq (a b : Array GoldilocksExt3) :
    coordMul32 (a.map ofE) (b.map ofE) = (coordMul 3 (basisTable Goldilocks) a b).map ofE := by
  unfold coordMul32 coordMul
  apply Array.ext
  · simp
  · intro k hk1 hk2
    have hk : k < 3 := by simpa using hk1
    simp only [Array.getElem_map, Array.getElem_ofFn]
    match k, hk with
    | 0, _ => exact coordMulEntry_eq a b (by omega)
    | 1, _ => exact coordMulEntry_eq a b (by omega)
    | 2, _ => exact coordMulEntry_eq a b (by omega)

private theorem coordOne32_eq :
    coordOne32 = (coordOne (EF := GoldilocksExt3) 3).map ofE := by
  unfold coordOne32 coordOne
  apply Array.ext
  · simp
  · intro k hk1 hk2
    have hk : k < 3 := by simpa using hk1
    simp only [Array.getElem_map, Array.getElem_ofFn]
    match k, hk with
    | 0, _ => exact ofE_one.symm
    | 1, _ => exact ofE_zero.symm
    | 2, _ => exact ofE_zero.symm

private theorem lookupMessageArgsLoop_eq (gamma buf : Array GoldilocksExt3) (args : Array Nat) :
    ∀ (n : Nat) (acc : Array GoldilocksExt3), n ≤ args.size →
      lookupMessageArgsLoop (gamma.map ofE) (buf.map ofE) args n (acc.map ofE) =
        ((args.toList.take n).foldr
          (fun arg a =>
            let shifted := coordMul 3 (basisTable Goldilocks) a gamma
            Array.ofFn (n := 3) fun k =>
              if k.val = 0 then shifted.getD 0 0 + buf.getD arg 0 else shifted.getD k.val 0)
          acc).map ofE
  | 0, acc, _ => by simp [lookupMessageArgsLoop]
  | n + 1, acc, hle => by
    unfold lookupMessageArgsLoop
    dsimp only
    have hn : n < args.size := by omega
    have hnL : n < args.toList.length := by simpa using hn
    rw [array_getD_lt _ _ hn, coordMul32_eq]
    have hstep :
        #[E32.add (((coordMul 3 (basisTable Goldilocks) acc gamma).map ofE).getD 0 E32.zero)
              ((buf.map ofE).getD args[n] E32.zero),
          ((coordMul 3 (basisTable Goldilocks) acc gamma).map ofE).getD 1 E32.zero,
          ((coordMul 3 (basisTable Goldilocks) acc gamma).map ofE).getD 2 E32.zero] =
        (Array.ofFn (n := 3) fun k =>
          if k.val = 0 then
            (coordMul 3 (basisTable Goldilocks) acc gamma).getD 0 0 + buf.getD args[n] 0
          else (coordMul 3 (basisTable Goldilocks) acc gamma).getD k.val 0).map ofE := by
      apply Array.ext
      · simp
      · intro k hk1 _
        have hk : k < 3 := by simpa using hk1
        simp only [Array.getElem_map, Array.getElem_ofFn]
        match k, hk with
        | 0, _ => simp only [array_map_getD_ofE, E32.add_ofE, ↓reduceIte]; rfl
        | 1, _ => simp only [array_map_getD_ofE]; rfl
        | 2, _ => simp only [array_map_getD_ofE]; rfl
    rw [hstep, lookupMessageArgsLoop_eq gamma buf args n _ (by omega),
      List.take_succ_eq_append_getElem hnL, List.foldr_append]
    rfl

private theorem lookupMessage32_eq (beta gamma buf : Array GoldilocksExt3) (l : Lookup) :
    lookupMessage32 (beta.map ofE) (gamma.map ofE) (buf.map ofE) l =
      (lookupMessage 3 (basisTable Goldilocks) beta gamma buf l).map ofE := by
  unfold lookupMessage32 lookupMessage
  dsimp only
  have hz : #[E32.zero, E32.zero, E32.zero] =
      (Array.ofFn (n := 3) fun _ => (0 : GoldilocksExt3)).map ofE := by
    apply Array.ext
    · simp
    · intro k hk1 _
      have hk : k < 3 := by simpa using hk1
      simp only [Array.getElem_map, Array.getElem_ofFn]
      match k, hk with
      | 0, _ => exact ofE_zero.symm
      | 1, _ => exact ofE_zero.symm
      | 2, _ => exact ofE_zero.symm
  rw [hz, lookupMessageArgsLoop_eq gamma buf l.args l.args.size _ (Nat.le_refl _)]
  have hfp : (l.args.toList.take l.args.size).foldr
      (fun arg a =>
        let shifted := coordMul 3 (basisTable Goldilocks) a gamma
        Array.ofFn (n := 3) fun k =>
          if k.val = 0 then shifted.getD 0 0 + buf.getD arg 0 else shifted.getD k.val 0)
      (Array.ofFn (n := 3) fun _ => 0) =
    l.args.foldr
      (fun arg a =>
        let shifted := coordMul 3 (basisTable Goldilocks) a gamma
        Array.ofFn (n := 3) fun k =>
          if k.val = 0 then shifted.getD 0 0 + buf.getD arg 0 else shifted.getD k.val 0)
      (Array.ofFn (n := 3) fun _ => 0) := by
    rw [← Array.length_toList, List.take_length, Array.foldr_toList, Array.length_toList]
  rw [hfp]
  apply Array.ext
  · simp
  · intro k hk1 _
    have hk : k < 3 := by simpa using hk1
    simp only [Array.getElem_map, Array.getElem_ofFn]
    match k, hk with
    | 0, _ => simp only [array_map_getD_ofE, E32.add_ofE]; rfl
    | 1, _ => simp only [array_map_getD_ofE, E32.add_ofE]; rfl
    | 2, _ => simp only [array_map_getD_ofE, E32.add_ofE]; rfl

private theorem buildChunkMsgs_eq (beta gamma buf : Array GoldilocksExt3)
    (lookups : Array Lookup) (start stop : Nat) :
    buildChunkMsgs (beta.map ofE) (gamma.map ofE) (buf.map ofE) lookups start
        (min stop lookups.size - start) (Array.emptyWithCapacity (min stop lookups.size - start)) =
      ((lookups.extract start stop).map (lookupMessage 3 (basisTable Goldilocks) beta gamma buf)).map
        (Array.map ofE) := by
  have hszEx : (lookups.extract start stop).size = min stop lookups.size - start := by
    rw [Array.size_extract]
  have haux : ∀ (rem off : Nat) (acc : Array (Array E32)), off + rem = min stop lookups.size - start →
      (buildChunkMsgs (beta.map ofE) (gamma.map ofE) (buf.map ofE) lookups (start + off) rem acc).toList =
        acc.toList ++ (((lookups.extract start stop).toList.drop off).map
          (fun l => (lookupMessage 3 (basisTable Goldilocks) beta gamma buf l).map ofE)) := by
    intro rem
    induction rem with
    | zero =>
      intro off acc h
      have hge : (lookups.extract start stop).toList.length ≤ off := by
        rw [Array.length_toList, hszEx]; omega
      rw [buildChunkMsgs, List.drop_eq_nil_of_le hge, List.map_nil, List.append_nil]
    | succ rem ih =>
      intro off acc h
      unfold buildChunkMsgs
      have hi : start + off < lookups.size := by omega
      have hoff : off < (lookups.extract start stop).size := by rw [hszEx]; omega
      have hoffL : off < (lookups.extract start stop).toList.length := by
        rw [Array.length_toList]; exact hoff
      simp only [hi, ↓reduceDIte]
      have hadd : start + off + 1 = start + (off + 1) := by omega
      rw [hadd, ih (off + 1) _ (by omega), List.drop_eq_getElem_cons hoffL, List.map_cons,
        Array.getElem_toList, Array.getElem_extract, Array.toList_push, lookupMessage32_eq,
        List.append_assoc, List.singleton_append]
  apply Array.toList_inj.mp
  have h0 := haux (min stop lookups.size - start) 0 (Array.emptyWithCapacity (min stop lookups.size - start)) (Nat.zero_add _)
  rw [Nat.add_zero, List.drop_zero] at h0
  rw [h0]
  simp only [Array.emptyWithCapacity, Array.toList_empty, List.nil_append, Array.toList_map, List.map_map]
  rfl

private theorem buildChunkMults_eq (buf : Array GoldilocksExt3) (lookups : Array Lookup)
    (start stop : Nat) :
    buildChunkMults (buf.map ofE) lookups start (min stop lookups.size - start)
        (Array.emptyWithCapacity (min stop lookups.size - start)) =
      ((lookups.extract start stop).map fun l => buf.getD l.multiplicity 0).map ofE := by
  have hszEx : (lookups.extract start stop).size = min stop lookups.size - start := by
    rw [Array.size_extract]
  have haux : ∀ (rem off : Nat) (acc : Array E32), off + rem = min stop lookups.size - start →
      (buildChunkMults (buf.map ofE) lookups (start + off) rem acc).toList =
        acc.toList ++ (((lookups.extract start stop).toList.drop off).map
          (fun l => ofE (buf.getD l.multiplicity 0))) := by
    intro rem
    induction rem with
    | zero =>
      intro off acc h
      have hge : (lookups.extract start stop).toList.length ≤ off := by
        rw [Array.length_toList, hszEx]; omega
      rw [buildChunkMults, List.drop_eq_nil_of_le hge, List.map_nil, List.append_nil]
    | succ rem ih =>
      intro off acc h
      unfold buildChunkMults
      have hi : start + off < lookups.size := by omega
      have hoff : off < (lookups.extract start stop).size := by rw [hszEx]; omega
      have hoffL : off < (lookups.extract start stop).toList.length := by
        rw [Array.length_toList]; exact hoff
      simp only [hi, ↓reduceDIte]
      have hadd : start + off + 1 = start + (off + 1) := by omega
      rw [hadd, ih (off + 1) _ (by omega), List.drop_eq_getElem_cons hoffL, List.map_cons,
        Array.getElem_toList, Array.getElem_extract, Array.toList_push, array_map_getD_ofE,
        List.append_assoc, List.singleton_append]
  apply Array.toList_inj.mp
  have h0 := haux (min stop lookups.size - start) 0 (Array.emptyWithCapacity (min stop lookups.size - start)) (Nat.zero_add _)
  rw [Nat.add_zero, List.drop_zero] at h0
  rw [h0]
  simp only [Array.emptyWithCapacity, Array.toList_empty, List.nil_append, Array.toList_map, List.map_map]
  rfl

private theorem prodAllMsgs_eq (msgs : Array (Array GoldilocksExt3)) :
    ∀ (rem i : Nat) (acc : Array GoldilocksExt3), i + rem = msgs.size →
      prodAllMsgs (msgs.map (Array.map ofE)) i rem (acc.map ofE) =
        ((msgs.toList.drop i).foldl (coordMul 3 (basisTable Goldilocks)) acc).map ofE
  | 0, i, acc, h => by
    have hge : msgs.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [prodAllMsgs, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold prodAllMsgs
    have hi : i < msgs.size := by omega
    have hiM : i < (msgs.map (Array.map ofE)).size := by simpa using hi
    have hiL : i < msgs.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [coordMul32_eq, List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact prodAllMsgs_eq msgs rem (i + 1) _ (by omega)

private theorem prodOtherMsgs_eq (msgs : Array (Array GoldilocksExt3)) (skip : Nat) :
    ∀ (rem i : Nat) (acc : Array GoldilocksExt3), i + rem = msgs.size →
      prodOtherMsgs (msgs.map (Array.map ofE)) skip i rem (acc.map ofE) =
        ((List.range' i rem 1).foldl
          (fun prod k => if k = skip then prod else coordMul 3 (basisTable Goldilocks) prod (msgs.getD k #[]))
          acc).map ofE
  | 0, _, acc, _ => by simp [prodOtherMsgs]
  | rem + 1, i, acc, h => by
    unfold prodOtherMsgs
    rw [List.range'_succ, List.foldl_cons]
    by_cases he : i = skip
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte]
      exact prodOtherMsgs_eq msgs i rem (i + 1) acc (by omega)
    · have hb : (i == skip) = false := beq_false_of_ne he
      simp only [hb, he, Bool.false_eq_true, ↓reduceIte, array_map_getD_rowE32, coordMul32_eq]
      exact prodOtherMsgs_eq msgs skip rem (i + 1) _ (by omega)

private theorem groupSubLoop_eq (msgs : Array (Array GoldilocksExt3)) (mults : Array GoldilocksExt3) :
    ∀ (rem j : Nat) (acc : Array GoldilocksExt3), j + rem = msgs.size →
      groupSubLoop (msgs.map (Array.map ofE)) (mults.map ofE) j rem (acc.map ofE) =
        ((List.range' j rem 1).foldl
          (fun a idx =>
            let others := (List.range msgs.size).foldl
              (fun prod i => if i = idx then prod else coordMul 3 (basisTable Goldilocks) prod (msgs.getD i #[]))
              (coordOne 3)
            Array.ofFn (n := 3) fun k => a.getD k.val 0 - others.getD k.val 0 * mults.getD idx 0)
          acc).map ofE
  | 0, _, acc, _ => by simp [groupSubLoop]
  | rem + 1, j, acc, h => by
    unfold groupSubLoop
    dsimp only
    rw [List.range'_succ, List.foldl_cons, Array.size_map, coordOne32_eq,
      prodOtherMsgs_eq msgs j msgs.size 0 (coordOne 3) (Nat.zero_add _), ← List.range_eq_range']
    let others := (List.range msgs.size).foldl
      (fun prod i => if i = j then prod else coordMul 3 (basisTable Goldilocks) prod (msgs.getD i #[]))
      (coordOne 3)
    have hstep :
        #[E32.sub ((acc.map ofE).getD 0 E32.zero) (E32.mul ((others.map ofE).getD 0 E32.zero) ((mults.map ofE).getD j E32.zero)),
          E32.sub ((acc.map ofE).getD 1 E32.zero) (E32.mul ((others.map ofE).getD 1 E32.zero) ((mults.map ofE).getD j E32.zero)),
          E32.sub ((acc.map ofE).getD 2 E32.zero) (E32.mul ((others.map ofE).getD 2 E32.zero) ((mults.map ofE).getD j E32.zero))] =
        (Array.ofFn (n := 3) fun k => acc.getD k.val 0 - others.getD k.val 0 * mults.getD j 0).map ofE := by
      apply Array.ext
      · simp
      · intro k hk1 _
        have hk : k < 3 := by simpa using hk1
        simp only [Array.getElem_map, Array.getElem_ofFn]
        match k, hk with
        | 0, _ => simp only [array_map_getD_ofE, E32.mul_ofE, E32.sub_ofE]; rfl
        | 1, _ => simp only [array_map_getD_ofE, E32.mul_ofE, E32.sub_ofE]; rfl
        | 2, _ => simp only [array_map_getD_ofE, E32.mul_ofE, E32.sub_ofE]; rfl
    change groupSubLoop (msgs.map (Array.map ofE)) (mults.map ofE) (j + 1) rem
        #[E32.sub ((acc.map ofE).getD 0 E32.zero) (E32.mul ((others.map ofE).getD 0 E32.zero) ((mults.map ofE).getD j E32.zero)),
          E32.sub ((acc.map ofE).getD 1 E32.zero) (E32.mul ((others.map ofE).getD 1 E32.zero) ((mults.map ofE).getD j E32.zero)),
          E32.sub ((acc.map ofE).getD 2 E32.zero) (E32.mul ((others.map ofE).getD 2 E32.zero) ((mults.map ofE).getD j E32.zero))] = _
    rw [hstep]
    exact groupSubLoop_eq msgs mults rem (j + 1) _ (by omega)

private theorem groupConstraint32_eq (msgs : Array (Array GoldilocksExt3))
    (mults diff : Array GoldilocksExt3) :
    groupConstraint32 (msgs.map (Array.map ofE)) (mults.map ofE) (diff.map ofE) =
      (groupConstraint 3 (basisTable Goldilocks) msgs mults diff).map ofE := by
  unfold groupConstraint32 groupConstraint
  dsimp only
  rw [Array.size_map, coordOne32_eq,
    prodAllMsgs_eq msgs msgs.size 0 (coordOne 3) (Nat.zero_add _), List.drop_zero,
    Array.foldl_toList, coordMul32_eq,
    groupSubLoop_eq msgs mults msgs.size 0 _ (Nat.zero_add _), ← List.range_eq_range']

private theorem groupConstraint_size (msgs : Array (Array GoldilocksExt3))
    (mults diff : Array GoldilocksExt3) :
    (groupConstraint 3 (basisTable Goldilocks) msgs mults diff).size = 3 := by
  unfold groupConstraint
  have hgo : ∀ (xs : List Nat) (acc : Array GoldilocksExt3), acc.size = 3 →
      (xs.foldl (fun a j =>
        let others := (List.range msgs.size).foldl
          (fun prod i => if i = j then prod else coordMul 3 (basisTable Goldilocks) prod (msgs.getD i #[]))
          (coordOne 3)
        Array.ofFn (n := 3) fun k => a.getD k.val 0 - others.getD k.val 0 * mults.getD j 0) acc).size = 3 := by
    intro xs
    induction xs with
    | nil => intro acc ha; exact ha
    | cons _ rest ih => intro acc _; rw [List.foldl_cons]; exact ih _ (by simp)
  exact hgo _ _ (by unfold coordMul; simp)

private theorem array_push3_eq_append {α : Type} [Inhabited α] (out a : Array α) (ha : a.size = 3) :
    ((out.push (a.getD 0 default)).push (a.getD 1 default)).push (a.getD 2 default) = out ++ a := by
  apply Array.toList_inj.mp
  have hlist : a.toList = [a[0]'(by omega), a[1]'(by omega), a[2]'(by omega)] := by
    apply List.ext_getElem
    · simp [ha]
    · intro i hi1 hi2
      have hi : i < 3 := by simpa [ha] using hi1
      match i, hi with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
  rw [Array.toList_push, Array.toList_push, Array.toList_push, Array.toList_append,
    array_getD_lt _ _ (by omega), array_getD_lt _ _ (by omega), array_getD_lt _ _ (by omega), hlist]
  simp [List.append_assoc]

private theorem logupGroupsLoop_eq (lookups : Array Lookup)
    (buf stage2 beta gamma wrap : Array GoldilocksExt3) (size groups : Nat) :
    ∀ (rem g : Nat) (out : Array GoldilocksExt3), g + rem = groups →
      logupGroupsLoop lookups (buf.map ofE) (stage2.map ofE) (beta.map ofE) (gamma.map ofE)
        (wrap.map ofE) size groups g rem (out.map ofE) =
      ((List.range' g rem 1).foldl
        (fun acc k =>
          let chunk := lookups.extract (k * size) ((k + 1) * size)
          let diff : Array GoldilocksExt3 := Array.ofFn (n := 3) fun j =>
            (if k + 1 < groups then stage2.getD ((k + 1) * 3 + j.val) 0 else wrap.getD j.val 0)
              - stage2.getD (k * 3 + j.val) 0
          acc ++ groupConstraint 3 (basisTable Goldilocks)
            (chunk.map (lookupMessage 3 (basisTable Goldilocks) beta gamma buf))
            (chunk.map fun l => buf.getD l.multiplicity 0) diff)
        out).map ofE
  | 0, _, out, _ => by simp [logupGroupsLoop]
  | rem + 1, g, out, h => by
    unfold logupGroupsLoop
    dsimp only
    rw [List.range'_succ, List.foldl_cons, buildChunkMsgs_eq, buildChunkMults_eq]
    let diffS : Array GoldilocksExt3 := Array.ofFn (n := 3) fun j =>
      (if g + 1 < groups then stage2.getD ((g + 1) * 3 + j.val) 0 else wrap.getD j.val 0)
        - stage2.getD (g * 3 + j.val) 0
    have hdiff :
        #[E32.sub (if g + 1 < groups then (stage2.map ofE).getD ((g + 1) * 3) E32.zero else (wrap.map ofE).getD 0 E32.zero)
            ((stage2.map ofE).getD (g * 3) E32.zero),
          E32.sub (if g + 1 < groups then (stage2.map ofE).getD ((g + 1) * 3 + 1) E32.zero else (wrap.map ofE).getD 1 E32.zero)
            ((stage2.map ofE).getD (g * 3 + 1) E32.zero),
          E32.sub (if g + 1 < groups then (stage2.map ofE).getD ((g + 1) * 3 + 2) E32.zero else (wrap.map ofE).getD 2 E32.zero)
            ((stage2.map ofE).getD (g * 3 + 2) E32.zero)] = diffS.map ofE := by
      apply Array.ext
      · simp [diffS]
      · intro k hk1 _
        have hk : k < 3 := by simpa using hk1
        simp only [diffS, Array.getElem_map, Array.getElem_ofFn]
        match k, hk with
        | 0, _ =>
          by_cases hg : g + 1 < groups <;> simp only [hg, ↓reduceIte, array_map_getD_ofE, E32.sub_ofE, Nat.add_zero] <;> rfl
        | 1, _ =>
          by_cases hg : g + 1 < groups <;> simp only [hg, ↓reduceIte, array_map_getD_ofE, E32.sub_ofE] <;> rfl
        | 2, _ =>
          by_cases hg : g + 1 < groups <;> simp only [hg, ↓reduceIte, array_map_getD_ofE, E32.sub_ofE] <;> rfl
    rw [hdiff, groupConstraint32_eq]
    let gc := groupConstraint 3 (basisTable Goldilocks)
      ((lookups.extract (g * size) ((g + 1) * size)).map (lookupMessage 3 (basisTable Goldilocks) beta gamma buf))
      ((lookups.extract (g * size) ((g + 1) * size)).map fun l => buf.getD l.multiplicity 0) diffS
    have hgcSz : (gc.map ofE).size = 3 := by rw [Array.size_map]; exact groupConstraint_size _ _ _
    have hpush : (((out.map ofE).push ((gc.map ofE).getD 0 E32.zero)).push
        ((gc.map ofE).getD 1 E32.zero)).push ((gc.map ofE).getD 2 E32.zero) = (out ++ gc).map ofE := by
      have he : (default : E32) = E32.zero := rfl
      rw [← he, array_push3_eq_append (out.map ofE) (gc.map ofE) hgcSz, Array.map_append]
    change logupGroupsLoop lookups (buf.map ofE) (stage2.map ofE) (beta.map ofE) (gamma.map ofE)
      (wrap.map ofE) size groups (g + 1) rem
      ((((out.map ofE).push ((gc.map ofE).getD 0 E32.zero)).push
        ((gc.map ofE).getD 1 E32.zero)).push ((gc.map ofE).getD 2 E32.zero)) = _
    rw [hpush]
    exact logupGroupsLoop_eq lookups buf stage2 beta gamma wrap size groups rem (g + 1) (out ++ gc) (by omega)

private def ofRowValues (v : RowValues GoldilocksExt3) : RowValues E32 where
  preprocessed := v.preprocessed.map ofE
  preprocessedNext := v.preprocessedNext.map ofE
  main := v.main.map ofE
  mainNext := v.mainNext.map ofE
  stage2 := v.stage2.map ofE
  stage2Next := v.stage2Next.map ofE
  publics := v.publics.map ofE
  isFirstRow := ofE v.isFirstRow
  isLastRow := ofE v.isLastRow
  isTransition := ofE v.isTransition

private theorem rowVar32_eq (v : RowValues GoldilocksExt3) (col : ColRef) :
    rowVar32 (ofRowValues v) col = ofE (v.var col) := by
  unfold rowVar32 RowValues.var ofRowValues
  cases col.source <;> cases col.next <;> exact array_map_getD_ofE _ _

private theorem evalNode32_eq (v : RowValues GoldilocksExt3) (buf : Array GoldilocksExt3)
    (nd : Node Goldilocks) :
    evalNode32 (ofRowValues v) (buf.map ofE) (ofNode nd) = ofE (evalNode v buf nd) := by
  cases nd with
  | const c => dsimp only [evalNode32, evalNode, ofNode]; rw [E32.embed_ofG]; rfl
  | var col => dsimp only [evalNode32, evalNode, ofNode]; exact rowVar32_eq v col
  | pub idx => dsimp only [evalNode32, evalNode, ofNode, ofRowValues]; exact array_map_getD_ofE _ _
  | isFirstRow => rfl
  | isLastRow => rfl
  | isTransition => rfl
  | add a b => dsimp only [evalNode32, evalNode, ofNode]; rw [array_map_getD_ofE, array_map_getD_ofE, E32.add_ofE]; rfl
  | sub a b => dsimp only [evalNode32, evalNode, ofNode]; rw [array_map_getD_ofE, array_map_getD_ofE, E32.sub_ofE]; rfl
  | mul a b => dsimp only [evalNode32, evalNode, ofNode]; rw [array_map_getD_ofE, array_map_getD_ofE, E32.mul_ofE]; rfl
  | neg a => dsimp only [evalNode32, evalNode, ofNode]; rw [array_map_getD_ofE, E32.neg_ofE]; rfl

private theorem graphSweepLoop32_eq (nodes : Array (Node Goldilocks)) (v : RowValues GoldilocksExt3) :
    ∀ (rem i : Nat) (buf : Array GoldilocksExt3), i + rem = nodes.size →
      graphSweepLoop32 (nodes.map ofNode) (ofRowValues v) i rem (buf.map ofE) =
        ((nodes.toList.drop i).foldl (fun b nd => b.push (evalNode v b nd)) buf).map ofE
  | 0, i, buf, h => by
    have hge : nodes.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [graphSweepLoop32, List.drop_eq_nil_of_le hge]
  | rem + 1, i, buf, h => by
    unfold graphSweepLoop32
    have hi : i < nodes.size := by omega
    have hiM : i < (nodes.map ofNode).size := by simpa using hi
    have hiL : i < nodes.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [evalNode32_eq, ← Array.map_push, List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact graphSweepLoop32_eq nodes v rem (i + 1) _ (by omega)

private theorem collectZeroValsLoop_eq (zeros : Array Nat) (buf : Array GoldilocksExt3) :
    ∀ (rem i : Nat) (acc : Array GoldilocksExt3), i + rem = zeros.size →
      collectZeroValsLoop zeros (buf.map ofE) i rem (acc.map ofE) =
        (acc ++ ((zeros.toList.drop i).map fun idx => buf.getD idx 0).toArray).map ofE
  | 0, i, acc, h => by
    have hge : zeros.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [collectZeroValsLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, acc, h => by
    unfold collectZeroValsLoop
    have hi : i < zeros.size := by omega
    have hiL : i < zeros.toList.length := by simpa using hi
    simp only [hi, ↓reduceDIte]
    rw [array_map_getD_ofE, ← Array.map_push, collectZeroValsLoop_eq zeros buf rem (i + 1) _ (by omega),
      List.drop_eq_getElem_cons hiL, List.map_cons]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem foldCompositionLoop_eq (vals : Array GoldilocksExt3) (alpha : GoldilocksExt3) :
    ∀ (rem i : Nat) (folded : GoldilocksExt3), i + rem = vals.size →
      foldCompositionLoop (vals.map ofE) (ofE alpha) i rem (ofE folded) =
        ofE ((vals.toList.drop i).foldl (fun f v => f * alpha + v) folded)
  | 0, i, folded, h => by
    have hge : vals.toList.length ≤ i := by rw [Array.length_toList]; omega
    simp [foldCompositionLoop, List.drop_eq_nil_of_le hge]
  | rem + 1, i, folded, h => by
    unfold foldCompositionLoop
    have hi : i < vals.size := by omega
    have hiM : i < (vals.map ofE).size := by simpa using hi
    have hiL : i < vals.toList.length := by simpa using hi
    simp only [hiM, ↓reduceDIte, Array.getElem_map]
    rw [E32.mul_ofE, E32.add_ofE, List.drop_eq_getElem_cons hiL, List.foldl_cons]
    simp only [Array.getElem_toList]
    exact foldCompositionLoop_eq vals alpha rem (i + 1) _ (by omega)

private theorem goldilocksExt3_zero_eq : GoldilocksExt3.zero = (0 : GoldilocksExt3) := rfl
private theorem goldilocksExt3_add_eq (a b : GoldilocksExt3) : a.add b = a + b := rfl
private theorem goldilocksExt3_sub_eq (a b : GoldilocksExt3) : a.sub b = a - b := rfl
private theorem goldilocksExt3_mul_eq (a b : GoldilocksExt3) : a.mul b = a * b := rfl
private theorem goldilocksExt3_embed_eq (a : Goldilocks) :
    GoldilocksExt3.embed a = ExtensionOps.embed a := rfl
private theorem goldilocks_inv_eq (a : Goldilocks) : a.inv = a⁻¹ := rfl

private theorem fromExtBasis3_of_steps (r : Array E32) (b : Nat) {x1 x2 x3 : E32}
    (h1 : (if b < r.size then E32.add E32.zero (E32.mul (r.getD b E32.zero) basisE0) else E32.zero) = x1)
    (h2 : (if b + 1 < r.size then E32.add x1 (E32.mul (r.getD (b + 1) E32.zero) basisE1) else x1) = x2)
    (h3 : (if b + 2 < r.size then E32.add x2 (E32.mul (r.getD (b + 2) E32.zero) basisE2) else x2) = x3) :
    fromExtBasis3 r b = x3 := by
  subst h1; subst h2; exact h3

private theorem fromExtBasis3_step_ofE (row : Array GoldilocksExt3) (s : GoldilocksExt3)
    (k : Nat) (b : E32) (be : GoldilocksExt3) (hb : b = ofE be) :
    (if k < (row.map ofE).size then
      E32.add (ofE s) (E32.mul ((row.map ofE).getD k E32.zero) b)
    else ofE s) =
    ofE (if k < row.size then s + row.getD k 0 * be else s) := by
  rw [Array.size_map]
  by_cases hk : k < row.size
  · simp only [hk, ↓reduceIte]
    rw [array_map_getD_ofE, hb, E32.mul_ofE, E32.add_ofE, goldilocksExt3_mul_eq, goldilocksExt3_add_eq]
  · simp only [hk, ↓reduceIte]

private theorem fromExtBasis_sz0 {F EF : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    (coords : Array EF) (h : coords.size = 0) :
    fromExtBasis F coords = 0 := by
  unfold fromExtBasis
  rw [h, List.range_zero, List.foldl_nil]

private theorem fromExtBasis_sz1 {F EF : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    (coords : Array EF) (h : coords.size = 1) :
    fromExtBasis F coords = 0 + coords.getD 0 0 * basisElem F 0 := by
  unfold fromExtBasis
  rw [h, show List.range 1 = [0] from rfl]
  rfl

private theorem fromExtBasis_sz2 {F EF : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    (coords : Array EF) (h : coords.size = 2) :
    fromExtBasis F coords =
      (0 + coords.getD 0 0 * basisElem F 0) + coords.getD 1 0 * basisElem F 1 := by
  unfold fromExtBasis
  rw [h, show List.range 2 = [0, 1] from rfl]
  rfl

private theorem fromExtBasis_sz3 {F EF : Type} [FieldOps F] [FieldOps EF] [ExtensionOps F EF]
    (coords : Array EF) (h : coords.size = 3) :
    fromExtBasis F coords =
      ((0 + coords.getD 0 0 * basisElem F 0) + coords.getD 1 0 * basisElem F 1) +
        coords.getD 2 0 * basisElem F 2 := by
  unfold fromExtBasis
  rw [h, show List.range 3 = [0, 1, 2] from rfl]
  rfl

private theorem fromExtBasis3_eq (row : Array GoldilocksExt3) (i : Nat) :
    fromExtBasis3 (row.map ofE) (i * 3) =
      ofE (fromExtBasis Goldilocks (row.extract (i * 3) ((i + 1) * 3))) := by
  let s1 : GoldilocksExt3 :=
    if i * 3 < row.size then (0 : GoldilocksExt3) + row.getD (i * 3) 0 * basisElem Goldilocks 0 else 0
  have h1 : (if i * 3 < (row.map ofE).size then
      E32.add E32.zero (E32.mul ((row.map ofE).getD (i * 3) E32.zero) basisE0) else E32.zero) =
      ofE s1 := by
    rw [← ofE_zero, goldilocksExt3_zero_eq]
    exact fromExtBasis3_step_ofE row 0 (i * 3) basisE0 (basisElem Goldilocks 0) basisE0_eq
  let s2 : GoldilocksExt3 :=
    if i * 3 + 1 < row.size then s1 + row.getD (i * 3 + 1) 0 * basisElem Goldilocks 1 else s1
  have h2 : (if i * 3 + 1 < (row.map ofE).size then
      E32.add (ofE s1) (E32.mul ((row.map ofE).getD (i * 3 + 1) E32.zero) basisE1) else ofE s1) =
      ofE s2 :=
    fromExtBasis3_step_ofE row s1 (i * 3 + 1) basisE1 (basisElem Goldilocks 1) basisE1_eq
  have h3 := fromExtBasis3_step_ofE row s2 (i * 3 + 2) basisE2 (basisElem Goldilocks 2) basisE2_eq
  rw [fromExtBasis3_of_steps (row.map ofE) (i * 3) h1 h2 h3]
  apply congrArg ofE
  have hstop : (i + 1) * 3 = i * 3 + 3 := by omega
  rw [hstop]
  have hget : ∀ o, o < min (i * 3 + 3) row.size - i * 3 →
      (row.extract (i * 3) (i * 3 + 3)).getD o 0 = row.getD (i * 3 + o) 0 := fun o ho =>
    extract_getD_eq row (i * 3) (i * 3 + 3) o ho
  by_cases h0 : i * 3 < row.size
  · have hs1 : s1 = (0 : GoldilocksExt3) + row.getD (i * 3) 0 * basisElem Goldilocks 0 := by
      simp only [s1, h0, ↓reduceIte]
    by_cases h1' : i * 3 + 1 < row.size
    · have hs2 : s2 = s1 + row.getD (i * 3 + 1) 0 * basisElem Goldilocks 1 := by
        simp only [s2, h1', ↓reduceIte]
      by_cases h2' : i * 3 + 2 < row.size
      · have hsz : (row.extract (i * 3) (i * 3 + 3)).size = 3 := by rw [Array.size_extract]; omega
        rw [fromExtBasis_sz3 _ hsz]
        simp only [h2', ↓reduceIte, hs2, hs1, hget 0 (by omega), hget 1 (by omega),
          hget 2 (by omega), Nat.add_zero]
      · have hsz : (row.extract (i * 3) (i * 3 + 3)).size = 2 := by rw [Array.size_extract]; omega
        rw [fromExtBasis_sz2 _ hsz]
        simp only [h2', ↓reduceIte, hs2, hs1, hget 0 (by omega), hget 1 (by omega), Nat.add_zero]
    · have h2' : ¬ (i * 3 + 2 < row.size) := by omega
      have hs2 : s2 = s1 := by simp only [s2, h1', ↓reduceIte]
      have hsz : (row.extract (i * 3) (i * 3 + 3)).size = 1 := by rw [Array.size_extract]; omega
      rw [fromExtBasis_sz1 _ hsz]
      simp only [h2', ↓reduceIte, hs2, hs1, hget 0 (by omega), Nat.add_zero]
  · have h1' : ¬ (i * 3 + 1 < row.size) := by omega
    have h2' : ¬ (i * 3 + 2 < row.size) := by omega
    have hs1 : s1 = 0 := by simp only [s1, h0, ↓reduceIte]
    have hs2 : s2 = s1 := by simp only [s2, h1', ↓reduceIte]
    have hsz : (row.extract (i * 3) (i * 3 + 3)).size = 0 := by rw [Array.size_extract]; omega
    rw [fromExtBasis_sz0 _ hsz]
    simp only [h2', ↓reduceIte, hs2, hs1]

private theorem quotientValueLoop32_eq (zetaPowN : GoldilocksExt3) (row : Array GoldilocksExt3) :
    ∀ (rem i : Nat) (acc pow : GoldilocksExt3),
      quotientValueLoop32 (ofE zetaPowN) (row.map ofE) i rem (ofE acc) (ofE pow) =
        ofE (((List.range' i rem 1).foldl
          (fun (st : GoldilocksExt3 × GoldilocksExt3) j =>
            (st.1 + st.2 * fromExtBasis Goldilocks (row.extract (j * 3) ((j + 1) * 3)), st.2 * zetaPowN))
          (acc, pow)).1)
  | 0, _, _, _ => rfl
  | rem + 1, i, acc, pow => by
    unfold quotientValueLoop32
    dsimp only
    rw [fromExtBasis3_eq, E32.mul_ofE, E32.add_ofE, E32.mul_ofE, List.range'_succ, List.foldl_cons]
    exact quotientValueLoop32_eq zetaPowN row rem (i + 1) _ _

private theorem array_ofFn3_toList {α : Type} (f : Fin 3 → α) :
    (Array.ofFn f).toList = [f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩] := by
  apply List.ext_getElem
  · simp
  · intro m hm1 _
    have hm : m < 3 := by simpa using hm1
    match m, hm with | 0, _ => simp | 1, _ => simp | 2, _ => simp

private theorem circuitOk32_eq (c : Circuit Goldilocks) (k : Nat)
    (beta gamma acc nextAcc alpha zeta : GoldilocksExt3)
    (preprocessed main stage2 : Array (Array GoldilocksExt3)) (quotientRow : Array GoldilocksExt3)
    (hk : k ≤ 31) (hdeg : c.maxConstraintDegree < 2 ^ 16) :
    circuitOk32 (ofCircuit c) k (ofE beta) (ofE gamma) (ofE acc) (ofE nextAcc) (ofE alpha) (ofE zeta)
        (preprocessed.map (Array.map ofE)) (main.map (Array.map ofE)) (stage2.map (Array.map ofE))
        (quotientRow.map ofE) =
      circuitOk c k beta gamma acc nextAcc alpha zeta preprocessed main stage2 quotientRow := by
  unfold circuitOk32 circuitOk
  dsimp only [ofCircuit, ofGraph]
  have hd : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
  let sels := selectorsAt (F := Goldilocks) k zeta
  have hzp : E32.powTwo (ofE zeta) k = ofE (fieldPowTwo zeta k) := E32.powTwo_ofE zeta k
  have hvan : E32.sub (ofE (fieldPowTwo zeta k)) E32.one = ofE (fieldPowTwo zeta k - 1) := by
    rw [← ofE_one, E32.sub_ofE]; rfl
  have hginv : F32.inv (F32.twoAdicGenerator k) = ofG (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹ := by
    rw [F32.twoAdicGenerator_eq, F32.inv_ofG]; rfl
  have hlast : E32.embed (ofG (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹) =
      ofE (ExtensionOps.embed (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹) := by
    rw [E32.embed_ofG]; rfl
  have hifr : E32.mul (ofE (fieldPowTwo zeta k - 1)) (E32.inv (E32.sub (ofE zeta) E32.one)) =
      ofE sels.isFirstRow := by
    unfold sels selectorsAt
    dsimp only
    rw [← ofE_one, E32.sub_ofE, E32.inv_ofE, E32.mul_ofE]; rfl
  have hitr : E32.sub (ofE zeta) (ofE (ExtensionOps.embed (TwoAdicOps.twoAdicGenerator (F := Goldilocks) k)⁻¹)) =
      ofE sels.isTransition := by
    unfold sels selectorsAt
    dsimp only
    rw [E32.sub_ofE]; rfl
  have hilr : E32.mul (ofE (fieldPowTwo zeta k - 1)) (E32.inv (ofE sels.isTransition)) =
      ofE sels.isLastRow := by
    unfold sels selectorsAt
    dsimp only
    rw [E32.inv_ofE, E32.mul_ofE]; rfl
  have hinvV : E32.inv (ofE (fieldPowTwo zeta k - 1)) = ofE sels.invVanishing := by
    unfold sels selectorsAt
    dsimp only
    exact E32.inv_ofE _
  let publics := lookupPublics (F := Goldilocks) beta gamma acc nextAcc
  have hpub : #[E32.embed (ofE beta).c0, E32.embed (ofE beta).c1, E32.embed (ofE beta).c2,
      E32.embed (ofE gamma).c0, E32.embed (ofE gamma).c1, E32.embed (ofE gamma).c2,
      E32.embed (ofE acc).c0, E32.embed (ofE acc).c1, E32.embed (ofE acc).c2,
      E32.embed (ofE nextAcc).c0, E32.embed (ofE nextAcc).c1, E32.embed (ofE nextAcc).c2] =
      publics.map ofE := by
    unfold publics lookupPublics
    have h1 : ∀ e : GoldilocksExt3, (ofE e).c0 = ofG e.c0 ∧ (ofE e).c1 = ofG e.c1 ∧ (ofE e).c2 = ofG e.c2 :=
      fun _ => ⟨rfl, rfl, rfl⟩
    apply Array.toList_inj.mp
    rw [Array.toList_map, List.toList_toArray]
    simp only [h1, E32.embed_ofG, ExtensionOps.toBasis, GoldilocksExt3.toBasis, ExtensionOps.embed,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
  let view : RowValues GoldilocksExt3 :=
    { preprocessed := preprocessed.getD 0 #[]
      preprocessedNext := preprocessed.getD 1 #[]
      main := main.getD 0 #[]
      mainNext := main.getD 1 #[]
      stage2 := stage2.getD 0 #[]
      stage2Next := stage2.getD 1 #[]
      publics := publics
      isFirstRow := sels.isFirstRow
      isLastRow := sels.isLastRow
      isTransition := sels.isTransition }
  have hview :
      ({ preprocessed := (preprocessed.map (Array.map ofE)).getD 0 #[]
         preprocessedNext := (preprocessed.map (Array.map ofE)).getD 1 #[]
         main := (main.map (Array.map ofE)).getD 0 #[]
         mainNext := (main.map (Array.map ofE)).getD 1 #[]
         stage2 := (stage2.map (Array.map ofE)).getD 0 #[]
         stage2Next := (stage2.map (Array.map ofE)).getD 1 #[]
         publics := publics.map ofE
         isFirstRow := ofE sels.isFirstRow
         isLastRow := ofE sels.isLastRow
         isTransition := ofE sels.isTransition } : RowValues E32) = ofRowValues view := by
    simp only [view, ofRowValues, array_map_getD_rowE32]
  have h2k : 2 ^ k < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk; omega
  let lastRowVal : Goldilocks := fieldOfNat (2 ^ k) * TwoAdicOps.twoAdicGenerator (F := Goldilocks) k
  have hlr : F32.mul (F32.ofNat (2 ^ k)) (F32.twoAdicGenerator k) = ofG lastRowVal := by
    rw [F32.ofNat_eq h2k, F32.twoAdicGenerator_eq, F32.mul_ofG]; rfl
  let deltaScaled : Array GoldilocksExt3 := Array.ofFn (n := 3) fun j =>
    (publics.getD (3 * 3 + j.val) 0 - publics.getD (2 * 3 + j.val) 0) * ExtensionOps.embed lastRowVal⁻¹
  let wrapS : Array GoldilocksExt3 := Array.ofFn (n := 3) fun j =>
    view.stage2Next.getD j.val 0 + sels.isLastRow * deltaScaled.getD j.val 0
  have hwrap :
      #[E32.add (((stage2.map (Array.map ofE)).getD 1 #[]).getD 0 E32.zero)
          (E32.mul (ofE sels.isLastRow) (E32.mul (E32.sub ((publics.map ofE).getD 9 E32.zero) ((publics.map ofE).getD 6 E32.zero))
            (E32.embed (F32.inv (ofG lastRowVal))))),
        E32.add (((stage2.map (Array.map ofE)).getD 1 #[]).getD 1 E32.zero)
          (E32.mul (ofE sels.isLastRow) (E32.mul (E32.sub ((publics.map ofE).getD 10 E32.zero) ((publics.map ofE).getD 7 E32.zero))
            (E32.embed (F32.inv (ofG lastRowVal))))),
        E32.add (((stage2.map (Array.map ofE)).getD 1 #[]).getD 2 E32.zero)
          (E32.mul (ofE sels.isLastRow) (E32.mul (E32.sub ((publics.map ofE).getD 11 E32.zero) ((publics.map ofE).getD 8 E32.zero))
            (E32.embed (F32.inv (ofG lastRowVal)))))] = wrapS.map ofE := by
    have hds : ∀ (m : Nat) (hm : m < 3),
        deltaScaled.getD m 0 =
        (publics.getD (9 + m) 0 - publics.getD (6 + m) 0) * ExtensionOps.embed lastRowVal⁻¹ := by
      intro m hm
      have hszD : deltaScaled.size = 3 := Array.size_ofFn
      rw [array_getD_lt deltaScaled 0 (by omega)]
      unfold deltaScaled
      simp only [Array.getElem_ofFn]
    apply Array.toList_inj.mp
    rw [Array.toList_map, show wrapS.toList = _ from array_ofFn3_toList _,
      List.map_cons, List.map_cons, List.map_cons, List.map_nil]
    rw [hds 0 (by omega), hds 1 (by omega), hds 2 (by omega),
      array_map_getD_rowE32,
      array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofE,
      array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofE,
      array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofE,
      F32.inv_ofG, E32.embed_ofG,
      E32.sub_ofE, E32.sub_ofE, E32.sub_ofE,
      E32.mul_ofE, E32.mul_ofE, E32.mul_ofE,
      E32.mul_ofE, E32.mul_ofE, E32.mul_ofE,
      E32.add_ofE, E32.add_ofE, E32.add_ofE,
      goldilocks_inv_eq, goldilocksExt3_embed_eq,
      goldilocksExt3_sub_eq, goldilocksExt3_sub_eq, goldilocksExt3_sub_eq,
      goldilocksExt3_mul_eq, goldilocksExt3_mul_eq, goldilocksExt3_mul_eq,
      goldilocksExt3_mul_eq, goldilocksExt3_mul_eq, goldilocksExt3_mul_eq,
      goldilocksExt3_add_eq, goldilocksExt3_add_eq, goldilocksExt3_add_eq]
  have hpubSz : publics.size = 12 := by
    unfold publics lookupPublics; simp [ExtensionOps.toBasis, GoldilocksExt3.toBasis]
  have hExt3 : ∀ (start : Nat), start + 3 ≤ publics.size →
      #[(publics.map ofE).getD start E32.zero, (publics.map ofE).getD (start + 1) E32.zero,
        (publics.map ofE).getD (start + 2) E32.zero] = (publics.extract start (start + 3)).map ofE := by
    intro start hst
    have hexSz : (publics.extract start (start + 3)).size = 3 := by rw [Array.size_extract]; omega
    have hlist : (publics.extract start (start + 3)).toList =
        [publics[start]'(by omega), publics[start + 1]'(by omega), publics[start + 2]'(by omega)] := by
      apply List.ext_getElem
      · simp only [Array.length_toList, hexSz, List.length_cons, List.length_nil]
      · intro j hj1 _
        have hj : j < 3 := by rw [Array.length_toList, hexSz] at hj1; exact hj1
        simp only [Array.getElem_toList, Array.getElem_extract]
        match j, hj with
        | 0, _ => simp
        | 1, _ => rfl
        | 2, _ => rfl
    apply Array.toList_inj.mp
    rw [Array.toList_map, hlist, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      array_map_getD_ofE, array_map_getD_ofE, array_map_getD_ofE,
      array_getD_lt _ _ (by omega), array_getD_lt _ _ (by omega), array_getD_lt _ _ (by omega)]
  have hbetaArr : #[(publics.map ofE).getD 0 E32.zero, (publics.map ofE).getD 1 E32.zero,
      (publics.map ofE).getD 2 E32.zero] = (publics.extract 0 3).map ofE :=
    hExt3 0 (by omega)
  have hgammaArr : #[(publics.map ofE).getD 3 E32.zero, (publics.map ofE).getD 4 E32.zero,
      (publics.map ofE).getD 5 E32.zero] = (publics.extract 3 6).map ofE :=
    hExt3 3 (by omega)
  have hbuf : graphSweepLoop32 (c.graph.nodes.map ofNode) (ofRowValues view) 0 c.graph.nodes.size
      (Array.emptyWithCapacity c.graph.nodes.size) = (c.graph.sweep view).map ofE := by
    have hemp : Array.emptyWithCapacity c.graph.nodes.size = (#[] : Array GoldilocksExt3).map ofE := by
      apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
    rw [hemp, graphSweepLoop32_eq c.graph.nodes view c.graph.nodes.size 0 #[] (Nat.zero_add _),
      List.drop_zero, Array.foldl_toList]
    unfold Graph.sweep
    have hemp2 : Array.mkEmpty c.graph.nodes.size = (#[] : Array GoldilocksExt3) := by
      apply Array.toList_inj.mp; simp [Array.mkEmpty]
    rw [hemp2]
  have hvals0 : collectZeroValsLoop c.graph.zeros ((c.graph.sweep view).map ofE) 0 c.graph.zeros.size
      (Array.emptyWithCapacity (c.graph.zeros.size + max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1 * 3)) =
      (c.graph.constraintValues (c.graph.sweep view)).map ofE := by
    have hemp : Array.emptyWithCapacity (c.graph.zeros.size +
        max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1 * 3) =
        (#[] : Array GoldilocksExt3).map ofE := by
      apply Array.toList_inj.mp; simp [Array.emptyWithCapacity]
    rw [hemp, collectZeroValsLoop_eq c.graph.zeros (c.graph.sweep view) c.graph.zeros.size 0 #[] (Nat.zero_add _),
      List.drop_zero]
    exact congrArg (Array.map ofE) (by
      unfold Graph.constraintValues
      apply Array.toList_inj.mp
      simp [Array.toList_map])
  have hlogup :
      logupGroupsLoop c.graph.lookups ((c.graph.sweep view).map ofE) ((stage2.map (Array.map ofE)).getD 0 #[])
        ((publics.extract 0 3).map ofE) ((publics.extract 3 6).map ofE) (wrapS.map ofE)
        (max c.lookupGroupSize 1)
        (max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1)
        0 (max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1)
        ((c.graph.constraintValues (c.graph.sweep view)).map ofE) =
      (c.graph.constraintValues (c.graph.sweep view) ++
        logupConstraintValues Goldilocks c.graph.lookups (c.graph.sweep view) view.stage2
          view.stage2Next publics deltaScaled sels.isLastRow c.lookupGroupSize).map ofE := by
    rw [array_map_getD_rowE32]
    rw [logupGroupsLoop_eq c.graph.lookups (c.graph.sweep view) view.stage2
      (publics.extract 0 3) (publics.extract 3 6) wrapS (max c.lookupGroupSize 1)
      (max ((c.graph.lookups.size + (max c.lookupGroupSize 1 - 1)) / max c.lookupGroupSize 1) 1)
      _ 0 _ (Nat.zero_add _), ← List.range_eq_range']
    exact congrArg (Array.map ofE) (by
      unfold logupConstraintValues lookupGroups
      dsimp only [hd]
      have hfold_shift : ∀ (xs : List Nat) (f : Nat → Array GoldilocksExt3) (init a0 : Array GoldilocksExt3),
          xs.foldl (fun a g => a ++ f g) (a0 ++ init) = a0 ++ xs.foldl (fun a g => a ++ f g) init := by
        intro xs f
        induction xs with
        | nil => intro init a0; rfl
        | cons x rest ih =>
          intro init a0
          rw [List.foldl_cons, List.foldl_cons, Array.append_assoc, ih (init ++ f x) a0]
      have hinit : c.graph.constraintValues (c.graph.sweep view) =
          c.graph.constraintValues (c.graph.sweep view) ++ #[] := Array.append_empty.symm
      conv => lhs; rw [hinit]
      exact hfold_shift _ _ #[] (c.graph.constraintValues (c.graph.sweep view)))
  have hqd : nextPow2 (max c.maxConstraintDegree 2 - 1) = c.quotientDegree := by
    unfold Circuit.quotientDegree; exact nextPow2_eq (by omega)
  simp only [hzp, hvan, hginv, hlast, hifr, hilr, hitr, hinvV, hpub, hview, Array.size_map, hbuf,
    hlr, hwrap, hbetaArr, hgammaArr, hvals0, hlogup, hqd]
  have h0E : E32.zero = ofE (0 : GoldilocksExt3) := ofE_zero.symm
  have h1E : E32.one = ofE (1 : GoldilocksExt3) := ofE_one.symm
  rw [h0E, h1E, foldCompositionLoop_eq _ alpha _ 0 0 (Nat.zero_add _), List.drop_zero,
    Array.foldl_toList, E32.mul_ofE,
    quotientValueLoop32_eq (fieldPowTwo zeta k) quotientRow c.quotientDegree 0 0 1,
    ← List.range_eq_range', E32.beq_ofE]
  rfl

private theorem constraintsOkLoop32_eq (sys : System Goldilocks Digest) (p : ShardProof)
    (beta gamma acc alpha zeta : GoldilocksExt3) (hsys : SystemSmall sys) :
    ∀ (act : List Nat) (pos : Nat),
      (∀ pr ∈ act.zipIdx pos, p.logDegrees.getD pr.2 0 ≤ 31) →
      constraintsOkLoop32 (ofSystem sys) (ofProof p) (ofE beta) (ofE gamma) (ofE acc)
        (ofE alpha) (ofE zeta) act pos =
      (act.zipIdx pos).all fun (ci, idx) =>
        circuitOk (sys.circuits.getD ci default) (p.logDegrees.getD idx 0) beta gamma
          (if idx = 0 then acc else p.intermediateAccumulators.getD (idx - 1) 0)
          (p.intermediateAccumulators.getD idx 0) alpha zeta
          (preprocessedRows sys p ci) (p.stage1Opened.getD idx #[])
          (p.stage2Opened.getD idx #[]) ((p.quotientOpened.getD idx #[]).getD 0 #[])
  | [], _, _ => rfl
  | ci :: rest, pos, hk => by
    unfold constraintsOkLoop32
    rw [List.zipIdx_cons, List.all_cons, preprocessedRows32_eq]
    have hkp : p.logDegrees.getD pos 0 ≤ 31 := hk (ci, pos) (by simp)
    have hkr : ∀ pr ∈ rest.zipIdx (pos + 1), p.logDegrees.getD pr.2 0 ≤ 31 := fun pr hpr =>
      hk pr (by simp [hpr])
    have ⟨_, _, _, hdeg, _, _, _⟩ := systemSmall_getD hsys ci
    have hin : (if (pos == 0) = true then ofE acc
        else (ofProof p).intermediateAccumulators.getD (pos - 1) E32.zero) =
        ofE (if pos = 0 then acc else p.intermediateAccumulators.getD (pos - 1) 0) := by
      by_cases hp0 : pos = 0
      · subst hp0; simp
      · have hb : (pos == 0) = false := beq_false_of_ne hp0
        simp only [hp0, hb, Bool.false_eq_true, ↓reduceIte, ofProof, array_map_getD_ofE]
    rw [hin]
    have h1 : (ofSystem sys).circuits = sys.circuits.map ofCircuit := rfl
    have h2 : (ofProof p).logDegrees = p.logDegrees := rfl
    have h3 : (ofProof p).intermediateAccumulators = p.intermediateAccumulators.map ofE := rfl
    have h4 : (ofProof p).stage1Opened = p.stage1Opened.map ofMatE := rfl
    have h5 : (ofProof p).stage2Opened = p.stage2Opened.map ofMatE := rfl
    have h6 : (ofProof p).quotientOpened = p.quotientOpened.map ofMatE := rfl
    rw [h1, h2, h3, h4, h5, h6, array_map_getD_ofCircuit, array_map_getD_ofE,
      array_map_getD_matE32, array_map_getD_matE32, array_map_getD_matE32, array_map_getD_rowE32]
    dsimp only
    rw [circuitOk32_eq _ _ _ _ _ _ _ _ _ _ _ _ hkp hdeg,
      constraintsOkLoop32_eq sys p beta gamma acc alpha zeta hsys rest (pos + 1) hkr]
    cases circuitOk (sys.circuits.getD ci default) (p.logDegrees.getD pos 0) beta gamma
      (if pos = 0 then acc else p.intermediateAccumulators.getD (pos - 1) 0)
      (p.intermediateAccumulators.getD pos 0) alpha zeta (preprocessedRows sys p ci)
      (p.stage1Opened.getD pos #[]) (p.stage2Opened.getD pos #[])
      ((p.quotientOpened.getD pos #[]).getD 0 #[]) <;> rfl

private theorem verifyTensorMultiArity32_eq (init : ChallengerState)
    (sys : System Goldilocks Digest) (claims : Array (Array Goldilocks)) (p : ShardProof)
    (hsys : SystemSmall sys) (hcs : claims.size < 2 ^ 64)
    (hcl : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64) :
    verifyTensorMultiArity32 init (ofSystem sys) (claims.map (Array.map ofG)) (ofProof p) =
      Stark.verifyTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Single init sys claims p := by
  unfold verifyTensorMultiArity32 Stark.verifyTensorMultiArity
  rw [shapeOkStark32_eq sys p hsys]
  have hshCast : Stark.shapeOk (InputProof := v6InputMmcs.MultiProof)
      (CommitProof := v6FriMmcs.MultiProof) sys p = Stark.shapeOk sys p := rfl
  have hresCast : residual (InputProof := v6InputMmcs.MultiProof)
      (CommitProof := v6FriMmcs.MultiProof) p = residual p := rfl
  rw [hshCast, hresCast]
  cases hsh : Stark.shapeOk sys p with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    rw [residual32_eq, ← ofE_zero, E32.beq_ofE]
    cases hres : residual p == 0 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      have hsh' := hsh
      unfold Stark.shapeOk at hsh'
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsh'
      have hldSz : p.logDegrees.size = (activeIndices p.active).length := hsh'.1.1.1.1.1.1.1.1.2
      have hact := hsh'.2
      have hkZip : ∀ pr ∈ (activeIndices p.active).zipIdx, p.logDegrees.getD pr.2 0 ≤ 31 := by
        intro pr hpr
        have ha := hact pr hpr
        have h1 := ha.1.1.1.1.1.1
        have h2 := hsys.2.1
        omega
      have hldSmall : ∀ k ∈ p.logDegrees.toList, k < 2 ^ 64 := by
        intro k hk
        rw [List.mem_iff_getElem] at hk
        rcases hk with ⟨pos, hpos, rfl⟩
        have hposA : pos < p.logDegrees.size := by simpa using hpos
        have hposZ : pos < ((activeIndices p.active).zipIdx).length := by
          rw [List.length_zipIdx]; omega
        have hmem := List.getElem_mem hposZ
        simp only [List.getElem_zipIdx, Nat.zero_add] at hmem
        have hle := hkZip _ hmem
        rw [array_getD_lt _ _ hposA] at hle
        simp only [Array.getElem_toList]
        omega
      have hfmCast : Stark.firstMessage (InputProof := v6InputMmcs.MultiProof)
          (CommitProof := v6FriMmcs.MultiProof) sys p claims = Stark.firstMessage sys p claims := rfl
      rw [hfmCast, observeFirstMessage32_eq init sys p claims hsys hldSmall hcs hcl]
      let s1 := challenger3V6Single.observeAll init (Stark.firstMessage sys p claims)
      have hlc := lookupChallenges32_eq s1
      let lc := lookupChallenges challenger3V6Single s1
      have hlc' : lookupChallenges32 s1 = (ofE lc.1, ofE lc.2.1, lc.2.2) := hlc
      rw [hlc']
      dsimp only
      have h0G : GoldilocksExt3.zero = (0 : GoldilocksExt3) := rfl
      rw [Array.size_map, h0G,
        claimsAccumulatorLoop32_eq lc.1 lc.2.1 claims claims.size 0 true 0 (Nat.zero_add _),
        List.drop_zero]
      let acc := claimsAccumulator lc.1 lc.2.1 claims
      have haccEq :
          ((claims.toList.map fun cl => (cl, (1 : Goldilocks))).foldl
            (fun (a : Bool × GoldilocksExt3) (m : Array Goldilocks × Goldilocks) =>
              let denominator := lc.1 + fingerprint lc.2.1 m.1
              (a.1 && !(denominator == 0), a.2 + denominator⁻¹ * ExtensionOps.embed m.2))
            (true, 0)) = acc := rfl
      rw [haccEq]
      change (if (!acc.1) = true then false else _) =
        (acc.1 && checkAfterChallengesTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Single
          sys p lc.2.2 lc.1 lc.2.1 acc.2)
      cases hacc1 : acc.1 with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        unfold checkAfterChallengesTensorMultiArity
        have hmc := mainChallenges32_eq lc.2.2 p
        let ch := mainChallenges challenger3V6Single lc.2.2 p
        have hmc' : mainChallenges32 lc.2.2 (ofProof p) =
            { alpha := ofE ch.alpha, zeta := ofE ch.zeta, state := ch.state } := hmc
        rw [hmc']
        dsimp only
        have hmcCast : mainChallenges (InputProof := v6InputMmcs.MultiProof)
            (CommitProof := v6FriMmcs.MultiProof) challenger3V6Single lc.2.2 p = ch := rfl
        rw [hmcCast]
        have hfriE : (ofSystem sys).fri = sys.fri := rfl
        have hopE : (ofProof p).openingProof = ofFriProof p.openingProof := rfl
        have hactE : (ofProof p).active = p.active := rfl
        have hbo := openingClaims_bounds sys p ch.zeta hsys hsh
        have hocCast : openingClaims (InputProof := v6InputMmcs.MultiProof)
            (CommitProof := v6FriMmcs.MultiProof) sys p ch.zeta = openingClaims sys p ch.zeta := rfl
        have hzCast : zetaOk (InputProof := v6InputMmcs.MultiProof)
            (CommitProof := v6FriMmcs.MultiProof) p ch.zeta = zetaOk p ch.zeta := rfl
        have hcCast : constraintsOk (InputProof := v6InputMmcs.MultiProof)
            (CommitProof := v6FriMmcs.MultiProof) sys p lc.1 lc.2.1 acc.2 ch.alpha ch.zeta =
            constraintsOk sys p lc.1 lc.2.1 acc.2 ch.alpha ch.zeta := rfl
        have hvc : verifyClaimsFromTensorMultiArity32 ch.state sys.fri
            ((openingClaims sys p ch.zeta).map ofCommitmentOpening) (ofFriProof p.openingProof) =
            verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Single ch.state sys.fri
              (openingClaims sys p ch.zeta) p.openingProof :=
          verifyClaimsFromTensorMultiArity32_eq ch.state sys.fri _ p.openingProof hbo.1 hbo.2 hsys.2.2.1
        rw [hfriE, hopE, hactE, hocCast, hzCast, hcCast,
          openingClaims32_eq sys p ch.zeta hsys, zetaOk32_eq, claimShape32_eq,
          tensorCapOk32_eq sys.fri _ hbo.1 hbo.2, hvc,
          activeIndices32_eq,
          constraintsOkLoop32_eq sys p lc.1 lc.2.1 acc.2 ch.alpha ch.zeta hsys _ 0 hkZip]
        rfl

/-! #### Key Wire Bounds & Top-Level `verifyEp1BalancedCompiled_eq` -/

private theorem uLEAux_lt :
    ∀ (n : Nat) (l : List UInt8) (v : Nat) (rest : List UInt8),
      Wire.uLEAux n l = some (v, rest) → v < 256 ^ n
  | 0, l, v, rest, h => by
    unfold Wire.uLEAux at h; injection h with h'; injection h' with hv _; subst hv; decide
  | n + 1, [], _, _, h => by unfold Wire.uLEAux at h; cases h
  | n + 1, b :: l, v, rest, h => by
    unfold Wire.uLEAux at h
    cases hr : Wire.uLEAux n l with
    | none => rw [hr] at h; cases h
    | some vr =>
      rcases vr with ⟨v0, r0⟩; rw [hr] at h; injection h with h'; injection h' with hv _
      have ih := uLEAux_lt n l v0 r0 hr
      have hb : b.toNat < 256 := b.toNat_lt
      rw [← hv, Nat.pow_succ]; omega

private theorem manyAux_size {α : Type} {d : Decoder α} :
    ∀ (n : Nat) (acc : Array α) (l : List UInt8) (arr : Array α) (rest : List UInt8),
      manyAux d n acc l = some (arr, rest) → arr.size = acc.size + n
  | 0, acc, _, arr, _, h => by
    unfold manyAux at h; injection h with h'; injection h' with ha _; subst ha; simp
  | n + 1, acc, l, arr, rest, h => by
    unfold manyAux at h
    cases hd : d l with
    | none => rw [hd] at h; cases h
    | some xr =>
      rcases xr with ⟨x, r1⟩; rw [hd] at h
      have ih := manyAux_size n (acc.push x) r1 arr rest h
      rw [Array.size_push] at ih; omega

private theorem keyCircuit_bounds (l : List UInt8) (c : KeyCircuit) (rest : List UInt8)
    (h : Wire.keyCircuit l = some (c, rest)) :
    CircuitSmall c.toCircuit := by
  unfold Wire.keyCircuit at h
  simp only [bind, Decoder.bind, pure, Decoder.pure] at h
  cases h1 : Wire.u16 l with | none => rw [h1] at h; cases h | some p1 =>
  rcases p1 with ⟨mw, r1⟩; rw [h1] at h; dsimp only at h
  cases h2 : Wire.u16 r1 with | none => rw [h2] at h; cases h | some p2 =>
  rcases p2 with ⟨pw, r2⟩; rw [h2] at h; dsimp only at h
  cases h3 : Wire.u32 r2 with | none => rw [h3] at h; cases h | some p3 =>
  rcases p3 with ⟨ph, r3⟩; rw [h3] at h; dsimp only at h
  cases h4 : Wire.u16 r3 with | none => rw [h4] at h; cases h | some p4 =>
  rcases p4 with ⟨md, r4⟩; rw [h4] at h; dsimp only at h
  cases h5 : Wire.u8 r4 with | none => rw [h5] at h; cases h | some p5 =>
  rcases p5 with ⟨lgs, r5⟩; rw [h5] at h; dsimp only at h
  cases h6 : Wire.u16 r5 with | none => rw [h6] at h; cases h | some p6 =>
  rcases p6 with ⟨nc, r6⟩; rw [h6] at h; dsimp only at h
  cases h7 : Wire.u16 r6 with | none => rw [h7] at h; cases h | some p7 =>
  rcases p7 with ⟨lpl, r7⟩; rw [h7] at h; dsimp only at h
  cases h8 : many Wire.node nc r7 with | none => rw [h8] at h; cases h | some p8 =>
  rcases p8 with ⟨nds, r8⟩; rw [h8] at h; dsimp only at h
  cases h9 : Wire.u16 r8 with | none => rw [h9] at h; cases h | some p9 =>
  rcases p9 with ⟨zc, r9⟩; rw [h9] at h; dsimp only at h
  cases h10 : many Wire.u16 zc r9 with | none => rw [h10] at h; cases h | some p10 =>
  rcases p10 with ⟨zs, r10⟩; rw [h10] at h; dsimp only at h
  cases h11 : Wire.u16 r10 with | none => rw [h11] at h; cases h | some p11 =>
  rcases p11 with ⟨lc, r11⟩; rw [h11] at h; dsimp only at h
  cases h12 : many Wire.lookup lc r11 with | none => rw [h12] at h; cases h | some p12 =>
  rcases p12 with ⟨lks, r12⟩; rw [h12] at h; dsimp only at h
  injection h with h'; injection h' with hc _; subst hc
  have hmw : mw < 2 ^ 16 := uLEAux_lt 2 _ _ _ h1
  have hpw : pw < 2 ^ 16 := uLEAux_lt 2 _ _ _ h2
  have hph : ph < 2 ^ 32 := uLEAux_lt 4 _ _ _ h3
  have hmd : md < 2 ^ 16 := uLEAux_lt 2 _ _ _ h4
  have hlgs : lgs < 2 ^ 8 := uLEAux_lt 1 _ _ _ h5
  have hzc : zc < 2 ^ 16 := uLEAux_lt 2 _ _ _ h9
  have hlc : lc < 2 ^ 16 := uLEAux_lt 2 _ _ _ h11
  have hzs : zs.size = zc := by have := manyAux_size zc #[] r9 zs r10 h10; simpa using this
  have hlks : lks.size = lc := by have := manyAux_size lc #[] r11 lks r12 h12; simpa using this
  let kc : KeyCircuit := ⟨mw, pw, ph, md, lgs, lpl, ⟨nds, zs, lks⟩⟩
  have hgrp : kc.lookupGroups ≤ lc + 1 := by
    unfold kc KeyCircuit.lookupGroups
    dsimp only
    rw [hlks]
    have hdiv : (lc + max lgs 1 - 1) / max lgs 1 ≤ lc + 1 := by
      have hk1 : 1 ≤ max lgs 1 := Nat.le_max_right _ _
      have hmul : lc + max lgs 1 - 1 ≤ max lgs 1 * (lc + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have hlc' : lc ≤ max lgs 1 * lc := Nat.le_mul_of_pos_left lc (by omega)
        omega
      exact Nat.div_le_of_le_mul hmul
    omega
  refine ⟨hmw, hpw, hph, hmd, hlgs, ?_, ?_⟩
  · change kc.lookupGroups * 3 < 2 ^ 32; omega
  · change zs.size + kc.lookupGroups * 3 < 2 ^ 32; rw [hzs]; omega

private theorem key_toSystem_spec {k : Key} {sys : System Goldilocks Digest}
    (h : k.toSystem = some sys) :
    k.params.stage1Pinning = false ∧
    k.params.capHeight = 0 ∧
    sys.circuits = k.circuits.map KeyCircuit.toCircuit ∧
    sys.fri = k.params.toFriParams ∧
    sys.maxLogDegree = unpinnedMaxLogLdeHeight - k.params.logBlowup := by
  unfold Key.toSystem Key.buildSystem at h
  by_cases hsp : k.params.stage1Pinning = true
  · simp [hsp] at h
  · have hspF : k.params.stage1Pinning = false := Bool.eq_false_iff.mpr hsp
    simp only [hspF, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hch : (k.params.capHeight != 0) = true
    · simp [hch] at h
    · have hchF : (k.params.capHeight != 0) = false := Bool.eq_false_iff.mpr hch
      simp only [hchF, Bool.false_eq_true, ↓reduceIte] at h
      have hcap0 : k.params.capHeight = 0 := by
        cases hc0 : k.params.capHeight with
        | zero => rfl
        | succ _ => rw [hc0] at hchF; cases hchF
      cases hpc : k.preprocessedCommit with
      | none =>
        simp only [hpc, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨hspF, hcap0, rfl, rfl, rfl⟩
      | some cap =>
        simp only [hpc] at h
        cases htl : cap.toList with
        | nil => simp [htl] at h
        | cons d rest =>
          cases rest with
          | nil =>
            simp only [htl, Option.map_some, Option.some.injEq] at h
            subst h
            exact ⟨hspF, hcap0, rfl, rfl, rfl⟩
          | cons _ _ => simp [htl] at h

private theorem key_run_systemSmall (bs : ByteArray) (k : Key) (sys : System Goldilocks Digest)
    (hk : Decoder.run Wire.key bs = some k)
    (hpar : k.params = balancedKeyParams)
    (hsys : k.toSystem = some sys) :
    SystemSmall sys := by
  have hkb : k.circuits.size < 2 ^ 16 ∧ ∀ c ∈ k.circuits.toList, CircuitSmall c.toCircuit := by
    unfold Decoder.run Decoder.runList Wire.key at hk
    simp only [bind, Decoder.bind, Decoder.ensure, pure, Decoder.pure] at hk
    cases h1 : Wire.u16 bs.data.toList with | none => rw [h1] at hk; cases hk | some p1 =>
    rcases p1 with ⟨v1, r1⟩; rw [h1] at hk; dsimp only at hk
    by_cases e1 : (v1 == keyVersion) = true
    · simp only [e1, ↓reduceIte] at hk
      cases h2 : Wire.u16 r1 with | none => rw [h2] at hk; cases hk | some p2 =>
      rcases p2 with ⟨v2, r2⟩; rw [h2] at hk; dsimp only at hk
      by_cases e2 : (v2 == 3) = true
      · simp only [e2, ↓reduceIte] at hk
        cases h3 : Wire.u16 r2 with | none => rw [h3] at hk; cases hk | some p3 =>
        rcases p3 with ⟨v3, r3⟩; rw [h3] at hk; dsimp only at hk
        by_cases e3 : (v3 == 1) = true
        · simp only [e3, ↓reduceIte] at hk
          cases h4 : Wire.digest r3 with | none => rw [h4] at hk; cases hk | some p4 =>
          rcases p4 with ⟨_, r4⟩; rw [h4] at hk; dsimp only at hk
          cases h5 : Wire.keyParams r4 with | none => rw [h5] at hk; cases hk | some p5 =>
          rcases p5 with ⟨_, r5⟩; rw [h5] at hk; dsimp only at hk
          cases h6 : Wire.u16 r5 with | none => rw [h6] at hk; cases hk | some p6 =>
          rcases p6 with ⟨n, r6⟩; rw [h6] at hk; dsimp only at hk
          cases h7 : many Wire.keyCircuit n r6 with | none => rw [h7] at hk; cases hk | some p7 =>
          rcases p7 with ⟨cs, r7⟩; rw [h7] at hk; dsimp only at hk
          cases h8 : Wire.keyCommit r7 with | none => rw [h8] at hk; cases hk | some p8 =>
          rcases p8 with ⟨_, r8⟩; rw [h8] at hk; dsimp only at hk
          cases h9 : many Wire.prepIndex n r8 with | none => rw [h9] at hk; cases hk | some p9 =>
          rcases p9 with ⟨_, r9⟩; rw [h9] at hk; dsimp only at hk
          cases hr9 : r9 with
          | cons _ _ => rw [hr9] at hk; cases hk
          | nil =>
            rw [hr9] at hk; simp at hk; subst hk
            have hn : n < 2 ^ 16 := uLEAux_lt 2 _ _ _ h6
            have hsz : cs.size = n := by have := manyAux_size n #[] r6 cs r7 h7; simpa using this
            refine ⟨by dsimp only; omega,
              manyAux_prop (fun l c r hc => keyCircuit_bounds l c r hc) n #[] r6 cs r7 (by simp) h7⟩
        · simp [e3] at hk
      · simp [e2] at hk
    · simp [e1] at hk
  have ⟨_, _, hcircs, hfri, hmld⟩ := key_toSystem_spec hsys
  rw [hpar] at hfri hmld
  refine ⟨by rw [hcircs, Array.size_map]; exact hkb.1,
    by rw [hmld]; decide,
    by rw [hfri]; decide, ?_⟩
  intro c hc
  rw [hcircs, Array.toList_map, List.mem_map] at hc
  rcases hc with ⟨kc, hkc, rfl⟩
  exact hkb.2 kc hkc

private theorem keyParamsBeq_eq_true_iff (a b : KeyParams) :
    keyParamsBeq a b = true ↔ a = b := by
  cases a; cases b
  unfold keyParamsBeq
  simp only [Bool.and_eq_true, beq_iff_eq, KeyParams.mk.injEq]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩

private theorem allClaimsLenLe_eq (claims : Array (Array Goldilocks)) (maxLen : Nat) :
    allClaimsLenLe (claims.map (Array.map ofG)) maxLen 0 claims.size =
      claims.all (fun c => decide (c.size ≤ maxLen)) :=
  allArrayLoop_eq claims (fun c => decide (c.size ≤ maxLen))
    (allClaimsLenLe (claims.map (Array.map ofG)) maxLen)
    (fun _ => rfl) (fun i rem hi => by
      conv => lhs; unfold allClaimsLenLe
      simp only [Array.size_map, hi, ↓reduceDIte, Array.getElem_map]
      by_cases hle : claims[i].size ≤ maxLen
      · simp [hle]
      · simp [hle])

private theorem allZeroF32Loop_eq (xs : Array Goldilocks) :
    allZeroF32Loop (xs.map ofG) 0 xs.size = xs.all (· == 0) :=
  allArrayLoop_eq xs (· == 0) (allZeroF32Loop (xs.map ofG))
    (fun _ => rfl) (fun i rem hi => by
      have hiM : i < (xs.map ofG).size := by simpa using hi
      conv => lhs; unfold allZeroF32Loop
      simp only [hiM, ↓reduceDIte, Array.getElem_map, ← ofG_zero, F32.beq_ofG]
      cases (xs[i] == 0) <;> rfl)

private theorem verifyCompactBalanced32_eq (vkBytes claimsBytes compactBytes : ByteArray) :
    verifyCompactBalanced32 vkBytes claimsBytes compactBytes =
      Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced" vkBytes claimsBytes compactBytes := by
  unfold verifyCompactBalanced32 Ix.Cert.MultiStark.OuterCompact.outerAccepts
    Ix.Cert.MultiStark.OuterCompact.outerProfile Profile.verifyCompactSingleBytes decodeKey
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have ⟨hkey, hkeySmall⟩ := readKeyRaw32_eq vkBytes
  rw [hkey]
  cases hk : Decoder.run Wire.key vkBytes with
  | none => rfl
  | some k =>
    dsimp only [Option.map_some]
    have hkp : (ofKey k).params = k.params := rfl
    rw [hkp]
    cases hparB : keyParamsBeq k.params balancedKeyParams with
    | true =>
      have hpar : k.params = balancedKeyParams := (keyParamsBeq_eq_true_iff _ _).mp hparB
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsmall := hkeySmall k hk
      rw [keyCheck32_eq k hsmall]
      cases hkc : k.check with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [keyToSystem32_eq k]
        cases hs : k.toSystem with
        | none => rfl
        | some sys =>
          dsimp only [Option.map_some]
          have ⟨_, _, _, hfri, _⟩ := key_toSystem_spec hs
          rw [hpar] at hfri
          have hfriEq : sys.fri = FriParams.compact400KBBalanced := hfri
          simp only [hfriEq, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [decodeClaims32_eq, decodeCompactV6_32_eq k hsmall]
          cases hcl : Wire.decodeClaims claimsBytes with
          | none => rfl
          | some claims =>
            cases hp : Wire.decodeCompactV6 k.compactShape compactBytes with
            | none => rfl
            | some p =>
              dsimp only [Option.map_some]
              have hcpw : (ofProof p).openingProof.commitPowWitnesses =
                  p.openingProof.commitPowWitnesses.map ofG := rfl
              rw [hcpw]
              simp only [Array.size_map, allClaimsLenLe_eq, allZeroF32Loop_eq]
              unfold Profile.singleCheck Profile.preambleChecks Profile.powWitnessesCanonical
                Profile.verifySingle Profile.multiArity Profile.statementAdmitted
                Admissible.batchCoveredOk Admissible.preambleCoveredOk Wire.oneShardBatch
                Ix.Cert.MultiStark.OuterCompact.outerBounds FriParams.compact400KBBalanced
              simp only [← Array.all_toList, List.all_cons, List.all_nil, Bool.and_true,
                Bool.true_and, Bool.not_false, Bool.true_or, Bool.false_or, bne_self_eq_false]
              have hq28 : (28 != 0) = true := rfl
              have hma : decide (1 < 3) = true := rfl
              have h11 : decide (0 + 1 ≤ 1) = true := rfl
              have h00 : decide (0 ≤ 0) = true := rfl
              simp only [List.size_toArray, List.length_cons, List.length_nil, hq28, hma, h11, h00,
                Bool.true_or, Bool.and_true, Bool.true_and, ↓reduceIte]
              cases hcs1 : decide (claims.size ≤ 1) with
              | false => simp
              | true =>
                cases hcl64 : claims.toList.all (fun c => decide (c.size ≤ 64)) with
                | false => simp
                | true =>
                  simp only [Bool.true_and]
                  cases hcp : p.openingProof.commitPowWitnesses.toList.all (· == 0) with
                  | false => simp
                  | true =>
                    simp only [Bool.true_and]
                    have hsysSmall := key_run_systemSmall vkBytes k sys hk hpar hs
                    have hcsLt : claims.size < 2 ^ 64 := by
                      have := of_decide_eq_true hcs1; omega
                    have hclLt : ∀ cl ∈ claims.toList, cl.size < 2 ^ 64 := by
                      intro cl hmem
                      rw [List.all_eq_true] at hcl64
                      have := of_decide_eq_true (hcl64 cl hmem); omega
                    rw [v6SingleInit32_eq]
                    exact verifyTensorMultiArity32_eq (v6SingleInit k) sys claims p hsysSmall hcsLt hclLt
    | false =>
      have hpar : k.params ≠ balancedKeyParams := fun heq => by
        have := (keyParamsBeq_eq_true_iff _ _).mpr heq; rw [hparB] at this; cases this
      simp only [Bool.not_false, ↓reduceIte]
      cases k.check with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        cases hs : k.toSystem with
        | none => rfl
        | some sys =>
          have hne : sys.fri ≠ FriParams.compact400KBBalanced := by
            intro heq
            apply hpar
            have ⟨hspF, hcap0, _, hfri, _⟩ := key_toSystem_spec hs
            rw [hfri] at heq
            cases hkp' : k.params with
            | mk lb ch lfp mla nq cpb qpb sp =>
              rw [hkp'] at hspF hcap0 heq
              dsimp only at hspF hcap0
              unfold KeyParams.toFriParams FriParams.compact400KBBalanced at heq
              injection heq with h1 h2 h3 h4 h5 h6
              subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
              subst hspF; subst hcap0; rfl
          dsimp only
          split
          · rfl
          · contradiction

end Proofs

/-- **Exact semantic equality theorem (Path 1A)**: `verifyEp1BalancedCompiled` accepts a framed
`(vkBytes, claimsBytes, compactBytes)` input if and only if the reference Lean specification
`verifyEp1BalancedSpec` (which delegates to `Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced"`)
accepts the exact same input. -/
theorem verifyEp1BalancedCompiled_eq :
    ∀ bs : ByteArray, verifyEp1BalancedCompiled bs = verifyEp1BalancedSpec bs := by
  intro bs
  unfold verifyEp1BalancedCompiled verifyEp1BalancedSpec
  cases decodeEp1Frame bs with
  | none => rfl
  | some triple =>
    rcases triple with ⟨vkBytes, claimsBytes, compactBytes⟩
    exact verifyCompactBalanced32_eq vkBytes claimsBytes compactBytes

/--
info: 'Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms verifyEp1BalancedCompiled_eq

end Ix.Cert.MultiStark.OuterCompiled
