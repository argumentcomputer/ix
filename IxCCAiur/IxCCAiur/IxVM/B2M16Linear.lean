import Ix.Address.Pure
import Ix.Address.Admission
import IxCCAiur.IxVM.Wire

/-! # O(n) Linear-Time `128 B`/Tick Certified `B2M16` Intrinsic (`IxCCAiur.IxVM.B2M16Linear`)

Pure, total, Mathlib-free, `WellFounded.fix`-free, `brecOn`-free, single-pass `O(n)`
linear-time `B2M16` (`BLAKE2b-512` 16 KiB Merkle tree, `64 B` digest, `128 B`/tick)
implementation over both `Wire.ByteList` and `ByteArray`, mirroring
`IxCCAiur.IxVM.Blake3Linear` onto the `Ix 0.6/1.0` universal content hash (`Cryptix.B2M16`).

### Architecture of `B2M16Linear`
1. **Unrolled Pure-`Nat` RFC 7693 `BLAKE2b-512` Compression (`compress64Nat`):**
   12 unrolled rounds over flat 16-word `Block128` (`Nat` words `< 2^64`) and 8-word
   `Digest64Words` using direct `Nat` bitwise/modular primitives (`Nat.add`, `Nat.mod`,
   `Nat.xor`, `Nat.lor`, `Nat.shiftRight`, `Nat.shiftLeft` — all 0-tick `IxCC.Lam.Prim`
   ops). Zero `Vector`, zero `Array`, zero `Fin`, zero recursion (`Fir` call depth = `3`).
2. **Domain-Separated `IxB2mLeaf` / `IxB2mNode` & `MerkleV1` Initializers:**
   Exact pure-`Nat` parameter-block initializers (`leafInit64Nat`, `nodeInit64Nat`,
   `mrkLeafInit64Nat`, `mrkNodeInit64Nat`) proven bit-for-bit equal to
   `Cryptix.CertiBlake2b.initState512` and pairwise domain-disjoint.
3. **Unrolled Single-Pass `128 B` Block Extraction (`takeWord8` / `takeQuad32` / `takeBlock128`):**
   Consumes up to `128` bytes directly into one zero-padded `Block128` in 4 straight-line
   32-byte `takeQuad32` steps (`Fir` call depth = `3`). Zero `List.length`, zero `List.take`,
   zero `List.drop`.
4. **Capped-Height-64 Incremental `B2M16` CV Merge Stack (`mergeLoop64`, `finalizeStack64`):**
   Maintains the exact `leftSplit` binary-tree CV stack matching `Cryptix.B2M16.hashSubtree`
   unconditionally for **every** input length in `ℕ` (including `> 2^64` chunks via the
   height-64 merge cap). Strictly `O(n)` total compressions (`≤ 2 * ⌈n / 128⌉ + 2`).
5. **Two-Tier Structural Loop (`hashChunkFast` + `hashByteLoop64`):**
   - `hashChunkFast` recurses structurally on `fuel : Nat` (`linearChunkFuel = 2^56 - 1 < 2^56`),
     streaming `128 B` per inner block step (`readChunkBlocks 128`, `compressLeafBlocksLoop`)
     and `16,384 B` per outer chunk step.
   - If `fuel` ever reaches `0` (only possible for inputs `> 16,384 * (2^56 - 1)` bytes),
     `hashChunkFast` hands off to the 1-cons structurally recursive `hashByteLoop64`
     (`ByteList.rec`), guaranteeing **100% unconditional extensional equality** to
     `Cryptix.B2M16.root` and `Address.b2m16Pure` for ALL inputs of ANY length.

### Exact `IxCC.Fir.run` Tick Analysis (`128 B`/tick)
For EVERY `d' < 2^56` and EVERY `bs : ByteList` with `byteListLen bs ≤ 128 * (d' + 1)`:
- `b2m16LinearByteListWordsFirDepth bs ≤ (0 + 1) * (d' + 1) + 140` (`bindSlope = 0, bindSlack = 140`)
- `b2m16LinearByteListFirDepth bs      ≤ (0 + 1) * (d' + 1) + 141` (`bindSlope = 0, bindSlack = 141`)
Both strictly discharge `(bindSlope = 63, bindSlack = 256)` at `128 B`/tick!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.B2M16Linear

open Cryptix.CertiBlake2b
open Cryptix.B2M16
open IxCCAiur.IxVM.Wire (ByteList prependWordLE byteListToUInt8List byteListOfUInt8List
  byteArrayOfByteList byteListOfByteArray byteListLen byteListAppend byteListRevAppend
  byteListReverse)

/-! ## Section 1: Flat Pure-`Nat` `Digest64Words`, `Block128`, & Unrolled `compress64Nat` -/

/-- Modulus `2^32` for 32-bit word arithmetic. -/
abbrev mod32 : Nat := 4294967296

/-- Modulus `2^64` for 64-bit `BLAKE2b-512` word arithmetic. -/
abbrev mod64 : Nat := 18446744073709551616

/-- 8 little-endian 64-bit `Nat` words (`< 2^64`) representing a 64-byte `BLAKE2b-512` / `B2M16` digest. -/
structure Digest64Words where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact structural equality on `Digest64Words` (direct `Nat.beq`, zero `BEq` closures). -/
def digest64WordsEq (a b : Digest64Words) : Bool :=
  Nat.beq a.w0 b.w0 && Nat.beq a.w1 b.w1 && Nat.beq a.w2 b.w2 && Nat.beq a.w3 b.w3 &&
  Nat.beq a.w4 b.w4 && Nat.beq a.w5 b.w5 && Nat.beq a.w6 b.w6 && Nat.beq a.w7 b.w7

/-- All-zero 64-byte digest in flat 8-word representation. -/
def zeroDigest64Words : Digest64Words :=
  { w0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }

/-- Flat 16-word `128 B` message block / compression state (`Nat` words `< 2^64`). -/
structure Block128 where
  m0  : Nat
  m1  : Nat
  m2  : Nat
  m3  : Nat
  m4  : Nat
  m5  : Nat
  m6  : Nat
  m7  : Nat
  m8  : Nat
  m9  : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m13 : Nat
  m14 : Nat
  m15 : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- All-zero 128-byte block. -/
def zeroBlock128 : Block128 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Flat 4-word output of the `BLAKE2b` quarter-round `mix64`. -/
structure Mix4 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- RFC 7693 §2.6 `BLAKE2b` initialization vector `IV[0..7]` in flat `Digest64Words`. -/
def iv64Words : Digest64Words :=
  { w0 := 0x6a09e667f3bcc908, w1 := 0xbb67ae8584caa73b,
    w2 := 0x3c6ef372fe94f82b, w3 := 0xa54ff53a5f1d36f1,
    w4 := 0x510e527fade682d1, w5 := 0x9b05688c2b3e6c1f,
    w6 := 0x1f83d9abfb41bd6b, w7 := 0x5be0cd19137e2179 }

/-- 64-bit addition modulo `2^64` using direct `Nat` primitives. -/
@[inline] def add64 (a b : Nat) : Nat :=
  Nat.mod (Nat.add a b) mod64

/-- 64-bit right rotation by `r` (`0 < r < 64`) using direct `Nat` primitives. -/
@[inline] def rotr64 (w r : Nat) : Nat :=
  Nat.lor (Nat.shiftRight w r) (Nat.mod (Nat.shiftLeft w (64 - r)) mod64)

/-- RFC 7693 §3.1 quarter-round `G` over pure `Nat` words `< 2^64` (non-recursive). -/
def mix64 (a b c d x y : Nat) : Mix4 :=
  let a := add64 (add64 a b) x
  let d := rotr64 (Nat.xor d a) 32
  let c := add64 c d
  let b := rotr64 (Nat.xor b c) 24
  let a := add64 (add64 a b) y
  let d := rotr64 (Nat.xor d a) 16
  let c := add64 c d
  let b := rotr64 (Nat.xor b c) 63
  ⟨a, b, c, d⟩

/-- RFC 7693 §2.7 message word permutation `SIGMA[r % 10]` (non-recursive). -/
def sigmaBlock128 (r : Nat) (m : Block128) : Block128 :=
  match Nat.mod r 10 with
  | 0 => m
  | 1 => ⟨m.m14, m.m10, m.m4, m.m8, m.m9, m.m15, m.m13, m.m6,
          m.m1, m.m12, m.m0, m.m2, m.m11, m.m7, m.m5, m.m3⟩
  | 2 => ⟨m.m11, m.m8, m.m12, m.m0, m.m5, m.m2, m.m15, m.m13,
          m.m10, m.m14, m.m3, m.m6, m.m7, m.m1, m.m9, m.m4⟩
  | 3 => ⟨m.m7, m.m9, m.m3, m.m1, m.m13, m.m12, m.m11, m.m14,
          m.m2, m.m6, m.m5, m.m10, m.m4, m.m0, m.m15, m.m8⟩
  | 4 => ⟨m.m9, m.m0, m.m5, m.m7, m.m2, m.m4, m.m10, m.m15,
          m.m14, m.m1, m.m11, m.m12, m.m6, m.m8, m.m3, m.m13⟩
  | 5 => ⟨m.m2, m.m12, m.m6, m.m10, m.m0, m.m11, m.m8, m.m3,
          m.m4, m.m13, m.m7, m.m5, m.m15, m.m14, m.m1, m.m9⟩
  | 6 => ⟨m.m12, m.m5, m.m1, m.m15, m.m14, m.m13, m.m4, m.m10,
          m.m0, m.m7, m.m6, m.m3, m.m9, m.m2, m.m8, m.m11⟩
  | 7 => ⟨m.m13, m.m11, m.m7, m.m14, m.m12, m.m1, m.m3, m.m9,
          m.m5, m.m0, m.m15, m.m4, m.m8, m.m6, m.m2, m.m10⟩
  | 8 => ⟨m.m6, m.m15, m.m14, m.m9, m.m11, m.m3, m.m0, m.m8,
          m.m12, m.m2, m.m13, m.m7, m.m1, m.m4, m.m10, m.m5⟩
  | _ => ⟨m.m10, m.m2, m.m8, m.m4, m.m7, m.m6, m.m1, m.m5,
          m.m15, m.m11, m.m9, m.m14, m.m3, m.m12, m.m13, m.m0⟩

/-- One column half-round of `BLAKE2b` (non-recursive). -/
def round64Col (s pm : Block128) : Block128 :=
  let c0 := mix64 s.m0 s.m4 s.m8  s.m12 pm.m0 pm.m1
  let c1 := mix64 s.m1 s.m5 s.m9  s.m13 pm.m2 pm.m3
  let c2 := mix64 s.m2 s.m6 s.m10 s.m14 pm.m4 pm.m5
  let c3 := mix64 s.m3 s.m7 s.m11 s.m15 pm.m6 pm.m7
  ⟨c0.a, c1.a, c2.a, c3.a,
   c0.b, c1.b, c2.b, c3.b,
   c0.c, c1.c, c2.c, c3.c,
   c0.d, c1.d, c2.d, c3.d⟩

/-- One diagonal half-round of `BLAKE2b` (non-recursive). -/
def round64Diag (s pm : Block128) : Block128 :=
  let d0 := mix64 s.m0 s.m5 s.m10 s.m15 pm.m8  pm.m9
  let d1 := mix64 s.m1 s.m6 s.m11 s.m12 pm.m10 pm.m11
  let d2 := mix64 s.m2 s.m7 s.m8  s.m13 pm.m12 pm.m13
  let d3 := mix64 s.m3 s.m4 s.m9  s.m14 pm.m14 pm.m15
  ⟨d0.a, d1.a, d2.a, d3.a,
   d3.b, d0.b, d1.b, d2.b,
   d2.c, d3.c, d0.c, d1.c,
   d1.d, d2.d, d3.d, d0.d⟩

/-- One full `BLAKE2b` round `r` (non-recursive). -/
def round64Nat (r : Nat) (s m : Block128) : Block128 :=
  let pm := sigmaBlock128 r m
  round64Diag (round64Col s pm) pm

/-- Initial 16-word `BLAKE2b` compression state (`tLo`, `tHi` reduced mod `2^64`). -/
def initCompress64State (h : Digest64Words) (tLo tHi : Nat) (isLast : Bool) : Block128 :=
  let f0 : Nat := if isLast then 0xffffffffffffffff else 0
  ⟨h.w0, h.w1, h.w2, h.w3, h.w4, h.w5, h.w6, h.w7,
   iv64Words.w0, iv64Words.w1, iv64Words.w2, iv64Words.w3,
   Nat.xor iv64Words.w4 (Nat.mod tLo mod64),
   Nat.xor iv64Words.w5 (Nat.mod tHi mod64),
   Nat.xor iv64Words.w6 f0,
   iv64Words.w7⟩

/-- Final XOR folding of `BLAKE2b` compression state into `Digest64Words`. -/
def finalizeCompress64 (h : Digest64Words) (v : Block128) : Digest64Words :=
  { w0 := Nat.xor (Nat.xor h.w0 v.m0) v.m8
    w1 := Nat.xor (Nat.xor h.w1 v.m1) v.m9
    w2 := Nat.xor (Nat.xor h.w2 v.m2) v.m10
    w3 := Nat.xor (Nat.xor h.w3 v.m3) v.m11
    w4 := Nat.xor (Nat.xor h.w4 v.m4) v.m12
    w5 := Nat.xor (Nat.xor h.w5 v.m5) v.m13
    w6 := Nat.xor (Nat.xor h.w6 v.m6) v.m14
    w7 := Nat.xor (Nat.xor h.w7 v.m7) v.m15 }

/-- Full 12-round unrolled RFC 7693 `BLAKE2b-512` compression function returning a
64-byte `Digest64Words` (non-recursive; `Fir` call depth = `3`). -/
def compress64Nat (h : Digest64Words) (m : Block128) (tLo tHi : Nat) (isLast : Bool) :
    Digest64Words :=
  let s0  := initCompress64State h tLo tHi isLast
  let s1  := round64Nat 0 s0 m
  let s2  := round64Nat 1 s1 m
  let s3  := round64Nat 2 s2 m
  let s4  := round64Nat 3 s3 m
  let s5  := round64Nat 4 s4 m
  let s6  := round64Nat 5 s5 m
  let s7  := round64Nat 6 s6 m
  let s8  := round64Nat 7 s7 m
  let s9  := round64Nat 8 s8 m
  let s10 := round64Nat 9 s9 m
  let s11 := round64Nat 10 s10 m
  let s12 := round64Nat 11 s11 m
  finalizeCompress64 h s12

/-! ### Section 1a: Conversions & Exact Equivalence of `compress64Nat` to `Cryptix.CertiBlake2b.compress` -/

/-- Convert `Cryptix.CertiBlake2b.Digest64` into flat `Digest64Words`. -/
def digest64WordsOfDigest (d : Digest64) : Digest64Words :=
  { w0 := d.w0.toNat, w1 := d.w1.toNat, w2 := d.w2.toNat, w3 := d.w3.toNat,
    w4 := d.w4.toNat, w5 := d.w5.toNat, w6 := d.w6.toNat, w7 := d.w7.toNat }

/-- Convert flat `Digest64Words` into `Cryptix.CertiBlake2b.Digest64` via `UInt64.ofNat`. -/
def digestOfDigest64Words (d : Digest64Words) : Digest64 :=
  ⟨UInt64.ofNat d.w0, UInt64.ofNat d.w1, UInt64.ofNat d.w2, UInt64.ofNat d.w3,
   UInt64.ofNat d.w4, UInt64.ofNat d.w5, UInt64.ofNat d.w6, UInt64.ofNat d.w7⟩

theorem digestOfDigest64Words_digest64WordsOfDigest (d : Digest64) :
    digestOfDigest64Words (digest64WordsOfDigest d) = d := by
  cases d
  simp only [digestOfDigest64Words, digest64WordsOfDigest, UInt64.ofNat_toNat]

/-- Convert `Cryptix.CertiBlake2b.Block` into flat `Block128`. -/
def block128OfBlock (b : Block) : Block128 :=
  ⟨b.m0.toNat,  b.m1.toNat,  b.m2.toNat,  b.m3.toNat,
   b.m4.toNat,  b.m5.toNat,  b.m6.toNat,  b.m7.toNat,
   b.m8.toNat,  b.m9.toNat,  b.m10.toNat, b.m11.toNat,
   b.m12.toNat, b.m13.toNat, b.m14.toNat, b.m15.toNat⟩

/-- Convert `Cryptix.CertiBlake2b.State` into flat `Block128`. -/
def state128OfState (s : State) : Block128 :=
  ⟨s.v0.toNat,  s.v1.toNat,  s.v2.toNat,  s.v3.toNat,
   s.v4.toNat,  s.v5.toNat,  s.v6.toNat,  s.v7.toNat,
   s.v8.toNat,  s.v9.toNat,  s.v10.toNat, s.v11.toNat,
   s.v12.toNat, s.v13.toNat, s.v14.toNat, s.v15.toNat⟩

theorem iv64Words_eq : iv64Words = digest64WordsOfDigest iv := rfl

/-- Prepend the 8 little-endian bytes of a 64-bit word `w` onto `rest`. -/
def prependWord64LE (w : Nat) (rest : ByteList) : ByteList :=
  prependWordLE (Nat.mod w mod32) (prependWordLE (Nat.div w mod32) rest)

/-- Prepend all 64 little-endian bytes of `d : Digest64Words` onto `rest`. -/
def prependDigest64Words (d : Digest64Words) (rest : ByteList) : ByteList :=
  prependWord64LE d.w0 <|
  prependWord64LE d.w1 <|
  prependWord64LE d.w2 <|
  prependWord64LE d.w3 <|
  prependWord64LE d.w4 <|
  prependWord64LE d.w5 <|
  prependWord64LE d.w6 <|
  prependWord64LE d.w7 rest

/-- Expand a flat 8-word 64-byte `Digest64Words` into a 64-byte `ByteList`. -/
def digest64WordsToByteList (d : Digest64Words) : ByteList :=
  prependDigest64Words d .nil

/-- Convert `Digest64Words` directly into a 64-byte `IxCK` `Address`. -/
def addressOfDigest64Words (d : Digest64Words) : Address :=
  ⟨byteArrayOfByteList (digest64WordsToByteList d)⟩

private theorem nat_beq_true {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem add64_eq (a b : UInt64) :
    add64 a.toNat b.toNat = (a + b).toNat := by
  rw [UInt64.toNat_add]; rfl

private theorem xor64_eq (a b : UInt64) :
    Nat.xor a.toNat b.toNat = (a ^^^ b).toNat :=
  (UInt64.toNat_xor a b).symm

private theorem rotr64_eq (w : UInt64) (r : Nat) (hr0 : 0 < r) (hr64 : r < 64) :
    rotr64 w.toNat r = (rotR64 w (UInt64.ofNat r)).toNat := by
  unfold rotr64 rotR64
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
  have hr_toNat : (UInt64.ofNat r).toNat = r := by
    simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hr_mod : (UInt64.ofNat r).toNat % 64 = r := by
    rw [hr_toNat]; exact Nat.mod_eq_of_lt hr64
  have hsub : (64 - UInt64.ofNat r).toNat % 64 = 64 - r := by
    have hsubEq : (UInt64.ofNat 64 - UInt64.ofNat r).toNat = 64 - r := by
      rw [UInt64.toNat_sub_of_le]
      · simp only [UInt64.toNat_ofNat']; omega
      · show (UInt64.ofNat r).toNat ≤ (UInt64.ofNat 64).toNat
        simp only [UInt64.toNat_ofNat']; omega
    change (UInt64.ofNat 64 - UInt64.ofNat r).toNat % 64 = 64 - r
    rw [hsubEq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hr_mod, hsub]
  rfl

private theorem mix64_eq (a b c d x y : UInt64) :
    let r := mix a b c d x y
    mix64 a.toNat b.toNat c.toNat d.toNat x.toNat y.toNat =
      ⟨r.1.toNat, r.2.1.toNat, r.2.2.1.toNat, r.2.2.2.toNat⟩ := by
  dsimp only [mix64, mix]
  rw [add64_eq, add64_eq, xor64_eq,
      rotr64_eq _ 32 (by omega) (by omega),
      add64_eq, xor64_eq,
      rotr64_eq _ 24 (by omega) (by omega),
      add64_eq, add64_eq, xor64_eq,
      rotr64_eq _ 16 (by omega) (by omega),
      add64_eq, xor64_eq,
      rotr64_eq _ 63 (by omega) (by omega)]
  rfl

private theorem sigmaBlock128_eq (r : Nat) (m : Block) :
    sigmaBlock128 r (block128OfBlock m) = block128OfBlock (sigmaBlock r m) := by
  unfold sigmaBlock128 sigmaBlock
  have hlt : r % 10 < 10 := Nat.mod_lt r (by decide)
  change (match r % 10 with
    | 0 => _ | 1 => _ | 2 => _ | 3 => _ | 4 => _ | 5 => _ | 6 => _ | 7 => _ | 8 => _ | _ => _) =
    block128OfBlock (match r % 10 with
    | 0 => _ | 1 => _ | 2 => _ | 3 => _ | 4 => _ | 5 => _ | 6 => _ | 7 => _ | 8 => _ | _ => _)
  rcases (by omega : r % 10 = 0 ∨ r % 10 = 1 ∨ r % 10 = 2 ∨ r % 10 = 3 ∨ r % 10 = 4 ∨
      r % 10 = 5 ∨ r % 10 = 6 ∨ r % 10 = 7 ∨ r % 10 = 8 ∨ r % 10 = 9) with
    h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

private theorem round64Col_eq (s : State) (pm : Block) :
    round64Col (state128OfState s) (block128OfBlock pm) =
      state128OfState (roundCol s pm) := by
  unfold round64Col roundCol state128OfState block128OfBlock
  dsimp only
  rw [mix64_eq, mix64_eq, mix64_eq, mix64_eq]

private theorem round64Diag_eq (s : State) (pm : Block) :
    round64Diag (state128OfState s) (block128OfBlock pm) =
      state128OfState (roundDiag s pm) := by
  unfold round64Diag roundDiag state128OfState block128OfBlock
  dsimp only
  rw [mix64_eq, mix64_eq, mix64_eq, mix64_eq]

private theorem round64Nat_eq (r : Nat) (s : State) (m : Block) :
    round64Nat r (state128OfState s) (block128OfBlock m) =
      state128OfState (round r s m) := by
  unfold round64Nat round
  dsimp only
  rw [sigmaBlock128_eq, round64Col_eq, round64Diag_eq]

private theorem initCompress64State_eq (h : Digest64) (tLo tHi : UInt64) (isLast : Bool) :
    initCompress64State (digest64WordsOfDigest h) tLo.toNat tHi.toNat isLast =
      state128OfState (initCompressState h tLo tHi isLast) := by
  unfold initCompress64State initCompressState digest64WordsOfDigest state128OfState
  have hlo : Nat.mod tLo.toNat mod64 = tLo.toNat := Nat.mod_eq_of_lt tLo.toNat_lt
  have hhi : Nat.mod tHi.toNat mod64 = tHi.toNat := Nat.mod_eq_of_lt tHi.toNat_lt
  rw [hlo, hhi]
  have hf : (if isLast then (0xffffffffffffffff : Nat) else 0) =
      (if isLast then (0xffffffffffffffff : UInt64) else 0).toNat := by
    cases isLast <;> rfl
  rw [hf]
  change (⟨h.w0.toNat, h.w1.toNat, h.w2.toNat, h.w3.toNat,
    h.w4.toNat, h.w5.toNat, h.w6.toNat, h.w7.toNat,
    iv.w0.toNat, iv.w1.toNat, iv.w2.toNat, iv.w3.toNat,
    Nat.xor iv.w4.toNat tLo.toNat, Nat.xor iv.w5.toNat tHi.toNat,
    Nat.xor iv.w6.toNat (if isLast then (0xffffffffffffffff : UInt64) else 0).toNat,
    iv.w7.toNat⟩ : Block128) = _
  rw [xor64_eq, xor64_eq, xor64_eq]

private theorem finalizeCompress64_eq (h : Digest64) (v : State) :
    finalizeCompress64 (digest64WordsOfDigest h) (state128OfState v) =
      digest64WordsOfDigest (finalizeCompress h v) := by
  unfold finalizeCompress64 finalizeCompress digest64WordsOfDigest state128OfState
  simp only [xor64_eq]

/-- **Exact compression equivalence:** `compress64Nat` matches `Cryptix.CertiBlake2b.compress`
unconditionally for all `h`, `m`, `tLo`, `tHi`, `isLast`. -/
theorem compress64Nat_eq_compress (h : Digest64) (m : Block)
    (tLo tHi : UInt64) (isLast : Bool) :
    compress64Nat (digest64WordsOfDigest h) (block128OfBlock m) tLo.toNat tHi.toNat isLast =
      digest64WordsOfDigest (compress h m tLo tHi isLast) := by
  unfold compress64Nat compress
  simp only [rounds12, roundsFrom]
  rw [initCompress64State_eq,
      round64Nat_eq, round64Nat_eq, round64Nat_eq, round64Nat_eq,
      round64Nat_eq, round64Nat_eq, round64Nat_eq, round64Nat_eq,
      round64Nat_eq, round64Nat_eq, round64Nat_eq, round64Nat_eq,
      finalizeCompress64_eq]

/-! ## Section 2: Domain-Separated `IxB2mLeaf`, `IxB2mNode`, & `MerkleV1` Initializers -/

/-- Exact pure-`Nat` initial chaining value for `IxB2mLeaf` (`personal = "ix/b2m/leaf/v1\0\0"`,
`salt = idx_u64_le || len_u32_le || is_root_u32_le`). -/
def leafInit64Nat (idx len : Nat) (isRoot : Bool) : Digest64Words :=
  { w0 := 0x6a09e667f2bdc948
    w1 := iv64Words.w1
    w2 := iv64Words.w2
    w3 := iv64Words.w3
    w4 := Nat.xor iv64Words.w4 (Nat.mod idx mod64)
    w5 := Nat.xor iv64Words.w5 (Nat.add (Nat.mod len mod32) (if isRoot then mod32 else 0))
    w6 := 0x73acb499996ec502
    w7 := 0x5be0fc6f3c18401c }

/-- Exact pure-`Nat` initial chaining value for `IxB2mNode` (`personal = "ix/b2m/node/v1\0\0"`,
`salt = is_root_u32_le || 0u96`). -/
def nodeInit64Nat (isRoot : Bool) : Digest64Words :=
  { w0 := 0x6a09e667f2bdc948
    w1 := iv64Words.w1
    w2 := iv64Words.w2
    w3 := iv64Words.w3
    w4 := if isRoot then 0x510e527fade682d0 else iv64Words.w4
    w5 := iv64Words.w5
    w6 := 0x71acb499996ec502
    w7 := 0x5be0fc6f3c1b4516 }

/-- Pack two 64-byte digests into one 128-byte parent message block. -/
def pairBlock128 (left right : Digest64Words) : Block128 :=
  ⟨left.w0, left.w1, left.w2, left.w3, left.w4, left.w5, left.w6, left.w7,
   right.w0, right.w1, right.w2, right.w3, right.w4, right.w5, right.w6, right.w7⟩

/-- Single-block (`128 B` = 1 compression) `B2M16` internal/root node hash. -/
def b2m16NodeCV (left right : Digest64Words) (isRoot : Bool) : Digest64Words :=
  compress64Nat (nodeInit64Nat isRoot) (pairBlock128 left right) 128 0 true

/-- Exact pure-`Nat` initial chaining values for `Ix 1.0` single-block `MerkleV1`
(`ix/mrk/leaf/v1\0\0` and `ix/mrk/node/v1\0\0`). -/
def mrkLeafInit64Nat : Digest64Words :=
  digest64WordsOfDigest (DomainTag.ixMrkLeaf.initState)

def mrkNodeInit64Nat : Digest64Words :=
  digest64WordsOfDigest (DomainTag.ixMrkNode.initState)

/-- Single-block `MerkleV1` leaf hash (`64 B` address → 1 compression). -/
def merkleV1LeafNat (a : Digest64Words) : Digest64Words :=
  compress64Nat mrkLeafInit64Nat (pairBlock128 a zeroDigest64Words) 64 0 true

/-- Single-block `MerkleV1` node hash (`128 B` `left || right` → 1 compression). -/
def merkleV1NodeNat (left right : Digest64Words) : Digest64Words :=
  compress64Nat mrkNodeInit64Nat (pairBlock128 left right) 128 0 true

/-! ### Section 2a: Exact Bitwise Byte-Packing & Domain-Separation Proofs -/

private theorem nat_or_shift_eq (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.shiftLeft_eq]
  by_cases hi : i < k
  · have hlow : (b * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [show ¬ k ≤ i by omega]
    have hadd : (a + b * 2 ^ k).testBit i = a.testBit i := by
      have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
        rw [hk, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have hge : 1 ≤ k - i := by omega
      have heven : 2 ∣ 2 ^ (k - i) :=
        Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 hge)
      obtain ⟨m, hm⟩ := heven
      have h1 : (a + b * 2 ^ k).testBit i = ((a + b * 2 ^ k) / 2 ^ i).testBit 0 := by
        rw [Nat.testBit_div_two_pow, Nat.zero_add]
      have h2 : a.testBit i = (a / 2 ^ i).testBit 0 := by
        rw [Nat.testBit_div_two_pow, Nat.zero_add]
      rw [h1, h2, Nat.testBit_zero, Nat.testBit_zero, hdiv, hm, ← Nat.mul_assoc,
          Nat.mul_comm b 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hlow, Bool.or_false, hadd]
  · have hlow : a.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.mul_comm b (2 ^ k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt ha, Nat.zero_add]
    have h1 : (a + b * 2 ^ k).testBit i = ((a + b * 2 ^ k) / 2 ^ k).testBit (i - k) := by
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [hlow, Bool.false_or, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul]
    simp only [show k ≤ i by omega, decide_true, Bool.true_and]
    rw [Nat.mul_comm (2 ^ k) b, h1, hdiv]

private theorem word64_toNat_eq (bytes : ByteArray) (i : Nat) :
    (word64 bytes i).toNat =
      (byteOrZero bytes i).toNat +
        256 * ((byteOrZero bytes (i + 1)).toNat +
          256 * ((byteOrZero bytes (i + 2)).toNat +
            256 * ((byteOrZero bytes (i + 3)).toNat +
              256 * ((byteOrZero bytes (i + 4)).toNat +
                256 * ((byteOrZero bytes (i + 5)).toNat +
                  256 * ((byteOrZero bytes (i + 6)).toNat +
                    256 * (byteOrZero bytes (i + 7)).toNat)))))) := by
  unfold word64
  have hb0 := (byteOrZero bytes i).toNat_lt
  have hb1 := (byteOrZero bytes (i + 1)).toNat_lt
  have hb2 := (byteOrZero bytes (i + 2)).toNat_lt
  have hb3 := (byteOrZero bytes (i + 3)).toNat_lt
  have hb4 := (byteOrZero bytes (i + 4)).toNat_lt
  have hb5 := (byteOrZero bytes (i + 5)).toNat_lt
  have hb6 := (byteOrZero bytes (i + 6)).toNat_lt
  have hb7 := (byteOrZero bytes (i + 7)).toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
    show (8 : UInt64).toNat % 64 = 8 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (24 : UInt64).toNat % 64 = 24 from rfl,
    show (32 : UInt64).toNat % 64 = 32 from rfl,
    show (40 : UInt64).toNat % 64 = 40 from rfl,
    show (48 : UInt64).toNat % 64 = 48 from rfl,
    show (56 : UInt64).toNat % 64 = 56 from rfl]
  have hs : ∀ (x sh : Nat), x < 256 → sh ≤ 56 → (x <<< sh) % 2 ^ 64 = x <<< sh := fun x sh hx hsh => by
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos sh))
      (by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hs _ 8 hb1 (by omega), hs _ 16 hb2 (by omega), hs _ 24 hb3 (by omega),
      hs _ 32 hb4 (by omega), hs _ 40 hb5 (by omega), hs _ 48 hb6 (by omega),
      hs _ 56 hb7 (by omega)]
  rw [nat_or_shift_eq _ _ 8 (by omega),
      nat_or_shift_eq _ _ 16 (by omega),
      nat_or_shift_eq _ _ 24 (by omega),
      nat_or_shift_eq _ _ 32 (by omega),
      nat_or_shift_eq _ _ 40 (by omega),
      nat_or_shift_eq _ _ 48 (by omega),
      nat_or_shift_eq _ _ 56 (by omega)]
  omega

private theorem u64_byte_shift (w : UInt64) (sh : Nat) (hsh : sh < 64) :
    ((w >>> UInt64.ofNat sh).toUInt8).toNat = (w.toNat / 2 ^ sh) % 256 := by
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have h1 : (UInt64.ofNat sh).toNat % 64 = sh := by
    simp only [UInt64.toNat_ofNat']
    have hlt64 : sh < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hsh]
  rw [h1, Nat.shiftRight_eq_div_pow]

private theorem u32_byte_shift (w : UInt32) (sh : Nat) (hsh : sh < 32) :
    ((w >>> UInt32.ofNat sh).toUInt8).toNat = (w.toNat / 2 ^ sh) % 256 := by
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
  have h1 : (UInt32.ofNat sh).toNat % 32 = sh := by
    simp only [UInt32.toNat_ofNat']
    have hlt32 : sh < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hsh]
  rw [h1, Nat.shiftRight_eq_div_pow]

private theorem byteOrZero_mk (ls : List UInt8) (i : Nat) :
    byteOrZero ⟨ls.toArray⟩ i = ls[i]?.getD 0 := by
  unfold byteOrZero
  have hsz : (⟨ls.toArray⟩ : ByteArray).size = ls.length := by
    simp [ByteArray.size]
  by_cases hi : i < ls.length
  · have hba : i < (⟨ls.toArray⟩ : ByteArray).size := by rw [hsz]; exact hi
    simp only [hba, ↓reduceDIte, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  · have hba : ¬ i < (⟨ls.toArray⟩ : ByteArray).size := by rw [hsz]; exact hi
    simp only [hba, ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]

private theorem nat_decomp8 (n : Nat) (hn : n < 2 ^ 64) :
    n % 256 + 256 * ((n / 2 ^ 8) % 256 + 256 * ((n / 2 ^ 16) % 256 +
      256 * ((n / 2 ^ 24) % 256 + 256 * ((n / 2 ^ 32) % 256 +
        256 * ((n / 2 ^ 40) % 256 + 256 * ((n / 2 ^ 48) % 256 +
          256 * ((n / 2 ^ 56) % 256))))))) = n := by
  omega

private theorem nat_decomp4 (n : Nat) (hn : n < 2 ^ 32) :
    n % 256 + 256 * ((n / 2 ^ 8) % 256 + 256 * ((n / 2 ^ 16) % 256 +
      256 * ((n / 2 ^ 24) % 256))) = n := by
  omega

private theorem leafSalt_eq_array (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    leafSalt idx len isRoot =
      ⟨#[idx.toUInt8, (idx >>> 8).toUInt8, (idx >>> 16).toUInt8, (idx >>> 24).toUInt8,
         (idx >>> 32).toUInt8, (idx >>> 40).toUInt8, (idx >>> 48).toUInt8, (idx >>> 56).toUInt8,
         len.toUInt8, (len >>> 8).toUInt8, (len >>> 16).toUInt8, (len >>> 24).toUInt8,
         (if isRoot then (1 : UInt8) else 0), 0, 0, 0]⟩ := by
  have he : ByteArray.emptyWithCapacity 16 = ⟨#[]⟩ := by decide
  cases isRoot <;> simp [leafSalt, pushWord64, pushWord32, he, ByteArray.push]

/-- Exact equivalence of `leafInit64Nat` to `Cryptix.CertiBlake2b.initState512 (leafSalt ...) ixB2mLeaf`. -/
theorem leafInit64Nat_eq (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    leafInit64Nat idx.toNat len.toNat isRoot =
      digest64WordsOfDigest (initState512 (leafSalt idx len isRoot) DomainTag.ixB2mLeaf.personal) := by
  have hSalt0 : (word64 (leafSalt idx len isRoot) 0).toNat = idx.toNat := by
    rw [word64_toNat_eq, leafSalt_eq_array]
    simp only [byteOrZero_mk, Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    change idx.toUInt8.toNat + 256 * ((idx >>> UInt64.ofNat 8).toUInt8.toNat +
      256 * ((idx >>> UInt64.ofNat 16).toUInt8.toNat + 256 * ((idx >>> UInt64.ofNat 24).toUInt8.toNat +
      256 * ((idx >>> UInt64.ofNat 32).toUInt8.toNat + 256 * ((idx >>> UInt64.ofNat 40).toUInt8.toNat +
      256 * ((idx >>> UInt64.ofNat 48).toUInt8.toNat + 256 * (idx >>> UInt64.ofNat 56).toUInt8.toNat)))))) = idx.toNat
    rw [UInt64.toNat_toUInt8, u64_byte_shift idx 8 (by omega), u64_byte_shift idx 16 (by omega),
        u64_byte_shift idx 24 (by omega), u64_byte_shift idx 32 (by omega),
        u64_byte_shift idx 40 (by omega), u64_byte_shift idx 48 (by omega),
        u64_byte_shift idx 56 (by omega)]
    exact nat_decomp8 idx.toNat idx.toNat_lt
  have hSalt8 : (word64 (leafSalt idx len isRoot) 8).toNat =
      Nat.add (Nat.mod len.toNat mod32) (if isRoot then mod32 else 0) := by
    rw [word64_toNat_eq, leafSalt_eq_array]
    simp only [byteOrZero_mk, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    change len.toUInt8.toNat + 256 * ((len >>> UInt32.ofNat 8).toUInt8.toNat +
      256 * ((len >>> UInt32.ofNat 16).toUInt8.toNat + 256 * ((len >>> UInt32.ofNat 24).toUInt8.toNat +
      256 * ((if isRoot then (1 : UInt8) else 0).toNat + 256 * (0 + 256 * (0 + 256 * 0)))))) =
      (len.toNat % mod32) + (if isRoot then mod32 else 0)
    rw [UInt32.toNat_toUInt8, u32_byte_shift len 8 (by omega), u32_byte_shift len 16 (by omega),
        u32_byte_shift len 24 (by omega), Nat.mod_eq_of_lt len.toNat_lt]
    have h4 := nat_decomp4 len.toNat len.toNat_lt
    unfold mod32
    cases isRoot
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : UInt8).toNat = 0 from rfl]; omega
    · simp only [↓reduceIte, show (1 : UInt8).toNat = 1 from rfl]; omega
  have hw0 : (iv.w0 ^^^ ((0x01010000 : UInt64) ||| ((0 : UInt8).toUInt64 <<< 8) ||| (64 : UInt8).toUInt64)).toNat =
      0x6a09e667f2bdc948 := by decide
  have hw6 : (iv.w6 ^^^ word64 DomainTag.ixB2mLeaf.personal 0).toNat = 0x73acb499996ec502 := by decide
  have hw7 : (iv.w7 ^^^ word64 DomainTag.ixB2mLeaf.personal 8).toNat = 0x5be0fc6f3c18401c := by decide
  unfold leafInit64Nat digest64WordsOfDigest initState512 initState
  dsimp only
  rw [hw0, hw6, hw7]
  have h4 : Nat.xor iv64Words.w4 (Nat.mod idx.toNat mod64) =
      (iv.w4 ^^^ word64 (leafSalt idx len isRoot) 0).toNat := by
    have hmod : Nat.mod idx.toNat mod64 = idx.toNat := Nat.mod_eq_of_lt idx.toNat_lt
    rw [hmod, ← hSalt0, ← xor64_eq]; rfl
  have h5 : Nat.xor iv64Words.w5 (Nat.add (Nat.mod len.toNat mod32) (if isRoot then mod32 else 0)) =
      (iv.w5 ^^^ word64 (leafSalt idx len isRoot) 8).toNat := by
    rw [← hSalt8, ← xor64_eq]; rfl
  rw [h4, h5]
  rfl

/-- Exact equivalence of `nodeInit64Nat` to `Cryptix.CertiBlake2b.initState512 (nodeSalt ...) ixB2mNode`. -/
theorem nodeInit64Nat_eq (isRoot : Bool) :
    nodeInit64Nat isRoot =
      digest64WordsOfDigest (initState512 (nodeSalt isRoot) DomainTag.ixB2mNode.personal) := by
  cases isRoot <;> decide

/-- Exact equivalence of `pairBlock128` to `Cryptix.CertiBlake2b.pair64Block`. -/
theorem pairBlock128_eq (left right : Digest64) :
    pairBlock128 (digest64WordsOfDigest left) (digest64WordsOfDigest right) =
      block128OfBlock (pair64Block left right) := rfl

/-- Exact equivalence of `b2m16NodeCV` to `Cryptix.B2M16.hashNode`. -/
theorem b2m16NodeCV_eq (left right : Digest64) (isRoot : Bool) :
    b2m16NodeCV (digest64WordsOfDigest left) (digest64WordsOfDigest right) isRoot =
      digest64WordsOfDigest (hashNode left right isRoot) := by
  unfold b2m16NodeCV hashNode hashPair64WithSaltPersonal hashPair64WithInit
  rw [nodeInit64Nat_eq, pairBlock128_eq]
  exact compress64Nat_eq_compress _ _ 128 0 true

/-- Exact equivalence of `merkleV1NodeNat` to `Cryptix.CertiBlake2b.hashPair64WithInit ixMrkNode`. -/
theorem merkleV1NodeNat_eq (left right : Digest64) :
    merkleV1NodeNat (digest64WordsOfDigest left) (digest64WordsOfDigest right) =
      digest64WordsOfDigest (hashPair64WithInit DomainTag.ixMrkNode.initState left right) := by
  unfold merkleV1NodeNat mrkNodeInit64Nat hashPair64WithInit
  rw [pairBlock128_eq]
  exact compress64Nat_eq_compress _ _ 128 0 true

private theorem nat_xor_left_cancel {a x y : Nat} (h : Nat.xor a x = Nat.xor a y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun n => n.testBit i) h
  change (a ^^^ x).testBit i = (a ^^^ y).testBit i at hi
  simp only [Nat.testBit_xor] at hi
  revert hi
  cases a.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide

/-- **Domain Separation Theorem 1 (`IxB2mLeaf` vs `IxB2mNode`):**
No leaf initializer ever collides with any internal/root node initializer for any
chunk index, byte length, or `isRoot` flags. -/
theorem ixB2mLeaf_node_domain_disjoint (idx len : Nat) (r1 r2 : Bool) :
    leafInit64Nat idx len r1 ≠ nodeInit64Nat r2 := by
  intro h
  have hw6 := congrArg Digest64Words.w6 h
  simp [leafInit64Nat, nodeInit64Nat] at hw6

/-- **Domain Separation Theorem 2 (`IxB2mLeaf` salt injectivity):**
Distinct `(chunkIdx % 2^64, chunkLen % 2^32, isRoot)` triples always yield distinct
initial chaining states. -/
theorem leafInit64Nat_salt_injective {idx1 len1 idx2 len2 : Nat} {r1 r2 : Bool}
    (h : leafInit64Nat idx1 len1 r1 = leafInit64Nat idx2 len2 r2) :
    idx1 % mod64 = idx2 % mod64 ∧ len1 % mod32 = len2 % mod32 ∧ r1 = r2 := by
  have hw4 : idx1 % mod64 = idx2 % mod64 := nat_xor_left_cancel (congrArg Digest64Words.w4 h)
  have hw5 : len1 % mod32 + (if r1 then mod32 else 0) = len2 % mod32 + (if r2 then mod32 else 0) :=
    nat_xor_left_cancel (congrArg Digest64Words.w5 h)
  have h1 : len1 % mod32 < mod32 := Nat.mod_lt len1 (by decide)
  have h2 : len2 % mod32 < mod32 := Nat.mod_lt len2 (by decide)
  cases r1 <;> cases r2
  · exact ⟨hw4, by omega, rfl⟩
  · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hw5; omega
  · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hw5; omega
  · exact ⟨hw4, by omega, rfl⟩

/-- **Domain Separation Theorem 3 (`IxB2mNode` root vs internal):**
Internal node initializers and root node initializers are strictly distinct. -/
theorem nodeInit64Nat_isRoot_injective {r1 r2 : Bool}
    (h : nodeInit64Nat r1 = nodeInit64Nat r2) : r1 = r2 := by
  cases r1 <;> cases r2 <;> first | rfl | (have hw4 := congrArg Digest64Words.w4 h; simp [nodeInit64Nat, iv64Words] at hw4)

/-- **Domain Separation Theorem 4 (`B2M16` vs `MerkleV1`):**
`IxB2mLeaf`/`IxB2mNode` initializers are strictly disjoint from `IxMrkLeaf`/`IxMrkNode`. -/
theorem b2m16_merkleV1_domain_disjoint (idx len : Nat) (r : Bool) :
    leafInit64Nat idx len r ≠ mrkLeafInit64Nat ∧
    leafInit64Nat idx len r ≠ mrkNodeInit64Nat ∧
    nodeInit64Nat r ≠ mrkLeafInit64Nat ∧
    nodeInit64Nat r ≠ mrkNodeInit64Nat := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have hw6 := congrArg Digest64Words.w6 h
    simp only [leafInit64Nat, mrkLeafInit64Nat] at hw6
    exact absurd hw6 (by decide)
  · intro h; have hw6 := congrArg Digest64Words.w6 h
    simp only [leafInit64Nat, mrkNodeInit64Nat] at hw6
    exact absurd hw6 (by decide)
  · intro h; have hw6 := congrArg Digest64Words.w6 h
    simp only [nodeInit64Nat, mrkLeafInit64Nat] at hw6
    exact absurd hw6 (by decide)
  · intro h; have hw6 := congrArg Digest64Words.w6 h
    simp only [nodeInit64Nat, mrkNodeInit64Nat] at hw6
    exact absurd hw6 (by decide)

/-! ## Section 3: Capped-Height-64 Incremental `B2M16` CV Merge Stack & `leftSplit` Tree Spec -/

/-- Merge a newly completed 16 KiB chunk's chaining value `cv` onto the incremental CV
stack for `t = chunkIdx` (`t ≥ 1`), popping & merging up to `cap = 64` trailing zero bits
of `t` (100% structural recursion on `cap : Nat`, matching `Cryptix.B2M16.leftSplit`'s
64-bit `largestPow2LtAux 64 1 n` cap unconditionally for all `t : Nat`!). -/
def mergeLoop64 : Nat → Nat → Digest64Words → List Digest64Words → List Digest64Words
  | 0, _, cv, stack => cv :: stack
  | _, _, cv, [] => [cv]
  | cap + 1, t, cv, left :: rest =>
    if Nat.beq (Nat.mod t 2) 0 then
      mergeLoop64 cap (Nat.div t 2) (b2m16NodeCV left cv false) rest
    else
      cv :: left :: rest

/-- Fold a non-empty CV stack from top (`left`) to bottom against `rightCV`,
applying `isRoot = true` on the final (bottom-most) parent merge (structural on `rest`). -/
def finalizeStack64 (rightCV left : Digest64Words) : List Digest64Words → Digest64Words
  | [] => b2m16NodeCV left rightCV true
  | next :: rest => finalizeStack64 (b2m16NodeCV left rightCV false) next rest

/-! ### Section 3a: Pure `Digest64`-Level Tree Specification & Exact Stack Invariant -/

/-- Outboard-free pure `Digest64` tree root of `bytes`'s chunks `[startChunk .. startChunk + count)`. -/
def b2m16TreeDigest (bytes : ByteArray) (startChunk count : Nat) (isRoot : Bool) :
    Nat → Digest64
  | 0 => Digest64.zero
  | fuel + 1 =>
    if count ≤ 1 then
      let start := startChunk * chunkSize
      let len := chunkLen bytes.size startChunk
      hashLeaf (bytes.extract start (start + len)) startChunk.toUInt64 isRoot
    else
      let split := leftSplit count
      let leftCv := b2m16TreeDigest bytes startChunk split false fuel
      let rightCv := b2m16TreeDigest bytes (startChunk + split) (count - split) false fuel
      hashNode leftCv rightCv isRoot

/-- Canonical `B2M16` subtree root over `[startChunk .. startChunk + count)` with full fuel. -/
def b2m16NodeTree (bytes : ByteArray) (startChunk count : Nat) (isRoot : Bool) : Digest64 :=
  b2m16TreeDigest bytes startChunk count isRoot (count + 1)

theorem hashSubtree_fst_eq_b2m16TreeDigest (bytes : ByteArray) :
    ∀ (fuel startChunk count : Nat) (isRoot : Bool) (outboard : ByteArray),
      (hashSubtree bytes startChunk count isRoot outboard fuel).1 =
        b2m16TreeDigest bytes startChunk count isRoot fuel
  | 0, _, _, _, _ => rfl
  | fuel + 1, startChunk, count, isRoot, outboard => by
    unfold hashSubtree b2m16TreeDigest
    split
    · rfl
    · dsimp only
      rw [← hashSubtree_fst_eq_b2m16TreeDigest bytes fuel startChunk (leftSplit count) false,
          ← hashSubtree_fst_eq_b2m16TreeDigest bytes fuel (startChunk + leftSplit count)
              (count - leftSplit count) false]

theorem root_eq_b2m16NodeTree (bytes : ByteArray) :
    Cryptix.B2M16.root bytes = b2m16NodeTree bytes 0 (chunkCount bytes.size) true := by
  unfold Cryptix.B2M16.root hashAndOutboard b2m16NodeTree
  exact hashSubtree_fst_eq_b2m16TreeDigest bytes (chunkCount bytes.size + 1) 0
    (chunkCount bytes.size) true _

private theorem largestPow2LtAux_pos (fuel p n : Nat) (hp : 0 < p) :
    0 < largestPow2LtAux fuel p n := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    unfold largestPow2LtAux
    split
    · exact ih (p * 2) (by omega)
    · exact hp

private theorem largestPow2LtAux_lt (fuel p n : Nat) (hpn : p < n) :
    largestPow2LtAux fuel p n < n := by
  induction fuel generalizing p with
  | zero => exact hpn
  | succ fuel ih =>
    unfold largestPow2LtAux
    split
    · next h => exact ih (p * 2) h
    · exact hpn

private theorem leftSplit_pos {n : Nat} (hn : 2 ≤ n) : 0 < leftSplit n := by
  unfold leftSplit
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
  exact largestPow2LtAux_pos 64 1 n (by omega)

private theorem leftSplit_lt {n : Nat} (hn : 2 ≤ n) : leftSplit n < n := by
  unfold leftSplit
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
  exact largestPow2LtAux_lt 64 1 n (by omega)

private theorem largestPow2LtAux_exact :
    ∀ (fuel a k r : Nat), a ≤ k → k < a + fuel → 1 ≤ r → r ≤ 2 ^ k →
      largestPow2LtAux fuel (2 ^ a) (2 ^ k + r) = 2 ^ k
  | 0, a, k, _, hak, hlt, _, _ => by omega
  | fuel + 1, a, k, r, hak, hlt, hr1, hr2 => by
    unfold largestPow2LtAux
    by_cases hEq : a = k
    · subst hEq
      have hnot : ¬ (2 ^ a * 2 < 2 ^ a + r) := by omega
      simp only [hnot, ↓reduceIte]
    · have hlt_ak : a < k := by omega
      have hpow : 2 ^ (a + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hstep : 2 ^ a * 2 < 2 ^ k + r := by
        rw [← Nat.pow_succ]; omega
      simp only [hstep, ↓reduceIte]
      rw [← Nat.pow_succ]
      exact largestPow2LtAux_exact fuel (a + 1) k r (by omega) (by omega) hr1 hr2

private theorem largestPow2LtAux_cap :
    ∀ (fuel a r : Nat), 1 ≤ r →
      largestPow2LtAux fuel (2 ^ a) (2 ^ (a + fuel) + r) = 2 ^ (a + fuel)
  | 0, a, _, _ => rfl
  | fuel + 1, a, r, hr => by
    unfold largestPow2LtAux
    have hpow : 2 ^ (a + 1) ≤ 2 ^ (a + (fuel + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : 2 ^ a * 2 < 2 ^ (a + (fuel + 1)) + r := by
      rw [← Nat.pow_succ]; omega
    simp only [hstep, ↓reduceIte]
    rw [← Nat.pow_succ, show a + (fuel + 1) = (a + 1) + fuel by omega]
    exact largestPow2LtAux_cap fuel (a + 1) r hr

/-- Exact `leftSplit` characterization below height 64: `leftSplit (2^k + r) = 2^k` for `k < 64, 1 ≤ r ≤ 2^k`. -/
theorem leftSplit_pow2_add {k r : Nat} (hk : k < 64) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ k) :
    leftSplit (2 ^ k + r) = 2 ^ k := by
  unfold leftSplit
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  simp only [show ¬ 2 ^ k + r ≤ 1 by omega, ↓reduceIte]
  simpa using largestPow2LtAux_exact 64 0 k r (by omega) (by omega) hr1 hr2

/-- Exact `leftSplit` characterization at the 64-bit cap: `leftSplit (2^64 + r) = 2^64` for all `r ≥ 1`. -/
theorem leftSplit_pow64_add {r : Nat} (hr : 1 ≤ r) :
    leftSplit (2 ^ 64 + r) = 2 ^ 64 := by
  unfold leftSplit
  have hpos : 2 ≤ 2 ^ 64 := by omega
  simp only [show ¬ 2 ^ 64 + r ≤ 1 by omega, ↓reduceIte]
  simpa using largestPow2LtAux_cap 64 0 r hr

private theorem b2m16TreeDigest_fuel_indep (bytes : ByteArray) :
    ∀ (count fuel1 fuel2 startChunk : Nat) (isRoot : Bool),
      1 ≤ count → count ≤ fuel1 → count ≤ fuel2 →
      b2m16TreeDigest bytes startChunk count isRoot fuel1 =
        b2m16TreeDigest bytes startChunk count isRoot fuel2 := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    intro fuel1 fuel2 startChunk isRoot h1 hf1 hf2
    cases fuel1 with
    | zero => omega
    | succ f1 =>
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        unfold b2m16TreeDigest
        by_cases hle : count ≤ 1
        · simp only [hle, ↓reduceIte]
        · simp only [hle, ↓reduceIte]
          have hge2 : 2 ≤ count := by omega
          have hsp_pos := leftSplit_pos hge2
          have hsp_lt := leftSplit_lt hge2
          have hL := ih (leftSplit count) hsp_lt f1 f2 startChunk false hsp_pos (by omega) (by omega)
          have hR := ih (count - leftSplit count) (by omega) f1 f2 (startChunk + leftSplit count)
            false (by omega) (by omega) (by omega)
          rw [hL, hR]

/-- Single-chunk simplification of `b2m16NodeTree`. -/
theorem b2m16NodeTree_one (bytes : ByteArray) (startChunk : Nat) (isRoot : Bool) :
    b2m16NodeTree bytes startChunk 1 isRoot =
      hashLeaf (bytes.extract (startChunk * chunkSize)
        (startChunk * chunkSize + chunkLen bytes.size startChunk)) startChunk.toUInt64 isRoot := by
  unfold b2m16NodeTree b2m16TreeDigest
  simp only [Nat.le_refl, ↓reduceIte]

/-- **Tree Split Composition Theorem 1 (below height 64):**
For `k < 64` and `1 ≤ r ≤ 2^k`, `b2m16NodeTree` splits cleanly at `2^k`. -/
theorem b2m16NodeTree_split_lt64 (bytes : ByteArray) (s k r : Nat) (isRoot : Bool)
    (hk : k < 64) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 ^ k) :
    b2m16NodeTree bytes s (2 ^ k + r) isRoot =
      hashNode (b2m16NodeTree bytes s (2 ^ k) false)
               (b2m16NodeTree bytes (s + 2 ^ k) r false) isRoot := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hgt1 : ¬ 2 ^ k + r ≤ 1 := by omega
  unfold b2m16NodeTree
  rw [b2m16TreeDigest]
  simp only [hgt1, ↓reduceIte, leftSplit_pow2_add hk hr1 hr2, Nat.add_sub_cancel_left]
  rw [b2m16TreeDigest_fuel_indep bytes (2 ^ k) (2 ^ k + r) (2 ^ k + 1) s false
        hpos (by omega) (by omega),
      b2m16TreeDigest_fuel_indep bytes r (2 ^ k + r) (r + 1) (s + 2 ^ k) false
        hr1 (by omega) (by omega)]

/-- **Tree Split Composition Theorem 2 (at height 64 cap):**
For any `r ≥ 1`, `b2m16NodeTree` splits cleanly at `2^64`. -/
theorem b2m16NodeTree_split_64 (bytes : ByteArray) (s r : Nat) (isRoot : Bool) (hr1 : 1 ≤ r) :
    b2m16NodeTree bytes s (2 ^ 64 + r) isRoot =
      hashNode (b2m16NodeTree bytes s (2 ^ 64) false)
               (b2m16NodeTree bytes (s + 2 ^ 64) r false) isRoot := by
  have hpos : 2 ≤ 2 ^ 64 := by omega
  have hgt1 : ¬ 2 ^ 64 + r ≤ 1 := by omega
  unfold b2m16NodeTree
  rw [b2m16TreeDigest]
  simp only [hgt1, ↓reduceIte, leftSplit_pow64_add hr1, Nat.add_sub_cancel_left]
  rw [b2m16TreeDigest_fuel_indep bytes (2 ^ 64) (2 ^ 64 + r) (2 ^ 64 + 1) s false
        (by omega) (by omega) (by omega),
      b2m16TreeDigest_fuel_indep bytes r (2 ^ 64 + r) (r + 1) (s + 2 ^ 64) false
        hr1 (by omega) (by omega)]

/-- `Digest64`-level mirror of `mergeLoop64`. -/
def mergeLoop64D : Nat → Nat → Digest64 → List Digest64 → List Digest64
  | 0, _, cv, stack => cv :: stack
  | _, _, cv, [] => [cv]
  | cap + 1, t, cv, left :: rest =>
    if Nat.beq (Nat.mod t 2) 0 then
      mergeLoop64D cap (Nat.div t 2) (hashNode left cv false) rest
    else
      cv :: left :: rest

theorem mergeLoop64_map :
    ∀ (cap t : Nat) (cv : Digest64) (stack : List Digest64),
      mergeLoop64 cap t (digest64WordsOfDigest cv) (stack.map digest64WordsOfDigest) =
        (mergeLoop64D cap t cv stack).map digest64WordsOfDigest
  | 0, _, _, _ => rfl
  | _ + 1, _, _, [] => rfl
  | cap + 1, t, cv, left :: rest => by
    simp only [List.map_cons, mergeLoop64, mergeLoop64D]
    split
    · rw [b2m16NodeCV_eq, mergeLoop64_map]
    · rfl

/-- `Digest64`-level mirror of `finalizeStack64`. -/
def finalizeStack64D (rightCV left : Digest64) : List Digest64 → Digest64
  | [] => hashNode left rightCV true
  | next :: rest => finalizeStack64D (hashNode left rightCV false) next rest

theorem finalizeStack64_map :
    ∀ (rest : List Digest64) (rightCV left : Digest64),
      finalizeStack64 (digest64WordsOfDigest rightCV) (digest64WordsOfDigest left)
        (rest.map digest64WordsOfDigest) =
        digest64WordsOfDigest (finalizeStack64D rightCV left rest)
  | [], rightCV, left => b2m16NodeCV_eq left rightCV true
  | next :: rest, rightCV, left => by
    rw [List.map_cons, finalizeStack64, finalizeStack64D, b2m16NodeCV_eq]
    exact finalizeStack64_map rest (hashNode left rightCV false) next

/-- Binary popcount (number of 1-bits of `t`). -/
def popcount (t : Nat) : Nat :=
  if _h : t = 0 then 0
  else (t % 2) + popcount (t / 2)
termination_by t
decreasing_by omega

theorem popcount_le_of_lt_pow : ∀ b t : Nat, t < 2 ^ b → popcount t ≤ b
  | 0, t, h => by
    have ht : t = 0 := by omega
    subst ht; rw [popcount]; simp
  | b + 1, t, h => by
    by_cases ht : t = 0
    · subst ht; rw [popcount]; simp
    · rw [popcount, dite_eq_right ht]
      have hhalf : t / 2 < 2 ^ b := by rw [Nat.pow_succ] at h; omega
      have ih := popcount_le_of_lt_pow b (t / 2) hhalf
      omega

/-- Bottom stack invariant: `stack` holds exact `q` full `2^64`-chunk trees for
`[0 .. q * 2^64)` ordered top = newest (`q - 1`) to bottom = oldest (`0`). -/
def Full64Rep (bytes : ByteArray) : Nat → List Digest64 → Prop
  | 0, stack => stack = []
  | q + 1, stack =>
    ∃ cv rest, stack = cv :: rest ∧
      cv = b2m16NodeTree bytes (q * 2 ^ 64) (2 ^ 64) false ∧
      Full64Rep bytes q rest

/-- Top binary-tree stack invariant over `[base .. base + r * 2^k)` (`k ≤ 64`, `r < 2^(64 - k)`). -/
def BinStackRep (bytes : ByteArray) (base : Nat) : Nat → Nat → List Digest64 → Prop
  | k, r, stack =>
    if _h0 : r = 0 then
      stack = []
    else if r % 2 = 0 then
      BinStackRep bytes base (k + 1) (r / 2) stack
    else
      ∃ cv rest,
        stack = cv :: rest ∧
        cv = b2m16NodeTree bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false ∧
        BinStackRep bytes base (k + 1) (r / 2) rest
termination_by _ r _ => r
decreasing_by all_goals omega

/-- Full unconditional stack invariant for `t` completed chunks (`t = q * 2^64 + r`, `r < 2^64`). -/
def StackRep64 (bytes : ByteArray) (t : Nat) (stack : List Digest64) : Prop :=
  ∃ top bot, stack = top ++ bot ∧
    BinStackRep bytes ((t / 2 ^ 64) * 2 ^ 64) 0 (t % 2 ^ 64) top ∧
    Full64Rep bytes (t / 2 ^ 64) bot

theorem StackRep64_zero (bytes : ByteArray) : StackRep64 bytes 0 [] := by
  refine ⟨[], [], rfl, ?_, rfl⟩
  rw [BinStackRep]; simp

private theorem mergeLoop64D_of_odd (cap t : Nat) (ht : t % 2 ≠ 0)
    (cv : Digest64) (stack : List Digest64) :
    mergeLoop64D cap t cv stack = cv :: stack := by
  cases cap with
  | zero => rfl
  | succ cap' =>
    cases stack with
    | nil => rfl
    | cons left rest =>
      have hmod : Nat.mod t 2 ≠ 0 := ht
      simp only [mergeLoop64D, nat_beq_false hmod, Bool.false_eq_true, ↓reduceIte]

/-- Merging a `2^k`-sized subtree at `base + r * 2^k` into `top ++ bot` with `cap = 64 - k`:
- if `r + 1 < 2^(64 - k)`, merges only within `top` and preserves `bot`;
- if `r + 1 = 2^(64 - k)`, consumes all of `top` to emit `b2m16NodeTree bytes base (2^64) false :: bot`! -/
private theorem BinStackRep_merge (bytes : ByteArray) (base : Nat) :
    ∀ (cap k r : Nat) (top bot : List Digest64) (tHi : Nat),
      k + cap = 64 →
      r < 2 ^ cap →
      BinStackRep bytes base k r top →
      let newCV := b2m16NodeTree bytes (base + r * 2 ^ k) (2 ^ k) false
      let fullT := tHi * 2 ^ cap + (r + 1)
      if r + 1 < 2 ^ cap then
        ∃ top', mergeLoop64D cap fullT newCV (top ++ bot) = top' ++ bot ∧
          BinStackRep bytes base k (r + 1) top'
      else
        mergeLoop64D cap fullT newCV (top ++ bot) =
          b2m16NodeTree bytes base (2 ^ 64) false :: bot
  | 0, k, r, top, bot, tHi, hk, hr, hbin => by
    have hr0 : r = 0 := by simp at hr; exact hr
    subst hr0
    have hk64 : k = 64 := by omega
    subst hk64
    rw [BinStackRep] at hbin; simp only [↓reduceDIte] at hbin
    subst hbin
    dsimp only
    simp only [Nat.pow_zero, Nat.zero_add, Nat.lt_irrefl, ↓reduceIte,
      mergeLoop64D, List.nil_append, Nat.zero_mul, Nat.add_zero]
  | cap + 1, k, r, top, bot, tHi, hk, hr, hbin => by
    dsimp only
    have hpowPos : 0 < 2 ^ cap := Nat.two_pow_pos cap
    have hmod : (tHi * 2 ^ (cap + 1) + (r + 1)) % 2 = (r + 1) % 2 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (tHi * 2 ^ cap) 2,
          Nat.add_comm, Nat.add_mul_mod_self_left]
    by_cases h0 : r = 0
    · subst h0
      rw [BinStackRep] at hbin; simp only [↓reduceDIte] at hbin
      subst hbin
      have hlt : 1 < 2 ^ (cap + 1) := by rw [Nat.pow_succ]; omega
      simp only [Nat.zero_add, hlt, ↓reduceIte]
      have hodd : (tHi * 2 ^ (cap + 1) + 1) % 2 ≠ 0 := by rw [hmod]; omega
      rw [mergeLoop64D_of_odd _ _ hodd]
      refine ⟨[b2m16NodeTree bytes (base + 0 * 2 ^ k) (2 ^ k) false], rfl, ?_⟩
      rw [BinStackRep, dite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨_, [], rfl, rfl, ?_⟩
      rw [BinStackRep]; simp
    · by_cases he : r % 2 = 0
      · rw [BinStackRep, dite_eq_right h0, ite_eq_left he] at hbin
        have hlt : r + 1 < 2 ^ (cap + 1) := by
          have : 2 ^ (cap + 1) = 2 * 2 ^ cap := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        simp only [hlt, ↓reduceIte]
        have hodd : (tHi * 2 ^ (cap + 1) + (r + 1)) % 2 ≠ 0 := by rw [hmod]; omega
        rw [mergeLoop64D_of_odd _ _ hodd]
        refine ⟨b2m16NodeTree bytes (base + r * 2 ^ k) (2 ^ k) false :: top, rfl, ?_⟩
        rw [BinStackRep, dite_eq_right (by omega), ite_eq_right (by omega)]
        have hdiv : (r + 1) / 2 = r / 2 := by omega
        rw [hdiv]
        exact ⟨_, top, rfl, by simp, hbin⟩
      · rw [BinStackRep, dite_eq_right h0, ite_eq_right he] at hbin
        obtain ⟨cvL, rest, rfl, rfl, hrest⟩ := hbin
        have heven : (tHi * 2 ^ (cap + 1) + (r + 1)) % 2 = 0 := by rw [hmod]; omega
        have hdivFull : (tHi * 2 ^ (cap + 1) + (r + 1)) / 2 = tHi * 2 ^ cap + (r / 2 + 1) := by
          have h1 : tHi * 2 ^ (cap + 1) = (tHi * 2 ^ cap) * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
          rw [h1]; omega
        have hmodEq : Nat.mod (tHi * 2 ^ (cap + 1) + (r + 1)) 2 = 0 := heven
        have hdivEq : Nat.div (tHi * 2 ^ (cap + 1) + (r + 1)) 2 = tHi * 2 ^ cap + (r / 2 + 1) := hdivFull
        have hstepMerge :
            mergeLoop64D (cap + 1) (tHi * 2 ^ (cap + 1) + (r + 1))
              (b2m16NodeTree bytes (base + r * 2 ^ k) (2 ^ k) false)
              ((b2m16NodeTree bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false :: rest) ++ bot) =
            mergeLoop64D cap (tHi * 2 ^ cap + (r / 2 + 1))
              (hashNode (b2m16NodeTree bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false)
                (b2m16NodeTree bytes (base + r * 2 ^ k) (2 ^ k) false) false)
              (rest ++ bot) := by
          simp only [List.cons_append, mergeLoop64D, nat_beq_true hmodEq, ↓reduceIte, hdivEq]
        rw [hstepMerge]
        have hkLt : k < 64 := by omega
        have hstartEq : base + (r - 1) * 2 ^ k + 2 ^ k = base + r * 2 ^ k := by
          have : (r - 1) * 2 ^ k + 2 ^ k = r * 2 ^ k := by
            cases r with | zero => omega | succ r' => simp [Nat.succ_mul]
          omega
        have hmergeEq :
            hashNode (b2m16NodeTree bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false)
              (b2m16NodeTree bytes (base + r * 2 ^ k) (2 ^ k) false) false =
            b2m16NodeTree bytes (base + (r / 2) * 2 ^ (k + 1)) (2 ^ (k + 1)) false := by
          have hsub : base + (r - 1) * 2 ^ k = base + (r / 2) * 2 ^ (k + 1) := by
            have h2k : (r - 1) * 2 ^ k = (r / 2) * 2 ^ (k + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]
              have hreq : r - 1 = (r / 2) * 2 := by omega
              rw [hreq]
            omega
          rw [← hstartEq, hsub, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega]
          have heqTree := (b2m16NodeTree_split_lt64 bytes (base + (r / 2) * (2 ^ k + 2 ^ k)) k (2 ^ k) false
            hkLt (Nat.two_pow_pos k) (Nat.le_refl _)).symm
          exact heqTree
        rw [hmergeEq]
        have ih := BinStackRep_merge bytes base cap (k + 1) (r / 2) rest bot tHi
          (by omega) (by rw [Nat.pow_succ] at hr; omega) hrest
        dsimp only at ih
        by_cases hlt : r + 1 < 2 ^ (cap + 1)
        · have hlt2 : r / 2 + 1 < 2 ^ cap := by rw [Nat.pow_succ] at hlt; omega
          simp only [hlt, ↓reduceIte]
          simp only [hlt2, ↓reduceIte] at ih
          obtain ⟨top', htop', hbin'⟩ := ih
          refine ⟨top', htop', ?_⟩
          rw [BinStackRep, dite_eq_right (by omega), ite_eq_left (by omega)]
          have hdivR : (r + 1) / 2 = r / 2 + 1 := by omega
          rw [hdivR]
          exact hbin'
        · have hnot2 : ¬ r / 2 + 1 < 2 ^ cap := by rw [Nat.pow_succ] at hlt hr; omega
          simp only [hlt, ↓reduceIte]
          simp only [hnot2, ↓reduceIte] at ih
          exact ih

/-- Pushing chunk `t` onto a valid `StackRep64` preserves `StackRep64` unconditionally for ALL `t : Nat`! -/
theorem StackRep64_push (bytes : ByteArray) (t : Nat) (stack : List Digest64)
    (h : StackRep64 bytes t stack) :
    StackRep64 bytes (t + 1)
      (mergeLoop64D 64 (t + 1) (b2m16NodeTree bytes t 1 false) stack) := by
  obtain ⟨top, bot, rfl, hbin, hbot⟩ := h
  let q := t / 2 ^ 64
  let r := t % 2 ^ 64
  have htr : q * 2 ^ 64 + r = t := by
    dsimp only [q, r]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hlt64 : r < 2 ^ 64 := Nat.mod_lt t (Nat.two_pow_pos 64)
  have hm := BinStackRep_merge bytes (q * 2 ^ 64) 64 0 r top bot q rfl hlt64 hbin
  dsimp only at hm
  rw [Nat.pow_zero, Nat.mul_one, htr, show q * 2 ^ 64 + (r + 1) = t + 1 by omega] at hm
  by_cases hr : r + 1 < 2 ^ 64
  · simp only [hr, ↓reduceIte] at hm
    obtain ⟨top', htop', hbin'⟩ := hm
    have hcomm : q * 2 ^ 64 + r + 1 = (r + 1) + 2 ^ 64 * q := by
      rw [Nat.mul_comm q (2 ^ 64), Nat.add_assoc, Nat.add_comm]
    have hq' : (t + 1) / 2 ^ 64 = q := by
      rw [← htr, hcomm,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hr, Nat.zero_add]
    have hr' : (t + 1) % 2 ^ 64 = r + 1 := by
      rw [← htr, hcomm,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    exact ⟨top', bot, htop', by rw [hq', hr']; exact hbin', by rw [hq']; exact hbot⟩
  · simp only [hr, ↓reduceIte] at hm
    have hrEq : r + 1 = 2 ^ 64 := by omega
    have htEq : t + 1 = (q + 1) * 2 ^ 64 := by rw [Nat.succ_mul]; omega
    have hq' : (t + 1) / 2 ^ 64 = q + 1 := by
      rw [htEq, Nat.mul_div_cancel _ (Nat.two_pow_pos 64)]
    have hr' : (t + 1) % 2 ^ 64 = 0 := by
      rw [htEq, Nat.mul_mod_left]
    refine ⟨[], b2m16NodeTree bytes (q * 2 ^ 64) (2 ^ 64) false :: bot, hm, ?_, ?_⟩
    · rw [hq', hr', BinStackRep]; simp
    · rw [hq']
      exact ⟨_, bot, rfl, rfl, hbot⟩

private theorem Full64Rep_finalize (bytes : ByteArray) :
    ∀ (q : Nat) (bot : List Digest64) (rightCount : Nat),
      Full64Rep bytes q bot → 1 ≤ rightCount →
      match bot with
      | [] => q = 0
      | left :: rest =>
        finalizeStack64D (b2m16NodeTree bytes (q * 2 ^ 64) rightCount false) left rest =
          b2m16NodeTree bytes 0 (q * 2 ^ 64 + rightCount) true
  | 0, bot, _, hbot, _ => by
    unfold Full64Rep at hbot; subst hbot; rfl
  | q + 1, bot, rightCount, hbot, hr => by
    obtain ⟨cv, rest, rfl, rfl, hrest⟩ := hbot
    dsimp only
    cases rest with
    | nil =>
      cases q with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, finalizeStack64D]
        exact (b2m16NodeTree_split_64 bytes 0 rightCount true hr).symm
      | succ q' =>
        obtain ⟨_, _, hne, _, _⟩ := hrest
        cases hne
    | cons next rest' =>
      simp only [finalizeStack64D]
      have hmerge :
          hashNode (b2m16NodeTree bytes (q * 2 ^ 64) (2 ^ 64) false)
            (b2m16NodeTree bytes ((q + 1) * 2 ^ 64) rightCount false) false =
          b2m16NodeTree bytes (q * 2 ^ 64) (2 ^ 64 + rightCount) false := by
        rw [show (q + 1) * 2 ^ 64 = q * 2 ^ 64 + 2 ^ 64 by rw [Nat.succ_mul]]
        exact (b2m16NodeTree_split_64 bytes (q * 2 ^ 64) rightCount false hr).symm
      rw [hmerge]
      have ih := Full64Rep_finalize bytes q (next :: rest') (2 ^ 64 + rightCount) hrest (by omega)
      dsimp only at ih
      rw [ih, show q * 2 ^ 64 + (2 ^ 64 + rightCount) = (q + 1) * 2 ^ 64 + rightCount by
        rw [Nat.succ_mul]; omega]

private theorem BinStackRep_finalize (bytes : ByteArray) (base : Nat) :
    ∀ (k r : Nat) (top bot : List Digest64) (rightCount : Nat),
      k ≤ 64 → r < 2 ^ (64 - k) →
      BinStackRep bytes base k r top →
      1 ≤ rightCount → rightCount ≤ 2 ^ k →
      match top ++ bot with
      | [] => r = 0 ∧ bot = []
      | left :: rest =>
        match bot with
        | [] =>
          finalizeStack64D (b2m16NodeTree bytes (base + r * 2 ^ k) rightCount false) left rest =
            b2m16NodeTree bytes base (r * 2 ^ k + rightCount) true
        | bHead :: bTail =>
          finalizeStack64D (b2m16NodeTree bytes (base + r * 2 ^ k) rightCount false) left rest =
            finalizeStack64D (b2m16NodeTree bytes base (r * 2 ^ k + rightCount) false) bHead bTail
  | k, r, top, bot, rightCount, hk, hr, hbin, hr1, hr2 => by
    by_cases h0 : r = 0
    · subst h0
      rw [BinStackRep] at hbin; simp only [↓reduceDIte] at hbin
      subst hbin
      cases bot with
      | nil => exact ⟨rfl, rfl⟩
      | cons bHead bTail => simp
    · have hkLt : k < 64 := by
        by_cases h64 : k = 64
        · subst h64; simp at hr; omega
        · omega
      by_cases he : r % 2 = 0
      · rw [BinStackRep, dite_eq_right h0, ite_eq_left he] at hbin
        have hrHalf : r / 2 < 2 ^ (64 - (k + 1)) := by
          have : 64 - k = (64 - (k + 1)) + 1 := by omega
          rw [this, Nat.pow_succ] at hr; omega
        have hrEq : (r / 2) * 2 ^ (k + 1) = r * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]; congr 1; omega
        have ih := BinStackRep_finalize bytes base (k + 1) (r / 2) top bot rightCount
          (by omega) hrHalf hbin hr1 (by rw [Nat.pow_succ]; omega)
        rw [hrEq] at ih
        generalize htb : top ++ bot = s at ih ⊢
        cases s with
        | nil => exact absurd ih.1 (by omega)
        | cons left rest => exact ih
      · rw [BinStackRep, dite_eq_right h0, ite_eq_right he] at hbin
        obtain ⟨cv, rest, rfl, rfl, hrest⟩ := hbin
        have hstartEq : base + (r - 1) * 2 ^ k + 2 ^ k = base + r * 2 ^ k := by
          cases r with | zero => omega | succ r' => simp [Nat.succ_mul]; omega
        have hrHalf : r / 2 < 2 ^ (64 - (k + 1)) := by
          have : 64 - k = (64 - (k + 1)) + 1 := by omega
          rw [this, Nat.pow_succ] at hr; omega
        have hrEq : (r / 2) * 2 ^ (k + 1) = (r - 1) * 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc]; congr 1; omega
        simp only [List.cons_append]
        cases hrb : rest ++ bot with
        | nil =>
          have hnil := List.append_eq_nil_iff.mp hrb
          obtain ⟨rfl, rfl⟩ := hnil
          have hr1Eq : r = 1 := by
            by_cases h1 : r = 1
            · exact h1
            · have hdivPos : r / 2 ≠ 0 := by omega
              have ih := BinStackRep_finalize bytes base (k + 1) (r / 2) [] [] (2 ^ k + rightCount)
                (by omega) hrHalf hrest (by omega) (by rw [Nat.pow_succ]; omega)
              simp at ih; omega
          subst hr1Eq
          simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul, finalizeStack64D]
          exact (b2m16NodeTree_split_lt64 bytes base k rightCount true hkLt hr1 hr2).symm
        | cons next rem =>
          simp only [finalizeStack64D]
          have hmerge :
              hashNode (b2m16NodeTree bytes (base + (r - 1) * 2 ^ k) (2 ^ k) false)
                (b2m16NodeTree bytes (base + r * 2 ^ k) rightCount false) false =
              b2m16NodeTree bytes (base + (r / 2) * 2 ^ (k + 1)) (2 ^ k + rightCount) false := by
            rw [← hstartEq, ← hrEq]
            exact (b2m16NodeTree_split_lt64 bytes (base + (r / 2) * 2 ^ (k + 1)) k rightCount false
              hkLt hr1 hr2).symm
          rw [hmerge]
          have ih := BinStackRep_finalize bytes base (k + 1) (r / 2) rest bot (2 ^ k + rightCount)
            (by omega) hrHalf hrest (by omega) (by rw [Nat.pow_succ]; omega)
          rw [hrb] at ih
          have hcnt : (r / 2) * 2 ^ (k + 1) + (2 ^ k + rightCount) = r * 2 ^ k + rightCount := by
            rw [hrEq]; cases r with | zero => omega | succ r' => simp [Nat.succ_mul]; omega
          rw [hcnt] at ih
          exact ih
termination_by _ r _ _ _ => r
decreasing_by all_goals omega

/-- Finalizing a valid `StackRep64` with the last chunk `t` produces `b2m16NodeTree bytes 0 (t + 1) true`! -/
theorem StackRep64_finalize (bytes : ByteArray) (t : Nat) :
    ∀ (stack : List Digest64), StackRep64 bytes t stack →
    match stack with
    | [] => t = 0
    | left :: rest =>
      finalizeStack64D (b2m16NodeTree bytes t 1 false) left rest =
        b2m16NodeTree bytes 0 (t + 1) true
  | [], h => by
    obtain ⟨top, bot, hst, hbin, hbot⟩ := h
    have htr : (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64) = t := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hlt64 : t % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt t (Nat.two_pow_pos 64)
    have hb := BinStackRep_finalize bytes ((t / 2 ^ 64) * 2 ^ 64) 0 (t % 2 ^ 64) top bot 1
      (by omega) (by simpa using hlt64) hbin (by omega) (by decide)
    rw [Nat.pow_zero, Nat.mul_one, htr, ← hst] at hb
    obtain ⟨hr0, rfl⟩ := hb
    cases hq : t / 2 ^ 64 with
    | zero => rw [hq, Nat.zero_mul, Nat.zero_add] at htr; omega
    | succ q' => rw [hq] at hbot; obtain ⟨_, _, hne, _, _⟩ := hbot; cases hne
  | left :: rest, h => by
    dsimp only
    obtain ⟨top, bot, hst, hbin, hbot⟩ := h
    have htr : (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64) = t := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hlt64 : t % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt t (Nat.two_pow_pos 64)
    have hb := BinStackRep_finalize bytes ((t / 2 ^ 64) * 2 ^ 64) 0 (t % 2 ^ 64) top bot 1
      (by omega) (by simpa using hlt64) hbin (by omega) (by decide)
    rw [Nat.pow_zero, Nat.mul_one, htr, ← hst] at hb
    dsimp only at hb
    cases bot with
    | nil =>
      dsimp only at hb
      cases hq : t / 2 ^ 64 with
      | zero => rw [hq, Nat.zero_mul] at hb htr; rw [Nat.zero_add] at htr; rw [hb, htr]
      | succ q' => rw [hq] at hbot; obtain ⟨_, _, hne, _, _⟩ := hbot; cases hne
    | cons bHead bTail =>
      dsimp only at hb
      have hf := Full64Rep_finalize bytes (t / 2 ^ 64) (bHead :: bTail) (t % 2 ^ 64 + 1) hbot (by omega)
      dsimp only at hf
      rw [hb, hf, show (t / 2 ^ 64) * 2 ^ 64 + (t % 2 ^ 64 + 1) = t + 1 by omega]

/-! ## Section 4: Single-Pass `128 B`/Tick Reader & Two-Tier Structural `B2M16` Loop -/

/-- Default chunk-step fuel (`2^56 - 1 = 72057594037927935 < natLimit = 2^56`), covering
every input up to `16,384 * (2^56 - 1)` bytes (`≈ 2^70` bytes) on the fast path while
keeping every literal strictly below Goldilocks `natLimit = 2^56`. -/
def linearChunkFuel : Nat := 72057594037927935

/-- Result of consuming up to 4 bytes from `Wire.ByteList` into one LE 32-bit `Nat` word. -/
structure Word4Res where
  word  : Nat
  count : Nat
  rest  : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume 0–4 bytes from `Wire.ByteList` into one zero-padded LE 32-bit `Nat` word (non-recursive). -/
def takeWord4 : ByteList → Word4Res
  | .nil => ⟨0, 0, .nil⟩
  | .cons b0 .nil => ⟨Nat.mod b0 256, 1, .nil⟩
  | .cons b0 (.cons b1 .nil) =>
    ⟨Nat.mod b0 256 + 256 * Nat.mod b1 256, 2, .nil⟩
  | .cons b0 (.cons b1 (.cons b2 .nil)) =>
    ⟨Nat.mod b0 256 + 256 * (Nat.mod b1 256 + 256 * Nat.mod b2 256), 3, .nil⟩
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    ⟨Nat.mod b0 256 + 256 * (Nat.mod b1 256 + 256 * (Nat.mod b2 256 + 256 * Nat.mod b3 256)),
      4, rest⟩

/-- Result of consuming up to 8 bytes from `Wire.ByteList` into one LE 64-bit `Nat` word. -/
structure Word8Res where
  word  : Nat
  count : Nat
  rest  : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume 0–8 bytes directly from `Wire.ByteList` into one zero-padded LE 64-bit `Nat` word
via 2 unrolled `takeWord4` calls (non-recursive). -/
def takeWord8 (bs : ByteList) : Word8Res :=
  let lo := takeWord4 bs
  let hi := takeWord4 lo.rest
  ⟨lo.word + mod32 * hi.word, lo.count + hi.count, hi.rest⟩

/-- Result of consuming up to 32 bytes (4 LE 64-bit words) from `Wire.ByteList`. -/
structure Quad32Res where
  w0   : Nat
  w1   : Nat
  w2   : Nat
  w3   : Nat
  len  : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume up to 32 bytes directly from `Wire.ByteList` in 4 unrolled `takeWord8` steps. -/
def takeQuad32 (bs : ByteList) : Quad32Res :=
  let r0 := takeWord8 bs
  let r1 := takeWord8 r0.rest
  let r2 := takeWord8 r1.rest
  let r3 := takeWord8 r2.rest
  ⟨r0.word, r1.word, r2.word, r3.word,
   r0.count + r1.count + r2.count + r3.count, r3.rest⟩

/-- Result of consuming up to 128 bytes from `Wire.ByteList` into one zero-padded `Block128`. -/
structure Block128Res where
  block : Block128
  len   : Nat
  rest  : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume up to **128 bytes** directly from `Wire.ByteList` in 4 unrolled `takeQuad32` steps
(non-recursive; `Fir` call depth = `4`; zero `byteListLen`, zero `List.take`, zero `List.drop`). -/
def takeBlock128 (bs : ByteList) : Block128Res :=
  let q0 := takeQuad32 bs
  let q1 := takeQuad32 q0.rest
  let q2 := takeQuad32 q1.rest
  let q3 := takeQuad32 q2.rest
  ⟨⟨q0.w0, q0.w1, q0.w2, q0.w3,
    q1.w0, q1.w1, q1.w2, q1.w3,
    q2.w0, q2.w1, q2.w2, q2.w3,
    q3.w0, q3.w1, q3.w2, q3.w3⟩,
   q0.len + q1.len + q2.len + q3.len, q3.rest⟩

/-- Result of consuming up to `16,384` bytes (`128` blocks × `128 B`) into forward-order `Block128`s. -/
structure Chunk16KRes where
  blocks : List Block128
  len    : Nat
  rest   : ByteList
  deriving BEq, DecidableEq, Repr

/-- Consume up to `rem` `128 B` blocks (`128 B`/tick) in forward order directly from `ByteList`. -/
def readChunkBlocks : Nat → ByteList → Chunk16KRes
  | 0, bs => ⟨[], 0, bs⟩
  | rem + 1, bs =>
    match bs with
    | .nil => ⟨[], 0, .nil⟩
    | .cons _ _ =>
      let blk := takeBlock128 bs
      let tail := readChunkBlocks rem blk.rest
      ⟨blk.block :: tail.blocks, blk.len + tail.len, tail.rest⟩

/-- Compress a chunk's collected `128 B` blocks (`128 B`/tick, structural on `blocks`). -/
def compressLeafBlocksLoop (h : Digest64Words) (accLen totalLen : Nat) :
    List Block128 → Digest64Words
  | [] => compress64Nat h zeroBlock128 totalLen 0 true
  | [lastBlk] => compress64Nat h lastBlk totalLen 0 true
  | blk :: b2 :: rest =>
    let nextLen := accLen + 128
    let h' := compress64Nat h blk nextLen 0 false
    compressLeafBlocksLoop h' nextLen totalLen (b2 :: rest)

/-- Hash one `B2M16` leaf chunk from its pre-extracted `128 B` blocks and exact `totalLen ≤ 16384`. -/
def hashLeafChunk (chunkIdx totalLen : Nat) (isRoot : Bool) (blocks : List Block128) :
    Digest64Words :=
  compressLeafBlocksLoop (leafInit64Nat chunkIdx totalLen isRoot) 0 totalLen blocks

/-- Finalize the last chunk against the incremental `B2M16` CV stack. -/
def finishChunk (chunkIdx totalLen : Nat) (blocks : List Block128)
    (stack : List Digest64Words) : Digest64Words :=
  match stack with
  | [] => hashLeafChunk chunkIdx totalLen true blocks
  | left :: rest =>
    let lastCV := hashLeafChunk chunkIdx totalLen false blocks
    finalizeStack64 lastCV left rest

/-- 1-cons structurally recursive fallback loop over `Wire.ByteList` (`ByteList.rec`,
zero `WellFounded.fix`, zero `brecOn`). Used only if `hashChunkFast` exhausts
`fuel = 2^56 - 1` chunks (`> 2^70` bytes). -/
def hashByteLoop64 : ByteList → Nat → ByteList → Nat → List Digest64Words → Digest64Words
  | .nil, _, revChunk, chunkIdx, stack =>
    let ch := readChunkBlocks 128 (byteListReverse revChunk)
    finishChunk chunkIdx ch.len ch.blocks stack
  | .cons b rest, curLen, revChunk, chunkIdx, stack =>
    let revChunk' := .cons b revChunk
    let curLen' := curLen + 1
    match rest with
    | .nil =>
      let ch := readChunkBlocks 128 (byteListReverse revChunk')
      finishChunk chunkIdx ch.len ch.blocks stack
    | .cons _ _ =>
      if Nat.beq curLen' 16384 then
        let ch := readChunkBlocks 128 (byteListReverse revChunk')
        let leafCV := hashLeafChunk chunkIdx ch.len false ch.blocks
        let nextIdx := chunkIdx + 1
        let nextStack := mergeLoop64 64 nextIdx leafCV stack
        hashByteLoop64 rest 0 .nil nextIdx nextStack
      else
        hashByteLoop64 rest curLen' revChunk' chunkIdx stack

/-- Fast single-pass `128 B`/tick `B2M16` loop directly over `Wire.ByteList`
(structural on `fuel : Nat`), seamlessly falling back to `hashByteLoop64` at `fuel = 0`. -/
def hashChunkFast : Nat → ByteList → Nat → List Digest64Words → Digest64Words
  | 0, bs, chunkIdx, stack =>
    hashByteLoop64 bs 0 .nil chunkIdx stack
  | fuel + 1, bs, chunkIdx, stack =>
    let ch := readChunkBlocks 128 bs
    match ch.rest with
    | .nil => finishChunk chunkIdx ch.len ch.blocks stack
    | .cons _ _ =>
      let leafCV := hashLeafChunk chunkIdx ch.len false ch.blocks
      let nextIdx := chunkIdx + 1
      let nextStack := mergeLoop64 64 nextIdx leafCV stack
      hashChunkFast fuel ch.rest nextIdx nextStack

/-- `O(n)` linear-time `128 B`/tick pure `B2M16` digest words directly over `Wire.ByteList`. -/
def b2m16LinearByteListWords (bs : ByteList) : Digest64Words :=
  hashChunkFast linearChunkFuel bs 0 []

/-- `O(n)` linear-time `128 B`/tick pure `B2M16` 64-byte `ByteList` directly over `Wire.ByteList`. -/
def b2m16LinearByteList (bs : ByteList) : ByteList :=
  digest64WordsToByteList (b2m16LinearByteListWords bs)

/-- `O(n)` linear-time `128 B`/tick pure `B2M16` `Digest64` over `ByteArray`. -/
def b2m16LinearDigest (ba : ByteArray) : Digest64 :=
  digestOfDigest64Words (b2m16LinearByteListWords (byteListOfByteArray ba))

/-- `O(n)` linear-time `128 B`/tick pure `B2M16` 64-byte `ByteArray`. -/
def b2m16LinearBytes (ba : ByteArray) : ByteArray :=
  byteArrayOfByteList (b2m16LinearByteList (byteListOfByteArray ba))

/-- `O(n)` linear-time `128 B`/tick pure `B2M16` `Address` over `ByteArray`
(drop-in linear intrinsic twin of `Address.b2m16Pure` / `Address.admissionHash`). -/
def b2m16LinearAddress (ba : ByteArray) : Address :=
  ⟨b2m16LinearBytes ba⟩

/-! ## Section 5: 100% Unconditional Extensional Equivalence to `Cryptix.B2M16.root` & `Address.b2m16Pure` -/

private theorem byteListLen_eq_length :
    ∀ bs : ByteList, byteListLen bs = (byteListToUInt8List bs).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [byteListLen, byteListToUInt8List, List.length_cons, byteListLen_eq_length rest]

private theorem byteListToUInt8List_ofUInt8List :
    ∀ bs : List UInt8, byteListToUInt8List (byteListOfUInt8List bs) = bs
  | [] => rfl
  | b :: rest => by
    simp only [byteListOfUInt8List, byteListToUInt8List, byteListToUInt8List_ofUInt8List rest]
    congr 1; exact UInt8.ofNat_toNat

private theorem byteArrayOfByteList_ofByteArray (ba : ByteArray) :
    byteArrayOfByteList (byteListOfByteArray ba) = ba := by
  cases ba with
  | mk arr =>
    cases arr with
    | mk ls =>
      simp only [byteArrayOfByteList, byteListOfByteArray, byteListToUInt8List_ofUInt8List]

private theorem byteListToUInt8List_append :
    ∀ xs ys : ByteList,
      byteListToUInt8List (byteListAppend xs ys) =
        byteListToUInt8List xs ++ byteListToUInt8List ys
  | .nil, _ => rfl
  | .cons _ xs, ys => by
    simp only [byteListAppend, byteListToUInt8List, List.cons_append,
      byteListToUInt8List_append xs ys]

private theorem byteListAppend_assoc :
    ∀ xs ys zs : ByteList,
      byteListAppend (byteListAppend xs ys) zs = byteListAppend xs (byteListAppend ys zs)
  | .nil, _, _ => rfl
  | .cons x xs, ys, zs => by simp only [byteListAppend, byteListAppend_assoc xs ys zs]

private theorem byteListRevAppend_eq :
    ∀ xs acc : ByteList,
      byteListRevAppend xs acc = byteListAppend (byteListReverse xs) acc := by
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    have h1 := ih (.cons x acc)
    have h2 := ih (.cons x .nil)
    unfold byteListReverse at h2 ⊢
    simp only [byteListRevAppend]
    rw [h1, h2, byteListAppend_assoc]
    rfl

private theorem byteListAppend_nil_right :
    ∀ xs : ByteList, byteListAppend xs .nil = xs
  | .nil => rfl
  | .cons x xs => by simp only [byteListAppend, byteListAppend_nil_right xs]

private theorem byteListReverse_cons (b : Nat) (xs : ByteList) :
    byteListReverse (.cons b xs) = byteListAppend (byteListReverse xs) (.cons b .nil) := by
  unfold byteListReverse
  simp only [byteListRevAppend]
  exact byteListRevAppend_eq xs (.cons b .nil)

private theorem byteListLen_append :
    ∀ xs ys : ByteList, byteListLen (byteListAppend xs ys) = byteListLen xs + byteListLen ys
  | .nil, _ => by simp [byteListAppend, byteListLen]
  | .cons _ xs, ys => by
    simp only [byteListAppend, byteListLen, byteListLen_append xs ys]; omega

private theorem byteListLen_reverse :
    ∀ xs : ByteList, byteListLen (byteListReverse xs) = byteListLen xs
  | .nil => rfl
  | .cons b xs => by
    rw [byteListReverse_cons, byteListLen_append, byteListLen_reverse xs]
    simp only [byteListLen]

private theorem takeWord4_spec (bs : ByteList) :
    let ls := byteListToUInt8List bs
    (takeWord4 bs).word =
      (ls[0]?.getD 0).toNat +
        256 * ((ls[1]?.getD 0).toNat +
          256 * ((ls[2]?.getD 0).toNat + 256 * (ls[3]?.getD 0).toNat)) ∧
    (takeWord4 bs).count = min 4 ls.length ∧
    byteListToUInt8List (takeWord4 bs).rest = ls.drop 4 := by
  match bs with
  | .nil => simp [takeWord4, byteListToUInt8List]
  | .cons b0 .nil =>
    simp [takeWord4, byteListToUInt8List, UInt8.toNat_ofNat']; rfl
  | .cons b0 (.cons b1 .nil) =>
    simp [takeWord4, byteListToUInt8List, UInt8.toNat_ofNat']; rfl
  | .cons b0 (.cons b1 (.cons b2 .nil)) =>
    simp [takeWord4, byteListToUInt8List, UInt8.toNat_ofNat']; rfl
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    refine ⟨?_, ?_, rfl⟩
    · simp only [takeWord4, byteListToUInt8List, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_ofNat']; rfl
    · simp only [takeWord4, byteListToUInt8List, List.length_cons]; omega

private theorem byteOrZero_byteArrayOfByteList (xs : ByteList) (i : Nat) :
    byteOrZero (byteArrayOfByteList xs) i = (byteListToUInt8List xs)[i]?.getD 0 :=
  byteOrZero_mk (byteListToUInt8List xs) i

private theorem takeWord8_spec (bs : ByteList) :
    let ls := byteListToUInt8List bs
    (takeWord8 bs).word = (word64 (byteArrayOfByteList bs) 0).toNat ∧
    (takeWord8 bs).count = min 8 ls.length ∧
    byteListToUInt8List (takeWord8 bs).rest = ls.drop 8 := by
  unfold takeWord8
  have h0 := takeWord4_spec bs
  have h1 := takeWord4_spec (takeWord4 bs).rest
  dsimp only at h0 h1 ⊢
  rw [h0.2.2] at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [h0.1, h1.1, word64_toNat_eq]
    simp only [byteOrZero_byteArrayOfByteList, Nat.zero_add, List.getElem?_drop,
      Nat.add_zero, show (4 : Nat) + 1 = 5 from rfl, show (4 : Nat) + 2 = 6 from rfl,
      show (4 : Nat) + 3 = 7 from rfl]
    change _ + 4294967296 * _ = _
    omega
  · rw [h0.2.1, h1.2.1, List.length_drop]; omega
  · rw [h1.2.2, List.drop_drop]

private theorem word64_drop (bs : ByteList) (k : Nat) :
    ∀ bs' : ByteList, byteListToUInt8List bs' = (byteListToUInt8List bs).drop k →
      (word64 (byteArrayOfByteList bs') 0).toNat =
        (word64 (byteArrayOfByteList bs) k).toNat := by
  intro bs' hdrop
  rw [word64_toNat_eq, word64_toNat_eq]
  simp only [byteOrZero_byteArrayOfByteList, hdrop, List.getElem?_drop, Nat.zero_add, Nat.add_zero]

private theorem takeQuad32_spec (bs : ByteList) :
    let ba := byteArrayOfByteList bs
    (takeQuad32 bs).w0 = (word64 ba 0).toNat ∧
    (takeQuad32 bs).w1 = (word64 ba 8).toNat ∧
    (takeQuad32 bs).w2 = (word64 ba 16).toNat ∧
    (takeQuad32 bs).w3 = (word64 ba 24).toNat ∧
    (takeQuad32 bs).len = min 32 (byteListToUInt8List bs).length ∧
    byteListToUInt8List (takeQuad32 bs).rest = (byteListToUInt8List bs).drop 32 := by
  unfold takeQuad32
  have h0 := takeWord8_spec bs
  have h1 := takeWord8_spec (takeWord8 bs).rest
  have h2 := takeWord8_spec (takeWord8 (takeWord8 bs).rest).rest
  have h3 := takeWord8_spec (takeWord8 (takeWord8 (takeWord8 bs).rest).rest).rest
  dsimp only at h0 h1 h2 h3 ⊢
  have hd1 : byteListToUInt8List (takeWord8 bs).rest = (byteListToUInt8List bs).drop 8 := h0.2.2
  have hd2 : byteListToUInt8List (takeWord8 (takeWord8 bs).rest).rest =
      (byteListToUInt8List bs).drop 16 := by rw [h1.2.2, hd1, List.drop_drop]
  have hd3 : byteListToUInt8List (takeWord8 (takeWord8 (takeWord8 bs).rest).rest).rest =
      (byteListToUInt8List bs).drop 24 := by rw [h2.2.2, hd2, List.drop_drop]
  have hd4 : byteListToUInt8List (takeWord8 (takeWord8 (takeWord8 (takeWord8 bs).rest).rest).rest).rest =
      (byteListToUInt8List bs).drop 32 := by rw [h3.2.2, hd3, List.drop_drop]
  refine ⟨h0.1, h1.1.trans (word64_drop bs 8 _ hd1),
    h2.1.trans (word64_drop bs 16 _ hd2), h3.1.trans (word64_drop bs 24 _ hd3), ?_, hd4⟩
  rw [h0.2.1, h1.2.1, h2.2.1, h3.2.1, hd1, hd2, hd3]
  simp only [List.length_drop]; omega

/-- Exact specification of `takeBlock128`: extracts `bytesBlock (byteArrayOfByteList bs) 0`,
`min 128 (byteListLen bs)`, and `drop 128` in one pass. -/
theorem takeBlock128_spec (bs : ByteList) :
    (takeBlock128 bs).block = block128OfBlock (bytesBlock (byteArrayOfByteList bs) 0) ∧
    (takeBlock128 bs).len = min 128 (byteListToUInt8List bs).length ∧
    byteListToUInt8List (takeBlock128 bs).rest = (byteListToUInt8List bs).drop 128 := by
  unfold takeBlock128
  have q0 := takeQuad32_spec bs
  have q1 := takeQuad32_spec (takeQuad32 bs).rest
  have q2 := takeQuad32_spec (takeQuad32 (takeQuad32 bs).rest).rest
  have q3 := takeQuad32_spec (takeQuad32 (takeQuad32 (takeQuad32 bs).rest).rest).rest
  dsimp only at q0 q1 q2 q3 ⊢
  have hd1 : byteListToUInt8List (takeQuad32 bs).rest = (byteListToUInt8List bs).drop 32 := q0.2.2.2.2.2
  have hd2 : byteListToUInt8List (takeQuad32 (takeQuad32 bs).rest).rest =
      (byteListToUInt8List bs).drop 64 := by rw [q1.2.2.2.2.2, hd1, List.drop_drop]
  have hd3 : byteListToUInt8List (takeQuad32 (takeQuad32 (takeQuad32 bs).rest).rest).rest =
      (byteListToUInt8List bs).drop 96 := by rw [q2.2.2.2.2.2, hd2, List.drop_drop]
  have hd4 : byteListToUInt8List (takeQuad32 (takeQuad32 (takeQuad32 (takeQuad32 bs).rest).rest).rest).rest =
      (byteListToUInt8List bs).drop 128 := by rw [q3.2.2.2.2.2, hd3, List.drop_drop]
  have hw : ∀ (bs' : ByteList) (k off : Nat),
      byteListToUInt8List bs' = (byteListToUInt8List bs).drop k →
      (word64 (byteArrayOfByteList bs') off).toNat =
        (word64 (byteArrayOfByteList bs) (k + off)).toNat := by
    intro bs' k off hd
    rw [word64_toNat_eq, word64_toNat_eq]
    simp only [byteOrZero_byteArrayOfByteList, hd, List.getElem?_drop, Nat.add_assoc]
  refine ⟨?_, ?_, hd4⟩
  · unfold block128OfBlock bytesBlock
    simp only [Nat.zero_add]
    rw [q0.1, q0.2.1, q0.2.2.1, q0.2.2.2.1,
        q1.1, q1.2.1, q1.2.2.1, q1.2.2.2.1,
        q2.1, q2.2.1, q2.2.2.1, q2.2.2.2.1,
        q3.1, q3.2.1, q3.2.2.1, q3.2.2.2.1,
        hw _ 32 0 hd1, hw _ 32 8 hd1, hw _ 32 16 hd1, hw _ 32 24 hd1,
        hw _ 64 0 hd2, hw _ 64 8 hd2, hw _ 64 16 hd2, hw _ 64 24 hd2,
        hw _ 96 0 hd3, hw _ 96 8 hd3, hw _ 96 16 hd3, hw _ 96 24 hd3]
  · rw [q0.2.2.2.2.1, q1.2.2.2.2.1, q2.2.2.2.2.1, q3.2.2.2.2.1, hd1, hd2, hd3]
    simp only [List.length_drop]; omega

private theorem readChunkBlocks_len_rest :
    ∀ (rem : Nat) (bs : ByteList),
      (readChunkBlocks rem bs).len = min (128 * rem) (byteListToUInt8List bs).length ∧
      byteListToUInt8List (readChunkBlocks rem bs).rest =
        (byteListToUInt8List bs).drop (128 * rem)
  | 0, bs => by simp [readChunkBlocks]
  | rem + 1, .nil => by simp [readChunkBlocks, byteListToUInt8List]
  | rem + 1, .cons b rest => by
    unfold readChunkBlocks
    dsimp only
    have hb := takeBlock128_spec (.cons b rest)
    have ih := readChunkBlocks_len_rest rem (takeBlock128 (.cons b rest)).rest
    rw [hb.2.2] at ih
    refine ⟨?_, ?_⟩
    · rw [hb.2.1, ih.1, List.length_drop]; omega
    · rw [ih.2, List.drop_drop, show 128 + 128 * rem = 128 * (rem + 1) by omega]

private theorem readChunkBlocks_blocks_eq :
    ∀ (rem : Nat) (bs : ByteList) (full : ByteArray) (startOff : Nat),
      byteListToUInt8List bs = full.data.toList.drop startOff →
      ∀ (totalChunkLen : Nat),
        totalChunkLen = min (128 * rem) (byteListToUInt8List bs).length →
        (readChunkBlocks rem bs).blocks =
          if totalChunkLen = 0 then []
          else
            let chunk := full.extract startOff (startOff + totalChunkLen)
            (List.range ((totalChunkLen - 1) / 128 + 1)).map
              (fun i => block128OfBlock (bytesBlock chunk (128 * i))) := by
  intro rem
  induction rem with
  | zero =>
    intro bs full startOff _ totalChunkLen hlen
    simp only [Nat.mul_zero, Nat.zero_min] at hlen
    subst hlen; rfl
  | succ rem ih =>
    intro bs full startOff hdrop totalChunkLen hlen
    cases bs with
    | nil =>
      simp only [byteListToUInt8List, List.length_nil, Nat.min_zero] at hlen
      subst hlen; rfl
    | cons b rest =>
      have hne0 : totalChunkLen ≠ 0 := by
        simp only [byteListToUInt8List, List.length_cons] at hlen; omega
      simp only [hne0, ↓reduceIte]
      unfold readChunkBlocks
      dsimp only
      have hb := takeBlock128_spec (.cons b rest)
      have hdropRest : byteListToUInt8List (takeBlock128 (.cons b rest)).rest =
          full.data.toList.drop (startOff + 128) := by
        rw [hb.2.2, hdrop, List.drop_drop]
      have hbozChunk : ∀ (i : Nat), i < 128 →
          byteOrZero (byteArrayOfByteList (.cons b rest)) i =
            byteOrZero (full.extract startOff (startOff + totalChunkLen)) i := by
        intro i hi
        rw [byteOrZero_byteArrayOfByteList]
        unfold byteOrZero
        have hlenFull : full.size - startOff = (byteListToUInt8List (.cons b rest)).length := by
          rw [hdrop, List.length_drop, ByteArray.size, Array.length_toList]
        have hszExt : (full.extract startOff (startOff + totalChunkLen)).size = totalChunkLen := by
          rw [ByteArray.size_extract]; omega
        by_cases hlt : i < totalChunkLen
        · have hltBs : i < (byteListToUInt8List (.cons b rest)).length := by omega
          have hltFull : startOff + i < full.size := by omega
          have hltExt : i < (full.extract startOff (startOff + totalChunkLen)).size := by
            rw [hszExt]; exact hlt
          simp only [hltExt, ↓reduceDIte, List.getElem?_eq_getElem hltBs, Option.getD_some,
            ByteArray.getElem_extract]
          have hgetBs : (byteListToUInt8List (.cons b rest))[i]'hltBs =
              full.data.toList[startOff + i]'(by rw [Array.length_toList]; exact hltFull) := by
            have := congrArg (fun l => l[i]?) hdrop
            simp only [List.getElem?_drop, List.getElem?_eq_getElem hltBs,
              List.getElem?_eq_getElem (show startOff + i < full.data.toList.length by
                rw [Array.length_toList]; exact hltFull)] at this
            exact Option.some.inj this
          exact hgetBs
        · have hnotBs : ¬ i < (byteListToUInt8List (.cons b rest)).length := by omega
          have hnotExt : ¬ i < (full.extract startOff (startOff + totalChunkLen)).size := by
            rw [hszExt]; exact hlt
          simp only [hnotExt, ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_lt hnotBs),
            Option.getD_none]
      have hheadEq : (takeBlock128 (.cons b rest)).block =
          block128OfBlock (bytesBlock (full.extract startOff (startOff + totalChunkLen)) 0) := by
        rw [hb.1]
        have hwEq : ∀ off, off ≤ 120 →
            word64 (byteArrayOfByteList (.cons b rest)) off =
              word64 (full.extract startOff (startOff + totalChunkLen)) off := fun off hoff => by
          unfold word64
          rw [hbozChunk off (by omega), hbozChunk (off + 1) (by omega),
              hbozChunk (off + 2) (by omega), hbozChunk (off + 3) (by omega),
              hbozChunk (off + 4) (by omega), hbozChunk (off + 5) (by omega),
              hbozChunk (off + 6) (by omega), hbozChunk (off + 7) (by omega)]
        unfold block128OfBlock bytesBlock
        simp only [Nat.zero_add]
        rw [hwEq 0 (by omega), hwEq 8 (by omega), hwEq 16 (by omega), hwEq 24 (by omega),
            hwEq 32 (by omega), hwEq 40 (by omega), hwEq 48 (by omega), hwEq 56 (by omega),
            hwEq 64 (by omega), hwEq 72 (by omega), hwEq 80 (by omega), hwEq 88 (by omega),
            hwEq 96 (by omega), hwEq 104 (by omega), hwEq 112 (by omega), hwEq 120 (by omega)]
      let restLen := min (128 * rem) (byteListToUInt8List (takeBlock128 (.cons b rest)).rest).length
      have hrestLenEq : restLen = totalChunkLen - 128 := by
        dsimp only [restLen]; rw [hb.2.2, List.length_drop, hlen]; omega
      have htail := ih (takeBlock128 (.cons b rest)).rest full (startOff + 128) hdropRest restLen rfl
      rw [hheadEq, htail]
      by_cases hle128 : totalChunkLen ≤ 128
      · have hr0 : restLen = 0 := by omega
        have hdiv0 : (totalChunkLen - 1) / 128 = 0 := by omega
        simp [hr0, hdiv0, List.range_succ]
      · have hrPos : restLen ≠ 0 := by omega
        simp only [hrPos, ↓reduceIte]
        have hcnt : (totalChunkLen - 1) / 128 + 1 = ((restLen - 1) / 128 + 1) + 1 := by omega
        conv => rhs; rw [hcnt, List.range_succ_eq_map, List.map_cons, List.map_map]
        apply congrArg (List.cons (block128OfBlock (bytesBlock (full.extract startOff (startOff + totalChunkLen)) 0)))
        apply List.map_congr_left
        intro j _
        dsimp only [Function.comp]
        refine congrArg block128OfBlock ?_
        have hbozTail : ∀ off,
            byteOrZero (full.extract (startOff + 128) (startOff + 128 + restLen)) off =
              byteOrZero (full.extract startOff (startOff + totalChunkLen)) (128 + off) := fun off => by
          unfold byteOrZero
          have hlenFull : full.size - startOff = (byteListToUInt8List (.cons b rest)).length := by
            rw [hdrop, List.length_drop, ByteArray.size, Array.length_toList]
          have hsz1 : (full.extract (startOff + 128) (startOff + 128 + restLen)).size = restLen := by
            rw [ByteArray.size_extract]; omega
          have hsz2 : (full.extract startOff (startOff + totalChunkLen)).size = totalChunkLen := by
            rw [ByteArray.size_extract]; omega
          by_cases hoff : off < restLen
          · have h1 : off < (full.extract (startOff + 128) (startOff + 128 + restLen)).size := by
              rw [hsz1]; exact hoff
            have h2 : 128 + off < (full.extract startOff (startOff + totalChunkLen)).size := by
              rw [hsz2]; omega
            simp only [h1, h2, ↓reduceDIte, ByteArray.getElem_extract]
            simp only [Nat.add_assoc]
          · have h1 : ¬ off < (full.extract (startOff + 128) (startOff + 128 + restLen)).size := by
              rw [hsz1]; exact hoff
            have h2 : ¬ 128 + off < (full.extract startOff (startOff + totalChunkLen)).size := by
              rw [hsz2]; omega
            simp only [h1, h2, ↓reduceDIte]
        have hwTail : ∀ off,
            word64 (full.extract (startOff + 128) (startOff + 128 + restLen)) off =
              word64 (full.extract startOff (startOff + totalChunkLen)) (128 + off) := fun off => by
          unfold word64
          rw [hbozTail off, hbozTail (off + 1), hbozTail (off + 2), hbozTail (off + 3),
              hbozTail (off + 4), hbozTail (off + 5), hbozTail (off + 6), hbozTail (off + 7)]
          simp only [Nat.add_assoc]
        unfold bytesBlock
        rw [show 128 * (j + 1) = 128 + 128 * j by omega]
        simp only [hwTail]
        simp only [Nat.add_assoc]

private theorem addCounter_noCarry (tLo delta : UInt64) (h : ¬ tLo + delta < tLo) :
    addCounter tLo 0 delta = (tLo + delta, 0) := by
  unfold addCounter
  simp only [h, ↓reduceIte]

private theorem compressLeafBlocksLoop_eq (blockAt : Nat → Block) (totalLen : Nat)
    (htot : totalLen ≤ chunkSize) :
    ∀ (n startIdx : Nat) (h : Digest64),
      startIdx * 128 + n * 128 < totalLen →
      totalLen ≤ startIdx * 128 + n * 128 + 128 →
      compressLeafBlocksLoop (digest64WordsOfDigest h) (startIdx * 128) totalLen
        ((List.range (n + 1)).map (fun i => block128OfBlock (blockAt (startIdx + i)))) =
      digest64WordsOfDigest
        (let (hPre, tLoPre, tHiPre) :=
           chainBlocks h blockAt (startIdx * 128).toUInt64 0 startIdx n
         let (tLoF, tHiF) := addCounter tLoPre tHiPre (totalLen - (startIdx + n) * 128).toUInt64
         compress hPre (blockAt (startIdx + n)) tLoF tHiF true) := by
  intro n
  induction n with
  | zero =>
    intro startIdx h hlt hle
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      Nat.add_zero, compressLeafBlocksLoop, chainBlocks]
    have hsmall : startIdx * 128 < 2 ^ 64 := by unfold chunkSize at htot; omega
    have hfl : totalLen - startIdx * 128 < 2 ^ 64 := by unfold chunkSize at htot; omega
    have hsum : (startIdx * 128).toUInt64 + (totalLen - startIdx * 128).toUInt64 =
        totalLen.toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hfl,
          Nat.mod_eq_of_lt (by unfold chunkSize at htot; omega),
          Nat.mod_eq_of_lt (by unfold chunkSize at htot; omega)]
      omega
    have hnoCarry : ¬ ((startIdx * 128).toUInt64 + (totalLen - startIdx * 128).toUInt64 <
        (startIdx * 128).toUInt64) := by
      rw [hsum]
      intro hc
      have := UInt64.lt_iff_toNat_lt.mp hc
      simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at this
      rw [Nat.mod_eq_of_lt (by unfold chunkSize at htot; omega),
          Nat.mod_eq_of_lt hsmall] at this
      omega
    rw [addCounter_noCarry _ _ hnoCarry, hsum]
    dsimp only
    have htotEq : totalLen = totalLen.toUInt64.toNat := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']
      exact (Nat.mod_eq_of_lt (by unfold chunkSize at htot; omega)).symm
    have hcomp := compress64Nat_eq_compress h (blockAt startIdx) totalLen.toUInt64 0 true
    rw [← htotEq, show (0 : UInt64).toNat = 0 from rfl] at hcomp
    exact hcomp
  | succ n ih =>
    intro startIdx h hlt hle
    have hrange : (List.range (n + 2)).map (fun i => block128OfBlock (blockAt (startIdx + i))) =
        block128OfBlock (blockAt startIdx) ::
        block128OfBlock (blockAt (startIdx + 1)) ::
        (List.range n).map (fun i => block128OfBlock (blockAt (startIdx + (i + 2)))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map,
          List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp, Nat.add_assoc]
    have htailEq :
        block128OfBlock (blockAt (startIdx + 1)) ::
        (List.range n).map (fun i => block128OfBlock (blockAt (startIdx + (i + 2)))) =
        (List.range (n + 1)).map (fun i => block128OfBlock (blockAt (startIdx + 1 + i))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _; simp only [Function.comp, Nat.add_assoc, show 1 + (i + 1) = i + 2 by omega]
    rw [hrange, compressLeafBlocksLoop, htailEq]
    dsimp only
    have hnext : startIdx * 128 + 128 = (startIdx + 1) * 128 := by omega
    have hsmall : (startIdx + 1) * 128 < 2 ^ 64 := by unfold chunkSize at htot; omega
    have hnextU64 : (startIdx * 128).toUInt64 + 128 = ((startIdx + 1) * 128).toUInt64 := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat']
      rw [show (128 : UInt64).toNat = 128 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hnoCarry : ¬ ((startIdx * 128).toUInt64 + 128 < (startIdx * 128).toUInt64) := by
      rw [hnextU64]
      intro hc
      have := UInt64.lt_iff_toNat_lt.mp hc
      simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at this
      rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hnextNat : startIdx * 128 + 128 = ((startIdx + 1) * 128).toUInt64.toNat := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt hsmall]; omega
    have hstepComp := compress64Nat_eq_compress h (blockAt startIdx) ((startIdx + 1) * 128).toUInt64 0 false
    rw [← hnextNat, show (0 : UInt64).toNat = 0 from rfl] at hstepComp
    rw [hstepComp, hnext]
    have hrec := ih (startIdx + 1)
      (compress h (blockAt startIdx) ((startIdx + 1) * 128).toUInt64 0 false)
      (by omega) (by omega)
    rw [hrec]
    conv => rhs; unfold chainBlocks
    dsimp only
    rw [addCounter_noCarry _ _ hnoCarry, hnextU64]
    dsimp only
    rw [show startIdx + 1 + n = startIdx + (n + 1) by omega]

/-- Exact equivalence of `hashLeafChunk` on `readChunkBlocks 128 bs` to `Cryptix.B2M16.hashLeaf`. -/
theorem hashLeafChunk_readChunk_eq (bs : ByteList) (full : ByteArray) (chunkIdx : Nat)
    (isRoot : Bool)
    (hdrop : byteListToUInt8List bs = full.data.toList.drop (chunkIdx * chunkSize)) :
    let ch := readChunkBlocks 128 bs
    let start := chunkIdx * chunkSize
    let len := chunkLen full.size chunkIdx
    (chunkIdx = 0 ∨ start < full.size) →
    hashLeafChunk chunkIdx ch.len isRoot ch.blocks =
      digest64WordsOfDigest
        (hashLeaf (full.extract start (start + len)) chunkIdx.toUInt64 isRoot) := by
  intro ch start len hvalid
  have hlr := readChunkBlocks_len_rest 128 bs
  have hlenFull : full.size - start = (byteListToUInt8List bs).length := by
    rw [hdrop, List.length_drop, ByteArray.size, Array.length_toList]
  have hchLen : ch.len = len := by
    dsimp only [ch, len]
    unfold chunkLen
    dsimp only
    rw [hlr.1, ← hlenFull]
    have hcs : chunkSize = 16384 := rfl
    by_cases hz : full.size = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hstartLt : chunkIdx * chunkSize < full.size := by
        rcases hvalid with rfl | h
        · simp; omega
        · exact h
      split <;> omega
  have hblocks := readChunkBlocks_blocks_eq 128 bs full start hdrop ch.len hlr.1
  have hszChunk : (full.extract start (start + len)).size = len := by
    rw [ByteArray.size_extract]
    dsimp only [len]
    unfold chunkLen
    dsimp only
    have hcs : chunkSize = 16384 := rfl
    by_cases hz : full.size = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      split
      · omega
      · split <;> omega
  have hlenLe : len ≤ chunkSize := by
    dsimp only [len]
    unfold chunkLen
    dsimp only
    split
    · omega
    · split
      · omega
      · split <;> omega
  have hlenU32 : ch.len = (full.extract start (start + len)).size.toUInt32.toNat := by
    rw [hchLen, hszChunk]
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by unfold chunkSize at hlenLe; omega)).symm
  have hidxU64 : chunkIdx % mod64 = chunkIdx.toUInt64.toNat := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  have hinitEq : leafInit64Nat chunkIdx ch.len isRoot =
      digest64WordsOfDigest (initState512
        (leafSalt chunkIdx.toUInt64 (full.extract start (start + len)).size.toUInt32 isRoot)
        DomainTag.ixB2mLeaf.personal) := by
    rw [← leafInit64Nat_eq, ← hlenU32]
    unfold leafInit64Nat
    have hidxMod : Nat.mod chunkIdx mod64 = Nat.mod chunkIdx.toUInt64.toNat mod64 := by
      rw [← hidxU64]; exact (Nat.mod_mod chunkIdx mod64).symm
    rw [hidxMod]
  unfold hashLeafChunk hashLeaf hashWithSaltPersonal hashWithInit hashBlocksFrom
  dsimp only
  rw [hinitEq, hblocks, hchLen, hszChunk]
  by_cases hz : len = 0
  · rw [hz]
    simp only [↓reduceIte, compressLeafBlocksLoop]
    exact compress64Nat_eq_compress _ Block.zero 0 0 true
  · simp only [hz, ↓reduceIte]
    have hcomp := compressLeafBlocksLoop_eq
      (fun i => bytesBlock (full.extract start (start + len)) (128 * i)) len hlenLe
      ((len - 1) / 128) 0
      (initState512 (leafSalt chunkIdx.toUInt64 len.toUInt32 isRoot) DomainTag.ixB2mLeaf.personal)
      (by omega) (by omega)
    simp only [Nat.zero_mul, Nat.zero_add] at hcomp
    rw [← hszChunk] at hcomp ⊢
    rw [hszChunk] at hcomp ⊢
    have hmul : (len - 1) / 128 * 128 = 128 * ((len - 1) / 128) := Nat.mul_comm _ _
    rw [hmul] at hcomp
    exact hcomp

/-! ### Section 5a: Exact Fast-vs-Fallback Equivalence (`hashChunkFast = hashByteLoop64`) -/

private theorem takeWord4_append (a b : ByteList) (ha : 4 ≤ byteListLen a) :
    (takeWord4 (byteListAppend a b)).word = (takeWord4 a).word ∧
    (takeWord4 (byteListAppend a b)).count = (takeWord4 a).count ∧
    (takeWord4 (byteListAppend a b)).rest = byteListAppend (takeWord4 a).rest b ∧
    byteListLen (takeWord4 a).rest = byteListLen a - 4 := by
  match a with
  | .cons a0 (.cons a1 (.cons a2 (.cons a3 ar))) =>
    simp [byteListAppend, takeWord4, byteListLen]
  | .nil => simp [byteListLen] at ha
  | .cons _ .nil => simp [byteListLen] at ha
  | .cons _ (.cons _ .nil) => simp [byteListLen] at ha
  | .cons _ (.cons _ (.cons _ .nil)) => simp [byteListLen] at ha

private theorem takeWord8_append (a b : ByteList) (ha : 8 ≤ byteListLen a) :
    (takeWord8 (byteListAppend a b)).word = (takeWord8 a).word ∧
    (takeWord8 (byteListAppend a b)).count = (takeWord8 a).count ∧
    (takeWord8 (byteListAppend a b)).rest = byteListAppend (takeWord8 a).rest b ∧
    byteListLen (takeWord8 a).rest = byteListLen a - 8 := by
  unfold takeWord8
  dsimp only
  have t0 := takeWord4_append a b (by omega)
  have t1 := takeWord4_append (takeWord4 a).rest b (by omega)
  rw [t0.1, t0.2.1, t0.2.2.1, t1.1, t1.2.1, t1.2.2.1]
  exact ⟨rfl, rfl, rfl, by omega⟩

private theorem takeQuad32_append (a b : ByteList) (ha : 32 ≤ byteListLen a) :
    (takeQuad32 (byteListAppend a b)).w0 = (takeQuad32 a).w0 ∧
    (takeQuad32 (byteListAppend a b)).w1 = (takeQuad32 a).w1 ∧
    (takeQuad32 (byteListAppend a b)).w2 = (takeQuad32 a).w2 ∧
    (takeQuad32 (byteListAppend a b)).w3 = (takeQuad32 a).w3 ∧
    (takeQuad32 (byteListAppend a b)).len = (takeQuad32 a).len ∧
    (takeQuad32 (byteListAppend a b)).rest = byteListAppend (takeQuad32 a).rest b ∧
    byteListLen (takeQuad32 a).rest = byteListLen a - 32 := by
  unfold takeQuad32
  dsimp only
  have t0 := takeWord8_append a b (by omega)
  have t1 := takeWord8_append (takeWord8 a).rest b (by omega)
  have t2 := takeWord8_append (takeWord8 (takeWord8 a).rest).rest b (by omega)
  have t3 := takeWord8_append (takeWord8 (takeWord8 (takeWord8 a).rest).rest).rest b (by omega)
  rw [t0.1, t0.2.1, t0.2.2.1, t1.1, t1.2.1, t1.2.2.1,
      t2.1, t2.2.1, t2.2.2.1, t3.1, t3.2.1, t3.2.2.1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩

private theorem takeBlock128_append (a b : ByteList) (ha : 128 ≤ byteListLen a) :
    (takeBlock128 (byteListAppend a b)).block = (takeBlock128 a).block ∧
    (takeBlock128 (byteListAppend a b)).len = (takeBlock128 a).len ∧
    (takeBlock128 (byteListAppend a b)).rest = byteListAppend (takeBlock128 a).rest b ∧
    byteListLen (takeBlock128 a).rest = byteListLen a - 128 := by
  unfold takeBlock128
  dsimp only
  have q0 := takeQuad32_append a b (by omega)
  have q1 := takeQuad32_append (takeQuad32 a).rest b (by omega)
  have q2 := takeQuad32_append (takeQuad32 (takeQuad32 a).rest).rest b (by omega)
  have q3 := takeQuad32_append (takeQuad32 (takeQuad32 (takeQuad32 a).rest).rest).rest b (by omega)
  rw [q0.1, q0.2.1, q0.2.2.1, q0.2.2.2.1, q0.2.2.2.2.1, q0.2.2.2.2.2.1,
      q1.1, q1.2.1, q1.2.2.1, q1.2.2.2.1, q1.2.2.2.2.1, q1.2.2.2.2.2.1,
      q2.1, q2.2.1, q2.2.2.1, q2.2.2.2.1, q2.2.2.2.2.1, q2.2.2.2.2.2.1,
      q3.1, q3.2.1, q3.2.2.1, q3.2.2.2.1, q3.2.2.2.2.1, q3.2.2.2.2.2.1]
  exact ⟨rfl, rfl, rfl, by omega⟩

private theorem readChunkBlocks_append_exact :
    ∀ (k : Nat) (xs ys : ByteList),
      byteListLen xs = 128 * k →
      (readChunkBlocks k (byteListAppend xs ys)).rest = ys ∧
      (readChunkBlocks k (byteListAppend xs ys)).len = (readChunkBlocks k xs).len ∧
      (readChunkBlocks k (byteListAppend xs ys)).blocks = (readChunkBlocks k xs).blocks
  | 0, xs, ys, hx => by
    cases xs with
    | nil => simp [readChunkBlocks, byteListAppend]
    | cons _ _ => simp [byteListLen] at hx
  | k + 1, xs, ys, hx => by
    cases xs with
    | nil => simp [byteListLen] at hx
    | cons x0 xs0 =>
      have hb := takeBlock128_append (.cons x0 xs0) ys (by omega)
      have hrec := readChunkBlocks_append_exact k (takeBlock128 (.cons x0 xs0)).rest ys (by omega)
      unfold byteListAppend readChunkBlocks
      dsimp only
      change (readChunkBlocks k (takeBlock128 (byteListAppend (.cons x0 xs0) ys)).rest).rest = ys ∧
        (takeBlock128 (byteListAppend (.cons x0 xs0) ys)).len +
          (readChunkBlocks k (takeBlock128 (byteListAppend (.cons x0 xs0) ys)).rest).len =
          (takeBlock128 (.cons x0 xs0)).len + (readChunkBlocks k (takeBlock128 (.cons x0 xs0)).rest).len ∧
        (takeBlock128 (byteListAppend (.cons x0 xs0) ys)).block ::
          (readChunkBlocks k (takeBlock128 (byteListAppend (.cons x0 xs0) ys)).rest).blocks =
          (takeBlock128 (.cons x0 xs0)).block :: (readChunkBlocks k (takeBlock128 (.cons x0 xs0)).rest).blocks
      rw [hb.1, hb.2.1, hb.2.2.1, hrec.1, hrec.2.1, hrec.2.2]
      exact ⟨rfl, rfl, rfl⟩

private theorem hashByteLoop64_step :
    ∀ (bs rev : ByteList) (curLen chunkIdx : Nat) (stack : List Digest64Words),
      curLen = byteListLen rev →
      curLen < 16384 →
      let combined := byteListAppend (byteListReverse rev) bs
      let ch := readChunkBlocks 128 combined
      match ch.rest with
      | .nil =>
        hashByteLoop64 bs curLen rev chunkIdx stack =
          finishChunk chunkIdx ch.len ch.blocks stack
      | .cons _ _ =>
        hashByteLoop64 bs curLen rev chunkIdx stack =
          let leafCV := hashLeafChunk chunkIdx ch.len false ch.blocks
          let nextIdx := chunkIdx + 1
          let nextStack := mergeLoop64 64 nextIdx leafCV stack
          hashByteLoop64 ch.rest 0 .nil nextIdx nextStack := by
  intro bs
  induction bs with
  | nil =>
    intro rev curLen chunkIdx stack hlen hlt
    have hcomb : byteListAppend (byteListReverse rev) .nil = byteListReverse rev :=
      byteListAppend_nil_right _
    have hrestNil : (readChunkBlocks 128 (byteListReverse rev)).rest = .nil := by
      have hlr := readChunkBlocks_len_rest 128 (byteListReverse rev)
      have hlenRev : (byteListToUInt8List (byteListReverse rev)).length < 16384 := by
        rw [← byteListLen_eq_length, byteListLen_reverse]; omega
      have hdropNil : (byteListToUInt8List (byteListReverse rev)).drop (128 * 128) = [] :=
        List.drop_eq_nil_iff.mpr (by omega)
      rw [hdropNil] at hlr
      cases hr : (readChunkBlocks 128 (byteListReverse rev)).rest with
      | nil => rfl
      | cons _ _ => rw [hr] at hlr; simp [byteListToUInt8List] at hlr
    dsimp only
    rw [hcomb, hrestNil]
    rfl
  | cons b rest ih =>
    intro rev curLen chunkIdx stack hlen hlt
    cases rest with
    | nil =>
      have hcomb : byteListAppend (byteListReverse rev) (.cons b .nil) =
          byteListReverse (.cons b rev) := (byteListReverse_cons b rev).symm
      have hrestNil : (readChunkBlocks 128 (byteListReverse (.cons b rev))).rest = .nil := by
        have hlr := readChunkBlocks_len_rest 128 (byteListReverse (.cons b rev))
        have hlenRev : (byteListToUInt8List (byteListReverse (.cons b rev))).length ≤ 16384 := by
          rw [← byteListLen_eq_length, byteListLen_reverse, byteListLen]; omega
        have hdropNil : (byteListToUInt8List (byteListReverse (.cons b rev))).drop (128 * 128) = [] :=
          List.drop_eq_nil_iff.mpr (by omega)
        rw [hdropNil] at hlr
        cases hr : (readChunkBlocks 128 (byteListReverse (.cons b rev))).rest with
        | nil => rfl
        | cons _ _ => rw [hr] at hlr; simp [byteListToUInt8List] at hlr
      dsimp only
      rw [hcomb, hrestNil]
      rfl
    | cons c cs =>
      have hcombEq : byteListAppend (byteListReverse rev) (.cons b (.cons c cs)) =
          byteListAppend (byteListReverse (.cons b rev)) (.cons c cs) := by
        rw [byteListReverse_cons, byteListAppend_assoc]; rfl
      by_cases h16 : curLen + 1 = 16384
      · have hlenRev : byteListLen (byteListReverse (.cons b rev)) = 128 * 128 := by
          rw [byteListLen_reverse, byteListLen]; omega
        have hch := readChunkBlocks_append_exact 128 (byteListReverse (.cons b rev)) (.cons c cs) hlenRev
        have hstepL : hashByteLoop64 (.cons b (.cons c cs)) curLen rev chunkIdx stack =
            let ch := readChunkBlocks 128 (byteListReverse (.cons b rev))
            let leafCV := hashLeafChunk chunkIdx ch.len false ch.blocks
            let nextIdx := chunkIdx + 1
            let nextStack := mergeLoop64 64 nextIdx leafCV stack
            hashByteLoop64 (.cons c cs) 0 .nil nextIdx nextStack := by
          rw [hashByteLoop64]
          dsimp only
          rw [nat_beq_true h16]
          simp only [↓reduceIte]
        dsimp only
        rw [hcombEq, hch.1, hch.2.1, hch.2.2]
        exact hstepL
      · have hne : Nat.beq (curLen + 1) 16384 = false := nat_beq_false h16
        have hstepL : hashByteLoop64 (.cons b (.cons c cs)) curLen rev chunkIdx stack =
            hashByteLoop64 (.cons c cs) (curLen + 1) (.cons b rev) chunkIdx stack := by
          rw [hashByteLoop64]
          dsimp only
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep := ih (.cons b rev) (curLen + 1) chunkIdx stack
          (by simp [byteListLen, hlen]) (by omega)
        dsimp only at hstep ⊢
        rw [hcombEq, hstepL]
        exact hstep

/-- **Exact fast-vs-fallback equivalence:** for EVERY `fuel : Nat` and EVERY `bs : ByteList`,
`hashChunkFast fuel` produces the exact same result as `hashByteLoop64`. -/
theorem hashChunkFast_eq_hashByteLoop64 :
    ∀ (fuel : Nat) (bs : ByteList) (chunkIdx : Nat) (stack : List Digest64Words),
      hashChunkFast fuel bs chunkIdx stack = hashByteLoop64 bs 0 .nil chunkIdx stack
  | 0, _, _, _ => rfl
  | fuel + 1, bs, chunkIdx, stack => by
    have hstep := hashByteLoop64_step bs .nil 0 chunkIdx stack rfl (by decide)
    dsimp only [byteListReverse, byteListRevAppend, byteListAppend] at hstep
    unfold hashChunkFast
    dsimp only
    generalize hch : readChunkBlocks 128 bs = ch at hstep ⊢
    cases hrest : ch.rest with
    | nil =>
      rw [hrest] at hstep
      exact hstep.symm
    | cons c cs =>
      rw [hrest] at hstep
      rw [hstep]
      exact hashChunkFast_eq_hashByteLoop64 fuel (.cons c cs) _ _

/-! ### Section 5b: Exact Chunk-Streaming Equivalence to `Cryptix.B2M16.root` -/

private theorem hashByteLoop64_chunks_eq (full : ByteArray) :
    ∀ (bs : ByteList) (chunkIdx : Nat) (stack : List Digest64),
      byteListToUInt8List bs = full.data.toList.drop (chunkIdx * chunkSize) →
      (chunkIdx = 0 ∨ chunkIdx * chunkSize < full.size) →
      StackRep64 full chunkIdx stack →
      hashByteLoop64 bs 0 .nil chunkIdx (stack.map digest64WordsOfDigest) =
        digest64WordsOfDigest (b2m16NodeTree full 0 (chunkCount full.size) true) := by
  intro bs
  induction hlen : byteListLen bs using Nat.strongRecOn generalizing bs with
  | ind n ih =>
    intro chunkIdx stack hdrop hvalid hrep
    have hstep := hashByteLoop64_step bs .nil 0 chunkIdx (stack.map digest64WordsOfDigest)
      rfl (by decide)
    dsimp only [byteListReverse, byteListRevAppend, byteListAppend] at hstep
    have hlr := readChunkBlocks_len_rest 128 bs
    have hleafEq := hashLeafChunk_readChunk_eq bs full chunkIdx
    have hremLen : full.size - chunkIdx * chunkSize = (byteListToUInt8List bs).length := by
      rw [hdrop, List.length_drop, ByteArray.size, Array.length_toList]
    cases hrest : (readChunkBlocks 128 bs).rest with
    | nil =>
      rw [hrest] at hstep hlr
      simp only [byteListToUInt8List] at hlr
      have hle16 : (byteListToUInt8List bs).length ≤ 16384 :=
        List.drop_eq_nil_iff.mp hlr.2.symm
      have hcc : chunkCount full.size = chunkIdx + 1 := by
        unfold chunkCount chunkSize at *
        by_cases hz : full.size = 0
        · rcases hvalid with rfl | hgt
          · simp [hz]
          · omega
        · simp only [hz, ↓reduceIte]
          have hstartLt : chunkIdx * 16384 < full.size := by
            rcases hvalid with rfl | hgt
            · simp; omega
            · exact hgt
          omega
      rw [hstep, hcc]
      have hfin := StackRep64_finalize full chunkIdx stack hrep
      cases stack with
      | nil =>
        dsimp only at hfin
        subst hfin
        simp only [List.map_nil, finishChunk]
        have hl := hleafEq true hdrop hvalid
        rw [hl, b2m16NodeTree_one]
      | cons left rest =>
        dsimp only at hfin
        simp only [List.map_cons, finishChunk]
        have hl := hleafEq false hdrop hvalid
        rw [hl, ← b2m16NodeTree_one full chunkIdx false, finalizeStack64_map, hfin]
    | cons c cs =>
      rw [hrest] at hstep hlr
      have hdropNonEmpty : (byteListToUInt8List bs).drop 16384 ≠ [] := by
        rw [← hlr.2]; simp [byteListToUInt8List]
      have hgt16 : 16384 < (byteListToUInt8List bs).length := by
        by_cases hle : (byteListToUInt8List bs).length ≤ 16384
        · exact absurd (List.drop_eq_nil_iff.mpr hle) hdropNonEmpty
        · omega
      have hl := hleafEq false hdrop hvalid
      rw [hstep, hl, ← b2m16NodeTree_one full chunkIdx false, mergeLoop64_map]
      have hdropNext : byteListToUInt8List (.cons c cs) =
          full.data.toList.drop ((chunkIdx + 1) * chunkSize) := by
        rw [hlr.2, hdrop, List.drop_drop]
        have hidx : chunkIdx * chunkSize + 128 * 128 = (chunkIdx + 1) * chunkSize := by
          unfold chunkSize; omega
        rw [hidx]
      have hlenNext : byteListLen (.cons c cs) < n := by
        rw [← hlen, byteListLen_eq_length, byteListLen_eq_length, hlr.2, List.length_drop]
        omega
      have hvalidNext : (chunkIdx + 1) * chunkSize < full.size := by
        unfold chunkSize at *; omega
      exact ih (byteListLen (.cons c cs)) hlenNext (.cons c cs) rfl (chunkIdx + 1) _
        hdropNext (Or.inr hvalidNext) (StackRep64_push full chunkIdx stack hrep)

/-- **Headline Equivalence Theorem 1 (`Digest64Words`, unconditional on ALL `ByteList`):**
`b2m16LinearByteListWords bs` equals `digest64WordsOfDigest (Cryptix.B2M16.root (byteArrayOfByteList bs))`. -/
theorem b2m16LinearByteListWords_eq_root (bs : ByteList) :
    b2m16LinearByteListWords bs =
      digest64WordsOfDigest (Cryptix.B2M16.root (byteArrayOfByteList bs)) := by
  unfold b2m16LinearByteListWords
  rw [hashChunkFast_eq_hashByteLoop64, root_eq_b2m16NodeTree]
  have h := hashByteLoop64_chunks_eq (byteArrayOfByteList bs) bs 0 []
    (by simp [byteArrayOfByteList]) (Or.inl rfl) (StackRep64_zero _)
  simpa only [List.map_nil] using h

private theorem prependWord64LE_eq (w : UInt64) (rest : List UInt8) :
    prependWord64LE w.toNat (byteListOfUInt8List rest) =
      byteListOfUInt8List
        ([w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
          (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] ++ rest) := by
  have hw := w.toNat_lt
  unfold prependWord64LE prependWordLE Wire.splitWord4
  simp only [byteListOfUInt8List, List.cons_append, List.nil_append]
  have hb0 : Nat.mod (Nat.mod w.toNat mod32) 256 = w.toUInt8.toNat := by
    rw [UInt64.toNat_toUInt8]; change (w.toNat % 4294967296) % 256 = w.toNat % 256; omega
  have hb1 : Nat.mod (Nat.div (Nat.mod w.toNat mod32) 256) 256 = (w >>> 8).toUInt8.toNat := by
    rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, u64_byte_shift w 8 (by omega)]
    change ((w.toNat % 4294967296) / 256) % 256 = (w.toNat / 256) % 256; omega
  have hb2 : Nat.mod (Nat.div (Nat.div (Nat.mod w.toNat mod32) 256) 256) 256 = (w >>> 16).toUInt8.toNat := by
    rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, u64_byte_shift w 16 (by omega)]
    change (((w.toNat % 4294967296) / 256) / 256) % 256 = (w.toNat / 65536) % 256; omega
  have hb3 : Nat.mod (Nat.div (Nat.div (Nat.div (Nat.mod w.toNat mod32) 256) 256) 256) 256 = (w >>> 24).toUInt8.toNat := by
    rw [show (24 : UInt64) = UInt64.ofNat 24 from rfl, u64_byte_shift w 24 (by omega)]
    change ((((w.toNat % 4294967296) / 256) / 256) / 256) % 256 = (w.toNat / 16777216) % 256; omega
  have hb4 : Nat.mod (Nat.div w.toNat mod32) 256 = (w >>> 32).toUInt8.toNat := by
    rw [show (32 : UInt64) = UInt64.ofNat 32 from rfl, u64_byte_shift w 32 (by omega)]
    change (w.toNat / 4294967296) % 256 = (w.toNat / 4294967296) % 256; rfl
  have hb5 : Nat.mod (Nat.div (Nat.div w.toNat mod32) 256) 256 = (w >>> 40).toUInt8.toNat := by
    rw [show (40 : UInt64) = UInt64.ofNat 40 from rfl, u64_byte_shift w 40 (by omega)]
    change ((w.toNat / 4294967296) / 256) % 256 = (w.toNat / 1099511627776) % 256; omega
  have hb6 : Nat.mod (Nat.div (Nat.div (Nat.div w.toNat mod32) 256) 256) 256 = (w >>> 48).toUInt8.toNat := by
    rw [show (48 : UInt64) = UInt64.ofNat 48 from rfl, u64_byte_shift w 48 (by omega)]
    change (((w.toNat / 4294967296) / 256) / 256) % 256 = (w.toNat / 281474976710656) % 256; omega
  have hb7 : Nat.mod (Nat.div (Nat.div (Nat.div (Nat.div w.toNat mod32) 256) 256) 256) 256 = (w >>> 56).toUInt8.toNat := by
    rw [show (56 : UInt64) = UInt64.ofNat 56 from rfl, u64_byte_shift w 56 (by omega)]
    change ((((w.toNat / 4294967296) / 256) / 256) / 256) % 256 = (w.toNat / 72057594037927936) % 256; omega
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

private theorem digest64_toBytes_toList (d : Digest64) :
    d.toBytes.data.toList =
      [d.w0.toUInt8, (d.w0 >>> 8).toUInt8, (d.w0 >>> 16).toUInt8, (d.w0 >>> 24).toUInt8,
       (d.w0 >>> 32).toUInt8, (d.w0 >>> 40).toUInt8, (d.w0 >>> 48).toUInt8, (d.w0 >>> 56).toUInt8] ++
      [d.w1.toUInt8, (d.w1 >>> 8).toUInt8, (d.w1 >>> 16).toUInt8, (d.w1 >>> 24).toUInt8,
       (d.w1 >>> 32).toUInt8, (d.w1 >>> 40).toUInt8, (d.w1 >>> 48).toUInt8, (d.w1 >>> 56).toUInt8] ++
      [d.w2.toUInt8, (d.w2 >>> 8).toUInt8, (d.w2 >>> 16).toUInt8, (d.w2 >>> 24).toUInt8,
       (d.w2 >>> 32).toUInt8, (d.w2 >>> 40).toUInt8, (d.w2 >>> 48).toUInt8, (d.w2 >>> 56).toUInt8] ++
      [d.w3.toUInt8, (d.w3 >>> 8).toUInt8, (d.w3 >>> 16).toUInt8, (d.w3 >>> 24).toUInt8,
       (d.w3 >>> 32).toUInt8, (d.w3 >>> 40).toUInt8, (d.w3 >>> 48).toUInt8, (d.w3 >>> 56).toUInt8] ++
      [d.w4.toUInt8, (d.w4 >>> 8).toUInt8, (d.w4 >>> 16).toUInt8, (d.w4 >>> 24).toUInt8,
       (d.w4 >>> 32).toUInt8, (d.w4 >>> 40).toUInt8, (d.w4 >>> 48).toUInt8, (d.w4 >>> 56).toUInt8] ++
      [d.w5.toUInt8, (d.w5 >>> 8).toUInt8, (d.w5 >>> 16).toUInt8, (d.w5 >>> 24).toUInt8,
       (d.w5 >>> 32).toUInt8, (d.w5 >>> 40).toUInt8, (d.w5 >>> 48).toUInt8, (d.w5 >>> 56).toUInt8] ++
      [d.w6.toUInt8, (d.w6 >>> 8).toUInt8, (d.w6 >>> 16).toUInt8, (d.w6 >>> 24).toUInt8,
       (d.w6 >>> 32).toUInt8, (d.w6 >>> 40).toUInt8, (d.w6 >>> 48).toUInt8, (d.w6 >>> 56).toUInt8] ++
      [d.w7.toUInt8, (d.w7 >>> 8).toUInt8, (d.w7 >>> 16).toUInt8, (d.w7 >>> 24).toUInt8,
       (d.w7 >>> 32).toUInt8, (d.w7 >>> 40).toUInt8, (d.w7 >>> 48).toUInt8, (d.w7 >>> 56).toUInt8] := by
  have he : ByteArray.emptyWithCapacity 64 = ⟨#[]⟩ := by decide
  simp [Digest64.toBytes, he, pushWord64, ByteArray.push]

theorem digest64WordsToByteList_ofDigest (d : Digest64) :
    digest64WordsToByteList (digest64WordsOfDigest d) = byteListOfUInt8List d.toBytes.data.toList := by
  unfold digest64WordsToByteList prependDigest64Words digest64WordsOfDigest
  rw [digest64_toBytes_toList]
  have hnil : ByteList.nil = byteListOfUInt8List [] := rfl
  rw [hnil, prependWord64LE_eq, prependWord64LE_eq, prependWord64LE_eq, prependWord64LE_eq,
      prependWord64LE_eq, prependWord64LE_eq, prependWord64LE_eq, prependWord64LE_eq]
  simp only [List.append_nil, List.append_assoc]

/-- **Headline Equivalence Theorem 2 (`ByteList` → `ByteArray`):**
`byteArrayOfByteList (b2m16LinearByteList bs) = (Cryptix.B2M16.root (byteArrayOfByteList bs)).toBytes`. -/
theorem b2m16LinearByteList_eq_root (bs : ByteList) :
    byteArrayOfByteList (b2m16LinearByteList bs) =
      (Cryptix.B2M16.root (byteArrayOfByteList bs)).toBytes := by
  unfold b2m16LinearByteList
  rw [b2m16LinearByteListWords_eq_root, digest64WordsToByteList_ofDigest]
  exact byteArrayOfByteList_ofByteArray (Cryptix.B2M16.root (byteArrayOfByteList bs)).toBytes

/-- **Headline Equivalence Theorem 3 (`Cryptix.B2M16.root`):**
`b2m16LinearDigest ba = Cryptix.B2M16.root ba` unconditionally for ALL `ba : ByteArray`. -/
theorem b2m16LinearDigest_eq_root (ba : ByteArray) :
    b2m16LinearDigest ba = Cryptix.B2M16.root ba := by
  unfold b2m16LinearDigest
  rw [b2m16LinearByteListWords_eq_root, byteArrayOfByteList_ofByteArray,
      digestOfDigest64Words_digest64WordsOfDigest]

/-- **Headline Equivalence Theorem 4 (`b2m16Linear_eq_b2m16Pure`):**
The `IxVM` linear intrinsic computes the exact `64 B` `Address.b2m16Pure` bit-for-bit
for ALL `ba : ByteArray`. -/
theorem b2m16Linear_eq_b2m16Pure (ba : ByteArray) :
    b2m16LinearAddress ba = Address.b2m16Pure ba := by
  unfold b2m16LinearAddress b2m16LinearBytes Address.b2m16Pure
  rw [b2m16LinearByteList_eq_root, byteArrayOfByteList_ofByteArray]

/-- **Corollary (`Address.admissionHash`):**
`b2m16LinearAddress ba = Address.admissionHash ba` (zero `@[implemented_by]`). -/
theorem b2m16Linear_eq_admissionHash (ba : ByteArray) :
    b2m16LinearAddress ba = Address.admissionHash ba :=
  b2m16Linear_eq_b2m16Pure ba

/-- Every `b2m16LinearAddress` has exact width `64` bytes. -/
theorem b2m16LinearAddress_size (ba : ByteArray) :
    (b2m16LinearAddress ba).hash.size = 64 := by
  rw [b2m16Linear_eq_b2m16Pure]
  exact Address.b2m16Pure_size ba

/-! ## Section 6: Domain-Separated `IxB2mLeaf`/`IxB2mNode` Chunking Invariance -/

/-- Single-chunk (`≤ 16,384` B) `b2m16LinearDigest` reduces directly to `IxB2mLeaf` with `isRoot = true`. -/
theorem b2m16Linear_single_chunk (ba : ByteArray) (hlen : ba.size ≤ chunkSize) :
    b2m16LinearDigest ba = hashLeaf ba 0 true := by
  rw [b2m16LinearDigest_eq_root, root_eq_b2m16NodeTree]
  have hcc : chunkCount ba.size = 1 := by
    unfold chunkCount chunkSize at *; by_cases hz : ba.size = 0 <;> simp [hz]; omega
  have hcl : chunkLen ba.size 0 = ba.size := by
    unfold chunkLen chunkSize at *
    by_cases hz : ba.size = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      by_cases hfull : 16384 ≤ ba.size
      · simp [hfull]; omega
      · simp [hfull, show 0 < ba.size by omega]
  have hext : ba.extract 0 ba.size = ba := by
    cases ba; simp [ByteArray.extract, ByteArray.copySlice, ByteArray.size]
  rw [hcc, b2m16NodeTree_one, Nat.zero_mul, Nat.zero_add, hcl, hext,
      show Nat.toUInt64 0 = (0 : UInt64) from rfl]

/-- **Chunking Invariance Theorem (`b2m16Linear_chunk_split_invariance`):**
For any `k < 64`, `left : ByteArray` of exact length `2^k * 16,384` bytes (`2^k` full chunks),
and `right : ByteArray` with `0 < right.size ≤ 2^k * 16,384` bytes (`1..2^k` chunks),
`b2m16LinearDigest (left ++ right)` equals the domain-separated `IxB2mNode` merge of the
left `2^k`-chunk subtree and the right subtree rooted at chunk index `2^k`. -/
theorem b2m16Linear_chunk_split_invariance (left right : ByteArray) (k : Nat)
    (hk : k < 64) (hL : left.size = 2 ^ k * chunkSize)
    (hRpos : 0 < right.size) (hRle : right.size ≤ 2 ^ k * chunkSize) :
    b2m16LinearDigest (left ++ right) =
      hashNode (b2m16NodeTree (left ++ right) 0 (2 ^ k) false)
               (b2m16NodeTree (left ++ right) (2 ^ k) (chunkCount right.size) false) true := by
  rw [b2m16LinearDigest_eq_root, root_eq_b2m16NodeTree]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsz : (left ++ right).size = 2 ^ k * chunkSize + right.size := by
    rw [ByteArray.size_append, hL]
  have hcc : chunkCount (left ++ right).size = 2 ^ k + chunkCount right.size := by
    rw [hsz]
    unfold chunkCount chunkSize at *
    have hne1 : 2 ^ k * 16384 + right.size ≠ 0 := by omega
    have hne2 : right.size ≠ 0 := by omega
    simp only [hne1, hne2, ↓reduceIte]
    have hsub : 2 ^ k * 16384 + right.size + 16384 - 1 = (right.size + 16384 - 1) + 2 ^ k * 16384 := by omega
    rw [hsub, Nat.add_mul_div_right _ _ (by decide : 0 < 16384), Nat.add_comm]
  have hr1 : 1 ≤ chunkCount right.size := by
    unfold chunkCount chunkSize; split <;> omega
  have hr2 : chunkCount right.size ≤ 2 ^ k := by
    unfold chunkCount chunkSize at *
    simp only [show right.size ≠ 0 by omega, ↓reduceIte]
    have hlt : right.size + 16384 - 1 < (2 ^ k + 1) * 16384 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hdiv : (right.size + 16384 - 1) / 16384 < 2 ^ k + 1 := by
      rw [Nat.mul_comm] at hlt
      exact Nat.div_lt_of_lt_mul hlt
    omega
  rw [hcc]
  have hsp := b2m16NodeTree_split_lt64 (left ++ right) 0 k (chunkCount right.size) true hk hr1 hr2
  rw [Nat.zero_add] at hsp
  exact hsp

/-! ## Section 7: Exact `128 B`/Tick Linear `IxCC.Fir.run` Depth & Amortized Compression Bounds -/

/-- Exact `IxCC.Fir.run` call-depth cost of `mergeLoop64 cap t cv stack`. -/
def mergeLoop64FirDepth : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | _ + 1, _, 0 => 1
  | cap + 1, t, stackLen + 1 =>
    if Nat.beq (Nat.mod t 2) 0 then
      1 + max 4 (mergeLoop64FirDepth cap (Nat.div t 2) stackLen)
    else 1

theorem mergeLoop64FirDepth_le :
    ∀ (cap t stackLen : Nat), mergeLoop64FirDepth cap t stackLen ≤ cap + 5
  | 0, _, _ => by simp [mergeLoop64FirDepth]
  | _ + 1, _, 0 => by simp [mergeLoop64FirDepth]
  | cap + 1, t, stackLen + 1 => by
    simp only [mergeLoop64FirDepth]
    split
    · have ih := mergeLoop64FirDepth_le cap (Nat.div t 2) stackLen; omega
    · omega

/-- Exact `IxCC.Fir.run` call-depth cost of `readChunkBlocks rem bs`. -/
def readChunkBlocksFirDepth : Nat → ByteList → Nat
  | 0, _ => 1
  | _ + 1, .nil => 1
  | rem + 1, .cons b rest =>
    1 + max 4 (readChunkBlocksFirDepth rem (takeBlock128 (.cons b rest)).rest)

theorem readChunkBlocksFirDepth_le :
    ∀ (rem : Nat) (bs : ByteList), readChunkBlocksFirDepth rem bs ≤ rem + 5
  | 0, _ => by simp [readChunkBlocksFirDepth]
  | _ + 1, .nil => by simp [readChunkBlocksFirDepth]
  | rem + 1, .cons b rest => by
    simp only [readChunkBlocksFirDepth]
    have ih := readChunkBlocksFirDepth_le rem (takeBlock128 (.cons b rest)).rest
    omega

/-- Exact `IxCC.Fir.run` call-depth cost of `compressLeafBlocksLoop` on `nBlocks` blocks. -/
def compressLeafBlocksFirDepth : Nat → Nat
  | 0 => 1 + 3
  | 1 => 1 + 3
  | n + 2 => 1 + max 3 (compressLeafBlocksFirDepth (n + 1))

theorem compressLeafBlocksFirDepth_le :
    ∀ n : Nat, compressLeafBlocksFirDepth n ≤ n + 4
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    simp only [compressLeafBlocksFirDepth]
    have ih := compressLeafBlocksFirDepth_le (n + 1)
    omega

/-- Exact `IxCC.Fir.run` call-depth cost of `finishChunk` on `nBlocks ≤ 128` and `stackLen`. -/
def finishChunkFirDepth (nBlocks stackLen : Nat) : Nat :=
  match stackLen with
  | 0 => 1 + (1 + max 1 (compressLeafBlocksFirDepth nBlocks))
  | restLen + 1 => 1 + max (1 + max 1 (compressLeafBlocksFirDepth nBlocks)) (restLen + 5)

theorem finishChunkFirDepth_le (nBlocks stackLen : Nat) (hb : nBlocks ≤ 128) :
    finishChunkFirDepth nBlocks stackLen ≤ max 134 (stackLen + 5) := by
  have hc := compressLeafBlocksFirDepth_le nBlocks
  cases stackLen <;> simp [finishChunkFirDepth] <;> omega

/-- Exact `IxCC.Fir.run` call-depth cost of `hashByteLoop64` fallback. -/
def hashByteLoop64FirDepth : ByteList → Nat → Nat → Nat → Nat
  | .nil, _, _, stackLen =>
    1 + max 133 (finishChunkFirDepth 128 stackLen)
  | .cons _ .nil, _, _, stackLen =>
    1 + max 133 (finishChunkFirDepth 128 stackLen)
  | .cons _ (.cons c cs), curLen, chunkIdx, stackLen =>
    if Nat.beq (curLen + 1) 16384 then
      let nextIdx := chunkIdx + 1
      let nextStackLen := popcount (nextIdx % mod64) + nextIdx / mod64
      1 + max 134 (max (mergeLoop64FirDepth 64 nextIdx stackLen)
        (hashByteLoop64FirDepth (.cons c cs) 0 nextIdx nextStackLen))
    else
      1 + hashByteLoop64FirDepth (.cons c cs) (curLen + 1) chunkIdx stackLen

/-- Exact `IxCC.Fir.run` call-depth cost of `hashChunkFast` on `bs` (`128 B`/inner tick,
`16,384 B`/outer chunk tick). -/
def hashChunkFastFirDepth : Nat → ByteList → Nat → Nat → Nat
  | 0, bs, chunkIdx, stackLen =>
    1 + hashByteLoop64FirDepth bs 0 chunkIdx stackLen
  | fuel + 1, bs, chunkIdx, stackLen =>
    let ch := readChunkBlocks 128 bs
    match ch.rest with
    | .nil => 1 + max (readChunkBlocksFirDepth 128 bs) (finishChunkFirDepth ch.blocks.length stackLen)
    | .cons _ _ =>
      let nextIdx := chunkIdx + 1
      let nextStackLen := popcount (nextIdx % mod64) + nextIdx / mod64
      1 + max (readChunkBlocksFirDepth 128 bs)
        (max (1 + max 1 (compressLeafBlocksFirDepth ch.blocks.length))
          (max (mergeLoop64FirDepth 64 nextIdx stackLen)
            (hashChunkFastFirDepth fuel ch.rest nextIdx nextStackLen)))

/-- Exact `IxCC.Fir.run` call-depth cost of `b2m16LinearByteListWords bs`. -/
def b2m16LinearByteListWordsFirDepth (bs : ByteList) : Nat :=
  1 + hashChunkFastFirDepth linearChunkFuel bs 0 0

/-- Exact `IxCC.Fir.run` call-depth cost of `b2m16LinearByteList bs`. -/
def b2m16LinearByteListFirDepth (bs : ByteList) : Nat :=
  1 + max (b2m16LinearByteListWordsFirDepth bs) 5

private theorem readChunkBlocks_blocks_length_le :
    ∀ (rem : Nat) (bs : ByteList), (readChunkBlocks rem bs).blocks.length ≤ rem
  | 0, _ => by simp [readChunkBlocks]
  | _ + 1, .nil => by simp [readChunkBlocks]
  | rem + 1, .cons b rest => by
    simp only [readChunkBlocks, List.length_cons]
    have ih := readChunkBlocks_blocks_length_le rem (takeBlock128 (.cons b rest)).rest
    omega

private theorem max_le_of_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  omega

private theorem hashChunkFastFirDepth_fast_bound :
    ∀ (fuel : Nat) (bs : ByteList) (chunkIdx stackLen : Nat),
      byteListLen bs ≤ 16384 * fuel →
      stackLen ≤ 64 →
      chunkIdx + byteListLen bs / 16384 + 1 < mod64 →
      hashChunkFastFirDepth fuel bs chunkIdx stackLen ≤
        byteListLen bs / 16384 + 138
  | 0, bs, _, stackLen, hle, hst, _ => by
    have h0 : byteListLen bs = 0 := by omega
    cases bs with
    | nil =>
      simp only [hashChunkFastFirDepth, hashByteLoop64FirDepth, byteListLen]
      have hf := finishChunkFirDepth_le 128 stackLen (by omega)
      omega
    | cons _ _ => simp [byteListLen] at h0
  | fuel + 1, bs, chunkIdx, stackLen, hle, hst, hmod => by
    unfold hashChunkFastFirDepth
    dsimp only
    have hlr := readChunkBlocks_len_rest 128 bs
    have hbl := readChunkBlocks_blocks_length_le 128 bs
    have hrd := readChunkBlocksFirDepth_le 128 bs
    generalize hch : readChunkBlocks 128 bs = ch at hlr hbl ⊢
    cases hrest : ch.rest with
    | nil =>
      dsimp only
      have hf := finishChunkFirDepth_le ch.blocks.length stackLen hbl
      have h1 : max (readChunkBlocksFirDepth 128 bs)
          (finishChunkFirDepth ch.blocks.length stackLen) ≤ 134 :=
        max_le_of_le (by omega) (by omega)
      omega
    | cons c cs =>
      dsimp only
      rw [hrest] at hlr
      have hlenRest : byteListLen (.cons c cs) = byteListLen bs - 16384 := by
        rw [byteListLen_eq_length, hlr.2, List.length_drop, ← byteListLen_eq_length]
      have hgt16 : 16384 < byteListLen bs := by
        have hpos : 0 < byteListLen (.cons c cs) := by simp [byteListLen]
        omega
      have hnextMod : chunkIdx + 1 < mod64 := by omega
      have hnextSt : popcount ((chunkIdx + 1) % mod64) + (chunkIdx + 1) / mod64 ≤ 64 := by
        rw [Nat.mod_eq_of_lt hnextMod, Nat.div_eq_of_lt hnextMod, Nat.add_zero]
        exact popcount_le_of_lt_pow 64 (chunkIdx + 1) hnextMod
      have ih := hashChunkFastFirDepth_fast_bound fuel (.cons c cs) (chunkIdx + 1)
        (popcount ((chunkIdx + 1) % mod64) + (chunkIdx + 1) / mod64)
        (by omega) hnextSt (by omega)
      rw [hlenRest] at ih
      have hc := compressLeafBlocksFirDepth_le ch.blocks.length
      have hm := mergeLoop64FirDepth_le 64 (chunkIdx + 1) stackLen
      have hdivStep : (byteListLen bs - 16384) / 16384 + 1 = byteListLen bs / 16384 := by omega
      have h3 : max (mergeLoop64FirDepth 64 (chunkIdx + 1) stackLen)
          (hashChunkFastFirDepth fuel (.cons c cs) (chunkIdx + 1)
            (popcount ((chunkIdx + 1) % mod64) + (chunkIdx + 1) / mod64)) ≤
          (byteListLen bs - 16384) / 16384 + 138 := max_le_of_le (by omega) ih
      have h2 : max (1 + max 1 (compressLeafBlocksFirDepth ch.blocks.length)) _ ≤
          (byteListLen bs - 16384) / 16384 + 138 := max_le_of_le (by omega) h3
      have h1 : max (readChunkBlocksFirDepth 128 bs) _ ≤
          (byteListLen bs - 16384) / 16384 + 138 := max_le_of_le (by omega) h2
      omega

/-- **Headline `128 B`/Tick Fir-Tick Bound Theorem 1 (`b2m16LinearByteListWords`):**
For EVERY `d' < 2^56` and EVERY `bs : ByteList` with `byteListLen bs ≤ 128 * (d' + 1)`
(**`128 B`/tick**!), the exact `IxCC.Fir.run` call depth satisfies:
`b2m16LinearByteListWordsFirDepth bs ≤ (0 + 1) * (d' + 1) + 140`
(strictly sharper than `(bindSlope = 63, bindSlack = 256)`!). -/
theorem b2m16LinearByteListWords_firDepth_128B_per_tick (d' : Nat) (bs : ByteList)
    (hlen : byteListLen bs ≤ 128 * (d' + 1)) (hd' : d' < 2 ^ 56) :
    b2m16LinearByteListWordsFirDepth bs ≤ (0 + 1) * (d' + 1) + 140 := by
  unfold b2m16LinearByteListWordsFirDepth
  have hb := hashChunkFastFirDepth_fast_bound linearChunkFuel bs 0 0
    (by unfold linearChunkFuel; omega) (by omega) (by unfold mod64; omega)
  omega

/-- **Headline `128 B`/Tick Fir-Tick Bound Theorem 2 (`b2m16LinearByteList`):**
For EVERY `d' < 2^56` and EVERY `bs : ByteList` with `byteListLen bs ≤ 128 * (d' + 1)`,
`b2m16LinearByteListFirDepth bs ≤ (0 + 1) * (d' + 1) + 141`. -/
theorem b2m16LinearByteList_firDepth_128B_per_tick (d' : Nat) (bs : ByteList)
    (hlen : byteListLen bs ≤ 128 * (d' + 1)) (hd' : d' < 2 ^ 56) :
    b2m16LinearByteListFirDepth bs ≤ (0 + 1) * (d' + 1) + 141 := by
  unfold b2m16LinearByteListFirDepth
  have h := b2m16LinearByteListWords_firDepth_128B_per_tick d' bs hlen hd'
  omega

/-- Corollary discharging `(bindSlope = 63, bindSlack = 256)` at `128 B`/tick. -/
theorem b2m16LinearByteList_firDepth_63_256 (d' : Nat) (bs : ByteList)
    (hlen : byteListLen bs ≤ 128 * (d' + 1)) (hd' : d' < 2 ^ 56) :
    b2m16LinearByteListFirDepth bs ≤ (63 + 1) * (d' + 1) + 256 := by
  have h := b2m16LinearByteList_firDepth_128B_per_tick d' bs hlen hd'
  omega

/-! ### Amortized Linear Compression Count Bound (`128 B`/compression) -/

/-- Exact `(merges, newStackLen)` performed by `mergeLoop64 cap t cv stack`. -/
def mergeLoop64Merges : Nat → Nat → Nat → Nat × Nat
  | 0, _, stackLen => (0, stackLen + 1)
  | _ + 1, _, 0 => (0, 1)
  | cap + 1, t, stackLen + 1 =>
    if Nat.beq (Nat.mod t 2) 0 then
      let (m, s') := mergeLoop64Merges cap (Nat.div t 2) stackLen
      (m + 1, s')
    else (0, stackLen + 2)

/-- Potential conservation law: `merges + newStackLen = oldStackLen + 1`. -/
theorem mergeLoop64Merges_potential :
    ∀ (cap t stackLen : Nat),
      (mergeLoop64Merges cap t stackLen).1 + (mergeLoop64Merges cap t stackLen).2 = stackLen + 1
  | 0, _, _ => by simp [mergeLoop64Merges]
  | _ + 1, _, 0 => by simp [mergeLoop64Merges]
  | cap + 1, t, stackLen + 1 => by
    simp only [mergeLoop64Merges]
    split
    · have ih := mergeLoop64Merges_potential cap (Nat.div t 2) stackLen; omega
    · omega

/-- Exact total `compress64Nat` calls performed by `hashChunkFast` on inputs within `fuel`. -/
def totalCompressions64 : Nat → ByteList → Nat → Nat → Nat
  | 0, bs, _, stackLen => 1 + (byteListLen bs + 127) / 128 + stackLen
  | fuel + 1, bs, chunkIdx, stackLen =>
    let ch := readChunkBlocks 128 bs
    let leafComps := max 1 ch.blocks.length
    match ch.rest with
    | .nil => leafComps + stackLen
    | .cons _ _ =>
      let (m, s') := mergeLoop64Merges 64 (chunkIdx + 1) stackLen
      leafComps + m + totalCompressions64 fuel ch.rest (chunkIdx + 1) s'

private theorem totalCompressions64_le_aux :
    ∀ (fuel : Nat) (bs : ByteList) (chunkIdx stackLen : Nat),
      totalCompressions64 fuel bs chunkIdx stackLen ≤
        2 * ((byteListLen bs + 127) / 128) + stackLen + 2
  | 0, bs, _, stackLen => by
    simp only [totalCompressions64]; omega
  | fuel + 1, bs, chunkIdx, stackLen => by
    unfold totalCompressions64
    dsimp only
    have hlr := readChunkBlocks_len_rest 128 bs
    have hbl := readChunkBlocks_blocks_length_le 128 bs
    generalize hch : readChunkBlocks 128 bs = ch at hlr hbl ⊢
    cases hrest : ch.rest with
    | nil =>
      dsimp only
      have hblocksLe : ch.blocks.length ≤ (byteListLen bs + 127) / 128 := by
        have hlenEq : ch.len = byteListLen bs := by
          rw [hrest] at hlr
          simp only [byteListToUInt8List] at hlr
          have hle : (byteListToUInt8List bs).length ≤ 16384 :=
            List.drop_eq_nil_iff.mp hlr.2.symm
          rw [hlr.1, byteListLen_eq_length]; omega
        have hb := readChunkBlocks_blocks_eq 128 bs (byteArrayOfByteList bs) 0
          (by simp [byteArrayOfByteList]) ch.len hlr.1
        rw [hch] at hb
        rw [hb, hlenEq]
        split
        · simp
        · simp; omega
      omega
    | cons c cs =>
      dsimp only
      rw [hrest] at hlr
      have hlenRest : byteListLen (.cons c cs) = byteListLen bs - 16384 := by
        rw [byteListLen_eq_length, hlr.2, List.length_drop, ← byteListLen_eq_length]
      have hgt16 : 16384 < byteListLen bs := by
        have hpos : 0 < byteListLen (.cons c cs) := by simp [byteListLen]
        omega
      have hpot := mergeLoop64Merges_potential 64 (chunkIdx + 1) stackLen
      have ih := totalCompressions64_le_aux fuel (.cons c cs) (chunkIdx + 1)
        (mergeLoop64Merges 64 (chunkIdx + 1) stackLen).2
      rw [hlenRest] at ih
      omega

/-- **Headline Amortized Linear Compression Bound:**
Total `BLAKE2b-512` compressions across all leaf blocks AND all internal/root `B2M16`
Merkle nodes are strictly bounded by `2 * ⌈n / 128⌉ + 2` (linear `128 B`/compression!). -/
theorem b2m16Linear_totalCompressions_le (bs : ByteList) :
    totalCompressions64 linearChunkFuel bs 0 0 ≤ 2 * ((byteListLen bs + 127) / 128) + 2 := by
  simpa using totalCompressions64_le_aux linearChunkFuel bs 0 0

end IxCCAiur.IxVM.B2M16Linear
