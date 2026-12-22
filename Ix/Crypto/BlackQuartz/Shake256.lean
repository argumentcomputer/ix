/-
  Pure zero-dependency FIPS 202 `Keccak-f[1600]` and `SHAKE256`
  (`rate = 136` bytes, exact `0x1F` / `0x80` `pad10*1` padding).

  Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`.
-/

module

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz.Shake256

/-- `SHAKE256` rate in bytes: `(1600 - 2 * 256) / 8 = 136`. -/
def rateBytes : Nat := 136

/-- Flat 25-lane (1600-bit) Keccak state stored row-major (`x + 5*y`). -/
structure State where
  s0 : UInt64
  s1 : UInt64
  s2 : UInt64
  s3 : UInt64
  s4 : UInt64
  s5 : UInt64
  s6 : UInt64
  s7 : UInt64
  s8 : UInt64
  s9 : UInt64
  s10 : UInt64
  s11 : UInt64
  s12 : UInt64
  s13 : UInt64
  s14 : UInt64
  s15 : UInt64
  s16 : UInt64
  s17 : UInt64
  s18 : UInt64
  s19 : UInt64
  s20 : UInt64
  s21 : UInt64
  s22 : UInt64
  s23 : UInt64
  s24 : UInt64
  deriving BEq, DecidableEq, Inhabited

def State.zero : State :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] def rotL (x n : UInt64) : UInt64 :=
  (x <<< n) ||| (x >>> (64 - n))

/-- FIPS 202 `Keccak-f[1600]` round constant `RC[r]` for `r ∈ 0..23`. -/
def roundConst : Nat → UInt64
  | 0  => 0x0000000000000001
  | 1  => 0x0000000000008082
  | 2  => 0x800000000000808a
  | 3  => 0x8000000080008000
  | 4  => 0x000000000000808b
  | 5  => 0x0000000080000001
  | 6  => 0x8000000080008081
  | 7  => 0x8000000000008009
  | 8  => 0x000000000000008a
  | 9  => 0x0000000000000088
  | 10 => 0x0000000080008009
  | 11 => 0x000000008000000a
  | 12 => 0x000000008000808b
  | 13 => 0x800000000000008b
  | 14 => 0x8000000000008089
  | 15 => 0x8000000000008003
  | 16 => 0x8000000000008002
  | 17 => 0x8000000000000080
  | 18 => 0x000000000000800a
  | 19 => 0x800000008000000a
  | 20 => 0x8000000080008081
  | 21 => 0x8000000000008080
  | 22 => 0x0000000080000001
  | _  => 0x8000000080008008

/-- Single `Keccak-f[1600]` round (`θ`, `ρ`, `π`, `χ`, `ι`). -/
def keccakRound (a : State) (rc : UInt64) : State :=
  -- Theta
  let c0 := a.s0 ^^^ a.s5 ^^^ a.s10 ^^^ a.s15 ^^^ a.s20
  let c1 := a.s1 ^^^ a.s6 ^^^ a.s11 ^^^ a.s16 ^^^ a.s21
  let c2 := a.s2 ^^^ a.s7 ^^^ a.s12 ^^^ a.s17 ^^^ a.s22
  let c3 := a.s3 ^^^ a.s8 ^^^ a.s13 ^^^ a.s18 ^^^ a.s23
  let c4 := a.s4 ^^^ a.s9 ^^^ a.s14 ^^^ a.s19 ^^^ a.s24
  let d0 := c4 ^^^ rotL c1 1
  let d1 := c0 ^^^ rotL c2 1
  let d2 := c1 ^^^ rotL c3 1
  let d3 := c2 ^^^ rotL c4 1
  let d4 := c3 ^^^ rotL c0 1
  let t0 := a.s0 ^^^ d0
  let t1 := a.s1 ^^^ d1
  let t2 := a.s2 ^^^ d2
  let t3 := a.s3 ^^^ d3
  let t4 := a.s4 ^^^ d4
  let t5 := a.s5 ^^^ d0
  let t6 := a.s6 ^^^ d1
  let t7 := a.s7 ^^^ d2
  let t8 := a.s8 ^^^ d3
  let t9 := a.s9 ^^^ d4
  let t10 := a.s10 ^^^ d0
  let t11 := a.s11 ^^^ d1
  let t12 := a.s12 ^^^ d2
  let t13 := a.s13 ^^^ d3
  let t14 := a.s14 ^^^ d4
  let t15 := a.s15 ^^^ d0
  let t16 := a.s16 ^^^ d1
  let t17 := a.s17 ^^^ d2
  let t18 := a.s18 ^^^ d3
  let t19 := a.s19 ^^^ d4
  let t20 := a.s20 ^^^ d0
  let t21 := a.s21 ^^^ d1
  let t22 := a.s22 ^^^ d2
  let t23 := a.s23 ^^^ d3
  let t24 := a.s24 ^^^ d4
  -- Rho + Pi (`b[dst] = rotL t[pi_src[dst]] rho[pi_src[dst]]`)
  let b0 := t0
  let b1 := rotL t6 44
  let b2 := rotL t12 43
  let b3 := rotL t18 21
  let b4 := rotL t24 14
  let b5 := rotL t3 28
  let b6 := rotL t9 20
  let b7 := rotL t10 3
  let b8 := rotL t16 45
  let b9 := rotL t22 61
  let b10 := rotL t1 1
  let b11 := rotL t7 6
  let b12 := rotL t13 25
  let b13 := rotL t19 8
  let b14 := rotL t20 18
  let b15 := rotL t4 27
  let b16 := rotL t5 36
  let b17 := rotL t11 10
  let b18 := rotL t17 15
  let b19 := rotL t23 56
  let b20 := rotL t2 62
  let b21 := rotL t8 55
  let b22 := rotL t14 39
  let b23 := rotL t15 41
  let b24 := rotL t21 2
  -- Chi + Iota
  ⟨(b0  ^^^ ((~~~b1)  &&& b2))  ^^^ rc,
    b1  ^^^ ((~~~b2)  &&& b3),
    b2  ^^^ ((~~~b3)  &&& b4),
    b3  ^^^ ((~~~b4)  &&& b0),
    b4  ^^^ ((~~~b0)  &&& b1),
    b5  ^^^ ((~~~b6)  &&& b7),
    b6  ^^^ ((~~~b7)  &&& b8),
    b7  ^^^ ((~~~b8)  &&& b9),
    b8  ^^^ ((~~~b9)  &&& b5),
    b9  ^^^ ((~~~b5)  &&& b6),
    b10 ^^^ ((~~~b11) &&& b12),
    b11 ^^^ ((~~~b12) &&& b13),
    b12 ^^^ ((~~~b13) &&& b14),
    b13 ^^^ ((~~~b14) &&& b10),
    b14 ^^^ ((~~~b10) &&& b11),
    b15 ^^^ ((~~~b16) &&& b17),
    b16 ^^^ ((~~~b17) &&& b18),
    b17 ^^^ ((~~~b18) &&& b19),
    b18 ^^^ ((~~~b19) &&& b15),
    b19 ^^^ ((~~~b15) &&& b16),
    b20 ^^^ ((~~~b21) &&& b22),
    b21 ^^^ ((~~~b22) &&& b23),
    b22 ^^^ ((~~~b23) &&& b24),
    b23 ^^^ ((~~~b24) &&& b20),
    b24 ^^^ ((~~~b20) &&& b21)⟩

def roundsFrom (r : Nat) : Nat → State → State
  | 0, s => s
  | k + 1, s => roundsFrom (r + 1) k (keccakRound s (roundConst r))

/-- Full 24-round FIPS 202 `Keccak-f[1600]` permutation. -/
def keccakF1600 (s : State) : State :=
  roundsFrom 0 24 s

@[inline] def byteOrZero (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i]'h else 0

/-- Read little-endian `UInt64` at byte offset `i`, zero-padded past the end. -/
@[inline] def readU64LE (b : ByteArray) (i : Nat) : UInt64 :=
  (byteOrZero b i).toUInt64
    ||| ((byteOrZero b (i + 1)).toUInt64 <<< 8)
    ||| ((byteOrZero b (i + 2)).toUInt64 <<< 16)
    ||| ((byteOrZero b (i + 3)).toUInt64 <<< 24)
    ||| ((byteOrZero b (i + 4)).toUInt64 <<< 32)
    ||| ((byteOrZero b (i + 5)).toUInt64 <<< 40)
    ||| ((byteOrZero b (i + 6)).toUInt64 <<< 48)
    ||| ((byteOrZero b (i + 7)).toUInt64 <<< 56)

/-- Absorb one 136-byte (17-lane) block into `s`. -/
def absorbBlock (s : State) (bytes : ByteArray) (off : Nat) : State :=
  keccakF1600
    { s with
      s0  := s.s0  ^^^ readU64LE bytes off
      s1  := s.s1  ^^^ readU64LE bytes (off + 8)
      s2  := s.s2  ^^^ readU64LE bytes (off + 16)
      s3  := s.s3  ^^^ readU64LE bytes (off + 24)
      s4  := s.s4  ^^^ readU64LE bytes (off + 32)
      s5  := s.s5  ^^^ readU64LE bytes (off + 40)
      s6  := s.s6  ^^^ readU64LE bytes (off + 48)
      s7  := s.s7  ^^^ readU64LE bytes (off + 56)
      s8  := s.s8  ^^^ readU64LE bytes (off + 64)
      s9  := s.s9  ^^^ readU64LE bytes (off + 72)
      s10 := s.s10 ^^^ readU64LE bytes (off + 80)
      s11 := s.s11 ^^^ readU64LE bytes (off + 88)
      s12 := s.s12 ^^^ readU64LE bytes (off + 96)
      s13 := s.s13 ^^^ readU64LE bytes (off + 104)
      s14 := s.s14 ^^^ readU64LE bytes (off + 112)
      s15 := s.s15 ^^^ readU64LE bytes (off + 120)
      s16 := s.s16 ^^^ readU64LE bytes (off + 128) }

def absorbFullBlocks (s : State) (bytes : ByteArray) (off : Nat) : Nat → State
  | 0 => s
  | k + 1 => absorbFullBlocks (absorbBlock s bytes off) bytes (off + rateBytes) k

@[inline] def pushU64LE (out : ByteArray) (w : UInt64) : ByteArray :=
  (((((((out.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
    (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
    (w >>> 48).toUInt8).push (w >>> 56).toUInt8

def squeezeBlock (s : State) : ByteArray :=
  let out := ByteArray.emptyWithCapacity rateBytes
  let out := pushU64LE out s.s0
  let out := pushU64LE out s.s1
  let out := pushU64LE out s.s2
  let out := pushU64LE out s.s3
  let out := pushU64LE out s.s4
  let out := pushU64LE out s.s5
  let out := pushU64LE out s.s6
  let out := pushU64LE out s.s7
  let out := pushU64LE out s.s8
  let out := pushU64LE out s.s9
  let out := pushU64LE out s.s10
  let out := pushU64LE out s.s11
  let out := pushU64LE out s.s12
  let out := pushU64LE out s.s13
  let out := pushU64LE out s.s14
  let out := pushU64LE out s.s15
  pushU64LE out s.s16

def squeezeLoop (s : State) (remaining : Nat) (acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | fuel + 1 =>
    if remaining == 0 then acc
    else
      let blk := squeezeBlock s
      let take := Nat.min remaining rateBytes
      let acc' := if take == rateBytes then acc ++ blk else acc ++ blk.extract 0 take
      if remaining ≤ take then acc'
      else squeezeLoop (keccakF1600 s) (remaining - take) acc' fuel

/-- Compute FIPS 202 `SHAKE256(input, outLen)` with exact `0x1F` / `0x80` padding. -/
def shake256 (input : ByteArray) (outLen : Nat) : ByteArray :=
  let numFull := input.size / rateBytes
  let rem := input.size % rateBytes
  let sPre := absorbFullBlocks State.zero input 0 numFull
  let tail := input.extract (numFull * rateBytes) input.size
  let padded := Id.run do
    let mut blk := ByteArray.mk (Array.replicate rateBytes 0)
    for i in [0:rem] do
      blk := blk.set! i (byteOrZero tail i)
    let b0 := byteOrZero blk rem
    blk := blk.set! rem (b0 ^^^ 0x1F)
    let bLast := byteOrZero blk (rateBytes - 1)
    blk := blk.set! (rateBytes - 1) (bLast ^^^ 0x80)
    return blk
  let sReady := absorbBlock sPre padded 0
  let blocksNeeded := (outLen + rateBytes - 1) / rateBytes
  squeezeLoop sReady outLen (ByteArray.emptyWithCapacity outLen) (blocksNeeded + 1)

/-- Convenience helper: `SHAKE256` returning exact 32 bytes. -/
@[inline] def shake256_32 (input : ByteArray) : ByteArray :=
  shake256 input 32

end Ix.Crypto.BlackQuartz.Shake256
