/-! Benchmark `chacha20` (R1 portable ARX crypto + SIMD target, RC-unfriendly).

RFC 8439 ChaCha20 stream cipher encrypting `n` bytes in-place over `ByteArray`
and `Array UInt32`, returning a polynomial checksum modulo `1000000007`. -/

namespace Chacha20Bench

@[inline] def rotl32 (x c : UInt32) : UInt32 :=
  (x <<< c) ||| (x >>> (32 - c))

@[inline] def qr (st : Array UInt32) (a b c d : Nat) : Array UInt32 :=
  let va := st[a]!
  let vb := st[b]!
  let vc := st[c]!
  let vd := st[d]!
  let va := va + vb
  let vd := rotl32 (vd ^^^ va) 16
  let vc := vc + vd
  let vb := rotl32 (vb ^^^ vc) 12
  let va := va + vb
  let vd := rotl32 (vd ^^^ va) 8
  let vc := vc + vd
  let vb := rotl32 (vb ^^^ vc) 7
  (((st.set! a va).set! b vb).set! c vc).set! d vd

@[inline] def doubleRound (st : Array UInt32) : Array UInt32 :=
  let st := qr st 0 4 8 12
  let st := qr st 1 5 9 13
  let st := qr st 2 6 10 14
  let st := qr st 3 7 11 15
  let st := qr st 0 5 10 15
  let st := qr st 1 6 11 12
  let st := qr st 2 7 8 13
  qr st 3 4 9 14

def initState (counter : UInt32) : Array UInt32 := #[
  0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
  0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
  0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c,
  counter,    0x00000000, 0x4a000000, 0x00000000
]

def chachaBlock (counter : UInt32) : Array UInt32 := Id.run do
  let init := initState counter
  let mut st := init
  for _ in [0:10] do
    st := doubleRound st
  for i in [0:16] do
    st := st.set! i (st[i]! + init[i]!)
  return st

def mkPlaintext (n : Nat) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    buf := buf.push ((i * 31 + 17) % 256).toUInt8
  return buf

def xorBlockFull (buf : ByteArray) (off : Nat) (ks : Array UInt32) : ByteArray := Id.run do
  let mut out := buf
  for w in [0:16] do
    let word := ks[w]!
    let base := off + w * 4
    out := out.set! base       (out[base]!       ^^^ (word &&& 0xff).toUInt8)
    out := out.set! (base + 1) (out[base + 1]!   ^^^ ((word >>> 8) &&& 0xff).toUInt8)
    out := out.set! (base + 2) (out[base + 2]!   ^^^ ((word >>> 16) &&& 0xff).toUInt8)
    out := out.set! (base + 3) (out[base + 3]!   ^^^ ((word >>> 24) &&& 0xff).toUInt8)
  return out

def xorBlockTail (buf : ByteArray) (off rem : Nat) (ks : Array UInt32) : ByteArray := Id.run do
  let mut out := buf
  for j in [0:rem] do
    let word := ks[j / 4]!
    let shift := ((j % 4) * 8).toUInt32
    let kbyte := ((word >>> shift) &&& 0xff).toUInt8
    out := out.set! (off + j) (out[off + j]! ^^^ kbyte)
  return out

def encrypt (n : Nat) : Nat := Id.run do
  let mut buf := mkPlaintext n
  let fullBlocks := n / 64
  for b in [0:fullBlocks] do
    let ks := chachaBlock (UInt32.ofNat (b + 1))
    buf := xorBlockFull buf (b * 64) ks
  let rem := n % 64
  if rem > 0 then
    let ks := chachaBlock (UInt32.ofNat (fullBlocks + 1))
    buf := xorBlockTail buf (fullBlocks * 64) rem ks
  let mut h : Nat := 0
  for i in [0:n] do
    h := (h * 131 + buf[i]!.toNat) % 1000000007
  return h

end Chacha20Bench

def entry (n : Nat) : Nat := Chacha20Bench.encrypt n

def main : List String → IO UInt32
  | [s] =>
    match s.toNat? with
    | some n => do
      IO.println (entry n)
      pure 0
    | none => do
      IO.eprintln "usage: chacha20 N"
      pure 1
  | _ => do
    IO.eprintln "usage: chacha20 N"
    pure 1
