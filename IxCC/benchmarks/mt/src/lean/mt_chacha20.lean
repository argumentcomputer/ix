namespace MtChacha20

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

def xorBlockFull (buf : ByteArray) (off : Nat) (ks : Array UInt32) : ByteArray := Id.run do
  let mut out := buf
  for w in [0:16] do
    let word := ks[w]!
    let base := off + w * 4
    out := out.set! base       ((out.get! base)       ^^^ (word &&& 0xff).toUInt8)
    out := out.set! (base + 1) ((out.get! (base + 1)) ^^^ ((word >>> 8) &&& 0xff).toUInt8)
    out := out.set! (base + 2) ((out.get! (base + 2)) ^^^ ((word >>> 16) &&& 0xff).toUInt8)
    out := out.set! (base + 3) ((out.get! (base + 3)) ^^^ ((word >>> 24) &&& 0xff).toUInt8)
  return out

def mkZeroBuf (n : Nat) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    buf := buf.push 0
  return buf

def chunkBytes : Nat := 65536
def chunkBlocks : Nat := 1024

def runWorker (nThreads tid nChunks : Nat) : Nat := Id.run do
  let lo := (nChunks * tid) / nThreads
  let hi := (nChunks * (tid + 1)) / nThreads
  let mut buf := mkZeroBuf chunkBytes
  let mut acc : Nat := 0
  for c in [lo:hi] do
    let baseByte := c * chunkBytes
    for j in [0:chunkBytes] do
      buf := buf.set! j (((baseByte + j) * 31 + 17) % 256).toUInt8
    let baseBlock := c * chunkBlocks
    for b in [0:chunkBlocks] do
      let ks := chachaBlock (UInt32.ofNat (baseBlock + b + 1))
      buf := xorBlockFull buf (b * 64) ks
    let mut h : Nat := 0
    for j in [0:chunkBytes] do
      h := (h * 131 + (buf.get! j).toNat) % 1000000007
    acc := acc + h
  return acc

end MtChacha20

def worker (nThreads tid arg : Nat) : Nat :=
  MtChacha20.runWorker nThreads tid arg

def main : List String → IO UInt32
  | [ts, ns] =>
    match ts.toNat?, ns.toNat? with
    | some nThreads, some arg => do
      if nThreads < 1 || nThreads > 256 then return 2
      let mut tasks : Array (Task Nat) := Array.emptyWithCapacity (nThreads - 1)
      for t in [1:nThreads] do
        tasks := tasks.push (Task.spawn (prio := .dedicated) fun _ => worker nThreads t arg)
      let mut total := worker nThreads 0 arg
      for task in tasks do
        total := total + task.get
      IO.println total
      return 0
    | _, _ => return 1
  | _ => return 1
