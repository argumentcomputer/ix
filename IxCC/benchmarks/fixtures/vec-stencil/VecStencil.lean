/-! Benchmark `vec-stencil` (Pure Contiguous SIMD Array Kernel + CakeML `life` Grid Step, RC-Unfriendly).

Three contiguous, branch-minimal packed array kernels targeting SSE2/AVX2 `Vec16`:
  A. `ByteArray` contiguous XOR + affine map (`131072` bytes × `n / 5` passes)
  B. `Array UInt32` 1D 3-point stencil (`65536` words × `n / 10` passes)
  C. 2D Conway's Game of Life (`128 × 128` `ByteArray` grid × `n / 4` generations) -/

namespace VecStencilBench

def mkBytesA (len : Nat) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    buf := buf.push ((i * 37 + 11) % 256).toUInt8
  return buf

def mkBytesB (len : Nat) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    buf := buf.push ((i * 73 + 29) % 256).toUInt8
  return buf

def xorAddPass (a b : ByteArray) (len : Nat) : ByteArray := Id.run do
  let mut out := a
  for i in [0:len] do
    out := out.set! i ((out[i]! ^^^ b[i]!) + (17 : UInt8))
  return out

def runKernelA (passes : Nat) : Nat := Id.run do
  let len := 131072
  let mut a := mkBytesA len
  let mut b := mkBytesB len
  for _ in [0:passes] do
    let na := xorAddPass a b len
    a := b
    b := na
  let mut h : Nat := 0
  for i in [0:len] do
    h := (h * 131 + b[i]!.toNat) % 1000000007
  return h

def mkU32Init (len : Nat) : Array UInt32 := Id.run do
  let mut a := Array.emptyWithCapacity len
  for i in [0:len] do
    a := a.push ((UInt32.ofNat i) * (2654435761 : UInt32) + (17 : UInt32))
  return a

def mkU32Zero (len : Nat) : Array UInt32 := Id.run do
  let mut a := Array.emptyWithCapacity len
  for _ in [0:len] do
    a := a.push (0 : UInt32)
  return a

def stencil1DPass (src dst : Array UInt32) (len : Nat) : Array UInt32 := Id.run do
  let mut out := dst
  out := out.set! 0 src[0]!
  for i in [1:len - 1] do
    let v := src[i - 1]! + (src[i]! <<< (1 : UInt32)) + src[i + 1]!
    out := out.set! i v
  out := out.set! (len - 1) src[len - 1]!
  return out

def runKernelB (passes : Nat) : Nat := Id.run do
  let len := 65536
  let mut u := mkU32Init len
  let mut v := mkU32Zero len
  for _ in [0:passes] do
    let nv := stencil1DPass u v len
    v := u
    u := nv
  let mut h : Nat := 0
  for i in [0:len] do
    h := (h * 131 + u[i]!.toNat) % 1000000007
  return h

def mkLifeGrid (w h : Nat) : ByteArray := Id.run do
  let sz := w * h
  let mut g := ByteArray.emptyWithCapacity sz
  for r in [0:h] do
    for c in [0:w] do
      let alive : UInt8 :=
        if r == 0 || r == h - 1 || c == 0 || c == w - 1 then (0 : UInt8)
        else if (r * 31 + c * 17 + r * c * 7) % 5 == 0 then (1 : UInt8)
        else (0 : UInt8)
      g := g.push alive
  return g

def mkZeroBytes (sz : Nat) : ByteArray := Id.run do
  let mut g := ByteArray.emptyWithCapacity sz
  for _ in [0:sz] do
    g := g.push (0 : UInt8)
  return g

def lifeStep (cur nxt : ByteArray) (w h : Nat) : ByteArray := Id.run do
  let mut out := nxt
  for r in [1:h - 1] do
    let rowPrev := (r - 1) * w
    let rowCur  := r * w
    let rowNext := (r + 1) * w
    for c in [1:w - 1] do
      let nb :=
        cur[rowPrev + c - 1]! + cur[rowPrev + c]! + cur[rowPrev + c + 1]! +
        cur[rowCur  + c - 1]! +                     cur[rowCur  + c + 1]! +
        cur[rowNext + c - 1]! + cur[rowNext + c]! + cur[rowNext + c + 1]!
      let cell := cur[rowCur + c]!
      let alive : UInt8 :=
        if nb == (3 : UInt8) || (cell == (1 : UInt8) && nb == (2 : UInt8)) then (1 : UInt8)
        else (0 : UInt8)
      out := out.set! (rowCur + c) alive
  return out

def runKernelC (gens : Nat) : Nat := Id.run do
  let w := 128
  let h := 128
  let mut cur := mkLifeGrid w h
  let mut nxt := mkZeroBytes (w * h)
  for _ in [0:gens] do
    let nn := lifeStep cur nxt w h
    nxt := cur
    cur := nn
  let mut hash : Nat := 0
  for i in [0:w * h] do
    hash := (hash * 131 + cur[i]!.toNat) % 1000000007
  return hash

def runVecStencil (n : Nat) : Nat :=
  let ha := runKernelA (n / 5)
  let hb := runKernelB (n / 10)
  let hc := runKernelC (n / 4)
  (ha * 1000003 + hb * 131 + hc) % 1000000007

end VecStencilBench

def entry (n : Nat) : Nat := VecStencilBench.runVecStencil n

def main : List String → IO UInt32
  | [s] =>
    match s.toNat? with
    | some n => do
      IO.println (entry n)
      pure 0
    | none => do
      IO.eprintln "usage: vec-stencil N"
      pure 1
  | _ => do
    IO.eprintln "usage: vec-stencil N"
    pure 1
