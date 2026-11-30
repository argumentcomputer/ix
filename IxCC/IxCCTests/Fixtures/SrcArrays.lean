/-! `Array` and `ByteArray` code for rule F6a (lane `src-prims`): each root is a `Nat → Nat`
function over `Array.get!`/`set!`/`push`/`size`/`pop`/`replicate`/`emptyWithCapacity` and
`ByteArray.get!`/`set!`/`push`/`size`/`++`/`emptyWithCapacity`. Compiled by
`lake exe pin-src-tables --arrays` with `ix compile --array-equations` (the stored equations of
the bound constants join the closure); the test (`IxCCTests.Src.ArrayRules`) runs each root under
SrcEval with the array entries and without, against these definitions run natively. -/

namespace SrcArrays

/-- `[0, 3, 6, …]` by `push`, cell 1 overwritten with `set!`, read with `get!`. -/
def arrayRoot (n : Nat) : Nat :=
  let a := (List.range n).foldl (fun acc i => acc.push (i * 3)) (Array.emptyWithCapacity n)
  let a := a.set! 1 (a[0]! + 100)
  a[1]! + a[n - 1]! + a.size

/-- `replicate`, `pop`, an out-of-range `get!` (its default) and `set!` (no change). -/
def arrayMisc (n : Nat) : Nat :=
  let a := Array.replicate n (7 : Nat)
  let a := a.pop.set! (n + 5) 1
  a[n + 10]! + a.size * 100 + a[0]!

/-- Bytes `i * 7 mod 256` by `push`, cell 2 overwritten, read with `get!`, appended to itself. -/
def bytesRoot (n : Nat) : Nat :=
  let b := (List.range n).foldl (fun acc i => acc.push (UInt8.ofNat (i * 7)))
    (ByteArray.emptyWithCapacity n)
  let b := b.set! 2 200
  let c := b ++ b
  (b.get! 2).toNat + (c.get! (2 * n - 1)).toNat + c.size

/-- A `UInt32` array updated in a loop (the K4 shape: `get!`, `set!` on words). -/
def wordsRoot (n : Nat) : Nat :=
  let a : Array UInt32 := Array.replicate 8 0
  let a := (List.range n).foldl (fun acc i =>
    let j := i % 8
    acc.set! j (acc[j]! * 31 + UInt32.ofNat i)) a
  (List.range 8).foldl (fun s j => s + (a[j]!).toNat) 0

/-- The proof-carrying accessors `ByteArray.get` (`b[i]` with a bound proof) and `ByteArray.set`. -/
def bytesGetSet (n : Nat) : Nat :=
  let b := ByteArray.mk (Array.replicate (n + 2) 5)
  let b := if h : 1 < b.size then b.set 1 9 h else b
  if h : 0 < b.size then
    (b[0]'h).toNat + (if h1 : 1 < b.size then (b[1]'h1).toNat else 0) + b.size
  else 0

end SrcArrays
