/-! K4 `fannkuch`: standalone total CLBG Fannkuch-Redux over `Array UInt32`.

Enumerates all `n!` permutations of `[0, ..., n-1]` in standard CLBG order,
counts prefix-reversal flips to bring `0` to the front, and returns
`maxFlips * 1000000007 + checksum` where `checksum = posSum - negSum` matches
the official CLBG Fannkuch-Redux alternating checksum (non-negative for all
`n >= 2`). -/

namespace FannkuchBench

def initPerm (n : Nat) : Array UInt32 := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (UInt32.ofNat i)
  return a

def copyArray (src dst : Array UInt32) (n : Nat) : Array UInt32 := Id.run do
  let mut d := dst
  for i in [0:n] do
    d := d.set! i src[i]!
  return d

def reversePrefix (perm : Array UInt32) (k : Nat) : Array UInt32 := Id.run do
  let mut a := perm
  let mut lo := 0
  let mut hi := k
  for _ in [0:(k + 1) / 2] do
    if lo < hi then
      let t := a[lo]!
      a := a.set! lo a[hi]!
      a := a.set! hi t
      lo := lo + 1
      hi := hi - 1
  return a

def countFlipsAux : Nat → Array UInt32 → Nat → Array UInt32 × Nat
  | 0, perm, flips => (perm, flips)
  | fuel + 1, perm, flips =>
    let k := perm[0]!.toNat
    if k == 0 then (perm, flips)
    else
      let perm' := reversePrefix perm k
      countFlipsAux fuel perm' (flips + 1)

def rotateLeft (perm1 : Array UInt32) (r : Nat) : Array UInt32 := Id.run do
  let mut a := perm1
  let perm0 := a[0]!
  for i in [0:r] do
    a := a.set! i a[i + 1]!
  a := a.set! r perm0
  return a

def advanceAux (n : Nat) : Nat → Array UInt32 → Array UInt32 → Nat → Bool × Array UInt32 × Array UInt32 × Nat
  | 0, perm1, count, r => (false, perm1, count, r)
  | fuel + 1, perm1, count, r =>
    if r == n then (false, perm1, count, r)
    else
      let perm1' := rotateLeft perm1 r
      let cr := count[r]!.toNat - 1
      let count' := count.set! r (UInt32.ofNat cr)
      if cr > 0 then
        (true, perm1', count', r)
      else
        advanceAux n fuel perm1' count' (r + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def resetCount : Nat → Array UInt32 → Array UInt32
  | 0, count => count
  | 1, count => count
  | r + 2, count => resetCount (r + 1) (count.set! (r + 1) (UInt32.ofNat (r + 2)))

def runLoop (n : Nat) :
    Nat → Array UInt32 → Array UInt32 → Array UInt32 → Nat → Nat → Nat → Nat → Bool → Nat × Nat × Nat
  | 0, _, _, _, _, maxFlips, posSum, negSum, _ => (maxFlips, posSum, negSum)
  | fuel + 1, perm, perm1, count, r, maxFlips, posSum, negSum, isEven =>
    let count' := resetCount r count
    let r' := if r > 1 then 1 else r
    let (perm', flips) :=
      if perm1[0]!.toNat == 0 then (perm, 0)
      else
        let p0 := copyArray perm1 perm n
        countFlipsAux (n * n + 16) p0 0
    let maxFlips' := if flips > maxFlips then flips else maxFlips
    let posSum' := if isEven then posSum + flips else posSum
    let negSum' := if isEven then negSum else negSum + flips
    let (cont, perm1', count'', r'') := advanceAux n (n + 1) perm1 count' r'
    if cont then
      runLoop n fuel perm' perm1' count'' r'' maxFlips' posSum' negSum' (!isEven)
    else
      (maxFlips', posSum', negSum')

def fannkuch (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else
    let perm := initPerm n
    let perm1 := initPerm n
    let count := initPerm n
    let (maxFlips, posSum, negSum) :=
      runLoop n (fact n) perm perm1 count n 0 0 0 true
    let checksum := posSum - negSum
    maxFlips * 1000000007 + checksum

end FannkuchBench

/-- The pure benchmark entry: `maxFlips * 1000000007 + checksum`. -/
def entry (n : Nat) : Nat := FannkuchBench.fannkuch n

def main : List String → IO UInt32
  | [n] => do IO.println (toString (entry n.toNat!)); pure 0
  | _ => do IO.eprintln "usage: fannkuch N"; pure 1
