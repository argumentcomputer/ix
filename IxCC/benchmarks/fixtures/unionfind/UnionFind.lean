/-! Benchmark `unionfind` (Lean 4 `tests/bench/unionfind` + OCaml `graph500seq` connectivity).

Path-halving disjoint-set union-find with union-by-rank over packed `Array UInt32`.
Runs `2 * n` LCG random unions and `n` find queries, returning
`components * 1000000007 + polyHash(roots)`. -/

namespace UnionFindBench

def initParent (n : Nat) : Array UInt32 := Id.run do
  let mut p := Array.emptyWithCapacity n
  for i in [0:n] do
    p := p.push (UInt32.ofNat i)
  return p

def initRank (n : Nat) : Array UInt32 := Id.run do
  let mut r := Array.emptyWithCapacity n
  for _ in [0:n] do
    r := r.push (0 : UInt32)
  return r

def findAux (parent : Array UInt32) : Nat → UInt32 → Array UInt32 × UInt32
  | 0, x => (parent, x)
  | fuel + 1, x =>
    let px := parent[x.toNat]!
    if px == x then
      (parent, x)
    else
      let gp := parent[px.toNat]!
      let parent' := parent.set! x.toNat gp
      findAux parent' fuel gp

@[inline] def find (parent : Array UInt32) (x : UInt32) : Array UInt32 × UInt32 :=
  findAux parent 64 x

def unionSet (parent rank : Array UInt32) (a b : UInt32) : Array UInt32 × Array UInt32 :=
  let (parent, ra) := find parent a
  let (parent, rb) := find parent b
  if ra == rb then
    (parent, rank)
  else
    let rka := rank[ra.toNat]!
    let rkb := rank[rb.toNat]!
    if rka < rkb then
      (parent.set! ra.toNat rb, rank)
    else if rka > rkb then
      (parent.set! rb.toNat ra, rank)
    else
      (parent.set! rb.toNat ra, rank.set! ra.toNat (rka + (1 : UInt32)))

def runUnionFind (n : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let mut parent := initParent n
  let mut rank := initRank n
  let mut seed : UInt32 := (0x12345678 : UInt32)
  for _ in [0:n * 2] do
    seed := seed * (1664525 : UInt32) + (1013904223 : UInt32)
    let a := UInt32.ofNat (seed.toNat % n)
    seed := seed * (1664525 : UInt32) + (1013904223 : UInt32)
    let b := UInt32.ofNat (seed.toNat % n)
    let (p', r') := unionSet parent rank a b
    parent := p'
    rank := r'
  let mut comps : Nat := 0
  let mut h : Nat := 0
  for i in [0:n] do
    let (p', root) := find parent (UInt32.ofNat i)
    parent := p'
    if root.toNat == i then
      comps := comps + 1
    h := (h * 131 + root.toNat) % 1000000007
  return comps * 1000000007 + h

end UnionFindBench

def entry (n : Nat) : Nat := UnionFindBench.runUnionFind n

def main : List String → IO UInt32
  | [s] =>
    match s.toNat? with
    | some n => do
      IO.println (entry n)
      pure 0
    | none => do
      IO.eprintln "usage: unionfind N"
      pure 1
  | _ => do
    IO.eprintln "usage: unionfind N"
    pure 1
