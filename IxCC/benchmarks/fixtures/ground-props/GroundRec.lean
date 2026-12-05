/-! # Grounding fixture `ground-props/GroundRec`: a recursive inductive without parameters

A program for the grounded verifier's recursor class `noParamsRec` (IxMP lane R, class 1; harness
`ixmp-ground`). `Tree` has no parameter, two recursive fields and a `Nat` key; `sum`, `depth` and
`insert` recurse on it structurally, so the closure holds `Tree.rec`, whose `node` rule calls
`Tree.rec` on both subtrees. Before class 1 the grounding classed that recursor `noParams`, whose rule
bodies may name no constant, and refused it (`recShape`, sub-check `bodies`), as it refused the
benchmarks `rbmap` (`Tree.rec`) and `deriv` (`Expr.rec`). `ixmp-ground`'s negative control redirects
the `node` rule's recursive call off a subtree onto the key and must be refused.

`entry n`: the sum of the keys plus the depth of the tree built by inserting `n - 1, …, 0`, even
keys to the left and odd keys to the right. -/
namespace GroundRec

inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

def Tree.sum : Tree → Nat
  | .leaf => 0
  | .node l k r => l.sum + k + r.sum

def Tree.depth : Tree → Nat
  | .leaf => 0
  | .node l _ r => Nat.max l.depth r.depth + 1

def Tree.insert (k : Nat) : Tree → Tree
  | .leaf => .node .leaf k .leaf
  | .node l k' r => if k % 2 == 0 then .node (l.insert k) k' r else .node l k' (r.insert k)

def build : Nat → Tree → Tree
  | 0, t => t
  | n + 1, t => build n (t.insert n)

end GroundRec

def entry (n : Nat) : Nat :=
  let t := GroundRec.build n .leaf
  t.sum + t.depth
