/-! # Grounding fixture `ground-props/GroundRec`: a recursive inductive without parameters

A program for the grounded verifier's recursor class `noParamsRec` (IxMP lane R, class 1; harness
`ixmp-ground`). `Tree` has no parameter, two recursive fields and a `Nat` key. `sum` and `depth` are
written with `Tree.rec` itself (`noncomputable` for Lean's code generator only; `ix compile` and IxCC
read the kernel's terms), so the run reaches `Tree.rec`, whose `node` rule calls `Tree.rec` on both
subtrees (a definition by structural recursion with an unfolding theorem runs its `eqn` body instead and
never reaches the recursor: `insert`, `build`). Before class 1 the grounding classed `Tree.rec` `noParams`,
whose rule bodies may name no constant, and refused it (`recShape`, sub-check `bodies`), as it refused the
benchmarks `rbmap` (`Tree.rec`) and `deriv` (`Expr.rec`). `ixmp-ground`'s negative control redirects the
`node` rule's recursive call off a subtree onto the key and must be refused.

`entry n`: the sum of the keys plus the depth of the tree built by inserting `n - 1, …, 0`, even
keys to the left and odd keys to the right. -/
namespace GroundRec

inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

noncomputable def Tree.sum (t : Tree) : Nat :=
  Tree.rec (motive := fun _ => Nat) 0 (fun _ k _ sl sr => sl + k + sr) t

noncomputable def Tree.depth (t : Tree) : Nat :=
  Tree.rec (motive := fun _ => Nat) 0 (fun _ _ _ dl dr => Nat.max dl dr + 1) t

def Tree.insert (k : Nat) : Tree → Tree
  | .leaf => .node .leaf k .leaf
  | .node l k' r => if k % 2 == 0 then .node (l.insert k) k' r else .node l k' (r.insert k)

def build : Nat → Tree → Tree
  | 0, t => t
  | n + 1, t => build n (t.insert n)

end GroundRec

noncomputable def entry (n : Nat) : Nat :=
  let t := GroundRec.build n .leaf
  t.sum + t.depth
