import IxCC.Lir.WellFormed

/-!
# Forward jump-block coalescing (`Lir.Opt.MergeJump`)

Collapses unconditional parameterless forward jump chains (`a → b` with `a < b`,
`blkA.term = .jump { target := b, args := [] }`, `blkB.params = []`, and
`∀ e ∈ blkB.term.edges, (e.target ≤ a) = (e.target ≤ b)`):

- When `a` is the sole predecessor of `b`, merges `blkB` into `blkA` and clears `b`
  to a dead `.trap` stub (preserving SSA uniqueness immediately before `pruneUnreachable`).
- Otherwise, when `blkB` defines no registers (`blkB.body.isEmpty && blkB.term.defs.isEmpty`),
  folds `blkB.term` directly into `blkA` while leaving `blkB` intact for other predecessors.

Used after `versionOddFuncLoop` / `inlineTailLoop` / `versionOddLoop` to eliminate
empty jump chains left behind by folded RC/tag branches — removing `eb 00` (`jmp +0`)
hops inside hot loops (`sfib`, `fib`) and exposing compact block counts to `inlineSelfLoop`
and `unrollLoop`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (FunId Label VReg Block Func Program)

/-- Whether `a` is the sole CFG predecessor of `b` in `F`. -/
def isSolePred (F : Func) (a b : Label) : Bool :=
  (List.range F.blocks.size).all fun u =>
    if u == a then true
    else match F.blocks[u]? with
    | none => true
    | some blk => blk.term.edges.all fun e => e.target != b

/-- Whether merging forward jump target `b` into block `a` is valid. Returns
`some true` for sole-predecessor merge (clearing `b` to a dead `.trap` stub) and
`some false` for def-free multi-predecessor merge (leaving `b` intact). -/
def mergeJumpMode (F : Func) (a b : Label) : Option Bool :=
  if !(a < b) then none
  else match F.blocks[a]?, F.blocks[b]? with
  | some blkA, some blkB =>
      if blkA.term == .jump { target := b, args := [] } &&
         blkB.params.isEmpty &&
         blkB.term.edges.all (fun e => decide (e.target ≤ a) == decide (e.target ≤ b)) then
        if isSolePred F a b then some true
        else if blkB.body.isEmpty && blkB.term.defs.isEmpty then some false
        else none
      else none
  | _, _ => none

/-- Dead stub written to sole-predecessor merged block `b` so SSA uniqueness holds immediately. -/
def deadTrapBlock : Block :=
  { params := [], body := #[], term := .trap, cold := true }

/-- Build the function with block `b` merged into block `a`. -/
def buildMergedJumpFunc (F : Func) (a b : Label) (clearB : Bool) : Func :=
  match F.blocks[a]?, F.blocks[b]? with
  | some blkA, some blkB =>
      let merged : Block :=
        { blkA with body := blkA.body ++ blkB.body, term := blkB.term }
      let bs1 := F.blocks.set! a merged
      let bs2 := if clearB then bs1.set! b deadTrapBlock else bs1
      { F with blocks := bs2 }
  | _, _ => F

/-- Single-site forward jump-block coalescing on `(fi, a, b)`. -/
def mergeJumpSite (p : Program) (fi : FunId) (a b : Label) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      match mergeJumpMode F a b with
      | none => none
      | some clearB =>
          some { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) }

/-- Checked single-site forward jump-block coalescing preserving `WellFormed`. -/
def mergeJumpSiteChecked (p : Program) (fi : FunId) (a b : Label) : Program × Bool :=
  match mergeJumpSite p fi a b with
  | none => (p, false)
  | some q => if !p.wellFormed || q.wellFormed then (q, true) else (p, false)

/-- Find a non-cold forward jump merge site `(a, b)` in `F` (keeping merged blocks bounded
and avoiding critical edges on multi-predecessor merges). -/
def findMergeJumpSite (F : Func) : Option (Label × Label) :=
  (List.range F.blocks.size).findSome? fun a =>
    match F.blocks[a]? with
    | none => none
    | some blkA =>
        if blkA.cold then none
        else match blkA.term with
        | .jump { target := b, args := [] } =>
            match F.blocks[b]? with
            | none => none
            | some blkB =>
                if blkA.body.size + blkB.body.size ≤ 64 then
                  match mergeJumpMode F a b with
                  | some true => some (a, b)
                  | some false => if blkB.term.edges.length ≤ 1 then some (a, b) else none
                  | none => none
                else none
        | _ => none

end IxCC.Lir.Opt
