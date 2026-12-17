import IxCC.Lir.Opt.Unroll

/-!
# Self tail calls as loops (`Lir.Opt.tailLoopFunc`)

A self tail call `tail fi as` re-enters function `fi` through its entry: a fresh frame, the
prologue with its stack check, and the entry block again. `tailLoopFunc` gives the function a
second copy of its body whose entry block takes the parameters as block parameters, and turns
each self tail call outside the entry block into a jump to that copy's entry. With `n` blocks in
`F`, the layout of the result is:

* label `0`: the entry block of `F`;
* labels `1 .. n`: the copy, block `l` of `F` at `1 + l`, every register `x` renamed to
  `nextFreshVReg F + x`, the parameters of its entry block being the renamed `F.params`;
* labels `n + 1 .. 2n - 1`: blocks `1 .. n - 1` of `F`, block `l` at `n + l`.

Every jump to label `1` then comes from a label at least `1`, so it is a back edge, which the
validator charges like the tail call it replaces (`checkTailSelf`). The entry block keeps its own
self tail calls: a jump from label `0` to label `1` would be a forward edge. The plan maps source
block `0` to target `0` and, as an extra image, to target `1`; validation is by `Driver.tailLoopAt`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Arg Edge Term Block Func)

/-- Whether a block of `F` other than its entry, and not cold, ends in a tail call to `fi`. -/
def hasSelfTail (F : Func) (fi : FunId) : Bool :=
  F.blocks.toList.zipIdx.any fun (b, l) =>
    l != 0 && !b.cold && match b.term with
      | .tail g _ => g == fi
      | _ => false

/-- `t` with a tail call to `fi` replaced by a jump to label `1` when `loop` holds, and the edges
of any other terminator mapped by `edge`. -/
def tailLoopTerm (fi : FunId) (loop : Bool) (edge : Edge → Edge) (t : Term) : Term :=
  match t with
  | .tail g as => if loop && g == fi then .jump { target := 1, args := as } else t
  | _ => t.setEdges (t.edges.map edge)

/-- `F` with a loop copy of its body that each self tail call outside the entry block jumps to;
`none` when no hot block other than the entry makes a self tail call. -/
def tailLoopFunc (F : Func) (fi : FunId) : Option Func :=
  let n := F.blocks.size
  if !hasSelfTail F fi then none
  else
    match F.blocks[0]? with
    | none => none
    | some b0 =>
        let off := nextFreshVReg F
        let ren := fastMapReg .leaf off
        let entryArgs : List Arg := F.params.map fun x => .v (ren x)
        let copyEdge (e : Edge) : Edge :=
          if e.target == 0 then { target := 1, args := entryArgs }
          else { e with target := 1 + e.target }
        let mainEdge (e : Edge) : Edge :=
          if e.target == 0 then e else { e with target := n + e.target }
        let copyBlock (b : Block) (l : Label) : Block :=
          -- Keep cold slow-path tail calls as `.tail` so cold blocks stay outside the hot loop.
          { b with
            params := if l == 0 then F.params.map ren else b.params.map ren
            body := b.body.map (fastMapStmt .leaf off)
            term := tailLoopTerm fi (!b.cold) copyEdge (fastMapTerm .leaf off 0 b.term) }
        let mainBlock (b : Block) (l : Label) : Block :=
          { b with term := tailLoopTerm fi (l != 0 && !b.cold) mainEdge b.term }
        let bs := F.blocks.toList.zipIdx
        let copies := bs.map fun (b, l) => copyBlock b l
        let rest := (bs.drop 1).map fun (b, l) => mainBlock b l
        some { F with blocks := (mainBlock b0 0 :: copies ++ rest).toArray }

end IxCC.Lir.Opt
