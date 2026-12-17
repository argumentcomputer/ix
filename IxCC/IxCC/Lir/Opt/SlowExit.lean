import IxCC.Lir.Opt.Check
import IxCC.Lir.Opt.Unroll
import IxCC.Lir.Opt.TagUnswitch

/-!
# Slow exits (`Lir.Opt.slowExitFunc`)

A tagged `Nat` primitive whose operands may be cells is lowered as a tag test, a fast path and a
cold slow block that calls the primitive's library entry. Both paths meet in a join that receives
the result, so after the join an operand may be a cell again, and every tag test and count-marker
test that follows on the same registers stays in the hot code.

`slowExitFunc` gives each such slow block (`slowExits`) its own copy of the code after its join:
the join's region (`exitRegion`), every block the join reaches without entering a natural loop
header. The slow block jumps into the copy, so the original join keeps only its fast predecessor
and the tests after it fold under the facts of the fast path (`gvnFunc`). Edges of a copy that
enter a loop header go to the original header.

The layout keeps the validator's clock: a copy is placed right before its slow block, so the
slow block's edge into the copy is a backward edge, the copy's internal edges keep their
direction, and a copy's backward edge into a header is kept only when the header precedes the
slow block (`exitAdmissible`). The registers a copy defines are renamed apart, one offset per copy;
a copy is made only when none of them is live into a header the copy enters.

Untrusted producer: the result is kept only where the validator accepts it (`Driver.slowExitAt`).
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label Edge Term Block Func Stmt)

/-- A slow block `src` whose jump into the join `join` is redirected into a copy of `region`. -/
structure SlowExit where
  src : Label
  join : Label
  region : List Label
  deriving Repr, Inhabited

/-- Whether `b` calls a function. -/
def blockCalls (b : Block) : Bool :=
  b.body.any fun s => match s with | .call .. => true | _ => false

/-- Cold non-entry blocks jumping with arguments into a hot non-entry block. -/
private def coldArgJumps (F : Func) : List (Label × Label) :=
  (List.range F.blocks.size).filterMap fun s =>
    match F.blocks[s]? with
    | none => none
    | some b =>
        match b.term with
        | .jump e =>
            let hotJoin := match F.blocks[e.target]? with
              | some bj => !bj.cold
              | none => false
            if s != 0 && b.cold && !e.args.isEmpty && e.target != 0 && hotJoin then
              some (s, e.target)
            else none
        | _ => none

/-- Whether cold block `s` contains a call or reaches one backward within `depth` cold hops
(covering slow paths whose trailing `ensureUniq` expansion ends in an empty cold join block). -/
private def coldHasCallAnc (F : Func) (preds : Array (List Label)) : Nat → Label → Bool
  | 0, s => (F.blocks[s]?.map blockCalls).getD false
  | d + 1, s =>
      match F.blocks[s]? with
      | none => false
      | some b =>
          b.cold && (blockCalls b || (preds[s]?.getD []).any (coldHasCallAnc F preds d))

/-- Raw candidate slow-exit edges of `F` before loop-header filtering: a cold non-entry block
with a call (directly or within two cold predecessor hops) that jumps with arguments into a hot
non-entry block. -/
private def rawSlowExitEdges (F : Func) : List (Label × Label) :=
  let jumps := coldArgJumps F
  if jumps.isEmpty then []
  else if jumps.all fun (s, _) => (F.blocks[s]?.map blockCalls).getD false then jumps
  else
    let preds := F.preds
    jumps.filter fun (s, _) => coldHasCallAnc F preds 2 s

/-- The slow exits of `F`: a cold block other than the entry that calls a function and ends in a
jump with arguments into a block that is neither cold, nor the entry, nor in `hdrs`. -/
def slowExitEdges (F : Func) (hdrs : Src.NatSet) : List (Label × Label) :=
  (rawSlowExitEdges F).filter fun (_, j) => !hdrs.contains j

/-- The blocks `j` reaches without entering `hdrs`, `j` included, in ascending label order;
`none` once the region exceeds `limit` blocks. -/
def exitRegionBounded (F : Func) (hdrs : Src.NatSet) (edgeFuel limit : Nat) (j : Label) :
    Option (List Label) :=
  if limit == 0 || j >= F.blocks.size then none
  else
    let rec go : Nat → List Label → Src.NatSet → Nat → Option Src.NatSet
      | 0, _, seen, _ => some seen
      | _, [], seen, _ => some seen
      | fuel + 1, l :: todo, seen, count =>
          let (todo', seen', count') := (F.succs l).foldl (init := (todo, seen, count))
            fun (td, sn, cnt) t =>
              if t >= F.blocks.size || hdrs.contains t || sn.contains t then (td, sn, cnt)
              else (t :: td, sn.insert t, cnt + 1)
          if count' > limit then none
          else go fuel todo' seen' count'
    (go edgeFuel [j] (Src.NatSet.insert .leaf j) 1).map fun seen =>
      (seen.toList.map Prod.fst).mergeSort (· ≤ ·)

/-- The blocks `j` reaches without entering a block of `hdrs`, `j` included, in label order. -/
def exitRegion (F : Func) (hdrs : Src.NatSet) (j : Label) : List Label :=
  (exitRegionBounded F hdrs (F.edgeCount + 1) F.blocks.size j).getD []

/-- The registers the blocks `r` of `F` define. -/
def regionDefs (F : Func) (r : List Label) : Src.NatSet :=
  r.foldl (init := .leaf) fun s l =>
    match F.blocks[l]? with
    | some b => b.defs.foldl Src.NatSet.insert s
    | none => s

/-- The registers the blocks `r` of `F` read but do not define. -/
def regionKept (F : Func) (r : List Label) (defs : Src.NatSet) : Src.NatSet :=
  r.foldl (init := .leaf) fun s l =>
    match F.blocks[l]? with
    | some b =>
        let reads := b.body.toList.flatMap Stmt.uses ++ b.term.uses ++ b.term.edgeUses
        reads.foldl (fun s x => if defs.contains x then s else Src.NatSet.insert s x) s
    | none => s

private def blockMaySimplify (jParams : Src.NatSet) (b : Block) : Bool :=
  !b.cold &&
    ((match b.term with | .br .. | .brOvf .. => true | _ => false) ||
      b.body.any fun s =>
        (match s with
         | .assign _ (.load ..) | .assign _ (.select ..) | .assign _ (.test ..) => true
         | _ => false) ||
        s.uses.any jParams.contains)

/-- Whether splitting a slow exit into join `j` with region `r` can simplify hot code: either `r`
is a 1-block empty relay (`j` merges directly into its fast predecessor), or a hot block of `r`
has a branch, overflow check, load, select/test, or statement using a parameter of `j`. -/
def regionWorthSplitting (F : Func) (j : Label) (r : List Label) : Bool :=
  match F.blocks[j]? with
  | none => false
  | some bj =>
      (r == [j] && bj.body.isEmpty) ||
        let jParams := Src.NatSet.ofList bj.params
        r.any fun l => (F.blocks[l]?.map (blockMaySimplify jParams)).getD false

private def regionEntersHdr (F : Func) (hdrs : Src.NatSet) (r : List Label) : Bool :=
  r.any fun l => (F.succs l).any hdrs.contains

/-- Whether the copy of region `r` for the slow block `src` keeps the validator's clock and SSA:
every edge of `r` into a header `t` either goes forward or to a header before `src`, and no
register `r` defines is live into `t` (`liveIn` excludes `t`'s parameters, which the edge binds). -/
def exitAdmissible (F : Func) (hdrs : Src.NatSet) (liveIn : Array Src.NatSet) (src : Label)
    (r : List Label) (defs : Src.NatSet) : Bool :=
  r.all fun l =>
    (F.succs l).all fun t =>
      !hdrs.contains t ||
        ((l < t || t < src) &&
          ((liveIn[t]?.getD .leaf).toList.all fun (x, _) => !defs.contains x))

/-- The slow exits `slowExitFunc` copies, in label order of their slow blocks, while the copies
together stay within `budget` blocks. -/
def chooseSlowExits (F : Func) (budget : Nat) : List SlowExit :=
  let raw := rawSlowExitEdges F
  if raw.isEmpty then []
  else
    let hdrList := TagUnswitch.loopHeaders F
    let hdrs := Src.NatSet.ofList hdrList
    let edges := raw.filter fun (_, j) => !hdrs.contains j
    if edges.isEmpty then []
    else
      let edgeFuel := F.edgeCount + 1
      let hasHdrs := !hdrList.isEmpty
      let cands := edges.filterMap fun (s, j) =>
        match exitRegionBounded F hdrs edgeFuel budget j with
        | none => none
        | some r =>
            if regionWorthSplitting F j r then some (s, j, r) else none
      if cands.isEmpty then []
      else
        let needsLive := hasHdrs && cands.any fun (_, _, r) => regionEntersHdr F hdrs r
        let liveIn := if needsLive then computeLiveIn F else #[]
        let ordered := cands.mergeSort fun a b => a.2.2.length ≤ b.2.2.length
        let (_, chosen) := ordered.foldl (init := (budget, ([] : List SlowExit)))
          fun (left, acc) (s, j, r) =>
            if r.length ≤ left then
              let ok := !needsLive || !regionEntersHdr F hdrs r ||
                exitAdmissible F hdrs liveIn s r (regionDefs F r)
              if ok then (left - r.length, { src := s, join := j, region := r } :: acc)
              else (left, acc)
            else (left, acc)
        chosen.mergeSort fun a b => a.src ≤ b.src

/-- `t` with every edge target replaced by `tgt` of it. -/
def retargetTerm (tgt : Label → Label) (t : Term) : Term :=
  t.setEdges (t.edges.map fun e => { e with target := tgt e.target })

/-- The copy of block `b` in a region whose defined registers move by `off` (`kept`: the
registers the region reads but does not define), its edges retargeted by `tgt`. -/
def exitCopyBlock (kept : Src.NatSet) (off : Nat) (tgt : Label → Label) (b : Block) : Block :=
  { params := b.params.map (fastMapReg kept off)
    body := b.body.map (fastMapStmt kept off)
    term := retargetTerm tgt (fastMapTerm kept off 0 b.term)
    cold := true }

/-- `F` with each slow exit of `chooseSlowExits` redirected into its own copy of the join's
region; `none` when there is none. Copy `k` (from `0`) moves the registers it defines by
`(k + 1) * nextFreshVReg F`, above every register of `F` and of the other copies. -/
def slowExitFunc (F : Func) : Option Func :=
  let n := F.blocks.size
  let budget := min (4 * n) (2500 - n)
  let exits := chooseSlowExits F budget
  if exits.isEmpty then none
  else
    let fresh := nextFreshVReg F
    let lenAt : Src.NatMap Nat :=
      exits.foldl (init := .leaf) fun m x => m.insert x.src x.region.length
    -- The new label of every original block: its label plus the copies placed before it.
    let (mainLbl, _) := (List.range n).foldl (init := ((#[] : Array Label), 0))
      fun (acc, before) l =>
        let before := before + (lenAt.get? l).getD 0
        (acc.push (l + before), before)
    let newMain (l : Label) : Label := mainLbl[l]?.getD l
    let copies : List (SlowExit × Nat) := exits.zipIdx
    let copyAt : Src.NatMap (SlowExit × Nat) :=
      copies.foldl (init := .leaf) fun m (x, k) => m.insert x.src (x, k)
    let copyOf (x : SlowExit) (k : Nat) : List Block :=
      let base := newMain x.src - x.region.length
      let idx : Src.NatMap Nat :=
        x.region.zipIdx.foldl (init := .leaf) fun m (l, i) => m.insert l (base + i)
      let defs := regionDefs F x.region
      let kept := regionKept F x.region defs
      let off := (k + 1) * fresh
      let tgt (t : Label) : Label := (idx.get? t).getD (newMain t)
      x.region.filterMap fun l => (F.blocks[l]?).map (exitCopyBlock kept off tgt)
    let mainBlock (l : Label) (b : Block) : Block :=
      match copyAt.get? l with
      | some (x, _) =>
          let into := newMain x.src - x.region.length +
            ((x.region.zipIdx.find? (·.1 == x.join)).map (·.2)).getD 0
          { b with term := retargetTerm (fun t => if t == x.join then into else newMain t) b.term }
      | none => { b with term := retargetTerm newMain b.term }
    let blocks : List Block := (List.range n).flatMap fun l =>
      match F.blocks[l]? with
      | none => []
      | some b =>
          let pre := match copyAt.get? l with
            | some (x, k) => copyOf x k
            | none => []
          pre ++ [mainBlock l b]
    some { F with blocks := blocks.toArray }

end IxCC.Lir.Opt
