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

/-- Blocks reachable from block `0` along non-cold blocks only. Any block with `false` is either
marked cold or only reachable through cold blocks. -/
private def hotReachableBlocks (F : Func) : Array Bool :=
  let n := F.blocks.size
  if n == 0 then #[]
  else
    let rec go : Nat → List Label → Array Bool → Array Bool
      | 0, _, vis => vis
      | _, [], vis => vis
      | fuel + 1, l :: todo, vis =>
          let (todo', vis') := (F.succs l).foldl (init := (todo, vis)) fun (td, vs) t =>
            if h : t < vs.size then
              if vs[t] then (td, vs)
              else if (F.blocks[t]?.map (·.cold)).getD true then (td, vs)
              else (t :: td, vs.set t true)
            else (td, vs)
          go fuel todo' vis'
    go (n + 1) [0] ((Array.replicate n false).set! 0 true)

/-- Cold non-entry blocks jumping with arguments into a hot-reachable non-entry block. -/
private def coldArgJumps (F : Func) : List (Label × Label) :=
  let hotReach := hotReachableBlocks F
  (List.range F.blocks.size).filterMap fun s =>
    match F.blocks[s]? with
    | none => none
    | some b =>
        match b.term with
        | .jump e =>
            let hotJoin := hotReach[e.target]?.getD false
            if s != 0 && b.cold && !e.args.isEmpty && e.target != 0 && hotJoin then
              some (s, e.target)
            else none
        | _ => none

/-- Whether cold block `s` contains a call or reaches one backward through cold predecessor blocks
(covering slow paths whose trailing join or cold slow-loop exit block lies after a cold call). -/
private def coldHasCallAnc (F : Func) (preds : Array (List Label)) (s : Label) : Bool :=
  let rec go : Nat → List Label → Src.NatSet → Bool
    | 0, _, _ => false
    | _, [], _ => false
    | fuel + 1, l :: todo, seen =>
        match F.blocks[l]? with
        | none => go fuel todo seen
        | some b =>
            if !b.cold then go fuel todo seen
            else if blockCalls b then true
            else
              let (todo', seen') := (preds[l]?.getD []).foldl (init := (todo, seen))
                fun (td, sn) p =>
                  if sn.contains p then (td, sn) else (p :: td, sn.insert p)
              go fuel todo' seen'
  go (F.blocks.size + 1) [s] (Src.NatSet.insert .leaf s)

/-- Whether hot block `j` is a `reuse` publish join: non-cold, parameterized, and starting with
a `.store` whose base address is one of `j.params` (so splitting cold free-list / bump-alloc
predecessors out of `j` leaves the hot `reset`/`reuse` predecessor as sole pred, enabling
`dseFunc` + `isSelfStore` to delete redundant shell and unchanged field stores). -/
private def isReusePubJoin (F : Func) (j : Label) : Bool :=
  match F.blocks[j]? with
  | none => false
  | some b =>
      !b.cold && !b.params.isEmpty &&
      match (b.body[0]? : Option Stmt) with
      | some (Stmt.store _ m _) =>
          match m.base with
          | some (.v p) => b.params.contains p
          | _ => false
      | _ => false

/-- Raw candidate slow-exit edges of `F` before loop-header filtering: a cold non-entry block
with a call (directly or reachable backward through cold predecessors), or any cold arg-jump
into a `reuse` publish join (`isReusePubJoin`), that jumps with arguments into a hot non-entry
block. -/
private def rawSlowExitEdges (F : Func) : List (Label × Label) :=
  let jumps := coldArgJumps F
  if jumps.isEmpty then []
  else if jumps.all fun (s, _) => (F.blocks[s]?.map blockCalls).getD false then jumps
  else
    let preds := F.preds
    jumps.filter fun (s, j) => coldHasCallAnc F preds s || isReusePubJoin F j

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
      let hasPub := edges.any fun (_, j) => isReusePubJoin F j
      let liveInPub := if hasPub then computeLiveIn F else #[]
      let pubSingleOk (s j : Label) : Bool :=
        isReusePubJoin F j &&
          let defs := regionDefs F [j]
          (F.succs j).all fun t =>
            t != j &&
            decide (t ≤ j) == decide (if s < j then t ≤ s else t < s) &&
            ((liveInPub[t]?.getD .leaf).toList.all fun (x, _) => !defs.contains x)
      let cands := edges.filterMap fun (s, j) =>
        if pubSingleOk s j then
          if regionWorthSplitting F j [j] then some (s, j, [j]) else none
        else
          match exitRegionBounded F hdrs edgeFuel budget j with
          | none => none
          | some r =>
              if regionWorthSplitting F j r then some (s, j, r) else none
      if cands.isEmpty then []
      else
        let needsLive := hasHdrs && cands.any fun (_, _, r) => regionEntersHdr F hdrs r
        let liveIn := if needsLive then (if hasPub then liveInPub else computeLiveIn F) else #[]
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
registers the region reads but does not define), its edges retargeted by `tgt`, with cold flag
`cold` (defaulting to `true` for slow-exit copies). -/
def exitCopyBlock (kept : Src.NatSet) (off : Nat) (tgt : Label → Label) (b : Block)
    (cold : Bool := true) : Block :=
  { params := b.params.map (fastMapReg kept off)
    body := b.body.map (fastMapStmt kept off)
    term := retargetTerm tgt (fastMapTerm kept off 0 b.term)
    cold }

/-- Split mixed hot/cold dispatch clusters `(d, m1, m2)` where a hot branch block `d` with
parameters (`d.body.size ≤ 4`, call-free) branches to two 0-stmt, 0-param sole-predecessor hop
blocks `m1 < m2` (`d < m1 < m2`) and `d` has both hot-reachable and effectively-cold predecessors
(all outside `[d, m2]`). Places a hot copy `[d_hot, m1_hot, m2_hot]` immediately after `m2`
(preserving every edge clock direction identically), marks the original cluster cold for cold
predecessors, and redirects hot predecessors to `d_hot` so local GVN can fold proven-hot dispatch
checks without poisoning from cold predecessors. -/
def splitMixedDispatchFunc (F : Func) : Option Func :=
  let n := F.blocks.size
  if n == 0 then none
  else
    let hotReach := hotReachableBlocks F
    let preds := F.preds
    let isHopFrom (d t m2 : Label) : Bool :=
      match F.blocks[t]? with
      | some tb =>
          tb.params.isEmpty && tb.body.isEmpty &&
          (let ps := preds[t]?.getD []
           !ps.isEmpty && ps.all (· == d)) &&
          match tb.term with
          | .jump e => e.target < d || m2 < e.target
          | _ => false
      | none => false
    let defsUnusedOutside (d m1 m2 : Label) (defs : Src.NatSet) : Bool :=
      (List.range n).all fun u =>
        if u == d || u == m1 || u == m2 then true
        else match F.blocks[u]? with
        | none => true
        | some b =>
            b.body.all (fun s => s.uses.all fun x => !defs.contains x) &&
            b.term.uses.all (fun x => !defs.contains x) &&
            b.term.edgeUses.all (fun x => !defs.contains x)
    let rawClusters : List (Label × Label × Label) :=
      (List.range n).filterMap fun d =>
        if d == 0 || !(hotReach[d]?.getD false) then none
        else match F.blocks[d]? with
        | none => none
        | some db =>
            if db.cold || db.params.isEmpty || blockCalls db || db.body.size > 4 then none
            else match db.term with
            | .br _ _ _ _ e1 e2 =>
                if !e1.args.isEmpty || !e2.args.isEmpty then none
                else
                  let t1 := e1.target
                  let t2 := e2.target
                  let m1 := min t1 t2
                  let m2 := max t1 t2
                  if !(d < m1 && m1 < m2 && m2 < n) then none
                  else if !isHopFrom d m1 m2 || !isHopFrom d m2 m2 then none
                  else
                    let ps := preds[d]?.getD []
                    let allOutside := ps.all fun p => p < d || m2 < p
                    let hasHot := ps.any fun p => hotReach[p]?.getD false
                    let hasCold := ps.any fun p => !(hotReach[p]?.getD false)
                    if allOutside && hasHot && hasCold &&
                       defsUnusedOutside d m1 m2 (regionDefs F [d, m1, m2]) then
                      some (d, m1, m2)
                    else none
            | _ => none
    -- Keep pairwise disjoint clusters within the block budget.
    let (_, clustersRev) := rawClusters.foldl (init := (0, ([] : List (Label × Label × Label))))
      fun (minNext, acc) (d, m1, m2) =>
        if (acc.isEmpty || d > minNext) && n + 3 * (acc.length + 1) ≤ 2400 then
          (m2, (d, m1, m2) :: acc)
        else (minNext, acc)
    let clusters := clustersRev.reverse
    if clusters.isEmpty then none
    else
      let fresh := nextFreshVReg F
      let postLenAt : Src.NatMap Nat :=
        clusters.foldl (init := .leaf) fun m (_, _, m2) => m.insert m2 3
      let (mainLbl, _) := (List.range n).foldl (init := ((#[] : Array Label), 0))
        fun (acc, before) l =>
          let post := (postLenAt.get? l).getD 0
          (acc.push (l + before), before + post)
      let newMain (l : Label) : Label := mainLbl[l]?.getD l
      let hotDispMap : Src.NatMap Label :=
        clusters.foldl (init := .leaf) fun m (d, _, m2) => m.insert d (newMain m2 + 1)
      let coldClusterMember : Src.NatSet :=
        clusters.foldl (init := .leaf) fun s (d, m1, m2) =>
          ((s.insert d).insert m1).insert m2
      let clusterAtM2 : Src.NatMap ((Label × Label × Label) × Nat) :=
        clusters.zipIdx.foldl (init := .leaf) fun m (c, k) => m.insert c.2.2 (c, k)
      let hotTarget (t : Label) : Label := (hotDispMap.get? t).getD (newMain t)
      let copyCluster (d m1 m2 : Label) (k : Nat) : List Block :=
        let base := newMain m2 + 1
        let defs := regionDefs F [d, m1, m2]
        let kept := regionKept F [d, m1, m2] defs
        let off := (k + 1) * fresh
        let tgt (t : Label) : Label :=
          if t == d then base
          else if t == m1 then base + 1
          else if t == m2 then base + 2
          else hotTarget t
        [d, m1, m2].filterMap fun l =>
          (F.blocks[l]?).map fun b =>
            exitCopyBlock kept off tgt b b.cold
      let blocks : List Block := (List.range n).flatMap fun l =>
        match F.blocks[l]? with
        | none => []
        | some b =>
            let isColdOrig := coldClusterMember.contains l
            let isHot := !isColdOrig && (hotReach[l]?.getD false)
            let mainB : Block :=
              { b with
                term := retargetTerm (if isHot then hotTarget else newMain) b.term
                cold := b.cold || isColdOrig }
            match clusterAtM2.get? l with
            | some ((d, m1, m2), k) => mainB :: copyCluster d m1 m2 k
            | none => [mainB]
      some { F with blocks := blocks.toArray }

/-- `F` with each slow exit of `chooseSlowExits` redirected into its own copy of the join's
region, or (when none apply) mixed hot/cold dispatch clusters split via `splitMixedDispatchFunc`;
`none` when neither applies. Copy `k` (from `0`) moves the registers it defines by
`(k + 1) * nextFreshVReg F`, above every register of `F` and of the other copies. Copies for
backward slow exits (`x.join ≤ x.src`) sit immediately before `x.src`, and copies for forward
slow exits (`x.src < x.join`) sit immediately after `x.src`, preserving edge clock direction. -/
def slowExitFunc (F : Func) : Option Func :=
  let n := F.blocks.size
  let budget := min (4 * n) (2500 - n)
  let exits := chooseSlowExits F budget
  if exits.isEmpty then splitMixedDispatchFunc F
  else
    let fresh := nextFreshVReg F
    let preLenAt : Src.NatMap Nat :=
      exits.foldl (init := .leaf) fun m x =>
        if x.join ≤ x.src then m.insert x.src x.region.length else m
    let postLenAt : Src.NatMap Nat :=
      exits.foldl (init := .leaf) fun m x =>
        if x.src < x.join then m.insert x.src x.region.length else m
    -- The new label of every original block: its label plus all copies placed before it.
    let (mainLbl, _) := (List.range n).foldl (init := ((#[] : Array Label), 0))
      fun (acc, before) l =>
        let pre := (preLenAt.get? l).getD 0
        let post := (postLenAt.get? l).getD 0
        (acc.push (l + before + pre), before + pre + post)
    let newMain (l : Label) : Label := mainLbl[l]?.getD l
    let copies : List (SlowExit × Nat) := exits.zipIdx
    let copyAt : Src.NatMap (SlowExit × Nat) :=
      copies.foldl (init := .leaf) fun m (x, k) => m.insert x.src (x, k)
    let copyBase (x : SlowExit) : Label :=
      if x.join ≤ x.src then newMain x.src - x.region.length else newMain x.src + 1
    let copyOf (x : SlowExit) (k : Nat) : List Block :=
      let base := copyBase x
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
          let into := copyBase x +
            ((x.region.zipIdx.find? (·.1 == x.join)).map (·.2)).getD 0
          { b with term := retargetTerm (fun t => if t == x.join then into else newMain t) b.term }
      | none => { b with term := retargetTerm newMain b.term }
    let blocks : List Block := (List.range n).flatMap fun l =>
      match F.blocks[l]? with
      | none => []
      | some b =>
          match copyAt.get? l with
          | some (x, k) =>
              if x.join ≤ x.src then copyOf x k ++ [mainBlock l b]
              else [mainBlock l b] ++ copyOf x k
          | none => [mainBlock l b]
    some { F with blocks := blocks.toArray }

end IxCC.Lir.Opt
