import IxCC.Lir.Opt.TagUnswitch

/-!
# Set-guard loop peeling, the producer of a validated stage of `Lir.Opt.run` (`Lir.Opt.GuardPeel`)

On the plain-RC route `dst.set i v h` erases to `if i < dst.size then <store> else dst`: the
guard is the source's own no-op branch, so no pass may drop it on the strength of the erased
proof. In a loop that stores into `dst` it costs four instructions per iteration
(`load [dst + 8]`, the tagged length `2·len + 1`, the compare and the branch), although the
length of `dst` never changes in the loop and the loop's own test `i < n` already bounds the
index.

`peelFunc` removes it where the compiled code itself shows it cannot fail. For a loop whose
header tests `br ult.64 iv, lim` and whose block `g` holds the guard
`lr := load.64 [arr + 8]; tl := addr [lr + lr + 1]; br ult.64 iv, tl` (`lr` and `tl` defined
anywhere in the loop), with every store of the
loop into `arr`:

```
ph ──► P (one iteration, a copy of the region the header dominates, loads [arr + 8] itself)
         │ back edges
         ▼
         M(params): br ult.64 lim, 2^58 ─► V: br ule.64 lim, tl_P ─► F (the loop, no guard)
                         │ else                  │ else
                         └──────────► S (the loop as it was) ◄┘
```

In `F` the guard's block jumps straight to its in-bounds arm (and so does `arr`'s own bounds test on
the raw index `iv >>> 1` against `lr`, under a third guard `lim >>> 1 ≤ lr_P`), and every use of `lr`, `tl` reads
the peeled iteration's `lr_P`, `tl_P`. A *source* array `s` (another array defined above the
loop whose length the loop loads once, `ls := load [s + 8]`, and tests the raw index against) is
versioned the same way under three more guards, `lim >>> 1 ≤ ls_P` and the ring-gap pair
`(lim >>> 1) <<< 3 ≤ (s + 8) - (arr + 24)`, `8 ≤ (arr + 24) - (s + 8)`, from which the
validator's `ringGapDisjoint` keeps `[s + 8]` across the loop's stores into `arr`; if the
validator refuses that, the loop is versioned on the destination's guard alone. Nothing is
loaded speculatively: the lengths are read by
the peeled iteration, which the source executes too. The layout keeps every entry into `S`
and `F` a forward hop and every source back edge a backward target edge (the relays sit before
`S`, `F` and `P`, and `P` comes last).

**Soundness does not depend on this file.** `versionFunc` is the producer of
`Lir.Opt.runLoopVersion`, a validated stage of `Lir.Opt.run`: a function's result is kept only
where the trusted validator `checkProgramWithPlan` accepts it (`runLoopVersion_sim`, proved for
any producer). The default plan inference (`inferFuncPlan`) keeps, at a loop header, only the
source registers defined in its dominators; the invariant at `F`'s header needs the source's
own `lr` from the previous iteration, so the plan comes from `inferFuncPlanAllDefs`. (`produce`
is the earlier certificate-producer form, which shipped that plan in the certificate; tests.)
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt.GuardPeel

open IxCC.Lir (VReg Label Arg Addr Base Rhs Stmt Edge Term Block Func Program)
open IxCC.Lir.Opt (naturalLoopNodes defBlockMap nextFreshVReg pruneUnreachable checkFuncWithPlan
  inferFuncPlan inferFuncPlanAllDefs FuncPlan ProgPlan)
open IxCC.Lir.Opt.TagUnswitch (rv rStmt rTerm rEdge loopHeaders maxLoopBlocks maxRegionBlocks
  maxFuncBlocks trivialStub)

/-- A loop's set guard: block `g` holds `lr := load.64 [arr + 8]`, `tl := addr [lr + lr·1 + 1]`
(the array's tagged length) and ends in `br ult.64 iv, tl -> gt, _`. -/
structure SetGuard where
  g : Label
  arr : VReg
  lr : VReg
  tl : VReg
  gt : Edge

/-- `lr := load.64 [arr + 8]` (an array's length word); returns `(lr, arr)`. -/
def lenLoad? : Stmt → Option (VReg × VReg)
  | .assign lr (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }) => some (lr, arr)
  | _ => none

/-- `tl := addr [lr + lr·1 + 1]`, the tagged form of length `lr`; returns `tl`. -/
def tagLen? (lr : VReg) : Stmt → Option VReg
  | .assign tl (.addr { base := some (.v l1), index := some (l2, .one), disp := 1 }) =>
      if l1 == lr && l2 == lr then some tl else none
  | _ => none

/-- The set guard of block `g` on the loop index `iv`, if it has one, over an array defined
above the loop: `tl` and `lr` may be defined in any block of the loop (`loopBody`), e.g. when the
length load is shared with a bounds test of the same array earlier in the iteration. -/
def setGuardIn (iv : VReg) (above : VReg → Bool) (inLoop : Label → Bool) (loopBody : List Stmt)
    (g : Label) (blk : Block) : Option SetGuard :=
  match blk.term with
  | .br .ult .w64 (.v x) (.v tl) gt gf =>
      if x != iv || !inLoop gt.target || !inLoop gf.target then none
      else loopBody.findSome? fun s =>
        match lenLoad? s with
        | some (lr, arr) =>
            if above arr && loopBody.any (fun s' => tagLen? lr s' == some tl) then
              some { g, arr, lr, tl, gt }
            else none
        | none => none
  | _ => none

/-- `2^58`: with `lim < 2^58` the validator keeps `[arr + 8]` across the loop's stores
`[arr + idx·8 + 24]` (`symAddrDisjointEx`). -/
def lim58 : Lir.Word := UInt64.ofNat (2 ^ 58)

/-- The most source arrays one loop is versioned on (each adds three guards; `checkEdge`'s
`maxEdgeHops` bounds the chain from the peeled latch to `F`). -/
def maxSrc : Nat := 3

/-- Peel and version the loop at header `h` of `G` (see the module doc). Every new block is
appended; the old region becomes unreachable (removed by `pruneUnreachable`). -/
def peelAt (G : Func) (h : Label) (withSrc : Bool := true) : Option Func := do
  let n := G.blocks.size
  if h == 0 || h ≥ n then none
  let doms := G.dominators
  let preds := G.preds
  let backSrcs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
  if backSrcs.isEmpty then none
  let loopNodes := naturalLoopNodes n preds h backSrcs
  let loopList := (loopNodes.toList.map Prod.fst).mergeSort (· ≤ ·)
  if loopList.length > maxLoopBlocks then none
  let hdr ← G.blocks[h]?
  if hdr.cold then none
  let blocksOf : List Block := loopList.filterMap fun b => G.blocks[b]?
  if blocksOf.length != loopList.length then none
  if blocksOf.any (fun blk => blk.body.any fun | .call .. => true | _ => false) then none
  -- only loops whose pointer-tag tests are gone (`TagUnswitch`'s fast copies): the original
  -- loop keeps them, and its no-op path for the empty immediate bypasses the guard
  if blocksOf.any (fun blk => (TagUnswitch.tagTest? blk.term).isSome) then none
  let defMap := defBlockMap G
  let above (x : VReg) : Bool :=
    match defMap.get? x with
    | some db => db != h && Lir.Func.dominates doms db h
    | none => false
  -- the loop's upper-bound test `iv < lim` (body in the loop, exit outside), either directly at
  -- `h` or reachable through up to 5 single-predecessor prefix hops (e.g. after a fuel guard)
  let limOk : Arg → Bool
    | .imm _ => true
    | .v x => above x
  let matchUpper (c : Lir.Cond) (a b : Arg) (onTrue : Bool) : Option (VReg × Arg) :=
    match (if onTrue then c else Lir.Opt.condNegate c), a, b with
    | .ult, .v iv, lim => if hdr.params.contains iv && limOk lim then some (iv, lim) else none
    | .ugt, lim, .v iv => if hdr.params.contains iv && limOk lim then some (iv, lim) else none
    | _, _, _ => none
  let rec findUpper (cur : Label) : Nat → Option (Label × VReg × Arg)
    | 0 => none
    | fuel + 1 =>
        match G.blocks[cur]? with
        | none => none
        | some blk =>
            match blk.term with
            | .jump e =>
                if e.args.isEmpty && e.target != h && loopNodes.contains e.target &&
                   (preds[e.target]?.getD []).length == 1 then
                  findUpper e.target fuel
                else none
            | .br c .w64 a b t f =>
                let tryArm (inArm outArm : Edge) (onTrue : Bool) : Option (Label × VReg × Arg) :=
                  if loopNodes.contains inArm.target && !loopNodes.contains outArm.target then
                    match matchUpper c a b onTrue with
                    | some (iv, lim) => some (cur, iv, lim)
                    | none =>
                        if inArm.args.isEmpty && inArm.target != h &&
                           (preds[inArm.target]?.getD []).length == 1 then
                          findUpper inArm.target fuel
                        else none
                  else none
                (tryArm t f true).orElse fun _ => tryArm f t false
            | _ => none
  let (upperBlk, iv, lim) ← findUpper h 5
  let loopBody : List Stmt := blocksOf.flatMap fun blk => blk.body.toList
  let sg ← loopList.findSome? fun b =>
    if Lir.Func.dominates doms upperBlk b then
      G.blocks[b]?.bind (setGuardIn iv above loopNodes.contains loopBody b)
    else none
  -- every store of the loop is into `arr`, and there is one (the guard is a `set`'s)
  let storeBases := blocksOf.flatMap fun blk => blk.body.toList.filterMap fun
    | .store _ m _ => some m.base
    | _ => none
  if storeBases.isEmpty || storeBases.any (· != some (Base.v sg.arr)) then none
  -- every iteration that comes back has passed the guard's block
  if !backSrcs.all (fun b => Lir.Func.dominates doms sg.g b) then none
  -- the region the header dominates (excluding any dominated cold non-`h` loop whose blocks do not
  -- reference any register defined inside `region`, e.g. a cold big-Nat overflow fallback loop
  -- entered via explicit jump arguments from a cold exit)
  let domByH := (List.range n).filter fun b => Lir.Func.dominates doms h b
  let coldLoopHdrs := domByH.filter fun b =>
    b != h && (G.blocks[b]?.map (·.cold)).getD false &&
    (preds[b]?.getD []).any fun p => Lir.Func.dominates doms b p
  let region := domByH.filter fun b =>
    !(coldLoopHdrs.any fun ch => Lir.Func.dominates doms ch b)
  if region.length > maxRegionBlocks then none
  if region.any (fun b => b != h && (preds[b]?.getD []).any fun p => Lir.Func.dominates doms b p) then none
  let regSet := Src.NatSet.ofList region
  let regDefSet := Src.NatSet.ofList (region.flatMap fun b =>
    match G.blocks[b]? with | some blk => blk.defs | none => [])
  if domByH.any (fun b => !regSet.contains b &&
      match G.blocks[b]? with
      | some blk =>
          blk.body.any (fun s => s.uses.any regDefSet.contains) ||
          blk.term.uses.any regDefSet.contains ||
          blk.term.edgeUses.any regDefSet.contains
      | none => false) then none
  -- a dedicated preheader `ph` ending in `jump h`
  let outside := ((preds[h]?.getD []).filter fun p => !loopNodes.contains p).eraseDups
  let ph ← match outside with | [ph] => some ph | _ => none
  let phBlk ← G.blocks[ph]?
  let eToH ← match phBlk.term with
    | .jump e => if e.target == h then some e else none
    | _ => none
  -- `arr`'s own bounds test on the raw index `x := iv >>> 1` against `lr` (an array both read and
  -- written, e.g. the multiply row's accumulator): `F` takes its in-bounds arm too, under a third
  -- guard `lim >>> 1 ≤ lr_P` (the raw form, which the validator's `ultTrans` uses)
  let rawIdx : List VReg := loopBody.filterMap fun
    | .assign x (.bin .shr .w64 (.v y) (.imm 1)) => if y == iv then some x else none
    | _ => none
  -- the in-bounds arm of a bounds test of the raw index against one of the lengths `ls`
  let boundsIn (ls : List VReg) (t : Term) : Option Edge :=
    match t with
    | .br .uge .w64 (.v x) (.v l) _ f => if ls.contains l && rawIdx.contains x then some f else none
    | .br .ult .w64 (.v x) (.v l) t _ => if ls.contains l && rawIdx.contains x then some t else none
    | _ => none
  let hasBounds : Bool := blocksOf.any fun blk => (boundsIn [sg.lr] blk.term).isSome
  let k := if hasBounds then 1 else 0
  -- a loop-invariant stride `step` added to `iv` by `brOvf .addC` in a block dominated by
  -- `upperBlk`: under `step < 2^58` (with `iv < lim < 2^58`) the addition cannot overflow,
  -- so `F` folds the `brOvf .addC` to a plain wrapping `.bin .add .w64`
  let ovfStep? : Option VReg :=
    loopList.findSome? fun b =>
      if !Lir.Func.dominates doms upperBlk b then none
      else match G.blocks[b]? with
      | some blk =>
          match blk.term with
          | .brOvf .addC _ (.v a) (.v s) okE _ =>
              if okE.args.isEmpty then
                if a == iv && above s then some s
                else if s == iv && above a then some a
                else none
              else none
          | _ => none
      | none => none
  let ovfK := if ovfStep?.isSome then 1 else 0
  -- the source arrays (`withSrc`): another array `s` defined above the loop whose length the loop
  -- loads once, `ls := load.64 [s + 8]`, and tests the raw index against. `F` reuses the peeled
  -- iteration's `ls_P` and takes the in-bounds arm, under `lim >>> 1 ≤ ls_P` and the two ring-gap
  -- guards `(lim >>> 1) <<< 3 ≤ (s + 8) - (arr + 24)`, `8 ≤ (arr + 24) - (s + 8)`, with which the
  -- validator keeps `[s + 8]` across the stores into `arr` (`ringGapDisjoint`)
  let srcLens : List (VReg × VReg) :=
    if !withSrc then []
    else
      let loads := loopBody.filterMap fun st =>
        match lenLoad? st with
        | some (ls, a) => if a != sg.arr && above a then some (ls, a) else none
        | none => none
      (loads.filter fun (ls, a) =>
        loads.all (fun (ls', a') => a' != a || ls' == ls) &&
        blocksOf.any fun blk => (boundsIn [ls] blk.term).isSome).take (maxSrc - k)
  let lensF : List VReg := sg.lr :: srcLens.map Prod.fst
  -- layout: the relays (`M`, the guards `V_i`, one relay into `S` per guard, `Rf`), then `S`, `F`, `P`
  let r := region.length
  let gN := 2 + k + ovfK + 3 * srcLens.length
  let mL := n
  let rfL := n + 2 * gN
  let sBase := rfL + 1
  let fBase := sBase + r
  let pBase := fBase + r
  let idx : Src.NatMap Nat := region.zipIdx.foldl (init := .leaf) fun m (b, i) => m.insert b i
  let labS (l : Label) : Label := match idx.get? l with | some i => sBase + i | none => l
  let labF (l : Label) : Label := match idx.get? l with | some i => fBase + i | none => l
  let labP (l : Label) : Label :=
    if l == h then mL else match idx.get? l with | some i => pBase + i | none => l
  let defs := (region.flatMap fun b => match G.blocks[b]? with
    | some blk => blk.defs
    | none => []).eraseDups
  let fresh (base : VReg) : Src.NatMap VReg × VReg :=
    defs.foldl (init := ((Src.NatMap.leaf : Src.NatMap VReg), base)) fun (m, fr) v =>
      (m.insert v fr, fr + 1)
  let (renS, fr1) := fresh (nextFreshVReg G)
  let (renP, fr2) := fresh fr1
  let (renF0, fr3) := fresh fr2
  let lrP := rv renP sg.lr
  let tlP := rv renP sg.tl
  let renF := srcLens.foldl (init := (renF0.insert sg.lr lrP).insert sg.tl tlP)
    fun m (ls, _) => m.insert ls (rv renP ls)
  let mParams := (List.range hdr.params.length).map (fr3 + ·)
  let copy (ren : Src.NatMap VReg) (lab : Label → Label) (blk : Block) : Block :=
    { params := blk.params.map (rv ren), body := blk.body.map (rStmt ren)
      term := rTerm ren lab blk.term, cold := blk.cold }
  let sBlocks := region.filterMap fun b => G.blocks[b]?.map (copy renS labS)
  let pBlocks := region.filterMap fun b => G.blocks[b]?.map (copy renP labP)
  -- in `F` every other read of `arr`'s length is the peeled iteration's too (the validator
  -- reads a source load of `[arr + 8]` from its memory invariant, a target load from memory)
  let reuseLen (s : Stmt) : Stmt :=
    match lenLoad? s with
    | some (x, a) => if a == sg.arr then .assign x (.arg (.v sg.lr)) else s
    | none => s
  -- `lr`, `tl` and the source lengths themselves are dropped from `F` (they are `lr_P`, `tl_P`,
  -- `ls_P` there)
  let keep (s : Stmt) : Bool :=
    lenLoad? s != some (sg.lr, sg.arr) && tagLen? sg.lr s != some sg.tl &&
    !(srcLens.any fun p => lenLoad? s == some p)
  let fBlocks := region.filterMap fun b => G.blocks[b]?.map fun blk =>
    let body := (blk.body.filter keep).map reuseLen
    if b == sg.g then
      { params := blk.params.map (rv renF), body := body.map (rStmt renF)
        term := .jump (rEdge renF labF sg.gt), cold := blk.cold }
    else
      match (if loopNodes.contains b then boundsIn lensF blk.term else none) with
      | some okE =>
          { params := blk.params.map (rv renF), body := body.map (rStmt renF)
            term := .jump (rEdge renF labF okE), cold := blk.cold }
      | none =>
          let ovfFold? : Option (Stmt × Edge) :=
            match ovfStep? with
            | some step =>
                if loopNodes.contains b && Lir.Func.dominates doms upperBlk b then
                  match blk.term with
                  | .brOvf .addC x (.v a) (.v s) okE _ =>
                      if okE.args.isEmpty && ((a == iv && s == step) || (s == iv && a == step)) then
                        some (.assign (rv renF x) (.bin .add .w64 (.v (rv renF a)) (.v (rv renF s))), okE)
                      else none
                  | _ => none
                else none
            | none => none
          match ovfFold? with
          | some (addSt, okE) =>
              { params := blk.params.map (rv renF), body := body.map (rStmt renF) |>.push addSt
                term := .jump (rEdge renF labF okE), cold := blk.cold }
          | none =>
              { params := blk.params.map (rv renF), body := body.map (rStmt renF)
                term := rTerm renF labF blk.term, cold := blk.cold }
  let toArgs := mParams.map Arg.v
  -- `M`'s body (the only relay with one): `lim >>> 1`, and for the source arrays `(lim >>> 1) <<< 3`,
  -- `arr + 24` and per array `s + 8`, `(s + 8) - (arr + 24)`, `(arr + 24) - (s + 8)`
  let halfLim : VReg := fr3 + hdr.params.length
  let t3 : VReg := halfLim + 1
  let tb : VReg := halfLim + 2
  let srcRegs : List (VReg × VReg × VReg × VReg) :=
    srcLens.zipIdx.map fun ((ls, _), i) => (ls, halfLim + 3 + 3 * i, halfLim + 4 + 3 * i, halfLim + 5 + 3 * i)
  let mBody : Array Stmt :=
    (if hasBounds || !srcLens.isEmpty then #[.assign halfLim (.bin .shr .w64 lim (.imm 1))] else #[]) ++
    (if srcLens.isEmpty then #[] else
      #[.assign t3 (.bin .shl .w64 (.v halfLim) (.imm 3)),
        .assign tb (.addr { base := some (.v sg.arr), index := none, disp := 24 })]) ++
    (srcLens.zip srcRegs).foldl (init := (#[] : Array Stmt)) fun acc ((_, s), (_, ta, t1, t2)) =>
      acc ++ #[.assign ta (.addr { base := some (.v s), index := none, disp := 8 }),
               .assign t1 (.bin .sub .w64 (.v ta) (.v tb)),
               .assign t2 (.bin .sub .w64 (.v tb) (.v ta))]
  -- the guards, in order: `lim < 2^58` (in `M`), `lim ≤ tl_P`, `lim >>> 1 ≤ lr_P` (with `arr`'s own
  -- bounds test), then per source array its bound and its two ring-gap guards
  let conds : List (Lir.Cond × Arg × Arg) :=
    [(.ult, lim, .imm lim58), (.ule, lim, .v tlP)] ++
    (if hasBounds then [(.ule, .v halfLim, .v lrP)] else []) ++
    (match ovfStep? with | some s => [(.ult, .v s, .imm lim58)] | none => []) ++
    srcRegs.flatMap fun (ls, _, t1, t2) =>
      [(.ule, .v halfLim, .v (rv renP ls)), (.uge, .v t1, .v t3), (.uge, .v t2, .imm 8)]
  let toS : Block := { params := [], body := #[], cold := true, term := .jump { target := labS h, args := toArgs } }
  let guardBlocks : List Block := conds.zipIdx.map fun ((c, a, b), i) =>
    { params := if i == 0 then mParams else [], cold := hdr.cold
      body := if i == 0 then mBody else #[]
      term := .br c .w64 a b { target := if i + 1 < gN then n + i + 1 else rfL } { target := n + gN + i } }
  let relays : List Block :=
    guardBlocks ++ List.replicate gN toS ++
    [{ params := [], body := #[], cold := hdr.cold, term := .jump { target := labF h, args := toArgs } }]
  let hP := pBase + (idx.get? h).getD 0
  let G1 := G.blocks.set! ph { phBlk with term := .jump { eToH with target := hP } }
  return { G with blocks := G1 ++ (relays ++ sBlocks ++ fBlocks ++ pBlocks).toArray }

/-- Every qualifying loop of `G` peeled and versioned (headers of the original `G`, innermost
first; new blocks are appended, so earlier labels do not move), then the old regions removed. No
`gvnFunc` here: with a constant start index it would fold a peeled latch to an empty block, which
the plan inference would take for an exit trampoline. -/
def peelLoops (G : Func) (withSrc : Bool := true) : Func :=
  let n := G.blocks.size
  let H := (loopHeaders G).foldl (init := G) fun cur h =>
    if cur.blocks.size > 3 * n + 4 * TagUnswitch.maxGrowth then cur
    else (peelAt cur h withSrc).getD cur
  if H == G then G else pruneUnreachable H

/-- `peelLoops` on the unswitched function `G` of source function `F`, kept with the plan
`inferFuncPlanAllDefs` infers only if the proved validator accepts that plan: first with the
source arrays versioned too, then (if that is refused) with the destination's guard alone. -/
def peelFunc (F G : Func) : Option (Func × FuncPlan) :=
  if trivialStub G || G.blocks.size > maxFuncBlocks then none
  else
    let attempt (H : Func) : Option (Func × FuncPlan) :=
      if H == G || H.blocks.size > maxFuncBlocks then none
      else
        let pl := inferFuncPlanAllDefs F H
        if checkFuncWithPlan F H pl then some (H, pl) else none
    let H1 := peelLoops G true
    match attempt H1 with
    | some r => some r
    | none =>
        let H0 := peelLoops G false
        if H0 == H1 then none else attempt H0

/-- The producer of `Lir.Opt.runLoopVersion` on one function: `TagUnswitch.unswitchFunc`, then
`peelFunc` on its result; the result with a plan the proved validator accepts (`inferFuncPlanAllDefs`'s
after the peel, `inferFuncPlan`'s after the unswitch alone), or `none` when neither applies. -/
def versionFunc (F : Func) : Option (Func × FuncPlan) :=
  let G := TagUnswitch.unswitchFunc F
  if G == F then none
  else match peelFunc F G with
    | some r => some r
    | none => some (G, inferFuncPlan F G)

/-- The plain-RC `--opt` certificate producer's loop stage on `p` (the output of `Lir.Opt.run`):
`TagUnswitch.unswitchProgram`, then `peelFunc` on every function the unswitch changed. Returns
the program and, when some function was peeled, a plan for every changed function (`peelFunc`'s
for the peeled ones, `inferFuncPlan`'s for the others), which the certificate must carry. With
`allowPlan = false` nothing is peeled. -/
def produce (p : Program) (allowPlan : Bool := true) : Program × Option ProgPlan :=
  let q := TagUnswitch.unswitchProgram p
  if !allowPlan then (q, none)
  else
    let step : Array (Func × Option FuncPlan) := (List.range q.funcs.size).toArray.map fun fi =>
      match p.funcs[fi]?, q.funcs[fi]? with
      | some F, some G =>
          if G == F then (G, none)
          else match peelFunc F G with
            | some (H, pl) =>
                if (H.checkShape q fi).toBool && (H.checkSsa fi).toBool then (H, some pl) else (G, none)
            | none => (G, none)
      | _, some G => (G, none)
      | _, none => (default, none)
    if step.all (·.2.isNone) then (q, none)
    else
      let r : Program := { q with funcs := step.map Prod.fst }
      let plan : ProgPlan := { funcs := (List.range r.funcs.size).toArray.map fun fi =>
        match p.funcs[fi]?, r.funcs[fi]?, step[fi]? with
        | some F, some H, some (_, pl?) =>
            if H == F then none else some (pl?.getD (inferFuncPlan F H))
        | _, _, _ => none }
      (r, some plan)

end IxCC.Lir.Opt.GuardPeel
