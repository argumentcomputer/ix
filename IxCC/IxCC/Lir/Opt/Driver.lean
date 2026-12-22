import IxCC.Lir.Opt.Check
import IxCC.Lir.Opt.Gvn
import IxCC.Lir.Opt.Licm
import IxCC.Lir.Opt.Inline
import IxCC.Lir.Opt.Unroll
import IxCC.Lir.Opt.IfConv
import IxCC.Lir.Opt.MergeJump
import IxCC.Lir.Opt.SinkLoad
import IxCC.Lir.Opt.GuardPeel
import IxCC.Lir.Opt.LoopVersion
import IxCC.Lir.Opt.SlowExit
import IxCC.Lir.Opt.TailLoop
import IxCC.Lir.Opt.Trmc
import IxCC.Lir.Opt.Trace
import IxCC.Lir.WellFormed

/-!
# Validated Lir SSA optimizer driver (`Lir.Opt.run` & `Lir.Opt.validateCert`)

Combines the validated intra-procedural optimizer (`runLocal`: `gvnFunc → licmFunc → gvnFunc`
gated by `Lir.Opt.check`) with the directly-proved structural passes:
- `inlineTailLoop`: bounded non-recursive `.tail` helper inlining (`Lir.Opt.Inline`)
- `inlineHelpersLoop`: bounded non-recursive helper inlining (`Lir.Opt.Inline`)
- `versionOddLoop`: odd-fixnum loop versioning for tagged scalar loops (`Lir.Opt.Unroll`)
- `ifConvLoop`: branchless diamond if-conversion (`Lir.Opt.IfConv`)
- `inlineSelfLoop`: bounded recursive self-inlining/peeling (`Lir.Opt.Inline`)
- `unrollLoop`: bounded 2×–4× hot scalar loop unrolling (`Lir.Opt.Unroll`)

Every structural step is followed by `runLocal` to fold newly exposed constants,
branches, parity/overflow checks, and dead code, and every pass carries a complete
formal soundness proof (`run_wellFormed`, `run_sim`, `run_refines`).
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (FunId Label Func Program)

/-- Unreachable-block pruning of `F` with its validated `FuncPlan` (`(F, none)` if nothing is
pruned or the plan is rejected). -/
def pruneFuncWithPlan (F : Func) (sums : Array (Option CallSummary) := #[]) :
    Func × Option FuncPlan :=
  let P := pruneUnreachable F
  if P == F then (F, none)
  else
    let pl := inferFuncPlan F P sums
    if checkFuncWithPlan F P pl sums then (P, some pl) else (F, none)

/-- The full local pipeline with the terminators listed in `keep` left as written: the result
after the first GVN, and the full result. -/
def fullPipeline (F : Func) (keep : List Term := []) (sums : Array (Option CallSummary) := #[]) :
    Func × Func :=
  let F1 := gvnFunc F keep sums
  (F1, hoistLargeConstsFunc (gvnFunc (hoistInvariantLoadsFunc (licmFunc F1)) keep sums))

/-- The `keep` keys of the conditional terminators of `F` whose blocks `checkBlock` refuses under
`plan` although their first call-free segment checks (the refusal lies in the terminator, the
edges it takes, or the call chain), and which the candidate `G` changed: a terminator that the
pipeline left as written (same condition, operands and edge arguments) cannot be kept any
more than it already is. -/
def refusedTermKeys (F G : Func) (plan : FuncPlan) (sums : Array (Option CallSummary) := #[]) :
    List Term :=
  let valOff := funcRegBound F
  let refused (L : Label) (bp : BlockPlan) : Option Term :=
    match F.blocks[L]?, G.blocks[bp.target]? with
    | some b1, some b2 =>
        let segOk := bp.entryInv.isMemFree &&
          (checkSeg valOff bp.entryInv (splitByCalls b1.body.toList).1
            (splitByCalls b2.body.toList).1).isSome
        let changed := termKeepKey? b1.term != termKeepKey? b2.term ||
          b1.term.edges.map (·.args) != b2.term.edges.map (·.args)
        if segOk && changed && !checkBlockAt valOff F G plan L bp sums then termKeepKey? b1.term else none
    | _, _ => none
  let main := (List.range F.blocks.size).filterMap fun L =>
    match plan.blocks[L]? with
    | some (some bp) => refused L bp
    | _ => none
  main ++ plan.extra.filterMap fun (L, bp) => refused L bp

/-- Rounds of the full pipeline that leave the refused conditional terminators of the previous
candidate `G` (rejected under `pl`) as written, accumulating them in `keep`. Returns the first
candidate the validator accepts, with its plan; `none` once `rounds` are used up, no new
terminator is refused, or the candidate is the input or the previous candidate. -/
def repairFullWithPlan (F : Func) (sums : Array (Option CallSummary)) :
    Nat → List Term → Func → FuncPlan → Option (Func × FuncPlan)
  | 0, _, _, _ => none
  | rounds + 1, keep, G, pl =>
      let keep' := (refusedTermKeys F G pl sums).foldl
        (fun k t => if k.contains t then k else k ++ [t]) keep
      if keep'.length == keep.length then none
      else
        let G' := (fullPipeline F keep' sums).2
        if G' == F || G' == G then none
        else
          let pl' := inferFuncPlan F G' sums
          if checkFuncWithPlan F G' pl' sums then some (G', pl')
          else repairFullWithPlan F sums rounds keep' G' pl'

/-- Rounds `optimizeFuncWithPlan` spends leaving refused terminators of the full candidate as
written before it falls back to weaker candidates. -/
def repairRounds : Nat := 2

/-- Untrusted optimization pipeline on a single function, returning `(G, some pl)` with the
already-inferred `FuncPlan` whenever the validator accepts a change (`(F, none)` if unchanged).
When the full candidate is refused, the full pipeline is rerun with the refused conditional
terminators left as written (`repairFullWithPlan`) before weaker candidates are tried. -/
def optimizeFuncWithPlan (F : Func) (sums : Array (Option CallSummary) := #[]) :
    Func × Option FuncPlan :=
  let F1 := gvnFunc F (sums := sums)
  let F2 := hoistInvariantLoadsFunc (licmFunc F1)
  let F3 := gvnFunc F2 (sums := sums)
  let G := hoistLargeConstsFunc F3
  if G == F then (F, none)
  else
    let plG := inferFuncPlan F G sums
    if checkFuncWithPlan F G plG sums then (G, some plG)
    else match repairFullWithPlan F sums repairRounds [] G plG with
    | some (Gk, plK) => (Gk, some plK)
    | none =>
      let F2p := licmPureFunc F1
      let Gp := hoistLargeConstsFunc (gvnFunc F2p (sums := sums))
      if Gp != G && Gp != F && Gp != F1 then
        let plP := inferFuncPlan F Gp sums
        if checkFuncWithPlan F Gp plP sums then (Gp, some plP)
        else
          let pl1 := inferFuncPlan F F1 sums
          if F1 != F && checkFuncWithPlan F F1 pl1 sums then (F1, some pl1)
          else
            pruneFuncWithPlan F sums
      else if F1 != G then
        let pl1 := inferFuncPlan F F1 sums
        if F1 != F && checkFuncWithPlan F F1 pl1 sums then (F1, some pl1)
        else
          pruneFuncWithPlan F sums
      else
        pruneFuncWithPlan F sums

/-- Untrusted optimization pipeline on a single function:
1. GVN/CSE + algebraic simplification + div strength reduction + branch/brOvf fold +
   forwarding/load CSE + DSE + DCE + prune unreachable.
2. Natural-loop LICM + invariant block parameter substitution + invariant `.fail` guard hoisting.
3. Second GVN + DSE + DCE + prune pass to clean up hoisted code and newly folded checks.
Falls back to GVN alone (`F1`) if the full pipeline is rejected, avoiding uncleaned
post-LICM duplicated/peeled loops. -/
def optimizeFunc (F : Func) : Func :=
  (optimizeFuncWithPlan F).1

/-- Untrusted optimization pipeline on a whole program. -/
def optimize (p : Program) : Program :=
  { p with funcs := p.funcs.map optimizeFunc }

/-- Maximum block count for local SSA optimization (`gvnFunc → licmFunc → gvnFunc`),
keeping giant generated pattern-match / table-builder functions O(1) while optimizing
hot loops and large functions up to 6,000 blocks. -/
def maxLocalOptBlocks : Nat := 6000

/-- True when any block in `F` has a back-edge (`target ≤ idx`), indicating a potential loop. -/
def hasBackEdge (F : Func) : Bool :=
  (List.range F.blocks.size).any fun i =>
    match F.blocks[i]? with
    | none => false
    | some b => b.term.edges.any fun e => decide (e.target ≤ i)

/-- Skip trivial 0-block or empty-body 1-block stubs (such as pruned RC runtime stubs), as well
as huge acyclic 0-arg startup CAF initializers (> 1600 blocks, no back-edges, e.g.
256-entry S-box table builders) that run once at startup. Parameterless functions containing loops
(`hasBackEdge`) stay eligible for local SSA optimization up to `maxLocalOptBlocks`. -/
def isTrivialStub (F : Func) : Bool :=
  F.blocks.size == 0 || (F.blocks.size == 1 && F.blocks[0]!.body.isEmpty) ||
  (F.params.isEmpty && F.blocks.size > 1600 && !hasBackEdge F)

/-- Single-function well-formedness check (`O(|F|)` instead of whole-program `Program.check`).
Sound when `p.wellFormed` held before updating function `fi` with an interface-preserving body. -/
def checkFuncWf (p : Program) (fi : FunId) : Bool :=
  match p.funcs[fi]? with
  | none => false
  | some F => (F.checkShape p fi).toBool && (F.checkSsa fi).toBool

/-- Accept an interface-preserving single-function transform at `fi` if `checkFuncWf q fi` holds. -/
def acceptFuncStep (p : Program) (fi : FunId) (q? : Option Program) : Program × Bool :=
  match q? with
  | none => (p, false)
  | some q => if checkFuncWf q fi then (q, true) else (p, false)

/-- Per-function candidate and inferred `FuncPlan` for `runLocal`. -/
def localOptPair (p : Program) (fi : Nat) : Func × Option FuncPlan :=
  match p.funcs[fi]? with
  | none => (default, none)
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then (F, none)
      else match optimizeFuncWithPlan F with
      | (_, none) => (F, none)
      | (G, some pl) =>
          if (G.checkShape p fi).toBool && (G.checkSsa fi).toBool then (G, some pl)
          else (F, none)

/-- Validated per-function local optimization: optimizes each non-trivial function within
`maxLocalOptBlocks` independently. Each function keeps the strongest tier `optimizeFuncWithPlan`
validated for it (one `checkFuncWithPlan` per tier tried), or stays unchanged; a rejected function
does not affect the others. The result passes `checkProgramWithPlan` against `localPlan p` by
construction (`runLocal_check`), so that pass is not repeated at run time. -/
def runLocal (p : Program) : Program :=
  { p with funcs := (List.range p.funcs.size).toArray.map fun fi => (localOptPair p fi).1 }

/-- The `ProgPlan` under which `runLocal p` is validated. -/
def localPlan (p : Program) : ProgPlan :=
  { funcs := (List.range p.funcs.size).toArray.map fun fi => (localOptPair p fi).2 }

/-- Validated single-function local optimization: optimizes only function `fi` and
keeps the tier `optimizeFuncWithPlan` validated with `checkFuncWithPlan` under the call summaries
`progSums p`, then checks only that function's shape and SSA (`checkFuncWf`); the
singleton-plan `checkProgramWithPlan` holds by construction (`runLocalAt_check`), so untouched
functions are never re-compared. -/
def runLocalAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then p
      else match optimizeFuncWithPlan F (progSums p) with
      | (_, none) => p
      | (G, some _) =>
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          if checkFuncWf cand fi then cand else p

/-- Validated single-function VReg compaction: when `F.defBound > 2048` (e.g. after repeated
`IfConv`/`Unroll` shifts), renumbers sparse high VRegs into dense unused slots as a pure
bijection validated by `checkProgramWithPlan`, capping `defBound` linearly. -/
def runCompactAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if F.defBound ≤ 2048 then p
      else
        let G := compactVRegs F
        if G == F then p
        else
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          let plan : ProgPlan :=
            { funcs := (Array.replicate p.funcs.size none).set! fi (some (inferFuncPlan F G)) }
          if checkProgramWithPlan p cand plan && checkFuncWf cand fi then cand else p

/-- Validated single-function unreachable-block pruning (cleaning up dead stubs left by
`mergeJumpFuncLoop` without re-running `licmFunc` / `gvnFunc`). -/
def runPruneAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then p
      else
        let G := pruneUnreachable F
        if G == F then p
        else
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          let plan : ProgPlan :=
            { funcs := (Array.replicate p.funcs.size none).set! fi (some (inferFuncPlan F G)) }
          if checkProgramWithPlan p cand plan && checkFuncWf cand fi then cand else p

/-! ## Validated loop versioning (`runLoopVersion`) -/

/-- `GuardPeel` and `TagUnswitch` cannot import this file; they keep their own copies.
`isTrivialStub` is strictly narrower than `TagUnswitch.trivialStub` (parameterless functions
with loops remain eligible for local SSA optimization). -/
example : TagUnswitch.maxFuncBlocks = maxLocalOptBlocks := rfl
example (F : Func) : isTrivialStub F = true → TagUnswitch.trivialStub F = true := by
  unfold isTrivialStub TagUnswitch.trivialStub hasBackEdge
  intro h
  have heq : (List.range F.blocks.size).any (fun i => match F.blocks[i]? with
      | none => false
      | some b => b.term.edges.any fun e => decide (e.target ≤ i)) =
    (List.range F.blocks.size).any (fun b => match F.blocks[b]? with
      | some blk => blk.term.edges.any fun e => decide (e.target ≤ b)
      | none => false) := by
    congr 1; funext i; cases F.blocks[i]? <;> rfl
  rwa [heq] at h

/-- `runLoopVersion`'s candidate for function `i` of `p` and its plan: `GuardPeel.versionFunc`
(the pointer-tag unswitch, then the set-guard peel), kept only if the trusted validator accepts
its plan and the result is well formed in `p`. -/
def loopVersionPair (p : Program) (i : Nat) : Func × Option FuncPlan :=
  match p.funcs[i]? with
  | none => (default, none)
  | some F =>
      let cand? := (GuardPeel.versionFunc F).orElse fun _ => DynLoopVersion.versionFunc F
      match cand? with
      | none => (F, none)
      | some (G, pl) =>
          if checkFuncWithPlan F G pl && (G.checkShape p i).toBool && (G.checkSsa i).toBool then
            (G, some pl)
          else (F, none)

/-- Validated loop versioning, the last stage of `run` before the jump coalescing: every function's
`loopVersionPair`, checked again in one `checkProgramWithPlan` pass (as `runLocal`). The producer
(`TagUnswitch`, `GuardPeel`) is untrusted; `runLoopVersion_sim` holds for any. -/
def runLoopVersion (p : Program) : Program :=
  let pairs : Array (Func × Option FuncPlan) :=
    (List.range p.funcs.size).toArray.map (loopVersionPair p)
  let cand : Program := { p with funcs := pairs.map Prod.fst }
  let plan : ProgPlan := { funcs := pairs.map Prod.snd }
  if checkProgramWithPlan p cand plan then cand else p

/-- `runStripMine`'s candidate for function `i` of `p` and its plan: `TagUnswitch.stripMine4Func`,
kept only if the trusted validator accepts its plan and the result is well formed in `p`. -/
def stripMinePair (p : Program) (i : Nat) : Func × Option FuncPlan :=
  match p.funcs[i]? with
  | none => (default, none)
  | some F =>
      match TagUnswitch.stripMine4Func F with
      | none => (F, none)
      | some (G, pl) =>
          if checkFuncWithPlan F G pl && (G.checkShape p i).toBool && (G.checkSsa i).toBool then
            (G, some pl)
          else (F, none)

/-- Validated 4× loop strip-mining: every function's `stripMinePair`, checked in one
`checkProgramWithPlan` pass (as `runLoopVersion`). -/
def runStripMine (p : Program) : Program :=
  let pairs : Array (Func × Option FuncPlan) :=
    (List.range p.funcs.size).toArray.map (stripMinePair p)
  let cand : Program := { p with funcs := pairs.map Prod.fst }
  let plan : ProgPlan := { funcs := pairs.map Prod.snd }
  if checkProgramWithPlan p cand plan then cand else p

/-- The functions `q` has unchanged from `p`: the jump coalescing after `runLoopVersion` skips
them, so a program the versioning leaves alone keeps its code. -/
def sameFuncs (p q : Program) : Src.NatSet :=
  (List.range p.funcs.size).foldl (init := .leaf) fun s fi =>
    if p.funcs[fi]? == q.funcs[fi]? then s.insert fi else s

/-- The functions `q` has changed from `p`. -/
def diffFuncs (p q : Program) : Src.NatSet :=
  (List.range p.funcs.size).foldl (init := .leaf) fun s fi =>
    if p.funcs[fi]? != q.funcs[fi]? then s.insert fi else s

/-- Union of two `Src.NatSet`s. -/
def unionNatSets (a b : Src.NatSet) : Src.NatSet :=
  b.toList.foldl (init := a) fun s (k, _) => s.insert k

/-! ## Bounded structural pass drivers -/

/-- Fuel bounds for structural optimization passes. -/
def versionOddFuncFuel : Nat := 64
def mergeJumpFuel : Nat := 512
def mergeJumpPassFuel : Nat := 256
def tailInlineFuel : Nat := 32
def helperInlineFuel : Nat := 128
def versionOddFuel : Nat := 32
def ifConvFuel : Nat := 128
def selfInlineFuel : Nat := 64
def unrollFuel : Nat := 16
def postUnrollFuel : Nat := 6
def sinkLoadFuel : Nat := 64
def sinkLoadPassFuel : Nat := 256
def selfInlineMaxBlocks : Nat := 96

/-- Partition `0 .. funcs.size - 1` into functions reachable via non-cold calls/tail-calls from
all exported root functions (`.sysvExport _`, falling back to `[0]` when no function is exported)
first, followed by all remaining functions (each in ascending `FunId` order).
Depends only on `funcs` so structural pickers remain independent of `Program.main`. -/
def hotFuncOrder (funcs : Array Func) : List FunId :=
  let n := funcs.size
  if n == 0 then []
  else
    let hotCallees (F : Func) : List FunId :=
      F.blocks.foldl (init := []) fun acc blk =>
        if blk.cold then acc
        else
          let acc1 := blk.body.foldl (init := acc) fun a s =>
            match s with
            | .call _ g _ => g :: a
            | _ => a
          match blk.term with
          | .tail g _ => g :: acc1
          | _ => acc1
    let rec bfs : Nat → List FunId → Array Bool → Array Bool
      | 0, _, seen => seen
      | _, [], seen => seen
      | fuel + 1, fi :: rest, seen =>
          match funcs[fi]? with
          | none => bfs fuel rest seen
          | some F =>
              let (next, seen') := (hotCallees F).foldl (init := (rest, seen)) fun (q, s) g =>
                if g < n && !s[g]?.getD true then (g :: q, s.set! g true) else (q, s)
              bfs fuel next seen'
    let exportRoots := (List.range n).filter fun fi =>
      match funcs[fi]? with
      | some F => match F.conv with | .sysvExport _ => true | .internal => false
      | none => false
    let seeds := if exportRoots.isEmpty then [0] else exportRoots
    let seen0 := seeds.foldl (init := Array.replicate n false) fun s fi => s.set! fi true
    let hot := bfs n seeds seen0
    let (hs, cs) := (List.range n).foldl (init := (([] : List FunId), ([] : List FunId)))
      fun (hAcc, cAcc) fi =>
        if hot[fi]?.getD false then (fi :: hAcc, cAcc) else (hAcc, fi :: cAcc)
    hs.reverse ++ cs.reverse

/-- Extended forward jump-block merge site finder: runs `findMergeJumpSite` first, and also
allows merging larger sole-predecessor straight-line blocks (up to 256 stmts, zero code
duplication since the target block is cleared to a dead stub) to expose cross-block forwarding
and dead-store elimination on unrolled straight-line rounds. -/
def findMergeJumpSiteDriver (F : Func) : Option (Label × Label) :=
  (findMergeJumpSite F).orElse fun _ =>
    let preds := F.preds
    (List.range F.blocks.size).findSome? fun a =>
      match F.blocks[a]? with
      | none => none
      | some blkA =>
          if blkA.cold then none
          else match blkA.term with
          | .jump { target := b, .. } =>
              if preds[b]?.getD [] != [a] then none
              else match F.blocks[b]? with
              | none => none
              | some blkB =>
                  if blkA.body.size + blkB.body.size ≤ 256 && mergeJumpMode F a b == some true then
                    some (a, b)
                  else none
          | _ => none

def findNextMergeJumpFunc (doneFns : Src.NatSet) (p : Program) : Option FunId :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        if F.blocks.size ≤ 6000 && (findMergeJumpSiteDriver F).isSome then some fi else none

def findNextSinkLoadFunc (doneFns : Src.NatSet) (p : Program) : Option FunId :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        if F.blocks.size ≤ 3000 && (findSinkLoadSite F).isSome then some fi else none

def findNextTailHelperSite (p : Program) (deny : CopyDeny := .leaf) (skipFns : Src.NatSet := .leaf) :
    Option (FunId × Label) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if skipFns.contains fi then none
    else (findTailHelperSite p fi deny).map fun b => (fi, b)

def findNextHelperSite (p : Program) (deny : CopyDeny := .leaf) (skipFns : Src.NatSet := .leaf) :
    Option (FunId × Nat × Nat) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if skipFns.contains fi then none
    else (findHelperCallSite p fi deny).map fun (b, pos) => (fi, b, pos)

def findNextSelfSite (counts : Src.NatMap Nat) (p : Program) (skipFns : Src.NatSet := .leaf) :
    Option (FunId × Nat × Nat) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if skipFns.contains fi then none
    else (findSelfCallSite p fi selfInlineMaxBlocks (counts.getD fi 0)).map fun (b, pos) => (fi, b, pos)

def findNextVersionOddSite (doneFns : Src.NatSet) (p : Program) :
    Option (FunId × Label × List Nat × List Lir.VReg) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F => (findVersionOddLoopSite F).map fun (h, idxs, outers) => (fi, h, idxs, outers)

def findNextIfConvSite (skipFns : Src.NatSet) (p : Program) : Option (FunId × Label) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if skipFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F => (findIfConvDiamondSite F).map fun b => (fi, b)

def findNextUnrollSite (doneFns : Src.NatSet) (p : Program) :
    Option (FunId × Label × Nat) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F => (findUnrollLoopSite F).map fun (h, U) => (fi, h, U)

/-- Iterated forward jump-block coalescing on a single function `fi`, collapsing empty jump chains
left by folded RC/tag branches. Dead stub blocks created by sole-predecessor merges are pruned
by `runLocalAt` in `mergeJumpAt`. -/
def mergeJumpFuncLoop : Nat → Program → FunId → Program
  | 0, p, _ => p
  | fuel + 1, p, fi =>
      match p.funcs[fi]? with
      | none => p
      | some F =>
          match findMergeJumpSiteDriver F with
          | none => p
          | some (a, b) =>
              match mergeJumpSite p fi a b with
              | none => p
              | some p1 => mergeJumpFuncLoop fuel p1 fi

/-- Coalesce forward jump chains in function `fi`, split any temporary critical edges, prune dead
stubs via `runPruneAt`, and return `p` unchanged if the result is not well-formed. -/
def mergeJumpOnlyAt (p : Program) (fi : FunId) : Program :=
  let q0 := mergeJumpFuncLoop mergeJumpFuel p fi
  if q0 == p then p
  else
    let q1 := if checkFuncWf q0 fi then q0 else splitCriticalEdgesAt q0 fi
    let q2 := runPruneAt q1 fi
    if checkFuncWf q2 fi then q2 else p

/-- Coalesce forward jump chains (and thread constant args into empty forward `.br` blocks)
in function `fi`, split any temporary critical edges, fold newly exposed branches/bounds-checks
via `runLocalAt`, coalesce any newly folded jump chains via `mergeJumpOnlyAt`, and gate on
`checkFuncWf`. `O(|F|)` on all untouched functions. -/
def mergeJumpAt (p : Program) (fi : FunId) : Program :=
  let q0 := mergeJumpFuncLoop mergeJumpFuel p fi
  if q0 == p then p
  else
    let q1 := if checkFuncWf q0 fi then q0 else splitCriticalEdgesAt q0 fi
    let q2 := runLocalAt q1 fi
    let q3 := mergeJumpOnlyAt q2 fi
    if checkFuncWf q3 fi then q3 else p

/-- Coalesce forward jump chains across small functions (`≤ 256` blocks) to eliminate `jmp +0`
hops left by branch folding and RC inlining. -/
def mergeJumpPassLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextMergeJumpFunc doneFns p with
      | none => p
      | some fi => mergeJumpPassLoop fuel (doneFns.insert fi) (mergeJumpAt p fi)

/-- The size of the blocks of function `fi` not marked cold (`0` when there is no such function). -/
def hotSizeAt (p : Program) (fi : FunId) : Nat :=
  match p.funcs[fi]? with
  | none => 0
  | some F => F.blocks.toList.foldl (fun n b => if b.cold then n else n + b.size) 0

/-- `slowExitFunc` at `fi`, when `fi` stays well formed and the validator accepts it under its
inferred plan; `none` otherwise. -/
def slowExitAt (p : Program) (fi : FunId) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then none
      else match slowExitFunc F with
        | none => none
        | some G =>
            if G.blocks.size > maxLocalOptBlocks then none
            else
              let cand : Program := { p with funcs := p.funcs.set! fi G }
              if checkFuncWf cand fi && checkFuncWithPlan F G (inferFuncPlan F G) then some cand
              else none

/-- Hot-path cost of function `fi`: each non-cold block contributes its statement count plus 2 for
a conditional branch or overflow check (1 for other terminators), so folding a hot branch into an
unconditional jump strictly lowers the cost even when the block itself cannot be merged away. -/
def hotCostAt (p : Program) (fi : FunId) : Nat :=
  match p.funcs[fi]? with
  | none => 0
  | some F =>
      F.blocks.toList.foldl (init := 0) fun n b =>
        if b.cold then n
        else
          let termCost := match b.term with | .br .. | .brOvf .. => 2 | _ => 1
          n + b.body.size + termCost

/-- `slowExitAt` followed by `runLocalAt` and `mergeJumpAt`, kept only when `runLocalAt` changes
`fi` and the result strictly lowers `hotCostAt` of `fi`. -/
def slowExitStep (p : Program) (fi : FunId) : Program :=
  match slowExitAt p fi with
  | none => p
  | some q =>
      let q1 := runLocalAt q fi
      if q1 == q then p
      else
        let r := mergeJumpAt q1 fi
        if hotCostAt r fi < hotCostAt p fi then r else p

/-- `slowExitStep` on each function of `fis` in turn. -/
def slowExitPass (fis : List FunId) (p : Program) : Program :=
  fis.foldl slowExitStep p

/-- `tailLoopFunc` at `fi`, kept when `fi` stays well formed and the validator accepts it as
function `fi` under its inferred plan, followed by `runLocalAt` and `mergeJumpAt` to fold newly
exposed loop-header facts and prune dead copies. -/
def tailLoopAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || 2 * F.blocks.size > maxLocalOptBlocks then p
      else match tailLoopFunc F fi with
        | none => p
        | some G =>
            let cand : Program := { p with funcs := p.funcs.set! fi G }
            if checkFuncWf cand fi && checkFuncWithPlan F G (inferFuncPlan F G) #[] (some fi) then
              mergeJumpAt (runLocalAt cand fi) fi
            else p

/-- `tailLoopAt` on each function of `fis` in turn. -/
def tailLoopPass (fis : List FunId) (p : Program) : Program :=
  fis.foldl tailLoopAt p

/-- Iterated dead-load sinking on a single function `fi`, pushing loads that are dead on one
branch (or cascading through a branch relay) into the target block(s) that actually use them. -/
def sinkLoadFuncLoop : Nat → Program → FunId → Program
  | 0, p, _ => p
  | fuel + 1, p, fi =>
      match p.funcs[fi]? with
      | none => p
      | some F =>
          match findSinkLoadSite F with
          | none => p
          | some (b, pos, x, w, ext, addr, t1, inSub1, t2?, inSub2) =>
              match sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 with
              | none => p
              | some p1 => sinkLoadFuncLoop fuel p1 fi

/-- Sink dead loads in function `fi`, clean up newly exposed CSE/DSE via `runLocalAt`,
coalesce newly folded jump chains via `mergeJumpOnlyAt`, and gate on `checkFuncWf`.
`O(|F|)` on all untouched functions. -/
def sinkLoadAt (p : Program) (fi : FunId) : Program :=
  let q0 := sinkLoadFuncLoop sinkLoadFuel p fi
  if q0 == p then p
  else
    let q1 := runLocalAt q0 fi
    let q2 := mergeJumpOnlyAt q1 fi
    if checkFuncWf q2 fi then q2 else p

/-- Sink dead loads across functions (`≤ 1000` blocks) to shorten hot-path live ranges and
eliminate dead field loads before RC/tag/key branches. -/
def sinkLoadPassLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextSinkLoadFunc doneFns p with
      | none => p
      | some fi => sinkLoadPassLoop fuel (doneFns.insert fi) (sinkLoadAt p fi)

/-- Whether versioning `fi` on `oddParams` removes anything from its fast copy: after the cleanup
`versionOddFuncLoop` applies (`runLocalAt`, `mergeJumpAt`), the hot cost of the versioned function
is smaller than the dispatch (`oddParams.length + 1`) plus the hot cost of the unversioned function
after the same cleanup (all blocks of the slow copy are cold). -/
def versionOddFuncSimplifies (funcs : Array Func) (fi : FunId) (oddParams : List VReg) : Bool :=
  let p : Program := { funcs, main := 0 }
  match versionOddFuncSite p fi oddParams with
  | none => false
  | some q =>
      hotCostAt (mergeJumpAt (runLocalAt q fi) fi) fi <
        hotCostAt (mergeJumpAt (runLocalAt p fi) fi) fi + oddParams.length + 1

/-- The first function outside `doneFns` (hot-reachable functions first) with an odd-entry
versioning site (`findVersionOddFuncSiteIn`) whose version simplifies its fast copy
(`versionOddFuncSimplifies`). -/
def findNextVersionOddFuncSite (doneFns : Src.NatSet) (p : Program) :
    Option (FunId × List Lir.VReg) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        match findVersionOddFuncSiteIn p fi F with
        | none => none
        | some ps => if versionOddFuncSimplifies p.funcs fi ps then some (fi, ps) else none

/-- Iterated odd-fixnum entry function versioning (at most once per function),
cleaning up the modified function with `runLocalAt` + `mergeJumpAt` after each step so scalar RC
tag checks, dead heap/drop branches, and empty jump chains vanish before inlining and unrolling.
Functions whose site fails `acceptFuncStep` are recorded in `doneFns` so remaining functions
still version. -/
def versionOddFuncLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextVersionOddFuncSite doneFns p with
      | none => p
      | some (fi, oddParams) =>
          let (p1, ch) := acceptFuncStep p fi (versionOddFuncSite p fi oddParams)
          if ch then
            versionOddFuncLoop fuel (doneFns.insert fi) (mergeJumpAt (runLocalAt p1 fi) fi)
          else
            versionOddFuncLoop fuel (doneFns.insert fi) p

/-- Iterated bounded tail-helper inlining with `skipFns` tracking functions whose site failed
`acceptFuncStep` so remaining functions still inline. -/
def inlineTailLoopWith (deny : CopyDeny) : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, skipFns, p =>
      match findNextTailHelperSite p deny skipFns with
      | none => p
      | some (fi, blk) =>
          let (p1, ch) := acceptFuncStep p fi (inlineTailSite p fi blk)
          if ch then inlineTailLoopWith deny fuel skipFns (mergeJumpAt (runLocalAt p1 fi) fi)
          else inlineTailLoopWith deny fuel (skipFns.insert fi) p

/-- Iterated bounded tail-helper inlining (e.g. entry wrapper `f0(v0): tail f1(v0, 1, 1)`),
cleaning up the modified function with `runLocalAt` + `mergeJumpAt` after each step; only sites
`deny` allows. -/
def inlineTailLoop (deny : CopyDeny) (fuel : Nat) (p : Program) : Program :=
  inlineTailLoopWith deny fuel .leaf p

/-- Iterated bounded helper-call inlining with `skipFns` tracking functions whose site failed
`acceptFuncStep` so remaining functions still inline. -/
def inlineHelpersLoopWith (deny : CopyDeny) : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, skipFns, p =>
      match findNextHelperSite p deny skipFns with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then inlineHelpersLoopWith deny fuel skipFns (mergeJumpAt (runLocalAt p1 fi) fi)
          else inlineHelpersLoopWith deny fuel (skipFns.insert fi) p

/-- Iterated bounded helper-call inlining, cleaning up with `runLocalAt` + `mergeJumpAt` after each
step; only sites `deny` allows. -/
def inlineHelpersLoop (deny : CopyDeny) (fuel : Nat) (p : Program) : Program :=
  inlineHelpersLoopWith deny fuel .leaf p

/-- Iterated odd-fixnum loop versioning (at most one loop per function),
cleaning up with `runLocalAt` + `mergeJumpAt` after each step. Functions whose site fails
`acceptFuncStep` are recorded in `doneFns` so remaining functions still version. -/
def versionOddLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextVersionOddSite doneFns p with
      | none => p
      | some (fi, h, idxs, outers) =>
          let (p1, ch) := acceptFuncStep p fi (versionOddLoopSite p fi h idxs outers)
          if ch then
            versionOddLoop fuel (doneFns.insert fi) (mergeJumpAt (runLocalAt p1 fi) fi)
          else
            versionOddLoop fuel (doneFns.insert fi) p

/-- Iterated diamond if-conversion on a single function `fi`, converting all ready diamonds before
running the single post-pass local cleanup in `ifConvDiamondStep`. -/
def ifConvFuncLoop : Nat → Program → FunId → Program
  | 0, p, _ => p
  | fuel + 1, p, fi =>
      match p.funcs[fi]? with
      | none => p
      | some F =>
          match findIfConvDiamondSite F with
          | none => p
          | some b =>
              match ifConvDiamondSite p fi b with
              | none => p
              | some p1 => ifConvFuncLoop fuel p1 fi

/-- Apply `ifConvDiamondSite` (plus any remaining ready diamonds in `fi` via `ifConvFuncLoop`)
followed by a single `mergeJumpOnlyAt` + `runLocalAt` + `mergeJumpOnlyAt` + `runCompactAt`,
gating on `checkFuncWf`. -/
def ifConvDiamondStep (p : Program) (fi : FunId) (b : Label) : Program × Bool :=
  match ifConvDiamondSite p fi b with
  | none => (p, false)
  | some q0 =>
      let q1 := runPruneAt (ifConvFuncLoop ifConvFuel q0 fi) fi
      let q2 := runCompactAt (mergeJumpOnlyAt (runLocalAt (mergeJumpOnlyAt q1 fi) fi) fi) fi
      if checkFuncWf q2 fi then (q2, true) else (p, false)

/-- Iterated branchless diamond if-conversion, cleaning up with `runLocalAt` + `mergeJumpAt`
after each step. Functions whose site fails `ifConvDiamondStep` are recorded in `skipFns` so
remaining functions still convert. -/
def ifConvLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, skipFns, p =>
      match findNextIfConvSite skipFns p with
      | none => p
      | some (fi, b) =>
          let (p1, ch) := ifConvDiamondStep p fi b
          if ch then ifConvLoop fuel skipFns p1 else ifConvLoop fuel (skipFns.insert fi) p

/-- Iterated bounded self-recursive inlining/peeling with `skipFns` tracking functions whose
site failed `acceptFuncStep` so remaining functions still peel. -/
def inlineSelfLoopWith : Nat → Src.NatMap Nat → Src.NatSet → Program → Program
  | 0, _, _, p => p
  | fuel + 1, counts, skipFns, p =>
      match findNextSelfSite counts p skipFns with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then
            let counts' := counts.insert fi (counts.getD fi 0 + 1)
            inlineSelfLoopWith fuel counts' skipFns (slowExitStep (mergeJumpAt (runLocalAt p1 fi) fi) fi)
          else
            inlineSelfLoopWith fuel counts (skipFns.insert fi) p

/-- Iterated bounded self-recursive inlining/peeling with per-function peel budgets and balanced
arm peeling, cleaning up with `runLocalAt` + `mergeJumpAt` + `slowExitStep` after each step so
cold slow returns from inlined versioned copies split out of the caller's hot continuation. -/
def inlineSelfLoop (fuel : Nat) (counts : Src.NatMap Nat) (p : Program) : Program :=
  inlineSelfLoopWith fuel counts .leaf p

/-- Iterated bounded hot-loop unrolling (`1 ≤ U ≤ 4`, at most one loop per function),
cleaning up with `runLocalAt` + `mergeJumpAt` after each step. Functions whose site fails
`acceptFuncStep` (or has out-of-range `U`) are recorded in `doneFns` so remaining functions
still unroll. -/
def unrollLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextUnrollSite doneFns p with
      | none => p
      | some (fi, h, U) =>
          if 1 ≤ U && U ≤ 4 then
            let (p1, ch) := acceptFuncStep p fi (unrollLoopSite p fi h U)
            if ch then
              unrollLoop fuel (doneFns.insert fi) (mergeJumpAt (runLocalAt p1 fi) fi)
            else
              unrollLoop fuel (doneFns.insert fi) p
          else
            unrollLoop fuel (doneFns.insert fi) p

/-- Clock scaling for `n` inlining steps (`k ↦ 2k + 1` iterated `n` times). -/
def inlineClock : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => 2 * inlineClock n k + 1

/-- Clock scaling for `n` unrolling steps (`k ↦ 4k + 3` iterated `n` times). -/
def unrollClock : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => 4 * unrollClock n k + 3

/-- Composed clock map for `Lir.Opt.run` (independent of input program `p`). -/
def runClock (k : Nat) : Nat :=
  inlineClock tailInlineFuel
    (inlineClock helperInlineFuel
      (inlineClock selfInlineFuel
        (unrollClock unrollFuel (stripMine4Clock stripMine4Fuel (unrollClock postUnrollFuel k)))))

/-- Validated loop versioning (`runLoopVersion`), then forward jump coalescing on the functions
it changed (the relays its copies leave behind). -/
def loopStages (p : Program) : Program :=
  let q := runLoopVersion p
  mergeJumpPassLoop mergeJumpPassFuel (sameFuncs p q) q

/-- Post-versioning 4× straight-line array-loop strip-mining (`stripMine4Program`), 4× scalar
unrolling on remaining changed functions, guarded 4× strip-mining (`runStripMine`), and
straight-line block coalescing. -/
def postLoopStages (unchanged : Src.NatSet) (p : Program) : Program :=
  let q0 := stripMine4Program p
  let q1 := unrollLoop postUnrollFuel (unionNatSets unchanged (diffFuncs p q0)) q0
  let q2 := runStripMine q1
  mergeJumpPassLoop mergeJumpPassFuel (sameFuncs p q2) q2

/-- Full verified Lir SSA + structural optimizer (`--opt`):
1. Local validated SSA opt (`runLocal`: GVN/CSE, algebraic/parity/rotate/LEA simp, LICM, DSE, DCE)
2. Slow exits: each slow block of a tagged primitive gets its own copy of the code after its join
   (`slowExitPass`)
3. Forward jump-block coalescing (`mergeJumpPassLoop`)
4. Odd-fixnum entry function versioning (`versionOddFuncLoop`)
5. Entry/tail helper inlining (`inlineTailLoop`)
6. Non-recursive helper call inlining (`inlineHelpersLoop`)
7. Self tail calls as loops over a copy of the function body (`tailLoopPass`)
8. Multi-operand odd-fixnum loop versioning (`versionOddLoop`)
9. Branchless diamond if-conversion (`ifConvLoop`)
10. Bounded self-recursive peeling (`inlineSelfLoop`)
11. Bounded 2×–4× hot scalar loop unrolling (`unrollLoop`), then dead-load sinking
    (`sinkLoadPassLoop`)
12. Validated loop versioning: pointer-tag unswitching and set-guard peeling (`runLoopVersion`),
    then forward jump-block coalescing on the functions it changed (`loopStages`)
13. Post-versioning 4× loop unrolling, guarded 4× strip-mining (`runStripMine`), and straight-line
    block coalescing (`postLoopStages`)

The cross-function inlining steps (5, 6) copy a callee's code into a caller only where `deny`
allows (`CopyDeny`); the tail-loop step (7) and self-recursive peeling (10) copy a function into
itself. -/
def run (p : Program) (deny : CopyDeny := .leaf) : Program :=
  let p1 := runLocal p
  let p1s := slowExitPass (List.range p.funcs.size) p1
  let p1m := mergeJumpPassLoop mergeJumpPassFuel .leaf p1s
  let p1v := versionOddFuncLoop versionOddFuncFuel .leaf p1m
  let p2 := inlineTailLoop deny tailInlineFuel p1v
  let p3 := inlineHelpersLoop deny helperInlineFuel p2
  let p3t := tailLoopPass (List.range p.funcs.size) p3
  let p4 := versionOddLoop versionOddFuel .leaf p3t
  let p5 := ifConvLoop ifConvFuel .leaf p4
  let p6 := inlineSelfLoop selfInlineFuel .leaf p5
  let p7 := unrollLoop unrollFuel .leaf p6
  let p8 := sinkLoadPassLoop sinkLoadPassFuel .leaf p7
  let p9 := loopStages p8
  postLoopStages (sameFuncs p8 p9) p9

/-- Run `Lir.Opt.run` followed by single-pass destination-passing TRMC (`Lir.Opt.Trmc.trmcProgram`).
Kept separate from `Lir.Opt.run` because `Trmc.trmcProgram_sim` requires the dynamic heap
non-aliasing and writability obligation `Trmc.ProgramHoleIsolated` on the post-`run` program
(not syntactically decidable on `Lir.Program` alone; see `IxCCTests/Lir/Opt/TrmcTests.lean`).
Callers must discharge `Trmc.ProgramHoleIsolated (run p deny) args mem ctx` to compose with
`run_sim`. -/
def runWithTrmc (p : Program) (deny : CopyDeny := .leaf) : Program :=
  Trmc.trmcProgram (run p deny)

/-- Fail-closed variant of `runWithTrmc`: runs `run p deny`, applies `Trmc.trmcProgram`,
and rechecks `Program.wellFormed` via `Trmc.recheckTrmc`. -/
def runWithTrmcChecked (p : Program) (deny : CopyDeny := .leaf) : Except String Program :=
  let base := run p deny
  Trmc.recheckTrmc base (Trmc.trmcProgram base)

/-- Validate an externally supplied optimized `Lir.Program` certificate `cert`
against source program `p`, requiring both semantic equivalence (`check p cert`)
and `cert.wellFormed`. -/
def validateCert (p cert : Program) : Except String Program :=
  if !check p cert then
    .error "lir.opt: translation validator rejected optimized program"
  else
    match cert.check with
    | .error msg => .error s!"lir.opt: optimized program not well-formed: {msg}"
    | .ok () => .ok cert

end IxCC.Lir.Opt
