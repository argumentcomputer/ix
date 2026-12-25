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

/-! ## Deterministic Per-Function Parallel `Lir.Opt` (`runPar`, `B12b`)

Each function in `Program.funcs` is independently optimized in `runLocal`,
`runLoopVersion`, and `runStripMine`. `parMapRangeWeighted` partitions function
indices `0 .. n - 1` into `min workers n` LPT load-balanced worker buckets
(heaviest functions assigned first to the lightest worker), executes all
workers in parallel via `Task.spawn`, scatters results back by index, and gathers
in exact `0 .. n - 1` order.

Because `Task.spawn` reduces to `{ get := fn () }` in Lean's logic, every
parallel pass is proved **propositionally equal** (`runPar_eq_run`) to its
sequential counterpart strictly inside `[propext, Classical.choice, Quot.sound]`,
guaranteeing 100% bit-identical LIR and `.o` output across any worker count
(`1T == 4T == 16T == 32T`) with zero changes to any downstream soundness proof. -/

/-- Longest-processing-time-first (LPT) assignment of indices `0 .. n - 1` into
`w` worker buckets ordered by descending `weight`. Every index `i < n` is placed
into one bucket so heavy functions spread across distinct workers. -/
def balanceBuckets (w n : Nat) (weight : Nat → Nat) : Array (Array Nat) :=
  let ordered : Array (Nat × Nat) :=
    ((List.range n).toArray.map fun i => (i, weight i)).qsort fun a b =>
      if a.2 != b.2 then a.2 > b.2 else a.1 < b.1
  let initBuckets : Array (Array Nat) := Array.replicate w #[]
  let initLoads : Array Nat := Array.replicate w 0
  let (buckets, _) := ordered.foldl (init := (initBuckets, initLoads)) fun (bs, loads) (idx, wt) =>
    let best := (List.range w).foldl (init := 0) fun b j =>
      if loads[j]?.getD 0 < loads[b]?.getD 0 then j else b
    let bs' := bs.modify best (·.push idx)
    let loads' := loads.set! best (loads[best]?.getD 0 + wt)
    (bs', loads')
  buckets

/-- Deterministic `workers`-way parallel map over `0 .. n - 1` using LPT-balanced
worker pools (`Task.spawn`). When `workers ≤ 1` or `n ≤ 1`, runs strictly in-thread
with zero task overhead. Provably equal to `(List.range n).toArray.map f`. -/
def parMapRangeWeighted {α : Type} (workers : Nat) (weight : Nat → Nat) (n : Nat) (f : Nat → α) :
    Array α :=
  if workers ≤ 1 || n ≤ 1 then
    (List.range n).toArray.map f
  else
    let w := min workers n
    let buckets := balanceBuckets w n weight
    let tasks : Array (Task (Array (Nat × α))) :=
      buckets.map fun idxs => Task.spawn fun _ => idxs.map fun i => (i, f i)
    let scattered : Array (Option α) :=
      tasks.foldl (init := Array.replicate n none) fun acc t =>
        t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
    (List.range n).toArray.map fun i =>
      match scattered[i]? with
      | some (some v) => v
      | _ => f i

private def ValidScatter {α : Type} (f : Nat → α) (a : Array (Option α)) : Prop :=
  ∀ i v, a[i]? = some (some v) → v = f i

private theorem validScatter_replicate {α : Type} (f : Nat → α) (n : Nat) :
    ValidScatter f (Array.replicate n none) := by
  intro i v h
  rw [Array.getElem?_replicate] at h
  split at h <;> cases h

private theorem validScatter_set! {α : Type} (f : Nat → α) (a : Array (Option α))
    (ha : ValidScatter f a) (idx : Nat) :
    ValidScatter f (a.set! idx (some (f idx))) := by
  intro i v h
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  by_cases heq : idx = i
  · subst heq
    simp only [↓reduceIte] at h
    split at h
    · cases h; rfl
    · cases h
  · simp only [heq, ↓reduceIte] at h
    exact ha i v h

private theorem validScatter_foldl_pairs {α : Type} (f : Nat → α)
    (ps : List (Nat × α)) (hp : ∀ p ∈ ps, p.2 = f p.1)
    (init : Array (Option α)) (hinit : ValidScatter f init) :
    ValidScatter f (ps.foldl (fun a (i, v) => a.set! i (some v)) init) := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons p rest ih =>
      simp only [List.foldl_cons]
      have hp0 : p.2 = f p.1 := hp p (List.mem_cons_self ..)
      have hnext : ValidScatter f (init.set! p.1 (some p.2)) := by
        rw [hp0]
        exact validScatter_set! f init hinit p.1
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ hnext

private theorem validScatter_foldl_tasks {α : Type} (f : Nat → α)
    (ts : List (Task (Array (Nat × α))))
    (ht : ∀ t ∈ ts, ∀ p ∈ t.get.toList, p.2 = f p.1)
    (init : Array (Option α)) (hinit : ValidScatter f init) :
    ValidScatter f (ts.foldl (fun acc t =>
      t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)) init) := by
  induction ts generalizing init with
  | nil => exact hinit
  | cons t rest ih =>
      rw [List.foldl_cons]
      have ht0 : ∀ p ∈ t.get.toList, p.2 = f p.1 := ht t (List.mem_cons_self ..)
      have hnext : ValidScatter f (t.get.foldl (init := init) fun a (i, v) => a.set! i (some v)) := by
        rw [← Array.foldl_toList]
        exact validScatter_foldl_pairs f t.get.toList ht0 init hinit
      exact ih (fun t' ht' => ht t' (List.mem_cons_of_mem _ ht')) _ hnext

/-- **Exact deterministic equivalence of `parMapRangeWeighted`**: for any worker
count `workers` and weight heuristic `weight`, parallel LPT worker-pool execution
returns the exact same array as sequential `(List.range n).toArray.map f`. -/
theorem parMapRangeWeighted_eq {α : Type} (workers : Nat) (weight : Nat → Nat) (n : Nat)
    (f : Nat → α) :
    parMapRangeWeighted workers weight n f = (List.range n).toArray.map f := by
  unfold parMapRangeWeighted
  split
  · rfl
  · dsimp only
    let buckets := balanceBuckets (min workers n) n weight
    let tasks := buckets.map fun idxs => Task.spawn fun _ => idxs.map fun i => (i, f i)
    let scattered := tasks.foldl (init := Array.replicate n none) fun acc t =>
      t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v)
    have hvalid : ValidScatter f scattered := by
      change ValidScatter f (tasks.foldl (init := Array.replicate n none) fun acc t =>
        t.get.foldl (init := acc) fun a (i, v) => a.set! i (some v))
      rw [← Array.foldl_toList]
      apply validScatter_foldl_tasks f tasks.toList _ _ (validScatter_replicate f n)
      intro t ht p hp
      have ht' : t ∈ (buckets.map fun idxs => Task.spawn fun _ => idxs.map fun i => (i, f i)).toList := ht
      rw [Array.toList_map] at ht'
      obtain ⟨idxs, _, rfl⟩ := List.mem_map.mp ht'
      change p ∈ (idxs.map fun i => (i, f i)).toList at hp
      rw [Array.toList_map] at hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      rfl
    change ((List.range n).toArray.map fun i =>
      match scattered[i]? with | some (some v) => v | _ => f i) = (List.range n).toArray.map f
    congr 1
    funext i
    cases h : scattered[i]? with
    | none => rfl
    | some o =>
        cases o with
        | none => rfl
        | some v => exact hvalid i v h

/-- Scheduling weight for function `fi` in `p`: block count squared plus linear
term (`blocks^2 + blocks + 1`) to prioritize large SSA functions in LPT scheduling. -/
def funcWeight (p : Program) (fi : Nat) : Nat :=
  match p.funcs[fi]? with
  | none => 0
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then 1
      else F.blocks.size * F.blocks.size + F.blocks.size + 1

/-- Parallel per-function validated local optimization (`runLocal`). -/
def runLocalPar (workers : Nat) (p : Program) : Program :=
  { p with funcs := parMapRangeWeighted workers (funcWeight p) p.funcs.size fun fi => (localOptPair p fi).1 }

theorem runLocalPar_eq (workers : Nat) (p : Program) : runLocalPar workers p = runLocal p := by
  unfold runLocalPar runLocal
  rw [parMapRangeWeighted_eq]

/-- Parallel per-function validated loop versioning (`runLoopVersion`). -/
def runLoopVersionPar (workers : Nat) (p : Program) : Program :=
  let pairs : Array (Func × Option FuncPlan) :=
    parMapRangeWeighted workers (funcWeight p) p.funcs.size (loopVersionPair p)
  let cand : Program := { p with funcs := pairs.map Prod.fst }
  let plan : ProgPlan := { funcs := pairs.map Prod.snd }
  if checkProgramWithPlan p cand plan then cand else p

theorem runLoopVersionPar_eq (workers : Nat) (p : Program) :
    runLoopVersionPar workers p = runLoopVersion p := by
  unfold runLoopVersionPar runLoopVersion
  rw [parMapRangeWeighted_eq]

/-- Parallel per-function validated 4× loop strip-mining (`runStripMine`). -/
def runStripMinePar (workers : Nat) (p : Program) : Program :=
  let pairs : Array (Func × Option FuncPlan) :=
    parMapRangeWeighted workers (funcWeight p) p.funcs.size (stripMinePair p)
  let cand : Program := { p with funcs := pairs.map Prod.fst }
  let plan : ProgPlan := { funcs := pairs.map Prod.snd }
  if checkProgramWithPlan p cand plan then cand else p

theorem runStripMinePar_eq (workers : Nat) (p : Program) :
    runStripMinePar workers p = runStripMine p := by
  unfold runStripMinePar runStripMine
  rw [parMapRangeWeighted_eq]

/-- Parallel `loopStages` (`runLoopVersionPar` + jump coalescing). -/
def loopStagesPar (workers : Nat) (p : Program) : Program :=
  let q := runLoopVersionPar workers p
  mergeJumpPassLoop mergeJumpPassFuel (sameFuncs p q) q

theorem loopStagesPar_eq (workers : Nat) (p : Program) :
    loopStagesPar workers p = loopStages p := by
  unfold loopStagesPar loopStages
  rw [runLoopVersionPar_eq]

/-- Parallel `postLoopStages` (`stripMine4Program` + `unrollLoop` + `runStripMinePar` + coalescing). -/
def postLoopStagesPar (workers : Nat) (unchanged : Src.NatSet) (p : Program) : Program :=
  let q0 := stripMine4Program p
  let q1 := unrollLoop postUnrollFuel (unionNatSets unchanged (diffFuncs p q0)) q0
  let q2 := runStripMinePar workers q1
  mergeJumpPassLoop mergeJumpPassFuel (sameFuncs p q2) q2

theorem postLoopStagesPar_eq (workers : Nat) (unchanged : Src.NatSet) (p : Program) :
    postLoopStagesPar workers unchanged p = postLoopStages unchanged p := by
  unfold postLoopStagesPar postLoopStages
  simp only [runStripMinePar_eq]

/-! ### Proved speculative parallel `mergeJumpPassLoopPar` (`B12b`)

`mergeJumpAt q fi` modifies only `q.funcs[fi]` and reads other functions solely
through their call interfaces (`Func.checkShape`) and `progSums`. Precomputing
`mergeJumpAt p fi` in parallel across `workers` LPT-balanced tasks and replaying
in exact `findNextMergeJumpFunc` order while tracking interface and call-summary
invariance preserves bit-exact equality (`mergeJumpPassLoopPar_eq`). -/

/-- Decidable function-interface equality (`params.length`, `results`, `conv`). -/
def funcIfaceEqB (F G : Func) : Bool :=
  F.params.length == G.params.length && F.results == G.results && F.conv == G.conv

/-- Prop-level function-interface equality. -/
def FuncIfaceEq (F G : Func) : Prop :=
  F.params.length = G.params.length ∧ F.results = G.results ∧ F.conv = G.conv

private theorem funcIfaceEq_of_bool {F G : Func} (h : funcIfaceEqB F G = true) :
    FuncIfaceEq F G := by
  unfold funcIfaceEqB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Two programs share the same function count and every function's call interface. -/
def ProgIfaceEq (p q : Program) : Prop :=
  p.funcs.size = q.funcs.size ∧
  ∀ j : Nat, match p.funcs[j]?, q.funcs[j]? with
    | some F, some G => FuncIfaceEq F G
    | none, none => True
    | _, _ => False

private theorem progIfaceEq_refl (p : Program) : ProgIfaceEq p p := by
  refine ⟨rfl, fun j => ?_⟩
  cases p.funcs[j]? with
  | none => trivial
  | some F => exact ⟨rfl, rfl, rfl⟩

private theorem progIfaceEq_set! {p q : Program} (h : ProgIfaceEq p q) (fi : FunId)
    {F G : Func} (hF : q.funcs[fi]? = some F) (hif : FuncIfaceEq F G) :
    ProgIfaceEq p { q with funcs := q.funcs.set! fi G } := by
  have hlt : fi < q.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
  refine ⟨by simp [Array.set!_eq_setIfInBounds, h.1], fun j => ?_⟩
  by_cases hji : j = fi
  · subst hji
    have hj := h.2 j
    rw [hF] at hj
    cases hpj : p.funcs[j]? with
    | none => rw [hpj] at hj; exact False.elim hj
    | some P =>
        rw [hpj] at hj
        have hset : (q.funcs.set! j G)[j]? = some G := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          simp [hlt]
        rw [hset]
        exact ⟨hj.1.trans hif.1, hj.2.1.trans hif.2.1, hj.2.2.trans hif.2.2⟩
  · have hset : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      simp [Ne.symm hji]
    rw [hset]
    exact h.2 j

private theorem progIfaceEq_set!_both {p q : Program} (h : ProgIfaceEq p q) (fi : FunId)
    (G : Func) :
    ProgIfaceEq { p with funcs := p.funcs.set! fi G } { q with funcs := q.funcs.set! fi G } := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds, h.1], fun j => ?_⟩
  by_cases hji : j = fi
  · subst hji
    by_cases hlt : j < p.funcs.size
    · have hltq : j < q.funcs.size := h.1 ▸ hlt
      simp [Array.set!_eq_setIfInBounds, hlt, hltq, FuncIfaceEq]
    · have hltq : ¬ j < q.funcs.size := h.1 ▸ hlt
      simp [Array.set!_eq_setIfInBounds, hlt, hltq]
  · have hsp : (p.funcs.set! fi G)[j]? = p.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    have hsq : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    rw [hsp, hsq]
    exact h.2 j

private theorem checkShape_call_eq_of_iface {p q : Program} (h : ProgIfaceEq p q)
    (siteStr : String) (i : Nat) (rs : List Lir.VReg) (g : FunId) (as : List Lir.Arg) :
    (match q.funcs[g]? with
     | none => do
         (throw s!"{siteStr} statement {i}: call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr} statement {i}: call to {g} passes {as.length} arguments for {callee.params.length}"
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())) =
    (match p.funcs[g]? with
     | none => do
         (throw s!"{siteStr} statement {i}: call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr} statement {i}: call to {g} passes {as.length} arguments for {callee.params.length}"
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())) := by
  have hg := h.2 g
  cases hp : p.funcs[g]? <;> cases hq : q.funcs[g]?
  · rfl
  · rw [hp, hq] at hg; exact False.elim hg
  · rw [hp, hq] at hg; exact False.elim hg
  · rw [hp, hq] at hg
    simp only [hg.1, hg.2.1]

private theorem checkShape_tail_eq_of_iface {p q : Program} (h : ProgIfaceEq p q)
    (siteStr : String) (fres : Nat) (g : FunId) (as : List Lir.Arg) :
    (match q.funcs[g]? with
     | none => do
         (throw s!"{siteStr}: tail call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr}: tail call to {g} passes {as.length} arguments for {callee.params.length}"
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())) =
    (match p.funcs[g]? with
     | none => do
         (throw s!"{siteStr}: tail call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr}: tail call to {g} passes {as.length} arguments for {callee.params.length}"
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())) := by
  have hg := h.2 g
  cases hp : p.funcs[g]? <;> cases hq : q.funcs[g]?
  · rfl
  · rw [hp, hq] at hg; exact False.elim hg
  · rw [hp, hq] at hg; exact False.elim hg
  · rw [hp, hq] at hg
    simp only [hg.1, hg.2.1]

private theorem func_checkShape_eq_of_iface {p q : Program} (h : ProgIfaceEq p q)
    (fi : FunId) (f : Func) :
    f.checkShape q fi = f.checkShape p fi := by
  unfold Lir.Func.checkShape
  by_cases hn0 : f.blocks.size = 0
  · simp [hn0]
  · have hn0b : (f.blocks.size == 0) = false := beq_false_of_ne hn0
    dsimp only; rw [hn0b]
    by_cases hpe : f.blocks[0]!.params.isEmpty = true
    · rw [hpe]
      apply congrArg (fun x => x >>= fun _ => pure ())
      apply congrArg (fun fn => forIn' [:f.blocks.size] () fn)
      funext b hb _
      apply congrArg (fun k => bind _ k)
      funext _
      congr 1
      · congr 1
        funext i hi _
        apply congrArg (fun k => bind _ k)
        funext _
        cases f.blocks[b].body[i] with
        | call rs g as => exact checkShape_call_eq_of_iface h _ i rs g as
        | _ => rfl
      · funext _
        cases f.blocks[b].term with
        | tail g as => exact checkShape_tail_eq_of_iface h _ f.results g as
        | _ => rfl
    · have hpef : f.blocks[0]!.params.isEmpty = false := Bool.eq_false_iff.2 hpe
      rw [hpef]; rfl

private theorem checkFuncWf_eq_of_iface {p q : Program} (h : ProgIfaceEq p q) {fi : FunId}
    (hfi : p.funcs[fi]? = q.funcs[fi]?) :
    checkFuncWf q fi = checkFuncWf p fi := by
  unfold checkFuncWf
  rw [← hfi]
  cases p.funcs[fi]? with
  | none => rfl
  | some F =>
      dsimp only
      rw [func_checkShape_eq_of_iface h fi F]

/-- Two programs agree on function count and on every function recognized by `oddDispatchIdxs`. -/
def SumEnvEq (p q : Program) : Prop :=
  p.funcs.size = q.funcs.size ∧
  ∀ j : Nat, ((p.funcs[j]?.bind oddDispatchIdxs).isSome ∨ (q.funcs[j]?.bind oddDispatchIdxs).isSome) →
    p.funcs[j]? = q.funcs[j]?

private theorem sumEnvEq_refl (p : Program) : SumEnvEq p p :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem sumEnvEq_set!_both {p q : Program} (h : SumEnvEq p q) (fi : FunId)
    (G : Func) :
    SumEnvEq { p with funcs := p.funcs.set! fi G } { q with funcs := q.funcs.set! fi G } := by
  refine ⟨by simp [Array.set!_eq_setIfInBounds, h.1], fun j hj => ?_⟩
  by_cases hji : j = fi
  · subst hji
    by_cases hlt : j < p.funcs.size
    · have hltq : j < q.funcs.size := h.1 ▸ hlt
      simp [Array.set!_eq_setIfInBounds, hlt, hltq]
    · have hltq : ¬ j < q.funcs.size := h.1 ▸ hlt
      simp [Array.set!_eq_setIfInBounds, hlt, hltq]
  · have hsp : (p.funcs.set! fi G)[j]? = p.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    have hsq : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    rw [hsp, hsq] at hj ⊢
    exact h.2 j hj

private theorem sumEnvEq_set!_nonCand {p q : Program} (h : SumEnvEq p q) {fi : FunId}
    {F G : Func} (hF : q.funcs[fi]? = some F)
    (hNoneF : (oddDispatchIdxs F).isNone = true)
    (hNoneG : (oddDispatchIdxs G).isNone = true) :
    SumEnvEq p { q with funcs := q.funcs.set! fi G } := by
  have hlt : fi < q.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
  refine ⟨by simp [Array.set!_eq_setIfInBounds, h.1], fun j hj => ?_⟩
  by_cases hji : j = fi
  · subst hji
    have hset : (q.funcs.set! j G)[j]? = some G := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
    rw [hset] at hj
    rcases hj with hp | hq
    · have hpq := h.2 j (.inl hp)
      rw [hpq, hF] at hp
      cases hodd : oddDispatchIdxs F with
      | none => simp [hodd] at hp
      | some _ => simp [hodd] at hNoneF
    · cases hodd : oddDispatchIdxs G with
      | none => simp [hodd] at hq
      | some _ => simp [hodd] at hNoneG
  · have hset : (q.funcs.set! fi G)[j]? = q.funcs[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
    rw [hset] at hj ⊢
    exact h.2 j hj

private theorem sumCandidates_eq_of_sumEnvEq {p q : Program} (h : SumEnvEq p q) :
    sumCandidates p = sumCandidates q ∧
    ∀ c ∈ sumCandidates p, p.funcs[c.1]? = q.funcs[c.1]? := by
  unfold sumCandidates
  rw [h.1]
  have hfn : ∀ (fi : Nat), (match p.funcs[fi]? with | some F => (oddDispatchIdxs F).map (fi, ·) | none => none) =
      (match q.funcs[fi]? with | some F => (oddDispatchIdxs F).map (fi, ·) | none => none) := by
    intro fi
    cases hp : p.funcs[fi]? with
    | none =>
        cases hq : q.funcs[fi]? with
        | none => rfl
        | some G =>
            cases hodd : oddDispatchIdxs G with
            | none => simp [hodd]
            | some idxs =>
                have heq := h.2 fi (.inr (by simp [hq, hodd]))
                rw [hp, hq] at heq; cases heq
    | some F =>
        cases hodd : oddDispatchIdxs F with
        | some idxs =>
            have heq := h.2 fi (.inl (by simp [hp, hodd]))
            rw [← heq, hp]
        | none =>
            cases hq : q.funcs[fi]? with
            | none => simp [hodd]
            | some G =>
                cases hoddG : oddDispatchIdxs G with
                | none => simp [hodd, hoddG]
                | some idxs =>
                    have heq := h.2 fi (.inr (by simp [hq, hoddG]))
                    have hFG : F = G := Option.some.inj (hp.symm.trans (heq.trans hq))
                    exact False.elim (by cases (hodd.symm.trans (hFG ▸ hoddG)))
  constructor
  · congr 1; funext fi; exact hfn fi
  · intro c hc
    rw [List.mem_filterMap] at hc
    obtain ⟨fi, _, hmap⟩ := hc
    cases hp : p.funcs[fi]? with
    | none => simp [hp] at hmap
    | some F =>
        simp only [hp] at hmap
        cases hodd : oddDispatchIdxs F with
        | none => simp [hodd] at hmap
        | some idxs =>
            simp only [hodd, Option.map_some, Option.some.injEq] at hmap
            subst hmap
            exact h.2 fi (.inl (by simp [hp, hodd]))

private theorem inferSumTable_eq {p q : Program} (hsz : p.funcs.size = q.funcs.size)
    (cands : List (FunId × List Nat)) (hc : ∀ c ∈ cands, p.funcs[c.1]? = q.funcs[c.1]?) :
    inferSumTable p cands = inferSumTable q cands ∧
    ∀ (g : Nat) (s : CallSummary), (inferSumTable p cands)[g]? = some (some s) → p.funcs[g]? = q.funcs[g]? := by
  unfold inferSumTable
  rw [hsz]
  let base : Array (Option CallSummary) :=
    cands.foldl (init := Array.replicate q.funcs.size none) fun t (fi, odd) =>
      t.set! fi (some { odd, blocks := #[] })
  have hbaseSome : ∀ (cs : List (FunId × List Nat)) (init : Array (Option CallSummary)),
      (∀ (g : Nat) (s : CallSummary), init[g]? = some (some s) → p.funcs[g]? = q.funcs[g]?) →
      (∀ c ∈ cs, p.funcs[c.1]? = q.funcs[c.1]?) →
      ∀ (g : Nat) (s : CallSummary), (cs.foldl (init := init) fun t (fi, odd) => t.set! fi (some { odd, blocks := #[] }))[g]? =
        some (some s) → p.funcs[g]? = q.funcs[g]? := by
    intro cs
    induction cs with
    | nil => intro init hi _ g s hgs; exact hi g s hgs
    | cons c rest ih =>
        intro init hi hcs g s hgs
        simp only [List.foldl_cons] at hgs
        apply ih _ _ (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) g s hgs
        intro g' s' hg'
        rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hg'
        by_cases hge : c.1 = g'
        · subst hge; exact hcs c (List.mem_cons_self ..)
        · simp only [hge, ↓reduceIte] at hg'; exact hi g' s' hg'
  have hstep : ∀ (cs : List (FunId × List Nat)) (init : Array (Option CallSummary)),
      (∀ (g : Nat) (s : CallSummary), init[g]? = some (some s) → p.funcs[g]? = q.funcs[g]?) →
      (∀ c ∈ cs, p.funcs[c.1]? = q.funcs[c.1]?) →
      cs.foldl (init := init) (fun t (fi, odd) =>
        match p.funcs[fi]? with | some F => t.set! fi (some { odd, blocks := inferSumBlocks base F odd }) | none => t) =
      cs.foldl (init := init) (fun t (fi, odd) =>
        match q.funcs[fi]? with | some F => t.set! fi (some { odd, blocks := inferSumBlocks base F odd }) | none => t) ∧
      ∀ (g : Nat) (s : CallSummary), (cs.foldl (init := init) fun t (fi, odd) =>
        match p.funcs[fi]? with | some F => t.set! fi (some { odd, blocks := inferSumBlocks base F odd }) | none => t)[g]? =
        some (some s) → p.funcs[g]? = q.funcs[g]? := by
    intro cs
    induction cs with
    | nil => intro init hi _; exact ⟨rfl, hi⟩
    | cons c rest ih =>
        intro init hi hcs
        have hc0 : p.funcs[c.1]? = q.funcs[c.1]? := hcs c (List.mem_cons_self ..)
        have hrest : ∀ x ∈ rest, p.funcs[x.1]? = q.funcs[x.1]? := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
        simp only [List.foldl_cons, hc0]
        cases hqf : q.funcs[c.1]? with
        | none => exact ih init hi hrest
        | some F =>
            apply ih _ _ hrest
            intro g' s' hg'
            dsimp only at hg'
            rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hg'
            by_cases hge : c.1 = g'
            · subst hge; exact hc0
            · simp only [hge, ↓reduceIte] at hg'; exact hi g' s' hg'
  have hbaseValid : ∀ (g : Nat) (s : CallSummary), base[g]? = some (some s) → p.funcs[g]? = q.funcs[g]? :=
    hbaseSome cands (Array.replicate q.funcs.size none) (fun g s h => by
      rw [Array.getElem?_replicate] at h; split at h <;> cases h) hc
  exact hstep cands base hbaseValid hc

private theorem checkSummaries_eq_of_agree {p q : Program} (sums : Array (Option CallSummary))
    (h : ∀ (g : Nat) (s : CallSummary), sums[g]? = some (some s) → p.funcs[g]? = q.funcs[g]?) :
    checkSummaries p sums = checkSummaries q sums := by
  unfold checkSummaries
  congr 1
  funext g
  cases hsg : sums[g]? with
  | none => rfl
  | some o =>
      cases o with
      | none => rfl
      | some s =>
          unfold checkSummary
          rw [h g s hsg, hsg]

private theorem sumsFix_eq {p q : Program} (hsz : p.funcs.size = q.funcs.size) :
    ∀ (fuel : Nat) (cands : List (FunId × List Nat)),
      (∀ c ∈ cands, p.funcs[c.1]? = q.funcs[c.1]?) →
      sumsFix p cands fuel = sumsFix q cands fuel
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, c :: cs, hc => by
      unfold sumsFix
      obtain ⟨htab, hdom⟩ := inferSumTable_eq hsz (c :: cs) hc
      have hchk := checkSummaries_eq_of_agree (inferSumTable p (c :: cs)) hdom
      dsimp only
      rw [← htab, hchk]
      split
      · rfl
      · have hfilt : (c :: cs).filter (fun (fi, _) => checkSummary p (inferSumTable p (c :: cs)) fi) =
            (c :: cs).filter (fun (fi, _) => checkSummary q (inferSumTable p (c :: cs)) fi) := by
          apply List.filter_congr
          intro x hx
          rcases x with ⟨fi, odd⟩
          dsimp only
          have hfi : p.funcs[fi]? = q.funcs[fi]? := hc (fi, odd) hx
          unfold checkSummary
          rw [hfi]
        rw [hfilt]
        exact sumsFix_eq hsz fuel _ (fun x hx => hc x (List.mem_filter.mp hx).1)

private theorem progSums_eq_of_sumEnvEq {p q : Program} (h : SumEnvEq p q) :
    progSums p = progSums q := by
  unfold progSums
  obtain ⟨hcands, hagree⟩ := sumCandidates_eq_of_sumEnvEq h
  rw [← hcands]
  exact sumsFix_eq h.1 _ _ hagree

private theorem array_set!_eq_self_iff {α : Type} [DecidableEq α] (a : Array α) {fi : Nat}
    {F G : α} (hF : a[fi]? = some F) :
    (a.set! fi G == a) = (G == F) := by
  have hlt : fi < a.size := (Array.getElem?_eq_some_iff.mp hF).1
  cases hgf : (G == F) with
  | true =>
      have heq : G = F := beq_iff_eq.mp hgf
      subst heq
      rw [beq_iff_eq]
      apply Array.ext
      · simp [Array.set!_eq_setIfInBounds]
      · intro i hi1 hi2
        have hget : (a.set! fi G)[i]? = a[i]? := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          by_cases hfi : fi = i
          · subst hfi
            simp only [↓reduceIte, hlt]
            exact hF.symm
          · simp [hfi]
        rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at hget
        exact Option.some.inj hget
  | false =>
      have hne : G ≠ F := fun heq => by simp [heq] at hgf
      cases hset : (a.set! fi G == a) with
      | false => rfl
      | true =>
          exfalso
          have heq : a.set! fi G = a := beq_iff_eq.mp hset
          have h1 : (a.set! fi G)[fi]? = some G := by
            rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
          rw [heq, hF] at h1
          exact hne (Option.some.inj h1).symm

private theorem prog_set!_eq_self_iff (p : Program) {fi : FunId} {F G : Func}
    (hF : p.funcs[fi]? = some F) :
    ({ p with funcs := p.funcs.set! fi G } == p) = (G == F) := by
  cases hgf : (G == F) with
  | true =>
      have h1 : p.funcs.set! fi G = p.funcs := beq_iff_eq.mp (by rw [array_set!_eq_self_iff p.funcs hF, hgf])
      rw [beq_iff_eq]
      cases p
      simp only [h1]
  | false =>
      have h1 : p.funcs.set! fi G ≠ p.funcs := by
        intro heq
        have := array_set!_eq_self_iff p.funcs (G := G) hF
        rw [heq, beq_self_eq_true] at this
        rw [hgf] at this
        cases this
      cases hpeq : ({ p with funcs := p.funcs.set! fi G } == p) with
      | false => rfl
      | true =>
          exfalso
          have heq : ({ p with funcs := p.funcs.set! fi G } : Program) = p := beq_iff_eq.mp hpeq
          exact h1 (congrArg Program.funcs heq)

private theorem set!_set!_same {α : Type} (a : Array α) (fi : Nat) (x y : α) :
    (a.set! fi x).set! fi y = a.set! fi y := by
  apply Array.ext
  · simp [Array.set!_eq_setIfInBounds]
  · intro i hi1 hi2
    have hget : ((a.set! fi x).set! fi y)[i]? = (a.set! fi y)[i]? := by
      simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    rw [Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2] at hget
    exact Option.some.inj hget

private theorem mergeJumpFuncLoop_local :
    ∀ (fuel : Nat) (p q : Program) (fi : FunId),
      p.funcs[fi]? = q.funcs[fi]? → fi < p.funcs.size → fi < q.funcs.size →
      ∃ G, mergeJumpFuncLoop fuel p fi = { p with funcs := p.funcs.set! fi G } ∧
           mergeJumpFuncLoop fuel q fi = { q with funcs := q.funcs.set! fi G }
  | 0, p, q, fi, hfi, hltp, hltq => by
      have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
      have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
      simp only [mergeJumpFuncLoop]
      refine ⟨p.funcs[fi], ?_, ?_⟩
      · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
      · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
  | fuel + 1, p, q, fi, hfi, hltp, hltq => by
      unfold mergeJumpFuncLoop
      rw [← hfi]
      have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
      rw [hp]
      dsimp only
      cases hsite : findMergeJumpSiteDriver p.funcs[fi] with
      | none =>
          have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
          refine ⟨p.funcs[fi], ?_, ?_⟩
          · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
          · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
      | some ab =>
          unfold mergeJumpSite
          rw [hp, ← hfi, hp]
          dsimp only
          cases hmode : mergeJumpMode p.funcs[fi] ab.1 ab.2 with
          | none =>
              have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
              refine ⟨p.funcs[fi], ?_, ?_⟩
              · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
              · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
          | some clearB =>
              dsimp only
              let G1 := buildMergedJumpFunc p.funcs[fi] ab.1 ab.2 clearB
              have hltp1 : fi < (p.funcs.set! fi G1).size := by simp [Array.set!_eq_setIfInBounds, hltp]
              have hltq1 : fi < (q.funcs.set! fi G1).size := by simp [Array.set!_eq_setIfInBounds, hltq]
              have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
                simp [Array.set!_eq_setIfInBounds, hltp, hltq]
              obtain ⟨G, hG1, hG2⟩ := mergeJumpFuncLoop_local fuel
                { p with funcs := p.funcs.set! fi G1 } { q with funcs := q.funcs.set! fi G1 } fi
                hfi1 hltp1 hltq1
              refine ⟨G, ?_, ?_⟩
              · rw [show buildMergedJumpFunc p.funcs[fi] ab.1 ab.2 clearB = G1 from rfl, hG1]
                simp only [set!_set!_same]
              · rw [show buildMergedJumpFunc p.funcs[fi] ab.1 ab.2 clearB = G1 from rfl, hG2]
                simp only [set!_set!_same]

private theorem checkProgramWithPlan_singleton_eq (p q : Program) (fi : FunId)
    (G : Func) (pl : FuncPlan) (hsz : p.funcs.size = q.funcs.size)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) :
    checkProgramWithPlan q { q with funcs := q.funcs.set! fi G }
      { funcs := (Array.replicate q.funcs.size none).set! fi (some pl) } =
    checkProgramWithPlan p { p with funcs := p.funcs.set! fi G }
      { funcs := (Array.replicate p.funcs.size none).set! fi (some pl) } := by
  unfold checkProgramWithPlan
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, Array.size_replicate,
    beq_self_eq_true, Bool.true_and, hsz]
  have hsum : checkSummaries q #[] = checkSummaries p #[] := rfl
  rw [hsum]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro hall j hj
    have hjlt := List.mem_range.mp hj
    have hjltp : j < p.funcs.size := hsz ▸ hjlt
    have h := hall j hj
    by_cases hji : j = fi
    · subst hji
      have hfg : p.funcs[j] = q.funcs[j] := Option.some.inj (by
        rw [← Array.getElem?_eq_getElem hjltp, ← Array.getElem?_eq_getElem hjlt]; exact hfi)
      simpa [hfg, hjlt, hjltp] using h
    · simp [Ne.symm hji, hjlt, hjltp]
  · intro hall j hj
    have hjlt := List.mem_range.mp hj
    have hjltp : j < p.funcs.size := hsz ▸ hjlt
    have h := hall j hj
    by_cases hji : j = fi
    · subst hji
      have hfg : p.funcs[j] = q.funcs[j] := Option.some.inj (by
        rw [← Array.getElem?_eq_getElem hjltp, ← Array.getElem?_eq_getElem hjlt]; exact hfi)
      simpa [← hfg, hjlt, hjltp] using h
    · simp [Ne.symm hji, hjlt]

private theorem runPruneAt_local {p q : Program} {fi : FunId}
    (hif : ProgIfaceEq p q) (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, runPruneAt p fi = { p with funcs := p.funcs.set! fi G } ∧
         runPruneAt q fi = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold runPruneAt
  rw [hp, hq]
  dsimp only
  split
  · refine ⟨p.funcs[fi], ?_, ?_⟩
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
  · split
    · refine ⟨p.funcs[fi], ?_, ?_⟩
      · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
      · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
    · let G := pruneUnreachable p.funcs[fi]
      have hcp := checkProgramWithPlan_singleton_eq p q fi G (inferFuncPlan p.funcs[fi] G) hif.1 hfi
      have hwf := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G) (fi := fi) (by
        simp [Array.set!_eq_setIfInBounds, hltp, hltq])
      rw [hcp, hwf]
      split
      · exact ⟨G, rfl, rfl⟩
      · refine ⟨p.funcs[fi], ?_, ?_⟩
        · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
        · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm

private theorem runLocalAt_local {p q : Program} {fi : FunId}
    (hif : ProgIfaceEq p q) (hsum : SumEnvEq p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, runLocalAt p fi = { p with funcs := p.funcs.set! fi G } ∧
         runLocalAt q fi = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold runLocalAt
  rw [hp, hq, progSums_eq_of_sumEnvEq hsum]
  dsimp only
  split
  · refine ⟨p.funcs[fi], ?_, ?_⟩
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
  · cases hopt : optimizeFuncWithPlan p.funcs[fi] (progSums q) with
    | mk G opl =>
        cases opl with
        | none =>
            refine ⟨p.funcs[fi], ?_, ?_⟩
            · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
            · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
        | some pl =>
            dsimp only
            have hwf := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G) (fi := fi) (by
              simp [Array.set!_eq_setIfInBounds, hltp, hltq])
            rw [hwf]
            split
            · exact ⟨G, rfl, rfl⟩
            · refine ⟨p.funcs[fi], ?_, ?_⟩
              · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
              · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm

private theorem mergeJumpOnlyAt_local {p q : Program} {fi : FunId}
    (hif : ProgIfaceEq p q) (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, mergeJumpOnlyAt p fi = { p with funcs := p.funcs.set! fi G } ∧
         mergeJumpOnlyAt q fi = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold mergeJumpOnlyAt
  obtain ⟨G0, hG0p, hG0q⟩ := mergeJumpFuncLoop_local mergeJumpFuel p q fi hfi hltp hltq
  rw [hG0p, hG0q]
  dsimp only
  rw [prog_set!_eq_self_iff p hp, prog_set!_eq_self_iff q hq]
  split
  · refine ⟨p.funcs[fi], ?_, ?_⟩
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
  · have hwf0 := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G0) (fi := fi) (by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq])
    rw [hwf0]
    let G1 := if checkFuncWf { p with funcs := p.funcs.set! fi G0 } fi then G0 else G0.splitCriticalEdges
    have hq1p : (if checkFuncWf { p with funcs := p.funcs.set! fi G0 } fi then
        { p with funcs := p.funcs.set! fi G0 } else splitCriticalEdgesAt { p with funcs := p.funcs.set! fi G0 } fi) =
        { p with funcs := p.funcs.set! fi G1 } := by
      dsimp only [G1]; split
      · rfl
      · unfold splitCriticalEdgesAt
        have hget : (p.funcs.set! fi G0)[fi]? = some G0 := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hltp]
        rw [hget]; simp
    have hq1q : (if checkFuncWf { p with funcs := p.funcs.set! fi G0 } fi then
        { q with funcs := q.funcs.set! fi G0 } else splitCriticalEdgesAt { q with funcs := q.funcs.set! fi G0 } fi) =
        { q with funcs := q.funcs.set! fi G1 } := by
      dsimp only [G1]; split
      · rfl
      · unfold splitCriticalEdgesAt
        have hget : (q.funcs.set! fi G0)[fi]? = some G0 := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hltq]
        rw [hget]; simp
    rw [hq1p, hq1q]
    have hif1 := progIfaceEq_set!_both hif fi G1
    have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G2, hG2p, hG2q⟩ := runPruneAt_local hif1 hfi1 (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [hG2p, hG2q]
    simp only [set!_set!_same]
    have hwf2 := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G2) (fi := fi) (by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq])
    rw [hwf2]
    split
    · exact ⟨G2, rfl, rfl⟩
    · refine ⟨p.funcs[fi], ?_, ?_⟩
      · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
      · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm

private theorem mergeJumpAt_local {p q : Program} {fi : FunId}
    (hif : ProgIfaceEq p q) (hsum : SumEnvEq p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, mergeJumpAt p fi = { p with funcs := p.funcs.set! fi G } ∧
         mergeJumpAt q fi = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold mergeJumpAt
  obtain ⟨G0, hG0p, hG0q⟩ := mergeJumpFuncLoop_local mergeJumpFuel p q fi hfi hltp hltq
  rw [hG0p, hG0q]
  dsimp only
  rw [prog_set!_eq_self_iff p hp, prog_set!_eq_self_iff q hq]
  split
  · refine ⟨p.funcs[fi], ?_, ?_⟩
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
  · have hwf0 := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G0) (fi := fi) (by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq])
    rw [hwf0]
    let G1 := if checkFuncWf { p with funcs := p.funcs.set! fi G0 } fi then G0 else G0.splitCriticalEdges
    have hq1p : (if checkFuncWf { p with funcs := p.funcs.set! fi G0 } fi then
        { p with funcs := p.funcs.set! fi G0 } else splitCriticalEdgesAt { p with funcs := p.funcs.set! fi G0 } fi) =
        { p with funcs := p.funcs.set! fi G1 } := by
      dsimp only [G1]; split
      · rfl
      · unfold splitCriticalEdgesAt
        have hget : (p.funcs.set! fi G0)[fi]? = some G0 := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hltp]
        rw [hget]; simp
    have hq1q : (if checkFuncWf { p with funcs := p.funcs.set! fi G0 } fi then
        { q with funcs := q.funcs.set! fi G0 } else splitCriticalEdgesAt { q with funcs := q.funcs.set! fi G0 } fi) =
        { q with funcs := q.funcs.set! fi G1 } := by
      dsimp only [G1]; split
      · rfl
      · unfold splitCriticalEdgesAt
        have hget : (q.funcs.set! fi G0)[fi]? = some G0 := by
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hltq]
        rw [hget]; simp
    rw [hq1p, hq1q]
    have hif1 := progIfaceEq_set!_both hif fi G1
    have hsum1 := sumEnvEq_set!_both hsum fi G1
    have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G2, hG2p, hG2q⟩ := runLocalAt_local hif1 hsum1 hfi1 (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [hG2p, hG2q]
    simp only [set!_set!_same]
    have hif2 := progIfaceEq_set!_both hif fi G2
    have hfi2 : (p.funcs.set! fi G2)[fi]? = (q.funcs.set! fi G2)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G3, hG3p, hG3q⟩ := mergeJumpOnlyAt_local hif2 hfi2 (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [hG3p, hG3q]
    simp only [set!_set!_same]
    have hwf3 := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G3) (fi := fi) (by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq])
    rw [hwf3]
    split
    · exact ⟨G3, rfl, rfl⟩
    · refine ⟨p.funcs[fi], ?_, ?_⟩
      · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
      · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm

private def ValidMergeSpec (p : Program) (spec : Array (Option Func)) : Prop :=
  ∀ fi G, spec[fi]? = some (some G) → (mergeJumpAt p fi).funcs[fi]? = some G

private def mergeJumpReplay (p : Program) (spec : Array (Option Func)) :
    Nat → Src.NatSet → Program → Bool → Bool → Program
  | 0, _, q, _, _ => q
  | fuel + 1, doneFns, q, sumsClean, ifaceClean =>
      match findNextMergeJumpFunc doneFns q with
      | none => q
      | some fi =>
          if sumsClean && ifaceClean && decide (fi < p.funcs.size) && (q.funcs[fi]? == p.funcs[fi]?) then
            match spec[fi]?, q.funcs[fi]? with
            | some (some G), some F =>
                let q' : Program := { q with funcs := q.funcs.set! fi G }
                let ifOk := funcIfaceEqB F G
                let sumOk := (G == F) || ((oddDispatchIdxs F).isNone && (oddDispatchIdxs G).isNone)
                mergeJumpReplay p spec fuel (doneFns.insert fi) q' sumOk ifOk
            | _, _ =>
                mergeJumpReplay p spec fuel (doneFns.insert fi) (mergeJumpAt q fi) false false
          else
            mergeJumpReplay p spec fuel (doneFns.insert fi) (mergeJumpAt q fi) false false

private theorem mergeJumpReplay_eq (p : Program) (spec : Array (Option Func))
    (hspec : ValidMergeSpec p spec) :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (q : Program) (sumsClean ifaceClean : Bool),
      (sumsClean = true → SumEnvEq p q) →
      (ifaceClean = true → ProgIfaceEq p q) →
      mergeJumpReplay p spec fuel doneFns q sumsClean ifaceClean =
        mergeJumpPassLoop fuel doneFns q
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, doneFns, q, sumsClean, ifaceClean, hsum, hif => by
      unfold mergeJumpReplay mergeJumpPassLoop
      cases hnext : findNextMergeJumpFunc doneFns q with
      | none => rfl
      | some fi =>
          dsimp only
          by_cases hcond : (sumsClean && ifaceClean && decide (fi < p.funcs.size) &&
              (q.funcs[fi]? == p.funcs[fi]?)) = true
          · rw [hcond]
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨hs, hi⟩, hltp⟩, hfi⟩ := hcond
            cases hsp : spec[fi]? with
            | none => exact mergeJumpReplay_eq p spec hspec fuel _ _ false false (fun h => by cases h) (fun h => by cases h)
            | some o =>
                cases o with
                | none => exact mergeJumpReplay_eq p spec hspec fuel _ _ false false (fun h => by cases h) (fun h => by cases h)
                | some G =>
                    cases hqfi : q.funcs[fi]? with
                    | none => exact mergeJumpReplay_eq p spec hspec fuel _ _ false false (fun h => by cases h) (fun h => by cases h)
                    | some F =>
                        have hsumP := hsum hs
                        have hifP := hif hi
                        obtain ⟨G', hGp, hGq⟩ := mergeJumpAt_local hifP hsumP hfi.symm hltp
                        have hGeq : G' = G := by
                          have h1 := hspec fi G hsp
                          rw [hGp] at h1
                          have h2 : (p.funcs.set! fi G')[fi]? = some G' := by
                            rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hltp]
                          rw [h2] at h1
                          exact Option.some.inj h1
                        subst hGeq
                        rw [hGq]
                        apply mergeJumpReplay_eq p spec hspec fuel _ _ _ _
                        · intro hsumOk
                          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hsumOk
                          rcases hsumOk with hGF | ⟨hNF, hNG⟩
                          · rw [hGF]
                            have hself : ({ q with funcs := q.funcs.set! fi F } : Program) = q :=
                              beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hqfi]; exact beq_self_eq_true _)
                            rw [hself]; exact hsumP
                          · exact sumEnvEq_set!_nonCand hsumP hqfi hNF hNG
                        · intro hifOk
                          exact progIfaceEq_set! hifP fi hqfi (funcIfaceEq_of_bool hifOk)
          · have hcondF : (sumsClean && ifaceClean && decide (fi < p.funcs.size) &&
                (q.funcs[fi]? == p.funcs[fi]?)) = false := Bool.eq_false_iff.mpr hcond
            rw [hcondF]
            exact mergeJumpReplay_eq p spec hspec fuel _ _ false false (fun h => by cases h) (fun h => by cases h)

/-- Deterministic `workers`-way parallel `mergeJumpPassLoop`: precomputes candidate
`mergeJumpAt p fi` results in parallel across `workers` LPT-balanced tasks and replays
in exact `findNextMergeJumpFunc` order, provably equal to `mergeJumpPassLoop`. -/
def mergeJumpPassLoopPar (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  if workers ≤ 1 || fuel == 0 || p.funcs.size ≤ 1 then
    mergeJumpPassLoop fuel doneFns p
  else
    let fis : Array FunId := (((hotFuncOrder p.funcs).filter fun fi =>
      !doneFns.contains fi &&
        match p.funcs[fi]? with
        | some F => F.blocks.size ≤ 6000 && (findMergeJumpSiteDriver F).isSome
        | none => false).take fuel).toArray
    if fis.size ≤ 1 then
      mergeJumpPassLoop fuel doneFns p
    else
      let computed : Array (FunId × Option Func) :=
        parMapRangeWeighted workers (fun k => funcWeight p (fis[k]?.getD 0)) fis.size fun k =>
          match fis[k]? with
          | some fi => (fi, (mergeJumpAt p fi).funcs[fi]?)
          | none => (0, none)
      let spec : Array (Option Func) :=
        computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
          match g? with
          | some G => acc.set! fi (some G)
          | none => acc
      mergeJumpReplay p spec fuel doneFns p true true

private theorem validMergeSpec_foldl (p : Program)
    (ps : List (FunId × Option Func))
    (hp : ∀ x ∈ ps, ∀ G, x.2 = some G → (mergeJumpAt p x.1).funcs[x.1]? = some G)
    (init : Array (Option Func)) (hinit : ValidMergeSpec p init) :
    ValidMergeSpec p (ps.foldl (fun acc (fi, g?) =>
      match g? with | some G => acc.set! fi (some G) | none => acc) init) := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
      simp only [List.foldl_cons]
      have hrest : ∀ y ∈ rest, ∀ G, y.2 = some G → (mergeJumpAt p y.1).funcs[y.1]? = some G :=
        fun y hy => hp y (List.mem_cons_of_mem _ hy)
      cases hx : x.2 with
      | none => exact ih hrest init hinit
      | some G =>
          apply ih hrest _
          intro fi G' hget
          dsimp only at hget
          rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hget
          by_cases heq : x.1 = fi
          · subst heq
            simp only [↓reduceIte] at hget
            split at hget
            · cases hget; exact hp x (List.mem_cons_self ..) G hx
            · cases hget
          · simp only [heq, ↓reduceIte] at hget
            exact hinit fi G' hget

theorem mergeJumpPassLoopPar_eq (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    mergeJumpPassLoopPar workers fuel doneFns p = mergeJumpPassLoop fuel doneFns p := by
  unfold mergeJumpPassLoopPar
  split
  · rfl
  · dsimp only
    split
    · rfl
    · let fis : Array FunId := (((hotFuncOrder p.funcs).filter fun fi =>
        !doneFns.contains fi &&
          match p.funcs[fi]? with
          | some F => F.blocks.size ≤ 6000 && (findMergeJumpSiteDriver F).isSome
          | none => false).take fuel).toArray
      let computed := parMapRangeWeighted workers (fun k => funcWeight p (fis[k]?.getD 0)) fis.size fun k =>
        match fis[k]? with
        | some fi => (fi, (mergeJumpAt p fi).funcs[fi]?)
        | none => (0, none)
      let spec := computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
        match g? with | some G => acc.set! fi (some G) | none => acc
      have hspec : ValidMergeSpec p spec := by
        change ValidMergeSpec p (computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
          match g? with | some G => acc.set! fi (some G) | none => acc)
        rw [← Array.foldl_toList]
        apply validMergeSpec_foldl p computed.toList _ _ (fun fi G h => by
          rw [Array.getElem?_replicate] at h; split at h <;> cases h)
        intro x hx G hxG
        have hx' : x ∈ ((List.range fis.size).toArray.map fun k =>
            match fis[k]? with | some fi => (fi, (mergeJumpAt p fi).funcs[fi]?) | none => (0, none)).toList := by
          simpa only [computed, parMapRangeWeighted_eq] using hx
        rw [Array.toList_map] at hx'
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx'
        cases hfk : fis[k]? with
        | none => simp [hfk] at hxG
        | some fi => simpa [hfk] using hxG
      exact mergeJumpReplay_eq p spec hspec fuel doneFns p true true
        (fun _ => sumEnvEq_refl p) (fun _ => progIfaceEq_refl p)

/-- Parallel `loopStages` (`runLoopVersionPar` + parallel jump coalescing). -/
def loopStagesParFull (workers : Nat) (p : Program) : Program :=
  let q := runLoopVersionPar workers p
  mergeJumpPassLoopPar workers mergeJumpPassFuel (sameFuncs p q) q

theorem loopStagesParFull_eq (workers : Nat) (p : Program) :
    loopStagesParFull workers p = loopStages p := by
  unfold loopStagesParFull loopStages
  simp only [runLoopVersionPar_eq, mergeJumpPassLoopPar_eq]

/-- Parallel `postLoopStages` (`stripMine4Program` + `unrollLoop` + `runStripMinePar` + parallel coalescing). -/
def postLoopStagesParFull (workers : Nat) (unchanged : Src.NatSet) (p : Program) : Program :=
  let q0 := stripMine4Program p
  let q1 := unrollLoop postUnrollFuel (unionNatSets unchanged (diffFuncs p q0)) q0
  let q2 := runStripMinePar workers q1
  mergeJumpPassLoopPar workers mergeJumpPassFuel (sameFuncs p q2) q2

theorem postLoopStagesParFull_eq (workers : Nat) (unchanged : Src.NatSet) (p : Program) :
    postLoopStagesParFull workers unchanged p = postLoopStages unchanged p := by
  unfold postLoopStagesParFull postLoopStages
  simp only [runStripMinePar_eq, mergeJumpPassLoopPar_eq]

/-- Deterministic parallel per-function `Lir.Opt` driver (`B12b`):
optimizes functions across `workers` LPT-balanced worker tasks (matching `--workers N`)
for `runLocal`, `mergeJumpPassLoop`, `runLoopVersion`, and `runStripMine`, preserving exact
function order and bit-identical output (`runPar_eq_run`). -/
def runPar (workers : Nat) (p : Program) (deny : CopyDeny := .leaf) : Program :=
  let p1 := runLocalPar workers p
  let p1s := slowExitPass (List.range p.funcs.size) p1
  let p1m := mergeJumpPassLoopPar workers mergeJumpPassFuel .leaf p1s
  let p1v := versionOddFuncLoop versionOddFuncFuel .leaf p1m
  let p2 := inlineTailLoop deny tailInlineFuel p1v
  let p3 := inlineHelpersLoop deny helperInlineFuel p2
  let p3t := tailLoopPass (List.range p.funcs.size) p3
  let p4 := versionOddLoop versionOddFuel .leaf p3t
  let p5 := ifConvLoop ifConvFuel .leaf p4
  let p6 := inlineSelfLoop selfInlineFuel .leaf p5
  let p7 := unrollLoop unrollFuel .leaf p6
  let p8 := sinkLoadPassLoop sinkLoadPassFuel .leaf p7
  let p9 := loopStagesParFull workers p8
  postLoopStagesParFull workers (sameFuncs p8 p9) p9

/-- **Bit-identical determinism theorem (`runPar_eq_run`)**: for every worker count
`workers`, program `p`, and copy gate `deny`, `runPar workers p deny = run p deny`.
Consequently, every soundness theorem (`run_wellFormed`, `run_sim`, `run_refines`)
transfers immediately to `runPar` with zero changes to existing proofs. -/
theorem runPar_eq_run (workers : Nat) (p : Program) (deny : CopyDeny := .leaf) :
    runPar workers p deny = run p deny := by
  unfold runPar run
  simp only [runLocalPar_eq, mergeJumpPassLoopPar_eq, loopStagesParFull_eq, postLoopStagesParFull_eq]

end IxCC.Lir.Opt
