import IxCC.Lir.Opt.Check
import IxCC.Lir.Opt.Gvn
import IxCC.Lir.Opt.Licm
import IxCC.Lir.Opt.Inline
import IxCC.Lir.Opt.Unroll
import IxCC.Lir.Opt.IfConv
import IxCC.Lir.Opt.MergeJump
import IxCC.Lir.Opt.SinkLoad
import IxCC.Lir.Opt.GuardPeel
import IxCC.Lir.Opt.SlowExit
import IxCC.Lir.Opt.TailLoop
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
  (F1, hoistLargeConstsFunc (gvnFunc (licmFunc F1) keep sums))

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
        let changed := termKeepKey? b1.term != termKeepKey? b2.term ||
          b1.term.edges.map (·.args) != b2.term.edges.map (·.args)
        if !changed then none
        else
          let segOk := bp.entryInv.isMemFree &&
            (checkSeg valOff bp.entryInv (splitByCalls b1.body.toList).1
              (splitByCalls b2.body.toList).1).isSome
          if segOk && !checkBlockAt valOff F G plan L bp sums then termKeepKey? b1.term else none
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
  let F2 := licmFunc F1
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
hot loops and large functions up to 2,500 blocks. -/
def maxLocalOptBlocks : Nat := 2500

/-- Skip trivial 0-block or empty-body 1-block stubs (such as pruned RC runtime stubs), as well
as huge 0-arg startup CAF initializers (> 400 blocks, e.g. 256-entry S-box table builders) that
run once at startup. -/
def isTrivialStub (F : Func) : Bool :=
  F.blocks.size == 0 || (F.blocks.size == 1 && F.blocks[0]!.body.isEmpty) ||
  (F.params.isEmpty && F.blocks.size > 400)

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

/-- Call summaries used by local optimization passes in `runProducer` and `versionOddFuncSimplifies`:
skip whole-program `progSums` when the program has many or very large odd-entry dispatch candidates
(e.g. large `--nat-cells` closures where `progSums` scans hundreds of functions per step). -/
def boundedLocalSums (p : Program) : Array (Option CallSummary) :=
  let cands := sumCandidates p
  if cands.length ≤ 64 && cands.all fun (fi, _) =>
      ((p.funcs[fi]?.map (·.blocks.size)).getD 0) ≤ 512 then
    progSums p
  else #[]

/-- Validated single-function local optimization using precomputed call summaries `sums`:
optimizes only function `fi`, validates with `checkFuncWithPlan` under `sums`, and checks
only function `fi`'s shape and SSA (`checkFuncWf`). -/
def runLocalAtWithSums (p : Program) (fi : FunId) (sums : Array (Option CallSummary)) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then p
      else match optimizeFuncWithPlan F sums with
      | (_, none) => p
      | (G, some _) =>
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          if checkFuncWf cand fi then cand else p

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

/-- `GuardPeel` and `TagUnswitch` cannot import this file; they keep their own copies. -/
example : TagUnswitch.maxFuncBlocks = maxLocalOptBlocks := rfl
example : TagUnswitch.trivialStub = isTrivialStub := rfl

/-- `runLoopVersion`'s candidate for function `i` of `p` and its plan: `GuardPeel.versionFunc`
(the pointer-tag unswitch, then the set-guard peel), kept only if the trusted validator accepts
its plan and the result is well formed in `p`. -/
def loopVersionPair (p : Program) (i : Nat) : Func × Option FuncPlan :=
  match p.funcs[i]? with
  | none => (default, none)
  | some F =>
      match GuardPeel.versionFunc F with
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
def versionOddFuncFuel : Nat := 16
def mergeJumpFuel : Nat := 512
def mergeJumpPassFuel : Nat := 96
def tailInlineFuel : Nat := 4
def helperInlineFuel : Nat := 8
def versionOddFuel : Nat := 6
def ifConvFuel : Nat := 128
def selfInlineFuel : Nat := 16
def unrollFuel : Nat := 4
def postUnrollFuel : Nat := 6
def sinkLoadFuel : Nat := 64
def sinkLoadPassFuel : Nat := 96
def selfInlineMaxBlocks : Nat := 96

/-- Partition `0 .. funcs.size - 1` into functions reachable via non-cold calls/tail-calls from
function `0` first, followed by all remaining functions (each in ascending `FunId` order).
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
    let seen0 := (Array.replicate n false).set! 0 true
    let hot := bfs n [0] seen0
    let (hs, cs) := (List.range n).foldl (init := (([] : List FunId), ([] : List FunId)))
      fun (hAcc, cAcc) fi =>
        if hot[fi]?.getD false then (fi :: hAcc, cAcc) else (hAcc, fi :: cAcc)
    hs.reverse ++ cs.reverse

/-- Extended forward jump-block merge site finder in $O(B + S)$ time (precomputed `predCounts`
and lazy single-pass register-use locations instead of $O(B^2 \cdot S)$ scans): finds the first
site matching `findMergeJumpSite` (`≤ 64` stmts: sole-predecessor merges, multi-predecessor
store-only/single-succ merges, and constant-arg threading into empty forward `.br` blocks), or
falls back to the first larger sole-predecessor straight-line merge (`≤ 256` stmts, zero code
duplication since the target block is cleared to a dead stub). -/
def findMergeJumpSiteDriver (F : Func) : Option (Label × Label) :=
  let n := F.blocks.size
  if n ≤ 1 then none
  else
    let predCounts := F.predCounts
    let edgesMono (a b : Label) (blkB : Block) : Bool :=
      blkB.term.edges.all fun e => decide (e.target ≤ a) == decide (e.target ≤ b)
    let needsUseMap : Bool :=
      (List.range n).any fun a =>
        match F.blocks[a]? with
        | none => false
        | some blkA =>
            !blkA.cold &&
            match blkA.term with
            | .jump { target := b, args := jArgs } =>
                a < b && b < n &&
                match F.blocks[b]? with
                | none => false
                | some blkB =>
                    !blkB.params.isEmpty &&
                    jArgs.length == blkB.params.length &&
                    blkA.body.size + blkB.body.size ≤ 256
            | _ => false
    -- `none`: unused; `some (some u)`: used only in block `u`; `some none`: used in ≥ 2 blocks.
    let regUseLoc : Src.NatMap (Option Label) :=
      if !needsUseMap then .leaf
      else
        let recUse (u : Label) (m : Src.NatMap (Option Label)) (x : VReg) :
            Src.NatMap (Option Label) :=
          match m.get? x with
          | none => m.insert x (some u)
          | some (some v) => if v == u then m else m.insert x none
          | some none => m
        (List.range n).foldl (init := .leaf) fun m u =>
          match F.blocks[u]? with
          | none => m
          | some blk =>
              let m1 := blk.body.foldl (init := m) fun acc s => s.uses.foldl (recUse u) acc
              let m2 := blk.term.uses.foldl (recUse u) m1
              blk.term.edgeUses.foldl (recUse u) m2
    let paramsUnusedFast (ps : List VReg) : Bool :=
      ps.isEmpty || ps.all fun p => (regUseLoc.get? p).isNone
    let paramsLocalToFast (b : Label) (ps : List VReg) : Bool :=
      ps.isEmpty || ps.all fun p =>
        match regUseLoc.get? p with
        | none => true
        | some (some u) => u == b
        | some none => false
    let rec scan : Nat → Nat → Option (Label × Label) → Option (Label × Label)
      | 0, _, pass2 => pass2
      | fuel + 1, a, pass2 =>
          if a ≥ n then pass2
          else
            let blkA := F.blocks[a]!
            if blkA.cold then scan fuel (a + 1) pass2
            else match blkA.term with
            | .jump { target := b, args := jArgs } =>
                if !(a < b) || b ≥ n then scan fuel (a + 1) pass2
                else
                  let blkB := F.blocks[b]!
                  let totalBody := blkA.body.size + blkB.body.size
                  if totalBody > 256 || jArgs.length != blkB.params.length || !edgesMono a b blkB then
                    scan fuel (a + 1) pass2
                  else if predCounts[b]! == 1 && paramsUnusedFast blkB.params then
                    if totalBody ≤ 64 then some (a, b)
                    else scan fuel (a + 1) (pass2.orElse fun _ => some (a, b))
                  else if totalBody ≤ 64 then
                    let multiCand :=
                      (blkB.body.size ≤ 16 && blkB.term.edges.length ≤ 1) ||
                      (blkB.body.isEmpty && !blkB.params.isEmpty &&
                        jArgs.any (fun | .imm _ => true | .v _ => false) &&
                        blkB.term.edges.all (fun e => decide (b < e.target)) &&
                        match blkB.term with | .br .. => true | _ => false)
                    if multiCand &&
                       noDupRegs blkB.params &&
                       paramsLocalToFast b blkB.params &&
                       (mjSubstStmts? (blkB.params.zip jArgs) blkB.body.toList).isSome &&
                       (mjSubstTerm? (blkB.params.zip jArgs) blkB.term).isSome then
                      some (a, b)
                    else scan fuel (a + 1) pass2
                  else scan fuel (a + 1) pass2
            | _ => scan fuel (a + 1) pass2
    scan n 0 none

def findNextMergeJumpFunc (doneFns : Src.NatSet) (p : Program) : Option FunId :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        if F.blocks.size ≤ 2000 && (findMergeJumpSiteDriver F).isSome then some fi else none

def findNextSinkLoadFunc (doneFns : Src.NatSet) (p : Program) : Option FunId :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        if F.blocks.size ≤ 1000 && (findSinkLoadSite F).isSome then some fi else none

def findNextTailHelperSite (p : Program) (deny : CopyDeny := .leaf) : Option (FunId × Label) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    (findTailHelperSite p fi deny).map fun b => (fi, b)

def findNextHelperSite (p : Program) (deny : CopyDeny := .leaf) : Option (FunId × Nat × Nat) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    (findHelperCallSite p fi deny).map fun (b, pos) => (fi, b, pos)

def findNextSelfSite (counts : Src.NatMap Nat) (p : Program) : Option (FunId × Nat × Nat) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    (findSelfCallSite p fi selfInlineMaxBlocks (counts.getD fi 0)).map fun (b, pos) => (fi, b, pos)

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
  let sums := boundedLocalSums p
  match versionOddFuncSite p fi oddParams with
  | none => false
  | some q =>
      hotCostAt (mergeJumpOnlyAt (runLocalAtWithSums q fi sums) fi) fi <
        hotCostAt (mergeJumpOnlyAt (runLocalAtWithSums p fi sums) fi) fi + oddParams.length + 1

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
tag checks, dead heap/drop branches, and empty jump chains vanish before inlining and unrolling. -/
def versionOddFuncLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextVersionOddFuncSite doneFns p with
      | none => p
      | some (fi, oddParams) =>
          let (p1, ch) := acceptFuncStep p fi (versionOddFuncSite p fi oddParams)
          if ch then
            versionOddFuncLoop fuel (doneFns.insert fi) (mergeJumpAt (runLocalAt p1 fi) fi)
          else p

/-- Iterated bounded tail-helper inlining (e.g. entry wrapper `f0(v0): tail f1(v0, 1, 1)`),
cleaning up the modified function with `runLocalAt` + `mergeJumpAt` after each step; only sites
`deny` allows. -/
def inlineTailLoop (deny : CopyDeny) : Nat → Program → Program
  | 0, p => p
  | fuel + 1, p =>
      match findNextTailHelperSite p deny with
      | none => p
      | some (fi, blk) =>
          let (p1, ch) := acceptFuncStep p fi (inlineTailSite p fi blk)
          if ch then inlineTailLoop deny fuel (mergeJumpAt (runLocalAt p1 fi) fi) else p

/-- Iterated bounded helper-call inlining, cleaning up with `runLocalAt` + `mergeJumpAt` after each
step; only sites `deny` allows. -/
def inlineHelpersLoop (deny : CopyDeny) : Nat → Program → Program
  | 0, p => p
  | fuel + 1, p =>
      match findNextHelperSite p deny with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then inlineHelpersLoop deny fuel (mergeJumpAt (runLocalAt p1 fi) fi) else p

/-- Iterated odd-fixnum loop versioning (at most one loop per function),
cleaning up with `runLocalAt` + `mergeJumpAt` after each step. -/
def versionOddLoop : Nat → Src.NatSet → Program → Program
  | 0, _, p => p
  | fuel + 1, doneFns, p =>
      match findNextVersionOddSite doneFns p with
      | none => p
      | some (fi, h, idxs, outers) =>
          let (p1, ch) := acceptFuncStep p fi (versionOddLoopSite p fi h idxs outers)
          if ch then
            versionOddLoop fuel (doneFns.insert fi) (mergeJumpAt (runLocalAt p1 fi) fi)
          else p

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

/-- Iterated bounded self-recursive inlining/peeling with per-function peel budgets and balanced
arm peeling, cleaning up with `runLocalAt` + `mergeJumpAt` + `slowExitStep` after each step so
cold slow returns from inlined versioned copies split out of the caller's hot continuation. -/
def inlineSelfLoop : Nat → Src.NatMap Nat → Program → Program
  | 0, _, p => p
  | fuel + 1, counts, p =>
      match findNextSelfSite counts p with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then
            let counts' := counts.insert fi (counts.getD fi 0 + 1)
            inlineSelfLoop fuel counts' (slowExitStep (mergeJumpAt (runLocalAt p1 fi) fi) fi)
          else p

/-- Iterated bounded hot-loop unrolling (`1 ≤ U ≤ 4`, at most one loop per function),
cleaning up with `runLocalAt` + `mergeJumpAt` after each step. -/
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
            else p
          else p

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

/-! ## Parallel producer driver (`Lir.Opt.runProducer`)

Untrusted parallel counterpart of `Lir.Opt.run` (mirroring `Xv.Alloc.runProducer` beside
`Xv.Alloc.run`): keeps `Lir.Opt.run` intact for `Lir.Proof.Opt.Sim` while running independent
per-function passes across cores via `Task.spawn` (largest-function-first LPT scheduling to
minimize the Amdahl's-law tail), hoisting capped call summaries (`boundedLocalSums`) once per
pass, batching forward jump coalescing in a single $O(B + S)$ sweep, and avoiding duplicate
`runLocalAt` / `checkFuncWf` / `checkProgramWithPlan` cycles. Every individual transformation
is still gated by the exact same trusted checkers (`checkFuncWithPlan`, `checkFuncWf`, and the
proved site steps). -/

/-- Parallel map over function indices `fis`, spawning tasks in descending `blocks.size` order
(LPT scheduling so giant functions launch first on worker threads) while returning results in
exact `fis` order. -/
private def parMapFuncsLpt {β : Type} (funcs : Array Func) (fis : Array FunId) (f : FunId → β) :
    Array β :=
  if fis.size < 2 then fis.map f
  else
    let order := fis.toList.mergeSort fun a b =>
      (funcs[a]?.map (·.blocks.size)).getD 0 ≥ (funcs[b]?.map (·.blocks.size)).getD 0
    let taskMap : Src.NatMap (Task β) :=
      order.foldl (init := .leaf) fun m fi => m.insert fi (Task.spawn fun _ => f fi)
    fis.map fun fi =>
      match taskMap.get? fi with
      | some t => t.get
      | none => f fi

/-- Updating function `fi` from `F` to `G` cannot change `boundedLocalSums` (whose `progSums`
only inspects functions with `oddDispatchIdxs`) when `G == F` or neither has an odd-entry
dispatch. -/
private def sumsUnaffectedBy (F G : Func) : Bool :=
  G == F || ((oddDispatchIdxs F).isNone && (oddDispatchIdxs G).isNone)

/-- Speculative parallel per-function pass over duplicate-free `fis` in deterministic order,
spawning tasks largest-first (LPT) and skipping redundant `boundedLocalSums` recomputations
whenever `sums0` is empty or the updated function has no odd-entry dispatch. -/
private def specPassProducer
    (step : Program → Array (Option CallSummary) → FunId → Program)
    (fis : List FunId) (p : Program) : Program :=
  match fis with
  | [] => p
  | [fi] => step p (boundedLocalSums p) fi
  | _ =>
      let sums0 := boundedLocalSums p
      let spawnOrder := fis.mergeSort fun a b =>
        (p.funcs[a]?.map (·.blocks.size)).getD 0 ≥ (p.funcs[b]?.map (·.blocks.size)).getD 0
      let taskMap : Src.NatMap (Task Program) :=
        spawnOrder.foldl (init := .leaf) fun m fi =>
          m.insert fi (Task.spawn fun _ => step p sums0 fi)
      let updateSums (q' : Program) (oldF newF : Func) (curSums : Array (Option CallSummary))
          (curMatch : Bool) : Array (Option CallSummary) × Bool :=
        if sums0.isEmpty || sumsUnaffectedBy oldF newF then (curSums, curMatch)
        else
          let s' := boundedLocalSums q'
          (s', s' == sums0)
      (fis.foldl (init := (p, sums0, true)) fun (q, curSums, sumsMatch) fi =>
        let runFresh : Unit → Program × Array (Option CallSummary) × Bool := fun _ =>
          let r := step q curSums fi
          match q.funcs[fi]?, r.funcs[fi]? with
          | some oldF, some newF =>
              let (s', m') := updateSums r oldF newF curSums sumsMatch
              (r, s', m')
          | _, _ =>
              if sums0.isEmpty then (r, curSums, true)
              else let s' := boundedLocalSums r; (r, s', s' == sums0)
        match taskMap.get? fi with
        | none => runFresh ()
        | some t =>
            if sumsMatch && q.funcs[fi]? == p.funcs[fi]? then
              let r0 := t.get
              match q.funcs[fi]?, r0.funcs[fi]? with
              | some oldF, some G =>
                  if r0.funcs.size == p.funcs.size then
                    if oldF == G then (q, curSums, sumsMatch)
                    else
                      let q' := { q with funcs := q.funcs.set! fi G }
                      let (s', m') := updateSums q' oldF G curSums sumsMatch
                      (q', s', m')
                  else runFresh ()
              | _, _ => runFresh ()
            else runFresh ()).1

/-- Single-pass / incremental forward jump-block coalescing in $O(B + S)$ time (maintaining
`predCounts` and `regUseLoc` incrementally instead of re-scanning the entire function up to
`mergeJumpFuel` times): performs only valid `mergeJumpMode` sole-predecessor (`≤ 64`, then
`≤ 256`) and multi-predecessor (`≤ 64` def-free / constant-arg `.br` threading) merges. -/
private def mergeJumpFuncBatch (fuel : Nat) (F : Func) : Func :=
  let n := F.blocks.size
  if n ≤ 1 || fuel == 0 then F
  else
    let hasCandJump := F.blocks.any fun blk =>
      !blk.cold && match blk.term with | .jump _ => true | _ => false
    if !hasCandJump then F
    else
      let predCounts0 := F.predCounts
      let needsUseMap : Bool :=
        (List.range n).any fun a =>
          match F.blocks[a]? with
          | none => false
          | some blkA =>
              !blkA.cold &&
              match blkA.term with
              | .jump { target := b, args := jArgs } =>
                  a < b && b < n &&
                  match F.blocks[b]? with
                  | none => false
                  | some blkB =>
                      !blkB.params.isEmpty &&
                      jArgs.length == blkB.params.length &&
                      blkA.body.size + blkB.body.size ≤ 256
              | _ => false
      let regUseLoc : Src.NatMap (Option Label) :=
        if !needsUseMap then .leaf
        else
          let recUse (u : Label) (m : Src.NatMap (Option Label)) (x : VReg) :
              Src.NatMap (Option Label) :=
            match m.get? x with
            | none => m.insert x (some u)
            | some (some v) => if v == u then m else m.insert x none
            | some none => m
          (List.range n).foldl (init := .leaf) fun m u =>
            match F.blocks[u]? with
            | none => m
            | some blk =>
                let m1 := blk.body.foldl (init := m) fun acc s => s.uses.foldl (recUse u) acc
                let m2 := blk.term.uses.foldl (recUse u) m1
                blk.term.edgeUses.foldl (recUse u) m2
      let paramsUnusedFast (ps : List VReg) : Bool :=
        ps.isEmpty || ps.all fun p => (regUseLoc.get? p).isNone
      let paramsLocalToFast (b : Label) (ps : List VReg) : Bool :=
        ps.isEmpty || ps.all fun p =>
          match regUseLoc.get? p with
          | none => true
          | some (some u) => u == b
          | some none => false
      let edgesMono (a b : Label) (blkB : Block) : Bool :=
        blkB.term.edges.all fun e => decide (e.target ≤ a) == decide (e.target ≤ b)
      let rec mergeFrom (bodyLimit : Nat) (allowMulti : Bool) (a : Label) :
          Nat → Array Block → Array Nat → Array Bool → Bool →
          Nat × Array Block × Array Nat × Array Bool × Bool
        | 0, bs, pcs, dead, ch => (0, bs, pcs, dead, ch)
        | rem + 1, bs, pcs, dead, ch =>
            if dead[a]! then (rem + 1, bs, pcs, dead, ch)
            else
              let blkA := bs[a]!
              if blkA.cold then (rem + 1, bs, pcs, dead, ch)
              else match blkA.term with
              | .jump { target := b, args := jArgs } =>
                  if !(a < b) || b ≥ n || dead[b]! then (rem + 1, bs, pcs, dead, ch)
                  else
                    let blkB := bs[b]!
                    let totalBody := blkA.body.size + blkB.body.size
                    if totalBody > bodyLimit || jArgs.length != blkB.params.length || !edgesMono a b blkB then
                      (rem + 1, bs, pcs, dead, ch)
                    else if pcs[b]! == 1 && paramsUnusedFast blkB.params then
                      let merged : Block :=
                        { blkA with body := blkA.body ++ blkB.body, term := blkB.term }
                      let bs' := (bs.set! a merged).set! b deadTrapBlock
                      let pcs' := pcs.set! b 0
                      let dead' := dead.set! b true
                      mergeFrom bodyLimit allowMulti a rem bs' pcs' dead' true
                    else if allowMulti && totalBody ≤ 64 then
                      let multiCand :=
                        (blkB.body.size ≤ 16 && blkB.term.edges.length ≤ 1) ||
                        (blkB.body.isEmpty && !blkB.params.isEmpty &&
                          jArgs.any (fun | .imm _ => true | .v _ => false) &&
                          blkB.term.edges.all (fun e => decide (b < e.target)) &&
                          match blkB.term with | .br .. => true | _ => false)
                      if multiCand && noDupRegs blkB.params && paramsLocalToFast b blkB.params then
                        let sub := blkB.params.zip jArgs
                        match mjSubstStmts? sub blkB.body.toList, mjSubstTerm? sub blkB.term with
                        | some body', some term' =>
                            let merged : Block :=
                              { blkA with body := blkA.body ++ body'.toArray, term := term' }
                            let bs' := bs.set! a merged
                            let pcs1 := pcs.modify b (· - 1)
                            let pcs' := term'.edges.foldl (init := pcs1) fun acc e =>
                              if e.target < acc.size then acc.modify e.target (· + 1) else acc
                            mergeFrom bodyLimit allowMulti a rem bs' pcs' dead true
                        | _, _ => (rem + 1, bs, pcs, dead, ch)
                      else (rem + 1, bs, pcs, dead, ch)
                    else (rem + 1, bs, pcs, dead, ch)
              | _ => (rem + 1, bs, pcs, dead, ch)
      let rec sweepRev (bodyLimit : Nat) (allowMulti : Bool) :
          Nat → Nat → Array Block → Array Nat → Array Bool → Bool →
          Nat × Array Block × Array Nat × Array Bool × Bool
        | 0, rem, bs, pcs, dead, ch => (rem, bs, pcs, dead, ch)
        | i + 1, rem, bs, pcs, dead, ch =>
            if rem == 0 then (0, bs, pcs, dead, ch)
            else
              let (rem', bs', pcs', dead', ch') := mergeFrom bodyLimit allowMulti i rem bs pcs dead ch
              sweepRev bodyLimit allowMulti i rem' bs' pcs' dead' ch'
      let (rem1, bs1, pcs1, dead1, ch1) :=
        sweepRev 64 true n fuel F.blocks predCounts0 (Array.replicate n false) false
      let (_, bs2, _, _, ch2) :=
        if rem1 == 0 then (0, bs1, pcs1, dead1, ch1)
        else sweepRev 256 false n rem1 bs1 pcs1 dead1 ch1
      if ch2 then { F with blocks := bs2 } else F

/-- Producer single-function unreachable-block pruning: validates `F → pruneUnreachable F`
directly with `checkFuncWithPlan` (avoiding `checkProgramWithPlan`'s $O(|p|)$ deep equality
over all untouched functions). -/
private def runPruneAtProducer (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then p
      else
        let G := pruneUnreachable F
        if G == F then p
        else
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          if checkFuncWf cand fi && checkFuncWithPlan F G (inferFuncPlan F G) then cand else p

/-- Producer single-function VReg compaction validating directly with `checkFuncWithPlan`. -/
private def runCompactAtProducer (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if F.defBound ≤ 2048 then p
      else
        let G := compactVRegs F
        if G == F then p
        else
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          if checkFuncWf cand fi && checkFuncWithPlan F G (inferFuncPlan F G) then cand else p

/-- Producer local pipeline matching `optimizeFuncWithPlan`, skipping the redundant second
`gvnFunc` when `F1 == F && F2 == F1` and the redundant `gvnFunc F2p` fallback when `F2p == F2`. -/
private def optimizeFuncWithPlanProducer (F : Func) (sums : Array (Option CallSummary) := #[]) :
    Func × Option FuncPlan :=
  let F1 := gvnFunc F (sums := sums)
  let F2 := licmFunc F1
  let F3 := if F2 == F1 && F1 == F then F1 else gvnFunc F2 (sums := sums)
  let G := hoistLargeConstsFunc F3
  if G == F then (F, none)
  else
    let plG := inferFuncPlan F G sums
    if checkFuncWithPlan F G plG sums then (G, some plG)
    else match repairFullWithPlan F sums repairRounds [] G plG with
    | some (Gk, plK) => (Gk, some plK)
    | none =>
      let F2p := licmPureFunc F1
      let Gp :=
        if F2p == F2 then G
        else if F2p == F1 && F1 == F then hoistLargeConstsFunc F1
        else hoistLargeConstsFunc (gvnFunc F2p (sums := sums))
      if Gp != G && Gp != F && Gp != F1 then
        let plP := inferFuncPlan F Gp sums
        if checkFuncWithPlan F Gp plP sums then (Gp, some plP)
        else
          let pl1 := inferFuncPlan F F1 sums
          if F1 != F && checkFuncWithPlan F F1 pl1 sums then (F1, some pl1)
          else pruneFuncWithPlan F sums
      else if F1 != G then
        let pl1 := inferFuncPlan F F1 sums
        if F1 != F && checkFuncWithPlan F F1 pl1 sums then (F1, some pl1)
        else pruneFuncWithPlan F sums
      else pruneFuncWithPlan F sums

/-- Producer single-function local optimization with hoisted summaries `sums`. -/
private def runLocalAtWithSumsProducer (p : Program) (fi : FunId)
    (sums : Array (Option CallSummary)) : Program × Bool :=
  match p.funcs[fi]? with
  | none => (p, false)
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then (p, false)
      else match optimizeFuncWithPlanProducer F sums with
      | (_, none) => (p, false)
      | (G, some _) =>
          let cand : Program := { p with funcs := p.funcs.set! fi G }
          if checkFuncWf cand fi then (cand, true) else (p, false)

/-- Producer jump-only coalescing using single-pass `mergeJumpFuncBatch` and
`runPruneAtProducer`. Returns `(p', changed)` with `p'` guaranteed well-formed if changed. -/
private def mergeJumpOnlyAtProducer (p : Program) (fi : FunId) : Program × Bool :=
  match p.funcs[fi]? with
  | none => (p, false)
  | some F =>
      let F0 := mergeJumpFuncBatch mergeJumpFuel F
      if F0 == F then (p, false)
      else
        let q0 : Program := { p with funcs := p.funcs.set! fi F0 }
        let q1 := if checkFuncWf q0 fi then q0 else splitCriticalEdgesAt q0 fi
        let q2 := runPruneAtProducer q1 fi
        if q2 != q1 then (q2, true)
        else if checkFuncWf q2 fi then (q2, true)
        else (p, false)

/-- Single-`runLocalAtWithSumsProducer` cleanup after a structural rewrite at `fi`: batch-coalesce
ready forward jump chains in $O(B + S)$, run ONE validated `runLocalAtWithSumsProducer` with
hoisted `sums`, coalesce newly exposed jump chains & prune dead stubs via
`mergeJumpOnlyAtProducer`, and gate on `checkFuncWf` without redundant re-checks. -/
def cleanupAtProducer (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      let F0 := mergeJumpFuncBatch mergeJumpFuel F
      let (q0', needWf0) : Program × Bool :=
        if F0 == F then (p, false)
        else
          let q0 : Program := { p with funcs := p.funcs.set! fi F0 }
          if checkFuncWf q0 fi then (q0, false)
          else (splitCriticalEdgesAt q0 fi, true)
      let (q1, ch1) := runLocalAtWithSumsProducer q0' fi sums
      let (q2, ch2) := mergeJumpOnlyAtProducer q1 fi
      if ch1 || ch2 || !needWf0 then q2
      else if checkFuncWf q2 fi then q2 else p

/-- Parallel validated per-function local optimization (`runLocal` counterpart) with LPT
largest-first task spawning. -/
def runLocalProducer (p : Program) : Program :=
  let sums := boundedLocalSums p
  let newFuncs := parMapFuncsLpt p.funcs (List.range p.funcs.size).toArray fun fi =>
    match p.funcs[fi]? with
    | none => default
    | some F =>
        if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then F
        else match optimizeFuncWithPlanProducer F sums with
        | (_, none) => F
        | (G, some _) =>
            if (G.checkShape p fi).toBool && (G.checkSsa fi).toBool then G else F
  { p with funcs := newFuncs }

/-- Single-`runLocalAtWithSumsProducer` slow-exit step at `fi`: checks `checkFuncWf` before
cleanup and defers `inferFuncPlan F G` + `checkFuncWithPlan F G` until cleanup actually lowers
`hotCostAt`, avoiding wasted plan inference on functions whose hot cost does not improve. -/
def slowExitStepProducer (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then p
      else match slowExitFunc F with
        | none => p
        | some G =>
            if G.blocks.size > maxLocalOptBlocks then p
            else
              let cand : Program := { p with funcs := p.funcs.set! fi G }
              if !checkFuncWf cand fi then p
              else
                let r := cleanupAtProducer cand sums fi
                if r == cand || !(hotCostAt r fi < hotCostAt p fi) then p
                else if checkFuncWithPlan F G (inferFuncPlan F G) then r else p

/-- Parallel slow-exit pass across all non-trivial functions within `maxLocalOptBlocks`. -/
def slowExitPassProducer (p : Program) : Program :=
  let fis := (List.range p.funcs.size).filter fun fi =>
    match p.funcs[fi]? with
    | some F => !isTrivialStub F && F.blocks.size ≤ maxLocalOptBlocks
    | none => false
  specPassProducer slowExitStepProducer fis p

/-- Single-function forward jump coalescing with hoisted `sums` (single-pass batch merge + one
`runLocalAtWithSumsProducer`). -/
def mergeJumpAtProducer (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      let F0 := mergeJumpFuncBatch mergeJumpFuel F
      if F0 == F then p
      else
        let q0 : Program := { p with funcs := p.funcs.set! fi F0 }
        let (q1, needWf1) := if checkFuncWf q0 fi then (q0, false) else (splitCriticalEdgesAt q0 fi, true)
        let (q2, ch2) := runLocalAtWithSumsProducer q1 fi sums
        let (q3, ch3) := mergeJumpOnlyAtProducer q2 fi
        if ch2 || ch3 || !needWf1 then q3
        else if checkFuncWf q3 fi then q3 else p

/-- Parallel forward jump coalescing pass (`mergeJumpPassLoop` counterpart): scans candidate
functions once in `hotFuncOrder` and optimizes up to `fuel` of them in parallel. -/
def mergeJumpPassProducer (fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  let fis := ((hotFuncOrder p.funcs).filter fun fi =>
    !doneFns.contains fi &&
      match p.funcs[fi]? with
      | some F => F.blocks.size ≤ 2000 && (findMergeJumpSiteDriver F).isSome
      | none => false).take fuel
  specPassProducer mergeJumpAtProducer fis p

/-- Parallel odd-fixnum entry function versioning pass (`versionOddFuncLoop` counterpart):
evaluates all candidate functions in parallel (LPT order) with hoisted `sums` and one cleanup
cycle, retaining up to `fuel` functions whose hot cost strictly improves. -/
def versionOddFuncPassProducer (fuel : Nat) (p : Program) : Program :=
  let cands : List (FunId × List Lir.VReg) :=
    (hotFuncOrder p.funcs).filterMap fun fi =>
      match p.funcs[fi]? with
      | none => none
      | some F => (findVersionOddFuncSiteIn p fi F).map (fi, ·)
  if cands.isEmpty || fuel == 0 then p
  else
    let sums0 := boundedLocalSums p
    let evalCand (q : Program) (sums : Array (Option CallSummary)) (fi : FunId)
        (oddParams : List Lir.VReg) : Option Func :=
      let (q1, ch) := acceptFuncStep q fi (versionOddFuncSite q fi oddParams)
      if !ch then none
      else
        let q2 := cleanupAtProducer q1 sums fi
        if checkFuncWf q2 fi && hotCostAt q2 fi < hotCostAt q fi + oddParams.length + 1 then
          q2.funcs[fi]?
        else none
    let spawnOrder := cands.mergeSort fun a b =>
      (p.funcs[a.1]?.map (·.blocks.size)).getD 0 ≥ (p.funcs[b.1]?.map (·.blocks.size)).getD 0
    let taskMap : Src.NatMap (Task (Option Func)) :=
      spawnOrder.foldl (init := .leaf) fun m (fi, ps) =>
        m.insert fi (Task.spawn fun _ => evalCand p sums0 fi ps)
    (cands.foldl (init := (p, fuel, sums0, true)) fun (q, rem, curSums, sumsMatch) (fi, ps) =>
      if rem == 0 then (q, 0, curSums, sumsMatch)
      else
        let res? :=
          match taskMap.get? fi with
          | some t =>
              if sumsMatch && q.funcs[fi]? == p.funcs[fi]? then t.get
              else evalCand q curSums fi ps
          | none => evalCand q curSums fi ps
        match res? with
        | some G =>
            let q' := { q with funcs := q.funcs.set! fi G }
            let (s', m') :=
              if sums0.isEmpty then (curSums, true)
              else
                let s := boundedLocalSums q'
                (s, s == sums0)
            (q', rem - 1, s', m')
        | none => (q, rem, curSums, sumsMatch)).1

/-- Bounded tail-helper inlining with hoisted `boundedLocalSums` and single-local cleanup. -/
def inlineTailLoopProducer (deny : CopyDeny) : Nat → Program → Program
  | 0, p => p
  | fuel + 1, p =>
      match findNextTailHelperSite p deny with
      | none => p
      | some (fi, blk) =>
          let (p1, ch) := acceptFuncStep p fi (inlineTailSite p fi blk)
          if ch then inlineTailLoopProducer deny fuel (cleanupAtProducer p1 (boundedLocalSums p1) fi)
          else p

/-- Bounded helper-call inlining with hoisted `boundedLocalSums` and single-local cleanup. -/
def inlineHelpersLoopProducer (deny : CopyDeny) : Nat → Program → Program
  | 0, p => p
  | fuel + 1, p =>
      match findNextHelperSite p deny with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then inlineHelpersLoopProducer deny fuel (cleanupAtProducer p1 (boundedLocalSums p1) fi)
          else p

/-- Self-tail-call-to-loop conversion at `fi` with hoisted `sums` and single-local cleanup. -/
def tailLoopAtProducer (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F =>
      if isTrivialStub F || 2 * F.blocks.size > maxLocalOptBlocks then p
      else match tailLoopFunc F fi with
        | none => p
        | some G =>
            let cand : Program := { p with funcs := p.funcs.set! fi G }
            if checkFuncWf cand fi && checkFuncWithPlan F G (inferFuncPlan F G) #[] (some fi) then
              cleanupAtProducer cand sums fi
            else p

/-- Parallel self-tail-call-to-loop pass across all eligible functions. -/
def tailLoopPassProducer (p : Program) : Program :=
  let fis := (List.range p.funcs.size).filter fun fi =>
    match p.funcs[fi]? with
    | some F => !isTrivialStub F && 2 * F.blocks.size ≤ maxLocalOptBlocks
    | none => false
  specPassProducer tailLoopAtProducer fis p

/-- Parallel odd-fixnum loop versioning pass (`versionOddLoop` counterpart). -/
def versionOddLoopProducer (fuel : Nat) (p : Program) : Program :=
  let fis := ((hotFuncOrder p.funcs).filter fun fi =>
    match p.funcs[fi]? with
    | some F => (findVersionOddLoopSite F).isSome
    | none => false).take fuel
  let step (q : Program) (sums : Array (Option CallSummary)) (fi : FunId) : Program :=
    match q.funcs[fi]? >>= findVersionOddLoopSite with
    | none => q
    | some (h, idxs, outers) =>
        let (q1, ch) := acceptFuncStep q fi (versionOddLoopSite q fi h idxs outers)
        if ch then cleanupAtProducer q1 sums fi else q
  specPassProducer step fis p

private def ifConvDiamondStepProducer (p : Program) (sums : Array (Option CallSummary))
    (fi : FunId) (b : Label) : Program × Bool :=
  match ifConvDiamondSite p fi b with
  | none => (p, false)
  | some q0 =>
      let q1 := runPruneAtProducer (ifConvFuncLoop ifConvFuel q0 fi) fi
      let (q1m, _) := mergeJumpOnlyAtProducer q1 fi
      let (q1l, _) := runLocalAtWithSumsProducer q1m fi sums
      let (q1m2, _) := mergeJumpOnlyAtProducer q1l fi
      let q2 := runCompactAtProducer q1m2 fi
      if checkFuncWf q2 fi then (q2, true) else (p, false)

private def ifConvFuncStepsProducer (fuel : Nat) (p : Program) (sums : Array (Option CallSummary))
    (fi : FunId) : Program × Nat :=
  let rec go : Nat → Nat → Program → Program × Nat
    | 0, used, q => (q, used)
    | f + 1, used, q =>
        match q.funcs[fi]? with
        | none => (q, used)
        | some F =>
            match findIfConvDiamondSite F with
            | none => (q, used)
            | some b =>
                let (q', ch) := ifConvDiamondStepProducer q sums fi b
                if ch then go f (used + 1) q' else (q, used + 1)
  go fuel 0 p

/-- Parallel branchless diamond if-conversion pass (`ifConvLoop` counterpart) with LPT
spawning and cached summary tracking. -/
def ifConvLoopProducer (fuel : Nat) (p : Program) : Program :=
  let fis := (hotFuncOrder p.funcs).filter fun fi =>
    match p.funcs[fi]? with
    | some F => (findIfConvDiamondSite F).isSome
    | none => false
  if fis.isEmpty || fuel == 0 then p
  else
    let sums0 := boundedLocalSums p
    let spawnOrder := fis.mergeSort fun a b =>
      (p.funcs[a]?.map (·.blocks.size)).getD 0 ≥ (p.funcs[b]?.map (·.blocks.size)).getD 0
    let taskMap : Src.NatMap (Task (Program × Nat)) :=
      spawnOrder.foldl (init := .leaf) fun m fi =>
        m.insert fi (Task.spawn fun _ => ifConvFuncStepsProducer fuel p sums0 fi)
    let updateSums (q' : Program) (oldF newF : Func) (curSums : Array (Option CallSummary))
        (curMatch : Bool) : Array (Option CallSummary) × Bool :=
      if sums0.isEmpty || sumsUnaffectedBy oldF newF then (curSums, curMatch)
      else
        let s' := boundedLocalSums q'
        (s', s' == sums0)
    (fis.foldl (init := (p, fuel, sums0, true)) fun (q, rem, curSums, sumsMatch) fi =>
      if rem == 0 then (q, 0, curSums, sumsMatch)
      else
        let runSeq : Unit → Program × Nat × Array (Option CallSummary) × Bool := fun _ =>
          let (r, used) := ifConvFuncStepsProducer rem q curSums fi
          match q.funcs[fi]?, r.funcs[fi]? with
          | some oldF, some newF =>
              let (s', m') := updateSums r oldF newF curSums sumsMatch
              (r, rem - used, s', m')
          | _, _ =>
              if sums0.isEmpty then (r, rem - used, curSums, true)
              else let s' := boundedLocalSums r; (r, rem - used, s', s' == sums0)
        match taskMap.get? fi with
        | none => runSeq ()
        | some t =>
            if sumsMatch && q.funcs[fi]? == p.funcs[fi]? then
              let (r0, used) := t.get
              if used ≤ rem then
                match q.funcs[fi]?, r0.funcs[fi]? with
                | some oldF, some G =>
                    if r0.funcs.size == p.funcs.size then
                      if oldF == G then (q, rem - used, curSums, sumsMatch)
                      else
                        let q' := { q with funcs := q.funcs.set! fi G }
                        let (s', m') := updateSums q' oldF G curSums sumsMatch
                        (q', rem - used, s', m')
                    else runSeq ()
                | _, _ => runSeq ()
              else runSeq ()
            else runSeq ()).1

/-- Bounded self-recursive peeling with hoisted `boundedLocalSums` and single-local cleanup. -/
def inlineSelfLoopProducer : Nat → Src.NatMap Nat → Program → Program
  | 0, _, p => p
  | fuel + 1, counts, p =>
      match findNextSelfSite counts p with
      | none => p
      | some (fi, blk, pos) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then
            let sums := boundedLocalSums p1
            let q := slowExitStepProducer (cleanupAtProducer p1 sums fi) sums fi
            let counts' := counts.insert fi (counts.getD fi 0 + 1)
            inlineSelfLoopProducer fuel counts' q
          else p

/-- Parallel bounded hot-loop unrolling pass (`unrollLoop` counterpart). -/
def unrollLoopProducer (fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  let fis := ((hotFuncOrder p.funcs).filter fun fi =>
    !doneFns.contains fi &&
      match p.funcs[fi]? with
      | some F => (findUnrollLoopSite F).isSome
      | none => false).take fuel
  let step (q : Program) (sums : Array (Option CallSummary)) (fi : FunId) : Program :=
    match q.funcs[fi]? >>= findUnrollLoopSite with
    | none => q
    | some (h, U) =>
        if 1 ≤ U && U ≤ 4 then
          let (q1, ch) := acceptFuncStep q fi (unrollLoopSite q fi h U)
          if ch then cleanupAtProducer q1 sums fi else q
        else q
  specPassProducer step fis p

/-- Single-function dead-load sinking with hoisted `sums`. -/
def sinkLoadAtProducer (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) : Program :=
  let q0 := sinkLoadFuncLoop sinkLoadFuel p fi
  if q0 == p then p
  else
    let (q1, ch1) := runLocalAtWithSumsProducer q0 fi sums
    let (q2, ch2) := mergeJumpOnlyAtProducer q1 fi
    if ch1 || ch2 then q2
    else if checkFuncWf q2 fi then q2 else p

/-- Parallel dead-load sinking pass (`sinkLoadPassLoop` counterpart). -/
def sinkLoadPassProducer (fuel : Nat) (p : Program) : Program :=
  let fis := ((hotFuncOrder p.funcs).filter fun fi =>
    match p.funcs[fi]? with
    | some F => F.blocks.size ≤ 1000 && (findSinkLoadSite F).isSome
    | none => false).take fuel
  specPassProducer sinkLoadAtProducer fis p

/-- Parallel validated loop versioning (`runLoopVersion` counterpart) with LPT spawning. Each
accepted function already passed `checkFuncWithPlan`, `checkShape`, and `checkSsa` in
`loopVersionPair`. -/
def runLoopVersionProducer (p : Program) : Program :=
  let newFuncs := parMapFuncsLpt p.funcs (List.range p.funcs.size).toArray fun fi =>
    (loopVersionPair p fi).1
  { p with funcs := newFuncs }

/-- Parallel validated 4× loop strip-mining (`runStripMine` counterpart) with LPT spawning. Each
accepted function already passed `checkFuncWithPlan`, `checkShape`, and `checkSsa` in
`stripMinePair`. -/
def runStripMineProducer (p : Program) : Program :=
  let newFuncs := parMapFuncsLpt p.funcs (List.range p.funcs.size).toArray fun fi =>
    (stripMinePair p fi).1
  { p with funcs := newFuncs }

/-- Parallel loop versioning followed by jump coalescing on changed functions. -/
def loopStagesProducer (p : Program) : Program :=
  let q := runLoopVersionProducer p
  mergeJumpPassProducer mergeJumpPassFuel (sameFuncs p q) q

/-- Parallel post-versioning strip-mining, unrolling, and straight-line block coalescing. -/
def postLoopStagesProducer (unchanged : Src.NatSet) (p : Program) : Program :=
  let q0 := stripMine4Program p
  let q1 := unrollLoopProducer postUnrollFuel (unionNatSets unchanged (diffFuncs p q0)) q0
  let q2 := runStripMineProducer q1
  mergeJumpPassProducer mergeJumpPassFuel (sameFuncs p q2) q2

/-- Parallel validated Lir SSA + structural optimizer for the uncertified producer path
(`Recheck.NatCells.produceObject`): runs the same 13 stages as `Lir.Opt.run` with per-function
`Task.spawn` parallelism (largest-first LPT scheduling), hoisted capped call summaries
(`boundedLocalSums`), single-pass $O(B + S)$ jump coalescing, and single-local cleanup, with
every transformation validated by `checkFuncWithPlan`, `checkFuncWf`, and the proved site steps. -/
def runProducer (p : Program) (deny : CopyDeny := .leaf) : Program :=
  let p1 := runLocalProducer p
  let p1s := slowExitPassProducer p1
  let p1m := mergeJumpPassProducer mergeJumpPassFuel .leaf p1s
  let p1v := versionOddFuncPassProducer versionOddFuncFuel p1m
  let p2 := inlineTailLoopProducer deny tailInlineFuel p1v
  let p3 := inlineHelpersLoopProducer deny helperInlineFuel p2
  let p3t := tailLoopPassProducer p3
  let p4 := versionOddLoopProducer versionOddFuel p3t
  let p5 := ifConvLoopProducer ifConvFuel p4
  let p6 := inlineSelfLoopProducer selfInlineFuel .leaf p5
  let p7 := unrollLoopProducer unrollFuel .leaf p6
  let p8 := sinkLoadPassProducer sinkLoadPassFuel p7
  let p9 := loopStagesProducer p8
  postLoopStagesProducer (sameFuncs p8 p9) p9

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
