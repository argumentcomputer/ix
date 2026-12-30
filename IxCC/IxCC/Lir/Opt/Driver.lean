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
import IxCC.Lir.Opt.ParSpec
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

/-- Validated single-function local optimization using precomputed call summaries `sums`:
optimizes only function `fi`, validates with `checkFuncWithPlan` under `sums`, and checks
only that function's shape and SSA (`checkFuncWf`). -/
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
`localSums p`, then checks only that function's shape and SSA (`checkFuncWf`); the
singleton-plan `checkProgramWithPlan` holds by construction (`runLocalAt_check`), so untouched
functions are never re-compared. -/
def runLocalAt (p : Program) (fi : FunId) : Program :=
  runLocalAtWithSums p fi (localSums p)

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

/-- Extended forward jump-block merge site finder in `O(B + S)` time (precomputed `predCounts`
and lazy single-pass register-use locations instead of `O(B^2 * S)` scans): finds the first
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

/-- Single linear pass over `order` coalescing forward jump chains in up to `fuel` functions
(`≤ 6000` blocks), eliminating repeated `O(F)` `hotFuncOrder` rescans. -/
def mergeJumpOrderLoop : Nat → Src.NatSet → List FunId → Program → Program
  | _, _, [], p => p
  | 0, _, _ :: _, p => p
  | fuel + 1, doneFns, fi :: rest, p =>
      if doneFns.contains fi then mergeJumpOrderLoop (fuel + 1) doneFns rest p
      else match p.funcs[fi]? with
      | none => mergeJumpOrderLoop (fuel + 1) doneFns rest p
      | some F =>
          if F.blocks.size ≤ 6000 && (findMergeJumpSiteDriver F).isSome then
            mergeJumpOrderLoop fuel (doneFns.insert fi) rest (mergeJumpAt p fi)
          else mergeJumpOrderLoop (fuel + 1) doneFns rest p

/-- Coalesce forward jump chains across functions (`≤ 6000` blocks) in a single `hotFuncOrder`
pass to eliminate `jmp +0` hops left by branch folding and RC inlining. -/
def mergeJumpPassLoop (fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  mergeJumpOrderLoop fuel doneFns (hotFuncOrder p.funcs) p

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

/-- Single linear pass over `order` sinking dead loads in up to `fuel` functions (`≤ 3000` blocks). -/
def sinkLoadOrderLoop : Nat → Src.NatSet → List FunId → Program → Program
  | _, _, [], p => p
  | 0, _, _ :: _, p => p
  | fuel + 1, doneFns, fi :: rest, p =>
      if doneFns.contains fi then sinkLoadOrderLoop (fuel + 1) doneFns rest p
      else match p.funcs[fi]? with
      | none => sinkLoadOrderLoop (fuel + 1) doneFns rest p
      | some F =>
          if F.blocks.size ≤ 3000 && (findSinkLoadSite F).isSome then
            sinkLoadOrderLoop fuel (doneFns.insert fi) rest (sinkLoadAt p fi)
          else sinkLoadOrderLoop (fuel + 1) doneFns rest p

/-- Sink dead loads across functions (`≤ 3000` blocks) in a single `hotFuncOrder` pass to shorten
hot-path live ranges and eliminate dead field loads before RC/tag/key branches. -/
def sinkLoadPassLoop (fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  sinkLoadOrderLoop fuel doneFns (hotFuncOrder p.funcs) p

/-- Whether versioning `fi` on `oddParams` removes anything from its fast copy: compares
local SSA simplification (`#[]` summaries, strictly `O(|F|)` with zero whole-program `progSums`
scans) on the versioned vs unversioned function. -/
def versionOddFuncSimplifies (funcs : Array Func) (fi : FunId) (oddParams : List VReg) : Bool :=
  let p : Program := { funcs, main := 0 }
  match versionOddFuncSite p fi oddParams with
  | none => false
  | some q =>
      hotCostAt (mergeJumpOnlyAt (runLocalAtWithSums q fi #[]) fi) fi <
        hotCostAt (mergeJumpOnlyAt (runLocalAtWithSums p fi #[]) fi) fi + oddParams.length + 1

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

/-- Single linear pass over `order` for odd-fixnum entry function versioning (at most once per
function, testing each candidate function at most once instead of `O(fuel * F)` times). -/
def versionOddFuncOrderLoop : Nat → Src.NatSet → List FunId → Program → Program
  | _, _, [], p => p
  | 0, _, _ :: _, p => p
  | fuel + 1, doneFns, fi :: rest, p =>
      if doneFns.contains fi then versionOddFuncOrderLoop (fuel + 1) doneFns rest p
      else match p.funcs[fi]? with
      | none => versionOddFuncOrderLoop (fuel + 1) doneFns rest p
      | some F =>
          match findVersionOddFuncSiteIn p fi F with
          | none => versionOddFuncOrderLoop (fuel + 1) doneFns rest p
          | some oddParams =>
              if versionOddFuncSimplifies p.funcs fi oddParams then
                let (p1, ch) := acceptFuncStep p fi (versionOddFuncSite p fi oddParams)
                if ch then
                  versionOddFuncOrderLoop fuel (doneFns.insert fi) rest (mergeJumpAt (runLocalAt p1 fi) fi)
                else
                  versionOddFuncOrderLoop fuel (doneFns.insert fi) rest p
              else versionOddFuncOrderLoop (fuel + 1) doneFns rest p

/-- Iterated odd-fixnum entry function versioning (at most once per function) in a single
`hotFuncOrder` pass, cleaning up the modified function with `runLocalAt` + `mergeJumpAt`. -/
def versionOddFuncLoop (fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  versionOddFuncOrderLoop fuel doneFns (hotFuncOrder p.funcs) p

/-- Scan `order` forward for the next unskipped function with a tail-helper inline site,
returning `(fi, blk, rest)` so each skipped function is visited at most once. -/
def nextTailHelperInOrder (p : Program) (deny : CopyDeny) (skipFns : Src.NatSet) :
    List FunId → Option (FunId × Label × List FunId)
  | [] => none
  | fi :: rest =>
      if skipFns.contains fi then nextTailHelperInOrder p deny skipFns rest
      else match findTailHelperSite p fi deny with
      | some blk => some (fi, blk, rest)
      | none => nextTailHelperInOrder p deny skipFns rest

/-- Single linear pass over `order` for bounded tail-helper inlining (keeps `fi` while it still
inlines additional sites, advances to `rest` on `none`/rejection with zero rescanning). -/
def inlineTailOrderLoop (deny : CopyDeny) :
    Nat → Src.NatSet → List FunId → Program → Program
  | 0, _, _, p => p
  | fuel + 1, skipFns, order, p =>
      match nextTailHelperInOrder p deny skipFns order with
      | none => p
      | some (fi, blk, rest) =>
          let (p1, ch) := acceptFuncStep p fi (inlineTailSite p fi blk)
          if ch then
            inlineTailOrderLoop deny fuel skipFns (fi :: rest) (mergeJumpAt (runLocalAt p1 fi) fi)
          else
            inlineTailOrderLoop deny fuel (skipFns.insert fi) rest p

/-- Iterated bounded tail-helper inlining in a single `hotFuncOrder` pass; only sites `deny` allows. -/
def inlineTailLoopWith (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet) (p : Program) :
    Program :=
  inlineTailOrderLoop deny fuel skipFns (hotFuncOrder p.funcs) p

/-- Iterated bounded tail-helper inlining (e.g. entry wrapper `f0(v0): tail f1(v0, 1, 1)`),
cleaning up the modified function with `runLocalAt` + `mergeJumpAt` after each step; only sites
`deny` allows. -/
def inlineTailLoop (deny : CopyDeny) (fuel : Nat) (p : Program) : Program :=
  inlineTailLoopWith deny fuel .leaf p

/-- Scan `order` forward for the next unskipped function with a helper-call inline site. -/
def nextHelperCallInOrder (p : Program) (deny : CopyDeny) (skipFns : Src.NatSet) :
    List FunId → Option (FunId × Label × Nat × List FunId)
  | [] => none
  | fi :: rest =>
      if skipFns.contains fi then nextHelperCallInOrder p deny skipFns rest
      else match findHelperCallSite p fi deny with
      | some (blk, pos) => some (fi, blk, pos, rest)
      | none => nextHelperCallInOrder p deny skipFns rest

/-- Single linear pass over `order` for bounded helper-call inlining. -/
def inlineHelpersOrderLoop (deny : CopyDeny) :
    Nat → Src.NatSet → List FunId → Program → Program
  | 0, _, _, p => p
  | fuel + 1, skipFns, order, p =>
      match nextHelperCallInOrder p deny skipFns order with
      | none => p
      | some (fi, blk, pos, rest) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then
            inlineHelpersOrderLoop deny fuel skipFns (fi :: rest) (mergeJumpAt (runLocalAt p1 fi) fi)
          else
            inlineHelpersOrderLoop deny fuel (skipFns.insert fi) rest p

/-- Iterated bounded helper-call inlining in a single `hotFuncOrder` pass; only sites `deny` allows. -/
def inlineHelpersLoopWith (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet) (p : Program) :
    Program :=
  inlineHelpersOrderLoop deny fuel skipFns (hotFuncOrder p.funcs) p

/-- Iterated bounded helper-call inlining, cleaning up with `runLocalAt` + `mergeJumpAt` after each
step; only sites `deny` allows. -/
def inlineHelpersLoop (deny : CopyDeny) (fuel : Nat) (p : Program) : Program :=
  inlineHelpersLoopWith deny fuel .leaf p

/-- Single linear pass over `order` for odd-fixnum loop versioning (at most one loop per function). -/
def versionOddOrderLoop : Nat → Src.NatSet → List FunId → Program → Program
  | _, _, [], p => p
  | 0, _, _ :: _, p => p
  | fuel + 1, doneFns, fi :: rest, p =>
      if doneFns.contains fi then versionOddOrderLoop (fuel + 1) doneFns rest p
      else match p.funcs[fi]? with
      | none => versionOddOrderLoop (fuel + 1) doneFns rest p
      | some F =>
          match findVersionOddLoopSite F with
          | none => versionOddOrderLoop (fuel + 1) doneFns rest p
          | some (h, idxs, outers) =>
              let (p1, ch) := acceptFuncStep p fi (versionOddLoopSite p fi h idxs outers)
              if ch then
                versionOddOrderLoop fuel (doneFns.insert fi) rest (mergeJumpAt (runLocalAt p1 fi) fi)
              else
                versionOddOrderLoop fuel (doneFns.insert fi) rest p

/-- Iterated odd-fixnum loop versioning (at most one loop per function) in a single `hotFuncOrder` pass. -/
def versionOddLoop (fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  versionOddOrderLoop fuel doneFns (hotFuncOrder p.funcs) p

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

/-- Scan `order` forward for the next unskipped function with a diamond if-conversion site. -/
def nextIfConvInOrder (p : Program) (skipFns : Src.NatSet) :
    List FunId → Option (FunId × Label × List FunId)
  | [] => none
  | fi :: rest =>
      if skipFns.contains fi then nextIfConvInOrder p skipFns rest
      else match p.funcs[fi]? with
      | none => nextIfConvInOrder p skipFns rest
      | some F =>
          match findIfConvDiamondSite F with
          | some b => some (fi, b, rest)
          | none => nextIfConvInOrder p skipFns rest

/-- Single linear pass over `order` for branchless diamond if-conversion (retries `fi` while
converting a diamond exposes another ready diamond in `fi`, advances to `rest` otherwise). -/
def ifConvOrderLoop : Nat → Src.NatSet → List FunId → Program → Program
  | 0, _, _, p => p
  | fuel + 1, skipFns, order, p =>
      match nextIfConvInOrder p skipFns order with
      | none => p
      | some (fi, b, rest) =>
          let (p1, ch) := ifConvDiamondStep p fi b
          if ch then ifConvOrderLoop fuel skipFns (fi :: rest) p1
          else ifConvOrderLoop fuel (skipFns.insert fi) rest p

/-- Iterated branchless diamond if-conversion in a single `hotFuncOrder` pass. -/
def ifConvLoop (fuel : Nat) (skipFns : Src.NatSet) (p : Program) : Program :=
  ifConvOrderLoop fuel skipFns (hotFuncOrder p.funcs) p

/-- Scan `order` forward for the next unskipped function with a self-call inline site. -/
def nextSelfCallInOrder (p : Program) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) :
    List FunId → Option (FunId × Label × Nat × List FunId)
  | [] => none
  | fi :: rest =>
      if skipFns.contains fi then nextSelfCallInOrder p counts skipFns rest
      else match findSelfCallSite p fi selfInlineMaxBlocks (counts.getD fi 0) with
      | some (blk, pos) => some (fi, blk, pos, rest)
      | none => nextSelfCallInOrder p counts skipFns rest

/-- Single linear pass over `order` for bounded self-recursive inlining/peeling. -/
def inlineSelfOrderLoop :
    Nat → Src.NatMap Nat → Src.NatSet → List FunId → Program → Program
  | 0, _, _, _, p => p
  | fuel + 1, counts, skipFns, order, p =>
      match nextSelfCallInOrder p counts skipFns order with
      | none => p
      | some (fi, blk, pos, rest) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then
            let counts' := counts.insert fi (counts.getD fi 0 + 1)
            inlineSelfOrderLoop fuel counts' skipFns (fi :: rest)
              (slowExitStep (mergeJumpAt (runLocalAt p1 fi) fi) fi)
          else
            inlineSelfOrderLoop fuel counts (skipFns.insert fi) rest p

/-- Iterated bounded self-recursive inlining/peeling in a single `hotFuncOrder` pass. -/
def inlineSelfLoopWith (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (p : Program) :
    Program :=
  inlineSelfOrderLoop fuel counts skipFns (hotFuncOrder p.funcs) p

/-- Iterated bounded self-recursive inlining/peeling with per-function peel budgets and balanced
arm peeling, cleaning up with `runLocalAt` + `mergeJumpAt` + `slowExitStep` after each step so
cold slow returns from inlined versioned copies split out of the caller's hot continuation. -/
def inlineSelfLoop (fuel : Nat) (counts : Src.NatMap Nat) (p : Program) : Program :=
  inlineSelfLoopWith fuel counts .leaf p

/-- Single linear pass over `order` for bounded hot-loop unrolling (`1 ≤ U ≤ 4`). -/
def unrollOrderLoop : Nat → Src.NatSet → List FunId → Program → Program
  | _, _, [], p => p
  | 0, _, _ :: _, p => p
  | fuel + 1, doneFns, fi :: rest, p =>
      if doneFns.contains fi then unrollOrderLoop (fuel + 1) doneFns rest p
      else match p.funcs[fi]? with
      | none => unrollOrderLoop (fuel + 1) doneFns rest p
      | some F =>
          match findUnrollLoopSite F with
          | none => unrollOrderLoop (fuel + 1) doneFns rest p
          | some (h, U) =>
              if 1 ≤ U && U ≤ 4 then
                let (p1, ch) := acceptFuncStep p fi (unrollLoopSite p fi h U)
                if ch then
                  unrollOrderLoop fuel (doneFns.insert fi) rest (mergeJumpAt (runLocalAt p1 fi) fi)
                else
                  unrollOrderLoop fuel (doneFns.insert fi) rest p
              else
                unrollOrderLoop fuel (doneFns.insert fi) rest p

/-- Iterated bounded hot-loop unrolling (`1 ≤ U ≤ 4`, at most one loop per function) in a single
`hotFuncOrder` pass. -/
def unrollLoop (fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  unrollOrderLoop fuel doneFns (hotFuncOrder p.funcs) p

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

/-- Parallel 4× straight-line array-loop strip-mining (`stripMine4Program`). -/
def runStripMine4Par (workers : Nat) (p : Program) : Program :=
  stripMine4ProgramPar workers (funcWeight p) p

theorem runStripMine4Par_eq (workers : Nat) (p : Program) :
    runStripMine4Par workers p = stripMine4Program p :=
  stripMine4Program_par_eq workers (funcWeight p) p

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
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, runLocalAt p fi = { p with funcs := p.funcs.set! fi G } ∧
         runLocalAt q fi = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold runLocalAt runLocalAtWithSums
  rw [hp, hq, localSums_eq_of_sumEnvEqAt hsum]
  dsimp only
  split
  · refine ⟨p.funcs[fi], ?_, ?_⟩
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff p hp]; exact beq_self_eq_true _)).symm
    · exact (beq_iff_eq.mp (by rw [prog_set!_eq_self_iff q hq]; exact beq_self_eq_true _)).symm
  · cases hopt : optimizeFuncWithPlan p.funcs[fi] (localSums q) with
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
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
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
    have hsum1 := sumEnvEqAt_set!_both hsum G1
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

private theorem onlyChangedAt_mergeJumpFuncLoop :
    ∀ (fuel : Nat) (p : Program) (fi : FunId), OnlyChangedAt p (mergeJumpFuncLoop fuel p fi) fi
  | 0, p, fi => onlyChangedAt_refl p fi
  | fuel + 1, p, fi => by
      unfold mergeJumpFuncLoop
      cases p.funcs[fi]? with
      | none => exact onlyChangedAt_refl p fi
      | some F =>
          dsimp only
          cases findMergeJumpSiteDriver F with
          | none => exact onlyChangedAt_refl p fi
          | some ab =>
              unfold mergeJumpSite
              cases p.funcs[fi]? with
              | none => exact onlyChangedAt_refl p fi
              | some F' =>
                  dsimp only
                  cases mergeJumpMode F' ab.1 ab.2 with
                  | none => exact onlyChangedAt_refl p fi
                  | some clearB =>
                      exact onlyChangedAt_trans (onlyChangedAt_set! p fi _)
                        (onlyChangedAt_mergeJumpFuncLoop fuel _ fi)

private theorem onlyChangedAt_splitCriticalEdgesAt (p : Program) (fi : FunId) :
    OnlyChangedAt p (splitCriticalEdgesAt p fi) fi := by
  unfold splitCriticalEdgesAt
  cases p.funcs[fi]? with
  | none => exact onlyChangedAt_refl p fi
  | some F => exact onlyChangedAt_set! p fi _

private theorem onlyChangedAt_runLocalAtWithSums (p : Program) (fi : FunId)
    (sums : Array (Option CallSummary)) :
    OnlyChangedAt p (runLocalAtWithSums p fi sums) fi := by
  unfold runLocalAtWithSums
  cases p.funcs[fi]? with
  | none => exact onlyChangedAt_refl p fi
  | some F =>
      dsimp only
      split
      · exact onlyChangedAt_refl p fi
      · cases optimizeFuncWithPlan F sums with
        | mk G opl =>
            cases opl with
            | none => exact onlyChangedAt_refl p fi
            | some _ =>
                dsimp only
                split
                · exact onlyChangedAt_set! p fi G
                · exact onlyChangedAt_refl p fi

private theorem onlyChangedAt_runLocalAt (p : Program) (fi : FunId) :
    OnlyChangedAt p (runLocalAt p fi) fi :=
  onlyChangedAt_runLocalAtWithSums p fi (localSums p)

private theorem runLocalAtWithSums_localSums (p : Program) (fi : FunId) :
    runLocalAtWithSums p fi (localSums p) = runLocalAt p fi := rfl

private theorem onlyChangedAt_runPruneAt (p : Program) (fi : FunId) :
    OnlyChangedAt p (runPruneAt p fi) fi := by
  unfold runPruneAt
  cases p.funcs[fi]? with
  | none => exact onlyChangedAt_refl p fi
  | some F =>
      dsimp only
      split
      · exact onlyChangedAt_refl p fi
      · split
        · exact onlyChangedAt_refl p fi
        · split
          · exact onlyChangedAt_set! p fi _
          · exact onlyChangedAt_refl p fi

private theorem onlyChangedAt_runCompactAt (p : Program) (fi : FunId) :
    OnlyChangedAt p (runCompactAt p fi) fi := by
  unfold runCompactAt
  cases p.funcs[fi]? with
  | none => exact onlyChangedAt_refl p fi
  | some F =>
      dsimp only
      split
      · exact onlyChangedAt_refl p fi
      · split
        · exact onlyChangedAt_refl p fi
        · split
          · exact onlyChangedAt_set! p fi _
          · exact onlyChangedAt_refl p fi

private theorem onlyChangedAt_mergeJumpOnlyAt (p : Program) (fi : FunId) :
    OnlyChangedAt p (mergeJumpOnlyAt p fi) fi := by
  unfold mergeJumpOnlyAt
  dsimp only
  split
  · exact onlyChangedAt_refl p fi
  · have h0 := onlyChangedAt_mergeJumpFuncLoop mergeJumpFuel p fi
    have h1 : OnlyChangedAt p (if checkFuncWf (mergeJumpFuncLoop mergeJumpFuel p fi) fi then
        mergeJumpFuncLoop mergeJumpFuel p fi else splitCriticalEdgesAt (mergeJumpFuncLoop mergeJumpFuel p fi) fi) fi := by
      split
      · exact h0
      · exact onlyChangedAt_trans h0 (onlyChangedAt_splitCriticalEdgesAt _ fi)
    generalize (if checkFuncWf (mergeJumpFuncLoop mergeJumpFuel p fi) fi = true then
        mergeJumpFuncLoop mergeJumpFuel p fi else splitCriticalEdgesAt (mergeJumpFuncLoop mergeJumpFuel p fi) fi) = q1 at h1 ⊢
    have h2 := onlyChangedAt_trans h1 (onlyChangedAt_runPruneAt q1 fi)
    split
    · exact h2
    · exact onlyChangedAt_refl p fi

private theorem onlyChangedAt_mergeJumpAt (p : Program) (fi : FunId) :
    OnlyChangedAt p (mergeJumpAt p fi) fi := by
  unfold mergeJumpAt
  dsimp only
  split
  · exact onlyChangedAt_refl p fi
  · have h0 := onlyChangedAt_mergeJumpFuncLoop mergeJumpFuel p fi
    have h1 : OnlyChangedAt p (if checkFuncWf (mergeJumpFuncLoop mergeJumpFuel p fi) fi then
        mergeJumpFuncLoop mergeJumpFuel p fi else splitCriticalEdgesAt (mergeJumpFuncLoop mergeJumpFuel p fi) fi) fi := by
      split
      · exact h0
      · exact onlyChangedAt_trans h0 (onlyChangedAt_splitCriticalEdgesAt _ fi)
    generalize (if checkFuncWf (mergeJumpFuncLoop mergeJumpFuel p fi) fi = true then
        mergeJumpFuncLoop mergeJumpFuel p fi else splitCriticalEdgesAt (mergeJumpFuncLoop mergeJumpFuel p fi) fi) = q1 at h1 ⊢
    have h2 := onlyChangedAt_trans h1 (onlyChangedAt_runLocalAt q1 fi)
    have h3 := onlyChangedAt_trans h2 (onlyChangedAt_mergeJumpOnlyAt _ fi)
    split
    · exact h3
    · exact onlyChangedAt_refl p fi

private theorem onlyChangedAt_slowExitAt {p q : Program} {fi : FunId}
    (h : slowExitAt p fi = some q) : OnlyChangedAt p q fi := by
  unfold slowExitAt at h
  cases hp : p.funcs[fi]? with
  | none => rw [hp] at h; cases h
  | some F =>
      rw [hp] at h; dsimp only at h
      split at h
      · cases h
      · cases hs : slowExitFunc F with
        | none => rw [hs] at h; cases h
        | some G =>
            rw [hs] at h; dsimp only at h
            split at h
            · cases h
            · split at h
              · cases h; exact onlyChangedAt_set! p fi G
              · cases h

private theorem onlyChangedAt_sinkLoadSite {p q : Program} {fi : FunId}
    {b pos : Nat} {x : VReg} {w : Width} {ext : Ext} {addr : Addr}
    {t1 : Label} {inSub1 : Array Bool} {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    (h : sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 = some q) :
    OnlyChangedAt p q fi := by
  unfold sinkLoadSite at h
  cases hp : p.funcs[fi]? with
  | none => rw [hp] at h; cases h
  | some F =>
      rw [hp] at h; dsimp only at h
      split at h
      · cases h; exact onlyChangedAt_set! p fi _
      · cases h

private theorem onlyChangedAt_sinkLoadFuncLoop :
    ∀ (fuel : Nat) (p : Program) (fi : FunId), OnlyChangedAt p (sinkLoadFuncLoop fuel p fi) fi
  | 0, p, fi => onlyChangedAt_refl p fi
  | fuel + 1, p, fi => by
      unfold sinkLoadFuncLoop
      cases p.funcs[fi]? with
      | none => exact onlyChangedAt_refl p fi
      | some F =>
          dsimp only
          cases findSinkLoadSite F with
          | none => exact onlyChangedAt_refl p fi
          | some site =>
              dsimp only
              cases h : sinkLoadSite p fi site.1 site.2.1 site.2.2.1 site.2.2.2.1 site.2.2.2.2.1
                  site.2.2.2.2.2.1 site.2.2.2.2.2.2.1 site.2.2.2.2.2.2.2.1 site.2.2.2.2.2.2.2.2.1
                  site.2.2.2.2.2.2.2.2.2 with
              | none => exact onlyChangedAt_refl p fi
              | some p1 =>
                  exact onlyChangedAt_trans (onlyChangedAt_sinkLoadSite h)
                    (onlyChangedAt_sinkLoadFuncLoop fuel p1 fi)

private theorem onlyChangedAt_acceptFuncStep {p : Program} {fi : FunId} {q? : Option Program}
    (hq : ∀ q, q? = some q → OnlyChangedAt p q fi) :
    OnlyChangedAt p (acceptFuncStep p fi q?).1 fi := by
  unfold acceptFuncStep
  cases h : q? with
  | none => exact onlyChangedAt_refl p fi
  | some q =>
      dsimp only
      split
      · exact hq q h
      · exact onlyChangedAt_refl p fi

private theorem onlyChangedAt_versionOddFuncSite {p q : Program} {fi : FunId} {ps : List VReg}
    (h : versionOddFuncSite p fi ps = some q) : OnlyChangedAt p q fi := by
  unfold versionOddFuncSite at h
  cases hp : p.funcs[fi]? with
  | none => rw [hp] at h; cases h
  | some F =>
      rw [hp] at h; dsimp only at h
      split at h
      · cases h; exact onlyChangedAt_set! p fi _
      · cases h

private theorem onlyChangedAt_inlineTailSite {p q : Program} {fi : FunId} {blk : Label}
    (h : inlineTailSite p fi blk = some q) : OnlyChangedAt p q fi := by
  unfold inlineTailSite at h
  cases hp : p.funcs[fi]? with
  | none => rw [hp] at h; cases h
  | some caller =>
      rw [hp] at h; dsimp only at h
      cases hb : caller.blocks[blk]? with
      | none => rw [hb] at h; cases h
      | some b =>
          rw [hb] at h; dsimp only at h
          cases ht : b.term with
          | tail gi as =>
              rw [ht] at h; dsimp only at h
              cases hg : p.funcs[gi]? with
              | none => rw [hg] at h; cases h
              | some callee =>
                  rw [hg] at h; dsimp only at h
                  split at h
                  · cases h; exact onlyChangedAt_set! p fi _
                  · cases h
          | _ => rw [ht] at h; cases h

private theorem onlyChangedAt_inlineCallSite {p q : Program} {fi : FunId} {blk pos : Nat}
    (h : inlineCallSite p fi blk pos = some q) : OnlyChangedAt p q fi := by
  unfold inlineCallSite at h
  cases hp : p.funcs[fi]? with
  | none => rw [hp] at h; cases h
  | some caller =>
      rw [hp] at h; dsimp only at h
      cases hb : caller.blocks[blk]? with
      | none => rw [hb] at h; cases h
      | some b =>
          rw [hb] at h; dsimp only at h
          cases hs : b.body[pos]? with
          | some st =>
              rw [hs] at h
              cases st with
              | call rs gi as =>
                  dsimp only at h
                  cases hg : p.funcs[gi]? with
                  | none => rw [hg] at h; cases h
                  | some callee =>
                      rw [hg] at h; dsimp only at h
                      split at h
                      · cases h; exact onlyChangedAt_set! p fi _
                      · cases h
              | _ => cases h
          | none => rw [hs] at h; cases h

private theorem onlyChangedAt_versionOddLoopSite {p q : Program} {fi : FunId} {hLbl : Label}
    {idxs : List Nat} {outers : List VReg}
    (h : versionOddLoopSite p fi hLbl idxs outers = some q) : OnlyChangedAt p q fi := by
  unfold versionOddLoopSite at h
  cases hp : p.funcs[fi]? with
  | none => rw [hp] at h; cases h
  | some F =>
      rw [hp] at h; dsimp only at h
      cases hc : classifyLoopExits F hLbl with
      | none => rw [hc] at h; cases h
      | some cls =>
          rw [hc] at h; dsimp only at h
          split at h
          · cases h; exact onlyChangedAt_set! p fi _
          · cases h

private theorem onlyChangedAt_unrollLoopSite {p q : Program} {fi : FunId} {hLbl : Label} {U : Nat}
    (h : unrollLoopSite p fi hLbl U = some q) : OnlyChangedAt p q fi := by
  unfold unrollLoopSite at h
  split at h
  · cases h
  · cases hp : p.funcs[fi]? with
    | none => rw [hp] at h; cases h
    | some F =>
        rw [hp] at h; dsimp only at h
        cases hc : classifyLoopExits F hLbl with
        | none => rw [hc] at h; cases h
        | some cls =>
            rw [hc] at h; dsimp only at h
            split at h
            · cases h; exact onlyChangedAt_set! p fi _
            · cases h

private theorem onlyChangedAt_ifConvDiamondSite {p q : Program} {fi : FunId} {b : Label}
    (h : ifConvDiamondSite p fi b = some q) : OnlyChangedAt p q fi := by
  unfold ifConvDiamondSite ifConvDiamondSiteWith at h
  cases hp : p.funcs[fi]? with
  | none => rw [hp] at h; cases h
  | some F =>
      rw [hp] at h; dsimp only at h
      cases hb : F.blocks[b]? with
      | none => rw [hb] at h; cases h
      | some blk =>
          rw [hb] at h; dsimp only at h
          cases ht : blk.term with
          | br _ _ _ _ eT eF =>
              rw [ht] at h; dsimp only at h
              cases hT : extractDiamondArm F b b 5 eT.target with
              | none => rw [hT] at h; cases h
              | some armT =>
                  cases hF : extractDiamondArm F b b 5 eF.target with
                  | none => rw [hT, hF] at h; cases h
                  | some armF =>
                      rw [hT, hF] at h; dsimp only at h
                      split at h
                      · cases h; exact onlyChangedAt_set! p fi _
                      · cases h
          | _ => rw [ht] at h; cases h

private theorem onlyChangedAt_ifConvFuncLoop :
    ∀ (fuel : Nat) (p : Program) (fi : FunId), OnlyChangedAt p (ifConvFuncLoop fuel p fi) fi
  | 0, p, fi => onlyChangedAt_refl p fi
  | fuel + 1, p, fi => by
      unfold ifConvFuncLoop
      cases p.funcs[fi]? with
      | none => exact onlyChangedAt_refl p fi
      | some F =>
          dsimp only
          cases findIfConvDiamondSite F with
          | none => exact onlyChangedAt_refl p fi
          | some b =>
              dsimp only
              cases h : ifConvDiamondSite p fi b with
              | none => exact onlyChangedAt_refl p fi
              | some p1 =>
                  exact onlyChangedAt_trans (onlyChangedAt_ifConvDiamondSite h)
                    (onlyChangedAt_ifConvFuncLoop fuel p1 fi)

/-! ### Cached-`sums` linear pass drivers (provably equal to their specs) -/

/-- `mergeJumpAt` reusing cached `sums = localSums p` (O(1) `refreshSums` whenever `fi`
is not an odd-entry dispatch candidate). -/
def mergeJumpAtWithSums (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) :
    Program × Array (Option CallSummary) :=
  let q0 := mergeJumpFuncLoop mergeJumpFuel p fi
  if q0 == p then (p, sums)
  else
    let q1 := if checkFuncWf q0 fi then q0 else splitCriticalEdgesAt q0 fi
    let sums1 := refreshSums p q1 sums fi
    let q2 := runLocalAtWithSums q1 fi sums1
    let q3 := mergeJumpOnlyAt q2 fi
    if checkFuncWf q3 fi then (q3, refreshSums p q3 sums fi) else (p, sums)

private theorem mergeJumpAtWithSums_eq (p : Program) (fi : FunId) :
    mergeJumpAtWithSums p (localSums p) fi = (mergeJumpAt p fi, localSums (mergeJumpAt p fi)) := by
  unfold mergeJumpAtWithSums mergeJumpAt
  dsimp only
  split
  · rfl
  · have h0 := onlyChangedAt_mergeJumpFuncLoop mergeJumpFuel p fi
    have h1 : OnlyChangedAt p (if checkFuncWf (mergeJumpFuncLoop mergeJumpFuel p fi) fi then
        mergeJumpFuncLoop mergeJumpFuel p fi else splitCriticalEdgesAt (mergeJumpFuncLoop mergeJumpFuel p fi) fi) fi := by
      split
      · exact h0
      · exact onlyChangedAt_trans h0 (onlyChangedAt_splitCriticalEdgesAt _ fi)
    generalize (if checkFuncWf (mergeJumpFuncLoop mergeJumpFuel p fi) fi = true then
        mergeJumpFuncLoop mergeJumpFuel p fi else splitCriticalEdgesAt (mergeJumpFuncLoop mergeJumpFuel p fi) fi) = q1 at h1 ⊢
    rw [refreshSums_eq h1, runLocalAtWithSums_localSums]
    have h2 := onlyChangedAt_trans h1 (onlyChangedAt_runLocalAt q1 fi)
    have h3 := onlyChangedAt_trans h2 (onlyChangedAt_mergeJumpOnlyAt _ fi)
    have hs3 := refreshSums_eq h3
    split
    · exact Prod.ext rfl hs3
    · rfl

/-- `slowExitStep` reusing cached `sums = localSums p`. -/
def slowExitStepWithSums (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) :
    Program × Array (Option CallSummary) :=
  match slowExitAt p fi with
  | none => (p, sums)
  | some q =>
      let sums1 := refreshSums p q sums fi
      let q1 := runLocalAtWithSums q fi sums1
      if q1 == q then (p, sums)
      else
        let sums2 := refreshSums q q1 sums1 fi
        let (r, sums3) := mergeJumpAtWithSums q1 sums2 fi
        if hotCostAt r fi < hotCostAt p fi then (r, sums3) else (p, sums)

private theorem slowExitStepWithSums_eq (p : Program) (fi : FunId) :
    slowExitStepWithSums p (localSums p) fi = (slowExitStep p fi, localSums (slowExitStep p fi)) := by
  unfold slowExitStepWithSums slowExitStep
  cases h : slowExitAt p fi with
  | none => rfl
  | some q =>
      dsimp only
      have hs1 := refreshSums_eq (onlyChangedAt_slowExitAt h)
      rw [hs1]
      change (if runLocalAt q fi == q then (p, localSums p)
        else let sums2 := refreshSums q (runLocalAt q fi) (localSums q) fi
             let (r, sums3) := mergeJumpAtWithSums (runLocalAt q fi) sums2 fi
             if hotCostAt r fi < hotCostAt p fi then (r, sums3) else (p, localSums p)) = _
      split
      · rfl
      · have hs2 := refreshSums_eq (onlyChangedAt_runLocalAt q fi)
        dsimp only
        rw [hs2, mergeJumpAtWithSums_eq]
        dsimp only
        split <;> rfl

/-- `slowExitPass` threading cached `sums` across all functions in `O(F)` total. -/
def slowExitPassWithSums : List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | [], p, sums => (p, sums)
  | fi :: fis, p, sums =>
      let (p', sums') := slowExitStepWithSums p sums fi
      slowExitPassWithSums fis p' sums'

private theorem slowExitPassWithSums_eq :
    ∀ (fis : List FunId) (p : Program),
      slowExitPassWithSums fis p (localSums p) =
        (slowExitPass fis p, localSums (slowExitPass fis p))
  | [], _ => rfl
  | fi :: fis, p => by
      simp only [slowExitPassWithSums, slowExitPass, List.foldl_cons, slowExitStepWithSums_eq]
      exact slowExitPassWithSums_eq fis (slowExitStep p fi)

/-- `tailLoopAt` reusing cached `sums = localSums p`. -/
def tailLoopAtWithSums (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) :
    Program × Array (Option CallSummary) :=
  match p.funcs[fi]? with
  | none => (p, sums)
  | some F =>
      if isTrivialStub F || 2 * F.blocks.size > maxLocalOptBlocks then (p, sums)
      else match tailLoopFunc F fi with
        | none => (p, sums)
        | some G =>
            let cand : Program := { p with funcs := p.funcs.set! fi G }
            if checkFuncWf cand fi && checkFuncWithPlan F G (inferFuncPlan F G) #[] (some fi) then
              let sums1 := refreshSums p cand sums fi
              let q1 := runLocalAtWithSums cand fi sums1
              let sums2 := refreshSums cand q1 sums1 fi
              mergeJumpAtWithSums q1 sums2 fi
            else (p, sums)

private theorem tailLoopAtWithSums_eq (p : Program) (fi : FunId) :
    tailLoopAtWithSums p (localSums p) fi = (tailLoopAt p fi, localSums (tailLoopAt p fi)) := by
  unfold tailLoopAtWithSums tailLoopAt
  cases p.funcs[fi]? with
  | none => rfl
  | some F =>
      dsimp only
      split
      · rfl
      · cases tailLoopFunc F fi with
        | none => rfl
        | some G =>
            dsimp only
            split
            · have hs1 := refreshSums_eq (onlyChangedAt_set! p fi G)
              rw [hs1, runLocalAtWithSums_localSums]
              have hs2 := refreshSums_eq (onlyChangedAt_runLocalAt { p with funcs := p.funcs.set! fi G } fi)
              rw [hs2, mergeJumpAtWithSums_eq]
            · rfl

/-- `tailLoopPass` threading cached `sums` across all functions in `O(F)` total. -/
def tailLoopPassWithSums : List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | [], p, sums => (p, sums)
  | fi :: fis, p, sums =>
      let (p', sums') := tailLoopAtWithSums p sums fi
      tailLoopPassWithSums fis p' sums'

private theorem tailLoopPassWithSums_eq :
    ∀ (fis : List FunId) (p : Program),
      tailLoopPassWithSums fis p (localSums p) =
        (tailLoopPass fis p, localSums (tailLoopPass fis p))
  | [], _ => rfl
  | fi :: fis, p => by
      simp only [tailLoopPassWithSums, tailLoopPass, List.foldl_cons, tailLoopAtWithSums_eq]
      exact tailLoopPassWithSums_eq fis (tailLoopAt p fi)

/-- `sinkLoadAt` reusing cached `sums = localSums p`. -/
def sinkLoadAtWithSums (p : Program) (sums : Array (Option CallSummary)) (fi : FunId) :
    Program × Array (Option CallSummary) :=
  let q0 := sinkLoadFuncLoop sinkLoadFuel p fi
  if q0 == p then (p, sums)
  else
    let sums0 := refreshSums p q0 sums fi
    let q1 := runLocalAtWithSums q0 fi sums0
    let q2 := mergeJumpOnlyAt q1 fi
    if checkFuncWf q2 fi then (q2, refreshSums p q2 sums fi) else (p, sums)

private theorem sinkLoadAtWithSums_eq (p : Program) (fi : FunId) :
    sinkLoadAtWithSums p (localSums p) fi = (sinkLoadAt p fi, localSums (sinkLoadAt p fi)) := by
  unfold sinkLoadAtWithSums sinkLoadAt
  dsimp only
  have h0 := onlyChangedAt_sinkLoadFuncLoop sinkLoadFuel p fi
  generalize sinkLoadFuncLoop sinkLoadFuel p fi = q0 at h0 ⊢
  split
  · rfl
  · rw [refreshSums_eq h0, runLocalAtWithSums_localSums]
    have h1 := onlyChangedAt_trans h0 (onlyChangedAt_runLocalAt q0 fi)
    have h2 := onlyChangedAt_trans h1 (onlyChangedAt_mergeJumpOnlyAt _ fi)
    generalize mergeJumpOnlyAt (runLocalAt q0 fi) fi = q2 at h2 ⊢
    by_cases hc : checkFuncWf q2 fi = true
    · simp only [hc, ↓reduceIte]
      exact Prod.ext rfl (refreshSums_eq h2)
    · simp only [hc]
      rfl

/-- Single-pass `sinkLoadOrderLoop` threading cached `sums`. -/
def sinkLoadOrderLoopWithSums :
    Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | _, _, [], p, sums => (p, sums)
  | 0, _, _ :: _, p, sums => (p, sums)
  | fuel + 1, doneFns, fi :: rest, p, sums =>
      if doneFns.contains fi then sinkLoadOrderLoopWithSums (fuel + 1) doneFns rest p sums
      else match p.funcs[fi]? with
      | none => sinkLoadOrderLoopWithSums (fuel + 1) doneFns rest p sums
      | some F =>
          if F.blocks.size ≤ 3000 && (findSinkLoadSite F).isSome then
            let (p', sums') := sinkLoadAtWithSums p sums fi
            sinkLoadOrderLoopWithSums fuel (doneFns.insert fi) rest p' sums'
          else sinkLoadOrderLoopWithSums (fuel + 1) doneFns rest p sums

private theorem sinkLoadOrderLoopWithSums_eq :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
      sinkLoadOrderLoopWithSums fuel doneFns order p (localSums p) =
        (sinkLoadOrderLoop fuel doneFns order p, localSums (sinkLoadOrderLoop fuel doneFns order p))
  | _, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold sinkLoadOrderLoopWithSums sinkLoadOrderLoop
      split
      · exact sinkLoadOrderLoopWithSums_eq (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact sinkLoadOrderLoopWithSums_eq (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            split
            · rw [sinkLoadAtWithSums_eq]
              exact sinkLoadOrderLoopWithSums_eq fuel (doneFns.insert fi) rest (sinkLoadAt p fi)
            · exact sinkLoadOrderLoopWithSums_eq (fuel + 1) doneFns rest p

/-- Cleanup helper `mergeJumpAt (runLocalAt p1 fi) fi` reusing cached `sums = localSums p`
after a single-function change `p → p1` at `fi`. -/
private def cleanupAtWithSums (p p1 : Program) (sums : Array (Option CallSummary)) (fi : FunId) :
    Program × Array (Option CallSummary) :=
  let sums1 := refreshSums p p1 sums fi
  let p2 := runLocalAtWithSums p1 fi sums1
  let sums2 := refreshSums p1 p2 sums1 fi
  mergeJumpAtWithSums p2 sums2 fi

private theorem cleanupAtWithSums_eq {p p1 : Program} {fi : FunId}
    (h : OnlyChangedAt p p1 fi) :
    cleanupAtWithSums p p1 (localSums p) fi =
      (mergeJumpAt (runLocalAt p1 fi) fi, localSums (mergeJumpAt (runLocalAt p1 fi) fi)) := by
  unfold cleanupAtWithSums
  dsimp only
  rw [refreshSums_eq h, runLocalAtWithSums_localSums]
  have h2 := refreshSums_eq (onlyChangedAt_runLocalAt p1 fi)
  rw [h2, mergeJumpAtWithSums_eq]

/-- Single-pass `versionOddFuncOrderLoop` threading cached `sums`. -/
def versionOddFuncOrderLoopWithSums :
    Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | _, _, [], p, sums => (p, sums)
  | 0, _, _ :: _, p, sums => (p, sums)
  | fuel + 1, doneFns, fi :: rest, p, sums =>
      if doneFns.contains fi then versionOddFuncOrderLoopWithSums (fuel + 1) doneFns rest p sums
      else match p.funcs[fi]? with
      | none => versionOddFuncOrderLoopWithSums (fuel + 1) doneFns rest p sums
      | some F =>
          match findVersionOddFuncSiteIn p fi F with
          | none => versionOddFuncOrderLoopWithSums (fuel + 1) doneFns rest p sums
          | some oddParams =>
              if versionOddFuncSimplifies p.funcs fi oddParams then
                let (p1, ch) := acceptFuncStep p fi (versionOddFuncSite p fi oddParams)
                if ch then
                  let (p2, sums2) := cleanupAtWithSums p p1 sums fi
                  versionOddFuncOrderLoopWithSums fuel (doneFns.insert fi) rest p2 sums2
                else
                  versionOddFuncOrderLoopWithSums fuel (doneFns.insert fi) rest p sums
              else versionOddFuncOrderLoopWithSums (fuel + 1) doneFns rest p sums

private theorem versionOddFuncOrderLoopWithSums_eq :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
      versionOddFuncOrderLoopWithSums fuel doneFns order p (localSums p) =
        (versionOddFuncOrderLoop fuel doneFns order p, localSums (versionOddFuncOrderLoop fuel doneFns order p))
  | _, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold versionOddFuncOrderLoopWithSums versionOddFuncOrderLoop
      split
      · exact versionOddFuncOrderLoopWithSums_eq (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact versionOddFuncOrderLoopWithSums_eq (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases findVersionOddFuncSiteIn p fi F with
            | none => exact versionOddFuncOrderLoopWithSums_eq (fuel + 1) doneFns rest p
            | some oddParams =>
                dsimp only
                split
                · split
                  · rw [cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_versionOddFuncSite h)]
                    dsimp only
                    exact versionOddFuncOrderLoopWithSums_eq fuel (doneFns.insert fi) rest _
                  · exact versionOddFuncOrderLoopWithSums_eq fuel (doneFns.insert fi) rest p
                · exact versionOddFuncOrderLoopWithSums_eq (fuel + 1) doneFns rest p

/-- Single-pass `inlineTailOrderLoop` threading cached `sums`. -/
def inlineTailOrderLoopWithSums (deny : CopyDeny) :
    Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | 0, _, _, p, sums => (p, sums)
  | fuel + 1, skipFns, order, p, sums =>
      match nextTailHelperInOrder p deny skipFns order with
      | none => (p, sums)
      | some (fi, blk, rest) =>
          let (p1, ch) := acceptFuncStep p fi (inlineTailSite p fi blk)
          if ch then
            let (p2, sums2) := cleanupAtWithSums p p1 sums fi
            inlineTailOrderLoopWithSums deny fuel skipFns (fi :: rest) p2 sums2
          else
            inlineTailOrderLoopWithSums deny fuel (skipFns.insert fi) rest p sums

private theorem inlineTailOrderLoopWithSums_eq (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
      inlineTailOrderLoopWithSums deny fuel skipFns order p (localSums p) =
        (inlineTailOrderLoop deny fuel skipFns order p, localSums (inlineTailOrderLoop deny fuel skipFns order p))
  | 0, _, _, _ => rfl
  | fuel + 1, skipFns, order, p => by
      unfold inlineTailOrderLoopWithSums inlineTailOrderLoop
      cases nextTailHelperInOrder p deny skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, blk, rest⟩
          dsimp only
          split
          · rw [cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_inlineTailSite h)]
            dsimp only
            exact inlineTailOrderLoopWithSums_eq deny fuel skipFns (fi :: rest) _
          · exact inlineTailOrderLoopWithSums_eq deny fuel (skipFns.insert fi) rest p

/-- Single-pass `inlineHelpersOrderLoop` threading cached `sums`. -/
def inlineHelpersOrderLoopWithSums (deny : CopyDeny) :
    Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | 0, _, _, p, sums => (p, sums)
  | fuel + 1, skipFns, order, p, sums =>
      match nextHelperCallInOrder p deny skipFns order with
      | none => (p, sums)
      | some (fi, blk, pos, rest) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then
            let (p2, sums2) := cleanupAtWithSums p p1 sums fi
            inlineHelpersOrderLoopWithSums deny fuel skipFns (fi :: rest) p2 sums2
          else
            inlineHelpersOrderLoopWithSums deny fuel (skipFns.insert fi) rest p sums

private theorem inlineHelpersOrderLoopWithSums_eq (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
      inlineHelpersOrderLoopWithSums deny fuel skipFns order p (localSums p) =
        (inlineHelpersOrderLoop deny fuel skipFns order p, localSums (inlineHelpersOrderLoop deny fuel skipFns order p))
  | 0, _, _, _ => rfl
  | fuel + 1, skipFns, order, p => by
      unfold inlineHelpersOrderLoopWithSums inlineHelpersOrderLoop
      cases nextHelperCallInOrder p deny skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          split
          · rw [cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_inlineCallSite h)]
            dsimp only
            exact inlineHelpersOrderLoopWithSums_eq deny fuel skipFns (fi :: rest) _
          · exact inlineHelpersOrderLoopWithSums_eq deny fuel (skipFns.insert fi) rest p

/-- Single-pass `versionOddOrderLoop` threading cached `sums`. -/
def versionOddOrderLoopWithSums :
    Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | _, _, [], p, sums => (p, sums)
  | 0, _, _ :: _, p, sums => (p, sums)
  | fuel + 1, doneFns, fi :: rest, p, sums =>
      if doneFns.contains fi then versionOddOrderLoopWithSums (fuel + 1) doneFns rest p sums
      else match p.funcs[fi]? with
      | none => versionOddOrderLoopWithSums (fuel + 1) doneFns rest p sums
      | some F =>
          match findVersionOddLoopSite F with
          | none => versionOddOrderLoopWithSums (fuel + 1) doneFns rest p sums
          | some (h, idxs, outers) =>
              let (p1, ch) := acceptFuncStep p fi (versionOddLoopSite p fi h idxs outers)
              if ch then
                let (p2, sums2) := cleanupAtWithSums p p1 sums fi
                versionOddOrderLoopWithSums fuel (doneFns.insert fi) rest p2 sums2
              else
                versionOddOrderLoopWithSums fuel (doneFns.insert fi) rest p sums

private theorem versionOddOrderLoopWithSums_eq :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
      versionOddOrderLoopWithSums fuel doneFns order p (localSums p) =
        (versionOddOrderLoop fuel doneFns order p, localSums (versionOddOrderLoop fuel doneFns order p))
  | _, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold versionOddOrderLoopWithSums versionOddOrderLoop
      split
      · exact versionOddOrderLoopWithSums_eq (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact versionOddOrderLoopWithSums_eq (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases findVersionOddLoopSite F with
            | none => exact versionOddOrderLoopWithSums_eq (fuel + 1) doneFns rest p
            | some site =>
                dsimp only
                split
                · rw [cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_versionOddLoopSite h)]
                  dsimp only
                  exact versionOddOrderLoopWithSums_eq fuel (doneFns.insert fi) rest _
                · exact versionOddOrderLoopWithSums_eq fuel (doneFns.insert fi) rest p

/-- `ifConvDiamondStep` reusing cached `sums = localSums p`. -/
def ifConvDiamondStepWithSums (p : Program) (sums : Array (Option CallSummary)) (fi : FunId)
    (b : Label) : Program × Array (Option CallSummary) × Bool :=
  match ifConvDiamondSite p fi b with
  | none => (p, sums, false)
  | some q0 =>
      let q1 := runPruneAt (ifConvFuncLoop ifConvFuel q0 fi) fi
      let q1m := mergeJumpOnlyAt q1 fi
      let sums1m := refreshSums p q1m sums fi
      let q2 := runCompactAt (mergeJumpOnlyAt (runLocalAtWithSums q1m fi sums1m) fi) fi
      if checkFuncWf q2 fi then (q2, refreshSums p q2 sums fi, true) else (p, sums, false)

private theorem ifConvDiamondStepWithSums_eq (p : Program) (fi : FunId) (b : Label) :
    ifConvDiamondStepWithSums p (localSums p) fi b =
      ((ifConvDiamondStep p fi b).1, localSums (ifConvDiamondStep p fi b).1, (ifConvDiamondStep p fi b).2) := by
  unfold ifConvDiamondStepWithSums ifConvDiamondStep
  cases h : ifConvDiamondSite p fi b with
  | none => rfl
  | some q0 =>
      dsimp only
      have h1 := onlyChangedAt_trans (onlyChangedAt_ifConvDiamondSite h)
        (onlyChangedAt_ifConvFuncLoop ifConvFuel q0 fi)
      have h1p := onlyChangedAt_trans h1 (onlyChangedAt_runPruneAt _ fi)
      have h1m := onlyChangedAt_trans h1p (onlyChangedAt_mergeJumpOnlyAt _ fi)
      generalize mergeJumpOnlyAt (runPruneAt (ifConvFuncLoop ifConvFuel q0 fi) fi) fi = q1m at h1m ⊢
      rw [refreshSums_eq h1m, runLocalAtWithSums_localSums]
      have h2l := onlyChangedAt_trans h1m (onlyChangedAt_runLocalAt q1m fi)
      have h2m := onlyChangedAt_trans h2l (onlyChangedAt_mergeJumpOnlyAt _ fi)
      have h2c := onlyChangedAt_trans h2m (onlyChangedAt_runCompactAt _ fi)
      generalize runCompactAt (mergeJumpOnlyAt (runLocalAt q1m fi) fi) fi = q2 at h2c ⊢
      by_cases hc : checkFuncWf q2 fi = true
      · simp only [hc, ↓reduceIte]
        exact Prod.ext rfl (Prod.ext (refreshSums_eq h2c) rfl)
      · simp only [hc]
        rfl

/-- Single-pass `ifConvOrderLoop` threading cached `sums`. -/
def ifConvOrderLoopWithSums :
    Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | 0, _, _, p, sums => (p, sums)
  | fuel + 1, skipFns, order, p, sums =>
      match nextIfConvInOrder p skipFns order with
      | none => (p, sums)
      | some (fi, b, rest) =>
          let (p1, sums1, ch) := ifConvDiamondStepWithSums p sums fi b
          if ch then ifConvOrderLoopWithSums fuel skipFns (fi :: rest) p1 sums1
          else ifConvOrderLoopWithSums fuel (skipFns.insert fi) rest p sums

private theorem ifConvOrderLoopWithSums_eq :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
      ifConvOrderLoopWithSums fuel skipFns order p (localSums p) =
        (ifConvOrderLoop fuel skipFns order p, localSums (ifConvOrderLoop fuel skipFns order p))
  | 0, _, _, _ => rfl
  | fuel + 1, skipFns, order, p => by
      unfold ifConvOrderLoopWithSums ifConvOrderLoop
      cases nextIfConvInOrder p skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, b, rest⟩
          dsimp only
          rw [ifConvDiamondStepWithSums_eq]
          dsimp only
          split
          · exact ifConvOrderLoopWithSums_eq fuel skipFns (fi :: rest) _
          · exact ifConvOrderLoopWithSums_eq fuel (skipFns.insert fi) rest p

/-- Single-pass `inlineSelfOrderLoop` threading cached `sums`. -/
def inlineSelfOrderLoopWithSums :
    Nat → Src.NatMap Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | 0, _, _, _, p, sums => (p, sums)
  | fuel + 1, counts, skipFns, order, p, sums =>
      match nextSelfCallInOrder p counts skipFns order with
      | none => (p, sums)
      | some (fi, blk, pos, rest) =>
          let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
          if ch then
            let counts' := counts.insert fi (counts.getD fi 0 + 1)
            let (p2, sums2) := cleanupAtWithSums p p1 sums fi
            let (p3, sums3) := slowExitStepWithSums p2 sums2 fi
            inlineSelfOrderLoopWithSums fuel counts' skipFns (fi :: rest) p3 sums3
          else
            inlineSelfOrderLoopWithSums fuel counts (skipFns.insert fi) rest p sums

private theorem inlineSelfOrderLoopWithSums_eq :
    ∀ (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
      inlineSelfOrderLoopWithSums fuel counts skipFns order p (localSums p) =
        (inlineSelfOrderLoop fuel counts skipFns order p, localSums (inlineSelfOrderLoop fuel counts skipFns order p))
  | 0, _, _, _, _ => rfl
  | fuel + 1, counts, skipFns, order, p => by
      unfold inlineSelfOrderLoopWithSums inlineSelfOrderLoop
      cases nextSelfCallInOrder p counts skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          split
          · rw [cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_inlineCallSite h)]
            dsimp only
            rw [slowExitStepWithSums_eq]
            dsimp only
            exact inlineSelfOrderLoopWithSums_eq fuel (counts.insert fi (counts.getD fi 0 + 1)) skipFns (fi :: rest) _
          · exact inlineSelfOrderLoopWithSums_eq fuel counts (skipFns.insert fi) rest p

/-- Single-pass `unrollOrderLoop` threading cached `sums`. -/
def unrollOrderLoopWithSums :
    Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Program × Array (Option CallSummary)
  | _, _, [], p, sums => (p, sums)
  | 0, _, _ :: _, p, sums => (p, sums)
  | fuel + 1, doneFns, fi :: rest, p, sums =>
      if doneFns.contains fi then unrollOrderLoopWithSums (fuel + 1) doneFns rest p sums
      else match p.funcs[fi]? with
      | none => unrollOrderLoopWithSums (fuel + 1) doneFns rest p sums
      | some F =>
          match findUnrollLoopSite F with
          | none => unrollOrderLoopWithSums (fuel + 1) doneFns rest p sums
          | some (h, U) =>
              if 1 ≤ U && U ≤ 4 then
                let (p1, ch) := acceptFuncStep p fi (unrollLoopSite p fi h U)
                if ch then
                  let (p2, sums2) := cleanupAtWithSums p p1 sums fi
                  unrollOrderLoopWithSums fuel (doneFns.insert fi) rest p2 sums2
                else
                  unrollOrderLoopWithSums fuel (doneFns.insert fi) rest p sums
              else
                unrollOrderLoopWithSums fuel (doneFns.insert fi) rest p sums

private theorem unrollOrderLoopWithSums_eq :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
      unrollOrderLoopWithSums fuel doneFns order p (localSums p) =
        (unrollOrderLoop fuel doneFns order p, localSums (unrollOrderLoop fuel doneFns order p))
  | _, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold unrollOrderLoopWithSums unrollOrderLoop
      split
      · exact unrollOrderLoopWithSums_eq (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact unrollOrderLoopWithSums_eq (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases findUnrollLoopSite F with
            | none => exact unrollOrderLoopWithSums_eq (fuel + 1) doneFns rest p
            | some hU =>
                dsimp only
                split
                · split
                  · rw [cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_unrollLoopSite h)]
                    dsimp only
                    exact unrollOrderLoopWithSums_eq fuel (doneFns.insert fi) rest _
                  · exact unrollOrderLoopWithSums_eq fuel (doneFns.insert fi) rest p
                · exact unrollOrderLoopWithSums_eq fuel (doneFns.insert fi) rest p


/-! ## Deterministic Parallel Structural Passes (Instantiating `ParSpec`) -/

private theorem hotCostAt_eq_of_getElem? {p q : Program} {fi : FunId}
    (h : p.funcs[fi]? = q.funcs[fi]?) : hotCostAt p fi = hotCostAt q fi := by
  unfold hotCostAt; rw [h]

private theorem acceptFuncStep_local {p q : Program} {fi : FunId}
    {q1? q2? : Option Program}
    (hif : ProgIfaceEq p q) (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size)
    (hsite : (q1? = none ∧ q2? = none) ∨
      ∃ G, q1? = some { p with funcs := p.funcs.set! fi G } ∧
           q2? = some { q with funcs := q.funcs.set! fi G }) :
    ∃ G ch, acceptFuncStep p fi q1? = ({ p with funcs := p.funcs.set! fi G }, ch) ∧
            acceptFuncStep q fi q2? = ({ q with funcs := q.funcs.set! fi G }, ch) := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold acceptFuncStep
  rcases hsite with ⟨h1, h2⟩ | ⟨G, h1, h2⟩
  · rw [h1, h2]
    exact ⟨p.funcs[fi], false, by rw [prog_set!_self p hp], by rw [prog_set!_self q hq]⟩
  · rw [h1, h2]
    dsimp only
    have hwf := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G) (fi := fi) (by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq])
    rw [hwf]
    split
    · exact ⟨G, true, rfl, rfl⟩
    · exact ⟨p.funcs[fi], false, by rw [prog_set!_self p hp], by rw [prog_set!_self q hq]⟩

private theorem cleanup_local {p q : Program} {fi : FunId} (G0 : Func)
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q) (hltp : fi < p.funcs.size) :
    ∃ G, mergeJumpAt (runLocalAt { p with funcs := p.funcs.set! fi G0 } fi) fi =
           { p with funcs := p.funcs.set! fi G } ∧
         mergeJumpAt (runLocalAt { q with funcs := q.funcs.set! fi G0 } fi) fi =
           { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hif1 := progIfaceEq_set!_both hif fi G0
  have hsum1 := sumEnvEqAt_set!_both hsum G0
  have hfi1 : (p.funcs.set! fi G0)[fi]? = (q.funcs.set! fi G0)[fi]? := by
    simp [Array.set!_eq_setIfInBounds, hltp, hltq]
  obtain ⟨G1, h1p, h1q⟩ := runLocalAt_local hif1 hsum1 hfi1 (by simp [Array.set!_eq_setIfInBounds, hltp])
  rw [h1p, h1q]
  simp only [set!_set!_same]
  have hif2 := progIfaceEq_set!_both hif fi G1
  have hsum2 := sumEnvEqAt_set!_both hsum G1
  have hfi2 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
    simp [Array.set!_eq_setIfInBounds, hltp, hltq]
  obtain ⟨G2, h2p, h2q⟩ := mergeJumpAt_local hif2 hsum2 hfi2 (by simp [Array.set!_eq_setIfInBounds, hltp])
  rw [h2p, h2q]
  simp only [set!_set!_same]
  exact ⟨G2, rfl, rfl⟩

/-! ### 1. Parallel `slowExitPass` (`slowExitPassParWithSums`) -/

private theorem slowExitAt_local {p q : Program} {fi : FunId}
    (hif : ProgIfaceEq p q) (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    (slowExitAt p fi = none ∧ slowExitAt q fi = none) ∨
    ∃ G, slowExitAt p fi = some { p with funcs := p.funcs.set! fi G } ∧
         slowExitAt q fi = some { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold slowExitAt
  rw [hp, hq]
  dsimp only
  split
  · exact .inl ⟨rfl, rfl⟩
  · cases slowExitFunc p.funcs[fi] with
    | none => exact .inl ⟨rfl, rfl⟩
    | some G =>
        dsimp only
        split
        · exact .inl ⟨rfl, rfl⟩
        · have hwf := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G) (fi := fi) (by
            simp [Array.set!_eq_setIfInBounds, hltp, hltq])
          rw [hwf]
          split
          · exact .inr ⟨G, rfl, rfl⟩
          · exact .inl ⟨rfl, rfl⟩

private theorem slowExitStep_local (p q : Program) (fi : FunId)
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, slowExitStep p fi = { p with funcs := p.funcs.set! fi G } ∧
         slowExitStep q fi = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold slowExitStep
  rcases slowExitAt_local hif hfi hltp with ⟨h1, h2⟩ | ⟨G0, h1, h2⟩
  · rw [h1, h2]
    exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
  · rw [h1, h2]
    dsimp only
    have hif0 := progIfaceEq_set!_both hif fi G0
    have hsum0 := sumEnvEqAt_set!_both hsum G0
    have hfi0 : (p.funcs.set! fi G0)[fi]? = (q.funcs.set! fi G0)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    have hget0p : (p.funcs.set! fi G0)[fi]? = some G0 := by
      simp [Array.set!_eq_setIfInBounds, hltp]
    have hget0q : (q.funcs.set! fi G0)[fi]? = some G0 := by
      simp [Array.set!_eq_setIfInBounds, hltq]
    obtain ⟨G1, h1p, h1q⟩ := runLocalAt_local hif0 hsum0 hfi0 (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h1p, h1q]
    dsimp only
    rw [prog_set!_eq_self_iff { p with funcs := p.funcs.set! fi G0 } hget0p,
        prog_set!_eq_self_iff { q with funcs := q.funcs.set! fi G0 } hget0q]
    split
    · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
    · simp only [set!_set!_same]
      have hif1 := progIfaceEq_set!_both hif fi G1
      have hsum1 := sumEnvEqAt_set!_both hsum G1
      have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
        simp [Array.set!_eq_setIfInBounds, hltp, hltq]
      obtain ⟨G2, h2p, h2q⟩ := mergeJumpAt_local hif1 hsum1 hfi1 (by simp [Array.set!_eq_setIfInBounds, hltp])
      rw [h2p, h2q]
      simp only [set!_set!_same]
      have hcp : hotCostAt { p with funcs := p.funcs.set! fi G2 } fi =
          hotCostAt { q with funcs := q.funcs.set! fi G2 } fi :=
        hotCostAt_eq_of_getElem? (by simp [Array.set!_eq_setIfInBounds, hltp, hltq])
      have hcb : hotCostAt p fi = hotCostAt q fi := hotCostAt_eq_of_getElem? hfi
      rw [hcp, hcb]
      split
      · exact ⟨G2, rfl, rfl⟩
      · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩

/-- Deterministic `workers`-way parallel `slowExitPass` (precomputing `slowExitStepWithSums`
across LPT-balanced tasks and replaying in exact `fis` order). -/
def slowExitPassParWithSums (workers : Nat) (fis : List FunId) (p : Program)
    (sums : Array (Option CallSummary)) : Program × Array (Option CallSummary) :=
  parAllPassWithSums workers (funcWeight p) slowExitStepWithSums fis p sums

theorem slowExitPassParWithSums_eq (workers : Nat) (fis : List FunId) (p : Program) :
    slowExitPassParWithSums workers fis p (localSums p) =
      (slowExitPass fis p, localSums (slowExitPass fis p)) :=
  parAllPassWithSums_eq workers (funcWeight p) slowExitStep slowExitStepWithSums
    slowExitStepWithSums_eq slowExitStep_local fis p

/-! ### 2. Parallel `tailLoopPass` (`tailLoopPassParWithSums`) -/

private theorem tailLoopAt_local (p q : Program) (fi : FunId)
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, tailLoopAt p fi = { p with funcs := p.funcs.set! fi G } ∧
         tailLoopAt q fi = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold tailLoopAt
  rw [hp, hq]
  dsimp only
  split
  · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
  · cases tailLoopFunc p.funcs[fi] fi with
    | none => exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
    | some G0 =>
        dsimp only
        have hwf := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G0) (fi := fi) (by
          simp [Array.set!_eq_setIfInBounds, hltp, hltq])
        rw [hwf]
        split
        · exact cleanup_local G0 hif hsum hltp
        · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩

/-- Deterministic `workers`-way parallel `tailLoopPass`. -/
def tailLoopPassParWithSums (workers : Nat) (fis : List FunId) (p : Program)
    (sums : Array (Option CallSummary)) : Program × Array (Option CallSummary) :=
  parAllPassWithSums workers (funcWeight p) tailLoopAtWithSums fis p sums

theorem tailLoopPassParWithSums_eq (workers : Nat) (fis : List FunId) (p : Program) :
    tailLoopPassParWithSums workers fis p (localSums p) =
      (tailLoopPass fis p, localSums (tailLoopPass fis p)) :=
  parAllPassWithSums_eq workers (funcWeight p) tailLoopAt tailLoopAtWithSums
    tailLoopAtWithSums_eq tailLoopAt_local fis p

/-! ### 3. Two-phase Parallel `mergeJumpPassLoop` (`mergeJumpPassLoopPar`) -/

private def mergeJumpFindSite (F : Func) : Option Unit :=
  if F.blocks.size ≤ 6000 && (findMergeJumpSiteDriver F).isSome then some () else none

private theorem seqOrderLoop_mergeJump_eq :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
      seqOrderLoop mergeJumpFindSite (fun q fi _ => mergeJumpAt q fi) fuel doneFns order p =
        mergeJumpOrderLoop fuel doneFns order p
  | _, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold seqOrderLoop mergeJumpOrderLoop
      split
      · exact seqOrderLoop_mergeJump_eq (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact seqOrderLoop_mergeJump_eq (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases hc : (decide (F.blocks.size ≤ 6000) && (findMergeJumpSiteDriver F).isSome) with
            | true =>
                simp only [mergeJumpFindSite, hc, ↓reduceIte]
                exact seqOrderLoop_mergeJump_eq fuel (doneFns.insert fi) rest (mergeJumpAt p fi)
            | false =>
                simp only [mergeJumpFindSite, hc, Bool.false_eq_true, ↓reduceIte]
                exact seqOrderLoop_mergeJump_eq (fuel + 1) doneFns rest p

/-- Deterministic `workers`-way 2-phase parallel `mergeJumpPassLoop`: parallel `findMergeJumpSiteDriver`
over all functions + parallel `mergeJumpAtWithSums` over the `≤ fuel` matching sites + O(F)
zero-recompute replay in exact `hotFuncOrder` order. -/
def mergeJumpPassLoopParWithSums (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (sums : Array (Option CallSummary)) : Program × Array (Option CallSummary) :=
  parOrderPassWithSums workers (funcWeight p) mergeJumpFindSite
    (fun q s fi _ => mergeJumpAtWithSums q s fi) fuel doneFns (hotFuncOrder p.funcs) p sums

theorem mergeJumpPassLoopParWithSums_eq (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    mergeJumpPassLoopParWithSums workers fuel doneFns p (localSums p) =
      (mergeJumpPassLoop fuel doneFns p, localSums (mergeJumpPassLoop fuel doneFns p)) := by
  unfold mergeJumpPassLoopParWithSums mergeJumpPassLoop
  rw [parOrderPassWithSums_eq workers (funcWeight p) mergeJumpFindSite
    (fun q fi _ => mergeJumpAt q fi) (fun q s fi _ => mergeJumpAtWithSums q s fi)
    (fun q fi _ => mergeJumpAtWithSums_eq q fi)
    (fun p0 q0 fi _ hif hsum hfi hlt => mergeJumpAt_local hif hsum hfi hlt)]
  rw [seqOrderLoop_mergeJump_eq]

/-- Deterministic `workers`-way parallel `mergeJumpPassLoop`, provably equal to `mergeJumpPassLoop`. -/
def mergeJumpPassLoopPar (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  (mergeJumpPassLoopParWithSums workers fuel doneFns p (localSums p)).1

theorem mergeJumpPassLoopPar_eq (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    mergeJumpPassLoopPar workers fuel doneFns p = mergeJumpPassLoop fuel doneFns p := by
  unfold mergeJumpPassLoopPar
  rw [mergeJumpPassLoopParWithSums_eq]

/-! ### 4. Two-phase Parallel `versionOddLoop` (`versionOddLoopParWithSums`) -/

private def versionOddLoopStep (p : Program) (fi : FunId)
    (site : Label × List Nat × List Lir.VReg) : Program :=
  let (p1, ch) := acceptFuncStep p fi (versionOddLoopSite p fi site.1 site.2.1 site.2.2)
  if ch then mergeJumpAt (runLocalAt p1 fi) fi else p

private def versionOddLoopStepWithSums (p : Program) (sums : Array (Option CallSummary))
    (fi : FunId) (site : Label × List Nat × List Lir.VReg) :
    Program × Array (Option CallSummary) :=
  let (p1, ch) := acceptFuncStep p fi (versionOddLoopSite p fi site.1 site.2.1 site.2.2)
  if ch then cleanupAtWithSums p p1 sums fi else (p, sums)

private theorem versionOddLoopStepWithSums_eq (p : Program) (fi : FunId)
    (site : Label × List Nat × List Lir.VReg) :
    versionOddLoopStepWithSums p (localSums p) fi site =
      (versionOddLoopStep p fi site, localSums (versionOddLoopStep p fi site)) := by
  unfold versionOddLoopStepWithSums versionOddLoopStep
  dsimp only
  split
  · exact cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_versionOddLoopSite h)
  · rfl

private theorem versionOddLoopSite_local {p q : Program} {fi : FunId}
    {h : Label} {idxs : List Nat} {outers : List Lir.VReg}
    (hfi : p.funcs[fi]? = q.funcs[fi]?) :
    (versionOddLoopSite p fi h idxs outers = none ∧ versionOddLoopSite q fi h idxs outers = none) ∨
    ∃ G, versionOddLoopSite p fi h idxs outers = some { p with funcs := p.funcs.set! fi G } ∧
         versionOddLoopSite q fi h idxs outers = some { q with funcs := q.funcs.set! fi G } := by
  unfold versionOddLoopSite
  rw [← hfi]
  cases p.funcs[fi]? with
  | none => exact .inl ⟨rfl, rfl⟩
  | some F =>
      dsimp only
      cases classifyLoopExits F h with
      | none => exact .inl ⟨rfl, rfl⟩
      | some cls =>
          dsimp only
          split
          · exact .inr ⟨_, rfl, rfl⟩
          · exact .inl ⟨rfl, rfl⟩

private theorem versionOddLoopStep_local (p q : Program) (fi : FunId)
    (site : Label × List Nat × List Lir.VReg)
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, versionOddLoopStep p fi site = { p with funcs := p.funcs.set! fi G } ∧
         versionOddLoopStep q fi site = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold versionOddLoopStep
  obtain ⟨G0, ch, h1p, h1q⟩ := acceptFuncStep_local hif hfi hltp (versionOddLoopSite_local hfi)
  rw [h1p, h1q]
  dsimp only
  cases ch with
  | false => exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
  | true => exact cleanup_local G0 hif hsum hltp

private theorem seqOrderLoop_versionOdd_eq :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
      seqOrderLoop findVersionOddLoopSite versionOddLoopStep fuel doneFns order p =
        versionOddOrderLoop fuel doneFns order p
  | _, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold seqOrderLoop versionOddOrderLoop
      split
      · exact seqOrderLoop_versionOdd_eq (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact seqOrderLoop_versionOdd_eq (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases findVersionOddLoopSite F with
            | none => exact seqOrderLoop_versionOdd_eq (fuel + 1) doneFns rest p
            | some site =>
                dsimp only
                unfold versionOddLoopStep
                dsimp only
                split
                · exact seqOrderLoop_versionOdd_eq fuel (doneFns.insert fi) rest _
                · exact seqOrderLoop_versionOdd_eq fuel (doneFns.insert fi) rest p

/-- Deterministic `workers`-way 2-phase parallel `versionOddLoop`. -/
def versionOddLoopParWithSums (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (sums : Array (Option CallSummary)) : Program × Array (Option CallSummary) :=
  parOrderPassWithSums workers (funcWeight p) findVersionOddLoopSite
    versionOddLoopStepWithSums fuel doneFns (hotFuncOrder p.funcs) p sums

theorem versionOddLoopParWithSums_eq (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    versionOddLoopParWithSums workers fuel doneFns p (localSums p) =
      (versionOddLoop fuel doneFns p, localSums (versionOddLoop fuel doneFns p)) := by
  unfold versionOddLoopParWithSums versionOddLoop
  rw [parOrderPassWithSums_eq workers (funcWeight p) findVersionOddLoopSite
    versionOddLoopStep versionOddLoopStepWithSums
    versionOddLoopStepWithSums_eq versionOddLoopStep_local]
  rw [seqOrderLoop_versionOdd_eq]

/-! ### 5. Two-phase Parallel `unrollLoop` (`unrollLoopParWithSums`, `unrollLoopPar`) -/

private def unrollLoopStep (p : Program) (fi : FunId) (site : Label × Nat) : Program :=
  if 1 ≤ site.2 && site.2 ≤ 4 then
    let (p1, ch) := acceptFuncStep p fi (unrollLoopSite p fi site.1 site.2)
    if ch then mergeJumpAt (runLocalAt p1 fi) fi else p
  else p

private def unrollLoopStepWithSums (p : Program) (sums : Array (Option CallSummary))
    (fi : FunId) (site : Label × Nat) : Program × Array (Option CallSummary) :=
  if 1 ≤ site.2 && site.2 ≤ 4 then
    let (p1, ch) := acceptFuncStep p fi (unrollLoopSite p fi site.1 site.2)
    if ch then cleanupAtWithSums p p1 sums fi else (p, sums)
  else (p, sums)

private theorem unrollLoopStepWithSums_eq (p : Program) (fi : FunId) (site : Label × Nat) :
    unrollLoopStepWithSums p (localSums p) fi site =
      (unrollLoopStep p fi site, localSums (unrollLoopStep p fi site)) := by
  unfold unrollLoopStepWithSums unrollLoopStep
  split
  · dsimp only
    split
    · exact cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_unrollLoopSite h)
    · rfl
  · rfl

private theorem unrollLoopSite_local {p q : Program} {fi : FunId} {h : Label} {U : Nat}
    (hfi : p.funcs[fi]? = q.funcs[fi]?) :
    (unrollLoopSite p fi h U = none ∧ unrollLoopSite q fi h U = none) ∨
    ∃ G, unrollLoopSite p fi h U = some { p with funcs := p.funcs.set! fi G } ∧
         unrollLoopSite q fi h U = some { q with funcs := q.funcs.set! fi G } := by
  unfold unrollLoopSite
  split
  · exact .inl ⟨rfl, rfl⟩
  · rw [← hfi]
    cases p.funcs[fi]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some F =>
        dsimp only
        cases classifyLoopExits F h with
        | none => exact .inl ⟨rfl, rfl⟩
        | some cls =>
            dsimp only
            split
            · exact .inr ⟨_, rfl, rfl⟩
            · exact .inl ⟨rfl, rfl⟩

private theorem unrollLoopStep_local (p q : Program) (fi : FunId) (site : Label × Nat)
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, unrollLoopStep p fi site = { p with funcs := p.funcs.set! fi G } ∧
         unrollLoopStep q fi site = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold unrollLoopStep
  split
  · obtain ⟨G0, ch, h1p, h1q⟩ := acceptFuncStep_local hif hfi hltp (unrollLoopSite_local hfi)
    rw [h1p, h1q]
    dsimp only
    cases ch with
    | false => exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
    | true => exact cleanup_local G0 hif hsum hltp
  · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩

private theorem seqOrderLoop_unroll_eq :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
      seqOrderLoop findUnrollLoopSite unrollLoopStep fuel doneFns order p =
        unrollOrderLoop fuel doneFns order p
  | _, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold seqOrderLoop unrollOrderLoop
      split
      · exact seqOrderLoop_unroll_eq (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact seqOrderLoop_unroll_eq (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases findUnrollLoopSite F with
            | none => exact seqOrderLoop_unroll_eq (fuel + 1) doneFns rest p
            | some site =>
                dsimp only
                unfold unrollLoopStep
                split
                · dsimp only
                  split
                  · exact seqOrderLoop_unroll_eq fuel (doneFns.insert fi) rest _
                  · exact seqOrderLoop_unroll_eq fuel (doneFns.insert fi) rest p
                · exact seqOrderLoop_unroll_eq fuel (doneFns.insert fi) rest p

/-- Deterministic `workers`-way 2-phase parallel `unrollLoop` threading cached `sums`. -/
def unrollLoopParWithSums (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (sums : Array (Option CallSummary)) : Program × Array (Option CallSummary) :=
  parOrderPassWithSums workers (funcWeight p) findUnrollLoopSite
    unrollLoopStepWithSums fuel doneFns (hotFuncOrder p.funcs) p sums

theorem unrollLoopParWithSums_eq (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    unrollLoopParWithSums workers fuel doneFns p (localSums p) =
      (unrollLoop fuel doneFns p, localSums (unrollLoop fuel doneFns p)) := by
  unfold unrollLoopParWithSums unrollLoop
  rw [parOrderPassWithSums_eq workers (funcWeight p) findUnrollLoopSite
    unrollLoopStep unrollLoopStepWithSums
    unrollLoopStepWithSums_eq unrollLoopStep_local]
  rw [seqOrderLoop_unroll_eq]

/-- Deterministic `workers`-way parallel `unrollLoop`, provably equal to `unrollLoop`. -/
def unrollLoopPar (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) : Program :=
  (unrollLoopParWithSums workers fuel doneFns p (localSums p)).1

theorem unrollLoopPar_eq (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    unrollLoopPar workers fuel doneFns p = unrollLoop fuel doneFns p := by
  unfold unrollLoopPar
  rw [unrollLoopParWithSums_eq]

/-! ### 6. Two-phase Parallel `sinkLoadPassLoop` (`sinkLoadPassLoopParWithSums`) -/

private def sinkLoadFindSite (F : Func) : Option Unit :=
  if F.blocks.size ≤ 3000 && (findSinkLoadSite F).isSome then some () else none

private theorem sinkLoadFuncLoop_local :
    ∀ (fuel : Nat) (p q : Program) (fi : FunId),
      p.funcs[fi]? = q.funcs[fi]? → fi < p.funcs.size → fi < q.funcs.size →
      ∃ G, sinkLoadFuncLoop fuel p fi = { p with funcs := p.funcs.set! fi G } ∧
           sinkLoadFuncLoop fuel q fi = { q with funcs := q.funcs.set! fi G }
  | 0, p, q, fi, hfi, hltp, hltq => by
      have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
      have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
      exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
  | fuel + 1, p, q, fi, hfi, hltp, hltq => by
      have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
      have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
      unfold sinkLoadFuncLoop
      rw [hp, hq]
      dsimp only
      cases findSinkLoadSite p.funcs[fi] with
      | none => exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
      | some site =>
          rcases site with ⟨b, pos, x, w, ext, addr, t1, inSub1, t2?, inSub2⟩
          dsimp only
          unfold sinkLoadSite
          rw [hp, hq]
          dsimp only
          cases hok : sinkLoadOk p.funcs[fi] b pos x w ext addr t1 inSub1 t2? inSub2 with
          | true =>
              simp only [↓reduceIte]
              let G1 := buildSinkLoadFunc p.funcs[fi] b pos x w ext addr t1 t2? inSub2
              have hltp1 : fi < (p.funcs.set! fi G1).size := by simp [Array.set!_eq_setIfInBounds, hltp]
              have hltq1 : fi < (q.funcs.set! fi G1).size := by simp [Array.set!_eq_setIfInBounds, hltq]
              have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
                simp [Array.set!_eq_setIfInBounds, hltp, hltq]
              obtain ⟨G, hGp, hGq⟩ := sinkLoadFuncLoop_local fuel
                { p with funcs := p.funcs.set! fi G1 } { q with funcs := q.funcs.set! fi G1 } fi
                hfi1 hltp1 hltq1
              refine ⟨G, ?_, ?_⟩
              · rw [show buildSinkLoadFunc p.funcs[fi] b pos x w ext addr t1 t2? inSub2 = G1 from rfl, hGp]
                simp only [set!_set!_same]
              · rw [show buildSinkLoadFunc p.funcs[fi] b pos x w ext addr t1 t2? inSub2 = G1 from rfl, hGq]
                simp only [set!_set!_same]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩

private theorem sinkLoadAt_local (p q : Program) (fi : FunId)
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, sinkLoadAt p fi = { p with funcs := p.funcs.set! fi G } ∧
         sinkLoadAt q fi = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold sinkLoadAt
  obtain ⟨G0, h0p, h0q⟩ := sinkLoadFuncLoop_local sinkLoadFuel p q fi hfi hltp hltq
  rw [h0p, h0q]
  dsimp only
  rw [prog_set!_eq_self_iff p hp, prog_set!_eq_self_iff q hq]
  split
  · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
  · have hif0 := progIfaceEq_set!_both hif fi G0
    have hsum0 := sumEnvEqAt_set!_both hsum G0
    have hfi0 : (p.funcs.set! fi G0)[fi]? = (q.funcs.set! fi G0)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G1, h1p, h1q⟩ := runLocalAt_local hif0 hsum0 hfi0 (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h1p, h1q]
    simp only [set!_set!_same]
    have hif1 := progIfaceEq_set!_both hif fi G1
    have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G2, h2p, h2q⟩ := mergeJumpOnlyAt_local hif1 hfi1 (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h2p, h2q]
    simp only [set!_set!_same]
    have hwf := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G2) (fi := fi) (by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq])
    rw [hwf]
    split
    · exact ⟨G2, rfl, rfl⟩
    · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩

private theorem seqOrderLoop_sinkLoad_eq :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
      seqOrderLoop sinkLoadFindSite (fun q fi _ => sinkLoadAt q fi) fuel doneFns order p =
        sinkLoadOrderLoop fuel doneFns order p
  | _, _, [], _ => rfl
  | 0, _, _ :: _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold seqOrderLoop sinkLoadOrderLoop
      split
      · exact seqOrderLoop_sinkLoad_eq (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact seqOrderLoop_sinkLoad_eq (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases hc : (decide (F.blocks.size ≤ 3000) && (findSinkLoadSite F).isSome) with
            | true =>
                simp only [sinkLoadFindSite, hc, ↓reduceIte]
                exact seqOrderLoop_sinkLoad_eq fuel (doneFns.insert fi) rest (sinkLoadAt p fi)
            | false =>
                simp only [sinkLoadFindSite, hc, Bool.false_eq_true, ↓reduceIte]
                exact seqOrderLoop_sinkLoad_eq (fuel + 1) doneFns rest p

/-- Deterministic `workers`-way 2-phase parallel `sinkLoadPassLoop`. -/
def sinkLoadPassLoopParWithSums (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (sums : Array (Option CallSummary)) : Program × Array (Option CallSummary) :=
  parOrderPassWithSums workers (funcWeight p) sinkLoadFindSite
    (fun q s fi _ => sinkLoadAtWithSums q s fi) fuel doneFns (hotFuncOrder p.funcs) p sums

theorem sinkLoadPassLoopParWithSums_eq (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    sinkLoadPassLoopParWithSums workers fuel doneFns p (localSums p) =
      (sinkLoadPassLoop fuel doneFns p, localSums (sinkLoadPassLoop fuel doneFns p)) := by
  unfold sinkLoadPassLoopParWithSums sinkLoadPassLoop
  rw [parOrderPassWithSums_eq workers (funcWeight p) sinkLoadFindSite
    (fun q fi _ => sinkLoadAt q fi) (fun q s fi _ => sinkLoadAtWithSums q s fi)
    (fun q fi _ => sinkLoadAtWithSums_eq q fi)
    (fun p0 q0 fi _ hif hsum hfi hlt => sinkLoadAt_local p0 q0 fi hif hsum hfi hlt)]
  rw [seqOrderLoop_sinkLoad_eq]

/-! ### 7. Two-phase Parallel `ifConvLoop` (`ifConvLoopParWithSums`) -/

private def ifConvFindSite (F : Func) (_ : FunId) (_ : Nat) : Option Label :=
  findIfConvDiamondSite F

private theorem runCompactAt_local {p q : Program} {fi : FunId}
    (hif : ProgIfaceEq p q) (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, runCompactAt p fi = { p with funcs := p.funcs.set! fi G } ∧
         runCompactAt q fi = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold runCompactAt
  rw [hp, hq]
  dsimp only
  split
  · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
  · split
    · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
    · let G := compactVRegs p.funcs[fi]
      have hcp := checkProgramWithPlan_singleton_eq p q fi G (inferFuncPlan p.funcs[fi] G) hif.1 hfi
      have hwf := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G) (fi := fi) (by
        simp [Array.set!_eq_setIfInBounds, hltp, hltq])
      rw [hcp, hwf]
      split
      · exact ⟨G, rfl, rfl⟩
      · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩

private theorem ifConvDiamondSite_local {p q : Program} {fi : FunId} {b : Label}
    (hfi : p.funcs[fi]? = q.funcs[fi]?) :
    (ifConvDiamondSite p fi b = none ∧ ifConvDiamondSite q fi b = none) ∨
    ∃ G, ifConvDiamondSite p fi b = some { p with funcs := p.funcs.set! fi G } ∧
         ifConvDiamondSite q fi b = some { q with funcs := q.funcs.set! fi G } := by
  unfold ifConvDiamondSite ifConvDiamondSiteWith
  rw [← hfi]
  cases p.funcs[fi]? with
  | none => exact .inl ⟨rfl, rfl⟩
  | some F =>
      dsimp only
      cases F.blocks[b]? with
      | none => exact .inl ⟨rfl, rfl⟩
      | some blk =>
          dsimp only
          cases blk.term with
          | br _ _ _ _ eT eF =>
              dsimp only
              cases extractDiamondArm F b b 5 eT.target with
              | none => exact .inl ⟨rfl, rfl⟩
              | some armT =>
                  cases extractDiamondArm F b b 5 eF.target with
                  | none => exact .inl ⟨rfl, rfl⟩
                  | some armF =>
                      dsimp only
                      split
                      · exact .inr ⟨_, rfl, rfl⟩
                      · exact .inl ⟨rfl, rfl⟩
          | _ => exact .inl ⟨rfl, rfl⟩

private theorem ifConvFuncLoop_local :
    ∀ (fuel : Nat) (p q : Program) (fi : FunId),
      p.funcs[fi]? = q.funcs[fi]? → fi < p.funcs.size → fi < q.funcs.size →
      ∃ G, ifConvFuncLoop fuel p fi = { p with funcs := p.funcs.set! fi G } ∧
           ifConvFuncLoop fuel q fi = { q with funcs := q.funcs.set! fi G }
  | 0, p, q, fi, hfi, hltp, hltq => by
      have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
      have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
      exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
  | fuel + 1, p, q, fi, hfi, hltp, hltq => by
      have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
      have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
      unfold ifConvFuncLoop
      rw [hp, hq]
      dsimp only
      cases findIfConvDiamondSite p.funcs[fi] with
      | none => exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
      | some b =>
          dsimp only
          rcases ifConvDiamondSite_local (p := p) (q := q) (fi := fi) (b := b) hfi with
            ⟨h1, h2⟩ | ⟨G1, h1, h2⟩
          · rw [h1, h2]
            exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
          · rw [h1, h2]
            dsimp only
            have hltp1 : fi < (p.funcs.set! fi G1).size := by simp [Array.set!_eq_setIfInBounds, hltp]
            have hltq1 : fi < (q.funcs.set! fi G1).size := by simp [Array.set!_eq_setIfInBounds, hltq]
            have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
              simp [Array.set!_eq_setIfInBounds, hltp, hltq]
            obtain ⟨G, hGp, hGq⟩ := ifConvFuncLoop_local fuel
              { p with funcs := p.funcs.set! fi G1 } { q with funcs := q.funcs.set! fi G1 } fi
              hfi1 hltp1 hltq1
            rw [hGp, hGq]
            simp only [set!_set!_same]
            exact ⟨G, rfl, rfl⟩

private theorem ifConvDiamondStep_local (p q : Program) (fi : FunId) (b : Label)
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G ch, ifConvDiamondStep p fi b = ({ p with funcs := p.funcs.set! fi G }, ch) ∧
            ifConvDiamondStep q fi b = ({ q with funcs := q.funcs.set! fi G }, ch) := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold ifConvDiamondStep
  rcases ifConvDiamondSite_local (p := p) (q := q) (fi := fi) (b := b) hfi with
    ⟨h1, h2⟩ | ⟨G0, h1, h2⟩
  · rw [h1, h2]
    exact ⟨p.funcs[fi], false, by rw [prog_set!_self p hp], by rw [prog_set!_self q hq]⟩
  · rw [h1, h2]
    dsimp only
    have hltp0 : fi < (p.funcs.set! fi G0).size := by simp [Array.set!_eq_setIfInBounds, hltp]
    have hltq0 : fi < (q.funcs.set! fi G0).size := by simp [Array.set!_eq_setIfInBounds, hltq]
    have hfi0 : (p.funcs.set! fi G0)[fi]? = (q.funcs.set! fi G0)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G1, h1p, h1q⟩ := ifConvFuncLoop_local ifConvFuel
      { p with funcs := p.funcs.set! fi G0 } { q with funcs := q.funcs.set! fi G0 } fi hfi0 hltp0 hltq0
    rw [h1p, h1q]; simp only [set!_set!_same]
    have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G2, h2p, h2q⟩ := runPruneAt_local (progIfaceEq_set!_both hif fi G1) hfi1
      (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h2p, h2q]; simp only [set!_set!_same]
    have hfi2 : (p.funcs.set! fi G2)[fi]? = (q.funcs.set! fi G2)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G3, h3p, h3q⟩ := mergeJumpOnlyAt_local (progIfaceEq_set!_both hif fi G2) hfi2
      (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h3p, h3q]; simp only [set!_set!_same]
    have hfi3 : (p.funcs.set! fi G3)[fi]? = (q.funcs.set! fi G3)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G4, h4p, h4q⟩ := runLocalAt_local (progIfaceEq_set!_both hif fi G3)
      (sumEnvEqAt_set!_both hsum G3) hfi3 (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h4p, h4q]; simp only [set!_set!_same]
    have hfi4 : (p.funcs.set! fi G4)[fi]? = (q.funcs.set! fi G4)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G5, h5p, h5q⟩ := mergeJumpOnlyAt_local (progIfaceEq_set!_both hif fi G4) hfi4
      (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h5p, h5q]; simp only [set!_set!_same]
    have hfi5 : (p.funcs.set! fi G5)[fi]? = (q.funcs.set! fi G5)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G6, h6p, h6q⟩ := runCompactAt_local (progIfaceEq_set!_both hif fi G5) hfi5
      (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h6p, h6q]; simp only [set!_set!_same]
    have hwf := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G6) (fi := fi) (by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq])
    rw [hwf]
    split
    · exact ⟨G6, true, rfl, rfl⟩
    · exact ⟨p.funcs[fi], false, by rw [prog_set!_self p hp], by rw [prog_set!_self q hq]⟩

private theorem nextDrainInOrder_ifConv_eq (p : Program) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) :
    ∀ order, nextDrainInOrder ifConvFindSite p counts skipFns order =
      nextIfConvInOrder p skipFns order
  | [] => rfl
  | fi :: rest => by
      unfold nextDrainInOrder nextIfConvInOrder ifConvFindSite
      split
      · exact nextDrainInOrder_ifConv_eq p counts skipFns rest
      · cases p.funcs[fi]? with
        | none => exact nextDrainInOrder_ifConv_eq p counts skipFns rest
        | some F =>
            dsimp only
            cases findIfConvDiamondSite F with
            | some b => rfl
            | none => exact nextDrainInOrder_ifConv_eq p counts skipFns rest

private theorem seqDrainOrderLoop_ifConv_eq :
    ∀ (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
      seqDrainOrderLoop ifConvFindSite ifConvDiamondStep fuel counts skipFns order p =
        ifConvOrderLoop fuel skipFns order p
  | 0, _, _, _, _ => rfl
  | fuel + 1, counts, skipFns, order, p => by
      unfold seqDrainOrderLoop ifConvOrderLoop
      rw [nextDrainInOrder_ifConv_eq]
      cases nextIfConvInOrder p skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, b, rest⟩
          dsimp only
          split
          · exact seqDrainOrderLoop_ifConv_eq fuel _ skipFns (fi :: rest) _
          · exact seqDrainOrderLoop_ifConv_eq fuel counts (skipFns.insert fi) rest p

/-- Deterministic `workers`-way 2-phase parallel `ifConvLoop`: parallel diamond discovery
across all functions + parallel per-function diamond draining + O(F) zero-recompute replay. -/
def ifConvLoopParWithSums (workers fuel : Nat) (skipFns : Src.NatSet) (p : Program)
    (sums : Array (Option CallSummary)) : Program × Array (Option CallSummary) :=
  parDrainOrderPassWithSums workers (funcWeight p) ifConvFindSite ifConvDiamondStepWithSums
    fuel .leaf skipFns (hotFuncOrder p.funcs) p sums

theorem ifConvLoopParWithSums_eq (workers fuel : Nat) (skipFns : Src.NatSet) (p : Program) :
    ifConvLoopParWithSums workers fuel skipFns p (localSums p) =
      (ifConvLoop fuel skipFns p, localSums (ifConvLoop fuel skipFns p)) := by
  unfold ifConvLoopParWithSums ifConvLoop
  rw [parDrainOrderPassWithSums_eq workers (funcWeight p) ifConvFindSite
    ifConvDiamondStep ifConvDiamondStepWithSums
    ifConvDiamondStepWithSums_eq ifConvDiamondStep_local]
  rw [seqDrainOrderLoop_ifConv_eq]

/-! ### 8. Two-phase Parallel `inlineSelfLoop` (`inlineSelfLoopParWithSums`) -/

private def isSelfCallAt (p : Program) (fi : FunId) (blk pos : Nat) : Bool :=
  match p.funcs[fi]? with
  | none => false
  | some F => match F.blocks[blk]? with
    | none => false
    | some b => match b.body[pos]? with
      | some (.call _ gi _) => gi == fi
      | _ => false

private theorem mem_zipIdx_getElem? {α : Type} :
    ∀ (l : List α) (k : Nat) (x : α) (pos : Nat),
      (x, pos) ∈ l.zipIdx k → k ≤ pos ∧ l[pos - k]? = some x
  | [], _, _, _, h => by cases h
  | a :: rest, k, x, pos, h => by
      simp only [List.zipIdx_cons, List.mem_cons] at h
      rcases h with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨Nat.le_refl _, by simp⟩
      · obtain ⟨hle, hget⟩ := mem_zipIdx_getElem? rest (k + 1) x pos hmem
        refine ⟨by omega, ?_⟩
        have hpos : pos - k = (pos - (k + 1)) + 1 := by omega
        rw [hpos, List.getElem?_cons_succ]
        exact hget

private theorem ite_none_eq_some {α : Type} {c : Prop} [Decidable c] {e : Option α} {x : α}
    (h : (if c then none else e) = some x) : e = some x := by
  split at h
  · cases h
  · exact h

private theorem findSelfCallSiteIn_isSelf (p : Program) (fi : FunId) (F : Func)
    (maxB cnt blk pos : Nat) (hpf : p.funcs[fi]? = some F)
    (hfs : findSelfCallSiteIn F fi maxB cnt = some (blk, pos)) :
    isSelfCallAt p fi blk pos = true := by
  unfold findSelfCallSiteIn at hfs
  have hfs := ite_none_eq_some (ite_none_eq_some (ite_none_eq_some hfs))
  obtain ⟨_, b0, _, _, hb0, _⟩ := List.findSome?_eq_some_iff.mp hfs
  cases hblk : F.blocks[b0]? with
  | none => simp [hblk] at hb0
  | some block =>
      rw [hblk] at hb0
      dsimp only at hb0
      split at hb0
      · cases hb0
      · obtain ⟨l1, sp, l2, hcat, hsp, _⟩ := List.findSome?_eq_some_iff.mp hb0
        rcases sp with ⟨s, pos0⟩
        cases hs : s with
        | call rs gi as =>
            rw [hs] at hsp
            dsimp only at hsp
            split at hsp
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases Prod.mk.inj (Option.some.inj hsp) with ⟨rfl, rfl⟩
              have hmem0 : (Lir.Stmt.call rs gi as, pos0) ∈
                  (if (cnt % 2 == 1) = true then block.body.toList.zipIdx.reverse else block.body.toList.zipIdx) := by
                rw [← hs, hcat]; exact List.mem_append_right l1 (List.mem_cons_self ..)
              have hmem : (Lir.Stmt.call rs gi as, pos0) ∈ block.body.toList.zipIdx 0 := by
                split at hmem0
                · exact List.mem_reverse.mp hmem0
                · exact hmem0
              obtain ⟨_, hget⟩ := mem_zipIdx_getElem? block.body.toList 0 _ pos0 hmem
              rw [Nat.sub_zero, Array.getElem?_toList] at hget
              unfold isSelfCallAt
              rw [hpf]; dsimp only; rw [hblk]; dsimp only; rw [hget]
              simp [hcond.1]
            · cases hsp
        | _ => rw [hs] at hsp; cases hsp

private def inlineSelfFindSite (F : Func) (fi : FunId) (cnt : Nat) : Option (Nat × Nat) :=
  findSelfCallSiteIn F fi selfInlineMaxBlocks cnt

private def inlineSelfStep (p : Program) (fi : FunId) (site : Nat × Nat) : Program × Bool :=
  if isSelfCallAt p fi site.1 site.2 then
    let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi site.1 site.2)
    if ch then (slowExitStep (mergeJumpAt (runLocalAt p1 fi) fi) fi, true) else (p, false)
  else (p, false)

private def inlineSelfStepWithSums (p : Program) (sums : Array (Option CallSummary))
    (fi : FunId) (site : Nat × Nat) : Program × Array (Option CallSummary) × Bool :=
  if isSelfCallAt p fi site.1 site.2 then
    let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi site.1 site.2)
    if ch then
      let (p2, sums2) := cleanupAtWithSums p p1 sums fi
      let (p3, sums3) := slowExitStepWithSums p2 sums2 fi
      (p3, sums3, true)
    else (p, sums, false)
  else (p, sums, false)

private theorem inlineSelfStepWithSums_eq (p : Program) (fi : FunId) (site : Nat × Nat) :
    inlineSelfStepWithSums p (localSums p) fi site =
      ((inlineSelfStep p fi site).1, localSums (inlineSelfStep p fi site).1, (inlineSelfStep p fi site).2) := by
  unfold inlineSelfStepWithSums inlineSelfStep
  split
  · dsimp only
    split
    · rw [cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_inlineCallSite h)]
      dsimp only
      rw [slowExitStepWithSums_eq]
    · rfl
  · rfl

private theorem inlineSelfCallSite_local {p q : Program} {fi : FunId} {blk pos : Nat}
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hself : isSelfCallAt p fi blk pos = true) :
    (inlineCallSite p fi blk pos = none ∧ inlineCallSite q fi blk pos = none) ∨
    ∃ G, inlineCallSite p fi blk pos = some { p with funcs := p.funcs.set! fi G } ∧
         inlineCallSite q fi blk pos = some { q with funcs := q.funcs.set! fi G } := by
  unfold isSelfCallAt at hself
  unfold inlineCallSite
  rw [← hfi]
  cases hp : p.funcs[fi]? with
  | none => rw [hp] at hself; cases hself
  | some F =>
      rw [hp] at hself
      dsimp only at hself ⊢
      cases hb : F.blocks[blk]? with
      | none => rw [hb] at hself; cases hself
      | some block =>
          rw [hb] at hself
          dsimp only at hself ⊢
          cases hs : block.body[pos]? with
          | none => rw [hs] at hself; cases hself
          | some st =>
              rw [hs] at hself
              cases st with
              | call rs gi as =>
                  dsimp only at hself ⊢
                  have hgi : gi = fi := beq_iff_eq.mp hself
                  subst hgi
                  rw [← hfi, hp]
                  dsimp only
                  split
                  · exact .inr ⟨_, rfl, rfl⟩
                  · exact .inl ⟨rfl, rfl⟩
              | _ => cases hself

private theorem inlineSelfStep_local (p q : Program) (fi : FunId) (site : Nat × Nat)
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G ch, inlineSelfStep p fi site = ({ p with funcs := p.funcs.set! fi G }, ch) ∧
            inlineSelfStep q fi site = ({ q with funcs := q.funcs.set! fi G }, ch) := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  have hselfEq : isSelfCallAt q fi site.1 site.2 = isSelfCallAt p fi site.1 site.2 := by
    unfold isSelfCallAt; rw [← hfi]
  unfold inlineSelfStep
  rw [hselfEq]
  cases hself : isSelfCallAt p fi site.1 site.2 with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨p.funcs[fi], false, by rw [prog_set!_self p hp], by rw [prog_set!_self q hq]⟩
  | true =>
      simp only [↓reduceIte]
      obtain ⟨G0, ch, h1p, h1q⟩ := acceptFuncStep_local hif hfi hltp
        (inlineSelfCallSite_local hfi hself)
      rw [h1p, h1q]
      dsimp only
      cases ch with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨p.funcs[fi], false, by rw [prog_set!_self p hp], by rw [prog_set!_self q hq]⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨G1, h2p, h2q⟩ := cleanup_local G0 hif hsum hltp
          rw [h2p, h2q]
          have hfi1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
            simp [Array.set!_eq_setIfInBounds, hltp, hltq]
          obtain ⟨G2, h3p, h3q⟩ := slowExitStep_local _ _ fi
            (progIfaceEq_set!_both hif fi G1) (sumEnvEqAt_set!_both hsum G1)
            hfi1 (by simp [Array.set!_eq_setIfInBounds, hltp])
          rw [h3p, h3q]
          simp only [set!_set!_same]
          exact ⟨G2, true, rfl, rfl⟩

private theorem nextDrainInOrder_inlineSelf_eq (p : Program) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) :
    ∀ order, (nextDrainInOrder inlineSelfFindSite p counts skipFns order).map
        (fun (fi, (b, pos), rest) => (fi, b, pos, rest)) =
      nextSelfCallInOrder p counts skipFns order
  | [] => rfl
  | fi :: rest => by
      unfold nextDrainInOrder nextSelfCallInOrder inlineSelfFindSite findSelfCallSite
      split
      · exact nextDrainInOrder_inlineSelf_eq p counts skipFns rest
      · cases p.funcs[fi]? with
        | none => exact nextDrainInOrder_inlineSelf_eq p counts skipFns rest
        | some F =>
            dsimp only
            cases findSelfCallSiteIn F fi selfInlineMaxBlocks (counts.getD fi 0) with
            | some site => rfl
            | none => exact nextDrainInOrder_inlineSelf_eq p counts skipFns rest

private theorem nextDrainInOrder_inlineSelf_isSelf (p : Program) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) :
    ∀ order fi site rest,
      nextDrainInOrder inlineSelfFindSite p counts skipFns order = some (fi, site, rest) →
      isSelfCallAt p fi site.1 site.2 = true
  | [], _, _, _, h => by cases h
  | f0 :: r0, fi, site, rest, h => by
      unfold nextDrainInOrder inlineSelfFindSite at h
      split at h
      · exact nextDrainInOrder_inlineSelf_isSelf p counts skipFns r0 fi site rest h
      · cases hpf : p.funcs[f0]? with
        | none => rw [hpf] at h; exact nextDrainInOrder_inlineSelf_isSelf p counts skipFns r0 fi site rest h
        | some F =>
            rw [hpf] at h; dsimp only at h
            cases hfs : findSelfCallSiteIn F f0 selfInlineMaxBlocks (counts.getD f0 0) with
            | none => rw [hfs] at h; exact nextDrainInOrder_inlineSelf_isSelf p counts skipFns r0 fi site rest h
            | some s0 =>
                rw [hfs] at h
                rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, h1⟩
                rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
                exact findSelfCallSiteIn_isSelf p f0 F _ _ _ _ hpf hfs

private theorem seqDrainOrderLoop_inlineSelf_eq :
    ∀ (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
      seqDrainOrderLoop inlineSelfFindSite inlineSelfStep fuel counts skipFns order p =
        inlineSelfOrderLoop fuel counts skipFns order p
  | 0, _, _, _, _ => rfl
  | fuel + 1, counts, skipFns, order, p => by
      unfold seqDrainOrderLoop inlineSelfOrderLoop
      cases hnext : nextDrainInOrder inlineSelfFindSite p counts skipFns order with
      | none =>
          rw [← nextDrainInOrder_inlineSelf_eq p counts skipFns order, hnext]; rfl
      | some x =>
          rcases x with ⟨fi, ⟨blk, pos⟩, rest⟩
          have hself := nextDrainInOrder_inlineSelf_isSelf p counts skipFns order fi (blk, pos) rest hnext
          rw [← nextDrainInOrder_inlineSelf_eq p counts skipFns order, hnext]
          simp only [Option.map_some]
          have hst : inlineSelfStep p fi (blk, pos) =
              let (p1, ch) := acceptFuncStep p fi (inlineCallSite p fi blk pos)
              if ch then (slowExitStep (mergeJumpAt (runLocalAt p1 fi) fi) fi, true) else (p, false) := by
            unfold inlineSelfStep; simp [hself]
          rw [hst]
          dsimp only
          obtain ⟨ch, hch⟩ : ∃ ch, (acceptFuncStep p fi (inlineCallSite p fi blk pos)).2 = ch := ⟨_, rfl⟩
          simp only [hch]
          cases ch with
          | true =>
              simp only [↓reduceIte]
              exact seqDrainOrderLoop_inlineSelf_eq fuel _ skipFns (fi :: rest) _
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact seqDrainOrderLoop_inlineSelf_eq fuel counts (skipFns.insert fi) rest p

/-- Deterministic `workers`-way 2-phase parallel `inlineSelfLoop`. -/
def inlineSelfLoopParWithSums (workers fuel : Nat) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) (p : Program) (sums : Array (Option CallSummary)) :
    Program × Array (Option CallSummary) :=
  parDrainOrderPassWithSums workers (funcWeight p) inlineSelfFindSite inlineSelfStepWithSums
    fuel counts skipFns (hotFuncOrder p.funcs) p sums

theorem inlineSelfLoopParWithSums_eq (workers fuel : Nat) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) (p : Program) :
    inlineSelfLoopParWithSums workers fuel counts skipFns p (localSums p) =
      (inlineSelfLoopWith fuel counts skipFns p, localSums (inlineSelfLoopWith fuel counts skipFns p)) := by
  unfold inlineSelfLoopParWithSums inlineSelfLoopWith
  rw [parDrainOrderPassWithSums_eq workers (funcWeight p) inlineSelfFindSite
    inlineSelfStep inlineSelfStepWithSums
    inlineSelfStepWithSums_eq inlineSelfStep_local]
  rw [seqDrainOrderLoop_inlineSelf_eq]

/-! ### 9. O(F) Parallel `versionOddFuncLoop` (`versionOddFuncLoopParWithSums`)

Eliminates the `O(F^2 * B * S)` `callPassesEvenImm` scan via `evenImmArgsMapPar` and runs
Phase 1 (`findVersionOddFuncSiteWithMap` + `versionOddFuncSimplifies`) and Phase 2
(`versionOddFuncStepWithSums`) in parallel across LPT-balanced tasks with O(F) replay. -/

private theorem runLocalAtWithSums_nil_local {p q : Program} {fi : FunId}
    (hif : ProgIfaceEq p q) (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, runLocalAtWithSums p fi #[] = { p with funcs := p.funcs.set! fi G } ∧
         runLocalAtWithSums q fi #[] = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold runLocalAtWithSums
  rw [hp, hq]
  dsimp only
  split
  · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
  · cases optimizeFuncWithPlan p.funcs[fi] #[] with
    | mk G opl =>
        cases opl with
        | none => exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
        | some _ =>
            dsimp only
            have hwf := checkFuncWf_eq_of_iface (progIfaceEq_set!_both hif fi G) (fi := fi) (by
              simp [Array.set!_eq_setIfInBounds, hltp, hltq])
            rw [hwf]
            split
            · exact ⟨G, rfl, rfl⟩
            · exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩

private theorem versionOddFuncSite_local {p q : Program} {fi : FunId} {ps : List VReg}
    (hfi : p.funcs[fi]? = q.funcs[fi]?) :
    (versionOddFuncSite p fi ps = none ∧ versionOddFuncSite q fi ps = none) ∨
    ∃ G, versionOddFuncSite p fi ps = some { p with funcs := p.funcs.set! fi G } ∧
         versionOddFuncSite q fi ps = some { q with funcs := q.funcs.set! fi G } := by
  unfold versionOddFuncSite
  rw [← hfi]
  cases p.funcs[fi]? with
  | none => exact .inl ⟨rfl, rfl⟩
  | some F =>
      dsimp only
      split
      · exact .inr ⟨_, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩

private theorem versionOddFuncSimplifies_eq_of_iface {p q : Program} {fi : FunId}
    (hif : ProgIfaceEq p q) (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size)
    (ps : List VReg) :
    versionOddFuncSimplifies q.funcs fi ps = versionOddFuncSimplifies p.funcs fi ps := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hif0 : ProgIfaceEq { funcs := p.funcs, main := 0 } { funcs := q.funcs, main := 0 } := hif
  unfold versionOddFuncSimplifies
  dsimp only
  rcases versionOddFuncSite_local (p := { funcs := p.funcs, main := 0 })
      (q := { funcs := q.funcs, main := 0 }) (fi := fi) (ps := ps) hfi with ⟨h1, h2⟩ | ⟨G0, h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    dsimp only
    have hifG := progIfaceEq_set!_both hif0 fi G0
    have hfiG : (p.funcs.set! fi G0)[fi]? = (q.funcs.set! fi G0)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G1, h1p, h1q⟩ := runLocalAtWithSums_nil_local hifG hfiG
      (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h1p, h1q]; simp only [set!_set!_same]
    have hfiG1 : (p.funcs.set! fi G1)[fi]? = (q.funcs.set! fi G1)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G2, h2p, h2q⟩ := mergeJumpOnlyAt_local (progIfaceEq_set!_both hif0 fi G1) hfiG1
      (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h2p, h2q]; simp only [set!_set!_same]
    obtain ⟨G3, h3p, h3q⟩ := runLocalAtWithSums_nil_local hif0 hfi hltp
    rw [h3p, h3q]
    have hfiG3 : (p.funcs.set! fi G3)[fi]? = (q.funcs.set! fi G3)[fi]? := by
      simp [Array.set!_eq_setIfInBounds, hltp, hltq]
    obtain ⟨G4, h4p, h4q⟩ := mergeJumpOnlyAt_local (progIfaceEq_set!_both hif0 fi G3) hfiG3
      (by simp [Array.set!_eq_setIfInBounds, hltp])
    rw [h4p, h4q]; simp only [set!_set!_same]
    have hc1 : hotCostAt { funcs := q.funcs.set! fi G2, main := 0 } fi =
        hotCostAt { funcs := p.funcs.set! fi G2, main := 0 } fi :=
      hotCostAt_eq_of_getElem? (by simp [Array.set!_eq_setIfInBounds, hltp, hltq])
    have hc2 : hotCostAt { funcs := q.funcs.set! fi G4, main := 0 } fi =
        hotCostAt { funcs := p.funcs.set! fi G4, main := 0 } fi :=
      hotCostAt_eq_of_getElem? (by simp [Array.set!_eq_setIfInBounds, hltp, hltq])
    rw [hc1, hc2]

private def versionOddFuncStep (p : Program) (fi : FunId) (oddParams : List VReg) : Program :=
  let (p1, ch) := acceptFuncStep p fi (versionOddFuncSite p fi oddParams)
  if ch then mergeJumpAt (runLocalAt p1 fi) fi else p

private def versionOddFuncStepWithSums (p : Program) (sums : Array (Option CallSummary))
    (fi : FunId) (oddParams : List VReg) : Program × Array (Option CallSummary) :=
  let (p1, ch) := acceptFuncStep p fi (versionOddFuncSite p fi oddParams)
  if ch then cleanupAtWithSums p p1 sums fi else (p, sums)

private theorem versionOddFuncStepWithSums_eq (p : Program) (fi : FunId) (oddParams : List VReg) :
    versionOddFuncStepWithSums p (localSums p) fi oddParams =
      (versionOddFuncStep p fi oddParams, localSums (versionOddFuncStep p fi oddParams)) := by
  unfold versionOddFuncStepWithSums versionOddFuncStep
  dsimp only
  split
  · exact cleanupAtWithSums_eq (onlyChangedAt_acceptFuncStep fun _ h => onlyChangedAt_versionOddFuncSite h)
  · rfl

private theorem versionOddFuncStep_local (p q : Program) (fi : FunId) (oddParams : List VReg)
    (hif : ProgIfaceEq p q) (hsum : SumEnvEqAt fi p q)
    (hfi : p.funcs[fi]? = q.funcs[fi]?) (hltp : fi < p.funcs.size) :
    ∃ G, versionOddFuncStep p fi oddParams = { p with funcs := p.funcs.set! fi G } ∧
         versionOddFuncStep q fi oddParams = { q with funcs := q.funcs.set! fi G } := by
  have hltq : fi < q.funcs.size := hif.1 ▸ hltp
  have hp : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  have hq : q.funcs[fi]? = some p.funcs[fi] := hfi ▸ hp
  unfold versionOddFuncStep
  obtain ⟨G0, ch, h1p, h1q⟩ := acceptFuncStep_local hif hfi hltp (versionOddFuncSite_local hfi)
  rw [h1p, h1q]
  dsimp only
  cases ch with
  | false => exact ⟨p.funcs[fi], (prog_set!_self p hp).symm, (prog_set!_self q hq).symm⟩
  | true => exact cleanup_local G0 hif hsum hltp

private theorem onlyChangedAt_versionOddFuncStep (p : Program) (fi : FunId) (oddParams : List VReg) :
    OnlyChangedAt p (versionOddFuncStep p fi oddParams) fi := by
  unfold versionOddFuncStep
  dsimp only
  split
  · have h1 := onlyChangedAt_acceptFuncStep (p := p) (fi := fi) (q? := versionOddFuncSite p fi oddParams)
      fun _ h => onlyChangedAt_versionOddFuncSite h
    exact onlyChangedAt_trans (onlyChangedAt_trans h1 (onlyChangedAt_runLocalAt _ fi))
      (onlyChangedAt_mergeJumpAt _ fi)
  · exact onlyChangedAt_refl p fi

private theorem findVersionOddFuncSiteWithMap_eq_of_mapEq (evenMap : Src.NatMap Src.NatSet)
    (q : Program) (hevm : ∀ f idx, evenImmMapHas evenMap f idx = callPassesEvenImm q f idx)
    (fi : FunId) (F : Func) :
    findVersionOddFuncSiteWithMap evenMap fi F = findVersionOddFuncSiteIn q fi F := by
  rw [← findVersionOddFuncSiteWithMap_eq q fi F]
  unfold findVersionOddFuncSiteWithMap
  cases findVersionOddFuncSite F with
  | none => rfl
  | some ps =>
      dsimp only
      have hfilt : ps.filter (fun r =>
          match (F.params.zipIdx.find? (·.1 == r)).map (·.2) with
          | some i => !evenImmMapHas evenMap fi i
          | none => true) =
        ps.filter (fun r =>
          match (F.params.zipIdx.find? (·.1 == r)).map (·.2) with
          | some i => !evenImmMapHas (evenImmArgsMap q.funcs) fi i
          | none => true) := by
        apply List.filter_congr
        intro r _
        cases (F.params.zipIdx.find? (·.1 == r)).map (·.2) with
        | none => rfl
        | some i => dsimp only; rw [hevm fi i, ← evenImmMapHas_eq_callPassesEvenImm q fi i]
      have hbody : ∀ (ps1 ps2 : List VReg), ps1 = ps2 →
          (if ps1.length == ps.length then some ps
           else if ps1.isEmpty then none
           else if versionOddFuncOk F ps1 (nextFreshVReg F) then some ps1
           else none) =
          (if ps2.length == ps.length then some ps
           else if ps2.isEmpty then none
           else if versionOddFuncOk F ps2 (nextFreshVReg F) then some ps2
           else none) := by
        intro _ _ h; rw [h]
      exact hbody _ _ hfilt

private theorem findVersionOddFuncSiteIn_eq_of_evenMapEq {p q : Program}
    (hev : EvenMapEq p q) (fi : FunId) (F : Func) :
    findVersionOddFuncSiteIn q fi F = findVersionOddFuncSiteIn p fi F := by
  rw [← findVersionOddFuncSiteWithMap_eq p fi F]
  exact (findVersionOddFuncSiteWithMap_eq_of_mapEq (evenImmArgsMap p.funcs) q
    (fun f idx => (evenImmMapHas_eq_callPassesEvenImm p f idx).trans (hev f idx)) fi F).symm

private theorem evenMapEq_of_onlyChangedAt {p q : Program} {fi : FunId} {F G : Func}
    (hoc : OnlyChangedAt p q fi) (hp : p.funcs[fi]? = some F) (hq : q.funcs[fi]? = some G)
    (hcalls : funcEvenImmCalls G = funcEvenImmCalls F) :
    EvenMapEq p q := by
  have hqset : q = { p with funcs := p.funcs.set! fi G, main := q.main } := by
    cases p with
    | mk pf pm =>
      cases q with
      | mk qf qm =>
        dsimp only at hoc hp hq ⊢
        congr 1
        apply Array.ext
        · simp [Array.set!_eq_setIfInBounds, hoc.1]
        · intro j hj1 hj2
          have hget : qf[j]? = (pf.set! fi G)[j]? := by
            by_cases hji : j = fi
            · subst hji
              have hlt : j < pf.size := hoc.1 ▸ hj1
              rw [hq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
            · rw [← hoc.2 j hji, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
          rw [Array.getElem?_eq_getElem hj1, Array.getElem?_eq_getElem hj2] at hget
          exact Option.some.inj hget
  intro f idx
  have h1 := evenMapEq_set! (evenMapEq_refl p) fi hp hcalls f idx
  rw [hqset]
  exact h1

private theorem evenMapEq_of_onlyChangedAt_sameSet {p q : Program} {fi : FunId} {F G : Func}
    (hoc : OnlyChangedAt p q fi) (hp : p.funcs[fi]? = some F) (hq : q.funcs[fi]? = some G)
    (hcalls : funcEvenImmCallsSameSet F G = true) :
    EvenMapEq p q := by
  have hqset : q = { p with funcs := p.funcs.set! fi G, main := q.main } := by
    cases p with
    | mk pf pm =>
      cases q with
      | mk qf qm =>
        dsimp only at hoc hp hq ⊢
        congr 1
        apply Array.ext
        · simp [Array.set!_eq_setIfInBounds, hoc.1]
        · intro j hj1 hj2
          have hget : qf[j]? = (pf.set! fi G)[j]? := by
            by_cases hji : j = fi
            · subst hji
              have hlt : j < pf.size := hoc.1 ▸ hj1
              rw [hq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hlt]
            · rw [← hoc.2 j hji, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [Ne.symm hji]
          rw [Array.getElem?_eq_getElem hj1, Array.getElem?_eq_getElem hj2] at hget
          exact Option.some.inj hget
  intro f idx
  have h1 := evenMapEq_set!_sameSet (evenMapEq_refl p) fi hp hcalls f idx
  rw [hqset]
  exact h1

/-- O(F) zero-recompute replay for `versionOddFuncLoopParWithSums`, maintaining `evenMap`
(eliminating `O(F^2)` `callPassesEvenImm` even at `workers = 1`) and `SumTrack` (keeping
large closures `SumsOverCap` 100% cache-hot across every versioned odd-dispatch function). -/
private def versionOddFuncReplay (p : Program) (initDone : Src.NatSet)
    (siteArr : Array (Option (List Lir.VReg))) (spec : Array (Option Func)) :
    Nat → Src.NatSet → List FunId → Program → Array (Option CallSummary) →
    Src.NatMap Src.NatSet → SumTrack → Bool → Bool →
    Program × Array (Option CallSummary)
  | _, _, [], q, sums, _, _, _, _ => (q, sums)
  | 0, _, _ :: _, q, sums, _, _, _, _ => (q, sums)
  | fuel + 1, doneFns, fi :: rest, q, sums, evenMap, st, ifaceClean, evenClean =>
      if doneFns.contains fi then
        versionOddFuncReplay p initDone siteArr spec (fuel + 1) doneFns rest q sums evenMap st ifaceClean evenClean
      else match q.funcs[fi]? with
      | none =>
          versionOddFuncReplay p initDone siteArr spec (fuel + 1) doneFns rest q sums evenMap st ifaceClean evenClean
      | some F =>
          let sameAsP := decide (fi < p.funcs.size) && (some F == p.funcs[fi]?)
          let useSiteCache := evenClean && ifaceClean && sameAsP && !initDone.contains fi
          let cached? : Option (Option (List Lir.VReg)) := if useSiteCache then siteArr[fi]? else none
          match cached? with
          | some none =>
              versionOddFuncReplay p initDone siteArr spec (fuel + 1) doneFns rest q sums evenMap st ifaceClean evenClean
          | some (some oddParams) =>
              if st.isClean then
                match spec[fi]? with
                | some (some G) =>
                    let q' : Program := { q with funcs := q.funcs.set! fi G }
                    let ifOk := G == F || funcIfaceEqB F G
                    let st' := st.step F G
                    let evOk := (G == F) || funcEvenImmCallsSameSet F G
                    let sums' := if st'.isClean then sums else localSums q'
                    let evenMap' := if evOk then evenMap else evenImmArgsMap q'.funcs
                    versionOddFuncReplay p initDone siteArr spec fuel (doneFns.insert fi) rest q' sums'
                      evenMap' st' ifOk evOk
                | _ =>
                    let (q', sums') := versionOddFuncStepWithSums q sums fi oddParams
                    let evOk := match q'.funcs[fi]? with
                      | some G => (G == F) || funcEvenImmCallsSameSet F G
                      | none => false
                    let evenMap' := if evOk then evenMap else evenImmArgsMap q'.funcs
                    versionOddFuncReplay p initDone siteArr spec fuel (doneFns.insert fi) rest q' sums'
                      evenMap' SumTrack.dirty false false
              else
                let (q', sums') := versionOddFuncStepWithSums q sums fi oddParams
                let evOk := match q'.funcs[fi]? with
                  | some G => (G == F) || funcEvenImmCallsSameSet F G
                  | none => false
                let evenMap' := if evOk then evenMap else evenImmArgsMap q'.funcs
                versionOddFuncReplay p initDone siteArr spec fuel (doneFns.insert fi) rest q' sums'
                  evenMap' SumTrack.dirty false false
          | none =>
              match findVersionOddFuncSiteWithMap evenMap fi F with
              | none =>
                  versionOddFuncReplay p initDone siteArr spec (fuel + 1) doneFns rest q sums evenMap st ifaceClean evenClean
              | some oddParams =>
                  if versionOddFuncSimplifies q.funcs fi oddParams then
                    let (q', sums') := versionOddFuncStepWithSums q sums fi oddParams
                    let evOk := match q'.funcs[fi]? with
                      | some G => (G == F) || funcEvenImmCallsSameSet F G
                      | none => false
                    let evenMap' := if evOk then evenMap else evenImmArgsMap q'.funcs
                    versionOddFuncReplay p initDone siteArr spec fuel (doneFns.insert fi) rest q' sums'
                      evenMap' SumTrack.dirty false false
                  else
                    versionOddFuncReplay p initDone siteArr spec (fuel + 1) doneFns rest q sums evenMap st ifaceClean evenClean

private def ValidVofSiteArr (p : Program) (initDone : Src.NatSet)
    (siteArr : Array (Option (List Lir.VReg))) : Prop :=
  ∀ fi s?, initDone.contains fi = false → siteArr[fi]? = some s? →
    s? = match p.funcs[fi]? with
      | none => none
      | some F =>
          match findVersionOddFuncSiteIn p fi F with
          | none => none
          | some ps => if versionOddFuncSimplifies p.funcs fi ps then some ps else none

private def ValidVofSpec (p : Program) (spec : Array (Option Func)) : Prop :=
  ∀ fi G, spec[fi]? = some (some G) →
    ∀ F ps, p.funcs[fi]? = some F → findVersionOddFuncSiteIn p fi F = some ps →
      versionOddFuncSimplifies p.funcs fi ps = true →
      (versionOddFuncStep p fi ps).funcs[fi]? = some G

private theorem versionOddFuncReplay_eq (p : Program) (initDone : Src.NatSet)
    (siteArr : Array (Option (List Lir.VReg))) (spec : Array (Option Func))
    (hsite : ValidVofSiteArr p initDone siteArr) (hspec : ValidVofSpec p spec) :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (q : Program)
      (sums : Array (Option CallSummary)) (evenMap : Src.NatMap Src.NatSet)
      (st : SumTrack) (ifaceClean evenClean : Bool),
      sums = localSums q →
      (∀ f idx, evenImmMapHas evenMap f idx = callPassesEvenImm q f idx) →
      SumTrack.Valid p q st →
      (ifaceClean = true → ProgIfaceEq p q) →
      (evenClean = true → EvenMapEq p q) →
      versionOddFuncReplay p initDone siteArr spec fuel doneFns order q sums evenMap
          st ifaceClean evenClean =
        (versionOddFuncOrderLoop fuel doneFns order q,
         localSums (versionOddFuncOrderLoop fuel doneFns order q))
  | _, _, [], _, _, _, _, _, _, hsq, _, _, _, _ => Prod.ext rfl hsq
  | 0, _, _ :: _, _, _, _, _, _, _, hsq, _, _, _, _ => Prod.ext rfl hsq
  | fuel + 1, doneFns, fi :: rest, q, sums, evenMap, st, ifaceClean, evenClean,
      hsq, hevm, hst, hif, hev => by
      subst hsq
      unfold versionOddFuncReplay versionOddFuncOrderLoop
      split
      · exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec (fuel + 1) doneFns rest q
          (localSums q) evenMap st ifaceClean evenClean rfl hevm hst hif hev
      · cases hqfi : q.funcs[fi]? with
        | none =>
            exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec (fuel + 1) doneFns rest q
              (localSums q) evenMap st ifaceClean evenClean rfl hevm hst hif hev
        | some F =>
            dsimp only
            have hstepFallback : ∀ oddParams f idx,
                evenImmMapHas (if (match (versionOddFuncStep q fi oddParams).funcs[fi]? with
                    | some G => (G == F) || funcEvenImmCallsSameSet F G
                    | none => false) then evenMap
                  else evenImmArgsMap (versionOddFuncStep q fi oddParams).funcs) f idx =
                callPassesEvenImm (versionOddFuncStep q fi oddParams) f idx := by
              intro oddParams f idx
              cases hq' : (versionOddFuncStep q fi oddParams).funcs[fi]? with
              | none =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact evenImmMapHas_eq_callPassesEvenImm _ f idx
              | some G =>
                  dsimp only
                  split
                  · rename_i hok
                    simp only [Bool.or_eq_true, beq_iff_eq] at hok
                    rcases hok with rfl | hc
                    · have heq := evenMapEq_of_onlyChangedAt (onlyChangedAt_versionOddFuncStep q fi oddParams) hqfi hq' rfl
                      exact (hevm f idx).trans (heq f idx)
                    · have heq := evenMapEq_of_onlyChangedAt_sameSet (onlyChangedAt_versionOddFuncStep q fi oddParams) hqfi hq' hc
                      exact (hevm f idx).trans (heq f idx)
                  · exact evenImmMapHas_eq_callPassesEvenImm _ f idx
            have hstepEq : ∀ oddParams,
                (if (acceptFuncStep q fi (versionOddFuncSite q fi oddParams)).2 = true then
                   versionOddFuncOrderLoop fuel (doneFns.insert fi) rest
                     (mergeJumpAt (runLocalAt (acceptFuncStep q fi (versionOddFuncSite q fi oddParams)).1 fi) fi)
                 else versionOddFuncOrderLoop fuel (doneFns.insert fi) rest q) =
                versionOddFuncOrderLoop fuel (doneFns.insert fi) rest (versionOddFuncStep q fi oddParams) := by
              intro oddParams; unfold versionOddFuncStep; dsimp only; split <;> rfl
            by_cases huse : (evenClean && ifaceClean &&
                (decide (fi < p.funcs.size) && (some F == p.funcs[fi]?)) &&
                !initDone.contains fi) = true
            · simp only [huse, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at huse
              obtain ⟨⟨⟨he, hi⟩, hltp, hpfEq⟩, hnd⟩ := huse
              have hpf : p.funcs[fi]? = some F := hpfEq.symm
              have hfi' : p.funcs[fi]? = q.funcs[fi]? := hpf.trans hqfi.symm
              have hifP := hif hi
              have hevP := hev he
              cases hsa : siteArr[fi]? with
              | none =>
                  dsimp only
                  rw [findVersionOddFuncSiteWithMap_eq_of_mapEq evenMap q hevm fi F]
                  cases findVersionOddFuncSiteIn q fi F with
                  | none =>
                      exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec (fuel + 1)
                        doneFns rest q (localSums q) evenMap st ifaceClean evenClean rfl hevm hst hif hev
                  | some oddParams =>
                      dsimp only
                      split
                      · rw [versionOddFuncStepWithSums_eq, hstepEq]
                        dsimp only
                        exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec fuel
                          (doneFns.insert fi) rest _ _ _ SumTrack.dirty false false rfl
                          (hstepFallback oddParams) (SumTrack.valid_dirty p _) (fun h => by cases h) (fun h => by cases h)
                      · exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec (fuel + 1)
                          doneFns rest q (localSums q) evenMap st ifaceClean evenClean rfl hevm hst hif hev
              | some s? =>
                  have hsEq := hsite fi s? hnd hsa
                  rw [hpf] at hsEq
                  dsimp only at hsEq
                  cases s? with
                  | none =>
                      dsimp only
                      rw [findVersionOddFuncSiteIn_eq_of_evenMapEq hevP fi F]
                      cases hfs : findVersionOddFuncSiteIn p fi F with
                      | none =>
                          exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec (fuel + 1)
                            doneFns rest q (localSums q) evenMap st ifaceClean evenClean rfl hevm hst hif hev
                      | some oddParams =>
                          rw [hfs] at hsEq
                          dsimp only at hsEq ⊢
                          rw [versionOddFuncSimplifies_eq_of_iface hifP hfi' hltp oddParams]
                          cases hsimp : versionOddFuncSimplifies p.funcs fi oddParams with
                          | true => rw [hsimp] at hsEq; simp at hsEq
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec (fuel + 1)
                                doneFns rest q (localSums q) evenMap st ifaceClean evenClean rfl hevm hst hif hev
                  | some oddParams =>
                      dsimp only
                      have hmatch : findVersionOddFuncSiteIn p fi F = some oddParams ∧
                          versionOddFuncSimplifies p.funcs fi oddParams = true := by
                        cases hfs : findVersionOddFuncSiteIn p fi F with
                        | none => rw [hfs] at hsEq; cases hsEq
                        | some ps0 =>
                            rw [hfs] at hsEq; dsimp only at hsEq
                            cases hsimp : versionOddFuncSimplifies p.funcs fi ps0 with
                            | false => rw [hsimp] at hsEq; simp at hsEq
                            | true =>
                                rw [hsimp] at hsEq; simp only [↓reduceIte, Option.some.injEq] at hsEq
                                subst hsEq; exact ⟨rfl, hsimp⟩
                      rw [findVersionOddFuncSiteIn_eq_of_evenMapEq hevP fi F, hmatch.1]
                      dsimp only
                      rw [versionOddFuncSimplifies_eq_of_iface hifP hfi' hltp oddParams, hmatch.2]
                      simp only [↓reduceIte]
                      rw [hstepEq]
                      cases hsC : st.isClean with
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [versionOddFuncStepWithSums_eq]
                          dsimp only
                          exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec fuel
                            (doneFns.insert fi) rest _ _ _ SumTrack.dirty false false rfl
                            (hstepFallback oddParams) (SumTrack.valid_dirty p _) (fun h => by cases h) (fun h => by cases h)
                      | true =>
                          simp only [↓reduceIte]
                          cases hsp : spec[fi]? with
                          | none =>
                              rw [versionOddFuncStepWithSums_eq]
                              dsimp only
                              exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec fuel
                                (doneFns.insert fi) rest _ _ _ SumTrack.dirty false false rfl
                                (hstepFallback oddParams) (SumTrack.valid_dirty p _) (fun h => by cases h) (fun h => by cases h)
                          | some o =>
                              cases o with
                              | none =>
                                  rw [versionOddFuncStepWithSums_eq]
                                  dsimp only
                                  exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec fuel
                                    (doneFns.insert fi) rest _ _ _ SumTrack.dirty false false rfl
                                    (hstepFallback oddParams) (SumTrack.valid_dirty p _) (fun h => by cases h) (fun h => by cases h)
                              | some G =>
                                  have hsumP := SumTrack.sumEnvEq_of_clean hst hsC
                                  obtain ⟨G', hGp, hGq⟩ := versionOddFuncStep_local p q fi oddParams hifP (sumEnvEqAt_of_sumEnvEq hsumP fi) hfi' hltp
                                  have hGeq : G' = G := by
                                    have h1 := hspec fi G hsp F oddParams hpf hmatch.1 hmatch.2
                                    rw [hGp] at h1
                                    have h2 : (p.funcs.set! fi G')[fi]? = some G' := by
                                      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hltp]
                                    rw [h2] at h1
                                    exact Option.some.inj h1
                                  rw [hGeq] at hGq
                                  rw [hGq]
                                  have hst' : SumTrack.Valid p { q with funcs := q.funcs.set! fi G } (st.step F G) :=
                                    SumTrack.valid_step hst hqfi
                                  have hevStep : ∀ (hevOk : ((G == F) || funcEvenImmCallsSameSet F G) = true),
                                      EvenMapEq p { q with funcs := q.funcs.set! fi G } := by
                                    intro hevOk
                                    simp only [Bool.or_eq_true, beq_iff_eq] at hevOk
                                    rcases hevOk with rfl | hc
                                    · rw [prog_set!_self q hqfi]; exact hevP
                                    · exact evenMapEq_set!_sameSet hevP fi hqfi hc
                                  apply versionOddFuncReplay_eq p initDone siteArr spec hsite hspec fuel
                                    (doneFns.insert fi) rest _ _ _ (st.step F G) _ _
                                  · split
                                    · rename_i hok
                                      rw [← localSums_eq_of_sumEnvEq hsumP,
                                          localSums_eq_of_sumEnvEq (SumTrack.sumEnvEq_of_clean hst' hok)]
                                    · rfl
                                  · intro f idx
                                    split
                                    · rename_i hok
                                      exact (hevm f idx).trans ((hevP f idx).symm.trans (hevStep hok f idx))
                                    · exact evenImmMapHas_eq_callPassesEvenImm { q with funcs := q.funcs.set! fi G } f idx
                                  · exact hst'
                                  · intro hifb
                                    simp only [Bool.or_eq_true, beq_iff_eq] at hifb
                                    rcases hifb with rfl | hfb
                                    · exact progIfaceEq_set! hifP fi hqfi ⟨rfl, rfl, rfl⟩
                                    · exact progIfaceEq_set! hifP fi hqfi (funcIfaceEq_of_bool hfb)
                                  · exact hevStep
            · have huseF : (evenClean && ifaceClean &&
                  (decide (fi < p.funcs.size) && (some F == p.funcs[fi]?)) &&
                  !initDone.contains fi) = false := Bool.eq_false_iff.mpr huse
              simp only [huseF, Bool.false_eq_true, ↓reduceIte]
              rw [findVersionOddFuncSiteWithMap_eq_of_mapEq evenMap q hevm fi F]
              cases findVersionOddFuncSiteIn q fi F with
              | none =>
                  exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec (fuel + 1)
                    doneFns rest q (localSums q) evenMap st ifaceClean evenClean rfl hevm hst hif hev
              | some oddParams =>
                  dsimp only
                  split
                  · rw [versionOddFuncStepWithSums_eq, hstepEq]
                    dsimp only
                    exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec fuel
                      (doneFns.insert fi) rest _ _ _ SumTrack.dirty false false rfl
                      (hstepFallback oddParams) (SumTrack.valid_dirty p _) (fun h => by cases h) (fun h => by cases h)
                  · exact versionOddFuncReplay_eq p initDone siteArr spec hsite hspec (fuel + 1)
                      doneFns rest q (localSums q) evenMap st ifaceClean evenClean rfl hevm hst hif hev

private theorem validVofSpec_foldl (p : Program)
    (ps : List (FunId × Option Func))
    (hp : ∀ x ∈ ps, ∀ G, x.2 = some G →
      ∀ F ops, p.funcs[x.1]? = some F → findVersionOddFuncSiteIn p x.1 F = some ops →
        versionOddFuncSimplifies p.funcs x.1 ops = true →
        (versionOddFuncStep p x.1 ops).funcs[x.1]? = some G)
    (init : Array (Option Func)) (hinit : ValidVofSpec p init) :
    ValidVofSpec p (ps.foldl (fun acc (fi, g?) =>
      match g? with | some G => acc.set! fi (some G) | none => acc) init) := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
      simp only [List.foldl_cons]
      have hrest := fun y hy => hp y (List.mem_cons_of_mem _ hy)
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

/-- Deterministic `workers`-way O(F) parallel `versionOddFuncLoop`:
1. Parallel `evenImmArgsMapPar` (eliminates `O(F^2)` `callPassesEvenImm` scan at ALL worker counts)
2. Parallel Phase 1 site discovery (`findVersionOddFuncSiteWithMap` + `versionOddFuncSimplifies`)
3. Parallel Phase 2 step computation on the `≤ fuel` matching sites
4. O(F) zero-recompute replay in exact `hotFuncOrder` order. -/
def versionOddFuncLoopParWithSums (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (sums : Array (Option CallSummary)) : Program × Array (Option CallSummary) :=
  let order := hotFuncOrder p.funcs
  let evenMap := evenImmArgsMapPar workers (funcWeight p) p.funcs
  if workers ≤ 1 || fuel == 0 || p.funcs.size ≤ 1 then
    versionOddFuncReplay p doneFns #[] #[] fuel doneFns order p sums evenMap SumTrack.dirty false false
  else
    let siteArr : Array (Option (List Lir.VReg)) :=
      parMapRangeWeighted workers (funcWeight p) p.funcs.size fun fi =>
        if doneFns.contains fi then none
        else match p.funcs[fi]? with
        | none => none
        | some F =>
            match findVersionOddFuncSiteWithMap evenMap fi F with
            | none => none
            | some ps => if versionOddFuncSimplifies p.funcs fi ps then some ps else none
    let fis : Array (FunId × List Lir.VReg) :=
      ((order.filterMap fun fi =>
        if doneFns.contains fi then none
        else match siteArr[fi]? with
        | some (some ps) => some (fi, ps)
        | _ => none).take fuel).toArray
    if fis.isEmpty then
      versionOddFuncReplay p doneFns siteArr #[] fuel doneFns order p sums evenMap (SumTrack.init p) true true
    else
      let computed : Array (FunId × Option Func) :=
        parMapRangeWeighted workers
          (fun k => match fis[k]? with | some (fi, _) => funcWeight p fi | none => 0)
          fis.size fun k =>
            match fis[k]? with
            | some (fi, ps) => (fi, (versionOddFuncStepWithSums p sums fi ps).1.funcs[fi]?)
            | none => (0, none)
      let spec : Array (Option Func) :=
        computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
          match g? with | some G => acc.set! fi (some G) | none => acc
      versionOddFuncReplay p doneFns siteArr spec fuel doneFns order p sums evenMap (SumTrack.init p) true true

theorem versionOddFuncLoopParWithSums_eq (workers fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    versionOddFuncLoopParWithSums workers fuel doneFns p (localSums p) =
      (versionOddFuncLoop fuel doneFns p, localSums (versionOddFuncLoop fuel doneFns p)) := by
  unfold versionOddFuncLoopParWithSums versionOddFuncLoop
  dsimp only
  have hevm : ∀ f idx, evenImmMapHas (evenImmArgsMapPar workers (funcWeight p) p.funcs) f idx =
      callPassesEvenImm p f idx := by
    intro f idx
    rw [evenImmArgsMapPar_eq, evenImmMapHas_eq_callPassesEvenImm]
  split
  · exact versionOddFuncReplay_eq p doneFns #[] #[]
      (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
      fuel doneFns (hotFuncOrder p.funcs) p (localSums p) _ SumTrack.dirty false false rfl hevm
      (SumTrack.valid_dirty p p) (fun h => by cases h) (fun h => by cases h)
  · let evenMap := evenImmArgsMapPar workers (funcWeight p) p.funcs
    let siteArr := parMapRangeWeighted workers (funcWeight p) p.funcs.size fun fi =>
      if doneFns.contains fi then none
      else match p.funcs[fi]? with
      | none => none
      | some F =>
          match findVersionOddFuncSiteWithMap evenMap fi F with
          | none => none
          | some ps => if versionOddFuncSimplifies p.funcs fi ps then some ps else none
    have hsiteArr : ValidVofSiteArr p doneFns siteArr := by
      intro fi s? hnd hget
      change (parMapRangeWeighted workers (funcWeight p) p.funcs.size fun fi =>
        if doneFns.contains fi then none
        else match p.funcs[fi]? with
        | none => none
        | some F =>
            match findVersionOddFuncSiteWithMap evenMap fi F with
            | none => none
            | some ps => if versionOddFuncSimplifies p.funcs fi ps then some ps else none)[fi]? = some s? at hget
      rw [parMapRangeWeighted_eq] at hget
      have hlt : fi < p.funcs.size := by
        have h1 := (Array.getElem?_eq_some_iff.mp hget).1
        simp at h1; exact h1
      have hidx : ((List.range p.funcs.size).toArray.map fun fi =>
          if doneFns.contains fi then none
          else match p.funcs[fi]? with
          | none => none
          | some F =>
              match findVersionOddFuncSiteWithMap evenMap fi F with
              | none => none
              | some ps => if versionOddFuncSimplifies p.funcs fi ps then some ps else none)[fi]? =
          some (if doneFns.contains fi then none
          else match p.funcs[fi]? with
          | none => none
          | some F =>
              match findVersionOddFuncSiteWithMap evenMap fi F with
              | none => none
              | some ps => if versionOddFuncSimplifies p.funcs fi ps then some ps else none) := by
        simp [hlt]
      rw [hidx] at hget
      have h2 := Option.some.inj hget
      rw [hnd] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      rw [← h2]
      cases p.funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          rw [findVersionOddFuncSiteWithMap_eq_of_mapEq evenMap p hevm fi F]
    split
    · exact versionOddFuncReplay_eq p doneFns siteArr #[] hsiteArr (fun _ _ h => by cases h)
        fuel doneFns (hotFuncOrder p.funcs) p (localSums p) evenMap (SumTrack.init p) true true rfl hevm
        (SumTrack.valid_init p) (fun _ => progIfaceEq_refl p) (fun _ => evenMapEq_refl p)
    · let fis : Array (FunId × List Lir.VReg) :=
        (((hotFuncOrder p.funcs).filterMap fun fi =>
          if doneFns.contains fi then none
          else match siteArr[fi]? with
          | some (some ps) => some (fi, ps)
          | _ => none).take fuel).toArray
      let computed := parMapRangeWeighted workers
        (fun k => match fis[k]? with | some (fi, _) => funcWeight p fi | none => 0)
        fis.size fun k =>
          match fis[k]? with
          | some (fi, ps) => (fi, (versionOddFuncStepWithSums p (localSums p) fi ps).1.funcs[fi]?)
          | none => (0, none)
      let spec := computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
        match g? with | some G => acc.set! fi (some G) | none => acc
      have hfisMem : ∀ (k : Nat) (fi : FunId) (ps : List Lir.VReg), fis[k]? = some (fi, ps) →
          doneFns.contains fi = false ∧ siteArr[fi]? = some (some ps) := by
        intro k fi ps hfk
        have hmem : (fi, ps) ∈ fis.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfk)
        have hmemTake : (fi, ps) ∈ ((hotFuncOrder p.funcs).filterMap fun fi =>
            if doneFns.contains fi then none
            else match siteArr[fi]? with
            | some (some ps) => some (fi, ps)
            | _ => none).take fuel := by simpa [fis] using hmem
        have hmemFilt := List.mem_of_mem_take hmemTake
        obtain ⟨fi', _, hmap⟩ := List.mem_filterMap.mp hmemFilt
        cases hd : doneFns.contains fi' with
        | true => simp [hd] at hmap
        | false =>
            simp only [hd, Bool.false_eq_true, ↓reduceIte] at hmap
            cases hsa : siteArr[fi']? with
            | none => rw [hsa] at hmap; cases hmap
            | some o =>
                cases o with
                | none => rw [hsa] at hmap; cases hmap
                | some ps' =>
                    rw [hsa] at hmap
                    rcases Prod.mk.inj (Option.some.inj hmap) with ⟨rfl, rfl⟩
                    exact ⟨hd, hsa⟩
      have hspec : ValidVofSpec p spec := by
        change ValidVofSpec p (computed.foldl (init := Array.replicate p.funcs.size none) fun acc (fi, g?) =>
          match g? with | some G => acc.set! fi (some G) | none => acc)
        rw [← Array.foldl_toList]
        apply validVofSpec_foldl p computed.toList _ _ (fun _ _ h => by
          rw [Array.getElem?_replicate] at h; split at h <;> cases h)
        intro x hx G hxG F ops hpf hfs hsimp
        have hx' : x ∈ ((List.range fis.size).toArray.map fun k =>
            match fis[k]? with
            | some (fi, ps) => (fi, (versionOddFuncStepWithSums p (localSums p) fi ps).1.funcs[fi]?)
            | none => (0, none)).toList := by
          simpa only [computed, parMapRangeWeighted_eq] using hx
        rw [Array.toList_map] at hx'
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx'
        cases hfk : fis[k]? with
        | none => simp [hfk] at hxG
        | some pair =>
            rcases pair with ⟨fi, ps0⟩
            rw [hfk] at hxG hpf hfs hsimp
            dsimp only at hxG hpf hfs hsimp ⊢
            obtain ⟨hnd, hsa⟩ := hfisMem k fi ps0 hfk
            have hs0 := hsiteArr fi (some ps0) hnd hsa
            rw [hpf] at hs0
            dsimp only at hs0
            rw [hfs] at hs0
            dsimp only at hs0
            rw [hsimp] at hs0
            simp only [↓reduceIte, Option.some.injEq] at hs0
            subst hs0
            rw [versionOddFuncStepWithSums_eq] at hxG
            exact hxG
      exact versionOddFuncReplay_eq p doneFns siteArr spec hsiteArr hspec
        fuel doneFns (hotFuncOrder p.funcs) p (localSums p) evenMap (SumTrack.init p) true true rfl hevm
        (SumTrack.valid_init p) (fun _ => progIfaceEq_refl p) (fun _ => evenMapEq_refl p)

/-! ## Parallel `loopStages`, `postLoopStages`, and Full `runPar` (`runPar_eq_run`) -/

/-- Parallel `loopStages`: `runLoopVersionPar` + 2-phase parallel `mergeJumpPassLoopPar`. -/
def loopStagesPar (workers : Nat) (p : Program) : Program :=
  let q := runLoopVersionPar workers p
  mergeJumpPassLoopPar workers mergeJumpPassFuel (sameFuncs p q) q

theorem loopStagesPar_eq (workers : Nat) (p : Program) :
    loopStagesPar workers p = loopStages p := by
  unfold loopStagesPar loopStages
  simp only [runLoopVersionPar_eq, mergeJumpPassLoopPar_eq]

/-- Alias for `loopStagesPar` (retained for API compatibility). -/
def loopStagesParFull (workers : Nat) (p : Program) : Program :=
  loopStagesPar workers p

theorem loopStagesParFull_eq (workers : Nat) (p : Program) :
    loopStagesParFull workers p = loopStages p :=
  loopStagesPar_eq workers p

@[inline] private def pipeS (ps : Program × Array (Option CallSummary))
    (f : Program → Array (Option CallSummary) → Program × Array (Option CallSummary)) :
    Program × Array (Option CallSummary) :=
  f ps.1 ps.2

private theorem pipeS_eq
    (f : Program → Array (Option CallSummary) → Program × Array (Option CallSummary))
    (g : Program → Program)
    {ps : Program × Array (Option CallSummary)} {p : Program}
    (hps : ps = (p, localSums p))
    (hfg : ∀ q, f q (localSums q) = (g q, localSums (g q))) :
    pipeS ps f = (g p, localSums (g p)) := by
  unfold pipeS; rw [hps]; exact hfg p

/-- Parallel `postLoopStages`: parallel `runStripMine4Par` + 2-phase parallel `unrollLoopParWithSums`
+ parallel `runStripMinePar` + 2-phase parallel `mergeJumpPassLoopPar`. -/
def postLoopStagesPar (workers : Nat) (unchanged : Src.NatSet) (p : Program) : Program :=
  let q0 := runStripMine4Par workers p
  let sums0 := localSums q0
  let (q1, _) := unrollLoopParWithSums workers postUnrollFuel
    (unionNatSets unchanged (diffFuncs p q0)) q0 sums0
  let q2 := runStripMinePar workers q1
  mergeJumpPassLoopPar workers mergeJumpPassFuel (sameFuncs p q2) q2

theorem postLoopStagesPar_eq (workers : Nat) (unchanged : Src.NatSet) (p : Program) :
    postLoopStagesPar workers unchanged p = postLoopStages unchanged p := by
  unfold postLoopStagesPar postLoopStages
  dsimp only
  rw [runStripMine4Par_eq, unrollLoopParWithSums_eq]
  dsimp only
  rw [runStripMinePar_eq, mergeJumpPassLoopPar_eq]

/-- Alias for `postLoopStagesPar` (retained for API compatibility). -/
def postLoopStagesParFull (workers : Nat) (unchanged : Src.NatSet) (p : Program) : Program :=
  postLoopStagesPar workers unchanged p

theorem postLoopStagesParFull_eq (workers : Nat) (unchanged : Src.NatSet) (p : Program) :
    postLoopStagesParFull workers unchanged p = postLoopStages unchanged p :=
  postLoopStagesPar_eq workers unchanged p

@[inline] private def mkSums (p : Program) : Program × Array (Option CallSummary) :=
  (p, localSums p)

private def runParPre (workers : Nat) (p : Program) (deny : CopyDeny) :
    Program × Array (Option CallSummary) :=
  let s1  := mkSums (runLocalPar workers p)
  let s1s := pipeS s1  (slowExitPassParWithSums workers (List.range p.funcs.size))
  let s1m := pipeS s1s (mergeJumpPassLoopParWithSums workers mergeJumpPassFuel .leaf)
  let s1v := pipeS s1m (versionOddFuncLoopParWithSums workers versionOddFuncFuel .leaf)
  let s2  := pipeS s1v (fun q sums => inlineTailOrderLoopWithSums deny tailInlineFuel .leaf (hotFuncOrder q.funcs) q sums)
  let s3  := pipeS s2  (fun q sums => inlineHelpersOrderLoopWithSums deny helperInlineFuel .leaf (hotFuncOrder q.funcs) q sums)
  let s3t := pipeS s3  (tailLoopPassParWithSums workers (List.range p.funcs.size))
  let s4  := pipeS s3t (versionOddLoopParWithSums workers versionOddFuel .leaf)
  let s5  := pipeS s4  (ifConvLoopParWithSums workers ifConvFuel .leaf)
  let s6  := pipeS s5  (inlineSelfLoopParWithSums workers selfInlineFuel .leaf .leaf)
  let s7  := pipeS s6  (unrollLoopParWithSums workers unrollFuel .leaf)
  pipeS s7 (sinkLoadPassLoopParWithSums workers sinkLoadPassFuel .leaf)

private def runPre (p : Program) (deny : CopyDeny) : Program :=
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
  sinkLoadPassLoop sinkLoadPassFuel .leaf p7

private theorem runParPre_eq (workers : Nat) (p : Program) (deny : CopyDeny) :
    runParPre workers p deny = (runPre p deny, localSums (runPre p deny)) := by
  have h1 : mkSums (runLocalPar workers p) = (runLocal p, localSums (runLocal p)) := by
    unfold mkSums; rw [runLocalPar_eq]
  have h1s := pipeS_eq
    (slowExitPassParWithSums workers (List.range p.funcs.size))
    (slowExitPass (List.range p.funcs.size)) h1
    (slowExitPassParWithSums_eq workers (List.range p.funcs.size))
  have h1m := pipeS_eq
    (mergeJumpPassLoopParWithSums workers mergeJumpPassFuel .leaf)
    (mergeJumpPassLoop mergeJumpPassFuel .leaf) h1s
    (mergeJumpPassLoopParWithSums_eq workers mergeJumpPassFuel .leaf)
  have h1v := pipeS_eq
    (versionOddFuncLoopParWithSums workers versionOddFuncFuel .leaf)
    (versionOddFuncLoop versionOddFuncFuel .leaf) h1m
    (versionOddFuncLoopParWithSums_eq workers versionOddFuncFuel .leaf)
  have h2 := pipeS_eq
    (fun q sums => inlineTailOrderLoopWithSums deny tailInlineFuel .leaf (hotFuncOrder q.funcs) q sums)
    (inlineTailLoop deny tailInlineFuel) h1v
    fun q => inlineTailOrderLoopWithSums_eq deny tailInlineFuel .leaf (hotFuncOrder q.funcs) q
  have h3 := pipeS_eq
    (fun q sums => inlineHelpersOrderLoopWithSums deny helperInlineFuel .leaf (hotFuncOrder q.funcs) q sums)
    (inlineHelpersLoop deny helperInlineFuel) h2
    fun q => inlineHelpersOrderLoopWithSums_eq deny helperInlineFuel .leaf (hotFuncOrder q.funcs) q
  have h3t := pipeS_eq
    (tailLoopPassParWithSums workers (List.range p.funcs.size))
    (tailLoopPass (List.range p.funcs.size)) h3
    (tailLoopPassParWithSums_eq workers (List.range p.funcs.size))
  have h4 := pipeS_eq
    (versionOddLoopParWithSums workers versionOddFuel .leaf)
    (versionOddLoop versionOddFuel .leaf) h3t
    (versionOddLoopParWithSums_eq workers versionOddFuel .leaf)
  have h5 := pipeS_eq
    (ifConvLoopParWithSums workers ifConvFuel .leaf)
    (ifConvLoop ifConvFuel .leaf) h4
    (ifConvLoopParWithSums_eq workers ifConvFuel .leaf)
  have h6 := pipeS_eq
    (inlineSelfLoopParWithSums workers selfInlineFuel .leaf .leaf)
    (inlineSelfLoop selfInlineFuel .leaf) h5
    (inlineSelfLoopParWithSums_eq workers selfInlineFuel .leaf .leaf)
  have h7 := pipeS_eq
    (unrollLoopParWithSums workers unrollFuel .leaf)
    (unrollLoop unrollFuel .leaf) h6
    (unrollLoopParWithSums_eq workers unrollFuel .leaf)
  have h8 := pipeS_eq
    (sinkLoadPassLoopParWithSums workers sinkLoadPassFuel .leaf)
    (sinkLoadPassLoop sinkLoadPassFuel .leaf) h7
    (sinkLoadPassLoopParWithSums_eq workers sinkLoadPassFuel .leaf)
  unfold runParPre runPre
  dsimp only
  exact h8

private theorem runParPre_fst_eq (workers : Nat) (p : Program) (deny : CopyDeny) :
    (runParPre workers p deny).1 = runPre p deny := by
  rw [runParPre_eq]

/-- Deterministic parallel per-function `Lir.Opt` driver (`B12b`):
optimizes functions across `workers` LPT-balanced worker tasks (matching `--workers N`)
for `runLocal`, `slowExitPass`, `mergeJumpPassLoop`, `versionOddFuncLoop`, `tailLoopPass`,
`versionOddLoop`, `ifConvLoop`, `inlineSelfLoop`, `unrollLoop`, `sinkLoadPassLoop`,
`runLoopVersion`, `stripMine4Program`, and `runStripMine`, threading cached call summaries
(`localSums` + O(1) `refreshSums`) and O(F) `evenImmArgsMapPar` across every stage while
preserving exact function order and bit-identical output (`runPar_eq_run`). -/
def runPar (workers : Nat) (p : Program) (deny : CopyDeny := .leaf) : Program :=
  let p8 := (runParPre workers p deny).1
  let p9 := loopStagesPar workers p8
  postLoopStagesPar workers (sameFuncs p8 p9) p9

/-- **Bit-identical determinism theorem (`runPar_eq_run`)**: for every worker count
`workers`, program `p`, and copy gate `deny`, `runPar workers p deny = run p deny`.
Consequently, every soundness theorem (`run_wellFormed`, `run_sim`, `run_refines`)
transfers immediately to `runPar` with zero changes to existing proofs. -/
theorem runPar_eq_run (workers : Nat) (p : Program) (deny : CopyDeny := .leaf) :
    runPar workers p deny = run p deny := by
  have hrun : run p deny =
      postLoopStages (sameFuncs (runPre p deny) (loopStages (runPre p deny)))
        (loopStages (runPre p deny)) := by
    unfold run runPre; rfl
  rw [hrun]
  unfold runPar
  dsimp only
  rw [runParPre_fst_eq, loopStagesPar_eq, postLoopStagesPar_eq]

end IxCC.Lir.Opt
