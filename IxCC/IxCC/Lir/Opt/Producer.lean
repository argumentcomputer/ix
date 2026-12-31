import IxCC.Lir.Opt.Driver
import IxCC.Lir.Opt.Tier

/-!
# The traced optimiser (`Lir.Opt.runTraced`)

The untrusted producer of an optimisation trace. It makes the same choices as the stages of
`Lir.Opt.run` (site finders, local tiers, plan inference, well-formedness gates and rollbacks)
and records each step it keeps. A proved site step is applied with `applyStep`, the function the
checker `replayTrace` runs; a validated replacement is applied as its patch (`FuncPatch.apply`),
so the program the producer returns is the one the checker rebuilds from the trace. Rolled-back
work leaves no steps.

Each stage returns its result together with the steps it took (a fresh array, appended by the
caller), so a rollback discards a local array and never copies the accumulated trace. Each run of
the local pipeline also records a `TierEntry` in the same array, so a rolled-back run's entry is
discarded with its steps; `runTracedReport` returns the entries beside the trace.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (FunId Label Func Program)

/-- What a stage records: a trace step, or a local-pipeline tier entry for the report. -/
inductive PStep where
  | step (s : Step)
  | tier (e : TierEntry)

instance : Coe Step PStep := ⟨.step⟩

def PStep.step? : PStep → Option Step
  | .step s => some s
  | .tier _ => none

def PStep.tier? : PStep → Option TierEntry
  | .step _ => none
  | .tier e => some e

/-- Steps recorded by a stage. -/
abbrev Steps := Array PStep

/-! ## Coding plans against earlier invariants -/

/-- Runs stating `child` against `parent`: maximal copies of contiguous parent ranges, items
where no parent item matches. `cur` is the copy being extended. -/
def encodeRuns {α : Type} [BEq α] (parent : Array α) : Option (Nat × Nat) → List α → List (Run α)
  | none, [] => []
  | some (s, n), [] => [.copy s n]
  | some (s, n), x :: xs =>
      if parent[s + n]? == some x then encodeRuns parent (some (s, n + 1)) xs
      else .copy s n :: match parent.findIdx? (· == x) with
        | some i => encodeRuns parent (some (i, 1)) xs
        | none => .lit x :: encodeRuns parent none xs
  | none, x :: xs =>
      match parent.findIdx? (· == x) with
      | some i => encodeRuns parent (some (i, 1)) xs
      | none => .lit x :: encodeRuns parent none xs

/-- `inv` stated against invariant `parent` of `done`. -/
def encodeInv (done : Array BlockInv) (parent : Option Nat) (inv : BlockInv) : InvCode :=
  let base : BlockInv := match parent with
    | some i => done[i]?.getD {}
    | none => {}
  { parent
    srcDef := encodeRuns base.srcDef.toArray none inv.srcDef
    tgtOf := encodeRuns base.tgtOf.toArray none inv.tgtOf
    srcEq := encodeRuns base.srcEq.toArray none inv.srcEq
    facts := encodeRuns base.facts.toArray none inv.facts
    memEq := encodeRuns base.memEq.toArray none inv.memEq }

/-- Number of runs of a coded invariant. -/
def InvCode.cost (c : InvCode) : Nat :=
  c.srcDef.length + c.tgtOf.length + c.srcEq.length + c.facts.length + c.memEq.length

/-- `inv` stated against whichever candidate parent (or none) needs the fewest runs. -/
def bestInv (done : Array BlockInv) (cands : List Nat) (inv : BlockInv) : InvCode :=
  cands.foldl (init := encodeInv done none inv) fun best i =>
    if i < done.size then
      let c := encodeInv done (some i) inv
      if c.cost < best.cost then c else best
    else best

/-- Code a block plan, its invariants numbered from `done.size`; each may be stated against the
invariant just before it or against `cands`. -/
def encodeBlock (done : Array BlockInv) (cands : List Nat) (bp : BlockPlan) :
    Array BlockInv × BlockCode :=
  let (done', codes) := (bp.entryInv :: bp.afterCalls).foldl (init := (done, (#[] : Array InvCode)))
    fun (d, cs) inv =>
      let cands' := if d.size = 0 then cands else (d.size - 1) :: cands
      (d.push inv, cs.push (bestInv d cands' inv))
  (done', { target := bp.target, invs := codes.toList })

/-- Code `pl` (a plan for source function `F`), stating each block's invariants against those of
its immediate dominator in `F`, and an extra block's against its source block's. -/
def encodePlan (F : Func) (pl : FuncPlan) : PlanCode :=
  let idom := F.idoms
  let spanOf (span : Array (Option (Nat × Nat))) (l : Label) : List Nat :=
    match span[l]? with
    | some (some (a, b)) => if a = b then [a] else [a, b]
    | _ => []
  let domCands (span : Array (Option (Nat × Nat))) (l : Label) : List Nat :=
    match idom[l]? with
    | some (some d) => spanOf span d
    | _ => []
  let (done, span, blocks) := (List.range pl.blocks.size).foldl
    (init := ((#[] : Array BlockInv), Array.replicate pl.blocks.size (none : Option (Nat × Nat)),
      (#[] : Array (Option BlockCode))))
    fun (done, span, out) l =>
      match pl.blocks[l]? with
      | some (some bp) =>
          let (done', bc) := encodeBlock done (domCands span l) bp
          (done', span.set! l (some (done.size, done'.size - 1)), out.push (some bc))
      | _ => (done, span, out.push none)
  let (_, extra) := pl.extra.foldl (init := (done, (#[] : Array (Label × BlockCode))))
    fun (done, out) (l, bp) =>
      let (done', bc) := encodeBlock done (spanOf span l ++ domCands span l) bp
      (done', out.push (l, bc))
  { blocks, extra := extra.toList }

/-! ## Coding availability maps against earlier rows -/

/-- `encodeRuns` for a register list, with `pos` giving a position in `parent` of each register
it holds, so a run boundary costs one lookup rather than a scan. -/
def encodeRegRuns (parent : Array VReg) (pos : Src.NatMap Nat) :
    Option (Nat × Nat) → List VReg → List (Run VReg)
  | none, [] => []
  | some (s, n), [] => [.copy s n]
  | some (s, n), x :: xs =>
      if parent[s + n]? == some x then encodeRegRuns parent pos (some (s, n + 1)) xs
      else .copy s n :: match pos.get? x with
        | some i => encodeRegRuns parent pos (some (i, 1)) xs
        | none => .lit x :: encodeRegRuns parent pos none xs
  | none, x :: xs =>
      match pos.get? x with
      | some i => encodeRegRuns parent pos (some (i, 1)) xs
      | none => .lit x :: encodeRegRuns parent pos none xs

/-- The position of each register of `l` (its last occurrence). -/
def regPositions (l : List VReg) : Src.NatMap Nat :=
  (l.foldl (fun (m, i) x => (m.insert x i, i + 1)) ((.leaf : Src.NatMap Nat), 0)).1

/-- The availability map `av` of `F` as rows, each stated against whichever of the row of its
immediate dominator, the row before it, or the empty list needs the fewest runs. -/
def encodeAvail (F : Func) (av : Array (List VReg)) : List AvailRow :=
  let idom := F.idoms
  let (_, out) := av.toList.foldl
    (init := ((#[] : Array (Array VReg × Src.NatMap Nat)), (#[] : Array AvailRow)))
    fun (done, out) l =>
      let u := done.size
      let lit : AvailRow := { runs := l.map .lit }
      let cands : List Nat :=
        (match idom[u]? with
         | some (some d) => if d < u then [d] else []
         | _ => []) ++ (if 0 < u then [u - 1] else [])
      let best := cands.foldl (init := lit) fun best i =>
        match done[i]? with
        | none => best
        | some (par, pos) =>
            let r : AvailRow := { parent := some i, runs := encodeRegRuns par pos none l }
            if r.runs.length < best.runs.length then r else best
      (done.push (l.toArray, regPositions l), out.push best)
  out.toList

/-- Replace function `fi` (currently `F`) by the validated `G` under `pl`, as its patch, with
the plan coded so that it expands to `pl` within `planListBound`; `none` if it cannot be. -/
def setChecked (p : Program) (fi : FunId) (F G : Func) (pl : FuncPlan) : Option (Program × Step) :=
  let pt := FuncPatch.diff F G
  let G' := pt.apply F
  let bound := planListBound F G'
  let pc? : Option PlanCode :=
    let enc := encodePlan F pl
    if enc.expand bound == some pl then some enc
    else
      let lit := PlanCode.literal pl
      if lit.expand bound == some pl then some lit else none
  pc?.map fun pc => ({ p with funcs := p.funcs.set! fi G' }, .check fi pt pc)

/-- Replace `fi` (currently `F`) by `G`, validated under `pl`, kept if `fi` stays well formed. -/
def keepChecked (p : Program) (fi : FunId) (F G : Func) (pl : FuncPlan) : Option (Program × Step) :=
  if !(G.checkShape p fi).toBool || !(G.checkSsa fi).toBool then none
  else match setChecked p fi F G pl with
  | some (cand, s) => if checkFuncWf cand fi then some (cand, s) else none
  | none => none

/-- `runLocalAt` with its step (reusing `Driver.localSums`). -/
def localAtT (p : Program) (fi : FunId) : Program × Steps :=
  match p.funcs[fi]? with
  | none => (p, #[])
  | some F =>
      match tierEntry fi F (localSums p) with
      | (e, some (G, some pl)) =>
          match keepChecked p fi F G pl with
          | some (cand, s) => (cand, #[.tier { e with applied := true }, .step s])
          | none => (p, #[.tier e])
      | (e, _) => (p, #[.tier e])

/-- A validated replacement of `fi` by `G` whose plan is inferred, kept if it checks and leaves
`fi` well formed. -/
def inferredAtT (p : Program) (fi : FunId) (F G : Func) : Program × Steps :=
  if !(G.checkShape p fi).toBool || !(G.checkSsa fi).toBool then (p, #[])
  else
    let pl := inferFuncPlan F G
    if checkFuncWithPlan F G pl then
      match setChecked p fi F G pl with
      | some (cand, s) => if checkFuncWf cand fi then (cand, #[.step s]) else (p, #[])
      | none => (p, #[])
    else (p, #[])

/-- `runCompactAt` with its step. -/
def compactAtT (p : Program) (fi : FunId) : Program × Steps :=
  match p.funcs[fi]? with
  | none => (p, #[])
  | some F =>
      if F.defBound ≤ 4096 then (p, #[])
      else
        let (G, pl) := compactFuncWithPlan F
        if G == F then (p, #[])
        else if !(G.checkShape p fi).toBool || !(G.checkSsa fi).toBool then (p, #[])
        else if checkFuncWithPlan F G pl then
          match setChecked p fi F G pl with
          | some (cand, s) => if checkFuncWf cand fi then (cand, #[.step s]) else (p, #[])
          | none => (p, #[])
        else (p, #[])

/-- `runPruneAt` with its step. -/
def pruneAtT (p : Program) (fi : FunId) : Program × Steps :=
  match p.funcs[fi]? with
  | none => (p, #[])
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then (p, #[])
      else
        let G := pruneUnreachable F
        if G == F then (p, #[]) else inferredAtT p fi F G

/-- A proved site step at function `fi`, kept if it applies and leaves `fi` well formed. -/
def siteAtT (p : Program) (fi : FunId) (s : Step) : Option Program :=
  match applyStep p s with
  | none => none
  | some q => if checkFuncWf q fi then some q else none

/-- `mergeJumpFuncLoop` with its steps, appended to `acc`. -/
def mergeJumpFuncLoopT : Nat → Program → FunId → Steps → Program × Steps
  | 0, p, _, acc => (p, acc)
  | fuel + 1, p, fi, acc =>
      match p.funcs[fi]? with
      | none => (p, acc)
      | some F =>
          match findMergeJumpSiteDriver F with
          | none => (p, acc)
          | some (a, b) =>
              match applyStep p (.mergeJump fi a b) with
              | none => (p, acc)
              | some p1 => mergeJumpFuncLoopT fuel p1 fi (acc.push (.step (.mergeJump fi a b)))

/-- Split the critical edges of `fi` if it is not well formed. -/
def repairEdgesT (q : Program) (fi : FunId) : Program × Steps :=
  if checkFuncWf q fi then (q, #[]) else (splitCriticalEdgesAt q fi, #[.step (.splitEdges fi)])

/-- `mergeJumpOnlyAt` with its steps. -/
def mergeJumpOnlyAtT (p : Program) (fi : FunId) : Program × Steps :=
  let (q0, s0) := mergeJumpFuncLoopT mergeJumpFuel p fi #[]
  if q0 == p then (p, #[])
  else
    let (q1, s1) := repairEdgesT q0 fi
    let (q2, s2) := pruneAtT q1 fi
    if checkFuncWf q2 fi then (q2, s0 ++ s1 ++ s2) else (p, #[])

/-- A plan for `F → G` from a plan `pl` for `pruneUnreachable F → G`. Pruning keeps the reachable
blocks of `F` in order, so pruned label `k` is the `k`-th reachable label of `F`; unreachable
blocks of `F` get no plan, which the validator accepts. -/
def unprunePlan (F : Func) (pl : FuncPlan) : FuncPlan :=
  let reach := F.rpoIndex.map Option.isSome
  let (blocks, olds) := (List.range F.blocks.size).foldl
    (init := ((#[] : Array (Option BlockPlan)), (#[] : Array Label))) fun (out, olds) b =>
      if reach[b]?.getD false then (out.push (pl.blocks[olds.size]?.join), olds.push b)
      else (out.push none, olds)
  { blocks, extra := pl.extra.map fun (k, bp) => (olds[k]?.getD k, bp) }

/-- `pruneAtT`, `mergeJumpOnlyAtT`, `localAtT` in sequence. When pruning changes `fi` and the
merge-jump pass finds nothing on the pruned body, local optimisation runs on the pruned body
without validating the pruning, and the result is shipped as one validated replacement of the
unpruned body under local's plan mapped back through the pruning (`unprunePlan`). If that plan is
refused, the pruning is validated by itself as in `pruneAtT`. -/
def pruneLocalAtT (p : Program) (fi : FunId) : Program × Steps :=
  let seq : Unit → Program × Steps := fun _ =>
    let (q1, s2) := pruneAtT p fi
    let (b1, s3) := mergeJumpOnlyAtT q1 fi
    let (b2, s4) := localAtT b1 fi
    (b2, s2 ++ s3 ++ s4)
  match p.funcs[fi]? with
  | none => seq ()
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then seq ()
      else
        let Fp := pruneUnreachable F
        let q1 : Program := { p with funcs := p.funcs.set! fi Fp }
        if Fp == F || !checkFuncWf q1 fi || !(mergeJumpOnlyAtT q1 fi).2.isEmpty then seq ()
        else if isTrivialStub Fp then seq ()
        else
          let sums := localSums p
          let (G, pl?, t, tried) := optimizeFuncTier Fp sums
          let e : TierEntry := { fi, blocks := Fp.blocks.size, tier := t, tried }
          match pl? with
          | none =>
              let (q, s) := pruneAtT p fi
              (q, #[.tier e] ++ s)
          | some pl =>
              let pl' := unprunePlan F pl
              match (if checkFuncWithPlan F G pl' sums then keepChecked p fi F G pl' else none) with
              | some (cand, s) => (cand, #[.tier { e with applied := true }, .step s])
              | none =>
                  let (q1', s2) := pruneAtT p fi
                  if s2.isEmpty then
                    let (b1, s3) := mergeJumpOnlyAtT q1' fi
                    let (b2, s4) := localAtT b1 fi
                    (b2, #[.tier e] ++ s3 ++ s4)
                  else
                    let sums' := localSums q1'
                    let ok := sums' == sums || checkFuncWithPlan Fp G pl sums'
                    match (if ok then keepChecked q1' fi Fp G pl else none) with
                    | some (cand, s) =>
                        (cand, (s2.push (.tier { e with applied := true })).push (.step s))
                    | none => (q1', s2.push (.tier e))

/-- `mergeJumpAt` with its steps. -/
def mergeJumpAtT (p : Program) (fi : FunId) : Program × Steps :=
  let (q0, s0) := mergeJumpFuncLoopT mergeJumpFuel p fi #[]
  if q0 == p then (p, #[])
  else
    let (q1, s1) := repairEdgesT q0 fi
    let (q2, s2) := localAtT q1 fi
    let (q3, s3) := mergeJumpOnlyAtT q2 fi
    if checkFuncWf q3 fi then (q3, s0 ++ s1 ++ s2 ++ s3) else (p, #[])

/-- The cleanup after a structural step at `fi`: `runLocalAt`, then `mergeJumpAt`. -/
def cleanupAtT (p : Program) (fi : FunId) : Program × Steps :=
  let (q1, s1) := localAtT p fi
  let (q2, s2) := mergeJumpAtT q1 fi
  (q2, s1 ++ s2)

/-- `slowExitStep` with its steps. -/
def slowExitStepT (p : Program) (fi : FunId) : Program × Steps :=
  match p.funcs[fi]? with
  | none => (p, #[])
  | some F =>
      if isTrivialStub F || F.blocks.size > maxLocalOptBlocks then (p, #[])
      else match slowExitFunc F with
        | none => (p, #[])
        | some G =>
            if G.blocks.size > maxLocalOptBlocks ||
               !(G.checkShape p fi).toBool || !(G.checkSsa fi).toBool then (p, #[])
            else
              let pl := inferFuncPlan F G
              if !checkFuncWithPlan F G pl then (p, #[])
              else
                let q : Program := { p with funcs := p.funcs.set! fi G }
                let (q1, s1) := localAtT q fi
                if q1 == q then (p, #[])
                else
                  let (r, s2) := mergeJumpAtT q1 fi
                  if hotCostAt r fi < hotCostAt p fi then
                    match setChecked p fi F G pl with
                    | some (_, s0) => (r, (#[.step s0] ++ s1) ++ s2)
                    | none => (p, #[])
                  else (p, #[])

/-- A per-function pass `step` over `fis` in order, each `step q fi` computed ahead in a parallel
task against the pass's input `p`. A step changes only its own function, and reads the others only
through `localSums` and their shapes, which local steps keep; so while `localSums` of the program
reached so far still equals `p`'s, the step's result on `p` is transplanted (its function `fi`) into
that program, and otherwise the step runs again there. `fis` must be duplicate-free. The traced
steps are replayed by the checker, so a mistaken transplant only makes the replay refuse. -/
def specPassT (step : Program → FunId → Program × Steps) (fis : List FunId) (p : Program) :
    Program × Steps :=
  let sums0 := localSums p
  let spec : Src.NatMap (Task (Program × Steps)) :=
    fis.foldl (init := .leaf) fun m fi => m.insert fi (Task.spawn fun _ => step p fi)
  fis.foldl (init := (p, #[])) fun (q, acc) fi =>
    let fresh : Unit → Program × Steps := fun _ => step q fi
    let (r, s) : Program × Steps :=
      match spec.get? fi with
      | none => fresh ()
      | some t =>
          if q.funcs[fi]? == p.funcs[fi]? && localSums q == sums0 then
            let (r0, s0) := t.get
            if s0.isEmpty then (q, s0)
            else match r0.funcs[fi]? with
              | some G => if r0.funcs.size == p.funcs.size then ({ q with funcs := q.funcs.set! fi G }, s0)
                          else fresh ()
              | none => fresh ()
          else fresh ()
    (r, acc ++ s)

/-- `slowExitPass` with its steps (`fis` duplicate-free: callers pass `List.range`). -/
def slowExitPassT (fis : List FunId) (p : Program) : Program × Steps :=
  specPassT slowExitStepT fis p

/-- `tailLoopAt` with its steps. -/
def tailLoopAtT (p : Program) (fi : FunId) : Program × Steps :=
  match p.funcs[fi]? with
  | none => (p, #[])
  | some F =>
      if isTrivialStub F || 2 * F.blocks.size > maxLocalOptBlocks then (p, #[])
      else match tailLoopFunc F fi with
        | none => (p, #[])
        | some G =>
            if !(G.checkShape p fi).toBool || !(G.checkSsa fi).toBool then (p, #[])
            else
              let pl := inferFuncPlan F G
              if checkFuncWithPlan F G pl #[] (some fi) then
                match keepChecked p fi F G pl with
                | some (cand, s0) =>
                    let (r, sc) := cleanupAtT cand fi
                    (r, #[.step s0] ++ sc)
                | none => (p, #[])
              else (p, #[])

/-- `tailLoopPass` with its steps (`fis` duplicate-free: callers pass `List.range`). -/
def tailLoopPassT (fis : List FunId) (p : Program) : Program × Steps :=
  specPassT tailLoopAtT fis p

/-- `mergeJumpPassLoop` with its steps (single linear scan over functions). A step at `fi` changes
only `fi`, so the functions the scan reaches are those of the input with a site, in order, and the
pass is `specPassT` over the first `fuel` of them. -/
def mergeJumpPassLoopT (fuel : Nat) (doneFns : Src.NatSet) (p : Program) (acc : Steps) :
    Program × Steps :=
  let fis := ((hotFuncOrder p.funcs).filter fun fi =>
    !doneFns.contains fi &&
      match p.funcs[fi]? with
      | some F => F.blocks.size ≤ 6000 && (findMergeJumpSiteDriver F).isSome
      | none => false).take fuel
  let (q, s) := specPassT mergeJumpAtT fis p
  (q, acc ++ s)

/-- `sinkLoadFuncLoop` with its steps. -/
def sinkLoadFuncLoopT : Nat → Program → FunId → Steps → Program × Steps
  | 0, p, _, acc => (p, acc)
  | fuel + 1, p, fi, acc =>
      match p.funcs[fi]? with
      | none => (p, acc)
      | some F =>
          match findSinkLoadSite F with
          | none => (p, acc)
          | some (b, pos, x, w, ext, addr, t1, inSub1, t2?, inSub2) =>
              let s := Step.sinkLoad fi b pos x w ext addr t1 inSub1 t2? inSub2
              match applyStep p s with
              | none => (p, acc)
              | some p1 => sinkLoadFuncLoopT fuel p1 fi (acc.push (.step s))

/-- `sinkLoadAt` with its steps. -/
def sinkLoadAtT (p : Program) (fi : FunId) : Program × Steps :=
  let (q0, s0) := sinkLoadFuncLoopT sinkLoadFuel p fi #[]
  if q0 == p then (p, #[])
  else
    let (q1, s1) := localAtT q0 fi
    let (q2, s2) := mergeJumpOnlyAtT q1 fi
    if checkFuncWf q2 fi then (q2, s0 ++ s1 ++ s2) else (p, #[])

/-- `sinkLoadPassLoop` with its steps (single linear scan over functions). A step at `fi` changes
only `fi`, so the functions the scan reaches are those of the input with a site, in order, and the
pass is `specPassT` over the first `fuel` of them. -/
def sinkLoadPassLoopT (fuel : Nat) (doneFns : Src.NatSet) (p : Program) (acc : Steps) :
    Program × Steps :=
  let fis := ((hotFuncOrder p.funcs).filter fun fi =>
    !doneFns.contains fi &&
      match p.funcs[fi]? with
      | some F => F.blocks.size ≤ 3000 && (findSinkLoadSite F).isSome
      | none => false).take fuel
  let (q, s) := specPassT sinkLoadAtT fis p
  (q, acc ++ s)

/-- One structural step at `fi` followed by its cleanup; `none` when the step is refused. -/
def structStepT (p : Program) (fi : FunId) (s : Step) : Option (Program × Steps) :=
  match siteAtT p fi s with
  | none => none
  | some p1 =>
      let (q, sc) := cleanupAtT p1 fi
      some (q, #[.step s] ++ sc)

private def versionOddFuncSimplifiesFast (p : Program) (fi : FunId)
    (oddParams : List Lir.VReg) : Bool :=
  match versionOddFuncSite p fi oddParams with
  | none => false
  | some q =>
      hotCostAt (mergeJumpAtT (localAtT q fi).1 fi).1 fi <
        hotCostAt (mergeJumpAtT (localAtT p fi).1 fi).1 fi + oddParams.length + 1

private def findNextVersionOddFuncSiteT (doneFns : Src.NatSet) (p : Program) :
    Option (FunId × List Lir.VReg) :=
  (hotFuncOrder p.funcs).findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        match findVersionOddFuncSiteIn p fi F with
        | none => none
        | some oddParams =>
            if versionOddFuncSimplifiesFast p fi oddParams then some (fi, oddParams) else none

/-- `versionOddFuncLoop` with its steps, recomputing `hotFuncOrder p.funcs` after each accepted
versioning step for strict parity with `Driver.versionOddFuncLoop`. -/
def versionOddFuncLoopT : Nat → Src.NatSet → Program → Steps → Program × Steps
  | 0, _, p, acc => (p, acc)
  | fuel + 1, doneFns, p, acc =>
      match findNextVersionOddFuncSiteT doneFns p with
      | none => (p, acc)
      | some (fi, oddParams) =>
          match structStepT p fi (.versionOddFunc fi oddParams) with
          | none => versionOddFuncLoopT fuel (doneFns.insert fi) p acc
          | some (q, s) => versionOddFuncLoopT fuel (doneFns.insert fi) q (acc ++ s)

/-- `inlineTailLoop deny` with its steps. -/
def inlineTailLoopT (deny : CopyDeny) : Nat → Src.NatSet → Program → Steps → Program × Steps
  | 0, _, p, acc => (p, acc)
  | fuel + 1, skipFns, p, acc =>
      match findNextTailHelperSite p deny skipFns with
      | none => (p, acc)
      | some (fi, blk) =>
          match structStepT p fi (.inlineTail fi blk) with
          | none => inlineTailLoopT deny fuel (skipFns.insert fi) p acc
          | some (q, s) => inlineTailLoopT deny fuel skipFns q (acc ++ s)

/-- `inlineHelpersLoop deny` with its steps. -/
def inlineHelpersLoopT (deny : CopyDeny) : Nat → Src.NatSet → Program → Steps → Program × Steps
  | 0, _, p, acc => (p, acc)
  | fuel + 1, skipFns, p, acc =>
      match findNextHelperSite p deny skipFns with
      | none => (p, acc)
      | some (fi, blk, pos) =>
          match structStepT p fi (.inlineCall fi blk pos) with
          | none => inlineHelpersLoopT deny fuel (skipFns.insert fi) p acc
          | some (q, s) => inlineHelpersLoopT deny fuel skipFns q (acc ++ s)

/-- `versionOddLoop` with its steps. -/
def versionOddLoopT : Nat → Src.NatSet → Program → Steps → Program × Steps
  | 0, _, p, acc => (p, acc)
  | fuel + 1, doneFns, p, acc =>
      match findNextVersionOddSite doneFns p with
      | none => (p, acc)
      | some (fi, h, idxs, outers) =>
          match structStepT p fi (.versionOddLoop fi h idxs outers) with
          | none => versionOddLoopT fuel (doneFns.insert fi) p acc
          | some (q, s) => versionOddLoopT fuel (doneFns.insert fi) q (acc ++ s)

/-- Build the minimal `AvailRow` certificate for `Step.ifConv fi b`: try the empty availability
map first (O(n), zero dataflow / `idoms` cost when all outer arm uses already appear in `b` or
`F.params`), falling back to `encodeAvail F (computeAvail F)` only when needed. -/
private def ifConvAvailRows (F : Func) (b : Label) : List AvailRow :=
  let n := F.blocks.size
  let emptyOk : Bool :=
    match F.blocks[b]? with
    | some blk =>
        match blk.term with
        | .br _ _ _ _ eT eF =>
            match extractDiamondArm F b b 5 eT.target, extractDiamondArm F b b 5 eF.target with
            | some armT, some armF =>
                ifConvDiamondOkWith (Array.replicate n []) F b armT armF (nextFreshVReg F)
            | _, _ => false
        | _ => false
    | none => false
  if emptyOk then List.replicate n { runs := [] }
  else encodeAvail F (computeAvail F)

/-- `ifConvFuncLoop` with its steps. -/
def ifConvFuncLoopT : Nat → Program → FunId → Steps → Program × Steps
  | 0, p, _, acc => (p, acc)
  | fuel + 1, p, fi, acc =>
      match p.funcs[fi]? with
      | none => (p, acc)
      | some F =>
          match findIfConvDiamondSite F with
          | none => (p, acc)
          | some b =>
              let s := Step.ifConv fi b (ifConvAvailRows F b)
              match applyStep p s with
              | none => (p, acc)
              | some p1 =>
                  let (p2, sc) := compactAtT p1 fi
                  ifConvFuncLoopT fuel p2 fi ((acc.push (.step s)) ++ sc)

/-- `ifConvDiamondStep` with its steps; `none` when the step is rolled back. -/
def ifConvDiamondStepT (p : Program) (fi : FunId) (b : Label) : Option (Program × Steps) :=
  let s := Step.ifConv fi b ((p.funcs[fi]?.map fun F => ifConvAvailRows F b).getD [])
  match applyStep p s with
  | none => none
  | some q0 =>
      let (q0c, s0c) := compactAtT q0 fi
      let (a1, s1) := ifConvFuncLoopT ifConvFuel q0c fi #[]
      let (b2, s4) := pruneLocalAtT a1 fi
      let (b3, s5) := mergeJumpOnlyAtT b2 fi
      let (q2, s6) := compactAtT b3 fi
      if checkFuncWf q2 fi then some (q2, #[.step s] ++ s0c ++ s1 ++ s4 ++ s5 ++ s6)
      else none

/-- Repeatedly run `ifConvDiamondStepT` on a single function `fi`, up to `fuel` iterations,
returning the updated program, emitted steps, and exact fuel consumed. -/
private def ifConvFuncStepsT (fuel : Nat) (p : Program) (fi : FunId) :
    Program × Steps × Nat :=
  let rec go : Nat → Nat → Program → Steps → Program × Steps × Nat
    | 0, used, q, acc => (q, acc, used)
    | f + 1, used, q, acc =>
        match q.funcs[fi]? with
        | none => (q, acc, used)
        | some F =>
            match findIfConvDiamondSite F with
            | none => (q, acc, used)
            | some b =>
                match ifConvDiamondStepT q fi b with
                | some (q', s) => go f (used + 1) q' (acc ++ s)
                | none => (q, acc, used + 1)
  go fuel 0 p #[]

/-- `ifConvLoop` with its steps (single linear scan over functions). Each function's if-conversion
steps modify only that function and read others only via `localSums` and their shapes, so
candidate functions run ahead in parallel tasks and are transplanted while `localSums` still
matches `p`'s and remaining `fuel` suffices, falling back to sequential execution otherwise. -/
def ifConvLoopT (fuel : Nat) (skipFns : Src.NatSet) (p : Program) (acc : Steps) :
    Program × Steps :=
  let sums0 := localSums p
  let fis := (hotFuncOrder p.funcs).filter fun fi =>
    !skipFns.contains fi &&
      match p.funcs[fi]? with
      | some F => (findIfConvDiamondSite F).isSome
      | none => false
  let spec : Src.NatMap (Task (Program × Steps × Nat)) :=
    fis.foldl (init := .leaf) fun m fi =>
      m.insert fi (Task.spawn fun _ => ifConvFuncStepsT fuel p fi)
  let (q, steps, _) := fis.foldl (init := (p, acc, fuel)) fun (q, out, rem) fi =>
    if rem == 0 then (q, out, 0)
    else
      let runSeq : Unit → Program × Steps × Nat := fun _ =>
        let (r, s, used) := ifConvFuncStepsT rem q fi
        (r, out ++ s, rem - used)
      match spec.get? fi with
      | none => runSeq ()
      | some t =>
          if q.funcs[fi]? == p.funcs[fi]? && localSums q == sums0 then
            let (r0, s0, used) := t.get
            if used ≤ rem then
              if s0.isEmpty then (q, out, rem - used)
              else match r0.funcs[fi]? with
                | some G =>
                    if r0.funcs.size == p.funcs.size then
                      ({ q with funcs := q.funcs.set! fi G }, out ++ s0, rem - used)
                    else runSeq ()
                | none => runSeq ()
            else runSeq ()
          else runSeq ()
  (q, steps)

/-- `inlineSelfLoop` with its steps, running `slowExitStepT` after each peel so cold slow returns
from inlined versioned copies split out of the caller's hot continuation. -/
def inlineSelfLoopT : Nat → Src.NatMap Nat → Src.NatSet → Program → Steps → Program × Steps
  | 0, _, _, p, acc => (p, acc)
  | fuel + 1, counts, skipFns, p, acc =>
      match findNextSelfSite counts p skipFns with
      | none => (p, acc)
      | some (fi, blk, pos) =>
          match structStepT p fi (.inlineCall fi blk pos) with
          | none => inlineSelfLoopT fuel counts (skipFns.insert fi) p acc
          | some (q, s) =>
              let (q1, s1) := slowExitStepT q fi
              let counts' := counts.insert fi (counts.getD fi 0 + 1)
              inlineSelfLoopT fuel counts' skipFns q1 (acc ++ s ++ s1)

/-- `unrollLoop` with its steps. -/
def unrollLoopT : Nat → Src.NatSet → Program → Steps → Program × Steps
  | 0, _, p, acc => (p, acc)
  | fuel + 1, doneFns, p, acc =>
      match findNextUnrollSite doneFns p with
      | none => (p, acc)
      | some (fi, h, U) =>
          if 1 ≤ U && U ≤ 4 then
            match structStepT p fi (.unroll fi h U) with
            | none => unrollLoopT fuel (doneFns.insert fi) p acc
            | some (q, s) => unrollLoopT fuel (doneFns.insert fi) q (acc ++ s)
          else unrollLoopT fuel (doneFns.insert fi) p acc

/-- Apply per-function validated candidates `pair i = (G, some pl)` to every function at once.
Each function's candidate computation and plan coding reads only `p` and `fi`, so they run in
parallel tasks and fold sequentially in function order. -/
def checkedPairsT (p : Program) (pair : Nat → Func × Option FuncPlan) : Program × Steps :=
  let tasks : Array (Task (Option (Func × Step))) :=
    p.funcs.mapIdx fun fi F => Task.spawn fun _ =>
      match pair fi with
      | (G, some pl) =>
          match setChecked p fi F G pl with
          | some (q', s) => (q'.funcs[fi]?).map (·, s)
          | none => none
      | _ => none
  (List.range p.funcs.size).foldl (init := (p, #[])) fun (q, acc) fi =>
    match tasks[fi]? with
    | some t =>
        match t.get with
        | some (G', s) => ({ q with funcs := q.funcs.set! fi G' }, acc.push (.step s))
        | none => (q, acc)
    | none => (q, acc)

/-- `runLocal` with its steps and a tier entry for every function. Each function's tier search
(`tierEntry`), shape/SSA check, and plan coding (`setChecked`) read only `p` and that function, so
they run as parallel tasks; the fold that applies them stays sequential, so the result is the
sequential one. -/
def runLocalT (p : Program) : Program × Steps :=
  let tasks : Array (Task (TierEntry × Option (Func × Step))) :=
    p.funcs.mapIdx fun fi F => Task.spawn fun _ =>
      match tierEntry fi F with
      | (e, some (G, some pl)) =>
          if (G.checkShape p fi).toBool && (G.checkSsa fi).toBool then
            match setChecked p fi F G pl with
            | some (q', s) =>
                match q'.funcs[fi]? with
                | some G' => ({ e with applied := true }, some (G', s))
                | none => (e, none)
            | none => (e, none)
          else (e, none)
      | (e, _) => (e, none)
  (List.range p.funcs.size).foldl (init := (p, #[])) fun (q, acc) fi =>
    match tasks[fi]? with
    | some t =>
        match t.get with
        | (e, some (G', s)) =>
            ({ q with funcs := q.funcs.set! fi G' }, (acc.push (.tier e)).push (.step s))
        | (e, none) => (q, acc.push (.tier e))
    | none => (q, acc)

/-- `runLoopVersion` with its steps. -/
def runLoopVersionT (p : Program) : Program × Steps := checkedPairsT p (loopVersionPair p)

/-- `runStripMine` with its steps. -/
def runStripMineT (p : Program) : Program × Steps := checkedPairsT p (stripMinePair p)

/-- `stripMine4ProgramFuel` with its steps. -/
def stripMine4ProgramFuelT : Nat → Src.NatSet → Program → Steps → Program × Steps
  | 0, _, p, acc => (p, acc)
  | fuel + 1, doneFns, p, acc =>
      let found := (List.range p.funcs.size).findSome? fun fi =>
        if doneFns.contains fi then none
        else match p.funcs[fi]? with
        | some F =>
            (findStripMine4Site F).map fun (ph, h, b, ivIdx, step) => (fi, ph, h, b, ivIdx, step)
        | none => none
      match found with
      | none => (p, acc)
      | some (fi, ph, h, b, ivIdx, step) =>
          let s := Step.stripMine fi ph h b ivIdx step
          match applyStep p s with
          | none => (p, acc)
          | some q =>
              if !p.wellFormed || q.wellFormed then
                stripMine4ProgramFuelT fuel (doneFns.insert fi) q (acc.push (.step s))
              else (p, acc)

/-- `loopStages` with its steps. -/
def loopStagesT (p : Program) : Program × Steps :=
  let (q, s1) := runLoopVersionT p
  let (r, s2) := mergeJumpPassLoopT mergeJumpPassFuel (sameFuncs p q) q #[]
  (r, s1 ++ s2)

/-- `postLoopStages` with its steps. -/
def postLoopStagesT (unchanged : Src.NatSet) (p : Program) : Program × Steps :=
  let (q0, s0) := stripMine4ProgramFuelT stripMine4Fuel .leaf p #[]
  let (q1, s1) := unrollLoopT postUnrollFuel (unionNatSets unchanged (diffFuncs p q0)) q0 #[]
  let (q2, s2) := runStripMineT q1
  let (q3, s3) := mergeJumpPassLoopT mergeJumpPassFuel (sameFuncs p q2) q2 #[]
  (q3, s0 ++ s1 ++ s2 ++ s3)

/-! ## Merging validated replacements -/

/-- The registers `F` defines, in the order `compactVRegs` visits them. -/
def defOrder (F : Func) : Array VReg :=
  F.blocks.foldl (init := F.params.foldl (·.push ·) #[]) fun acc blk =>
    let acc := blk.params.foldl (·.push ·) acc
    let acc := blk.body.foldl (fun a st => st.defs.foldl (·.push ·) a) acc
    blk.term.defs.foldl (·.push ·) acc

/-- The register renaming taking `G` to `H` when both define registers in the same pattern. -/
def renameMap (G H : Func) : Option (Src.NatMap VReg) :=
  let a := defOrder G
  let b := defOrder H
  if a.size == b.size then
    some ((a.zip b).foldl (init := .leaf) fun m (x, y) => m.insert x y)
  else none

/-- Rename the target registers of a plan (the keys of `tgtOf`); every other plan field is
stated over source registers. -/
def renameTgtPlan (σ : Src.NatMap VReg) (pl : FuncPlan) : FuncPlan :=
  let ri (inv : BlockInv) : BlockInv :=
    { inv with tgtOf := inv.tgtOf.map fun (y, e) => (σ.getD y y, e) }
  let rb (bp : BlockPlan) : BlockPlan :=
    { bp with entryInv := ri bp.entryInv, afterCalls := bp.afterCalls.map ri }
  { blocks := pl.blocks.map (·.map rb), extra := pl.extra.map fun (l, bp) => (l, rb bp) }

/-- A candidate plan for `F → H` from validated plans `pl1 : F → G` and `pl2 : G → H`, without
plan inference: when `G` prunes `F` (`unprunePlan`) or `H` compacts the registers of `G`
(`renameTgtPlan`). The validator decides whether it holds. -/
def composePlans (F G H : Func) (pl1 pl2 : FuncPlan) : Option FuncPlan :=
  if G == pruneUnreachable F then some (unprunePlan F pl2)
  else if H == compactVRegs G then (renameMap G H).map (renameTgtPlan · pl1)
  else none

/-- One function's validated replacements within a run of `.check` steps, `(before, after,
step)` in order, folded left: each step is merged into the current one when `composePlans`
gives a plan the validator accepts from the current step's start under the call summaries `sums`
of the program the chain starts from, else the current step is emitted and the next one starts. -/
def mergeChain (p : Program) (fi : FunId) (chain : List (Func × Func × Step))
    (sums : Array (Option CallSummary)) : Array Step :=
  let planOf (F G : Func) : Step → Option FuncPlan
    | .check _ _ pc => pc.expand (planListBound F G)
    | _ => none
  let (cur, out) := chain.foldl
    (init := ((none : Option (Func × Func × Option FuncPlan × Step)), (#[] : Array Step)))
    fun (cur, out) (F, G, s) =>
      let fresh := (some (F, G, planOf F G s, s))
      match cur with
      | none => (fresh, out)
      | some (F0, G0, pl1?, s0) =>
          let merged : Option (Func × Func × Option FuncPlan × Step) := do
            let pl1 ← pl1?
            let pl2 ← planOf F G s
            let pl ← composePlans F0 G0 G pl1 pl2
            if checkFuncWithPlan F0 G pl sums (some fi) then
              let (_, s') ← setChecked p fi F0 G pl
              pure (F0, G, some pl, s')
            else none
          match merged with
          | some c => (some c, out)
          | none => (fresh, out.push s0)
  match cur with
  | some (_, _, _, s) => out.push s
  | none => out

/-- Within a run of consecutive `.check` steps applied to `p`, merge the steps on each function
by `mergeChain`. Returns the program after the run and the run's steps. A step's check depends on
the other functions through `progSums`, so only consecutive steps on one function are merged,
checked under the summaries of the program they start from, and the order is kept. -/
def mergeCheckRun (p : Program) (run : List Step) : Program × List Step :=
  let (q, items, other) := run.foldl
    (init := (p, (#[] : Array (FunId × Func × Func × Step)), (#[] : Array Step)))
    fun (q, items, other) s =>
      match s with
      | .check fi pt _ =>
          match q.funcs[fi]? with
          | some F =>
              let G := pt.apply F
              ({ q with funcs := q.funcs.set! fi G }, items.push (fi, F, G, s), other)
          | none => (q, items, other.push s)
      | _ => (q, items, other.push s)
  let groups : Array (FunId × Array (Func × Func × Step)) :=
    items.foldl (init := #[]) fun acc (fi, c) =>
      match acc.back? with
      | some (fj, cs) => if fj == fi then acc.pop.push (fi, cs.push c) else acc.push (fi, #[c])
      | none => acc.push (fi, #[c])
  let (_, steps) := groups.foldl (init := (p, other)) fun (cur, acc) (fi, cs) =>
    let acc' :=
      if cs.size ≤ 1 then acc ++ cs.map (·.2.2)
      else acc ++ mergeChain cur fi cs.toList (localSums cur)
    match cs.back? with
    | some (_, G, _) => ({ cur with funcs := cur.funcs.set! fi G }, acc')
    | none => (cur, acc')
  (q, steps.toList)

/-- Merge the validated replacements of each run of consecutive `.check` steps of trace `t`
applied to `p` (`mergeCheckRun`). Steps on other functions between them commute with them. -/
def mergeChecks (p : Program) (t : Trace) : Trace :=
  let rec go (cur : Program) (run : List Step) (acc : Array Step) : Trace → Array Step
    | [] => acc ++ (mergeCheckRun cur run.reverse).2
    | s@(.check ..) :: rest => go cur (s :: run) acc rest
    | s :: rest =>
        let (cur', steps) := mergeCheckRun cur run.reverse
        go ((applyStep cur' s).getD cur') [] ((acc ++ steps).push s) rest
  (go p [] #[] t).toList

/-- Relabel function `fi` into RPO order (turning non-loop `Cfg → Lir` backward relays into
forward jumps), then coalesce forward jumps and run local cleanup on loop/shrunk functions
(with a second local+merge pass only when the first pass expanded blocks via guard hoisting,
so 2-guard cold diamonds hoist both guards before `ifConv` without slowing compile time). -/
def relabelAtT (p : Program) (fi : FunId) : Program × Steps :=
  match p.funcs[fi]? with
  | none => (p, #[])
  | some F =>
      if isTrivialStub F || F.blocks.size > 2000 then (p, #[])
      else match findRpoRelabelPerm F with
      | none => (p, #[])
      | some perm =>
          let s := Step.relabel fi perm
          match applyStep p s with
          | none => (p, #[])
          | some q0 =>
              if !checkFuncWf q0 fi then (p, #[])
              else
                let (q1, s1) := mergeJumpOnlyAtT q0 fi
                let f1Size := (q1.funcs[fi]?.map (·.blocks.size)).getD 0
                let needLocal :=
                  q1 != q0 || (match q1.funcs[fi]? with | some F1 => hasBackEdge F1 | none => false)
                let (q2, s2) :=
                  if !needLocal then (q1, #[])
                  else
                    let (q1l, s1l) := localAtT q1 fi
                    if q1l == q1 then (q1, s1l)
                    else
                      let f1lSize := (q1l.funcs[fi]?.map (·.blocks.size)).getD 0
                      let (q1m, s1m) := mergeJumpOnlyAtT q1l fi
                      if f1lSize > f1Size && f1lSize ≤ 800 then
                        let (q2l, s2l) := localAtT q1m fi
                        if q2l != q1m then
                          let (q2m, s2m) := mergeJumpOnlyAtT q2l fi
                          (q2m, s1l ++ s1m ++ s2l ++ s2m)
                        else (q1m, s1l ++ s1m ++ s2l)
                      else (q1m, s1l ++ s1m)
                if checkFuncWf q2 fi then (q2, #[.step s] ++ s1 ++ s2)
                else (q0, #[.step s])

/-- Lightweight RPO relabel + structural forward-jump coalescing (no extra local pass), used
after `postLoopStagesT` to collapse fake backward relays created by peeling/unrolling. -/
def relabelCleanAtT (p : Program) (fi : FunId) : Program × Steps :=
  match p.funcs[fi]? with
  | none => (p, #[])
  | some F =>
      match findRpoRelabelPerm F with
      | none => (p, #[])
      | some perm =>
          let s := Step.relabel fi perm
          match applyStep p s with
          | none => (p, #[])
          | some q0 =>
              if !checkFuncWf q0 fi then (p, #[])
              else
                let (q1, s1) := mergeJumpOnlyAtT q0 fi
                if checkFuncWf q1 fi then (q1, #[.step s] ++ s1)
                else (q0, #[.step s])

/-- RPO block relabeling pass over all hot functions (`≤ 4000` blocks) with fake backward edges. -/
def relabelPassT (p : Program) : Program × Steps :=
  (hotFuncOrder p.funcs).foldl (init := (p, #[])) fun (cur, acc) fi =>
    let (cur', ss) := relabelAtT cur fi
    (cur', acc ++ ss)

/-- Lightweight post-loop RPO relabel + jump-merge cleanup pass. -/
def relabelCleanPassT (p : Program) : Program × Steps :=
  (hotFuncOrder p.funcs).foldl (init := (p, #[])) fun (cur, acc) fi =>
    let (cur', ss) := relabelCleanAtT cur fi
    (cur', acc ++ ss)

/-- **The traced optimiser** with its tier report: the stages of `Lir.Opt.run p deny`, returning the
optimised program, the trace that `replayTrace` checks (consecutive validated replacements of a
function merged by `mergeChecks`), and a `TierEntry` for every run of the local pipeline that was
not rolled back, in order. -/
def runTracedReport (p : Program) (deny : CopyDeny) : Program × Trace × List TierEntry :=
  let (p1, s1) := runLocalT p
  let (p1s, s1s) := slowExitPassT (List.range p1.funcs.size) p1
  let (p1m, s1m) := mergeJumpPassLoopT mergeJumpPassFuel .leaf p1s #[]
  let (p1v, s1v) := versionOddFuncLoopT versionOddFuncFuel .leaf p1m #[]
  let (p2, s2) := inlineTailLoopT deny tailInlineFuel .leaf p1v #[]
  let (p3, s3) := inlineHelpersLoopT deny helperInlineFuel .leaf p2 #[]
  let (p3t, s3t) := tailLoopPassT (List.range p.funcs.size) p3
  let (p4, s4) := versionOddLoopT versionOddFuel .leaf p3t #[]
  let (p4r, s4r) := relabelPassT p4
  let (p5, s5) := ifConvLoopT ifConvFuel .leaf p4r #[]
  let (p6, s6) := inlineSelfLoopT selfInlineFuel .leaf .leaf p5 #[]
  let (p7, s7) := unrollLoopT unrollFuel .leaf p6 #[]
  let (p8, s8) := sinkLoadPassLoopT sinkLoadPassFuel .leaf p7 #[]
  let (p9, s9) := loopStagesT p8
  let (p10, s10) := postLoopStagesT (sameFuncs p8 p9) p9
  let (p10r, s10r) := relabelCleanPassT p10
  let all := s1 ++ s1s ++ s1m ++ s1v ++ s2 ++ s3 ++ s3t ++ s4 ++ s4r ++ s5 ++ s6 ++ s7 ++ s8 ++ s9 ++ s10 ++ s10r
  (p10r, mergeChecks p (all.filterMap PStep.step?).toList, (all.filterMap PStep.tier?).toList)

/-- **The traced optimiser**: `runTracedReport` without the report. -/
def runTraced (p : Program) (deny : CopyDeny) : Program × Trace :=
  let r := runTracedReport p deny
  (r.1, r.2.1)

end IxCC.Lir.Opt
