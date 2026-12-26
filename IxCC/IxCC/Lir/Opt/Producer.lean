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
private def hMixP (a b : UInt64) : UInt64 :=
  ((a ^^^ b) + 0x9e3779b97f4a7c15) * 0xbf58476d1ce4e5b9

private def hashWidthP : Lir.Width → UInt64
  | .w8 => 1 | .w16 => 2 | .w32 => 3 | .w64 => 4

private def hashExtP : Lir.Ext → UInt64
  | .zero => 1 | .sign => 2

private def hashBinOpP : Lir.BinOp → UInt64
  | .add => 1 | .sub => 2 | .and => 3 | .or => 4 | .xor => 5 | .mul => 6
  | .shl => 7 | .shr => 8 | .sar => 9 | .rol => 10 | .ror => 11 | .udiv => 12 | .urem => 13

private def hashCondP : Lir.Cond → UInt64
  | .eq => 1 | .ne => 2 | .ult => 3 | .ule => 4 | .ugt => 5 | .uge => 6
  | .slt => 7 | .sle => 8 | .sgt => 9 | .sge => 10 | .tz => 11 | .tnz => 12

private def hashSymP : SymExpr → UInt64
  | .reg x => hMixP 1 (UInt64.ofNat x)
  | .imm w => hMixP 2 w
  | .ctx => 0x243f6a8885a308d3
  | .bin o w a b =>
      hMixP (hMixP (hMixP 3 (hashBinOpP o ||| (hashWidthP w <<< 8))) (hashSymP a)) (hashSymP b)
  | .select c w a b t f =>
      hMixP (hMixP (hMixP (hMixP (hMixP 4 (hashCondP c ||| (hashWidthP w <<< 8)))
        (hashSymP a)) (hashSymP b)) (hashSymP t)) (hashSymP f)
  | .test c w a b =>
      hMixP (hMixP (hMixP 5 (hashCondP c ||| (hashWidthP w <<< 8))) (hashSymP a)) (hashSymP b)
  | .bsr64 a => hMixP 6 (hashSymP a)
  | .mulHi a b => hMixP (hMixP 7 (hashSymP a)) (hashSymP b)
  | .divQ hi lo d => hMixP (hMixP (hMixP 8 (hashSymP hi)) (hashSymP lo)) (hashSymP d)
  | .divR hi lo d => hMixP (hMixP (hMixP 9 (hashSymP hi)) (hashSymP lo)) (hashSymP d)
  | .addCLo a b c => hMixP (hMixP (hMixP 10 (hashSymP a)) (hashSymP b)) (hashSymP c)
  | .addCHi a b c => hMixP (hMixP (hMixP 11 (hashSymP a)) (hashSymP b)) (hashSymP c)
  | .subBLo a b c => hMixP (hMixP (hMixP 12 (hashSymP a)) (hashSymP b)) (hashSymP c)
  | .subBHi a b c => hMixP (hMixP (hMixP 13 (hashSymP a)) (hashSymP b)) (hashSymP c)
  | .load snap w e addr =>
      hMixP (hMixP (hMixP 14 (UInt64.ofNat snap)) (hashWidthP w ||| (hashExtP e <<< 8))) (hashSymP addr)

private def bucket64 (h : UInt64) : Nat := ((h ^^^ (h >>> 32)) &&& 0xffff).toNat

private def hashRegSymP (p : VReg × SymExpr) : Nat :=
  bucket64 (hMixP (UInt64.ofNat p.1) (hashSymP p.2))

private def hashPFactP (f : PFact) : Nat :=
  let tag := hashCondP f.cond ||| (hashWidthP f.width <<< 8) ||| (if f.result then 0x10000 else 0)
  bucket64 (hMixP (hMixP tag (hashSymP f.lhs)) (hashSymP f.rhs))

private def hashMemFactP (m : MemFact) : Nat :=
  bucket64 (hMixP (hMixP (hashWidthP m.width) (hashSymP m.addr)) (hashSymP m.val))

/-- Build a hashed position index mapping `hash a ↦ ascending indices in parent` so looking up
the first index matching `x` takes $O(1)$ expected time instead of $O(|\text{parent}|)$. -/
private def buildPosIdx {α : Type} (hash : α → Nat) (parent : Array α) : Src.NatMap (List Nat) :=
  let rec go : Nat → Src.NatMap (List Nat) → Src.NatMap (List Nat)
    | 0, m => m
    | i + 1, m =>
        match parent[i]? with
        | some a =>
            let k := hash a
            go i (m.insert k (i :: m.getD k []))
        | none => go i m
  go parent.size .leaf

private def findIdxHashed {α : Type} [BEq α] (hash : α → Nat) (parent : Array α)
    (pos : Src.NatMap (List Nat)) (x : α) : Option Nat :=
  match pos.get? (hash x) with
  | some idxs => idxs.find? fun i => parent[i]? == some x
  | none => none

/-- Indexed `encodeRuns`: $O(1)$ hashed run-boundary lookup instead of $O(|\text{parent}|)$ scans. -/
private def encodeRunsIdx {α : Type} [BEq α] (hash : α → Nat) (parent : Array α)
    (pos : Src.NatMap (List Nat)) : Option (Nat × Nat) → List α → List (Run α)
  | none, [] => []
  | some (s, n), [] => [.copy s n]
  | some (s, n), x :: xs =>
      if parent[s + n]? == some x then encodeRunsIdx hash parent pos (some (s, n + 1)) xs
      else .copy s n :: match findIdxHashed hash parent pos x with
        | some i => encodeRunsIdx hash parent pos (some (i, 1)) xs
        | none => .lit x :: encodeRunsIdx hash parent pos none xs
  | none, x :: xs =>
      match findIdxHashed hash parent pos x with
      | some i => encodeRunsIdx hash parent pos (some (i, 1)) xs
      | none => .lit x :: encodeRunsIdx hash parent pos none xs

/-- Pre-indexed `BlockInv` with cached arrays and hashed position tables built once per entry. -/
private structure IndexedInv where
  srcDef : Array VReg
  srcDefPos : Src.NatMap Nat
  tgtOf : Array (VReg × SymExpr)
  tgtOfPos : Src.NatMap (List Nat)
  srcEq : Array (VReg × SymExpr)
  srcEqPos : Src.NatMap (List Nat)
  facts : Array PFact
  factsPos : Src.NatMap (List Nat)
  memEq : Array MemFact
  memEqPos : Src.NatMap (List Nat)

private def firstRegPositions (parent : Array VReg) : Src.NatMap Nat :=
  let rec go : Nat → Src.NatMap Nat → Src.NatMap Nat
    | 0, m => m
    | i + 1, m => go i (m.insert parent[i]! i)
  go parent.size .leaf

private def indexInv (inv : BlockInv) : IndexedInv :=
  let srcDef := inv.srcDef.toArray
  let tgtOf := inv.tgtOf.toArray
  let srcEq := inv.srcEq.toArray
  let facts := inv.facts.toArray
  let memEq := inv.memEq.toArray
  { srcDef, srcDefPos := firstRegPositions srcDef
    tgtOf, tgtOfPos := buildPosIdx hashRegSymP tgtOf
    srcEq, srcEqPos := buildPosIdx hashRegSymP srcEq
    facts, factsPos := buildPosIdx hashPFactP facts
    memEq, memEqPos := buildPosIdx hashMemFactP memEq }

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

private def encodeInvIndexed (done : Array IndexedInv) (parent : Option Nat) (inv : BlockInv) :
    InvCode :=
  match parent with
  | none =>
      { parent := none
        srcDef := inv.srcDef.map .lit
        tgtOf := inv.tgtOf.map .lit
        srcEq := inv.srcEq.map .lit
        facts := inv.facts.map .lit
        memEq := inv.memEq.map .lit }
  | some i =>
      match done[i]? with
      | none =>
          { parent
            srcDef := inv.srcDef.map .lit
            tgtOf := inv.tgtOf.map .lit
            srcEq := inv.srcEq.map .lit
            facts := inv.facts.map .lit
            memEq := inv.memEq.map .lit }
      | some base =>
          { parent
            srcDef := encodeRegRuns base.srcDef base.srcDefPos none inv.srcDef
            tgtOf := encodeRunsIdx hashRegSymP base.tgtOf base.tgtOfPos none inv.tgtOf
            srcEq := encodeRunsIdx hashRegSymP base.srcEq base.srcEqPos none inv.srcEq
            facts := encodeRunsIdx hashPFactP base.facts base.factsPos none inv.facts
            memEq := encodeRunsIdx hashMemFactP base.memEq base.memEqPos none inv.memEq }

/-- `inv` stated against invariant `parent` of `done`. -/
def encodeInv (done : Array BlockInv) (parent : Option Nat) (inv : BlockInv) : InvCode :=
  match parent with
  | none =>
      { parent := none
        srcDef := inv.srcDef.map .lit
        tgtOf := inv.tgtOf.map .lit
        srcEq := inv.srcEq.map .lit
        facts := inv.facts.map .lit
        memEq := inv.memEq.map .lit }
  | some i =>
      match done[i]? with
      | none =>
          { parent
            srcDef := inv.srcDef.map .lit
            tgtOf := inv.tgtOf.map .lit
            srcEq := inv.srcEq.map .lit
            facts := inv.facts.map .lit
            memEq := inv.memEq.map .lit }
      | some baseInv =>
          let base := indexInv baseInv
          { parent
            srcDef := encodeRegRuns base.srcDef base.srcDefPos none inv.srcDef
            tgtOf := encodeRunsIdx hashRegSymP base.tgtOf base.tgtOfPos none inv.tgtOf
            srcEq := encodeRunsIdx hashRegSymP base.srcEq base.srcEqPos none inv.srcEq
            facts := encodeRunsIdx hashPFactP base.facts base.factsPos none inv.facts
            memEq := encodeRunsIdx hashMemFactP base.memEq base.memEqPos none inv.memEq }

/-- Number of runs of a coded invariant. -/
def InvCode.cost (c : InvCode) : Nat :=
  c.srcDef.length + c.tgtOf.length + c.srcEq.length + c.facts.length + c.memEq.length

private def bestInvIndexed (done : Array IndexedInv) (cands : List Nat) (inv : BlockInv) :
    InvCode :=
  cands.foldl (init := encodeInvIndexed done none inv) fun best i =>
    if i < done.size then
      let c := encodeInvIndexed done (some i) inv
      if c.cost < best.cost then c else best
    else best

/-- `inv` stated against whichever candidate parent (or none) needs the fewest runs. -/
def bestInv (done : Array BlockInv) (cands : List Nat) (inv : BlockInv) : InvCode :=
  cands.foldl (init := encodeInv done none inv) fun best i =>
    if i < done.size then
      let c := encodeInv done (some i) inv
      if c.cost < best.cost then c else best
    else best

private def encodeBlockIndexed (done : Array IndexedInv) (cands : List Nat) (bp : BlockPlan) :
    Array IndexedInv × BlockCode :=
  let (done', codes) := (bp.entryInv :: bp.afterCalls).foldl (init := (done, (#[] : Array InvCode)))
    fun (d, cs) inv =>
      let cands' := if d.size = 0 then cands else (d.size - 1) :: cands
      (d.push (indexInv inv), cs.push (bestInvIndexed d cands' inv))
  (done', { target := bp.target, invs := codes.toList })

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
its immediate dominator in `F`, and an extra block's against its source block's. Uses $O(B + E)$
`DomInfo.compute` (no bignum dominators) and $O(1)$ hashed run indexing. -/
def encodePlan (F : Func) (pl : FuncPlan) : PlanCode :=
  let idom := (DomInfo.compute F).idoms
  let spanOf (span : Array (Option (Nat × Nat))) (l : Label) : List Nat :=
    match span[l]? with
    | some (some (a, b)) => if a = b then [a] else [a, b]
    | _ => []
  let domCands (span : Array (Option (Nat × Nat))) (l : Label) : List Nat :=
    match idom[l]? with
    | some (some d) => spanOf span d
    | _ => []
  let (done, span, blocks) := (List.range pl.blocks.size).foldl
    (init := ((#[] : Array IndexedInv), Array.replicate pl.blocks.size (none : Option (Nat × Nat)),
      (#[] : Array (Option BlockCode))))
    fun (done, span, out) l =>
      match pl.blocks[l]? with
      | some (some bp) =>
          let (done', bc) := encodeBlockIndexed done (domCands span l) bp
          (done', span.set! l (some (done.size, done'.size - 1)), out.push (some bc))
      | _ => (done, span, out.push none)
  let (_, extra) := pl.extra.foldl (init := (done, (#[] : Array (Label × BlockCode))))
    fun (done, out) (l, bp) =>
      let (done', bc) := encodeBlockIndexed done (spanOf span l ++ domCands span l) bp
      (done', out.push (l, bc))
  { blocks, extra := extra.toList }

/-! ## Coding availability maps against earlier rows -/

/-- The position of each register of `l` (its last occurrence). -/
def regPositions (l : List VReg) : Src.NatMap Nat :=
  (l.foldl (fun (m, i) x => (m.insert x i, i + 1)) ((.leaf : Src.NatMap Nat), 0)).1

/-- The availability map `av` of `F` as rows, each stated against whichever of the row of its
immediate dominator, the row before it, or the empty list needs the fewest runs. Uses $O(B + E)$
`DomInfo.compute` (no bignum dominators). -/
def encodeAvail (F : Func) (av : Array (List VReg)) : List AvailRow :=
  let idom := (DomInfo.compute F).idoms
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

private def sumsUnaffectedByT (F G : Func) : Bool :=
  G == F || ((oddDispatchIdxs F).isNone && (oddDispatchIdxs G).isNone)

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

/-- Call summaries used by local optimization passes: skip whole-program `progSums`
when the program has many or very large odd-entry dispatch candidates (e.g. large
`--nat-cells` closures where `progSums` scans hundreds of functions per step). -/
private def localSums (p : Program) : Array (Option CallSummary) :=
  let cands := sumCandidates p
  if cands.length ≤ 64 && cands.all fun (fi, _) =>
      ((p.funcs[fi]?.map (·.blocks.size)).getD 0) ≤ 512 then
    progSums p
  else #[]

/-- `runLocalAt` with its step. -/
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
      if F.defBound ≤ 2048 then (p, #[])
      else
        let G := compactVRegs F
        if G == F then (p, #[]) else inferredAtT p fi F G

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
  let spawnOrder := fis.mergeSort fun a b =>
    (p.funcs[a]?.map (·.blocks.size)).getD 0 ≥ (p.funcs[b]?.map (·.blocks.size)).getD 0
  let spec : Src.NatMap (Task (Program × Steps)) :=
    spawnOrder.foldl (init := .leaf) fun m fi => m.insert fi (Task.spawn fun _ => step p fi)
  let updateMatch (q' : Program) (oldF newF : Func) (curMatch : Bool) : Bool :=
    if sums0.isEmpty || sumsUnaffectedByT oldF newF then curMatch
    else localSums q' == sums0
  let (qFinal, accFinal, _) :=
    fis.foldl (init := (p, (#[] : Steps), true)) fun (q, acc, sumsMatch) fi =>
      let fresh : Unit → Program × Steps × Bool := fun _ =>
        let (r, s) := step q fi
        let m' :=
          match q.funcs[fi]?, r.funcs[fi]? with
          | some oldF, some newF => updateMatch r oldF newF sumsMatch
          | _, _ => if sums0.isEmpty then true else localSums r == sums0
        (r, s, m')
      let (r, s, m') : Program × Steps × Bool :=
        match spec.get? fi with
        | none => fresh ()
        | some t =>
            if sumsMatch && q.funcs[fi]? == p.funcs[fi]? then
              let (r0, s0) := t.get
              if s0.isEmpty then (q, s0, sumsMatch)
              else match q.funcs[fi]?, r0.funcs[fi]? with
                | some oldF, some G =>
                    if r0.funcs.size == p.funcs.size then
                      let q' := { q with funcs := q.funcs.set! fi G }
                      (q', s0, updateMatch q' oldF G sumsMatch)
                    else fresh ()
                | _, _ => fresh ()
            else fresh ()
      (r, acc ++ s, m')
  (qFinal, accFinal)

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
      | some F => F.blocks.size ≤ 2000 && (findMergeJumpSiteDriver F).isSome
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
      | some F => F.blocks.size ≤ 1000 && (findSinkLoadSite F).isSome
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

private def hotCalleeSet (F : Func) : Src.NatSet :=
  F.blocks.foldl (init := .leaf) fun acc blk =>
    if blk.cold then acc
    else
      let acc1 := blk.body.foldl (init := acc) fun a s =>
        match s with
        | .call _ g _ => a.insert g
        | _ => a
      match blk.term with
      | .tail g _ => acc1.insert g
      | _ => acc1

private def versionOddFuncSimplifiesFast (p : Program) (sums : Array (Option CallSummary))
    (fi : FunId) (oddParams : List Lir.VReg) : Bool :=
  match versionOddFuncSite p fi oddParams with
  | none => false
  | some q =>
      hotCostAt (mergeJumpOnlyAt (runLocalAtWithSums q fi sums) fi) fi <
        hotCostAt (mergeJumpOnlyAt (runLocalAtWithSums p fi sums) fi) fi + oddParams.length + 1

private def findNextVersionOddFuncSiteWithOrder (order : List FunId)
    (sums : Array (Option CallSummary)) (doneFns : Src.NatSet) (p : Program) :
    Option (FunId × List Lir.VReg) :=
  order.findSome? fun fi =>
    if doneFns.contains fi then none
    else match p.funcs[fi]? with
    | none => none
    | some F =>
        match findVersionOddFuncSiteIn p fi F with
        | none => none
        | some oddParams =>
            if versionOddFuncSimplifiesFast p sums fi oddParams then some (fi, oddParams) else none

/-- `versionOddFuncLoop` with its steps: caches `hotFuncOrder` and `localSums` across steps
(recomputing `hotFuncOrder` only when a versioned function's non-cold callee set changes) for
strict parity with `Driver.versionOddFuncLoop` without repeated full-program scans. -/
def versionOddFuncLoopT (fuel : Nat) (doneFns : Src.NatSet) (p : Program) (acc : Steps) :
    Program × Steps :=
  let rec go (order : List FunId) : Nat → Src.NatSet → Program → Steps → Program × Steps
    | 0, _, q, out => (q, out)
    | f + 1, done, q, out =>
        let sums := localSums q
        match findNextVersionOddFuncSiteWithOrder order sums done q with
        | none => (q, out)
        | some (fi, oddParams) =>
            match structStepT q fi (.versionOddFunc fi oddParams) with
            | none => (q, out)
            | some (q', s) =>
                let order' :=
                  match q.funcs[fi]?, q'.funcs[fi]? with
                  | some oldF, some newF =>
                      if (hotCalleeSet oldF).toList == (hotCalleeSet newF).toList then order else hotFuncOrder q'.funcs
                  | _, _ => hotFuncOrder q'.funcs
                go order' f (done.insert fi) q' (out ++ s)
  if fuel == 0 then (p, acc)
  else go (hotFuncOrder p.funcs) fuel doneFns p acc

/-- `inlineTailLoop deny` with its steps. -/
def inlineTailLoopT (deny : CopyDeny) : Nat → Program → Steps → Program × Steps
  | 0, p, acc => (p, acc)
  | fuel + 1, p, acc =>
      match findNextTailHelperSite p deny with
      | none => (p, acc)
      | some (fi, blk) =>
          match structStepT p fi (.inlineTail fi blk) with
          | none => (p, acc)
          | some (q, s) => inlineTailLoopT deny fuel q (acc ++ s)

/-- `inlineHelpersLoop deny` with its steps. -/
def inlineHelpersLoopT (deny : CopyDeny) : Nat → Program → Steps → Program × Steps
  | 0, p, acc => (p, acc)
  | fuel + 1, p, acc =>
      match findNextHelperSite p deny with
      | none => (p, acc)
      | some (fi, blk, pos) =>
          match structStepT p fi (.inlineCall fi blk pos) with
          | none => (p, acc)
          | some (q, s) => inlineHelpersLoopT deny fuel q (acc ++ s)

/-- `versionOddLoop` with its steps. -/
def versionOddLoopT : Nat → Src.NatSet → Program → Steps → Program × Steps
  | 0, _, p, acc => (p, acc)
  | fuel + 1, doneFns, p, acc =>
      match findNextVersionOddSite doneFns p with
      | none => (p, acc)
      | some (fi, h, idxs, outers) =>
          match structStepT p fi (.versionOddLoop fi h idxs outers) with
          | none => (p, acc)
          | some (q, s) => versionOddLoopT fuel (doneFns.insert fi) q (acc ++ s)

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
              let s := Step.ifConv fi b (encodeAvail F (computeAvail F))
              match applyStep p s with
              | none => (p, acc)
              | some p1 => ifConvFuncLoopT fuel p1 fi (acc.push (.step s))

/-- `ifConvDiamondStep` with its steps; `none` when the step is rolled back. -/
def ifConvDiamondStepT (p : Program) (fi : FunId) (b : Label) : Option (Program × Steps) :=
  let s := Step.ifConv fi b ((p.funcs[fi]?.map fun F => encodeAvail F (computeAvail F)).getD [])
  match applyStep p s with
  | none => none
  | some q0 =>
      let (a1, s1) := ifConvFuncLoopT ifConvFuel q0 fi #[]
      let (b2, s4) := pruneLocalAtT a1 fi
      let (b3, s5) := mergeJumpOnlyAtT b2 fi
      let (q2, s6) := compactAtT b3 fi
      if checkFuncWf q2 fi then some (q2, #[.step s] ++ s1 ++ s4 ++ s5 ++ s6)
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

/-- `ifConvLoop` with its steps (single linear scan over functions). Candidate functions spawn
largest-first (LPT) in parallel tasks and transplant in deterministic order while `localSums`
stays unchanged and remaining `fuel` suffices. -/
def ifConvLoopT (fuel : Nat) (skipFns : Src.NatSet) (p : Program) (acc : Steps) :
    Program × Steps :=
  let sums0 := localSums p
  let fis := (hotFuncOrder p.funcs).filter fun fi =>
    !skipFns.contains fi &&
      match p.funcs[fi]? with
      | some F => (findIfConvDiamondSite F).isSome
      | none => false
  let spawnOrder := fis.mergeSort fun a b =>
    (p.funcs[a]?.map (·.blocks.size)).getD 0 ≥ (p.funcs[b]?.map (·.blocks.size)).getD 0
  let spec : Src.NatMap (Task (Program × Steps × Nat)) :=
    spawnOrder.foldl (init := .leaf) fun m fi =>
      m.insert fi (Task.spawn fun _ => ifConvFuncStepsT fuel p fi)
  let updateMatch (q' : Program) (oldF newF : Func) (curMatch : Bool) : Bool :=
    if sums0.isEmpty || sumsUnaffectedByT oldF newF then curMatch
    else localSums q' == sums0
  let (q, steps, _, _) := fis.foldl (init := (p, acc, fuel, true)) fun (q, out, rem, sumsMatch) fi =>
    if rem == 0 then (q, out, 0, sumsMatch)
    else
      let runSeq : Unit → Program × Steps × Nat × Bool := fun _ =>
        let (r, s, used) := ifConvFuncStepsT rem q fi
        let m' :=
          match q.funcs[fi]?, r.funcs[fi]? with
          | some oldF, some newF => updateMatch r oldF newF sumsMatch
          | _, _ => if sums0.isEmpty then true else localSums r == sums0
        (r, out ++ s, rem - used, m')
      match spec.get? fi with
      | none => runSeq ()
      | some t =>
          if sumsMatch && q.funcs[fi]? == p.funcs[fi]? then
            let (r0, s0, used) := t.get
            if used ≤ rem then
              if s0.isEmpty then (q, out, rem - used, sumsMatch)
              else match q.funcs[fi]?, r0.funcs[fi]? with
                | some oldF, some G =>
                    if r0.funcs.size == p.funcs.size then
                      let q' := { q with funcs := q.funcs.set! fi G }
                      (q', out ++ s0, rem - used, updateMatch q' oldF G sumsMatch)
                    else runSeq ()
                | _, _ => runSeq ()
            else runSeq ()
          else runSeq ()
  (q, steps)

/-- `inlineSelfLoop` with its steps, running `slowExitStepT` after each peel so cold slow returns
from inlined versioned copies split out of the caller's hot continuation. -/
def inlineSelfLoopT : Nat → Src.NatMap Nat → Program → Steps → Program × Steps
  | 0, _, p, acc => (p, acc)
  | fuel + 1, counts, p, acc =>
      match findNextSelfSite counts p with
      | none => (p, acc)
      | some (fi, blk, pos) =>
          match structStepT p fi (.inlineCall fi blk pos) with
          | none => (p, acc)
          | some (q, s) =>
              let (q1, s1) := slowExitStepT q fi
              let counts' := counts.insert fi (counts.getD fi 0 + 1)
              inlineSelfLoopT fuel counts' q1 (acc ++ s ++ s1)

/-- `unrollLoop` with its steps. -/
def unrollLoopT : Nat → Src.NatSet → Program → Steps → Program × Steps
  | 0, _, p, acc => (p, acc)
  | fuel + 1, doneFns, p, acc =>
      match findNextUnrollSite doneFns p with
      | none => (p, acc)
      | some (fi, h, U) =>
          if 1 ≤ U && U ≤ 4 then
            match structStepT p fi (.unroll fi h U) with
            | none => (p, acc)
            | some (q, s) => unrollLoopT fuel (doneFns.insert fi) q (acc ++ s)
          else (p, acc)

/-- Apply per-function validated candidates `pair i = (G, some pl)` to every function at once,
spawning tasks largest-first (LPT) and folding sequentially in function order. -/
def checkedPairsT (p : Program) (pair : Nat → Func × Option FuncPlan) : Program × Steps :=
  let spawnOrder := (List.range p.funcs.size).mergeSort fun a b =>
    (p.funcs[a]?.map (·.blocks.size)).getD 0 ≥ (p.funcs[b]?.map (·.blocks.size)).getD 0
  let taskMap : Src.NatMap (Task (Option (Func × Step))) :=
    spawnOrder.foldl (init := .leaf) fun m fi =>
      match p.funcs[fi]? with
      | none => m
      | some F =>
          m.insert fi (Task.spawn fun _ =>
            match pair fi with
            | (G, some pl) =>
                match setChecked p fi F G pl with
                | some (q', s) => (q'.funcs[fi]?).map (·, s)
                | none => none
            | _ => none)
  (List.range p.funcs.size).foldl (init := (p, #[])) fun (q, acc) fi =>
    match taskMap.get? fi with
    | some t =>
        match t.get with
        | some (G', s) => ({ q with funcs := q.funcs.set! fi G' }, acc.push (.step s))
        | none => (q, acc)
    | none => (q, acc)

/-- `runLocal` with its steps and a tier entry for every function. Spawns parallel tasks
largest-first (LPT) and folds sequentially in function order. -/
def runLocalT (p : Program) : Program × Steps :=
  let spawnOrder := (List.range p.funcs.size).mergeSort fun a b =>
    (p.funcs[a]?.map (·.blocks.size)).getD 0 ≥ (p.funcs[b]?.map (·.blocks.size)).getD 0
  let taskMap : Src.NatMap (Task (TierEntry × Option (Func × Step))) :=
    spawnOrder.foldl (init := .leaf) fun m fi =>
      match p.funcs[fi]? with
      | none => m
      | some F =>
          m.insert fi (Task.spawn fun _ =>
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
            | (e, _) => (e, none))
  (List.range p.funcs.size).foldl (init := (p, #[])) fun (q, acc) fi =>
    match taskMap.get? fi with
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

/-- **The traced optimiser** with its tier report: the stages of `Lir.Opt.run p deny`, returning the
optimised program, the trace that `replayTrace` checks (consecutive validated replacements of a
function merged by `mergeChecks`), and a `TierEntry` for every run of the local pipeline that was
not rolled back, in order. -/
def runTracedReport (p : Program) (deny : CopyDeny) : Program × Trace × List TierEntry :=
  let (p1, s1) := runLocalT p
  let (p1s, s1s) := slowExitPassT (List.range p1.funcs.size) p1
  let (p1m, s1m) := mergeJumpPassLoopT mergeJumpPassFuel .leaf p1s #[]
  let (p1v, s1v) := versionOddFuncLoopT versionOddFuncFuel .leaf p1m #[]
  let (p2, s2) := inlineTailLoopT deny tailInlineFuel p1v #[]
  let (p3, s3) := inlineHelpersLoopT deny helperInlineFuel p2 #[]
  let (p3t, s3t) := tailLoopPassT (List.range p.funcs.size) p3
  let (p4, s4) := versionOddLoopT versionOddFuel .leaf p3t #[]
  let (p5, s5) := ifConvLoopT ifConvFuel .leaf p4 #[]
  let (p6, s6) := inlineSelfLoopT selfInlineFuel .leaf p5 #[]
  let (p7, s7) := unrollLoopT unrollFuel .leaf p6 #[]
  let (p8, s8) := sinkLoadPassLoopT sinkLoadPassFuel .leaf p7 #[]
  let (p9, s9) := loopStagesT p8
  let (p10, s10) := postLoopStagesT (sameFuncs p8 p9) p9
  let all := s1 ++ s1s ++ s1m ++ s1v ++ s2 ++ s3 ++ s3t ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ s9 ++ s10
  (p10, mergeChecks p (all.filterMap PStep.step?).toList, (all.filterMap PStep.tier?).toList)

/-- **The traced optimiser**: `runTracedReport` without the report. -/
def runTraced (p : Program) (deny : CopyDeny) : Program × Trace :=
  let r := runTracedReport p deny
  (r.1, r.2.1)

end IxCC.Lir.Opt
