import IxCC.Lir.Opt.Check
import IxCC.Lir.Opt.Inline
import IxCC.Lir.Opt.Unroll
import IxCC.Lir.Opt.IfConv
import IxCC.Lir.Opt.MergeJump
import IxCC.Lir.Opt.SinkLoad
import IxCC.Lir.SplitEdges
import IxCC.Lir.WellFormed

/-!
# Optimisation traces (`Lir.Opt.Trace`) and their checker (`replayTrace`)

A trace is the list of optimisation steps the untrusted producer took, in order. Each step is
either one of the directly proved site transforms at an explicit site, or a validated
replacement of one function: the replacement's blocks travel as a patch against the current
function, its relational plan travels with it as a `PlanCode`, and the step is accepted only if the trusted
validator `checkFuncWithPlan` accepts the plan.

`replayTrace` applies the steps in order and refuses the first one that does not apply; it never
searches for sites, builds candidates or infers plans. One whole-program well-formedness check
closes the replay: no step's correctness depends on the well-formedness of the program it is
applied to (`replayTrace_sim` in `Lir.Proof.Opt.Trace`).

The replay takes a copy gate (`CopyDeny`): an `inlineCall` or `inlineTail` step that would copy
the code of a function into another function the gate denies it is refused
(`stepCopyDenied`), whatever the producer intended. Self-recursive peeling copies a function into
itself and is not gated.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Addr Block Func Program)

/-- Split critical edges in function `fi` only (preserving exact clock and interface). -/
def splitCriticalEdgesAt (p : Program) (fi : FunId) : Program :=
  match p.funcs[fi]? with
  | none => p
  | some F => { p with funcs := p.funcs.set! fi F.splitCriticalEdges }

/-- A function body as a change to another one: the new block count and the blocks that differ.
Blocks past the old count that the patch does not list are `default`. -/
structure FuncPatch where
  size : Nat
  blocks : List (Label × Block)
  deriving DecidableEq, Repr, Inhabited

/-- `F` with its blocks replaced as `pt` says; name, parameters, results and convention are
`F`'s. -/
def FuncPatch.apply (pt : FuncPatch) (F : Func) : Func :=
  let base : Array Block := (List.range pt.size).toArray.map fun i => F.blocks[i]?.getD default
  { F with blocks := pt.blocks.foldl (fun bs (l, b) => bs.set! l b) base }

/-- The patch taking `F`'s blocks to `G`'s. -/
def FuncPatch.diff (F G : Func) : FuncPatch :=
  { size := G.blocks.size
    blocks := (List.range G.blocks.size).filterMap fun i =>
      match G.blocks[i]? with
      | none => none
      | some b => if F.blocks[i]? == some b then none else some (i, b) }

/-! ## Plans stated against earlier invariants

A `PlanCode` states a `FuncPlan` with each invariant given as runs over an earlier invariant
(its parent): a run either copies a contiguous range of the parent's list or states one item.
`PlanCode.expand` rebuilds the plan with no search; whatever it rebuilds is then checked by
`checkFuncWithPlan` exactly as a shipped plan would be. Expansion refuses a parent that is not
strictly earlier, a copy range outside the parent's list, and any list longer than `bound`, so a
plan with `k` invariants expands to at most `5 * k * bound` list items. -/

/-- One run of a list stated against a parent list: `len` parent items from `start`, or one
item. -/
inductive Run (α : Type) where
  | copy (start len : Nat)
  | lit (a : α)
  deriving DecidableEq, Repr, Inhabited

/-- The list `rs` states against `parent` (of length `plen`), with at most `budget` items;
`none` if a copy leaves `parent` or the budget is exceeded. -/
def expandRuns {α : Type} (parent : List α) (plen : Nat) : Nat → List (Run α) → Option (List α)
  | _, [] => some []
  | budget, .copy s n :: rs =>
      if s + n ≤ plen ∧ n ≤ budget then
        (expandRuns parent plen (budget - n) rs).map ((parent.drop s).take n ++ ·)
      else none
  | budget, .lit a :: rs =>
      if 1 ≤ budget then (expandRuns parent plen (budget - 1) rs).map (a :: ·) else none

/-- `expandRuns` against the whole of `parent`. -/
def expandList {α : Type} (parent : List α) (bound : Nat) (rs : List (Run α)) : Option (List α) :=
  expandRuns parent parent.length bound rs

/-- A `BlockInv` stated against the invariant numbered `parent` (none: against the empty
invariant). -/
structure InvCode where
  parent : Option Nat := none
  srcDef : List (Run VReg) := []
  tgtOf : List (Run (VReg × SymExpr)) := []
  srcEq : List (Run (VReg × SymExpr)) := []
  facts : List (Run PFact) := []
  memEq : List (Run MemFact) := []
  deriving DecidableEq, Repr, Inhabited

/-- A `BlockPlan` whose entry invariant is the first of `invs` and whose after-call invariants
are the rest. -/
structure BlockCode where
  target : Label
  invs : List InvCode
  deriving DecidableEq, Repr, Inhabited

/-- A `FuncPlan` in coded form. Invariants are numbered in the order `expand` rebuilds them:
the blocks of `blocks` in index order, then `extra`, each block's invariants in list order. -/
structure PlanCode where
  blocks : Array (Option BlockCode)
  extra : List (Label × BlockCode) := []
  deriving DecidableEq, Repr, Inhabited

/-- Rebuild one invariant; `done` holds the invariants rebuilt so far. -/
def InvCode.expand (done : Array BlockInv) (bound : Nat) (c : InvCode) : Option BlockInv := do
  let base ← match c.parent with
    | none => some ({} : BlockInv)
    | some i => done[i]?
  return { srcDef := ← expandList base.srcDef bound c.srcDef
           tgtOf := ← expandList base.tgtOf bound c.tgtOf
           srcEq := ← expandList base.srcEq bound c.srcEq
           facts := ← expandList base.facts bound c.facts
           memEq := ← expandList base.memEq bound c.memEq }

/-- Rebuild a list of invariants in order, appending each to `done`. -/
def expandInvs (bound : Nat) : Array BlockInv → List InvCode → Option (Array BlockInv × List BlockInv)
  | done, [] => some (done, [])
  | done, c :: cs => do
      let inv ← c.expand done bound
      let (done', rest) ← expandInvs bound (done.push inv) cs
      return (done', inv :: rest)

/-- Rebuild one block plan; a block code with no invariant is refused. -/
def BlockCode.expand (done : Array BlockInv) (bound : Nat) (bc : BlockCode) :
    Option (Array BlockInv × BlockPlan) := do
  let (done', invs) ← expandInvs bound done bc.invs
  match invs with
  | [] => none
  | e :: rest => return (done', { target := bc.target, entryInv := e, afterCalls := rest })

/-- Rebuild the primary block plans in order. -/
def expandBlocks (bound : Nat) :
    Array BlockInv → List (Option BlockCode) → Option (Array BlockInv × List (Option BlockPlan))
  | done, [] => some (done, [])
  | done, none :: bs => do
      let (done', rest) ← expandBlocks bound done bs
      return (done', none :: rest)
  | done, some bc :: bs => do
      let (done1, bp) ← bc.expand done bound
      let (done', rest) ← expandBlocks bound done1 bs
      return (done', some bp :: rest)

/-- Rebuild the extra block plans in order. -/
def expandExtra (bound : Nat) : Array BlockInv → List (Label × BlockCode) → Option (List (Label × BlockPlan))
  | _, [] => some []
  | done, (l, bc) :: bs => do
      let (done1, bp) ← bc.expand done bound
      let rest ← expandExtra bound done1 bs
      return (l, bp) :: rest

/-- Rebuild the plan, each invariant list limited to `bound` items. -/
def PlanCode.expand (bound : Nat) (pc : PlanCode) : Option FuncPlan := do
  let (done, blocks) ← expandBlocks bound #[] pc.blocks.toList
  let extra ← expandExtra bound done pc.extra
  return { blocks := blocks.toArray, extra }

/-- The plan with every invariant stated in full. -/
def PlanCode.literal (pl : FuncPlan) : PlanCode :=
  let inv (i : BlockInv) : InvCode :=
    { srcDef := i.srcDef.map .lit, tgtOf := i.tgtOf.map .lit, srcEq := i.srcEq.map .lit
      facts := i.facts.map .lit, memEq := i.memEq.map .lit }
  let blk (bp : BlockPlan) : BlockCode :=
    { target := bp.target, invs := (bp.entryInv :: bp.afterCalls).map inv }
  { blocks := pl.blocks.map (·.map blk), extra := pl.extra.map fun (l, bp) => (l, blk bp) }

/-- Limit on each invariant list of a plan for `F → G`: twice the registers and straight-line
size of both functions. -/
def planListBound (F G : Func) : Nat :=
  2 * (funcRegBound F + funcRegBound G + F.size + G.size)

/-! ## Availability maps stated against earlier rows

An if-conversion availability map (one register list per block, checked by `checkAvailMap`)
travels as one row per block in block order, each row given as runs over an earlier row of the
same map (its parent) or over the empty list. `expandAvail` rebuilds the map with no search; it
refuses a parent that is not strictly earlier, a copy range outside the parent, and a row longer
than `availListBound`, and the rebuilt map is what `checkAvailMap` then checks. -/

/-- One row of an availability map, stated against the row numbered `parent` (none: against
the empty list). -/
structure AvailRow where
  parent : Option Nat := none
  runs : List (Run VReg) := []
  deriving DecidableEq, Repr, Inhabited

/-- Rebuild the rows in order, appending each to `done`. -/
def expandAvailRows (bound : Nat) : Array (List VReg) → List AvailRow → Option (Array (List VReg))
  | done, [] => some done
  | done, r :: rs => do
      let base ← match r.parent with
        | none => some []
        | some i => done[i]?
      let row ← expandList base bound r.runs
      expandAvailRows bound (done.push row) rs

/-- Limit on each row of an availability map of `F`: its register bound plus its parameter
count. -/
def availListBound (F : Func) : Nat := funcRegBound F + F.params.length

/-- The availability map of `F` that `rows` state; the empty map, which `checkAvailMap` refuses
for every function, if they do not expand. -/
def expandAvail (rows : List AvailRow) (F : Func) : Array (List VReg) :=
  (expandAvailRows (availListBound F) #[] rows).getD #[]

/-- The map with every row stated in full. -/
def AvailRow.literal (av : Array (List VReg)) : List AvailRow :=
  av.toList.map fun l => { runs := l.map .lit }

/-- One optimisation step. Every argument is an untrusted choice of the producer. -/
inductive Step where
  | inlineCall (fi blk pos : Nat)
  | inlineTail (fi blk : Nat)
  | versionOddFunc (fi : FunId) (oddParams : List VReg)
  | versionOddLoop (fi h : Nat) (idxs : List Nat) (outers : List VReg)
  | ifConv (fi b : Nat) (avail : List AvailRow)
  | unroll (fi h U : Nat)
  | stripMine (fi ph h b ivIdx step : Nat)
  | mergeJump (fi a b : Nat)
  | relabel (fi : FunId) (perm : List Label)
  | splitEdges (fi : FunId)
  | sinkLoad (fi b pos : Nat) (x : VReg) (w : Width) (ext : Ext) (addr : Addr) (t1 : Label)
      (inSub1 : Array Bool) (t2? : Option (Label × VReg)) (inSub2 : Array Bool)
  | check (fi : FunId) (patch : FuncPatch) (plan : PlanCode)
  deriving DecidableEq, Repr, Inhabited

abbrev Trace := List Step

def Step.kind : Step → String
  | .inlineCall .. => "inline-call"
  | .inlineTail .. => "inline-tail"
  | .versionOddFunc .. => "version-odd-func"
  | .versionOddLoop .. => "version-odd-loop"
  | .ifConv .. => "if-conv"
  | .unroll .. => "unroll"
  | .stripMine .. => "strip-mine"
  | .mergeJump .. => "merge-jump"
  | .relabel .. => "relabel"
  | .splitEdges .. => "split-edges"
  | .sinkLoad .. => "sink-load"
  | .check .. => "check"

/-- The validated replacement of function `fi` by `pt` applied to it, accepted only under the
plan `pc` expands to. The patch may grow the function only by blocks it lists, so the rebuilt
function's size is bounded by `F`'s and the patch's. After a call, the plan may use the call
summaries `progSums p` of the program the step applies to. -/
def checkStep (p : Program) (fi : FunId) (pt : FuncPatch) (pc : PlanCode) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      if pt.size ≤ F.blocks.size + pt.blocks.length then
        let G := pt.apply F
        match pc.expand (planListBound F G) with
        | none => none
        | some pl =>
            if checkFuncWithPlan F G pl #[] (some fi) then
              some { p with funcs := p.funcs.set! fi G }
            else if checkFuncWithPlan F G pl (progSums p) (some fi) then
              some { p with funcs := p.funcs.set! fi G }
            else none
      else none

/-- Apply one step; `none` refuses it. Unrolling is limited to factors `2..4`. -/
def applyStep (p : Program) : Step → Option Program
  | .inlineCall fi blk pos => inlineCallSite p fi blk pos
  | .inlineTail fi blk => inlineTailSite p fi blk
  | .versionOddFunc fi oddParams => versionOddFuncSite p fi oddParams
  | .versionOddLoop fi h idxs outers => versionOddLoopSite p fi h idxs outers
  | .ifConv fi b avail => ifConvDiamondSiteWith (expandAvail avail) p fi b
  | .unroll fi h U => if U ≤ 4 then unrollLoopSite p fi h U else none
  | .stripMine fi ph h b ivIdx step => stripMine4LoopSite p fi ph h b ivIdx step
  | .mergeJump fi a b => mergeJumpSite p fi a b
  | .relabel fi perm => relabelSite p fi perm
  | .splitEdges fi => some (splitCriticalEdgesAt p fi)
  | .sinkLoad fi b pos x w ext addr t1 inSub1 t2? inSub2 =>
      sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2
  | .check fi pt pl => checkStep p fi pt pl

/-- Whether step `s` applied to `p` would copy the code of a function into another function that
`deny` keeps it out of: the callee of the call an `inlineCall` step inlines, or of the tail call an
`inlineTail` step splices, read from `p` at the step's site. -/
def stepCopyDenied (deny : CopyDeny) (p : Program) : Step → Bool
  | .inlineCall fi blk pos =>
      match p.funcs[fi]? with
      | none => false
      | some caller =>
          match caller.blocks[blk]? with
          | none => false
          | some b =>
              match b.body[pos]? with
              | some (.call _ gi _) => gi != fi && copyDenied deny gi fi
              | _ => false
  | .inlineTail fi blk =>
      match p.funcs[fi]? with
      | none => false
      | some caller =>
          match caller.blocks[blk]? with
          | none => false
          | some b =>
              match b.term with
              | .tail gi _ => gi != fi && copyDenied deny gi fi
              | _ => false
  | _ => false

/-- Apply the steps of a trace in order under the copy gate `deny`, numbering them from `i` for
the refusal message. -/
def replaySteps (deny : CopyDeny) : Nat → Program → Trace → Except String Program
  | _, p, [] => .ok p
  | i, p, s :: t =>
      if stepCopyDenied deny p s then
        .error s!"lir.opt.trace: step {i} ({s.kind}) copies a function's code into a caller \
          the copy gate denies"
      else
        match applyStep p s with
        | none => .error s!"lir.opt.trace: step {i} ({s.kind}) refused"
        | some q => replaySteps deny (i + 1) q t

/-- **The optimisation checker.** Replays trace `t` on `p` under the copy gate `deny` and requires
the result to be well formed. -/
def replayTrace (deny : CopyDeny) (p : Program) (t : Trace) : Except String Program :=
  match replaySteps deny 0 p t with
  | .error e => .error e
  | .ok q =>
      match q.check with
      | .error msg => .error s!"lir.opt.trace: result not well-formed: {msg}"
      | .ok () => .ok q

/-- Clock map of one step: inlining `k ↦ 2k + 1`, unrolling by `U ≠ 0` `k ↦ Uk + (U - 1)`,
strip-mining `k ↦ 4k + 3`, otherwise the identity. -/
def stepClock : Step → Nat → Nat
  | .inlineCall .., k => 2 * k + 1
  | .inlineTail .., k => 2 * k + 1
  | .unroll _ _ U, k => if U = 0 then k else U * k + (U - 1)
  | .stripMine .., k => 4 * k + 3
  | .relabel _ perm, k => if perm.length = 0 then k else perm.length * k + perm.length
  | _, k => k

/-- Clock map of a trace: the first step's map outermost. -/
def traceClock : Trace → Nat → Nat
  | [], k => k
  | s :: t, k => stepClock s (traceClock t k)

end IxCC.Lir.Opt
