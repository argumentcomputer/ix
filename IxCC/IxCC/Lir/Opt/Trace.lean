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
function, its relational plan travels with it, and the step is accepted only if the trusted
validator `checkFuncWithPlan` accepts the plan.

`replayTrace` applies the steps in order and refuses the first one that does not apply; it never
searches for sites, builds candidates or infers plans. One whole-program well-formedness check
closes the replay: no step's correctness depends on the well-formedness of the program it is
applied to (`replayTrace_sim` in `Lir.Proof.Opt.Trace`).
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

/-- One optimisation step. Every argument is an untrusted choice of the producer. -/
inductive Step where
  | inlineCall (fi blk pos : Nat)
  | inlineTail (fi blk : Nat)
  | versionOddFunc (fi : FunId) (oddParams : List VReg)
  | versionOddLoop (fi h : Nat) (idxs : List Nat) (outers : List VReg)
  | ifConv (fi b : Nat)
  | unroll (fi h U : Nat)
  | stripMine (fi ph h b ivIdx step : Nat)
  | mergeJump (fi a b : Nat)
  | splitEdges (fi : FunId)
  | sinkLoad (fi b pos : Nat) (x : VReg) (w : Width) (ext : Ext) (addr : Addr) (t1 : Label)
      (inSub1 : Array Bool) (t2? : Option (Label × VReg)) (inSub2 : Array Bool)
  | check (fi : FunId) (patch : FuncPatch) (plan : FuncPlan)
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
  | .splitEdges .. => "split-edges"
  | .sinkLoad .. => "sink-load"
  | .check .. => "check"

/-- The validated replacement of function `fi` by `pt` applied to it, accepted only under `pl`. -/
def checkStep (p : Program) (fi : FunId) (pt : FuncPatch) (pl : FuncPlan) : Option Program :=
  match p.funcs[fi]? with
  | none => none
  | some F =>
      let G := pt.apply F
      if checkFuncWithPlan F G pl then some { p with funcs := p.funcs.set! fi G } else none

/-- Apply one step; `none` refuses it. Unrolling is limited to factors `2..4`. -/
def applyStep (p : Program) : Step → Option Program
  | .inlineCall fi blk pos => inlineCallSite p fi blk pos
  | .inlineTail fi blk => inlineTailSite p fi blk
  | .versionOddFunc fi oddParams => versionOddFuncSite p fi oddParams
  | .versionOddLoop fi h idxs outers => versionOddLoopSite p fi h idxs outers
  | .ifConv fi b => ifConvDiamondSite p fi b
  | .unroll fi h U => if U ≤ 4 then unrollLoopSite p fi h U else none
  | .stripMine fi ph h b ivIdx step => stripMine4LoopSite p fi ph h b ivIdx step
  | .mergeJump fi a b => mergeJumpSite p fi a b
  | .splitEdges fi => some (splitCriticalEdgesAt p fi)
  | .sinkLoad fi b pos x w ext addr t1 inSub1 t2? inSub2 =>
      sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2
  | .check fi pt pl => checkStep p fi pt pl

/-- Apply the steps of a trace in order, numbering them from `i` for the refusal message. -/
def replaySteps : Nat → Program → Trace → Except String Program
  | _, p, [] => .ok p
  | i, p, s :: t =>
      match applyStep p s with
      | none => .error s!"lir.opt.trace: step {i} ({s.kind}) refused"
      | some q => replaySteps (i + 1) q t

/-- **The optimisation checker.** Replays trace `t` on `p` and requires the result to be well
formed. -/
def replayTrace (p : Program) (t : Trace) : Except String Program :=
  match replaySteps 0 p t with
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
  | _, k => k

/-- Clock map of a trace: the first step's map outermost. -/
def traceClock : Trace → Nat → Nat
  | [], k => k
  | s :: t, k => stepClock s (traceClock t k)

end IxCC.Lir.Opt
