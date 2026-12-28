import IxCC.Xv.Select.Basic

/-!
# Cross-Block `XMM` Loop Promotion (`Xv.Select.LoopXmm`)

Translation-validated cross-block register promotion for 16-byte SIMD rows
accessed inside call-free, `.vec16`-free natural loops in `Xv.Func VReg`.

Given a natural loop `L = (header, bodyBlocks)` with a loop-invariant base
pointer `base` and `1 ≤ K ≤ 14` pairwise-disjoint 16-byte rows `(base, disp_r)`
accessed via `.vec (.vload128 ...)` / `.vec (.vstore128 ...)`:
1. Assigns dedicated physical registers `p_r ∈ xmm0..xmm14` disjoint from all
   loop scratch `xmm`s and not read outside `L`.
2. Hoists `.vec (.vload128 p_r (base + disp_r))` to a 0-tick preheader (guarded
   on entry for top-tested `while` loops so zero-trip loops never perform
   speculative memory accesses).
3. Rewrites in-loop `.vload128 d (base + disp_r)` to `.vmov d p_r` (dropping
   `vmov p_r p_r`) and `.vstore128 (base + disp_r) s` to `.vmov p_r s`.
4. Sinks `.vec (.vstore128 (base + disp_r) p_r)` to a 0-tick exit block for
   every modified row.

Soundness (`Xv.Select.Proof.LoopXmm`) depends exclusively on the decidable,
fail-closed validator `validateLoopXmm`, preserving the exact identity clock
(`Sem.Sim Eq id`) and strict SSA well-formedness.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.LoopXmm

open IxCC.Lir (VReg Label)
open IxCC.Xv

/-! ## Promotion Plan & Row Metadata -/

/-- One promoted 16-byte memory row `[base + disp, base + disp + 16)` held in
dedicated physical register `reg` for the duration of the loop. -/
structure PromotedRow where
  disp : Int32
  reg : X86.XMM
  modified : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Complete rewrite plan validated by `validateLoopXmm`. -/
structure LoopPlan where
  header : Label
  bodyBlocks : List Label
  entryPred : Label
  entryArgs : List VReg
  exitTarget : Label
  exitArgs : List VReg
  /-- `false`: bottom-tested loop (`header` directly executes promoted rows).
  `true`: top-tested loop (`header` is a pure flags-only `jcc` guard branching
  between `exitTarget` and `entryBody`, and `entryBody` executes promoted rows). -/
  guarded : Bool
  entryBody : Label
  base : Base VReg
  rows : List PromotedRow
  deriving DecidableEq, Repr, Inhabited

/-- Candidate physical XMM registers (`xmm0..xmm14`); `xmm15` is reserved as scratch. -/
def allocXmms : List X86.XMM :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14]

/-- Canonical 16-byte addressing mode `[base + disp]` with no index register. -/
def rowAmode (base : Base VReg) (disp : Int32) : Amode VReg :=
  { base := some base, index := none, disp }

/-- Signed 32-bit interval disjointness: `[d1, d1 + w1)` and `[d2, d2 + w2)` do not
overlap in exact integer arithmetic (and hence modulo `2^64` for `w1, w2 ≤ 16`). -/
def rangesDisjointInt32 (d1 : Int32) (w1 : Nat) (d2 : Int32) (w2 : Nat) : Bool :=
  decide (d1.toInt + w1 ≤ d2.toInt ∨ d2.toInt + w2 ≤ d1.toInt)

/-- Look up whether `a` matches one of the promoted rows `(base, disp_r)`. -/
def findPromotedRow? (base : Base VReg) (rows : List PromotedRow) (a : Amode VReg) :
    Option PromotedRow :=
  rows.find? fun r => a == rowAmode base r.disp

/-- Check that a list has no duplicate elements. -/
def distinctList {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinctList xs

/-- Check pairwise 16-byte disjointness of all promoted row displacements. -/
def rowsPairwiseDisjoint : List PromotedRow → Bool
  | [] => true
  | r :: rs =>
      rs.all (fun r' => rangesDisjointInt32 r.disp 16 r'.disp 16) &&
      rowsPairwiseDisjoint rs

/-! ## XMM and Memory Footprint Predicates -/

/-- All physical `XMM` registers read or written by a `VecInst`. -/
def vecInstXmms : VecInst VReg → List X86.XMM
  | .vload128 d _ | .vzero d | .vmovdFromGpr d _ | .vmovqFromGpr d _ => [d]
  | .vstore128 _ s | .vmovdToGpr _ s | .vmovqToGpr _ s | .vpmovmskb _ s => [s]
  | .vmov d s | .vbin _ d s | .vpshufd d s _ => [d, s]
  | .vshift _ d _ => [d]

/-- All physical `XMM` registers read by a `VecInst`. -/
def vecInstReadXmms : VecInst VReg → List X86.XMM
  | .vload128 _ _ | .vzero _ | .vmovdFromGpr _ _ | .vmovqFromGpr _ _ => []
  | .vstore128 _ s | .vmov _ s | .vpshufd _ s _
  | .vmovdToGpr _ s | .vmovqToGpr _ s | .vpmovmskb _ s => [s]
  | .vbin _ d s => [d, s]
  | .vshift _ d _ => [d]

/-- True iff no `XArg` in `args` is a memory operand. -/
def xargsNoMem (args : List (XArg VReg)) : Bool :=
  args.all fun a => match a with | .m _ => false | _ => true

/-- The 64-bit `lea r64, [m]` row (computes effective address without touching memory). -/
def leaOp : X86.Op := { mn := .lea, w := .w64, form := .RM }

/-- True iff `o` with `args` is stack-free and accesses no memory (`lea` only computes an address). -/
def opNoMem (o : X86.Op) (args : List (XArg VReg)) : Bool :=
  (X86.desc o).stack == .none && (o == leaOp || xargsNoMem args)

/-- Whether an `Xv` instruction inside the promoted loop is memory-safe and
XMM-disjoint with respect to `(base, rows)`. -/
def instSafeInLoop (base : Base VReg) (rows : List PromotedRow) (i : Inst VReg) : Bool :=
  let pregs := rows.map (·.reg)
  match i with
  | .call .. => false
  | .externCall .. => false
  | .vec16 .. => false
  | .move .. | .zero _ => true
  | .op o _ args => opNoMem o args
  | .fused p pargs c _ cargs => opNoMem p pargs && opNoMem c cargs
  | .chain parts => parts.all fun (o, _, args) => opNoMem o args
  | .vec (.vload128 d a) =>
      match findPromotedRow? base rows a with
      | some r => !pregs.contains d || d == r.reg
      | none =>
          !pregs.contains d &&
          (a.base == some base) && a.index.isNone &&
          rows.all fun r => !r.modified || rangesDisjointInt32 a.disp 16 r.disp 16
  | .vec (.vstore128 a s) =>
      match findPromotedRow? base rows a with
      | some r => r.modified && !pregs.contains s
      | none =>
          !pregs.contains s &&
          (a.base == some base) && a.index.isNone &&
          rows.all fun r => rangesDisjointInt32 a.disp 16 r.disp 16
  | .vec vi =>
      (vecInstXmms vi).all (!pregs.contains ·)

/-- Whether a terminator inside the promoted loop is memory-free and stays within
the function (no `.ret`, `.tail`, `.fail`, `.trap`). -/
def termSafeInLoop : Term VReg → Bool
  | .jmp _ => true
  | .jcc p pargs _ _ _ _ => (X86.desc p).stack == .none && xargsNoMem pargs
  | .ret _ | .tail .. | .fail _ | .trap => false

/-- Parallel substitution of `params` by `args` on a single `VReg`. -/
def substVReg : List VReg → List VReg → VReg → VReg
  | p :: ps, a :: as, x => if x == p then a else substVReg ps as x
  | _, _, x => x

/-- Substitute `params` by `args` inside an `Amode`. -/
def substAmode (params args : List VReg) (a : Amode VReg) : Amode VReg :=
  { a with
    base := a.base.map fun
      | .r v => .r (substVReg params args v)
      | .ctx => .ctx
    index := a.index.map fun (v, s) => (substVReg params args v, s) }

/-- Substitute `params` by `args` inside an `XArg`. -/
def substXArg (params args : List VReg) : XArg VReg → XArg VReg
  | .r v => .r (substVReg params args v)
  | .m a => .m (substAmode params args a)
  | .i w => .i w

/-- All `VReg`s read anywhere in a block (body, terminator, and edge args). -/
def blockAllUses (b : Block VReg) : List VReg :=
  b.body.toList.flatMap Inst.uses ++ b.term.uses ++ b.term.edgeUses

/-- Whether `base` is not defined anywhere inside `b`. -/
def baseInvariantInBlock (base : Base VReg) (b : Block VReg) : Bool :=
  match base with
  | .ctx => true
  | .r v =>
      !b.params.contains v &&
      b.body.toList.all (fun i => !i.defs.contains v) &&
      !b.term.defs.contains v

/-! ## Decidable Fail-Closed Validator (`validateLoopXmm`) -/

/-- Whether `body` contains a `.vec (.vload128 _ (rowAmode base disp))` instruction. -/
def bodyLoadsRow (base : Base VReg) (disp : Int32) (body : Array (Inst VReg)) : Bool :=
  body.toList.any fun
    | .vec (.vload128 _ a) => a == rowAmode base disp
    | _ => false

/-- Whether `body` contains a `.vec (.vstore128 (rowAmode base disp) _)` instruction. -/
def bodyStoresRow (base : Base VReg) (disp : Int32) (body : Array (Inst VReg)) : Bool :=
  body.toList.any fun
    | .vec (.vstore128 a _) => a == rowAmode base disp
    | _ => false

/-- Soundness gate for `applyPlan`: every simulation proof in
`Xv.Select.Proof.LoopXmm` depends solely on `validateLoopXmm f plan = true`. -/
def validateLoopXmm (f : Func VReg) (plan : LoopPlan) : Bool :=
  let n := f.blocks.size
  let pregs := plan.rows.map (·.reg)
  -- 1. Promoted rows well-formed: 1 ≤ K ≤ 14, xmm0..xmm14, distinct regs, disjoint 16B ranges.
  decide (1 ≤ plan.rows.length) &&
  decide (plan.rows.length ≤ 14) &&
  pregs.all (· != .xmm15) &&
  distinctList pregs &&
  rowsPairwiseDisjoint plan.rows &&
  plan.rows.all (fun r => !r.modified || !(rowAmode plan.base r.disp).hitsProtectedCtx 16) &&
  -- 2. CFG label bounds and loop membership.
  decide (0 < plan.header) &&
  decide (plan.header < plan.exitTarget) &&
  decide (plan.exitTarget < n) &&
  decide (plan.entryPred < plan.header) &&
  distinctList plan.bodyBlocks &&
  plan.bodyBlocks.contains plan.header &&
  plan.bodyBlocks.contains plan.entryBody &&
  !plan.bodyBlocks.contains 0 &&
  !plan.bodyBlocks.contains plan.entryPred &&
  !plan.bodyBlocks.contains plan.exitTarget &&
  plan.bodyBlocks.all (fun l => decide (plan.header ≤ l && l < plan.exitTarget)) &&
  -- 3. Entry predecessor, header, and entryBody blocks exist and match mode.
  match f.blocks[plan.entryPred]?, f.blocks[plan.header]?, f.blocks[plan.entryBody]? with
  | some predBlk, some hdrBlk, some entryBlk =>
      (predBlk.term == .jmp { target := plan.header, args := plan.entryArgs }) &&
      (plan.entryArgs.length == hdrBlk.params.length) &&
      -- 4. External blocks: no other block enters the loop, and no outside `.vec` reads `pregs`.
      (List.range n).all (fun l =>
        if plan.bodyBlocks.contains l then true
        else
          match f.blocks[l]? with
          | none => false
          | some b =>
              b.term.edges.all (fun e =>
                !plan.bodyBlocks.contains e.target ||
                (l == plan.entryPred && e.target == plan.header && e.args == plan.entryArgs)) &&
              b.body.toList.all (fun i =>
                match i with
                | .vec vi => (vecInstReadXmms vi).all (!pregs.contains ·)
                | _ => true)) &&
      -- 5. Loop blocks: safe instructions/terminators, invariant base, single forward exit target.
      plan.bodyBlocks.all (fun l =>
        match f.blocks[l]? with
        | none => false
        | some b =>
            termSafeInLoop b.term &&
            baseInvariantInBlock plan.base b &&
            b.body.toList.all (instSafeInLoop plan.base plan.rows) &&
            b.term.edges.all (fun e =>
              plan.bodyBlocks.contains e.target ||
              (e.target == plan.exitTarget && e.args == plan.exitArgs))) &&
      -- 6. Mode-specific guard & non-speculation checks.
      (if !plan.guarded then
         plan.entryBody == plan.header
       else
         hdrBlk.body.isEmpty &&
         distinctList hdrBlk.params &&
         plan.exitArgs.isEmpty &&
         decide (plan.header < plan.entryBody) &&
         (match hdrBlk.term with
          | .jcc p pargs [] _ t e =>
              (X86.desc p).stack == .none && xargsNoMem pargs &&
              ((t == { target := plan.exitTarget, args := [] } &&
                e == { target := plan.entryBody, args := [] }) ||
               (e == { target := plan.exitTarget, args := [] } &&
                t == { target := plan.entryBody, args := [] }))
          | _ => false) &&
         -- No outside block reads `hdrBlk.params` (keeps zero-trip bypass exact).
         (List.range n).all (fun l =>
           if plan.bodyBlocks.contains l then true
           else
             match f.blocks[l]? with
             | none => false
             | some b =>
                 let uses := blockAllUses b
                 hdrBlk.params.all (!uses.contains ·))) &&
      -- 7. Guaranteed memory execution on entry to `entryBody` (proves readability & writability).
      plan.rows.all (fun r =>
        bodyLoadsRow plan.base r.disp entryBlk.body &&
        (!r.modified || bodyStoresRow plan.base r.disp entryBlk.body))
  | _, _, _ => false

/-! ## CFG & Instruction Rewrite (`applyPlan`) -/

/-- Number of synthetic blocks inserted immediately before `plan.header`. -/
def preInsertCount (guarded : Bool) : Nat :=
  if guarded then 3 else 1

/-- Strictly order-preserving label map from original `f` to rewritten `applyPlan f plan`. -/
def mapLabel (header exitTarget : Label) (guarded : Bool) (l : Label) : Label :=
  let kPre := preInsertCount guarded
  if l < header then l
  else if l < exitTarget then l + kPre
  else l + kPre + 1

/-- Label of the synthetic preheader block (holds hoisted `.vload128`s). -/
def preheaderLabel (plan : LoopPlan) : Label :=
  if plan.guarded then plan.header + 2 else plan.header

/-- Label of the synthetic entry guard block (only used when `plan.guarded = true`). -/
def entryGuardLabel (plan : LoopPlan) : Label := plan.header

/-- Label of the zero-trip exit bypass block (only used when `plan.guarded = true`). -/
def exitBypassLabel (plan : LoopPlan) : Label := plan.header + 1

/-- Label of the synthetic exit sink block (holds sunk `.vstore128`s for modified rows). -/
def exitSinkLabel (plan : LoopPlan) : Label :=
  plan.exitTarget + preInsertCount plan.guarded

/-- Rewrite one instruction inside `plan.bodyBlocks`, replacing promoted
`.vload128`/`.vstore128` with `.vmov` (dropping `vmov p_r p_r`). -/
def rewriteLoopInst (base : Base VReg) (rows : List PromotedRow) : Inst VReg → List (Inst VReg)
  | .vec (.vload128 d a) =>
      match findPromotedRow? base rows a with
      | some r => if d == r.reg then [] else [.vec (.vmov d r.reg)]
      | none => [.vec (.vload128 d a)]
  | .vec (.vstore128 a s) =>
      match findPromotedRow? base rows a with
      | some r => if s == r.reg then [] else [.vec (.vmov r.reg s)]
      | none => [.vec (.vstore128 a s)]
  | i => [i]

/-- Rewrite a loop block's body by replacing promoted memory ops with register moves. -/
def rewriteLoopBody (base : Base VReg) (rows : List PromotedRow) (body : Array (Inst VReg)) :
    Array (Inst VReg) :=
  (body.toList.flatMap (rewriteLoopInst base rows)).toArray

/-- Rewrite a CFG edge from block `srcLabel`. -/
def rewriteEdge (plan : LoopPlan) (srcLabel : Label) (e : Edge VReg) : Edge VReg :=
  let inLoop := plan.bodyBlocks.contains srcLabel
  if !inLoop && srcLabel == plan.entryPred && e.target == plan.header then
    if plan.guarded then
      { target := entryGuardLabel plan, args := [] }
    else
      { target := preheaderLabel plan, args := [] }
  else if inLoop && e.target == plan.exitTarget then
    { target := exitSinkLabel plan, args := [] }
  else
    { e with target := mapLabel plan.header plan.exitTarget plan.guarded e.target }

/-- Rewrite a terminator's outgoing edges. -/
def rewriteTerm (plan : LoopPlan) (srcLabel : Label) : Term VReg → Term VReg
  | .jmp e => .jmp (rewriteEdge plan srcLabel e)
  | .jcc p pargs defs c t e =>
      .jcc p pargs defs c (rewriteEdge plan srcLabel t) (rewriteEdge plan srcLabel e)
  | t => t

/-- Rewrite original block `l`. -/
def rewriteOrigBlock (plan : LoopPlan) (l : Label) (b : Block VReg) : Block VReg :=
  let body' :=
    if plan.bodyBlocks.contains l then rewriteLoopBody plan.base plan.rows b.body
    else b.body
  { b with body := body', term := rewriteTerm plan l b.term }

/-- Hoisted `.vload128` instructions placed in the preheader. -/
def hoistedLoads (plan : LoopPlan) : Array (Inst VReg) :=
  (plan.rows.map fun r => Inst.vec (.vload128 r.reg (rowAmode plan.base r.disp))).toArray

/-- Sunk `.vstore128` instructions placed in the exit sink block (modified rows only). -/
def sunkStores (plan : LoopPlan) : Array (Inst VReg) :=
  (plan.rows.filterMap fun r =>
    if r.modified then some (Inst.vec (.vstore128 (rowAmode plan.base r.disp) r.reg))
    else none).toArray

/-- Build the preheader block. -/
def mkPreheader (plan : LoopPlan) : Block VReg :=
  { params := []
    body := hoistedLoads plan
    term := .jmp { target := mapLabel plan.header plan.exitTarget plan.guarded plan.header
                   args := plan.entryArgs } }

/-- Build the exit sink block. -/
def mkExitSink (plan : LoopPlan) : Block VReg :=
  { params := []
    body := sunkStores plan
    term := .jmp { target := mapLabel plan.header plan.exitTarget plan.guarded plan.exitTarget
                   args := plan.exitArgs } }

/-- Build the zero-trip bypass block (Mode 2). -/
def mkExitBypass (plan : LoopPlan) : Block VReg :=
  { params := []
    body := #[]
    term := .jmp { target := mapLabel plan.header plan.exitTarget plan.guarded plan.exitTarget
                   args := [] } }

/-- Build the zero-trip entry guard block (Mode 2) by substituting `header.params`
with `plan.entryArgs` in `header.term`. -/
def mkEntryGuard (hdrBlk : Block VReg) (plan : LoopPlan) : Block VReg :=
  let term' := match hdrBlk.term with
    | .jcc p pargs [] c t _ =>
        let pargs' := pargs.map (substXArg hdrBlk.params plan.entryArgs)
        let exitOnTrue := t.target == plan.exitTarget
        let t' : Edge VReg :=
          if exitOnTrue then { target := exitBypassLabel plan, args := [] }
          else { target := preheaderLabel plan, args := [] }
        let e' : Edge VReg :=
          if exitOnTrue then { target := preheaderLabel plan, args := [] }
          else { target := exitBypassLabel plan, args := [] }
        Term.jcc p pargs' [] c t' e'
    | _ => .trap
  { params := [], body := #[], term := term' }

/-- Apply a validated `LoopPlan` to `f`, inserting the preheader (and entry guard /
bypass in guarded mode) before `plan.header` and the exit sink block before
`plan.exitTarget`. -/
def applyPlan (f : Func VReg) (plan : LoopPlan) : Func VReg :=
  let orig := f.blocks.toList.zipIdx.map fun (b, l) => rewriteOrigBlock plan l b
  let beforeHdr := orig.take plan.header
  let mid := (orig.drop plan.header).take (plan.exitTarget - plan.header)
  let afterExit := orig.drop plan.exitTarget
  let insertedPre : List (Block VReg) :=
    if plan.guarded then
      match f.blocks[plan.header]? with
      | some hdrBlk => [mkEntryGuard hdrBlk plan, mkExitBypass plan, mkPreheader plan]
      | none => [mkPreheader plan]
    else [mkPreheader plan]
  let blocks' := beforeHdr ++ insertedPre ++ mid ++ [mkExitSink plan] ++ afterExit
  { f with blocks := blocks'.toArray }

/-! ## Heuristic Plan Discovery (`findPlan?`) -/

/-- Compute predecessors of each block in `f`. -/
def buildPreds (f : Func VReg) : Array (List Label) :=
  let n := f.blocks.size
  (List.range n).foldl (init := Array.replicate n []) fun acc l =>
    match f.blocks[l]? with
    | none => acc
    | some b =>
        b.term.succs.foldl (init := acc) fun acc2 t =>
          if h : t < acc2.size then
            let prev := acc2[t]
            if prev.contains l then acc2 else acc2.set t (l :: prev)
          else acc2

/-- Compute natural loop body blocks for header `h` via bounded backward worklist
from all back-edge latches `l ≥ h`. -/
def collectNaturalLoop (preds : Array (List Label)) (h : Label) (latches : List Label) :
    List Label :=
  let rec go : Nat → List Label → List Label → List Label
    | 0, _, visited => visited
    | _ + 1, [], visited => visited
    | fuel + 1, cur :: wl, visited =>
        if cur == h then go fuel wl visited
        else
          let ps := preds[cur]?.getD []
          let (wl', vis') := ps.foldl (init := (wl, visited)) fun (w, v) p =>
            if v.contains p then (w, v) else (p :: w, p :: v)
          go fuel wl' vis'
  let initVis := latches.foldl (init := [h]) fun acc l => if acc.contains l then acc else l :: acc
  let raw := go (preds.size * preds.size + 1) latches initVis
  raw.mergeSort (· ≤ ·)

/-- Collect candidate 16-byte rows `(base, disp, modified)` accessed via
`.vec (.vload128 ...)` / `.vec (.vstore128 ...)` inside `bodyBlocks`, grouped by
base pointer. -/
def collectCandidateRows (f : Func VReg) (bodyBlocks : List Label) :
    List (Base VReg × List (Int32 × Bool)) :=
  let allOps : List (Base VReg × Int32 × Bool) :=
    bodyBlocks.flatMap fun l =>
      match f.blocks[l]? with
      | none => []
      | some b =>
          b.body.toList.filterMap fun
            | .vec (.vload128 _ a) =>
                match a.base, a.index with
                | some base, none => some (base, a.disp, false)
                | _, _ => none
            | .vec (.vstore128 a _) =>
                match a.base, a.index with
                | some base, none => some (base, a.disp, true)
                | _, _ => none
            | _ => none
  let bases := allOps.foldl (init := []) fun acc (b, _, _) =>
    if acc.contains b then acc else acc ++ [b]
  bases.map fun base =>
    let ops := allOps.filter fun (b, _, _) => b == base
    let disps := ops.foldl (init := []) fun acc (_, d, _) =>
      if acc.contains d then acc else acc ++ [d]
    let rows := disps.map fun d =>
      let isMod := ops.any fun (_, d', m) => d' == d && m
      (d, isMod)
    (base, rows)

/-- Collect all `XMM` registers used inside `bodyBlocks` or read outside `bodyBlocks`. -/
def unavailableXmms (f : Func VReg) (bodyBlocks : List Label) : List X86.XMM :=
  (List.range f.blocks.size).foldl (init := []) fun acc l =>
    match f.blocks[l]? with
    | none => acc
    | some b =>
        let regs :=
          if bodyBlocks.contains l then
            b.body.toList.flatMap fun
              | .vec vi => vecInstXmms vi
              | _ => []
          else
            b.body.toList.flatMap fun
              | .vec vi => vecInstReadXmms vi
              | _ => []
        regs.foldl (init := acc) fun a r => if a.contains r then a else r :: a

/-- Try building a validated `LoopPlan` for candidate header `h`. -/
def tryHeader (f : Func VReg) (preds : Array (List Label)) (h : Label) : Option LoopPlan := do
  guard (0 < h)
  let ps := preds[h]?.getD []
  let latches := ps.filter (· ≥ h)
  guard (!latches.isEmpty)
  let bodyBlocks := collectNaturalLoop preds h latches
  let extPreds := ps.filter (!bodyBlocks.contains ·)
  let entryPred ← match extPreds with
    | [p] => some p
    | _ => none
  let predBlk ← f.blocks[entryPred]?
  let entryArgs ← match predBlk.term with
    | .jmp e => if e.target == h then some e.args else none
    | _ => none
  -- Collect external exit edges from `bodyBlocks`.
  let exitEdges : List (Label × Edge VReg) :=
    bodyBlocks.flatMap fun l =>
      match f.blocks[l]? with
      | none => []
      | some b =>
          b.term.edges.filterMap fun e =>
            if bodyBlocks.contains e.target then none else some (l, e)
  let (_, firstExit) ← exitEdges.head?
  let exitTarget := firstExit.target
  let exitArgs := firstExit.args
  guard (exitEdges.all fun (_, e) => e.target == exitTarget && e.args == exitArgs)
  let hdrBlk ← f.blocks[h]?
  -- Determine direct vs guarded mode.
  let (guarded, entryBody) :=
    if hdrBlk.body.isEmpty then
      match hdrBlk.term with
      | .jcc _ _ [] _ t e =>
          if t.target == exitTarget && bodyBlocks.contains e.target then (true, e.target)
          else if e.target == exitTarget && bodyBlocks.contains t.target then (true, t.target)
          else (false, h)
      | _ => (false, h)
    else (false, h)
  let entryBlk ← f.blocks[entryBody]?
  let unavail := unavailableXmms f bodyBlocks
  let freeRegs := allocXmms.filter (!unavail.contains ·)
  let cands := collectCandidateRows f bodyBlocks
  cands.findSome? fun (base, rawRows) =>
    -- Keep only rows that are unconditionally loaded (and stored if modified) in `entryBody`.
    let elig := rawRows.filter fun (d, m) =>
      bodyLoadsRow base d entryBlk.body && (!m || bodyStoresRow base d entryBlk.body)
    -- Select a maximal pairwise-disjoint prefix fitting in `freeRegs` (up to 14).
    let chosen := elig.foldl (init := ([] : List (Int32 × Bool))) fun acc (d, m) =>
      if acc.length < freeRegs.length && acc.length < 14 &&
         acc.all (fun (d', _) => rangesDisjointInt32 d 16 d' 16) then
        acc ++ [(d, m)]
      else acc
    if chosen.isEmpty then none
    else
      let promoted := (chosen.zip freeRegs).map fun ((d, m), reg) =>
        { disp := d, reg, modified := m : PromotedRow }
      let plan : LoopPlan := {
        header := h
        bodyBlocks
        entryPred
        entryArgs
        exitTarget
        exitArgs
        guarded
        entryBody
        base
        rows := promoted
      }
      if validateLoopXmm f plan then some plan else none

private def hasVecMem (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b =>
    b.body.toList.any fun
      | .vec (.vload128 _ _) | .vec (.vstore128 _ _) => true
      | _ => false

/-- Find the first valid cross-block XMM loop promotion plan in `f`. -/
def findPlan? (f : Func VReg) : Option LoopPlan :=
  if !hasVecMem f then none
  else
    let preds := buildPreds f
    (List.range f.blocks.size).findSome? (tryHeader f preds)

/-- Promote loop-invariant 16-byte SIMD rows to dedicated `XMM` registers in `f`,
gated unconditionally on `validateLoopXmm`. -/
def optFunc (f : Func VReg) : Func VReg :=
  match findPlan? f with
  | some plan => if validateLoopXmm f plan then applyPlan f plan else f
  | none => f

/-- Apply `optFunc` to every function in an `Xv` program. -/
def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

end IxCC.Xv.Select.LoopXmm
