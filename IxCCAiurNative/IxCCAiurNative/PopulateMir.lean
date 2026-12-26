import Aiur.AST
import Aiur.Trace.Compile
import Aiur.Execution.CleanRoomInterp
import Aiur.Modules.Link
import IxMP.Field.Goldilocks
import IxCCAiurNative.ArtifactDecode
import Std.Data.HashMap

/-!
# `IxCCAiurNative.PopulateMir`: Backend-Agnostic Acyclic Predicated Per-Row `AiurPopulateMir`

Cleanly separated from `ExecMir`, with ZERO `IxCC.Lir` or `IxCC.X86` imports so BOTH:
1. **`0.6` CPU Lowering (`LowerPopulate.lean`)**: `IxCC.Lir` + Montgomery `B = 256` batch `inv`
   + 8-lane AVX-512 `LeafKernel` SoA column writers + `ProverShell` `1T..32T` row-stripe parallelism;
2. **`0.7` GPU Lowering (`SimtMir → PTX 8.4+ / SPIR-V 1.6`)**: 1-lane-per-row SIMT trace
   population with `.global.nc` callee descriptors
can consume `PopulatePlan` (`AiurPopulateMir`) verbatim!

Supports:
- Direct lowering from `Aiur.Trace.Compile` (`Aiur.Trace.Result`, ALL 8 `Aiur.Trace.Operation`
  constructors: `assign`, `inverse`, `choose`, `failure`, `call`, `store`, `load`, `hint`)
  with exact `ScopeId` activation predicates and auxiliary/multiplicity columns;
- Automatic decomposition of pure Goldilocks polynomial/predicated/choice/inversion steps into
  3-address **`VecTileOp`** column-tile stages (`B = 256` rows per tile) for 8-lane AVX-512
  column writers and Montgomery batch inversion;
- Total pure-Lean reference evaluator (`evalPopulatePlanRef`) + exact 64B-aligned SoA matrix
  encoder (`encodeSoaMatrixBytes`) matching `Aiur.Execution.CleanRoom.evalTraceSteps`.
-/

set_option autoImplicit false

namespace IxCCAiurNative

open IxMP.Field
open Aiur

/-! ## Core Backend-Agnostic `AiurPopulateMir` IR -/

/-- Column index in the Stage-1 SoA Goldilocks trace matrix. -/
abbrev ColId := Nat

/-- Canonical Goldilocks arithmetic helpers over `UInt64`. -/
def glAddU64 (a b : UInt64) : UInt64 := (Goldilocks.add ⟨a⟩ ⟨b⟩).val
def glSubU64 (a b : UInt64) : UInt64 := (Goldilocks.sub ⟨a⟩ ⟨b⟩).val
def glMulU64 (a b : UInt64) : UInt64 := (Goldilocks.mul ⟨a⟩ ⟨b⟩).val
def glNegU64 (a : UInt64) : UInt64 := (Goldilocks.neg ⟨a⟩).val
def glInvU64 (a : UInt64) : UInt64 := if a == 0 then 0 else (Goldilocks.inv ⟨a⟩).val

/-- Acyclic per-row Goldilocks expression DAG over constants and already-populated columns. -/
inductive PopExpr where
  | const (val : UInt64)
  | col (c : ColId)
  | add (a b : PopExpr)
  | sub (a b : PopExpr)
  | mul (a b : PopExpr)
  | neg (a : PopExpr)
  | eqZero (a : PopExpr)
  | select (cond t f : PopExpr)
  deriving Repr, BEq, Inhabited

/-- Simplify an acyclic `PopExpr` via canonical Goldilocks constant folding and algebraic identities. -/
def PopExpr.simplify : PopExpr → PopExpr
  | .const v => .const (Goldilocks.canonicalize ⟨v⟩).val
  | .col c => .col c
  | .neg a =>
      match a.simplify with
      | .const v => .const (glNegU64 v)
      | a' => .neg a'
  | .eqZero a =>
      match a.simplify with
      | .const v => .const (if v == 0 then 1 else 0)
      | a' => .eqZero a'
  | .add a b =>
      match a.simplify, b.simplify with
      | .const x, .const y => .const (glAddU64 x y)
      | .const 0, b' => b'
      | a', .const 0 => a'
      | a', b' => .add a' b'
  | .sub a b =>
      match a.simplify, b.simplify with
      | .const x, .const y => .const (glSubU64 x y)
      | .const 0, b' =>
          match b' with
          | .const y => .const (glNegU64 y)
          | _ => .neg b'
      | a', .const 0 => a'
      | a', b' => .sub a' b'
  | .mul a b =>
      match a.simplify, b.simplify with
      | .const x, .const y => .const (glMulU64 x y)
      | .const 0, _ | _, .const 0 => .const 0
      | .const 1, b' => b'
      | a', .const 1 => a'
      | a', b' => .mul a' b'
  | .select c t f =>
      match c.simplify, t.simplify, f.simplify with
      | .const cv, t', f' => if cv != 0 then t' else f'
      | c', t', f' => if t' == f' then t' else .select c' t' f'

/-- Lower an `Aiur.Optimized.Polynomial F` directly into a simplified `PopExpr`. -/
def PopExpr.ofPolynomial {F : Type} (enc : F → UInt64) :
    Aiur.Optimized.Polynomial F → PopExpr
  | .const c => .const (Goldilocks.canonicalize ⟨enc c⟩).val
  | .var id => .col id
  | .add a b => (PopExpr.add (ofPolynomial enc a) (ofPolynomial enc b)).simplify
  | .sub a b => (PopExpr.sub (ofPolynomial enc a) (ofPolynomial enc b)).simplify
  | .mul a b => (PopExpr.mul (ofPolynomial enc a) (ofPolynomial enc b)).simplify

/-- Collect all `ColId`s read by `e`. -/
def PopExpr.readsCols : PopExpr → List ColId
  | .const _ => []
  | .col c => [c]
  | .neg a | .eqZero a => a.readsCols
  | .add a b | .sub a b | .mul a b => a.readsCols ++ b.readsCols
  | .select c t f => c.readsCols ++ t.readsCols ++ f.readsCols

/-- Evaluate a `PopExpr` on one canonical Goldilocks witness row. -/
def PopExpr.eval (row : Array UInt64) : PopExpr → UInt64
  | .const v => (Goldilocks.canonicalize ⟨v⟩).val
  | .col c => row.getD c 0
  | .add a b => glAddU64 (a.eval row) (b.eval row)
  | .sub a b => glSubU64 (a.eval row) (b.eval row)
  | .mul a b => glMulU64 (a.eval row) (b.eval row)
  | .neg a => glNegU64 (a.eval row)
  | .eqZero a => if a.eval row == 0 then 1 else 0
  | .select c t f => if c.eval row != 0 then t.eval row else f.eval row

/-- Branchless scope activation predicate for a `PopOp`. -/
inductive PopPred where
  | always
  | never
  | expr (e : PopExpr)
  deriving Repr, BEq, Inhabited

/-- Lower an `Aiur.Optimized.Scope` activation polynomial into `PopPred`. -/
def PopPred.ofScope {F : Type} (enc : F → UInt64)
    (scopes : Array (Aiur.Optimized.Scope F)) (scopeId : Nat) : PopPred :=
  match scopes[scopeId]? with
  | none => .always
  | some sc =>
      match PopExpr.ofPolynomial enc sc.activation with
      | .const v => if v == 0 then .never else .always
      | e => .expr e

def PopPred.isActive (row : Array UInt64) : PopPred → Bool
  | .always => true
  | .never => false
  | .expr e => e.eval row != 0

/-- Backend-agnostic acyclic predicated per-row Stage-1 population operation.
Covers all 8 `Aiur.Trace.Operation` constructors plus auxiliary multiplicity column writes. -/
inductive PopOp where
  /-- Simultaneous predicated column assignment: evaluates all `vals` before writing `dests`. -/
  | assign (pred : PopPred) (dests : List ColId) (vals : List PopExpr)
  /-- Batched witness inversion (`allowZero = false` → `Operation.inverse`, traps fail-closed on
  active `0`; `allowZero = true` → `Operation.failure`, zero-safe `0 ↦ 0` Montgomery batch inv). -/
  | batchInv (pred : PopPred) (dest : ColId) (val : PopExpr) (allowZero : Bool)
  /-- Branchless mutually-exclusive first-match arm selector (`Operation.choose`). -/
  | choose (pred : PopPred) (dests : List ColId) (testGroups : List (List PopExpr))
  /-- Read-only lookup against frozen Pass-1 `QueryMap` (`Operation.call`). -/
  | callLookup (pred : PopPred) (calleeId : Nat) (calleeName : String)
      (args : List PopExpr) (dests : List ColId)
  /-- Read-only value-to-address lookup against frozen Pass-1 interned ROM (`Operation.store`). -/
  | romStoreLookup (pred : PopPred) (bucketIdx : Nat) (width : Nat)
      (vals : List PopExpr) (dest : ColId)
  /-- Read-only address-to-words lookup against frozen Pass-1 interned ROM (`Operation.load`). -/
  | romLoadLookup (pred : PopPred) (bucketIdx : Nat) (width : Nat)
      (addr : PopExpr) (dests : List ColId)
  /-- Builtin word hint, `IOBuffer` stream read, or frozen static hint lookup (`Operation.hint`). -/
  | hintEval (pred : PopPred) (channel : String) (key : List PopExpr) (dests : List ColId)
  /-- Write per-row Pass-1 multiplicity `rowMult[r]` into auxiliary multiplicity column `col`. -/
  | writeMultiplicity (col : ColId)
  deriving Repr, BEq, Inhabited

/-! ## Backend-Agnostic 3-Address Column-Tile Schedule (`VecTileOp` / `PopStage`)

Used by BOTH `0.6` CPU 8-lane AVX-512 column writers (`LowerPopulate.lean`) + Montgomery
`B = 256` batch `inv` AND `0.7` GPU `SimtMir` kernels!
-/

/-- Buffer reference inside a `B = 256`-row SoA tile: either a real output trace column or a
per-worker L1D-hot temporary 256-word (`2 KiB`) tile scratch slot. -/
inductive TileBuf where
  | col (c : ColId)
  | tmp (t : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- 3-address vectorizable column-tile micro-op over a contiguous slice of `count ≤ 256` rows.
Every arithmetic/predicated op executes horizontally across 8 lanes at a time in AVX-512
`zmm0..zmm31` (CPU) or 1 lane/row in SIMT (GPU). -/
inductive VecTileOp where
  | bcast (dst : TileBuf) (val : UInt64)
  | copy (dst src : TileBuf)
  | add (dst a b : TileBuf)
  | sub (dst a b : TileBuf)
  | mul (dst a b : TileBuf)
  | neg (dst a : TileBuf)
  | eqZero (dst a : TileBuf)
  | select (dst cond t f : TileBuf)
  /-- Montgomery `B = 256` batch Goldilocks inversion over `count ≤ 256` contiguous rows.
  When `pred? = some pBuf`, inactive rows (`pBuf[i] == 0`) are masked to `0` (`0 ↦ 0` sentinel)
  and preserve existing `dst[i]`; when `allowZero = false`, active `src[i] == 0` fails closed! -/
  | batchInv (dst src : TileBuf) (pred? : Option TileBuf) (allowZero : Bool)
  /-- Copy the tile's `rowMult[r0 .. r0 + count - 1]` into SoA column `dstCol`. -/
  | writeMult (dstCol : ColId)
  deriving Repr, BEq, Inhabited

/-- Execution stage inside a `PopulatePlan`: either a fused vectorized column-tile batch
(lowered to 8-lane AVX-512 + Montgomery `B = 256` batch `inv`) or a per-row table/ROM/hint step. -/
inductive PopStage where
  | vecTile (ops : Array VecTileOp) (numTmps : Nat)
  | scalarOp (op : PopOp)
  deriving Repr, BEq, Inhabited

/-- Complete backend-agnostic Stage-1 trace population plan (`AiurPopulateMir`). -/
structure PopulatePlan where
  name : String
  /-- Total number of Goldilocks columns in the output SoA matrix (witnesses + optional mult). -/
  numCols : Nat
  /-- Number of logical `Aiur` witness columns (`res.chip.roles.size`). -/
  numWitnessCols : Nat
  /-- Flat input witness column indices initialized from `rowInputs[r]`. -/
  inputCols : Array ColId
  /-- Flat output witness column indices. -/
  outputCols : Array ColId
  /-- Optional auxiliary multiplicity column index (`none` if omitted). -/
  multCol? : Option ColId := none
  /-- Canonical row tile width for Montgomery batch `inv` & L1D tiling (default `256`). -/
  batchSize : Nat := 256
  /-- Ordered acyclic predicated `PopOp` list (authoritative semantic specification). -/
  ops : Array PopOp
  /-- Pre-scheduled fused `PopStage` pipeline (`vecTile` + `scalarOp`) derived from `ops`. -/
  stages : Array PopStage
  /-- Distinct ROM bucket widths referenced by `romStoreLookup`/`romLoadLookup`. -/
  romWidths : Array Nat := #[]
  /-- Callee names indexed by `calleeId` referenced by `callLookup`. -/
  calleeNames : Array String := #[]
  deriving Repr, BEq, Inhabited

/-- Maximum `TileBuf.tmp` slot count required by `t` (`0` for `.col`, `t + 1` for `.tmp t`). -/
def TileBuf.tmpBound : TileBuf → Nat
  | .col _ => 0
  | .tmp t => t + 1

/-- Maximum `TileBuf.tmp` slot count referenced by a single `VecTileOp`. -/
def VecTileOp.maxTmpBound : VecTileOp → Nat
  | .bcast d _ => d.tmpBound
  | .copy d s | .neg d s | .eqZero d s => max d.tmpBound s.tmpBound
  | .add d a b | .sub d a b | .mul d a b => max d.tmpBound (max a.tmpBound b.tmpBound)
  | .select d c t f => max (max d.tmpBound c.tmpBound) (max t.tmpBound f.tmpBound)
  | .batchInv d s p? _ =>
      max (max d.tmpBound s.tmpBound) (match p? with | none => 0 | some p => p.tmpBound)
  | .writeMult _ => 0

/-- Maximum `keyBuf` word width required by a `PopOp` (`P1-3`). -/
def PopOp.keyWords : PopOp → Nat
  | .callLookup _ _ _ args _ => args.length
  | .romStoreLookup _ _ width vals _ => max width vals.length
  | .hintEval _ _ key _ => key.length
  | _ => 0

/-- Maximum `outBuf` word width required by a `PopOp` (`P1-3`). -/
def PopOp.outWords : PopOp → Nat
  | .callLookup _ _ _ _ dests => dests.length
  | .romLoadLookup _ _ width _ dests => max width dests.length
  | .hintEval _ _ _ dests => dests.length
  | _ => 0

/-- Maximum `TileBuf.tmp` slots required across all `vecTile` stages of `plan` (`P1-3`). -/
def PopulatePlan.maxNumTmps (plan : PopulatePlan) : Nat :=
  plan.stages.foldl (init := 0) fun acc st =>
    match st with
    | .vecTile ops numTmps =>
        let opMax := ops.foldl (init := numTmps) fun m op => max m op.maxTmpBound
        max acc opMax
    | .scalarOp _ => acc

/-- Maximum `keyBuf` word count across all scalar ops of `plan` (`P1-3`). -/
def PopulatePlan.maxKeyWords (plan : PopulatePlan) : Nat :=
  let fromStages := plan.stages.foldl (init := 0) fun acc st =>
    match st with
    | .scalarOp op => max acc op.keyWords
    | .vecTile _ _ => acc
  plan.ops.foldl (init := fromStages) fun acc op => max acc op.keyWords

/-- Maximum `outBuf` word count across all scalar ops of `plan` (`P1-3`). -/
def PopulatePlan.maxOutWords (plan : PopulatePlan) : Nat :=
  let fromStages := plan.stages.foldl (init := 0) fun acc st =>
    match st with
    | .scalarOp op => max acc op.outWords
    | .vecTile _ _ => acc
  plan.ops.foldl (init := fromStages) fun acc op => max acc op.outWords

/-! ## Lowering `PopExpr` & `PopOp` into Fused `VecTileOp` Stages -/

private structure TileBuild where
  nextTmp : Nat := 0
  ops : Array VecTileOp := #[]

private abbrev TB := StateM TileBuild

private def tbFresh : TB TileBuf := do
  let s ← get
  set { s with nextTmp := s.nextTmp + 1 }
  pure (.tmp s.nextTmp)

private def tbEmit (op : VecTileOp) : TB Unit :=
  modify fun s => { s with ops := s.ops.push op }

/-- Emit `PopExpr` into a `TileBuf` (writing directly into `hintDst?` when safe to avoid copies). -/
private def lowerExprToTile (e : PopExpr) (hintDst? : Option TileBuf := none) : TB TileBuf := do
  match e with
  | .col c =>
      match hintDst? with
      | some dst =>
          if dst == .col c then pure dst
          else do tbEmit (.copy dst (.col c)); pure dst
      | none => pure (.col c)
  | .const v =>
      let dst ← match hintDst? with | some d => pure d | none => tbFresh
      tbEmit (.bcast dst (Goldilocks.canonicalize ⟨v⟩).val)
      pure dst
  | .neg a =>
      let ba ← lowerExprToTile a none
      let dst ← match hintDst? with | some d => pure d | none => tbFresh
      tbEmit (.neg dst ba)
      pure dst
  | .eqZero a =>
      let ba ← lowerExprToTile a none
      let dst ← match hintDst? with | some d => pure d | none => tbFresh
      tbEmit (.eqZero dst ba)
      pure dst
  | .add a b =>
      let ba ← lowerExprToTile a none
      let bb ← lowerExprToTile b none
      let dst ← match hintDst? with | some d => pure d | none => tbFresh
      tbEmit (.add dst ba bb)
      pure dst
  | .sub a b =>
      let ba ← lowerExprToTile a none
      let bb ← lowerExprToTile b none
      let dst ← match hintDst? with | some d => pure d | none => tbFresh
      tbEmit (.sub dst ba bb)
      pure dst
  | .mul a b =>
      let ba ← lowerExprToTile a none
      let bb ← lowerExprToTile b none
      let dst ← match hintDst? with | some d => pure d | none => tbFresh
      tbEmit (.mul dst ba bb)
      pure dst
  | .select c t f =>
      let bc ← lowerExprToTile c none
      let bt ← lowerExprToTile t none
      let bf ← lowerExprToTile f none
      let dst ← match hintDst? with | some d => pure d | none => tbFresh
      tbEmit (.select dst bc bt bf)
      pure dst

/-- Whether a `PopOp` compiles cleanly into branchless 8-lane AVX-512 / Montgomery `VecTileOp`s. -/
def PopOp.isVectorizable : PopOp → Bool
  | .assign .. | .batchInv .. | .choose .. | .writeMultiplicity .. => true
  | .callLookup .. | .romStoreLookup .. | .romLoadLookup .. | .hintEval .. => false

/-- Emit one vectorizable `PopOp` into the current `TB` tile builder. -/
private def emitPopOpToTile (op : PopOp) : TB Unit := do
  match op with
  | .assign pred dests vals =>
      if pred == .never then pure ()
      else
        let pairs := dests.zip vals
        match pred with
        | .always =>
            -- Check whether any destination column is read by a later RHS expression
            let anyOverlap := pairs.any fun (d, _) =>
              pairs.any fun (_, e) => e.readsCols.contains d
            if !anyOverlap then
              for (d, e) in pairs do
                let _ ← lowerExprToTile e (some (.col d))
            else
              let mut tmps : List (ColId × TileBuf) := []
              for (d, e) in pairs do
                let b ← lowerExprToTile e none
                let t ← match b with
                  | .tmp _ => pure b
                  | .col _ => do let t' ← tbFresh; tbEmit (.copy t' b); pure t'
                tmps := tmps ++ [(d, t)]
              for (d, t) in tmps do
                tbEmit (.copy (.col d) t)
        | .expr pe =>
            let pBuf ← lowerExprToTile pe none
            let mut evaled : List (ColId × TileBuf) := []
            for (d, e) in pairs do
              let vBuf ← lowerExprToTile e none
              evaled := evaled ++ [(d, vBuf)]
            for (d, vBuf) in evaled do
              tbEmit (.select (.col d) pBuf vBuf (.col d))
        | .never => pure ()
  | .batchInv pred dest val allowZero =>
      match pred with
      | .never => pure ()
      | .always =>
          let srcBuf ← lowerExprToTile val none
          tbEmit (.batchInv (.col dest) srcBuf none allowZero)
      | .expr pe =>
          let pBuf ← lowerExprToTile pe none
          let srcBuf ← lowerExprToTile val none
          tbEmit (.batchInv (.col dest) srcBuf (some pBuf) allowZero)
  | .choose pred dests testGroups =>
      if pred == .never then pure ()
      else
        let pBuf? ← match pred with
          | .always => pure none
          | .expr pe => pure (some (← lowerExprToTile pe none))
          | .never => pure none
        let bOne ← tbFresh
        tbEmit (.bcast bOne 1)
        let mut notYet ← tbFresh
        tbEmit (.bcast notYet 1)
        let mut groupResults : List (ColId × TileBuf) := []
        for (destCol, groupPolys) in dests.zip testGroups do
          let matchBuf ←
            match groupPolys with
            | [] => pure bOne
            | p0 :: rest =>
                let e0 ← lowerExprToTile p0 none
                let z0 ← tbFresh
                tbEmit (.eqZero z0 e0)
                let mut acc := z0
                for p in rest do
                  let ep ← lowerExprToTile p none
                  let zp ← tbFresh
                  tbEmit (.eqZero zp ep)
                  let nextAcc ← tbFresh
                  tbEmit (.mul nextAcc acc zp)
                  acc := nextAcc
                pure acc
          let indBuf ← tbFresh
          tbEmit (.mul indBuf notYet matchBuf)
          let oneMinusInd ← tbFresh
          tbEmit (.sub oneMinusInd bOne indBuf)
          let nextNotYet ← tbFresh
          tbEmit (.mul nextNotYet notYet oneMinusInd)
          notYet := nextNotYet
          groupResults := groupResults ++ [(destCol, indBuf)]
        for (d, indBuf) in groupResults do
          match pBuf? with
          | none => tbEmit (.copy (.col d) indBuf)
          | some pBuf => tbEmit (.select (.col d) pBuf indBuf (.col d))
  | .writeMultiplicity c =>
      tbEmit (.writeMult c)
  | _ => pure ()

/-- Compile a flat list of `PopOp`s into a fused pipeline of `PopStage`s, grouping consecutive
vectorizable ops into compact `vecTile` stages (capped at `maxTmpsPerTile` temps so every
worker's tile scratch fits inside L1D/L2!). -/
def compilePopOpsToStages (ops : Array PopOp) (maxOpsPerTile : Nat := 128) : Array PopStage := Id.run do
  let mut stages : Array PopStage := #[]
  let mut curBuild : TileBuild := {}
  let flushTile (st : Array PopStage) (tb : TileBuild) : Array PopStage :=
    if tb.ops.isEmpty then st
    else st.push (.vecTile tb.ops tb.nextTmp)
  for op in ops do
    if op.isVectorizable then
      let ((), nextB) := (emitPopOpToTile op).run curBuild
      if nextB.ops.size > maxOpsPerTile && !curBuild.ops.isEmpty then
        stages := flushTile stages curBuild
        let ((), freshB) := (emitPopOpToTile op).run {}
        curBuild := freshB
      else
        curBuild := nextB
    else
      stages := flushTile stages curBuild
      curBuild := {}
      stages := stages.push (.scalarOp op)
  stages := flushTile stages curBuild
  return stages

/-! ## Lowering `Aiur.Trace.Compile` (`Aiur.Trace.Compiler.Result`) into `PopulatePlan` -/

/-- Lower an `Aiur.Trace.Compiler.Result F` (from `Aiur.Trace.Compiler.function` or `functionFast`)
directly into a backend-agnostic `PopulatePlan` (`AiurPopulateMir`). -/
def PopulatePlan.ofTraceResult {F : Type} (enc : F → UInt64)
    (res : Aiur.Trace.Compiler.Result F)
    (includeMultCol : Bool := true)
    (batchSize : Nat := 256) : Except String PopulatePlan := do
  let numW := res.chip.roles.size
  let numCols := if includeMultCol then numW + 1 else numW
  let multCol? := if includeMultCol then some numW else none
  let inCols := (res.chip.inputs.flatMap WireValue.words).toArray
  let outCols := res.chip.output.words.toArray
  let mut calleeMap : Std.HashMap String Nat := {}
  let mut calleeNames : Array String := #[]
  let mut romWidthMap : Std.HashMap Nat Nat := {}
  let mut romWidths : Array Nat := #[]
  let mut ops : Array PopOp := #[]
  for step in res.steps do
    let pred := PopPred.ofScope enc res.chip.scopes step.scope
    match step.operation with
    | .assign dest polys =>
        unless dest.length == polys.length do
          throw s!"Trace.Operation.assign length mismatch ({dest.length} != {polys.length})"
        let exprs := polys.map (PopExpr.ofPolynomial enc)
        ops := ops.push (.assign pred dest exprs)
    | .inverse dest poly =>
        ops := ops.push (.batchInv pred dest (PopExpr.ofPolynomial enc poly) false)
    | .choose dest testGroups =>
        unless dest.length == testGroups.length do
          throw s!"Trace.Operation.choose length mismatch ({dest.length} != {testGroups.length})"
        let groups := testGroups.map fun g => g.map (PopExpr.ofPolynomial enc)
        ops := ops.push (.choose pred dest groups)
    | .failure dest diffs =>
        unless dest.length == diffs.length do
          throw s!"Trace.Operation.failure length mismatch ({dest.length} != {diffs.length})"
        for (d, diffPoly) in dest.zip diffs do
          ops := ops.push (.batchInv pred d (PopExpr.ofPolynomial enc diffPoly) true)
    | .call name argPolys dest =>
        let mut cid : Nat := 0
        match calleeMap[name]? with
        | some id => cid := id
        | none =>
            let id := calleeNames.size
            calleeMap := calleeMap.insert name id
            calleeNames := calleeNames.push name
            cid := id
        let args := argPolys.map (PopExpr.ofPolynomial enc)
        ops := ops.push (.callLookup pred cid name args dest)
    | .store _ty valPolys dest =>
        let w := valPolys.length
        let mut bIdx : Nat := 0
        match romWidthMap[w]? with
        | some id => bIdx := id
        | none =>
            let id := romWidths.size
            romWidthMap := romWidthMap.insert w id
            romWidths := romWidths.push w
            bIdx := id
        let vals := valPolys.map (PopExpr.ofPolynomial enc)
        ops := ops.push (.romStoreLookup pred bIdx w vals dest)
    | .load _ty addrPoly dest =>
        let w := dest.length
        let mut bIdx : Nat := 0
        match romWidthMap[w]? with
        | some id => bIdx := id
        | none =>
            let id := romWidths.size
            romWidthMap := romWidthMap.insert w id
            romWidths := romWidths.push w
            bIdx := id
        ops := ops.push (.romLoadLookup pred bIdx w (PopExpr.ofPolynomial enc addrPoly) dest)
    | .hint _site _ty _keyTy keyPolys dest channel =>
        let key := keyPolys.map (PopExpr.ofPolynomial enc)
        ops := ops.push (.hintEval pred channel key dest)
  if let some mc := multCol? then
    ops := ops.push (.writeMultiplicity mc)
  let stages := compilePopOpsToStages ops
  pure {
    name := res.chip.name
    numCols, numWitnessCols := numW
    inputCols := inCols, outputCols := outCols
    multCol?, batchSize, ops, stages, romWidths, calleeNames
  }

/-- Compile a toplevel `Aiur.Modules.Program Nat` function directly via `Aiur.Trace.Compiler.function`
into BOTH its `Aiur.Trace.Compiler.Result Aiur.Library.U32.Goldilocks.F` (for `CleanRoom.evalTraceSteps` parity) AND
its backend-agnostic `PopulatePlan` (`AiurPopulateMir`)! -/
def compileModulesToPopulatePlan (prog : Aiur.Modules.Program Nat) (entryName : String)
    (targetFnName : String := entryName) (includeMultCol : Bool := true)
    (batchSize : Nat := 256) :
    Except String (Aiur.Program Aiur.Library.U32.Goldilocks.F ×
      Aiur.Trace.Compiler.Result Aiur.Library.U32.Goldilocks.F × PopulatePlan) := do
  let src := prog.toField Aiur.Library.U32.Goldilocks.F
  let prep ← Aiur.Modules.prepare src [entryName]
  let spec ← Aiur.Generic.specialize prep.environment.source prep.entries
  let inl ← Aiur.Inlining.prepareChecked spec.program spec.valid.1 spec.inlineNames prep.entries
  let some targetFn := inl.program.findFunction? targetFnName
    | throw s!"compileModulesToPopulatePlan: function `{targetFnName}` not found"
  let traceRes ← Aiur.Trace.Compiler.function inl.program {} targetFn (targetFnName == entryName)
  let plan ← PopulatePlan.ofTraceResult (fun (x : Aiur.Library.U32.Goldilocks.F) => UInt64.ofNat x.val)
    traceRes includeMultCol batchSize
  pure (inl.program, traceRes, plan)

/-! ## Frozen Pass-1 Witness Tables & Pure-Lean Reference Evaluator -/

/-- Frozen read-only Pass-1 query table for one callee `(args → output)`. -/
structure FrozenQueryTable where
  calleeId : Nat
  calleeName : String
  inWords : Nat
  outWords : Nat
  rows : Array (Array UInt64 × Array UInt64) := #[]
  deriving Repr, BEq, Inhabited

/-- Frozen read-only Pass-1 interned ROM bucket (`address ↦ value[0..width-1]`). -/
structure FrozenRomBucket where
  width : Nat
  rows : Array (Array UInt64) := #[]
  deriving Repr, BEq, Inhabited

/-- Frozen read-only `IOBuffer` channel arena for Stage-1 trace population. -/
structure FrozenIoChannel where
  channelId : UInt64
  words : Array UInt64 := #[]
  deriving Repr, BEq, Inhabited

/-- Frozen static hint entry `(channel, key → output)`. -/
structure FrozenHintEntry where
  channel : String
  key : Array UInt64
  output : Array UInt64
  deriving Repr, BEq, Inhabited

/-- Complete frozen Pass-1 input package passed read-only to Stage-1 trace population. -/
structure FrozenTraceInput where
  /-- Input witness rows (`rowInputs[r]` has length `plan.inputCols.size`). -/
  rowInputs : Array (Array UInt64) := #[]
  /-- Per-row multiplicities (`rowMults[r]`, defaults to `1` if shorter than `rowInputs`). -/
  rowMults : Array UInt64 := #[]
  /-- Frozen Pass-1 `QueryMap` tables indexed by `plan.calleeNames`. -/
  queries : Array FrozenQueryTable := #[]
  /-- Frozen Pass-1 interned `Memory` ROM buckets indexed by `plan.romWidths`. -/
  roms : Array FrozenRomBucket := #[]
  /-- Frozen read-only `IOBuffer` channels. -/
  ioChannels : Array FrozenIoChannel := #[]
  /-- Frozen static hint entries. -/
  staticHints : Array FrozenHintEntry := #[]
  deriving Repr, BEq, Inhabited

/-- Build a `FrozenTraceInput` for `plan` directly from a Fence-0
`Aiur.Execution.CleanRoom.ExecResult` (extracting every distinct recorded query row &
multiplicity for `plan.name`, plus all frozen callee tables, ROM buckets, and `IOBuffer`!). -/
def FrozenTraceInput.ofCleanRoomExec (plan : PopulatePlan)
    (execRes : Aiur.Execution.CleanRoom.ExecResult)
    (ioChannels : Array FrozenIoChannel := #[])
    (staticHints : Array FrozenHintEntry := #[]) : FrozenTraceInput := Id.run do
  let mut rowInputs : Array (Array UInt64) := #[]
  let mut rowMults : Array UInt64 := #[]
  for q in execRes.queries do
    if q.name == plan.name then
      rowInputs := rowInputs.push (q.args.map (·.val))
      rowMults := rowMults.push (UInt64.ofNat q.multiplicity)
  -- Build frozen callee tables aligned to `plan.calleeNames`
  let mut queries : Array FrozenQueryTable := Array.mkEmpty plan.calleeNames.size
  for cid in [:plan.calleeNames.size] do
    let cname := plan.calleeNames[cid]!
    let mut rows : Array (Array UInt64 × Array UInt64) := #[]
    let mut inW : Nat := 0
    let mut outW : Nat := 0
    for q in execRes.queries do
      if q.name == cname then
        inW := q.args.size
        outW := q.output.size
        rows := rows.push (q.args.map (·.val), q.output.map (·.val))
    queries := queries.push { calleeId := cid, calleeName := cname, inWords := inW, outWords := outW, rows }
  -- Build frozen ROM buckets aligned to `plan.romWidths`, ordered by address `0..len-1`
  let mut roms : Array FrozenRomBucket := Array.mkEmpty plan.romWidths.size
  for w in plan.romWidths do
    let mut byAddr : Array (Nat × Array UInt64) := #[]
    for cell in execRes.memory do
      if cell.width == w then
        byAddr := byAddr.push (cell.address, cell.value.map (·.val))
    let maxAddr := byAddr.foldl (init := 0) fun m (a, _) => max m (a + 1)
    let mut dense : Array (Array UInt64) := Array.replicate maxAddr (Array.replicate w 0)
    for (a, vs) in byAddr do
      if a < dense.size then dense := dense.set! a vs
    roms := roms.push { width := w, rows := dense }
  -- Include any IOBuffer channels recorded in execRes.ioBuffer if `ioChannels` not provided
  let finalIo :=
    if !ioChannels.isEmpty then ioChannels
    else
      execRes.ioBuffer.data.toList.toArray.map fun (ch, ws) =>
        { channelId := ch.val, words := ws.map (·.val) }
  return { rowInputs, rowMults, queries, roms, ioChannels := finalIo, staticHints }

/-- Pure-Lean evaluation of builtin hints inside Stage-1 trace population (matching
`CleanRoomInterp.evalBuiltinHint` and `CleanRoomInterp.evalIoHint` bit-for-bit!). -/
def evalPopHintRef (inp : FrozenTraceInput) (channel : String) (key : Array UInt64)
    (outWidth : Nat) : Except String (Array UInt64) := do
  let canW (w : UInt64) : UInt64 := (Goldilocks.canonicalize ⟨w⟩).val
  let canKey := key.map canW
  -- 1. Check frozen static hints (canonicalizing field words to match `encodePopRodata`)
  match inp.staticHints.find? (fun h => h.channel == channel && h.key.map canW == canKey && h.output.size == outWidth) with
  | some h => return h.output.map canW
  | none =>
      let fpKey := key.map fun w => Aiur.Execution.CleanRoom.Fp.ofNat w.toNat
      -- 2. Check IOBuffer read hints (`io.read`, `ixvm.io.read`, `stark.io.read{1,8,64}`)
      let ioBuf : Aiur.Execution.CleanRoom.IOBuffer :=
        inp.ioChannels.foldl (init := {}) fun acc ch =>
          let chKey := Aiur.Execution.CleanRoom.Fp.ofNat ch.channelId.toNat
          let chWords := ch.words.map fun w => Aiur.Execution.CleanRoom.Fp.ofNat w.toNat
          { acc with data := acc.data.insert chKey chWords }
      match Aiur.Execution.CleanRoom.evalIoHint channel fpKey outWidth ioBuf with
      | some (.ok (outs, _)) => return outs.map (·.val)
      | some (.error msg) => throw msg
      | none =>
          -- 3. Check builtin word hints (`u32.*`, `u64.add2/3`, `bytes_le`, `ixcc.divmod*`)
          match Aiur.Execution.CleanRoom.evalBuiltinHint channel fpKey outWidth with
          | some (.ok outs) => return outs.map (·.val)
          | some (.error msg) => throw msg
          | none => throw s!"evalPopHintRef: unsupported hint `{channel}`"

/-- Pure-Lean reference evaluation of a single row of `PopulatePlan` (authoritative
semantic reference matching `CleanRoomInterp.evalTraceSteps`!). -/
def evalPopulateRowRef (plan : PopulatePlan) (inp : FrozenTraceInput) (rowIdx : Nat) :
    Except String (Array UInt64) := do
  let some inVals := inp.rowInputs[rowIdx]?
    | throw s!"evalPopulateRowRef: rowIdx {rowIdx} out of bounds ({inp.rowInputs.size})"
  let canW (w : UInt64) : UInt64 := (Goldilocks.canonicalize ⟨w⟩).val
  let mut row := Array.replicate plan.numCols (0 : UInt64)
  for k in [:min plan.inputCols.size inVals.size] do
    let c := plan.inputCols[k]!
    if c < row.size then
      row := row.set! c (canW inVals[k]!)
  let rowMult := canW (inp.rowMults[rowIdx]?.getD 1)
  for op in plan.ops do
    match op with
    | .assign pred dests vals =>
        if pred.isActive row then
          let evaled := vals.map (·.eval row)
          for (d, v) in dests.zip evaled do
            if d < row.size then row := row.set! d v
    | .batchInv pred dest val allowZero =>
        if pred.isActive row then
          let v := val.eval row
          if v == 0 && !allowZero then
            throw s!"evalPopulateRowRef: inverse of zero in active scope at row {rowIdx}, col {dest}"
          if dest < row.size then
            row := row.set! dest (glInvU64 v)
    | .choose pred dests testGroups =>
        if pred.isActive row then
          let mut chosen := false
          let mut inds : List UInt64 := []
          for g in testGroups do
            if chosen then
              inds := inds ++ [0]
            else
              let ok := g.all fun e => e.eval row == 0
              if ok then
                chosen := true
                inds := inds ++ [1]
              else
                inds := inds ++ [0]
          for (d, v) in dests.zip inds do
            if d < row.size then row := row.set! d v
    | .callLookup pred calleeId cname argExprs dests =>
        if pred.isActive row then
          let args := (argExprs.map (·.eval row)).toArray
          let some tbl := inp.queries[calleeId]?
            | throw s!"evalPopulateRowRef: missing query table {calleeId} (`{cname}`)"
          match tbl.rows.find? (fun (k, _) => k.map canW == args) with
          | some (_, outVals) =>
              for (d, v) in dests.zip (outVals.map canW).toList do
                if d < row.size then row := row.set! d v
          | none => throw s!"evalPopulateRowRef: missing query entry for `{cname}` at row {rowIdx}"
    | .romStoreLookup pred bucketIdx _width valExprs dest =>
        if pred.isActive row then
          let vals := (valExprs.map (·.eval row)).toArray
          let some bkt := inp.roms[bucketIdx]?
            | throw s!"evalPopulateRowRef: missing ROM bucket {bucketIdx}"
          match bkt.rows.findIdx? (fun r => r.map canW == vals) with
          | some addr =>
              if dest < row.size then row := row.set! dest (UInt64.ofNat addr)
          | none => throw s!"evalPopulateRowRef: missing ROM cell in bucket {bucketIdx} at row {rowIdx}"
    | .romLoadLookup pred bucketIdx _width addrExpr dests =>
        if pred.isActive row then
          let addr := (addrExpr.eval row).toNat
          let some bkt := inp.roms[bucketIdx]?
            | throw s!"evalPopulateRowRef: missing ROM bucket {bucketIdx}"
          let some vals := bkt.rows[addr]?
            | throw s!"evalPopulateRowRef: ROM load OOB addr={addr} in bucket {bucketIdx}"
          for (d, v) in dests.zip (vals.map canW).toList do
            if d < row.size then row := row.set! d v
    | .hintEval pred channel keyExprs dests =>
        if pred.isActive row then
          let key := (keyExprs.map (·.eval row)).toArray
          let outs ← evalPopHintRef inp channel key dests.length
          for (d, v) in dests.zip outs.toList do
            if d < row.size then row := row.set! d v
    | .writeMultiplicity c =>
        if c < row.size then row := row.set! c rowMult
  pure row

/-- Pure-Lean reference evaluation of the ENTIRE Stage-1 SoA trace matrix `cols[col][row]`. -/
def evalPopulatePlanRef (plan : PopulatePlan) (inp : FrozenTraceInput) :
    Except String (Array (Array UInt64)) := do
  let numRows := inp.rowInputs.size
  let mut cols : Array (Array UInt64) := Array.replicate plan.numCols (Array.replicate numRows 0)
  for r in [:numRows] do
    let row ← evalPopulateRowRef plan inp r
    for c in [:plan.numCols] do
      let colArr := cols[c]!
      cols := cols.set! c (colArr.set! r (row.getD c 0))
  pure cols

/-- 64-byte aligned column byte stride matching our native `ProverShell` SoA matrix layout. -/
def soaColStrideBytes (numRows : Nat) : Nat :=
  let raw := numRows * 8
  ((raw + 63) / 64) * 64

/-- Encode an SoA trace matrix `cols[c][r]` into the EXACT 64B-stride contiguous byte image
hashed by `B2M16` inside `LowerPopulate`'s native `ProverShell` binary! -/
def encodeSoaMatrixBytes (cols : Array (Array UInt64)) (numRows : Nat) : ByteArray := Id.run do
  let stride := soaColStrideBytes numRows
  let totalBytes := cols.size * stride
  let mut out := ByteArray.emptyWithCapacity totalBytes
  let padBytes := stride - numRows * 8
  for c in [:cols.size] do
    let colArr := cols[c]!
    for r in [:numRows] do
      let w := colArr.getD r 0
      out := out.push w.toUInt8
      out := out.push (w >>> 8).toUInt8
      out := out.push (w >>> 16).toUInt8
      out := out.push (w >>> 24).toUInt8
      out := out.push (w >>> 32).toUInt8
      out := out.push (w >>> 40).toUInt8
      out := out.push (w >>> 48).toUInt8
      out := out.push (w >>> 56).toUInt8
    for _ in [:padBytes] do
      out := out.push 0
  return out

end IxCCAiurNative
