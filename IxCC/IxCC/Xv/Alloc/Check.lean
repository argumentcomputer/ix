import IxCC.Xv.Validate.Check

/-!
# Verified `check_alloc` certificate validator

A tiny, self-contained forward symbolic checker for `Xv.Alloc.Output`
certificates. It explicitly verifies:

1. **Shape and frame/slot bounds** (`checkShapeAndBounds`): block count,
   `numSlots ≤ regMentions f + slotSlack`, operand-list lengths, edit-run
   limits, fact-entry counts, and strictly sorted per-block facts.
2. **Entry certificate and parameter distinctness** (`checkAlloc`):
   `nodup f.params`, non-empty block list, and block 0's certificate is
   bounded by `entryState f.params`.
3. **Move validity** (`checkMove`, `checkMoves`): ordered edit positions,
   allocatable register / in-range slot / cell bounds (`editLocCode`), no
   cell-to-cell moves, and defined source locations.
4. **Operand constraints, bounds, and non-aliasing** (`checkOperands`,
   `checkInst`, `checkTerm`): `locCode`, `conOk`, `tieOk`, distinct definition
   locations and vregs, early-def vs use and late-use vs def disjointness,
   stack-cell scratch budget, `rowShapeOk`, `chainShapeOk`, `chainSeqOk`,
   ABI call/return/tail conventions, and held uses.
5. **Edge-argument transfer** (`checkEdgeTransfer`): target block exists,
   parameter arity matches, and the target certificate is implied by the
   post-terminator state with edge parameters bound.

`IxCC.Xv.Alloc.CheckProof` proves exact equivalence to `Validate.func`,
`checkAlloc_ok_imp_validate_ok`, and end-to-end `checkAlloc_sound` via
`Validate.program_sound`. Everything here is total (zero `partial`, zero
`unsafe`) and has `autoImplicit false`.
-/

set_option autoImplicit false

namespace IxCC.Xv.Alloc

open IxCC.Lir (VReg)
open IxCC.Xv

/-- Check certificate shape and proportionality bounds (including `numSlots`). -/
def checkShapeAndBounds (f : Func VReg) (o : Output) : Bool :=
  Validate.sizeOk f o && f.blocks.toList.length == o.blocks.length

/-- Check register/slot bounds for one operand location. -/
def checkLocBounds (c : Validate.Ctx) (l : Loc) : Option Validate.Code :=
  Validate.locCode c l

/-- Check one parallel/scalar edit move on the abstract state `a`. -/
def checkMove (c : Validate.Ctx) (a : Validate.AState) (e : Edit) :
    Except Validate.Code Validate.AState :=
  Validate.stepEdit c a e

/-- Check a sequence of edit moves in order. -/
def checkMoves (c : Validate.Ctx) (a : Validate.AState) (es : List Edit) :
    Except Validate.Code Validate.AState :=
  Validate.stepEdits c a es

/-- Check operand bounds, constraints, ties, non-aliasing, cell budget, and held uses. -/
def checkOperands (c : Validate.Ctx) (a : Validate.AState) (ops : List (Lir.Operand VReg))
    (ls : List Loc) (row : Bool) : Except Validate.Code Validate.AState :=
  Validate.stepOperands c a ops ls row

/-- Check one body instruction (calls, moves, zero/vec, single rows, fused pairs, chains). -/
def checkInst (c : Validate.Ctx) (a : Validate.AState) (inst : Inst VReg) (ls : List Loc) :
    Except Validate.Code Validate.AState :=
  Validate.stepInst c a inst ls

/-- Check one block terminator (`jcc`, `ret`, `tail`, `jmp`, `fail`, `trap`). -/
def checkTerm (c : Validate.Ctx) (a : Validate.AState) (t : Term VReg) (ls : List Loc) :
    Except Validate.Code Validate.AState :=
  Validate.stepTerm c a t ls

/-- Check outgoing edge-argument transfers against target certificates. -/
def checkEdgeTransfer (info : Validate.BlockInfo) (a : Validate.AState)
    (edges : List (Edge VReg)) : Option Validate.Code :=
  Validate.checkEdges info a edges

/-- Forward symbolic walk over a block body's interleaved edits and instructions. -/
def checkBody (c : Validate.Ctx) :
    Validate.AState → List (Inst VReg) → List (List Loc) → List (Nat × Edit) → Nat →
      Except (Nat × Validate.Code) (Validate.AState × List (Nat × Edit))
  | a, [], [], es, _ => pure (a, es)
  | a, inst :: insts, ls :: lss, es, i => do
      let (now, later) := takeAt i es
      let a ← (checkMoves c a now).mapError (i, ·)
      let a ← (checkInst c a inst ls).mapError (i, ·)
      checkBody c a insts lss later (i + 1)
  | _, _, _, _, i => throw (i, .shape)

/-- Check one block certificate: distinct params, ordered edits, body, terminator, and edges. -/
def checkBlock (c : Validate.Ctx) (info : Validate.BlockInfo) (b : Block VReg) (o : BlockOut) :
    Except (Nat × Validate.Code) Unit := do
  let body := b.body.toList
  let n := body.length
  unless Validate.nodup b.params do throw (0, .params)
  unless editsOrdered n o.edits 0 do throw (0, .editOrder)
  let (a, left) ← checkBody c (Validate.AState.ofList o.cert) body o.locs o.edits 0
  let (now, rest) := takeAt n left
  unless rest.isEmpty do throw (n, .editOrder)
  let a ← (checkMoves c a now).mapError (n, ·)
  let a ← (checkTerm c a b.term o.termLocs).mapError (n, ·)
  if let some code := checkEdgeTransfer info a b.term.edges then throw (n + 1, code)

/-- Check all blocks of a function in label order. -/
def checkBlocks (c : Validate.Ctx) (fi : Nat) (info : Validate.BlockInfo) :
    List (Block VReg) → List BlockOut → Nat → Except Validate.Err Unit
  | [], [], _ => pure ()
  | b :: bs, o :: os, l => do
      match checkBlock c info b o with
      | .error (pos, code) => throw { fn := fi, block := l, pos, code }
      | .ok () => checkBlocks c fi info bs os (l + 1)
  | _, _, l => throw { fn := fi, block := l, code := .shape }

/-- Validate allocation certificate `o` for function `fi` (`f`) under `env`. -/
def checkAlloc (env : Xl.Env) (fi : Nat) (f : Func VReg) (o : Output) :
    Except Validate.Err Unit := do
  unless Validate.sizeOk f o do throw { fn := fi, code := .shape }
  let blocks := f.blocks.toList
  unless blocks.length == o.blocks.length do throw { fn := fi, code := .shape }
  unless Validate.nodup f.params do throw { fn := fi, code := .params }
  let c : Validate.Ctx := { env, numSlots := o.numSlots, stackParams := f.params.length - Xl.nArgRegs }
  match o.blocks with
  | [] => throw { fn := fi, code := .shape }
  | o0 :: _ =>
      unless (Validate.AState.ofList o0.cert).le (Validate.entryState f.params) do
        throw { fn := fi, code := .entry }
  checkBlocks c fi (Validate.blockInfo blocks o.blocks) blocks o.blocks 0

/-- Validate one allocation certificate per function of `p`. -/
def checkAllocProgram (env : Xl.Env) (p : VProgram) (outs : List Output) :
    Except Validate.Err Unit :=
  go p.funcs.toList outs 0
where
  go : List (Func VReg) → List Output → Nat → Except Validate.Err Unit
    | [], [], _ => pure ()
    | f :: fs, o :: os, i => do checkAlloc env i f o; go fs os (i + 1)
    | _, _, i => throw { fn := i, code := .shape }

/-- Validate all allocation certificates of `p` and apply them to produce an `LProgram`. -/
def checkAllocRun (env : Xl.Env) (p : VProgram) (outs : List Output) : Except String LProgram := do
  match checkAllocProgram env p outs with
  | .error e => throw e.text
  | .ok () => applyProgram p outs

/-- Optional diagnostic self-check helper returning a formatted error message on failure. -/
def selfCheck (env : Xl.Env) (fi : Nat) (f : Func VReg) (o : Output) : Except String Unit :=
  (checkAlloc env fi f o).mapError Validate.Err.text

end IxCC.Xv.Alloc
