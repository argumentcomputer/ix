import IxCC.Xv.Stacking.Frame
import IxCC.Xv.Semantics
import IxCC.X86.Basic

/-!
# Stacking: Xl functions to typed x86

Each Xl function becomes a run of typed x86 blocks:

- **Stack check** (only when `FrameLayout.checked`): `lea r11, [rsp −
  (size + slack)]` and a branch `cmp r11, [r15 − 56]; jb fail₂`, where
  `[r15 − 56]` is the context's `stackLimit` and `fail₂` the exit
  group's stack block.
- **Label 0** starts with the rest of the prologue: `sub rsp, size`, then a
  `mov [rsp + o], r` per saved register. Label `l` is block `labelBase + l`,
  so labels keep their order.
- **Body.** Rows run on the same operands, with a stack cell (a slot, an
  incoming or an outgoing argument cell) as an `rsp`-relative memory
  operand in its r/m slot; `move` is a `mov` (never cell to cell);
  `zero x` is `xor x32, x32`; a fused `setcc` is preceded by the `xor`
  that zeroes its destination (its early definition); `call f` is a direct
  `call` to `f`'s entry, with the arguments already in the convention's
  locations.
- **Terminators.** `jmp` and `jcc` keep their targets (edges carry no
  arguments at Xl); `ret` restores the saved registers, frees the frame and
  returns; `tail f` does the same and jumps to `f`'s entry (register
  arguments only); `fail r` and `trap` jump to the exit group's
  `fail_k` block for status `k`.

Every check the Xl semantics makes by getting stuck (reserved registers,
ties, fixed operands, convention locations, arities) is repeated here, so a
program that stacks names only encodable operands. Emission is a
proved-once, re-run pass (style P), written in kernel-evaluable style. -/

namespace IxCC.Xv.Stacking

open IxCC.Lir (FunId Label)

abbrev NatMap (α : Type) := Std.TreeMap Nat α compare

/-! ## Addresses and rows -/

/-- A context-block cell `[r15 + off]`. -/
def ctxAt (off : Int) : X86.MemAddr := { base := some .r15, displacement := (Int32.ofInt off).toUInt32 }

/-- `entrySp`: the wrapper's `rsp` at its call, for the failure exit. -/
def entrySpCell : X86.MemAddr := ctxAt (-64)
/-- `stackLimit`: the lowest address a checked frame may reach. -/
def stackLimitCell : X86.MemAddr := ctxAt (-56)
/-- `stackBudget`: the stack an entry may use below `entrySp`. -/
def stackBudgetCell : X86.MemAddr := ctxAt (-48)

/-- `[rsp + off]`. -/
def rspAt (off : Nat) : X86.MemAddr := { base := some .rsp, displacement := UInt32.ofNat off }

/-- `[rsp − off]`. -/
def rspBelow (off : Nat) : X86.MemAddr :=
  { base := some .rsp, displacement := (Int32.ofInt (-(off : Int))).toUInt32 }

def cmpRM : X86.Op := { mn := .cmp, w := .w64, form := .RM }
def testMR : X86.Op := { mn := .test, w := .w64, form := .MR }
def orMR : X86.Op := { mn := .or, w := .w64, form := .MR }
def subRM : X86.Op := { mn := .sub, w := .w64, form := .RM }

def subRsp (n : Nat) : X86.Instr := X86.Instr.ofRow (X86.aluImmRow .sub .w64 (.reg .rsp) (UInt64.ofNat n))
def addRsp (n : Nat) : X86.Instr := X86.Instr.ofRow (X86.aluImmRow .add .w64 (.reg .rsp) (UInt64.ofNat n))

/-- `xor r32, r32`. -/
def zeroReg (r : X86.GPR) : X86.Instr := .op zeroRow [.reg r, .reg r]

/-- Status codes the export wrapper returns in `rax`. -/
def statusOf : Sem.Resource → Nat
  | .heap => 1
  | .stack => 2
  | .natOverflow => 3

def trapStatus : Nat := 4

/-! ## Frames -/

/-- The prologue after the stack check: allocate the frame, save. -/
def prologue (l : FrameLayout) : List X86.Instr :=
  (if l.size == 0 then [] else [subRsp l.size]) ++
    l.saveOff.map fun (r, o) => X86.Instr.store .w64 (rspAt o) r

/-- The epilogue before `ret` or a tail call: restore, free the frame. -/
def epilogue (l : FrameLayout) : List X86.Instr :=
  l.saveOff.map (fun (r, o) => X86.Instr.load .w64 r (rspAt o)) ++
    (if l.size == 0 then [] else [addRsp l.size])

/-- The stack check: `lea r11, [rsp − (size + slack)]; cmp r11,
[r15 − 56]; jb fail₂`, else on to label 0. -/
def stackCheck (l : FrameLayout) (fail₂ next : X86.BlockId) : X86.Block :=
  { instructions := #[X86.Instr.lea .r11 (rspBelow (l.size + slack))]
    terminator := .branch cmpRM [.reg .r11, .mem stackLimitCell] .unsignedLt fail₂ next }

/-! ## One function -/

/-- What emitting one function needs. -/
structure FnCtx where
  layout : FrameLayout
  inArgs : Nat
  /-- The block of label 0; label `l` is block `labelBase + l`. -/
  labelBase : Nat
  labels : Nat
  /-- Each function's entry block and parameter count. -/
  funcs : NatMap (Nat × Nat)
  /-- The exit group's first block (`fail₁`); `fail_k` is `exit + k − 1`. -/
  exit : Nat

namespace FnCtx

def failBlock (c : FnCtx) (k : Nat) : X86.BlockId := UInt32.ofNat (c.exit + k - 1)

def label (c : FnCtx) (l : Label) : Except String X86.BlockId :=
  if l < c.labels then pure (UInt32.ofNat (c.labelBase + l)) else throw s!"label {l} is not a block"

def callee (c : FnCtx) (g : FunId) : Except String (X86.BlockId × Nat) :=
  match c.funcs.get? g with
  | some (entry, arity) => pure (UInt32.ofNat entry, arity)
  | none => throw s!"function {g} does not exist"

/-- The frame cell of a stack location. -/
def cell (c : FnCtx) : Loc → Except String X86.MemAddr
  | .slot i =>
      match c.layout.slotOff[i]? with
      | some o => pure (rspAt o)
      | none => throw s!"slot {i} has no cell"
  | .outArg i => if i < c.layout.outArgs then pure (rspAt (8 * i)) else throw s!"outArg {i} is outside the frame"
  | .inArg i =>
      if i < c.inArgs then pure (rspAt (c.layout.size + 8 + 8 * i)) else throw s!"inArg {i} is not a parameter"
  | .reg _ => throw "a register is not a cell"

end FnCtx

/-- A register location that Xl operands may name. -/
def gpr : Loc → Except String X86.GPR
  | .reg r => if Xl.reserved r then throw s!"reserved register {repr r}" else pure r
  | _ => throw "a stack cell where a register is required"

/-- A machine address; address registers are registers, `ctx` is `r15`. -/
def amode (a : Amode Loc) : Except String X86.MemAddr :=
  match a.toMem (fun | .reg r => if Xl.reserved r then none else some r | _ => none) with
  | some m => pure m
  | none => throw "an address register is a stack cell or reserved"

namespace FnCtx

/-- A location as a machine operand: a register, or its frame cell. -/
def arg (c : FnCtx) : Loc → Except String X86.Arg
  | .reg r => (.reg ·) <$> gpr (.reg r)
  | l => (.mem ·) <$> c.cell l

/-- The machine operand of a bound slot (`Bound.isSlot`). -/
def slotArg (c : FnCtx) : Bound Loc → Except String X86.Arg
  | .input s (.r l) =>
      -- An address slot (`lea`) of a location would be the cell's address
      -- here but the location's value at Xl.
      if s.role == .address then throw "a location in an address slot" else c.arg l
  | .output _ l | .tied _ l _ => c.arg l
  | .input _ (.m a) | .memory _ a => (.mem ·) <$> amode a
  | .input _ (.i w) => pure (.imm w)
  | .fixedUse .. | .fixedDef .. | .fixedTied .. => throw "an implicit operand has no slot"

/-- The machine operands of a bound row, after the placement checks of
`Xl.execBound`: cells only in r/m slots (and written only at width 64),
ties at their use's location, implicit operands at their registers. -/
def rowArgs (c : FnCtx) (bs : List (Bound Loc)) : Except String (List X86.Arg) := do
  unless bs.all Xl.Bound.placeable do throw "an operand is not placeable"
  (bs.filter Bound.isSlot).mapM c.slotArg

def bind (o : X86.Op) (defs : List Loc) (args : List (XArg Loc)) : Except String (List (Bound Loc)) :=
  match bindRow o defs args with
  | some bs => pure bs
  | none => throw s!"operands do not bind to {repr o}"

end FnCtx

/-- The memory operands of a row. -/
def memArgs (xs : List X86.Arg) : Nat := (xs.filter fun | .mem _ => true | _ => false).length

def distinctLocs : List Loc → Bool
  | [] => true
  | l :: ls => !ls.contains l && distinctLocs ls

/-- A row whose stacked form computes what Xl's does: no stack traffic, no
8- or 16-bit write-only implicit register (its write keeps bits of what the
register held), at most one memory operand, distinct definitions, and,
unless `narrowOk` (a fused consumer, whose destination is zeroed first), no
8- or 16-bit write-only register destination. The validator's row checks
(`Validate.rowShapeOk`) imply all of them for allocated code. -/
def rowShape (o : X86.Op) (bs : List (Bound Loc)) (xs : List X86.Arg) (narrowOk : Bool) : Bool :=
  (X86.desc o).stack == .none && (X86.desc o).vecSem.isNone &&
    (X86.desc o).implicit.all (fun i => i.role.reads || i.width == .w32 || i.width == .w64) &&
    decide (memArgs xs ≤ 1) && distinctLocs (bs.flatMap Bound.defs) &&
    (narrowOk || !bs.any Bound.narrowOutput)

namespace FnCtx

/-- A `mov` between locations; never cell to cell. -/
def move (c : FnCtx) (dst src : Loc) : Except String (List X86.Instr) :=
  if dst == src then pure []
  else match dst, src with
    | .reg d, .reg s => do pure [X86.Instr.mov .w64 (← gpr (.reg d)) (.reg (← gpr (.reg s)))]
    | .reg d, s => do pure [X86.Instr.load .w64 (← gpr (.reg d)) (← c.cell s)]
    | d, .reg s => do pure [X86.Instr.store .w64 (← c.cell d) (← gpr (.reg s))]
    | _, _ => throw "a move between stack cells"

/-- A chain row in its stacked form: operands of its slot kinds, a stack-free
shape (a narrow destination only if `last`), no memory operand and no stack
cell among its uses and definitions (a chain's operands are registers). -/
def chainRowFits (o : X86.Op) (bs : List (Bound Loc)) (xs : List X86.Arg) (last : Bool) : Bool :=
  o.argsOk xs && rowShape o bs xs last && !xs.any X86.Arg.isMem &&
    bs.all (fun b => (b.uses ++ b.defs).all fun l => !l.isCell)

/-- The typed rows of a chain; only the last may have a narrow destination
(zeroed before the chain). -/
def chainRows (c : FnCtx) : List (X86.Op × List (Bound Loc)) → Except String (List (X86.Op × List X86.Arg))
  | [] => pure []
  | (o, bs) :: rest => do
      let xs ← c.rowArgs bs
      unless chainRowFits o bs xs rest.isEmpty do throw "chain operands do not fit their rows"
      pure ((o, xs) :: (← c.chainRows rest))

/-- The zeroing of a chain's narrow destinations `L`, none of them a use. -/
def chainZeroes (uses L : List Loc) : Except String (List X86.Instr) :=
  L.mapM fun l => do
    if uses.contains l then throw "a zeroed destination is also a use"
    pure (zeroReg (← gpr l))

/-- The stacked code of a chain whose parts are bound: the zeroing of the last
row's narrow destinations, then the chain as one instruction. -/
def chainCode (c : FnCtx) (bss : List (X86.Op × List (Bound Loc))) : Except String (List X86.Instr) := do
  let rows ← c.chainRows bss
  unless distinctLocs ((bss.flatMap Prod.snd).flatMap Bound.defs) do throw "chain definitions are not distinct"
  let zeroes ← chainZeroes ((bss.flatMap Prod.snd).flatMap Bound.uses)
    ((((bss.getLast?.map (·.2)).getD []).filter Bound.narrowOutput).flatMap Bound.defs)
  match rows with
  | first :: rest => pure (zeroes ++ [.chain first rest])
  | [] => throw "an empty chain"


def inst (c : FnCtx) : Inst Loc → Except String (List X86.Instr)
  | .op o defs args => do
      let bs ← bind o defs args
      let xs ← c.rowArgs bs
      unless o.linear && (X86.desc o).stack == .none && o.argsOk xs && rowShape o bs xs false do
        throw s!"{repr o} is not a stack-free linear row on these operands"
      pure [.op o xs]
  | .fused p pargs q defs cargs => do
      let pb ← bind p [] pargs
      let qb ← bind q defs cargs
      let pxs ← c.rowArgs pb
      let qxs ← c.rowArgs qb
      unless p.argsOk pxs && q.argsOk qxs && rowShape p pb pxs false && rowShape q qb qxs true do
        throw "fused operands do not fit their rows"
      let uses := (pb ++ qb).flatMap Bound.uses
      let zeroes ← ((qb.filter Bound.narrowOutput).flatMap Bound.defs).mapM fun l => do
        if uses.contains l then throw "a zeroed destination is also a use"
        pure (zeroReg (← gpr l))
      pure (zeroes ++ [.fused p pxs q qxs])
  | .chain parts =>
      match bindParts parts with
      | some bss => c.chainCode bss
      | none => throw "chain operands do not bind"
  | .move dst src => c.move dst src
  | .zero x => do pure [zeroReg (← gpr x)]
  | .vec16 op dst src1 src2 => do
      let md ← amode dst
      let ms1 ← src1.mapM amode
      let ms2 ← src2.mapM amode
      match op.emitRows md ms1 ms2 with
      | some rows => pure (rows.map fun (o, xs) => .op o xs)
      | none => throw "vec16 operand arity mismatch"
  | .call g args rets => do
      unless Xl.conventionArgs args && Xl.conventionResults rets do
        throw "call operands are off the convention"
      let (entry, arity) ← c.callee g
      unless args.length == arity do throw s!"call to {g} with {args.length} of {arity} arguments"
      pure [.call entry]

def edge (c : FnCtx) (e : Edge Loc) : Except String X86.BlockId := do
  unless e.args.isEmpty do throw "an edge passes arguments"
  c.label e.target

def term (c : FnCtx) : Term Loc → Except String (List X86.Instr × X86.Terminator)
  | .jmp e => do pure ([], .jump (← c.edge e))
  | .jcc p pargs defs cond t f => do
      let bs ← bind p defs pargs
      let xs ← c.rowArgs bs
      unless p.argsOk xs && rowShape p bs xs false do throw "branch operands do not fit the producer"
      pure ([], .branch p xs cond (← c.edge t) (← c.edge f))
  | .ret vs => do
      unless Xl.conventionResults vs do throw "results are off the convention"
      pure (epilogue c.layout, .ret)
  | .tail g args => do
      unless args.length ≤ Xl.nArgRegs && Xl.conventionArgs args do
        throw "tail-call arguments are off the convention or on the stack"
      let (entry, arity) ← c.callee g
      unless args.length == arity do throw s!"tail call to {g} with {args.length} of {arity} arguments"
      pure (epilogue c.layout, .tailCall entry)
  | .fail r => pure ([], .jump (c.failBlock (statusOf r)))
  | .trap => pure ([], .jump (c.failBlock trapStatus))

def block (c : FnCtx) (pre : List X86.Instr) (b : Block Loc) : Except String X86.Block := do
  unless b.params.isEmpty do throw "a block has parameters"
  let body ← b.body.toList.zipIdx.mapM fun (i, k) => (c.inst i).mapError (s!"instruction {k}: " ++ ·)
  let (post, t) ← (c.term b.term).mapError ("terminator: " ++ ·)
  pure { instructions := (pre ++ body.flatten ++ post).toArray, terminator := t }

end FnCtx

/-- Empty frame layout (`size = 0`, no slots/saves/outArgs), used to emit
unframed early-return blocks before a function's prologue runs. -/
def emptyLayout : FrameLayout := ⟨0, [], [], 0⟩

/-- Early-return shrink-wrapping plan for a function whose entry block (`0`)
branches to an unframed early-return block (`fastLbl`) vs a slow path (`slowLbl`).
When active, `emitFunc` places an unframed fast-path entry before the framed blocks:
- `start + 0`: unframed `b0` branching to `start + 1` (fast) vs `start + 2` (slow)
- `start + 1`: unframed `bFast` ending in `.ret` (zero prologue/epilogue)
- `start + 2`: `stackCheck` (if checked, else `prolJump`)
- `start + 3` (if checked): `prolJump` (`prologue l; .jump (labelBase + slowLbl)`)
- `labelBase + 0 .. labels - 1`: original framed blocks untouched. -/
structure ShrinkWrap where
  fastLbl : Label
  slowLbl : Label
  fastOnTrue : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Whether an instruction touches no stack cells, writes no saved callee-saved
register, and is a single-frame scalar op (`op`, `fused`, `move`, `zero`). -/
def instFrameFree (saved : List X86.GPR) : Inst Loc → Bool
  | .call .. | .chain .. | .vec16 .. => false
  | i =>
      (i.uses ++ i.defs).all (!·.isCell) &&
      i.defs.all fun | .reg r => !saved.contains r | _ => true

def blockBodyFrameFree (saved : List X86.GPR) (b : Block Loc) : Bool :=
  b.params.isEmpty && b.body.toList.all (instFrameFree saved)

/-- Registers forbidden from being defined in a shrink-wrapped entry block `b0`:
all callee-saved registers in `l.saved`, plus `r11` whenever a deferred stack
check runs on the slow path (`stackCheck` clobbers `r11`). -/
def swEntryForbidden (l : FrameLayout) (a : Facts) : List X86.GPR :=
  if FrameLayout.checked a l then .r11 :: l.saved else l.saved

def shrinkWrap? (f : Func Loc) (l : FrameLayout) (a : Facts) : Option ShrinkWrap :=
  if l.size == 0 || a.inArgs != 0 then none
  else
    let forbid0 := swEntryForbidden l a
    match f.blocks[0]? with
    | none => none
    | some b0 =>
        if !blockBodyFrameFree forbid0 b0 then none
        else
          match b0.term with
          | .jcc _ _ _ _ eT eF =>
              if !eT.args.isEmpty || !eF.args.isEmpty || eT.target == eF.target ||
                 !(eT.target < f.blocks.size) || !(eF.target < f.blocks.size) ||
                 !(b0.term.uses ++ b0.term.defs).all (!·.isCell) ||
                 !(b0.term.defs.all fun | .reg r => !forbid0.contains r | _ => true) then
                none
              else
                let isFast (lbl : Label) : Bool :=
                  match f.blocks[lbl]? with
                  | some bf =>
                      blockBodyFrameFree l.saved bf &&
                        match bf.term with
                        | .ret _ => true
                        | _ => false
                  | none => false
                if isFast eT.target then
                  some { fastLbl := eT.target, slowLbl := eF.target, fastOnTrue := true }
                else if isFast eF.target then
                  some { fastLbl := eF.target, slowLbl := eT.target, fastOnTrue := false }
                else none
          | _ => none

/-- Number of header blocks `emitFunc` places before `labelBase + 0`. -/
def headerBlocks (f : Func Loc) (l : FrameLayout) (a : Facts) : Nat :=
  let chk := if FrameLayout.checked a l then 1 else 0
  match shrinkWrap? f l a with
  | none => chk
  | some _ => 2 + chk + 1

/-- Entry block `b0` with its branch edges redirected to local targets `0` (fast)
and `1` (slow), for emission at `start + 0` with `labelBase := start + 1`. -/
def swEntryBlock (b0 : Block Loc) (sw : ShrinkWrap) : Block Loc :=
  let term' := match b0.term with
    | .jcc p pargs defs cond _ _ =>
        let fastEdge : Edge Loc := { target := 0, args := [] }
        let slowEdge : Edge Loc := { target := 1, args := [] }
        .jcc p pargs defs cond
          (if sw.fastOnTrue then fastEdge else slowEdge)
          (if sw.fastOnTrue then slowEdge else fastEdge)
    | t => t
  { b0 with term := term' }

/-- Header blocks of one function before `labelBase + 0`: either the optional
stack check, or the unframed early-return fast path followed by the deferred
stack check and prologue jump to `slowLbl`. -/
def emitHeader (funcs : NatMap (Nat × Nat)) (exit : Nat) (f : Func Loc) (l : FrameLayout) (a : Facts)
    (start : Nat) : Except String (List X86.Block) :=
  let chk := FrameLayout.checked a l
  let fail₂ : X86.BlockId := UInt32.ofNat (exit + 2 - 1)
  match shrinkWrap? f l a with
  | none =>
      pure (if chk then [stackCheck l fail₂ (UInt32.ofNat (start + 1))] else [])
  | some sw => do
      let some b0 := f.blocks[0]? | throw "shrink-wrap: missing entry block"
      let some bFast := f.blocks[sw.fastLbl]? | throw "shrink-wrap: missing fast block"
      let shift := headerBlocks f l a
      let c0 : FnCtx := { layout := emptyLayout, inArgs := 0, labelBase := start + 1, labels := 2, funcs, exit }
      let blk0 ← (c0.block [] (swEntryBlock b0 sw)).mapError ("shrink-wrap entry: " ++ ·)
      let blkFast ← (c0.block [] bFast).mapError ("shrink-wrap fast: " ++ ·)
      let prolJump : X86.Block :=
        { instructions := (prologue l).toArray
          terminator := .jump (UInt32.ofNat (start + shift + sw.slowLbl)) }
      let slowHead := if chk then [stackCheck l fail₂ (UInt32.ofNat (start + 3)), prolJump] else [prolJump]
      pure ([blk0, blkFast] ++ slowHead)

/-- The blocks of one function starting at block `start`: the header blocks
(optional early-return fast path and/or stack check), then one block per label. -/
def emitFunc (funcs : NatMap (Nat × Nat)) (exit : Nat) (f : Func Loc) (l : FrameLayout) (a : Facts)
    (start : Nat) : Except String (List X86.Block) := do
  unless f.blocks.size != 0 do throw "no blocks"
  unless a.inArgsUsed ≤ a.inArgs do throw "reads an incoming cell past its parameters"
  unless f.blocks.toList.all (fun b => !b.term.succs.contains 0) do throw "the entry block has a predecessor"
  let shift := headerBlocks f l a
  let c : FnCtx := { layout := l, inArgs := a.inArgs, labelBase := start + shift, labels := f.blocks.size, funcs, exit }
  let header ← emitHeader funcs exit f l a start
  let body ← f.blocks.toList.zipIdx.mapM fun (b, lbl) =>
    (c.block (if lbl == 0 then prologue l else []) b).mapError (s!"block {lbl}: " ++ ·)
  pure (header ++ body)

/-- How many blocks `emitFunc` produces. -/
def funcBlocks (f : Func Loc) (l : FrameLayout) (a : Facts) : Nat :=
  headerBlocks f l a + f.blocks.size

end IxCC.Xv.Stacking
