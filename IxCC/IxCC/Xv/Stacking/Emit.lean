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

/-- Whether a list of `(reg, offset)` pairs occupies contiguous 8-byte stack slots
starting at `base`: `base, base + 8, base + 16, …`. -/
def contiguousSaves (base : Nat) : List (X86.GPR × Nat) → Bool
  | [] => true
  | (_, o) :: rest => o == base && contiguousSaves (base + 8) rest

/-- When `l.saveOff` is non-empty and occupies contiguous 8-byte slots `[botPad, botPad + 8*k)`
inside `l.size` with `topPad = l.size - (botPad + 8*k)` and `push`/`pop` emission is strictly
more compact (`topPad == 0 || botPad == 0 || k ≥ 2`), returns `some (botPad, topPad)`. -/
def pushPopPads? (l : FrameLayout) : Option (Nat × Nat) :=
  match l.saveOff with
  | [] => none
  | (_, lo) :: rest =>
      let k := rest.length + 1
      let hi := lo + 8 * k
      if contiguousSaves (lo + 8) rest && decide (hi ≤ l.size) then
        let topPad := l.size - hi
        if topPad == 0 || lo == 0 || decide (2 ≤ k) then some (lo, topPad) else none
      else none

@[simp] theorem pushPopPads?_nil {size outArgs : Nat} {slotOff : List Nat} :
    pushPopPads? ⟨size, slotOff, [], outArgs⟩ = none := rfl

/-- The prologue after the stack check: allocate the frame and save callee-saved registers,
using compact 1–2-byte `push r64` instructions whenever `pushPopPads? l` applies. -/
def prologue (l : FrameLayout) : List X86.Instr :=
  match pushPopPads? l with
  | some (botPad, topPad) =>
      (if topPad == 0 then [] else [subRsp topPad]) ++
        l.saveOff.reverse.map (fun (r, _) => X86.Instr.push r) ++
        (if botPad == 0 then [] else [subRsp botPad])
  | none =>
      (if l.size == 0 then [] else [subRsp l.size]) ++
        l.saveOff.map fun (r, o) => X86.Instr.store .w64 (rspAt o) r

/-- The epilogue before `ret` or a tail call: restore callee-saved registers and free the frame,
using compact 1–2-byte `pop r64` instructions whenever `pushPopPads? l` applies. -/
def epilogue (l : FrameLayout) : List X86.Instr :=
  match pushPopPads? l with
  | some (botPad, topPad) =>
      (if botPad == 0 then [] else [addRsp botPad]) ++
        l.saveOff.map (fun (r, _) => X86.Instr.pop r) ++
        (if topPad == 0 then [] else [addRsp topPad])
  | none =>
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
  /-- Placed leaf block index and blob for each used extern slot `id`, if any. -/
  externBlocks : Nat → Option (Nat × X86.ExternBlob) := fun _ => none

namespace FnCtx

def failBlock (c : FnCtx) (k : Nat) : X86.BlockId := UInt32.ofNat (c.exit + k - 1)

def externTarget (c : FnCtx) (id : Nat) : Except String (X86.BlockId × X86.ExternBlob) :=
  match c.externBlocks id with
  | some (b, blob) => pure (UInt32.ofNat b, blob)
  | none => throw s!"extern blob #{id} is not placed"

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

private def renderGpr : X86.GPR → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

private def renderWidth : X86.Width → String
  | .w8 => "w8" | .w16 => "w16" | .w32 => "w32" | .w64 => "w64"

private def renderOp (o : X86.Op) : String :=
  s!"op({renderWidth o.w}/{renderWidth o.src})"

/-- A register location that Xl operands may name. -/
def gpr : Loc → Except String X86.GPR
  | .reg r => if Xl.reserved r then throw s!"reserved register {renderGpr r}" else pure r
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
  | none => throw s!"operands do not bind to {renderOp o}"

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
        throw s!"{renderOp o} is not a stack-free linear row on these operands"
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
  | .vec vi => do
      match vi with
      | .vload128 d src => do
          let m ← amode src
          pure [.op X86.Op.movdquLoad [.xmm d, .mem m.normalize]]
      | .vstore128 dst s => do
          let m ← amode dst
          pure [.op X86.Op.movdquStore [.mem m.normalize, .xmm s]]
      | .vmov d s => pure [.op X86.Op.movdqaRR [.xmm d, .xmm s]]
      | .vzero d => pure [.op X86.Op.pxorRR [.xmm d, .xmm d]]
      | .vbin op d s => pure [.op op.row [.xmm d, .xmm s]]
      | .vshift op d imm => pure [.op op.row [.xmm d, .imm (X86.signExtend8 imm)]]
      | .vpshufd d s imm => pure [.op X86.Op.pshufdRMI8 [.xmm d, .xmm s, .imm (X86.signExtend8 imm)]]
      | .vmovdFromGpr d src => do pure [.op X86.Op.movdLoad [.xmm d, .reg (← gpr src)]]
      | .vmovdToGpr dst s => do pure [.op X86.Op.movdStore [.reg (← gpr dst), .xmm s]]
      | .vmovqFromGpr d src => do pure [.op X86.Op.movqLoad [.xmm d, .reg (← gpr src)]]
      | .vmovqToGpr dst s => do pure [.op X86.Op.movqStore [.reg (← gpr dst), .xmm s]]
      | .vpmovmskb dst s => do pure [.op X86.Op.pmovmskbRM [.reg (← gpr dst), .xmm s]]
  | .call g args rets => do
      unless Xl.conventionArgs args && Xl.conventionResults rets do
        throw "call operands are off the convention"
      let (entry, arity) ← c.callee g
      unless args.length == arity do throw s!"call to {g} with {args.length} of {arity} arguments"
      pure [.call entry]
  | .externCall id args rets => do
      unless Xl.conventionArgs args && Xl.conventionResults rets do
        throw "externCall operands are off the convention"
      let (target, blob) ← c.externTarget id
      unless blob.wellFormed do
        throw s!"externCall {blob.name} is not well-formed"
      unless args.length == blob.arity && rets.length == blob.results do
        throw s!"externCall {blob.name} arity mismatch"
      if blob.usesParPtr then
        pure [X86.Instr.mov .w64 .r9 (.reg .rsp), .call target]
      else
        pure [.call target]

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

/-- Multi-block prefix early-return shrink-wrapping plan for a function whose
entry prefix (`pfx`, starting at `0`) consists of frame-free `.jcc` blocks
reaching unframed early-return `.ret` blocks (`fastRets`) vs slow-path entries
(`slows`). When active, `emitHeader` places the unframed header before the
framed blocks:
- `start + i` (`i < pfx.length`): unframed prefix block `pfx[i]` with edges redirected
- `start + pfx.length + j` (`j < fastRets.length`): unframed fast-return block `fastRets[j]`
- `start + pfx.length + fastRets.length + k * slowStride` (`k < slows.length`):
  deferred `stackCheck` (if `checked`) + `prologue l; .jump (labelBase + slows[k])`
- `labelBase + 0 .. labels - 1`: original framed blocks untouched. -/
structure ShrinkWrap where
  pfx : List Label
  fastRets : List Label
  slows : List Label
  checked : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- First index of `lbl` in `xs`, if present. -/
def idxOf? : List Label → Label → Option Nat
  | [], _ => none
  | x :: xs, lbl => if x == lbl then some 0 else (idxOf? xs lbl).map (· + 1)

/-- Number of header blocks per slow trampoline (`2` when checked, `1` otherwise). -/
def ShrinkWrap.slowStride (sw : ShrinkWrap) : Nat :=
  if sw.checked then 2 else 1

/-- Total number of header blocks emitted for a shrink-wrap plan. -/
def ShrinkWrap.headerLen (sw : ShrinkWrap) : Nat :=
  sw.pfx.length + sw.fastRets.length + sw.slows.length * sw.slowStride

/-- Local header offset (relative to `start`) for a target label leaving a prefix block. -/
def ShrinkWrap.targetOffset (sw : ShrinkWrap) (lbl : Label) : Nat :=
  match idxOf? sw.pfx lbl with
  | some i => i
  | none =>
      match idxOf? sw.fastRets lbl with
      | some j => sw.pfx.length + j
      | none =>
          match idxOf? sw.slows lbl with
          | some k => sw.pfx.length + sw.fastRets.length + k * sw.slowStride
          | none => 0

/-- Whether an instruction touches no stack cells, writes no saved callee-saved
register, and is a single-frame scalar op (`op`, `fused`, `move`, `zero`). -/
def instFrameFree (saved : List X86.GPR) : Inst Loc → Bool
  | .call .. | .externCall .. | .chain .. | .vec16 .. | .vec .. => false
  | i =>
      (i.uses ++ i.defs).all (!·.isCell) &&
      i.defs.all fun | .reg r => !saved.contains r | _ => true

def blockBodyFrameFree (saved : List X86.GPR) (b : Block Loc) : Bool :=
  b.params.isEmpty && b.body.toList.all (instFrameFree saved)

/-- Registers forbidden from being defined in any shrink-wrapped prefix block:
all callee-saved registers in `l.saved`, plus `r11` whenever a deferred stack
check runs on the slow path (`stackCheck` clobbers `r11`). -/
def swEntryForbidden (l : FrameLayout) (a : Facts) : List X86.GPR :=
  if FrameLayout.checked a l then .r11 :: l.saved else l.saved

/-- Whether block `lbl` is a frame-free early-return `.ret` block. -/
def isFastRetBlock (f : Func Loc) (l : FrameLayout) (lbl : Label) : Bool :=
  match f.blocks[lbl]? with
  | some bf =>
      blockBodyFrameFree l.saved bf &&
        match bf.term with
        | .ret _ => true
        | _ => false
  | none => false

/-- Whether block `lbl` is a frame-free `.jcc` block eligible for the unframed prefix. -/
def isPfxBlock (f : Func Loc) (l : FrameLayout) (a : Facts) (lbl : Label) : Bool :=
  let forbid := swEntryForbidden l a
  match f.blocks[lbl]? with
  | none => false
  | some b =>
      blockBodyFrameFree forbid b &&
        match b.term with
        | .jcc _ _ _ _ eT eF =>
            eT.args.isEmpty && eF.args.isEmpty &&
            decide (eT.target < f.blocks.size) && decide (eF.target < f.blocks.size) &&
            (b.term.uses ++ b.term.defs).all (!·.isCell) &&
            (b.term.defs.all fun | .reg r => !forbid.contains r | _ => true)
        | _ => false

/-- Trusted flat validator for a `ShrinkWrap` plan (all soundness proofs invert this). -/
def shrinkWrapValid (f : Func Loc) (l : FrameLayout) (a : Facts) (sw : ShrinkWrap) : Bool :=
  l.size != 0 && a.inArgs == 0 && (sw.checked == FrameLayout.checked a l) &&
  (sw.pfx[0]? == some 0) && !sw.fastRets.isEmpty && !sw.slows.isEmpty &&
  sw.pfx.all (fun x => !sw.fastRets.contains x) &&
  sw.pfx.all (fun lbl =>
    isPfxBlock f l a lbl &&
      match f.blocks[lbl]? with
      | some b =>
          match b.term with
          | .jcc _ _ _ _ eT eF =>
              (sw.pfx.contains eT.target || sw.fastRets.contains eT.target || sw.slows.contains eT.target) &&
              (sw.pfx.contains eF.target || sw.fastRets.contains eF.target || sw.slows.contains eF.target)
          | _ => false
      | none => false) &&
  sw.fastRets.all (isFastRetBlock f l) &&
  sw.slows.all (fun lbl => decide (lbl < f.blocks.size) && lbl != 0)

/-- Append `x` to `xs` if not already present. -/
private def pushUniq (xs : List Label) (x : Label) : List Label :=
  if xs.contains x then xs else xs ++ [x]

/-- Bounded BFS collecting up to `fuel` frame-free prefix `.jcc` blocks from entry `0`. -/
private def collectPrefix (f : Func Loc) (l : FrameLayout) (a : Facts) :
    Nat → List Label → List Label → List Label → List Label →
      (List Label × List Label × List Label)
  | 0, queue, pfx, fast, slow =>
      queue.foldl (fun (p, fa, sl) lbl =>
        if p.contains lbl then (p, fa, sl)
        else if isFastRetBlock f l lbl then (p, pushUniq fa lbl, sl)
        else (p, fa, pushUniq sl lbl)) (pfx, fast, slow)
  | _ + 1, [], pfx, fast, slow => (pfx, fast, slow)
  | fuel + 1, lbl :: rest, pfx, fast, slow =>
      if pfx.contains lbl || fast.contains lbl || slow.contains lbl then
        collectPrefix f l a fuel rest pfx fast slow
      else if isPfxBlock f l a lbl then
        match f.blocks[lbl]? with
        | some b =>
            match b.term with
            | .jcc _ _ _ _ eT eF =>
                collectPrefix f l a fuel (rest ++ [eT.target, eF.target])
                  (pfx ++ [lbl]) fast slow
            | _ => collectPrefix f l a fuel rest pfx fast (pushUniq slow lbl)
        | none => collectPrefix f l a fuel rest pfx fast (pushUniq slow lbl)
      else if isFastRetBlock f l lbl then
        collectPrefix f l a fuel rest pfx (pushUniq fast lbl) slow
      else
        collectPrefix f l a fuel rest pfx fast (pushUniq slow lbl)

def shrinkWrap? (f : Func Loc) (l : FrameLayout) (a : Facts) : Option ShrinkWrap :=
  if l.size == 0 || a.inArgs != 0 then none
  else
    let (pfx, fastRets, slows) := collectPrefix f l a 8 [0] [] [] []
    if pfx.length > 4 || slows.length > 2 then none
    else
      let sw : ShrinkWrap := { pfx, fastRets, slows, checked := FrameLayout.checked a l }
      if shrinkWrapValid f l a sw then some sw else none

/-- Number of header blocks `emitFunc` places before `labelBase + 0`. -/
def headerBlocks (f : Func Loc) (l : FrameLayout) (a : Facts) : Nat :=
  let chk := if FrameLayout.checked a l then 1 else 0
  match shrinkWrap? f l a with
  | none => chk
  | some sw => sw.headerLen

/-- Prefix block `b` with its branch edges redirected to local header offsets
`sw.targetOffset e.target`, for emission with `labelBase := start`. -/
def swEntryBlock (b : Block Loc) (sw : ShrinkWrap) : Block Loc :=
  let term' := match b.term with
    | .jcc p pargs defs cond eT eF =>
        .jcc p pargs defs cond
          { target := sw.targetOffset eT.target, args := [] }
          { target := sw.targetOffset eF.target, args := [] }
    | t => t
  { b with term := term' }

/-- Emit one deferred slow-path trampoline (optional `stackCheck` + `prologue; jump`). -/
def emitSlowTrampoline (l : FrameLayout) (chk : Bool) (fail₂ : X86.BlockId)
    (slowStart target : Nat) : List X86.Block :=
  let prolJump : X86.Block :=
    { instructions := (prologue l).toArray
      terminator := .jump (UInt32.ofNat target) }
  if chk then [stackCheck l fail₂ (UInt32.ofNat (slowStart + 1)), prolJump]
  else [prolJump]

/-- Header blocks of one function before `labelBase + 0`: either the optional
stack check, or the unframed multi-block early-return prefix followed by the
fast-return blocks and deferred slow-path trampolines. -/
def emitHeader (funcs : NatMap (Nat × Nat)) (exit : Nat) (f : Func Loc) (l : FrameLayout) (a : Facts)
    (start : Nat) (externBlocks : Nat → Option (Nat × X86.ExternBlob) := fun _ => none) :
    Except String (List X86.Block) :=
  let chk := FrameLayout.checked a l
  let fail₂ : X86.BlockId := UInt32.ofNat (exit + 2 - 1)
  match shrinkWrap? f l a with
  | none =>
      pure (if chk then [stackCheck l fail₂ (UInt32.ofNat (start + 1))] else [])
  | some sw => do
      let shift := headerBlocks f l a
      let c0 : FnCtx := { layout := emptyLayout, inArgs := 0, labelBase := start, labels := shift, funcs, exit, externBlocks }
      let pfxBlks ← sw.pfx.mapM fun lbl => do
        let some b := f.blocks[lbl]? | throw "shrink-wrap: missing prefix block"
        (c0.block [] (swEntryBlock b sw)).mapError (fun e => "shrink-wrap entry: " ++ e)
      let fastBlks ← sw.fastRets.mapM fun lbl => do
        let some b := f.blocks[lbl]? | throw "shrink-wrap fast: missing fast block"
        (c0.block [] b).mapError (fun e => "shrink-wrap fast: " ++ e)
      let slowBase := start + sw.pfx.length + sw.fastRets.length
      let slowBlks := (sw.slows.zipIdx.map fun (lbl, k) =>
        emitSlowTrampoline l sw.checked fail₂ (slowBase + k * sw.slowStride) (start + shift + lbl)).flatten
      pure (pfxBlks ++ fastBlks ++ slowBlks)

/-- The blocks of one function starting at block `start`: the header blocks
(optional early-return fast path and/or stack check), then one block per label. -/
def emitFunc (funcs : NatMap (Nat × Nat)) (exit : Nat) (f : Func Loc) (l : FrameLayout) (a : Facts)
    (start : Nat) (externBlocks : Nat → Option (Nat × X86.ExternBlob) := fun _ => none) :
    Except String (List X86.Block) := do
  unless f.blocks.size != 0 do throw "no blocks"
  unless a.inArgsUsed ≤ a.inArgs do throw "reads an incoming cell past its parameters"
  unless f.blocks.toList.all (fun b => !b.term.succs.contains 0) do throw "the entry block has a predecessor"
  let shift := headerBlocks f l a
  let c : FnCtx := { layout := l, inArgs := a.inArgs, labelBase := start + shift, labels := f.blocks.size, funcs, exit, externBlocks }
  let header ← emitHeader funcs exit f l a start externBlocks
  let body ← f.blocks.toList.zipIdx.mapM fun (b, lbl) =>
    (c.block (if lbl == 0 then prologue l else []) b).mapError (s!"block {lbl}: " ++ ·)
  pure (header ++ body)

/-- How many blocks `emitFunc` produces. -/
def funcBlocks (f : Func Loc) (l : FrameLayout) (a : Facts) : Nat :=
  headerBlocks f l a + f.blocks.size

end IxCC.Xv.Stacking
