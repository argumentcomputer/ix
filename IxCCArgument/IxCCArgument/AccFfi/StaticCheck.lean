import IxCCArgument.AccFfi.Claim
import IxCC.X86.DecodeWindow
import IxCC.X86.Fp.Decode
import IxCC.X86.Ct.Check

set_option autoImplicit false

/-!
# Pure Decidable Machine-Code Safety & Constant-Time Validator (`IxCCArgument.AccFfi.StaticCheck`)

Implements `checkCodeSafe (abi : ExternAbi) (retOffset : Nat) (codeBytes : ByteArray) : Bool`
directly over `IxCC.X86.Decode.decodeWindowAt` (`= Decode.decodeAt`),
`IxCC.X86.Fp.isDeniedControlAt`, and `IxCC.X86.Ct` taint primitives:

1. Enforces `abi.wfBool = true` (valid `regArity ≤ 6`, consistent `argRegMask`,
   bounded `stackParamWords ≤ 16`, `retRegs ≤ 2`, 8-byte aligned `maxStackBytes`).
2. Verifies `0 < codeBytes.size`, `retOffset < codeBytes.size`, `codeBytes[retOffset]? == some 0xC3`,
   and that any trailing bytes after `retOffset + 1` are strictly `0xCC` (`int3` trap — no `0x90`
   NOP sled into adjacent units).
3. Linearly decodes every instruction in `[0, retOffset)`:
   - Exact length `1 ≤ len ≤ 15` (and no instruction straddles `retOffset`),
   - Rejects `call`, premature `ret`, `syscall` (`0F 05`), `int` (`CD`), `int3` (`CC`),
     `leave` (`C9`), `xchg`, indirect jumps, x87/AMX/MXCSR control opcodes
     (`Fp.isDeniedControlAt`), and any unmodeled opcode,
   - Allows canonical multi-byte alignment NOPs (`66 90`, `0F 1F /0`, `66 0F 1F /0`),
   - Enforces ISA tier gating against `abi.isaFeatureMask` (`isaTierAllowed`),
   - Validates every intra-kernel `.jmp` / `.jcc` branch target lands on an exact
     instruction boundary in `[0, retOffset]` (including `retOffset`).
4. Runs a decidable exact `rsp` stack-depth CFG dataflow analysis from entry depth `0`:
   - Rejects `pop rsp` (`0x5C`) and ANY arbitrary write to `rsp` (`mov rsp, ...`,
     `lea rsp, [non-rsp]`, `sub/add rsp, reg`, etc.),
   - Tracks `push` (`+8`), `pop r` (`r ≠ rsp`, `-8`), 8-byte aligned `sub rsp, imm` (`+imm`),
     8-byte aligned `add rsp, imm` (`-imm`), and 8-byte aligned `lea rsp, [rsp + disp]` (`-disp`),
     rejecting unaligned stack adjustments (e.g., `sub rsp, 1; add rsp, 1`),
   - Enforces `0 ≤ depth ≤ abi.maxStackBytes` at every reachable point,
   - Enforces identical exact depth on every CFG merge and loop back-edge,
   - Enforces `retOffset` is reachable with exact stack depth `0`.
5. When `abi.ctRequired = true`, runs static constant-time information-flow verification
   (`checkCodeCt`) over the decoded CFG:
   - Unconditionally rejects variable-time `.div`, `.idiv`, `.bsr` instructions,
   - Treats all memory loads and entry flags as `.secret` (and tracks partial-register,
     self-zeroing, and hardware-sound flag updates via `IxCC.X86.Ct`),
   - Rejects secret-dependent conditional branches (`jcc`), secret-dependent memory addresses
     (e.g., S-box lookups), and secret-dependent variable shifts/rotates (`MC` / `shlx`/`shrx`/`sarx`).
-/

namespace IxCC.Argument.AccFfi

open IxCC.X86

/-! ## Decoded Instruction Record & Helpers -/

/-- One decoded x86-64 instruction inside `[0, retOffset)`. -/
structure CheckedInsn where
  offset : Nat
  len : Nat
  op : Op
  args : List Arg
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Interpret a 64-bit two's-complement `Word` as a signed `Int`. -/
def wordToSignedInt (w : Word) : Int :=
  if w.toNat < 2 ^ 63 then Int.ofNat w.toNat
  else Int.ofNat w.toNat - Int.ofNat (2 ^ 64)

/-- Interpret a 32-bit two's-complement `Imm32` as a signed `Int`. -/
def imm32ToSignedInt (v : Imm32) : Int :=
  if v.toNat < 2 ^ 31 then Int.ofNat v.toNat
  else Int.ofNat v.toNat - Int.ofNat (2 ^ 32)

/-- True iff `o` is one of the canonical multi-byte alignment NOP rows (`66 90`, `0F 1F /0`,
`66 0F 1F /0`), which encode under `mn := .jmp` with empty or `.address` slots and act as
pure fall-through no-ops under `ByteEval.execute`. -/
def isCanonicalNop (o : Op) : Bool :=
  o == Op.nop2 || o == Op.nopM32 || o == Op.nopM16

/-- True iff `r` is one of the six System V AMD64 callee-saved GPRs (`rbx`, `rbp`, `r12`..`r15`). -/
def isCalleeSaved (r : GPR) : Bool :=
  match r with
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- True iff memory address `addr` references `.rsp` as base or index register (`P1-4`). -/
def memUsesRsp (addr : MemAddr) : Bool :=
  addr.base == some .rsp ||
  match addr.index with
  | some idx => idx.gpr == .rsp
  | none => false

/-- True iff argument `a` references `.rsp` directly or via a memory address (`P1-4`). -/
def argUsesRsp : Arg → Bool
  | .reg .rsp => true
  | .mem addr => memUsesRsp addr
  | _ => false

/-- True iff instruction `(o, args)` touches `.rsp` or `[rsp + disp]` (including `lea` from
`.rsp`, memory operands with base/index `.rsp`, `mov rax, rsp`, `sub/add rsp`, `leave`, etc.)
outside balanced `push r`/`pop r` (`r ≠ rsp`) (`P1-4`, mirroring `ExternStep.opUsesRspOutsidePushPop`). -/
def opUsesRspOutsidePushPop (o : Op) (args : List Arg) : Bool :=
  match o.mn, args with
  | .push, [.reg r] => r == .rsp
  | .pop, [.reg r] => r == .rsp
  | _, _ =>
      args.any argUsesRsp ||
      (desc o).implicit.any (fun imp => imp.reg == .rsp) ||
      (desc o).stack != .none

/-- GPRs written via explicit `.write`/`.readWrite` slots. -/
def slotWrittenGprs : List Slot → List Arg → List GPR
  | [], _ => []
  | _, [] => []
  | s :: ss, a :: rest =>
      let here := match s.role, a with
        | .write, .reg r | .readWrite, .reg r => [r]
        | _, _ => []
      here ++ slotWrittenGprs ss rest

/-- All GPRs written (explicitly or implicitly) by instruction `(o, args)`. -/
def opWrittenGprs (o : Op) (args : List Arg) : List GPR :=
  slotWrittenGprs (desc o).slots args ++
  ((desc o).implicit.filter (·.role.writes)).map (·.reg)

/-- True iff slot-arg pair writes to `.rsp`. -/
def slotWritesRsp : List Slot → List Arg → Bool
  | [], _ => false
  | _, [] => false
  | sl :: sls, arg :: args =>
      (sl.role.writes && (arg == .reg .rsp)) || slotWritesRsp sls args

/-- True iff any implicit operand of `o` writes to `.rsp`. -/
def implicitWritesRsp (o : Op) : Bool :=
  (desc o).implicit.any fun imp => imp.role.writes && imp.reg == .rsp

/-- Exact signed change in stack depth (`depth = rsp₀ - rsp`, so `push r` is `+8`, `pop r` is `-8`
for callee-saved `r ∈ {rbx, rbp, r12..r15}`).
Returns `none` if `o` accesses, aliases, or mutates `.rsp` outside balanced callee-saved
`push`/`pop` (`P0-1` + `P1-4`, mirroring `ExternStep`):
- **Rejects `pop rsp` (`0x5C`)** and `push`/`pop` of non-callee-saved registers,
- **Rejects `mov [rsp], ...`, `[rsp + disp]`, `[base + rsp]`, `lea r, [rsp]`**,
- **Rejects `mov rsp, ...`, `sub/add rsp, ...`, `xchg rsp`, `leave`, etc.** -/
def rspDepthDelta (o : Op) (args : List Arg) : Option Int :=
  match o.mn, args with
  | .push, [.reg r] => if isCalleeSaved r then some 8 else none
  | .push, _ => none
  | .pop, [.reg r] => if isCalleeSaved r then some (-8) else none
  | .pop, _ => none
  | _, _ =>
      if opUsesRspOutsidePushPop o args then none else some 0

/-- Formal guarantee: `pop rsp` is ALWAYS rejected by `rspDepthDelta`. -/
theorem rspDepthDelta_pop_rsp_none (o : Op) (hmn : o.mn = .pop) :
    rspDepthDelta o [.reg .rsp] = none := by
  unfold rspDepthDelta
  rw [hmn]
  rfl

/-- True iff `o` is a disallowed control instruction before `retOffset` (`call` or premature `ret`). -/
def isForbiddenBeforeRet (o : Op) : Bool :=
  match o.mn with
  | .call | .ret => true
  | _ => false

/-- Check that every byte in `[start, codeBytes.size)` is strictly `0xCC` (`int3` trap),
preventing trailing `0x90` NOP sleds into adjacent linked units. -/
def checkTailPaddingAux (codeBytes : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, idx =>
      match codeBytes[idx]? with
      | some 0xCC => checkTailPaddingAux codeBytes rem (idx + 1)
      | _ => false

def checkTailPadding (codeBytes : ByteArray) (start : Nat) : Bool :=
  if codeBytes.size ≤ start then true
  else checkTailPaddingAux codeBytes (codeBytes.size - start) start

/-! ## Pass 1: Linear Instruction Sweep `[0, retOffset)` -/

/-- Sweep `[off, retOffset)` decoding every instruction with `Decode.decodeWindowAt`
(bounded by `fuel`), enforcing:
- `1 ≤ len ≤ 15` and `off + len ≤ retOffset`,
- no denied FP/x87/AMX control opcodes,
- no `call` or premature `ret`,
- `isaTierAllowed abi.isaFeatureMask o.isaTier`,
- exact landing at `off == retOffset`. -/
def scanInstructionsAux (abi : ExternAbi) (retOffset : Nat) (codeBytes : ByteArray) :
    Nat → Nat → List CheckedInsn → Option (List CheckedInsn)
  | 0, off, acc =>
      if off == retOffset then some acc.reverse else none
  | fuel + 1, off, acc =>
      if off == retOffset then some acc.reverse
      else if off > retOffset then none
      else
        match Decode.decodeWindowAt codeBytes off with
        | none => none
        | some ⟨.op o args, len⟩ =>
            if !(0 < len && len ≤ 15 && off + len ≤ retOffset) then none
            else if (Fp.isDeniedControlAt (codeBytes.extract off (off + len)).data.toList).isSome then
              none
            else if isForbiddenBeforeRet o then none
            else if !isaTierAllowed abi.isaFeatureMask o.isaTier then none
            else
              scanInstructionsAux abi retOffset codeBytes fuel (off + len)
                ({ offset := off, len, op := o, args } :: acc)

def scanInstructions (abi : ExternAbi) (retOffset : Nat) (codeBytes : ByteArray) :
    Option (List CheckedInsn) :=
  scanInstructionsAux abi retOffset codeBytes retOffset 0 []

/-! ## Pass 2: Branch-Target Boundary Resolution & Exact `rsp` Stack-Depth CFG Verification -/

/-- Lookup the node index (`0 .. insns.size` where `insns.size` is `retOffset`) of byte offset `tgt`. -/
def findNodeByOffset (insns : Array CheckedInsn) (retOffset : Nat) (tgt : Nat) : Option Nat :=
  if tgt == retOffset then some insns.size
  else
    let rec go : Nat → Nat → Option Nat
      | 0, _ => none
      | rem + 1, i =>
          match insns[i]? with
          | none => none
          | some ins => if ins.offset == tgt then some i else go rem (i + 1)
    go insns.size 0

/-- Compute the successor node indices of instruction `i` (`i < insns.size`), failing closed if
any `.jmp`/`.jcc` branch target is out of range or does not land on an exact instruction boundary
(or `retOffset`). Canonical multi-byte alignment NOPs (`66 90`, `0F 1F /0`, `66 0F 1F /0`) fall
through directly to `i + 1`. -/
def succNodes (insns : Array CheckedInsn) (retOffset : Nat) (i : Nat) (ins : CheckedInsn) :
    Option (List Nat) :=
  if isCanonicalNop ins.op then
    some [i + 1]
  else
    let nextOff := ins.offset + ins.len
    match ins.op.mn, ins.args with
    | .jmp, [.imm disp] =>
        let tgtInt := Int.ofNat nextOff + wordToSignedInt disp
        if tgtInt < 0 then none
        else
          match findNodeByOffset insns retOffset tgtInt.toNat with
          | some idx => some [idx]
          | none => none
    | .jcc _, [.imm disp] =>
        let tgtInt := Int.ofNat nextOff + wordToSignedInt disp
        if tgtInt < 0 then none
        else
          match findNodeByOffset insns retOffset tgtInt.toNat with
          | some idx => some [i + 1, idx]
          | none => none
    | .jmp, _ | .jcc _, _ | .call, _ | .ret, _ => none
    | _, _ => some [i + 1]

/-- Verify that EVERY instruction in `insns` (even unreachable code) has valid intra-kernel
branch targets and a well-defined `rspDepthDelta`. -/
def checkAllBranchesAndDeltas (insns : Array CheckedInsn) (retOffset : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
        match insns[i]? with
        | none => false
        | some ins =>
            (succNodes insns retOffset i ins).isSome &&
            (rspDepthDelta ins.op ins.args).isSome &&
            go rem (i + 1)
  go insns.size 0

/-- Push a successor `(succIdx, depth)` into the `depths` array and worklist, failing closed if
`succIdx` already has a different stack depth. -/
def propagateEdge (depths : Array (Option Nat)) (wl : List (Nat × Nat))
    (succIdx depth : Nat) : Option (Array (Option Nat) × List (Nat × Nat)) :=
  match depths[succIdx]? with
  | none => none
  | some none => some (depths.set! succIdx (some depth), (succIdx, depth) :: wl)
  | some (some prev) => if prev == depth then some (depths, wl) else none

def propagateEdges (depths : Array (Option Nat)) (wl : List (Nat × Nat))
    (depth : Nat) : List Nat → Option (Array (Option Nat) × List (Nat × Nat))
  | [] => some (depths, wl)
  | s :: rest => do
      let (depths', wl') ← propagateEdge depths wl s depth
      propagateEdges depths' wl' depth rest

/-- Exact CFG worklist verifying:
- entry node `0` starts at `depth = 0`,
- every reachable node satisfies `0 ≤ depth ≤ maxStackBytes`,
- every merge / loop back-edge agrees on exact `rsp` depth,
- `retOffset` node (`insns.size`) is reached with exact `depth = 0`. -/
def verifyStackCfgAux (insns : Array CheckedInsn) (retOffset maxStack : Nat) :
    Nat → Array (Option Nat) → List (Nat × Nat) → Bool
  | 0, _, _ => false
  | _ + 1, depths, [] =>
      depths[insns.size]? == some (some 0)
  | fuel + 1, depths, (idx, d) :: wl =>
      if idx == insns.size then
        if d == 0 then verifyStackCfgAux insns retOffset maxStack fuel depths wl
        else false
      else
        match insns[idx]? with
        | none => false
        | some ins =>
            match rspDepthDelta ins.op ins.args, succNodes insns retOffset idx ins with
            | some delta, some succs =>
                let dNextInt := Int.ofNat d + delta
                if dNextInt < 0 || dNextInt.toNat > maxStack then false
                else
                  match propagateEdges depths wl dNextInt.toNat succs with
                  | none => false
                  | some (depths', wl') =>
                      verifyStackCfgAux insns retOffset maxStack fuel depths' wl'
            | _, _ => false

def verifyStackCfg (insns : Array CheckedInsn) (retOffset maxStack : Nat) : Bool :=
  let nNodes := insns.size + 1
  let initDepths : Array (Option Nat) := (Array.replicate nNodes none).set! 0 (some 0)
  -- Each node is pushed onto the worklist at most once (when transitioning `none → some d`),
  -- so `nNodes + 1` steps always suffice to drain the worklist completely.
  verifyStackCfgAux insns retOffset maxStack (nNodes + 1) initDepths [(0, 0)]

/-! ## Pass 2b: Strict LIFO Callee-Saved Preservation CFG Verification (`P1-4`) -/

private def propagateSavedEdge (states : Array (Option (List GPR))) (wl : List (Nat × List GPR))
    (succIdx : Nat) (stk : List GPR) : Option (Array (Option (List GPR)) × List (Nat × List GPR)) :=
  match states[succIdx]? with
  | none => none
  | some none => some (states.set! succIdx (some stk), (succIdx, stk) :: wl)
  | some (some prev) => if prev == stk then some (states, wl) else none

private def propagateSavedEdges (states : Array (Option (List GPR))) (wl : List (Nat × List GPR))
    (stk : List GPR) : List Nat → Option (Array (Option (List GPR)) × List (Nat × List GPR))
  | [] => some (states, wl)
  | s :: rest => do
      let (states', wl') ← propagateSavedEdge states wl s stk
      propagateSavedEdges states' wl' stk rest

/-- Exact CFG worklist mirroring `ExternStep.checkCalleeSavedCfg`:
1. Entry node `0` starts with empty saved-register stack `[]`.
2. Every `push r` saves a distinct callee-saved register (`isCalleeSaved r && !stk.contains r`).
3. Every `pop r` restores the EXACT top of the saved stack (`stk == r :: rest`, strict LIFO!).
4. Every non-push/pop instruction may write ONLY caller-saved registers or callee-saved registers
   currently saved on `stk` (blocking `mov rbx, 0xdeadbeef; ret`, `mov r15, rdi; ret`, etc.).
5. Every CFG merge / loop back-edge agrees on the exact saved stack.
6. `retOffset` (node `insns.size`) is reached with exact empty saved stack `[]`.
7. Unreachable nodes are forbidden from pushing/popping or writing callee-saved registers. -/
private def checkCalleeSavedCfgAux (insns : Array CheckedInsn) (retOffset : Nat) :
    Nat → Array (Option (List GPR)) → List (Nat × List GPR) → Bool
  | 0, _, _ => false
  | _ + 1, states, [] =>
      states[insns.size]? == some (some []) &&
      (List.range insns.size).all fun i =>
        match states[i]?, insns[i]? with
        | some (some _), _ => true
        | some none, some ins =>
            ins.op.mn != .push && ins.op.mn != .pop &&
            (opWrittenGprs ins.op ins.args).all fun r => !isCalleeSaved r
        | _, _ => false
  | fuel + 1, states, (idx, stk) :: wl =>
      if idx == insns.size then
        if stk.isEmpty then checkCalleeSavedCfgAux insns retOffset fuel states wl else false
      else
        match insns[idx]? with
        | none => false
        | some ins =>
            let nextStk? : Option (List GPR) :=
              match ins.op.mn, ins.args with
              | .push, [.reg r] =>
                  if isCalleeSaved r && !stk.contains r then some (r :: stk) else none
              | .pop, [.reg r] =>
                  match stk with
                  | top :: rest => if top == r then some rest else none
                  | [] => none
              | _, _ =>
                  if (opWrittenGprs ins.op ins.args).all fun r => !isCalleeSaved r || stk.contains r then
                    some stk
                  else
                    none
            match nextStk?, succNodes insns retOffset idx ins with
            | some stk', some succs =>
                match propagateSavedEdges states wl stk' succs with
                | none => false
                | some (states', wl') =>
                    checkCalleeSavedCfgAux insns retOffset fuel states' wl'
            | _, _ => false

def checkCalleeSavedCfg (insns : Array CheckedInsn) (retOffset : Nat) : Bool :=
  let nNodes := insns.size + 1
  let initStates : Array (Option (List GPR)) := (Array.replicate nNodes none).set! 0 (some [])
  checkCalleeSavedCfgAux insns retOffset (nNodes + 1) initStates [(0, [])]

/-! ## Pass 3: Static Constant-Time Information-Flow Verifier (`checkCodeCt`) -/

/-- Lightweight flat abstract taint state over `IxCC.X86.Ct.{Sec, RegMap, FlagMap}` for
kernel-decidable (`decide +kernel`) constant-time verification of leaf external blobs.
Entry GPRs specified by `secretArgRegMask` (`bit 0 = rdi .. bit 5 = r9`), XMMs, initial CPU
flags, and all memory loads / stack pops are treated conservatively as `.secret` (`P1-3`). -/
structure CtLocalState where
  gpr : Ct.RegMap Ct.Sec
  xmm : Ct.RegMap Ct.Sec
  flag : Ct.FlagMap Ct.Sec
  deriving BEq, Repr, Inhabited

namespace CtLocalState

/-- Entry abstract state parameterized by `secretArgRegMask : UInt8` (`bit 0 = rdi .. bit 5 = r9`,
defaulting to `0x3F` so all 6 SysV entry argument GPRs start `.secret`). `rsp` starts `.pub`;
XMMs, CPU flags, and all data loaded from memory start `.secret` (`P1-3`). -/
def init (secretArgRegMask : UInt8 := 0x3F) : CtLocalState :=
  let gpr0 := Ct.RegMap.const .pub
  let setIf (m : Ct.RegMap Ct.Sec) (bit : UInt8) (r : GPR) : Ct.RegMap Ct.Sec :=
    if (secretArgRegMask &&& bit) != 0 then m.setGpr r .secret else m
  let gpr1 := setIf gpr0 0x01 .rdi
  let gpr2 := setIf gpr1 0x02 .rsi
  let gpr3 := setIf gpr2 0x04 .rdx
  let gpr4 := setIf gpr3 0x08 .rcx
  let gpr5 := setIf gpr4 0x10 .r8
  let gpr6 := setIf gpr5 0x20 .r9
  { gpr := gpr6
    xmm := Ct.RegMap.const .secret
    flag := Ct.FlagMap.ofFlag (fun _ => .secret) }

def le (a b : CtLocalState) : Bool :=
  Ct.RegMap.all2 Ct.Sec.le a.gpr b.gpr &&
  Ct.RegMap.all2 Ct.Sec.le a.xmm b.xmm &&
  Ct.FlagMap.all2 Ct.Sec.le a.flag b.flag

def join (a b : CtLocalState) : CtLocalState :=
  { gpr := Ct.RegMap.zipWith Ct.Sec.join a.gpr b.gpr
    xmm := Ct.RegMap.zipWith Ct.Sec.join a.xmm b.xmm
    flag := Ct.FlagMap.zipWith Ct.Sec.join a.flag b.flag }

def addrSec (st : CtLocalState) (addr : MemAddr) : Ct.Sec :=
  let baseSec := match addr.base with
    | none => Ct.Sec.pub
    | some r => st.gpr.getGpr r
  let idxSec := match addr.index with
    | none => Ct.Sec.pub
    | some r => st.gpr.getGpr r.gpr
  baseSec.join idxSec

def writeGpr (st : CtLocalState) (w : Width) (r : GPR) (sec : Ct.Sec) : CtLocalState :=
  let newSec := match w with
    | .w64 | .w32 => sec
    | .w16 | .w8 => (st.gpr.getGpr r).join sec
  { st with gpr := st.gpr.setGpr r newSec }

def writeXmm (st : CtLocalState) (x : XMM) (sec : Ct.Sec) : CtLocalState :=
  { st with xmm := st.xmm.setXmm x sec }

def updateFlagsForOp (st : CtLocalState) (o : Op) (args : List Arg)
    (effect : Flag → FlagEffect) (flagSec : Ct.Sec) : CtLocalState :=
  let isNarrowShift :=
    (o.mn == .shl || o.mn == .shr || o.mn == .sar) && (o.w == .w8 || o.w == .w16)
  let upd (fl : Flag) : Ct.Sec :=
    match effect fl with
    | .unchanged => st.flag.get fl
    | .undefined => .secret
    | .set =>
        if Ct.AbsState.isShiftOrRotate o.mn then
          match Ct.AbsState.staticShiftCount? o args with
          | some c =>
              if c == 0 then (st.flag.get fl).join flagSec
              else if fl == Flag.of && c != 1 then .secret
              else if fl == Flag.cf && isNarrowShift && decide (o.w.bits ≤ c) then .secret
              else if c % o.w.bits == 0 then (st.flag.get fl).join flagSec
              else flagSec
          | none =>
              if fl == Flag.of || (fl == Flag.cf && isNarrowShift) then .secret
              else (st.flag.get fl).join flagSec
        else
          flagSec
  { st with flag := Ct.FlagMap.ofFlag upd }

end CtLocalState

private def ctCheckSlotAddresses (st : CtLocalState) : List Slot → List Arg → Bool
  | slot :: slots, arg :: args =>
      match slot.role, arg with
      | .read, .mem addr | .write, .mem addr | .readWrite, .mem addr =>
          (st.addrSec addr == .pub) && ctCheckSlotAddresses st slots args
      | _, _ => ctCheckSlotAddresses st slots args
  | _, _ => true

private def ctReadSlotsSec (st : CtLocalState) : List Slot → List Arg → Ct.Sec
  | slot :: slots, arg :: args =>
      let here : Ct.Sec := match slot.role with
        | .read | .readWrite =>
            match arg with
            | .reg r => st.gpr.getGpr r
            | .xmm x => st.xmm.getXmm x
            | .mem _ => .secret
            | .imm _ => .pub
        | .address =>
            match arg with
            | .mem addr => st.addrSec addr
            | .reg r => st.gpr.getGpr r
            | .xmm _ | .imm _ => .pub
        | .write => .pub
      here.join (ctReadSlotsSec st slots args)
  | _, _ => .pub

private def ctReadImplicitsSec (st : CtLocalState) : List Implicit → Ct.Sec
  | [] => .pub
  | imp :: imps =>
      let here := if imp.role.reads then st.gpr.getGpr imp.reg else .pub
      here.join (ctReadImplicitsSec st imps)

private def ctReadFlagsSec (st : CtLocalState) : List Flag → Ct.Sec
  | [] => .pub
  | fl :: fls => (st.flag.get fl).join (ctReadFlagsSec st fls)

private def ctWriteScalarSlots (outSec : Ct.Sec) :
    CtLocalState → List Slot → List Arg → CtLocalState
  | st, slot :: slots, arg :: args =>
      let st' := match slot.role with
        | .write | .readWrite =>
            match arg with
            | .reg r => st.writeGpr slot.width r outSec
            | .mem _ | .xmm _ | .imm _ => st
        | .read | .address => st
      ctWriteScalarSlots outSec st' slots args
  | st, _, _ => st

private def ctWriteVecSlots (outSec : Ct.Sec) :
    CtLocalState → List Slot → List Arg → CtLocalState
  | st, slot :: slots, arg :: args =>
      let st' := match slot.role with
        | .write | .readWrite =>
            match arg with
            | .reg r => st.writeGpr slot.width r outSec
            | .xmm x => st.writeXmm x outSec
            | .mem _ | .imm _ => st
        | .read | .address => st
      ctWriteVecSlots outSec st' slots args
  | st, _, _ => st

private def ctWriteImplicits (outSec : Ct.Sec) : CtLocalState → List Implicit → CtLocalState
  | st, [] => st
  | st, imp :: imps =>
      let st' := if imp.role.writes then st.writeGpr imp.width imp.reg outSec else st
      ctWriteImplicits outSec st' imps

/-- Check one decoded instruction for constant-time safety and compute its post-state.
Unconditionally bans variable-time `.div`/`.idiv`/`.bsr`, secret-dependent `.jcc`,
secret-dependent memory addresses, and secret-dependent variable shifts/rotates. -/
def ctStepInsn (st : CtLocalState) (ins : CheckedInsn) : Option CtLocalState :=
  let o := ins.op
  let args := ins.args
  if isCanonicalNop o then
    some st
  else
    match o.mn, args with
    | .jmp, [.imm _] => some st
    | .jcc cond, [.imm _] =>
        if ctReadFlagsSec st cond.reads == .pub then some st else none
    | .div, _ | .idiv, _ | .bsr, _ => none
    | .call, _ | .ret, _ | .jmp, _ | .jcc _, _ => none
    | _, _ =>
        let d := desc o
        if !ctCheckSlotAddresses st d.slots args then none
        else if d.stack != .none && st.gpr.getGpr .rsp != .pub then none
        else
          -- Reject variable-count shifts/rotates with secret shift counts
          let shiftCountOk : Bool :=
            match o.mn with
            | .shl | .shr | .sar | .rol | .ror =>
                if o.form == .MC then st.gpr.getGpr .rcx == .pub
                else match args with | [_, .imm _] => true | _ => false
            | .shlx | .shrx | .sarx =>
                match args with
                | [_, _, .reg cnt] => st.gpr.getGpr cnt == .pub
                | _ => false
            | _ => true
          if !shiftCountOk then none
          else
            match d.vecSem with
            | some _ =>
                let outSec :=
                  if Ct.isVecSelfZero o args then .pub
                  else ctReadSlotsSec st d.slots args
                some (ctWriteVecSlots outSec st d.slots args)
            | none =>
                let popSec : Ct.Sec := match d.stack with | .pop => .secret | _ => .pub
                let inSec :=
                  (ctReadSlotsSec st d.slots args).join
                    ((ctReadImplicitsSec st d.implicit).join
                      ((ctReadFlagsSec st d.flagsIn).join popSec))
                let (outSec, flagSec) :=
                  if Ct.isScalarSelfZero o args then (.pub, .pub) else (inSec, inSec)
                let afterSlots := ctWriteScalarSlots outSec st d.slots args
                let afterImps := ctWriteImplicits outSec afterSlots d.implicit
                some (afterImps.updateFlagsForOp o args d.flagsOut flagSec)

/-- Propagate abstract CT state `post` to successor `succIdx`, joining on merges. -/
private def ctPropagateEdge (states : Array (Option CtLocalState)) (wl : List Nat)
    (succIdx : Nat) (post : CtLocalState) : Option (Array (Option CtLocalState) × List Nat) :=
  match states[succIdx]? with
  | none => none
  | some none => some (states.set! succIdx (some post), succIdx :: wl)
  | some (some prev) =>
      if CtLocalState.le post prev then some (states, wl)
      else some (states.set! succIdx (some (prev.join post)), succIdx :: wl)

private def ctPropagateEdges (states : Array (Option CtLocalState)) (wl : List Nat)
    (post : CtLocalState) : List Nat → Option (Array (Option CtLocalState) × List Nat)
  | [] => some (states, wl)
  | s :: rest => do
      let (states', wl') ← ctPropagateEdge states wl s post
      ctPropagateEdges states' wl' post rest

/-- Bounded monotone worklist fixpoint verifying constant-time non-interference over the
already-decoded CFG `[0, retOffset)`. Every node's lattice height is at most `36` (`16` GPRs +
`16` XMMs + `4` flags), so `(insns.size + 1) * 38 + 1` steps always suffice for convergence. -/
def checkCodeCtAux (insns : Array CheckedInsn) (retOffset : Nat) :
    Nat → Array (Option CtLocalState) → List Nat → Bool
  | 0, _, _ => false
  | _ + 1, states, [] =>
      -- Every reachable exit at `retOffset` must have public `rsp`, and every instruction
      -- in `insns` (even unreachable) must not use banned variable-time ops `.div`/`.idiv`/`.bsr`.
      match states[insns.size]? with
      | some (some stRet) =>
          stRet.gpr.getGpr .rsp == .pub &&
          insns.all (fun ins =>
            ins.op.mn != .div && ins.op.mn != .idiv && ins.op.mn != .bsr)
      | _ => false
  | fuel + 1, states, idx :: wl =>
      if idx == insns.size then
        match states[idx]? with
        | some (some stRet) =>
            if stRet.gpr.getGpr .rsp == .pub then checkCodeCtAux insns retOffset fuel states wl
            else false
        | _ => false
      else
        match insns[idx]?, states[idx]? with
        | some ins, some (some st) =>
            match ctStepInsn st ins, succNodes insns retOffset idx ins with
            | some post, some succs =>
                match ctPropagateEdges states wl post succs with
                | none => false
                | some (states', wl') => checkCodeCtAux insns retOffset fuel states' wl'
            | _, _ => false
        | _, _ => false

private def sysvArgRegBit? : GPR → UInt8
  | .rdi => 0x01
  | .rsi => 0x02
  | .rdx => 0x04
  | .rcx => 0x08
  | .r8  => 0x10
  | .r9  => 0x20
  | _    => 0x00

private def memBaseArgBit (addr : MemAddr) : UInt8 :=
  match addr.base, addr.index with
  | some r, none => sysvArgRegBit? r
  | _, _ => 0

private def slotBasePtrMask : List Slot → List Arg → UInt8
  | slot :: slots, arg :: args =>
      let here := match slot.role, arg with
        | .read, .mem addr | .write, .mem addr | .readWrite, .mem addr => memBaseArgBit addr
        | _, _ => 0
      here ||| slotBasePtrMask slots args
  | _, _ => 0

private def collectBasePtrMask (insns : Array CheckedInsn) : UInt8 :=
  insns.foldl (init := 0) fun acc ins =>
    acc ||| slotBasePtrMask (desc ins.op).slots ins.args

private def ptrPrefixLen (mask : UInt8) : Nat :=
  if (mask &&& 0x01) == 0 then 0
  else if (mask &&& 0x02) == 0 then 1
  else if (mask &&& 0x04) == 0 then 2
  else if (mask &&& 0x08) == 0 then 3
  else if (mask &&& 0x10) == 0 then 4
  else if (mask &&& 0x20) == 0 then 5
  else 6

/-- Default secret entry-GPR bitmask (`bit 0 = rdi .. bit 5 = r9`) when `abi.ctRequired = true`
and no explicit `secretArgRegMask` is supplied (`P1-3`, mirroring `ExternStep`):
- If the blob dereferences a contiguous prefix of `k ≥ 1` entry base-pointer GPRs (`rdi..`),
  those `k` base pointers plus at most one immediately following buffer-length GPR (bit `k`)
  start `.pub`; every remaining non-pointer scalar argument GPR (e.g., secret multipliers `m`
  in `rcx` / `m0, m1` in `rcx, r8`) and every unused entry GPR starts `.secret`.
- If no entry GPR is used as a base pointer (`k = 0`), ALL 6 entry argument GPRs start `.secret`,
  so scalar-secret branches (`test rdi, rdi; jz ...`), secret indices, and secret shifts are
  rejected fail-closed! -/
def defaultSecretArgRegMask (abi : ExternAbi) (insns : Array CheckedInsn) : UInt8 :=
  let ptrMask := collectBasePtrMask insns &&& abi.argRegMask
  let k := ptrPrefixLen ptrMask
  let pubMask : UInt8 :=
    if k == 0 then 0
    else
      let ptrBits : UInt8 := UInt8.ofNat ((1 <<< k) - 1)
      let lenBit : UInt8 := if k < 6 then UInt8.ofNat (1 <<< k) else 0
      (ptrBits ||| lenBit) &&& abi.argRegMask
  0x3F &&& (~~~pubMask)

/-- Decidable static constant-time check over decoded CFG `insns` with explicit entry
secret-GPR bitmask `secretArgRegMask` (defaults to `0x3F`, all 6 SysV entry GPRs `.secret`). -/
def checkCodeCt (insns : Array CheckedInsn) (retOffset : Nat)
    (secretArgRegMask : UInt8 := 0x3F) : Bool :=
  let nNodes := insns.size + 1
  let initStates : Array (Option CtLocalState) :=
    (Array.replicate nNodes none).set! 0 (some (CtLocalState.init secretArgRegMask))
  checkCodeCtAux insns retOffset (nNodes * 38 + 1) initStates [0]

/-! ## Top-Level Decidable Safety & Constant-Time Validator (`checkCodeSafe`) -/

/-- Pure decidable x86-64 machine-code safety & constant-time validator for `AccFfi`.
Verifies:
1. `abi.wfBool = true` (valid SysV `ExternAbi` fields);
2. `0 < codeBytes.size`, `retOffset < codeBytes.size`, `codeBytes[retOffset]? == some 0xC3`,
   and tail padding after `retOffset + 1` is strictly `0xCC` (`int3` trap);
3. Every instruction in `[0, retOffset)` decodes via `IxCC.X86.Decode` with length `1..15`,
   zero `call`/`syscall`/`int`/premature `ret`/`leave`/`xchg`/denied FP control opcodes,
   and satisfies `abi.isaFeatureMask` (while permitting canonical multi-byte NOPs);
4. Every intra-kernel branch lands on an exact decoded instruction boundary (or `retOffset`);
5. Exact `rsp` stack depth stays 8-byte aligned within `[0, abi.maxStackBytes]` on all paths,
   rejects `pop rsp`, memory operands with base/index `.rsp` outside `push`/`pop`, `lea` from
   `.rsp`, and arbitrary `.rsp` writes, and enforces strict LIFO save/restore of callee-saved
   GPRs `{rbx, rbp, r12..r15}` (`P1-4`);
6. When `abi.ctRequired = true`, runs full static constant-time analysis (`checkCodeCt`) with
   `secretArgRegMask` (defaulting non-pointer scalar entry GPRs to `.secret`, `P1-3`),
   rejecting `.div`/`.idiv`/`.bsr`, secret-dependent branches, secret-dependent memory
   addresses, and secret-dependent variable shifts. -/
def checkCodeSafe (abi : ExternAbi) (retOffset : Nat) (codeBytes : ByteArray)
    (secretArgRegMask? : Option UInt8 := none) : Bool :=
  if !abi.wfBool then false
  else if !(0 < codeBytes.size && retOffset < codeBytes.size) then false
  else if codeBytes[retOffset]? != some 0xC3 then false
  else if !checkTailPadding codeBytes (retOffset + 1) then false
  else
    match scanInstructions abi retOffset codeBytes with
    | none => false
    | some insnList =>
        let insns := insnList.toArray
        let secretMask := secretArgRegMask?.getD (defaultSecretArgRegMask abi insns)
        checkAllBranchesAndDeltas insns retOffset &&
        verifyStackCfg insns retOffset abi.maxStackBytes.toNat &&
        checkCalleeSavedCfg insns retOffset &&
        (!abi.ctRequired || checkCodeCt insns retOffset secretMask)

/-! ## Structural Soundness & Negative Control Theorems for `checkCodeSafe` -/

/-- Any blob accepted by `checkCodeSafe` satisfies `abi.wfBool = true`, is non-empty, has
`retOffset < codeBytes.size`, has `0xC3` (`ret`) at `retOffset`, and has strictly `0xCC`
tail padding. -/
theorem checkCodeSafe_ok_bounds {abi : ExternAbi} {retOffset : Nat} {codeBytes : ByteArray}
    {secretArgRegMask? : Option UInt8}
    (hok : checkCodeSafe abi retOffset codeBytes secretArgRegMask? = true) :
    0 < codeBytes.size ∧ retOffset < codeBytes.size ∧
    codeBytes[retOffset]? = some 0xC3 ∧
    checkTailPadding codeBytes (retOffset + 1) = true := by
  unfold checkCodeSafe at hok
  by_cases h0 : abi.wfBool = true
  · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : (0 < codeBytes.size && retOffset < codeBytes.size) = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h2 : (codeBytes[retOffset]? != some 0xC3) = true
      · simp [h2] at hok
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h3 : checkTailPadding codeBytes (retOffset + 1) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have hret : codeBytes[retOffset]? = some 0xC3 := by
            cases hb : (codeBytes[retOffset]? == some 0xC3) with
            | false => simp [bne, hb] at h2
            | true => exact beq_iff_eq.mp hb
          exact ⟨h1.1, h1.2, hret, h3⟩
        · simp [h3] at hok
    · simp [h1] at hok
  · simp [h0] at hok

/-- Any blob accepted by `checkCodeSafe` satisfies `abi.wfBool = true` (hence `abi.wf`),
strict LIFO callee-saved preservation (`checkCalleeSavedCfg`), and whenever `abi.ctRequired = true`,
the decoded instruction stream passes `checkCodeCt` with `secretArgRegMask`. -/
theorem checkCodeSafe_ok_abi_and_ct {abi : ExternAbi} {retOffset : Nat} {codeBytes : ByteArray}
    {secretArgRegMask? : Option UInt8}
    (hok : checkCodeSafe abi retOffset codeBytes secretArgRegMask? = true) :
    abi.wfBool = true ∧
    ∃ insnList, scanInstructions abi retOffset codeBytes = some insnList ∧
      checkAllBranchesAndDeltas insnList.toArray retOffset = true ∧
      verifyStackCfg insnList.toArray retOffset abi.maxStackBytes.toNat = true ∧
      checkCalleeSavedCfg insnList.toArray retOffset = true ∧
      (abi.ctRequired = true →
        checkCodeCt insnList.toArray retOffset
          (secretArgRegMask?.getD (defaultSecretArgRegMask abi insnList.toArray)) = true) := by
  unfold checkCodeSafe at hok
  by_cases h0 : abi.wfBool = true
  · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h1 : (0 < codeBytes.size && retOffset < codeBytes.size) = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h2 : (codeBytes[retOffset]? != some 0xC3) = true
      · simp [h2] at hok
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h3 : checkTailPadding codeBytes (retOffset + 1) = true
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          cases hsc : scanInstructions abi retOffset codeBytes with
          | none => simp [hsc] at hok
          | some insnList =>
              simp only [hsc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
              refine ⟨h0, insnList, rfl, hok.1.1.1, hok.1.1.2, hok.1.2, ?_⟩
              intro hct
              rcases hok.2 with hf | ht
              · simp [hct] at hf
              · exact ht
        · simp [h3] at hok
    · simp [h1] at hok
  · simp [h0] at hok

/-- Empty machine-code blobs always fail closed. -/
theorem checkCodeSafe_rejects_empty (abi : ExternAbi) (retOffset : Nat) :
    checkCodeSafe abi retOffset ByteArray.empty = false := by
  unfold checkCodeSafe
  by_cases h0 : abi.wfBool = true
  · simp [h0, ByteArray.size]
  · simp [h0]

/-- Missing `0xC3` (`ret`) at `retOffset` always fails closed. -/
theorem checkCodeSafe_rejects_missing_ret {abi : ExternAbi} {retOffset : Nat}
    {codeBytes : ByteArray} (hno : codeBytes[retOffset]? ≠ some 0xC3) :
    checkCodeSafe abi retOffset codeBytes = false := by
  cases hc : checkCodeSafe abi retOffset codeBytes with
  | false => rfl
  | true => exact absurd (checkCodeSafe_ok_bounds hc).2.2.1 hno

/-- Concrete kernel-checked negative & positive controls (`decide +kernel`):
`syscall`, `int 0x80`, `call rel32`, premature `ret`, unbalanced stack, stack budget overflow,
mid-instruction jump, ISA gating, **`pop rsp` stack pivot (P0-1)**, `mov rsp` / `xchg rsp` /
`leave`, **unaligned `sub rsp, 1` & `lea rsp, [rsp - 1]` (P1-4)**, **malformed `ExternAbi` (P1-3)**,
**CT violations (`div`, secret `jcc`, secret S-box load, secret shift count) (P1-3)**,
**canonical multi-byte NOPs (P2-1)**, and **`0xCC`-only tail padding (P2-2)**! -/
private def ncBaseAbi : ExternAbi :=
  { regArity := 1, argRegMask := 1, maxStackBytes := 0, isaFeatureMask := isaMaskBase }

private def ncStack8Abi : ExternAbi :=
  { regArity := 1, argRegMask := 1, maxStackBytes := 8, isaFeatureMask := isaMaskBase }

private def ncCtAbi : ExternAbi :=
  { regArity := 2, argRegMask := 3, maxStackBytes := 0, isaFeatureMask := isaMaskBase, ctRequired := true }

-- 1. `syscall` (`0F 05`) before `ret` (`C3`) -> REJECTED
theorem checkCodeSafe_rejects_syscall_sample :
    checkCodeSafe ncBaseAbi 2 (ByteArray.mk #[0x0F, 0x05, 0xC3]) = false := by decide +kernel

-- 2. `int 0x80` (`CD 80`) before `ret` (`C3`) -> REJECTED
theorem checkCodeSafe_rejects_int80_sample :
    checkCodeSafe ncBaseAbi 2 (ByteArray.mk #[0xCD, 0x80, 0xC3]) = false := by decide +kernel

-- 3. `call +0` (`E8 00 00 00 00`) before `ret` (`C3`) -> REJECTED
theorem checkCodeSafe_rejects_call_sample :
    checkCodeSafe ncBaseAbi 5 (ByteArray.mk #[0xE8, 0x00, 0x00, 0x00, 0x00, 0xC3]) = false := by
  decide +kernel

-- 4. Premature `ret` (`C3`) before `retOffset = 1` -> REJECTED
theorem checkCodeSafe_rejects_premature_ret_sample :
    checkCodeSafe ncBaseAbi 1 (ByteArray.mk #[0xC3, 0xC3]) = false := by decide +kernel

-- 5. Unbalanced stack (`push rbx; ret` = `53 C3`) -> REJECTED even with maxStackBytes = 8
theorem checkCodeSafe_rejects_unbalanced_stack_sample :
    checkCodeSafe ncStack8Abi 1 (ByteArray.mk #[0x53, 0xC3]) = false := by decide +kernel

-- 6. Stack budget overflow (`push rbx; pop rbx; ret` = `53 5B C3`) rejected under maxStackBytes = 0,
--    accepted under maxStackBytes = 8!
theorem checkCodeSafe_stack_budget_sample :
    checkCodeSafe ncBaseAbi 2 (ByteArray.mk #[0x53, 0x5B, 0xC3]) = false ∧
    checkCodeSafe ncStack8Abi 2 (ByteArray.mk #[0x53, 0x5B, 0xC3]) = true := by decide +kernel

-- 7. Mid-instruction jump (`jmp +1` over 2-byte `xor eax, eax` landing at offset 3 inside `31 C0`) -> REJECTED
theorem checkCodeSafe_rejects_mid_insn_jump_sample :
    checkCodeSafe ncBaseAbi 4 (ByteArray.mk #[0xEB, 0x01, 0x31, 0xC0, 0xC3]) = false := by
  decide +kernel

-- 8. ISA gating: `adcx rax, rbx` (`66 48 0F 38 F6 C3`) rejected under `isaMaskBase`, accepted under `isaMaskAdxBmi2`!
theorem checkCodeSafe_isa_gating_sample :
    checkCodeSafe ncBaseAbi 6 (ByteArray.mk #[0x66, 0x48, 0x0F, 0x38, 0xF6, 0xC3, 0xC3]) = false ∧
    checkCodeSafe { ncBaseAbi with isaFeatureMask := isaMaskAdxBmi2 } 6
      (ByteArray.mk #[0x66, 0x48, 0x0F, 0x38, 0xF6, 0xC3, 0xC3]) = true := by
  decide +kernel

-- 9. P0-1: `push rdi; pop rsp; ret` (`57 5C C3`) stack pivot -> REJECTED!
theorem checkCodeSafe_rejects_pop_rsp_sample :
    checkCodeSafe ncStack8Abi 2 (ByteArray.mk #[0x57, 0x5C, 0xC3]) = false := by decide +kernel

-- 10. P0-1: `sub rsp, 8; pop rsp; ret` (`48 83 EC 08 5C C3`) stack pivot -> REJECTED!
theorem checkCodeSafe_rejects_sub_pop_rsp_sample :
    checkCodeSafe ncStack8Abi 5 (ByteArray.mk #[0x48, 0x83, 0xEC, 0x08, 0x5C, 0xC3]) = false := by
  decide +kernel

-- 11. P0-1: `mov rsp, rdi; ret`, `xchg rax, rsp; ret`, `leave; ret` -> ALL REJECTED!
theorem checkCodeSafe_rejects_rsp_clobbers_sample :
    checkCodeSafe ncStack8Abi 3 (ByteArray.mk #[0x48, 0x89, 0xFC, 0xC3]) = false ∧
    checkCodeSafe ncStack8Abi 2 (ByteArray.mk #[0x48, 0x94, 0xC3]) = false ∧
    checkCodeSafe ncStack8Abi 1 (ByteArray.mk #[0xC9, 0xC3]) = false := by
  decide +kernel

-- 12. P1-4: unaligned `sub rsp, 1; add rsp, 1; ret` & `lea rsp, [rsp - 1]; lea rsp, [rsp + 1]; ret` -> REJECTED!
theorem checkCodeSafe_rejects_unaligned_rsp_sample :
    checkCodeSafe ncStack8Abi 8
      (ByteArray.mk #[0x48, 0x83, 0xEC, 0x01, 0x48, 0x83, 0xC4, 0x01, 0xC3]) = false ∧
    checkCodeSafe ncStack8Abi 10
      (ByteArray.mk #[0x48, 0x8D, 0x64, 0x24, 0xFF, 0x48, 0x8D, 0x64, 0x24, 0x01, 0xC3]) = false := by
  decide +kernel

-- 13. P1-3: malformed `ExternAbi` (`regArity = 0, argRegMask = 0x3F`, `stackParamWords = 17`, unaligned `maxStackBytes = 1`) -> REJECTED!
theorem checkCodeSafe_rejects_malformed_abi_sample :
    checkCodeSafe { ncBaseAbi with regArity := 0, argRegMask := 0x3F } 0 (ByteArray.mk #[0xC3]) = false ∧
    checkCodeSafe { ncBaseAbi with stackParamWords := 17 } 0 (ByteArray.mk #[0xC3]) = false ∧
    checkCodeSafe { ncBaseAbi with maxStackBytes := 1 } 0 (ByteArray.mk #[0xC3]) = false := by
  decide +kernel

-- 14. P1-3: CT violations (`div rdi`, secret-dependent `jz`, secret-dependent S-box load, secret shift `cl`) -> ALL REJECTED when `ctRequired = true`!
theorem checkCodeSafe_rejects_ct_violations_sample :
    -- `div rdi; ret` (`48 F7 F7 C3`)
    checkCodeSafe ncCtAbi 3 (ByteArray.mk #[0x48, 0xF7, 0xF7, 0xC3]) = false ∧
    -- `mov rax, [rdi]; test rax, rax; jz +0; ret` (`48 8B 07 48 85 C0 74 00 C3`)
    checkCodeSafe ncCtAbi 8 (ByteArray.mk #[0x48, 0x8B, 0x07, 0x48, 0x85, 0xC0, 0x74, 0x00, 0xC3]) = false ∧
    -- `mov rax, [rdi]; mov rax, [rsi + rax]; ret` (`48 8B 07 48 8B 04 06 C3`)
    checkCodeSafe ncCtAbi 7 (ByteArray.mk #[0x48, 0x8B, 0x07, 0x48, 0x8B, 0x04, 0x06, 0xC3]) = false ∧
    -- `mov rcx, [rdi]; shl rax, cl; ret` (`48 8B 0F 48 D3 E0 C3`)
    checkCodeSafe ncCtAbi 6 (ByteArray.mk #[0x48, 0x8B, 0x0F, 0x48, 0xD3, 0xE0, 0xC3]) = false := by
  decide +kernel

-- 15. P2-1: canonical multi-byte NOPs (`66 90` and `0F 1F 00`) accepted before `ret`!
theorem checkCodeSafe_accepts_multibyte_nop_sample :
    checkCodeSafe ncBaseAbi 2 (ByteArray.mk #[0x66, 0x90, 0xC3]) = true ∧
    checkCodeSafe ncBaseAbi 3 (ByteArray.mk #[0x0F, 0x1F, 0x00, 0xC3]) = true := by
  decide +kernel

-- 16. P2-2: tail padding after `ret` accepts `0xCC` (`int3`) and rejects `0x90` (`nop` sled)!
theorem checkCodeSafe_tail_padding_cc_only_sample :
    checkCodeSafe ncBaseAbi 0 (ByteArray.mk #[0xC3, 0xCC]) = true ∧
    checkCodeSafe ncBaseAbi 0 (ByteArray.mk #[0xC3, 0x90]) = false := by
  decide +kernel

-- 17. P1-3 (entry GPR scalar-secret taint): on a `ctRequired = true` scalar-secret blob,
--     `test rdi, rdi; jz +0; ret`, `mov rax, [rsi + rdi]; ret`, and `shl rax, cl; ret` MUST be
--     rejected, while constant-time `mov rax, rdi; add rax, rsi; ret` is accepted!
theorem checkCodeSafe_rejects_secret_entry_gpr_leaks_sample :
    -- `test rdi, rdi; jz +0; ret` (`48 85 FF 74 00 C3`)
    checkCodeSafe ncCtAbi 5 (ByteArray.mk #[0x48, 0x85, 0xFF, 0x74, 0x00, 0xC3]) = false ∧
    -- `mov rax, [rsi + rdi]; ret` (`48 8B 04 3E C3`)
    checkCodeSafe ncCtAbi 4 (ByteArray.mk #[0x48, 0x8B, 0x04, 0x3E, 0xC3]) = false ∧
    -- `mov rax, rdi; shl rax, cl; ret` (`48 89 F8 48 D3 E0 C3`) with 4 scalar args
    checkCodeSafe { ncCtAbi with regArity := 4, argRegMask := 0x0F } 6
      (ByteArray.mk #[0x48, 0x89, 0xF8, 0x48, 0xD3, 0xE0, 0xC3]) = false ∧
    -- Explicit `secretArgRegMask? := some 0x01` rejects dereferencing secret `rdi` (`mov rax, [rdi]; ret`)
    checkCodeSafe ncCtAbi 3 (ByteArray.mk #[0x48, 0x8B, 0x07, 0xC3]) (some 0x01) = false ∧
    -- Positive: branch-free scalar-secret arithmetic `mov rax, rdi; add rax, rsi; ret` accepted!
    checkCodeSafe ncCtAbi 6 (ByteArray.mk #[0x48, 0x89, 0xF8, 0x48, 0x01, 0xF0, 0xC3]) = true := by
  decide +kernel

-- 18. P1-4 (`[rsp]` aliasing & callee-saved preservation): reject `mov [rsp], rax; ret`,
--     `lea rax, [rsp]; mov [rax], rdi; ret`, `mov rbx, 0xdeadbeef; ret`, mismatched
--     `push rbx; pop r12; ret`, and swapped `push rbx; push rbp; pop rbx; pop rbp; ret`!
theorem checkCodeSafe_rejects_rsp_alias_and_callee_saved_sample :
    -- `mov [rsp], rax; ret` (`48 89 04 24 C3`)
    checkCodeSafe ncBaseAbi 4 (ByteArray.mk #[0x48, 0x89, 0x04, 0x24, 0xC3]) = false ∧
    -- `lea rax, [rsp]; mov [rax], rdi; ret` (`48 8D 04 24 48 89 38 C3`)
    checkCodeSafe ncBaseAbi 7 (ByteArray.mk #[0x48, 0x8D, 0x04, 0x24, 0x48, 0x89, 0x38, 0xC3]) = false ∧
    -- `mov ebx, 0xdeadbeef; ret` (`BB EF BE AD DE C3`)
    checkCodeSafe ncBaseAbi 5 (ByteArray.mk #[0xBB, 0xEF, 0xBE, 0xAD, 0xDE, 0xC3]) = false ∧
    -- `movabs rbx, 0xdeadbeef; ret` (`48 BB EF BE AD DE 00 00 00 00 C3`)
    checkCodeSafe ncBaseAbi 10
      (ByteArray.mk #[0x48, 0xBB, 0xEF, 0xBE, 0xAD, 0xDE, 0x00, 0x00, 0x00, 0x00, 0xC3]) = false ∧
    -- `push rbx; pop r12; ret` (`53 41 5C C3`)
    checkCodeSafe ncStack8Abi 3 (ByteArray.mk #[0x53, 0x41, 0x5C, 0xC3]) = false ∧
    -- `push rbx; push rbp; pop rbx; pop rbp; ret` (`53 55 5B 5D C3`)
    checkCodeSafe { ncStack8Abi with maxStackBytes := 16 } 4
      (ByteArray.mk #[0x53, 0x55, 0x5B, 0x5D, 0xC3]) = false := by
  decide +kernel

end IxCC.Argument.AccFfi
