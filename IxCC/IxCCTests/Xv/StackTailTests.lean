import IxCC.Xv.Stacking.TailStack
import IxCC.Xv.Stacking.Proof.TailStack
import IxCC.X86.CheckK
import IxCC.X86.Encode
import IxCC.X86.ByteEval
import IxCCTests.GuardRunner

/-!
# Arbitrary-Arity (`> 7` Args) Stack Tail-Call Tests (`IxCCTests.Xv.StackTailTests`)

Compile-time `#guard` tests exercising `Stacking.emitStackTailTransfer` and
`Stacking.checkStackTailTransfer`:
1. 8-arg framed tail-recursive loop (`push/pop` callee-saved `rbx` + local slot).
2. 10-arg framed tail-recursive loop with a pure 3-cycle on incoming stack slots
   (`inArg 0 ← inArg 1 ← inArg 2 ← inArg 0`).
3. 12-arg full argument-rotation cycle `f(a0..a11) → g(a11, a0..a10)` verifying
   every single register arg `0..6` and stack arg `7..11` plus callee-saved restoration.
4. 12-arg tail-recursive self-loop executing `≥ 1000` decoded x86-64 `ByteEval`
   steps (both framed and frameless), verifying strict `O(1)` stack depth
   (`minRsp == rsp₀ - layout.size`), 16-byte stack alignment, callee-saved
   preservation, D20 direct-jump encoding, and exact result parity against pure
   Lean reference functions.
5. Mixed `.reg .rax` source + simultaneous stack-slot swap cycle.
6. Negative controls rejecting every class of malformed transfer plan.
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Xv.StackTailTests

open IxCC IxCC.Xv IxCC.Xv.Stacking IxCC.X86

/-! ## Execution harness (typed `X86.run` + decoded `ByteEval` with stack-depth tracking) -/

/-- Return sentinel address placed at `[rsp₀]`; when `ret` pops it into `rip`,
the `ByteEval` runner stops cleanly. -/
private def retSentinel : Word := 0xdeadbeef00000000

/-- Base text address for `ByteEval` execution. -/
private def textBase : Word := 0x100000

/-- Initial stack pointer `rsp₀` at function entry (satisfies `(rsp₀ + 8) % 16 == 0`). -/
private def initRsp0 : Word := 0x700008

/-- Callee-saved and context sentinel values checked on return. -/
private def initCalleeRegs : List (GPR × Word) :=
  [(.rbx, 0x1111222233334444),
   (.rbp, 0x2222333344445555),
   (.r12, 0x3333444455556666),
   (.r13, 0x4444555566667777),
   (.r14, 0x5555666677778888),
   (.r15, 0x6666777788889999)]

/-- Initialize `Core` at function entry (`rsp = initRsp0`, `[initRsp0] = retSentinel`,
register args `0..6` in `Lir.Conv.argRegs`, stack args `7..N-1` at `[initRsp0 + 8 + 8*k]`,
and callee-saved + `r15` set to sentinel values). -/
private def mkEntryCore (args : List Word) : Core :=
  let c0 := Core.empty initRsp0
  let c1 := initCalleeRegs.foldl (fun c (r, v) => c.setReg r v) c0
  let c2 := (Lir.Conv.argRegs.zip args).foldl (fun c (r, v) => c.setReg r v) c1
  let mem0 := c2.memory.write64 initRsp0 retSentinel
  let stackArgs := args.drop Xl.nArgRegs
  let mem1 := stackArgs.zipIdx.foldl (fun m (v, k) =>
    m.write64 (initRsp0 + UInt64.ofNat (8 + 8 * k)) v) mem0
  { c2 with memory := mem1 }

/-- Check all callee-saved registers and `r15` still hold their initial sentinels. -/
private def calleeSavedIntact (c : Core) : Bool :=
  initCalleeRegs.all fun (r, v) => c.readReg r == v

structure ByteRunResult where
  rax : Word
  finalRsp : Word
  minRsp : Word
  maxRsp : Word
  steps : Nat
  calleeOk : Bool
  deriving DecidableEq, Repr

/-- Step `ByteEval` until `rip == retSentinel`, recording total steps and exact
`[minRsp, maxRsp]` range to verify `O(1)` stack depth across all iterations. -/
private def runByteTracked (text : ByteArray) :
    Nat → Nat → Word → Word → ByteEval.State → Option ByteRunResult
  | 0, _, _, _, _ => none
  | fuel + 1, taken, lo, hi, st =>
      if st.rip == retSentinel then
        some {
          rax := st.core.readReg .rax
          finalRsp := st.core.readReg .rsp
          minRsp := lo
          maxRsp := hi
          steps := taken
          calleeOk := calleeSavedIntact st.core
        }
      else
        match ByteEval.step text textBase st with
        | .error _ => none
        | .ok st' =>
            let sp := st'.core.readReg .rsp
            let lo' := if sp < lo then sp else lo
            let hi' := if hi < sp then sp else hi
            runByteTracked text fuel (taken + 1) lo' hi' st'

/-- Encode a typed `X86.Program` via `checkK` + `Encode.encode`, execute it on BOTH
the typed machine (`X86.run`) and the decoded x86-64 byte machine (`ByteEval`), and
verify exact agreement, `O(1)` stack depth (`minRsp == initRsp0 - frameSize`),
16-byte stack alignment, and callee-saved preservation. -/
private def verifyProgram (prog : X86.Program) (frameSize : Nat) (args : List Word)
    (expectedRax : Word) (minSteps : Nat := 1) (fuel : Nat := 5000) : Bool :=
  match prog.checkK with
  | .error _ => false
  | .ok checked =>
      match Encode.encode checked with
      | .error _ => false
      | .ok enc =>
          let core0 := mkEntryCore args
          let m0 : X86.Machine :=
            { core := core0, pc := { block := prog.entry, offset := 0 }, returns := [], status := .running }
          let typedOk :=
            match X86.run Runtime.rejecting checked fuel m0 with
            | { core := cf, status := .halted res, returns := [], .. } =>
                res == expectedRax &&
                cf.readReg .rsp == initRsp0 &&
                calleeSavedIntact cf
            | _ => false
          let entryRip := textBase + UInt64.ofNat (enc.blockOffsets[prog.entry.toNat]?.getD 0)
          let byteOk :=
            match runByteTracked enc.text fuel 0 initRsp0 initRsp0 { core := core0, rip := entryRip } with
            | none => false
            | some r =>
                r.rax == expectedRax &&
                r.finalRsp == initRsp0 + 8 &&
                r.minRsp == initRsp0 - UInt64.ofNat frameSize &&
                r.maxRsp == initRsp0 + 8 &&
                r.calleeOk &&
                minSteps ≤ r.steps
          typedOk && byteOk

/-- Verify every instruction emitted by `emitStackTailTransfer p` is a linear `.op`,
and its terminator is a direct `.tailCall p.target` (D20: zero indirect jumps). -/
private def checkD20 (p : StackTailPlan) : Bool :=
  let (insns, term) := emitStackTailTransfer p
  (insns.all fun | .op _ _ => true | _ => false) &&
  (term == .tailCall p.target)

/-! ## 1. 8-argument framed tail-recursive loop (`push/pop` save of `rbx` + local slot) -/

private def facts8 : Facts :=
  { slots := 1, outArgs := 0, inArgsUsed := 1, inArgs := 1, calls := false, writes := [.rbx] }

private def layout8 : FrameLayout := FrameLayout.produce facts8

private def plan8 : StackTailPlan :=
  { layout := layout8
    callerInArgs := 1
    args := [.reg .rdi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9, .reg .r10, .reg .rsi, .slot 0]
    target := 0 }

private def _guard_1 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8 plan8 == true
private def _guard_2 (_ : Unit) : Bool :=
  checkD20 plan8 == true
private def _guard_3 (_ : Unit) : Bool :=
  (layout8.size + 8) % 16 == 0

/-- 8-arg loop:
`loop8(n, a1, a2, a3, a4, a5, a6, acc)`:
- if `n == 0`: return `acc`
- else: `acc' = acc + a1`, rotate `(a1..a6) → (a2, a3, a4, a5, a6, a1)`, `tail loop8(n - 1, ..., acc')`. -/
private def prog8 : X86.Program :=
  let (tailInsns, tailTerm) := emitStackTailTransfer plan8
  let b0 : X86.Block := {
    instructions := (prologue layout8).toArray
    terminator := .compare { width := .w64, left := .rdi, right := .imm 0 } .eq 1 2
  }
  let b1 : X86.Block := {
    instructions := ([Instr.load .w64 .rax (rspAt (inArgOff layout8 0))] ++ epilogue layout8).toArray
    terminator := .ret
  }
  let b2 : X86.Block := {
    instructions := ([
      Instr.load .w64 .rbx (rspAt (inArgOff layout8 0)),
      Instr.alu .add .w64 .rbx (.reg .rsi),
      Instr.store .w64 (rspAt (layout8.slotOff[0]?.getD 0)) .rbx,
      Instr.alu .sub .w64 .rdi (.imm 1)
    ] ++ tailInsns).toArray
    terminator := tailTerm
  }
  { blocks := #[b0, b1, b2], entry := 0 }

private def refLoop8 : Nat → Word → Word → Word → Word → Word → Word → Word → Word
  | 0, _, _, _, _, _, _, acc => acc
  | n + 1, a1, a2, a3, a4, a5, a6, acc => refLoop8 n a2 a3 a4 a5 a6 a1 (acc + a1)

private def _guard_4 (_ : Unit) : Bool :=
  verifyProgram prog8 layout8.size
    [25, 10, 20, 30, 40, 50, 60, 7]
    (refLoop8 25 10 20 30 40 50 60 7)

/-! ## 2. 10-argument framed tail-recursive loop with pure 3-cycle on incoming stack slots -/

private def facts10 : Facts :=
  { slots := 0, outArgs := 0, inArgsUsed := 3, inArgs := 3, calls := false, writes := [.rbx, .r12] }

private def layout10 : FrameLayout := FrameLayout.produce facts10

private def plan10 : StackTailPlan :=
  { layout := layout10
    callerInArgs := 3
    -- Stack slots undergo pure 3-cycle: inArg 0 ← inArg 1, inArg 1 ← inArg 2, inArg 2 ← inArg 0
    args := [.reg .rdi, .reg .rsi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9, .reg .r10,
             .inArg 1, .inArg 2, .inArg 0]
    target := 0 }

private def _guard_5 (_ : Unit) : Bool :=
  checkStackTailTransfer facts10 plan10 == true
private def _guard_6 (_ : Unit) : Bool :=
  checkD20 plan10 == true
private def _guard_7 (_ : Unit) : Bool :=
  (layout10.size + 8) % 16 == 0

/-- 10-arg loop:
`loop10(n, acc, a2..a6, s0, s1, s2)`:
- if `n == 0`: return `acc + s0 * 1000 + s1 * 100 + s2`
- else: `acc' = acc + s0`, cycle `(s0, s1, s2) → (s1, s2, s0)`, `tail loop10(n - 1, acc', a2..a6, s1, s2, s0)`. -/
private def prog10 : X86.Program :=
  let (tailInsns, tailTerm) := emitStackTailTransfer plan10
  let b0 : X86.Block := {
    instructions := (prologue layout10).toArray
    terminator := .compare { width := .w64, left := .rdi, right := .imm 0 } .eq 1 2
  }
  let b1 : X86.Block := {
    instructions := ([
      Instr.mov .w64 .rax (.reg .rsi),
      Instr.load .w64 .rbx (rspAt (inArgOff layout10 0)),
      Instr.alu .add .w64 .rax (.reg .rbx),
      Instr.load .w64 .r12 (rspAt (inArgOff layout10 1)),
      Instr.alu .add .w64 .r12 (.reg .r12),
      Instr.alu .add .w64 .rax (.reg .r12),
      Instr.load .w64 .rbx (rspAt (inArgOff layout10 2)),
      Instr.alu .add .w64 .rax (.reg .rbx)
    ] ++ epilogue layout10).toArray
    terminator := .ret
  }
  let b2 : X86.Block := {
    instructions := ([
      Instr.load .w64 .rbx (rspAt (inArgOff layout10 0)),
      Instr.alu .add .w64 .rsi (.reg .rbx),
      Instr.alu .sub .w64 .rdi (.imm 1)
    ] ++ tailInsns).toArray
    terminator := tailTerm
  }
  { blocks := #[b0, b1, b2], entry := 0 }

private def refLoop10 : Nat → Word → Word → Word → Word → Word
  | 0, acc, s0, s1, s2 => acc + s0 + (s1 + s1) + s2
  | n + 1, acc, s0, s1, s2 => refLoop10 n (acc + s0) s1 s2 s0

private def _guard_8 (_ : Unit) : Bool :=
  verifyProgram prog10 layout10.size
    [20, 0, 1, 2, 3, 4, 5, 11, 29, 47]
    (refLoop10 20 0 11 29 47)

/-! ## 3. 12-argument full rotation cycle `f(a0..a11) → g(a11, a0..a10)` -/

private def facts12Rot : Facts :=
  { slots := 0, outArgs := 0, inArgsUsed := 5, inArgs := 5, calls := false, writes := [.rbx, .rbp, .r12] }

private def layout12Rot : FrameLayout := FrameLayout.produce facts12Rot

/-- Full 12-element cycle spanning all 7 argument registers and all 5 incoming stack args:
`f(a0..a11) → g(a11, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)`. -/
private def plan12Rot : StackTailPlan :=
  { layout := layout12Rot
    callerInArgs := 5
    args := [.inArg 4, .reg .rdi, .reg .rsi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9,
             .reg .r10, .inArg 0, .inArg 1, .inArg 2, .inArg 3]
    target := 1 }

private def _guard_9 (_ : Unit) : Bool :=
  checkStackTailTransfer facts12Rot plan12Rot == true
private def _guard_10 (_ : Unit) : Bool :=
  checkD20 plan12Rot == true
private def _guard_11 (_ : Unit) : Bool :=
  (layout12Rot.size + 8) % 16 == 0

/-- `f` (block 0) saves `rbx, rbp, r12`, scrambles them, then tail-calls `g` (block 1)
with the full 12-arg rotation `f(a0..a11) → g(a11, a0..a10)`.
`g` (frameless) computes `∑_{i=0}^{11} (i + 1) * arg_i` via shifts/adds so any
misplaced argument produces a different result. -/
private def prog12Rot : X86.Program :=
  let (tailInsns, tailTerm) := emitStackTailTransfer plan12Rot
  let b0 : X86.Block := {
    instructions := (prologue layout12Rot ++ [
      Instr.mov .w64 .rbx (.imm 0xaaa),
      Instr.mov .w64 .rbp (.imm 0xbbb),
      Instr.mov .w64 .r12 (.imm 0xccc)
    ] ++ tailInsns).toArray
    terminator := tailTerm
  }
  -- Frameless callee g at rsp₀: arg_7..11 sit at [rsp + 8 + 8*k].
  -- Computes Horner hash: h := 0; for x in [a0..a11]: h := h * 3 + x
  let stepReg (r : GPR) : List Instr :=
    [Instr.mov .w64 .r11 (.reg .rax),
     Instr.alu .add .w64 .rax (.reg .rax),
     Instr.alu .add .w64 .rax (.reg .r11),
     Instr.alu .add .w64 .rax (.reg r)]
  let stepStack (k : Nat) : List Instr :=
    [Instr.mov .w64 .r11 (.reg .rax),
     Instr.alu .add .w64 .rax (.reg .rax),
     Instr.alu .add .w64 .rax (.reg .r11),
     Instr.load .w64 .r11 (rspAt (8 + 8 * k)),
     Instr.alu .add .w64 .rax (.reg .r11)]
  let b1 : X86.Block := {
    instructions := ([Instr.mov .w64 .rax (.imm 0)] ++
      stepReg .rdi ++ stepReg .rsi ++ stepReg .rdx ++ stepReg .rcx ++
      stepReg .r8 ++ stepReg .r9 ++ stepReg .r10 ++
      stepStack 0 ++ stepStack 1 ++ stepStack 2 ++ stepStack 3 ++ stepStack 4).toArray
    terminator := .ret
  }
  { blocks := #[b0, b1], entry := 0 }

private def horner3 (xs : List Word) : Word :=
  xs.foldl (fun h x => h + h + h + x) 0

private def args12Sample : List Word :=
  [101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112]

private def args12Rotated : List Word :=
  [112, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]

private def _guard_12 (_ : Unit) : Bool :=
  verifyProgram prog12Rot layout12Rot.size args12Sample (horner3 args12Rotated)

/-! ## 4. 12-argument self-loop executing `≥ 1000` `ByteEval` steps in `O(1)` stack -/

private def facts12Loop : Facts :=
  { slots := 0, outArgs := 0, inArgsUsed := 5, inArgs := 5, calls := false, writes := [.rbx] }

private def layout12Loop : FrameLayout := FrameLayout.produce facts12Loop

/-- 12-arg self-loop plan:
`rdi` holds iteration counter `n`, `rsi..r10` and `inArg 0..4` hold 11 payload words
that undergo a full 11-element mixed register↔stack rotation on every iteration! -/
private def plan12Loop : StackTailPlan :=
  { layout := layout12Loop
    callerInArgs := 5
    args := [.reg .rdi, .inArg 4, .reg .rsi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9,
             .reg .r10, .inArg 0, .inArg 1, .inArg 2, .inArg 3]
    target := 0 }

private def _guard_13 (_ : Unit) : Bool :=
  checkStackTailTransfer facts12Loop plan12Loop == true
private def _guard_14 (_ : Unit) : Bool :=
  checkD20 plan12Loop == true
private def _guard_15 (_ : Unit) : Bool :=
  (layout12Loop.size + 8) % 16 == 0

/-- Framed 12-arg self-loop:
on each iteration (`n > 0`), adds `inArg 4` into `rsi` (updating the payload before
rotation), decrements `n`, rotates all 11 payload args across registers and stack slots,
restores `rbx` + frame, and jumps directly back to block 0 (`O(1)` stack depth). -/
private def prog12Loop : X86.Program :=
  let (tailInsns, tailTerm) := emitStackTailTransfer plan12Loop
  let b0 : X86.Block := {
    instructions := (prologue layout12Loop).toArray
    terminator := .compare { width := .w64, left := .rdi, right := .imm 0 } .eq 1 2
  }
  let b1 : X86.Block := {
    instructions := ([
      Instr.mov .w64 .rax (.reg .rsi),
      Instr.alu .add .w64 .rax (.reg .rdx),
      Instr.alu .add .w64 .rax (.reg .rcx),
      Instr.alu .add .w64 .rax (.reg .r8),
      Instr.alu .add .w64 .rax (.reg .r9),
      Instr.alu .add .w64 .rax (.reg .r10),
      Instr.load .w64 .rbx (rspAt (inArgOff layout12Loop 0)),
      Instr.alu .add .w64 .rax (.reg .rbx),
      Instr.load .w64 .rbx (rspAt (inArgOff layout12Loop 4)),
      Instr.alu .add .w64 .rax (.reg .rbx)
    ] ++ epilogue layout12Loop).toArray
    terminator := .ret
  }
  let b2 : X86.Block := {
    instructions := ([
      Instr.load .w64 .rbx (rspAt (inArgOff layout12Loop 4)),
      Instr.alu .add .w64 .rsi (.reg .rbx),
      Instr.alu .sub .w64 .rdi (.imm 1)
    ] ++ tailInsns).toArray
    terminator := tailTerm
  }
  { blocks := #[b0, b1, b2], entry := 0 }

private def refLoop12 : Nat → List Word → Word
  | 0, [a1, a2, a3, a4, a5, a6, s0, _, _, _, s4] =>
      a1 + a2 + a3 + a4 + a5 + a6 + s0 + s4
  | n + 1, [a1, a2, a3, a4, a5, a6, s0, s1, s2, s3, s4] =>
      refLoop12 n [s4, a1 + s4, a2, a3, a4, a5, a6, s0, s1, s2, s3]
  | _, _ => 0

private def payload12 : List Word := [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144]

-- 45 iterations × ~27 instructions/iter = > 1200 decoded ByteEval steps in strict O(1) stack!
private def _guard_16 (_ : Unit) : Bool :=
  verifyProgram prog12Loop layout12Loop.size
    (45 :: payload12)
    (refLoop12 45 payload12)
    (minSteps := 1000)
    (fuel := 3000)

/-- Frameless (`layout.size = 0`) 12-arg self-loop executing `≥ 1000` `ByteEval` steps
with zero frame allocation (`minRsp == initRsp0`). -/
private def facts12Frameless : Facts :=
  { slots := 0, outArgs := 0, inArgsUsed := 5, inArgs := 5, calls := false, writes := [] }

private def layout12Frameless : FrameLayout := FrameLayout.produce facts12Frameless

private def plan12Frameless : StackTailPlan :=
  { layout := layout12Frameless
    callerInArgs := 5
    args := [.reg .rdi, .inArg 4, .reg .rsi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9,
             .reg .r10, .inArg 0, .inArg 1, .inArg 2, .inArg 3]
    target := 0 }

private def _guard_17 (_ : Unit) : Bool :=
  layout12Frameless.size == 0
private def _guard_18 (_ : Unit) : Bool :=
  checkStackTailTransfer facts12Frameless plan12Frameless == true
private def _guard_19 (_ : Unit) : Bool :=
  checkD20 plan12Frameless == true

private def prog12Frameless : X86.Program :=
  let (tailInsns, tailTerm) := emitStackTailTransfer plan12Frameless
  let b0 : X86.Block := {
    instructions := #[]
    terminator := .compare { width := .w64, left := .rdi, right := .imm 0 } .eq 1 2
  }
  let b1 : X86.Block := {
    instructions := #[
      Instr.mov .w64 .rax (.reg .rsi),
      Instr.alu .add .w64 .rax (.reg .rdx),
      Instr.alu .add .w64 .rax (.reg .rcx),
      Instr.alu .add .w64 .rax (.reg .r8),
      Instr.alu .add .w64 .rax (.reg .r9),
      Instr.alu .add .w64 .rax (.reg .r10),
      Instr.load .w64 .r11 (rspAt (inArgOff layout12Frameless 0)),
      Instr.alu .add .w64 .rax (.reg .r11),
      Instr.load .w64 .r11 (rspAt (inArgOff layout12Frameless 4)),
      Instr.alu .add .w64 .rax (.reg .r11)
    ]
    terminator := .ret
  }
  let b2 : X86.Block := {
    instructions := ([
      Instr.load .w64 .r11 (rspAt (inArgOff layout12Frameless 4)),
      Instr.alu .add .w64 .rsi (.reg .r11),
      Instr.alu .sub .w64 .rdi (.imm 1)
    ] ++ tailInsns).toArray
    terminator := tailTerm
  }
  { blocks := #[b0, b1, b2], entry := 0 }

private def _guard_20 (_ : Unit) : Bool :=
  verifyProgram prog12Frameless 0
    (50 :: payload12)
    (refLoop12 50 payload12)
    (minSteps := 1000)
    (fuel := 3000)

/-! ## 5. `.reg .rax` source combined with a simultaneous stack-slot swap cycle -/

private def facts10Rax : Facts :=
  { slots := 0, outArgs := 0, inArgsUsed := 3, inArgs := 3, calls := false, writes := [.rbx] }

private def layout10Rax : FrameLayout := FrameLayout.produce facts10Rax

/-- `inArg 0 ↔ inArg 1` swap cycle while `inArg 2 ← .reg .rax` (proving `tailCycleScratch`
is never clobbered before all reads of `.reg .rax` have drained). -/
private def plan10Rax : StackTailPlan :=
  { layout := layout10Rax
    callerInArgs := 3
    args := [.reg .rdi, .reg .rsi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9, .reg .r10,
             .inArg 1, .inArg 0, .reg .rax]
    target := 1 }

private def _guard_21 (_ : Unit) : Bool :=
  checkStackTailTransfer facts10Rax plan10Rax == true

private def prog10Rax : X86.Program :=
  let (tailInsns, tailTerm) := emitStackTailTransfer plan10Rax
  let b0 : X86.Block := {
    instructions := (prologue layout10Rax ++ [
      Instr.mov .w64 .rax (.imm 0x5555)
    ] ++ tailInsns).toArray
    terminator := tailTerm
  }
  let b1 : X86.Block := {
    instructions := #[
      Instr.load .w64 .rax (rspAt 8),
      Instr.alu .add .w64 .rax (.reg .rax),
      Instr.load .w64 .r11 (rspAt 16),
      Instr.alu .add .w64 .rax (.reg .r11),
      Instr.load .w64 .r11 (rspAt 24),
      Instr.alu .add .w64 .rax (.reg .r11)
    ]
    terminator := .ret
  }
  { blocks := #[b0, b1], entry := 0 }

-- Expected: 2 * old_inArg1 + old_inArg0 + 0x5555 = 2 * 300 + 100 + 0x5555
private def _guard_22 (_ : Unit) : Bool :=
  verifyProgram prog10Rax layout10Rax.size
    [1, 2, 3, 4, 5, 6, 7, 100, 300, 999]
    (300 + 300 + 100 + 0x5555)

/-! ## 5b. Multiple simultaneous disjoint cycles across registers and stack slots -/

/-- Three simultaneous disjoint cycles in one 12-arg transfer:
- 2-cycle on registers (`rdi ↔ rsi`),
- 2-cycle on stack slots (`inArg 0 ↔ inArg 1`),
- 3-cycle on stack slots (`inArg 2 ← inArg 3 ← inArg 4 ← inArg 2`),
plus fan-out duplicate source (`rdx ← .reg .rcx`, `rcx ← .reg .rdx`). -/
private def plan12MultiCycle : StackTailPlan :=
  { layout := layout12Rot
    callerInArgs := 5
    args := [.reg .rsi, .reg .rdi, .reg .rcx, .reg .rdx, .reg .r8, .reg .r9, .reg .r10,
             .inArg 1, .inArg 0, .inArg 3, .inArg 4, .inArg 2]
    target := 1 }

private def _guard_23 (_ : Unit) : Bool :=
  checkStackTailTransfer facts12Rot plan12MultiCycle == true
private def _guard_24 (_ : Unit) : Bool :=
  checkD20 plan12MultiCycle == true

private def prog12MultiCycle : X86.Program :=
  let (tailInsns, tailTerm) := emitStackTailTransfer plan12MultiCycle
  let b0 : X86.Block := {
    instructions := (prologue layout12Rot ++ tailInsns).toArray
    terminator := tailTerm
  }
  { blocks := #[b0, prog12Rot.blocks[1]!], entry := 0 }

private def _guard_25 (_ : Unit) : Bool :=
  verifyProgram prog12MultiCycle layout12Rot.size
    [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120]
    (horner3 [20, 10, 40, 30, 50, 60, 70, 90, 80, 110, 120, 100])

/-! ## 6. Negative controls on malformed transfer plans -/

-- (N1) Callee requires more stack args than caller's incoming area (calleeInArgs = 3 > callerInArgs = 1)
private def _guard_26 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8
    { layout := layout8
      callerInArgs := 1
      args := [.reg .rdi, .reg .rsi, .reg .rdx, .reg .rcx, .reg .r8, .reg .r9, .reg .r10,
               .inArg 0, .reg .rdi, .reg .rsi]
      target := 0 } == false

-- (N2) Reserved stack pointer `.reg .rsp` used as argument source
private def _guard_27 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8
    { plan8 with args := .reg .rsp :: plan8.args.tail } == false

-- (N3) Reserved context register `.reg .r15` used as argument source
private def _guard_28 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8
    { plan8 with args := .reg .r15 :: plan8.args.tail } == false

-- (N4) Primary scratch register `.reg .r11` used as argument source
private def _guard_29 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8
    { plan8 with args := .reg .r11 :: plan8.args.tail } == false

-- (N5) Out-of-bounds incoming stack arg `.inArg 1` when `callerInArgs = 1`
private def _guard_30 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8
    { plan8 with args := plan8.args.take 7 ++ [.inArg 1] } == false

-- (N6) Out-of-bounds local slot `.slot 1` when `slots = 1`
private def _guard_31 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8
    { plan8 with args := plan8.args.take 7 ++ [.slot 1] } == false

-- (N7) Out-of-bounds outgoing arg `.outArg 0` when `outArgs = 0`
private def _guard_32 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8
    { plan8 with args := plan8.args.take 7 ++ [.outArg 0] } == false

-- (N8) Misaligned frame layout (`size = 16`, so `(size + 8) % 16 = 8 ≠ 0`)
private def _guard_33 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8
    { plan8 with layout := { layout8 with size := 16 } } == false

-- (N9) Mismatched `callerInArgs ≠ facts.inArgs`
private def _guard_34 (_ : Unit) : Bool :=
  checkStackTailTransfer facts8
    { plan8 with callerInArgs := 2 } == false

-- (N10) Displacement overflow (`size + 8 + 8 * callerInArgs ≥ 2 ^ 31`)
private def hugeFacts : Facts :=
  { slots := 0, outArgs := 0, inArgsUsed := 0, inArgs := 2 ^ 28, calls := false, writes := [] }

private def hugeLayout : FrameLayout := FrameLayout.produce hugeFacts

private def _guard_35 (_ : Unit) : Bool :=
  checkStackTailTransfer hugeFacts
    { layout := hugeLayout
      callerInArgs := 2 ^ 28
      args := [.reg .rdi]
      target := 0 } == false


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.StackTailTests"
  r.check "L158" (_guard_1 ())
  r.check "L159" (_guard_2 ())
  r.check "L160" (_guard_3 ())
  r.check "L191" (_guard_4 ())
  r.check "L210" (_guard_5 ())
  r.check "L211" (_guard_6 ())
  r.check "L212" (_guard_7 ())
  r.check "L251" (_guard_8 ())
  r.check "L271" (_guard_9 ())
  r.check "L272" (_guard_10 ())
  r.check "L273" (_guard_11 ())
  r.check "L320" (_guard_12 ())
  r.check "L339" (_guard_13 ())
  r.check "L340" (_guard_14 ())
  r.check "L341" (_guard_15 ())
  r.check "L388" (_guard_16 ())
  r.check "L408" (_guard_17 ())
  r.check "L409" (_guard_18 ())
  r.check "L410" (_guard_19 ())
  r.check "L443" (_guard_20 ())
  r.check "L465" (_guard_21 ())
  r.check "L489" (_guard_22 ())
  r.check "L507" (_guard_23 ())
  r.check "L508" (_guard_24 ())
  r.check "L518" (_guard_25 ())
  r.check "L525" (_guard_26 ())
  r.check "L533" (_guard_27 ())
  r.check "L537" (_guard_28 ())
  r.check "L541" (_guard_29 ())
  r.check "L545" (_guard_30 ())
  r.check "L549" (_guard_31 ())
  r.check "L553" (_guard_32 ())
  r.check "L557" (_guard_33 ())
  r.check "L561" (_guard_34 ())
  r.check "L570" (_guard_35 ())
  r.finish

end IxCCTests.Xv.StackTailTests
