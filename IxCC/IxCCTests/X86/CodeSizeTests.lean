import IxCC.Backend
import IxCC.X86.BlockSharing
import IxCC.X86.Proof.BackendSharing
import IxCC.Xv.Select.Basic
import IxCCTests.Backend.Support
import IxCCTests.GuardRunner

/-!
# Certified Binary-Size Reduction Tests (`IxCCTests.X86.CodeSizeTests`)

Verifies both certified binary-size optimizations end-to-end:
1. **Compact `push`/`pop` callee-saved prologues and epilogues (`Xv/Stacking/Emit.lean`)**:
   - Measures exact encoded x86-64 byte counts vs legacy `mov [rsp+o], r64` / `mov r64, [rsp+o]`
     across 1-, 3-, 4-, and 5-save frames (with/without spill slots, alignment padding, and
     shrink-wrapping).
   - Verifies full `Backend.emit` (`Program.checkK`, `StreamCompact.encodeKWith`,
     `ELF.writeCheckedK`) and bit-exact 3-level parity (`Xl.eval` == typed `X86.step` ==
     ELF `.text` `ByteEval.step`) with all 6 callee-saved sentinels and `rsp` restored.
2. **Certified bottom-up `X86.BlockSharing` tail-merging (`X86/BlockSharing.lean`,
   `X86/Proof/BackendSharing.lean`)**:
   - Verifies strict block-count and `.text` byte-size reduction on multi-function and
     multi-exit programs, cascading multi-round tail-merging, `checkSharing = true`,
     full `Backend.finish` acceptance, bit-exact `ByteEval`/`Xl.eval` parity, and
     fail-closed negative controls on tampered remappings.
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.X86.CodeSizeTests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Stacking IxCC.X86 IxCC.X86.BlockSharing
open IxCCTests.Backend

private def r (g : GPR) : Loc := .reg g
private def s (i : Nat) : Loc := .slot i

private def addMR : Op := Select.row .add .w64 .MR
private def addRM : Op := Select.row .add .w64 .RM
private def addMI8 : Op := Select.row .add .w64 .MI8
private def cmpMI8 : Op := Select.row .cmp .w64 .MI8

private def exportedProg (name : String) (funcs : List (Func Loc)) : LProgram :=
  { funcs := (funcs.zipIdx.map fun (f, i) => if i == 0 then { f with conv := .sysvExport name } else f).toArray
    main := 0 }

private def testProv : ELF.Provenance :=
  .ixir1Policy (IxCC.Ixon.Address.replicate 0x77) 1 1

private def wordReps : FunId → Option (List ArgRep) :=
  fun _ => some [.word, .word]

private def word1Reps : FunId → Option (List ArgRep) :=
  fun _ => some [.word]

private def envRbp : Xl.Env := { allowRbp := true }

/-! ## Helper: Exact Encoded Byte Length of a Sequence of Linear Instructions -/

private def instrBytes (ins : Instr) : Nat :=
  (Encode.encodeInstr ins).bytes.size

private def seqBytes (insns : List Instr) : Nat :=
  insns.foldl (fun acc i => acc + instrBytes i) 0

private def legacyPrologue (l : FrameLayout) : List Instr :=
  (if l.size == 0 then [] else [subRsp l.size]) ++
    l.saveOff.map fun (reg, off) => Instr.store .w64 (rspAt off) reg

private def legacyEpilogue (l : FrameLayout) : List Instr :=
  l.saveOff.map (fun (reg, off) => Instr.load .w64 reg (rspAt off)) ++
    (if l.size == 0 then [] else [addRsp l.size])

private def framePairBytes (pro epi : List Instr) : Nat :=
  seqBytes pro + seqBytes epi

/-! ## 1. Exact `push`/`pop` Prologue & Epilogue Byte Savings Across Frame Shapes -/

-- 1 saved reg (`rbx`), no slots (`size = 8`, `botPad = 0`, `topPad = 0`): 2B vs 16B (14B saved)
private def layout1Save : FrameLayout :=
  { size := 8, slotOff := [], saveOff := [(.rbx, 0)], outArgs := 0 }

private def _guard_1 (_ : Unit) : Bool :=
  pushPopPads? layout1Save == some (0, 0)
private def _guard_2 (_ : Unit) : Bool :=
  prologue layout1Save == [Instr.push .rbx]
private def _guard_3 (_ : Unit) : Bool :=
  epilogue layout1Save == [Instr.pop .rbx]
private def _guard_4 (_ : Unit) : Bool :=
  framePairBytes (prologue layout1Save) (epilogue layout1Save) == 2
private def _guard_5 (_ : Unit) : Bool :=
  framePairBytes (legacyPrologue layout1Save) (legacyEpilogue layout1Save) == 16

-- 3 saved regs (`rbx, rbp, r12`), no slots (`size = 24`, `botPad = 0`, `topPad = 0`): 8B vs 36B
private def layout3Save : FrameLayout :=
  { size := 24, slotOff := [], saveOff := [(.rbx, 0), (.rbp, 8), (.r12, 16)], outArgs := 0 }

private def _guard_6 (_ : Unit) : Bool :=
  pushPopPads? layout3Save == some (0, 0)
private def _guard_7 (_ : Unit) : Bool :=
  framePairBytes (prologue layout3Save) (epilogue layout3Save) == 8
private def _guard_8 (_ : Unit) : Bool :=
  framePairBytes (legacyPrologue layout3Save) (legacyEpilogue layout3Save) == 36

-- 4 saved regs with 8B alignment top pad (`size = 40`, `botPad = 0`, `topPad = 8`): 20B vs 46B
private def layout4SavePad : FrameLayout :=
  { size := 40, slotOff := [],
    saveOff := [(.rbx, 0), (.rbp, 8), (.r12, 16), (.r13, 24)], outArgs := 0 }

private def _guard_9 (_ : Unit) : Bool :=
  pushPopPads? layout4SavePad == some (0, 8)
private def _guard_10 (_ : Unit) : Bool :=
  framePairBytes (prologue layout4SavePad) (epilogue layout4SavePad) == 20
private def _guard_11 (_ : Unit) : Bool :=
  framePairBytes (legacyPrologue layout4SavePad) (legacyEpilogue layout4SavePad) == 46

-- 5 saved regs (`rbx..r14`), no slots (`size = 40`, `botPad = 0`, `topPad = 0`): 16B vs 56B (40B saved!)
private def layout5Save : FrameLayout :=
  { size := 40, slotOff := [],
    saveOff := [(.rbx, 0), (.rbp, 8), (.r12, 16), (.r13, 24), (.r14, 32)], outArgs := 0 }

private def _guard_12 (_ : Unit) : Bool :=
  pushPopPads? layout5Save == some (0, 0)
private def _guard_13 (_ : Unit) : Bool :=
  framePairBytes (prologue layout5Save) (epilogue layout5Save) == 16
private def _guard_14 (_ : Unit) : Bool :=
  framePairBytes (legacyPrologue layout5Save) (legacyEpilogue layout5Save) == 56

-- 5 saved regs + 2 spill slots (`size = 56`, `botPad = 16`, `topPad = 0`): 24B vs 58B (34B saved!)
private def layout5Save2Slots : FrameLayout :=
  { size := 56, slotOff := [0, 8],
    saveOff := [(.rbx, 16), (.rbp, 24), (.r12, 32), (.r13, 40), (.r14, 48)], outArgs := 0 }

private def _guard_15 (_ : Unit) : Bool :=
  pushPopPads? layout5Save2Slots == some (16, 0)
private def _guard_16 (_ : Unit) : Bool :=
  framePairBytes (prologue layout5Save2Slots) (epilogue layout5Save2Slots) == 24
private def _guard_17 (_ : Unit) : Bool :=
  framePairBytes (legacyPrologue layout5Save2Slots) (legacyEpilogue layout5Save2Slots) == 58

-- 4 saved regs + 2 spill slots + 8B top pad (`size = 56`, `botPad = 16`, `topPad = 8`): 28B vs 48B
private def layout4Save2SlotsPad : FrameLayout :=
  { size := 56, slotOff := [0, 8],
    saveOff := [(.rbx, 16), (.rbp, 24), (.r12, 32), (.r13, 40)], outArgs := 0 }

private def _guard_18 (_ : Unit) : Bool :=
  pushPopPads? layout4Save2SlotsPad == some (16, 8)
private def _guard_19 (_ : Unit) : Bool :=
  framePairBytes (prologue layout4Save2SlotsPad) (epilogue layout4Save2SlotsPad) == 28
private def _guard_20 (_ : Unit) : Bool :=
  framePairBytes (legacyPrologue layout4Save2SlotsPad) (legacyEpilogue layout4Save2SlotsPad) == 48

-- 1 saved reg with both botPad > 0 and topPad > 0 cleanly declines push/pop (avoids extra sub/add)
private def layout1SaveBothPads : FrameLayout :=
  { size := 24, slotOff := [0], saveOff := [(.rbx, 8)], outArgs := 0 }

private def _guard_21 (_ : Unit) : Bool :=
  pushPopPads? layout1SaveBothPads == none

/-! ## 2. End-to-End `Backend.emit` + 3-Level Execution Parity (`Xl` / Typed / ELF `ByteEval`) -/

private def runBackendOk (p : LProgram) (reps : FunId → Option (List ArgRep))
    (argReps : List ArgRep) (inputs : List (List X86.Word)) (env : Xl.Env := envRbp) : Bool :=
  match Backend.emit p { provenance := testProv, reps, env } with
  | .error _ => false
  | .ok art =>
      inputs.all fun args =>
        match runOne p art argReps env 200 0 defaultBudget args (fuel := 10000) with
        | .ok res => res.exit.isSome
        | .error _ => false

private def emittedTextSize (p : LProgram) (reps : FunId → Option (List ArgRep))
    (env : Xl.Env := envRbp) : Option Nat :=
  match Backend.emit p { provenance := testProv, reps, env } with
  | .ok art => some art.encoded.text.size
  | .error _ => none

-- Helper callee `f1(x) = x + 3`
private def helperAdd3 : Func Loc :=
  { params := [r .rdi], results := 1
    blocks := #[
      { body := #[.move (r .rax) (r .rdi), .op addMI8 [r .rax] [.r (r .rax), .i 3]]
        term := .ret [r .rax] }] }

-- 5-save function (`rbx`, `rbp`, `r12`, `r13`, `r14` all written) calling `f1` with 2 returns
private def fiveSaveFn : Func Loc :=
  { params := [r .rdi, r .rsi], results := 1
    blocks := #[
      { body := #[
          .move (r .rbx) (r .rdi),
          .move (r .rbp) (r .rsi),
          .move (r .r12) (r .rdi),
          .move (r .r13) (r .rsi),
          .move (r .r14) (r .rdi),
          .call 1 [r .rdi] [r .rax],
          .op addMR [r .rax] [.r (r .rax), .r (r .rbx)],
          .op addMR [r .rax] [.r (r .rax), .r (r .rbp)],
          .op addMR [r .rax] [.r (r .rax), .r (r .r12)],
          .op addMR [r .rax] [.r (r .rax), .r (r .r13)],
          .op addMR [r .rax] [.r (r .rax), .r (r .r14)]]
        term := .jcc cmpMI8 [.r (r .rbx), .i 0] [] .eq { target := 1 } { target := 2 } },
      { body := #[.op addMI8 [r .rax] [.r (r .rax), .i 1]]
        term := .ret [r .rax] },
      { body := #[.op addMI8 [r .rax] [.r (r .rax), .i 2]]
        term := .ret [r .rax] }] }

private def fiveSaveProg : LProgram :=
  exportedProg "t_five_save" [fiveSaveFn, helperAdd3]

-- Verifies Xl == typed X86 == ELF ByteEval AND all 6 callee-saved sentinels + rsp!
private def _guard_22 (_ : Unit) : Bool :=
  runBackendOk fiveSaveProg wordReps [.word, .word] [[0, 10], [5, 7], [100, 200]]

-- 4-save function (`topPad = 8`) with 2 spill slots (`botPad = 16`)
private def fourSaveSpillFn : Func Loc :=
  { params := [r .rdi, r .rsi], results := 1
    blocks := #[
      { body := #[
          .move (s 0) (r .rdi),
          .move (s 1) (r .rsi),
          .move (r .rbx) (r .rdi),
          .move (r .rbp) (r .rsi),
          .move (r .r12) (r .rdi),
          .move (r .r13) (r .rsi),
          .call 1 [r .rdi] [r .rax],
          .op addRM [r .rax] [.r (r .rax), .r (s 0)],
          .op addRM [r .rax] [.r (r .rax), .r (s 1)],
          .op addMR [r .rax] [.r (r .rax), .r (r .rbx)],
          .op addMR [r .rax] [.r (r .rax), .r (r .rbp)],
          .op addMR [r .rax] [.r (r .rax), .r (r .r12)],
          .op addMR [r .rax] [.r (r .rax), .r (r .r13)]]
        term := .ret [r .rax] }] }

private def fourSaveSpillProg : LProgram :=
  exportedProg "t_four_save_spill" [fourSaveSpillFn, helperAdd3]

private def _guard_23 (_ : Unit) : Bool :=
  runBackendOk fourSaveSpillProg wordReps [.word, .word] [[3, 9], [42, 11]]

-- Shrink-wrapped function whose slow path saves 3 callee-saved registers (`rbx, rbp, r12`)
private def shrinkWrap3SaveFn : Func Loc :=
  { params := [r .rdi], results := 1
    blocks := #[
      { body := #[]
        term := .jcc cmpMI8 [.r (r .rdi), .i 0] [] .eq { target := 1 } { target := 2 } },
      { body := #[.zero (r .rax)]
        term := .ret [r .rax] },
      { body := #[
          .move (r .rbx) (r .rdi),
          .move (r .rbp) (r .rdi),
          .move (r .r12) (r .rdi),
          .call 1 [r .rdi] [r .rax],
          .op addMR [r .rax] [.r (r .rax), .r (r .rbx)],
          .op addMR [r .rax] [.r (r .rax), .r (r .rbp)],
          .op addMR [r .rax] [.r (r .rax), .r (r .r12)]]
        term := .ret [r .rax] }] }

private def shrinkWrap3SaveProg : LProgram :=
  exportedProg "t_sw_3save" [shrinkWrap3SaveFn, helperAdd3]

private def _guard_24 (_ : Unit) : Bool :=
  (shrinkWrap? shrinkWrap3SaveFn (FrameLayout.produce shrinkWrap3SaveFn.facts) shrinkWrap3SaveFn.facts).isSome
private def _guard_25 (_ : Unit) : Bool :=
  runBackendOk shrinkWrap3SaveProg word1Reps [.word] [[0], [5], [17]]

/-! ## 3. Certified `X86.BlockSharing`: Tail-Merging, Size Savings & Execution Parity -/

-- Build a multi-function program with repeated identical cold/return/epilogue blocks
private def sharedReturnFn (calleeId : FunId) (k : UInt64) : Func Loc :=
  { params := [r .rdi], results := 1
    blocks := #[
      { body := #[
          .move (r .rbx) (r .rdi),
          .move (r .rbp) (r .rdi),
          .move (r .r12) (r .rdi),
          .move (r .r13) (r .rdi),
          .move (r .r14) (r .rdi),
          .call calleeId [r .rdi] [r .rax],
          .op addMR [r .rax] [.r (r .rax), .r (r .rbx)],
          .op addMR [r .rax] [.r (r .rax), .r (r .rbp)],
          .op addMR [r .rax] [.r (r .rax), .r (r .r12)],
          .op addMR [r .rax] [.r (r .rax), .r (r .r13)],
          .op addMR [r .rax] [.r (r .rax), .r (r .r14)]]
        term := .jcc cmpMI8 [.r (r .rbx), .i k] [] .eq { target := 1 } { target := 2 } },
      { body := #[.zero (r .rax)]
        term := .ret [r .rax] },
      { body := #[]
        term := .ret [r .rax] }] }

private def multiFnProg : LProgram :=
  exportedProg "t_multi_fn"
    [ -- main: dispatches across 3 helpers that share identical epilogue & zero-return tails
      { params := [r .rdi], results := 1
        blocks := #[
          { body := #[
              .move (r .rbx) (r .rdi),
              .call 1 [r .rdi] [r .rax],
              .move (r .rbp) (r .rax),
              .move (r .rdi) (r .rbx),
              .call 2 [r .rdi] [r .rax],
              .op addMR [r .rbp] [.r (r .rbp), .r (r .rax)],
              .move (r .rdi) (r .rbx),
              .call 3 [r .rdi] [r .rax],
              .op addMR [r .rax] [.r (r .rax), .r (r .rbp)]]
            term := .ret [r .rax] }] },
      sharedReturnFn 4 1,
      sharedReturnFn 4 2,
      sharedReturnFn 4 3,
      helperAdd3]

-- Helper: compare pre-sharing `Backend.lay` baseline against live `Backend.emit`
-- (which runs certified `BlockSharing` automatically inside `Backend.finish`) and
-- verify block/byte reduction, `checkSharing` certificate, fixpoint idempotence, and 3-level parity.
private def verifySharedBackend (p : LProgram) (reps : FunId → Option (List ArgRep))
    (argReps : List ArgRep) (inputs : List (List X86.Word)) : Bool :=
  let cfg : Backend.Config := { provenance := testProv, reps, env := envRbp }
  match Backend.lay p cfg, Backend.emit p cfg with
  | .ok (_, laidProg, _), .ok art =>
      match laidProg.checkK with
      | .error _ => false
      | .ok checked0 =>
          let unsharedPlan := X86.Layout.planForProgramK laidProg cfg.layoutOpts
          match X86.StreamCompact.encodeKWith checked0 unsharedPlan,
                shareProgramChecked laidProg,
                shareProgramChecked art.program with
          | .ok unsharedStream, some (_, map), some (fixProg, _) =>
              checkSharing laidProg art.program map &&
              art.program.blocks.size < laidProg.blocks.size &&
              art.encoded.text.size < unsharedStream.output.text.size &&
              fixProg.blocks.size == art.program.blocks.size &&
              inputs.all fun args =>
                match runOne p art argReps envRbp 400 0 defaultBudget args (fuel := 20000) with
                | .ok r => r.exit.isSome
                | .error _ => false
          | _, _, _ => false
  | _, _ => false

private def _guard_26 (_ : Unit) : Bool :=
  verifySharedBackend multiFnProg word1Reps [.word] [[0], [1], [2], [3], [10]]

-- Verify combined reduction: measure unshared `Backend.lay` vs live `Backend.emit` `.text` bytes on `multiFnProg`
private def multiFnSavings : Option (Nat × Nat × Nat × Nat) :=
  let cfg : Backend.Config := { provenance := testProv, reps := word1Reps, env := envRbp }
  match Backend.lay multiFnProg cfg, Backend.emit multiFnProg cfg with
  | .ok (_, laidProg, _), .ok art =>
      match laidProg.checkK with
      | .error _ => none
      | .ok checked0 =>
          let unsharedPlan := X86.Layout.planForProgramK laidProg cfg.layoutOpts
          match X86.StreamCompact.encodeKWith checked0 unsharedPlan with
          | .error _ => none
          | .ok unsharedStream =>
              some (laidProg.blocks.size, art.program.blocks.size,
                    unsharedStream.output.text.size, art.encoded.text.size)
  | _, _ => none

-- Strictly fewer blocks AND strictly fewer `.text` bytes automatically from `Backend.emit`
private def _guard_27 (_ : Unit) : Bool :=
  match multiFnSavings with
    | some (bBefore, bAfter, szBefore, szAfter) =>
        bAfter < bBefore && szAfter < szBefore && (szBefore - szAfter) ≥ 20
    | none => false

-- Multi-export program: two `.sysvExport` functions sharing identical tails verify remapped export symbols
private def multiExportProg : LProgram :=
  { funcs := #[
      { sharedReturnFn 2 1 with conv := .sysvExport "t_exp_main" },
      { sharedReturnFn 2 2 with conv := .sysvExport "t_exp_aux" },
      helperAdd3]
    main := 0 }

private def _guard_28 (_ : Unit) : Bool :=
  verifySharedBackend multiExportProg word1Reps [.word] [[0], [1], [2], [7]]
private def _guard_29 (_ : Unit) : Bool :=
  match Backend.emit multiExportProg { provenance := testProv, reps := word1Reps, env := envRbp } with
    | .ok art =>
        (ELF.symbol? art.object "t_exp_main").isSome &&
        (ELF.symbol? art.object "t_exp_aux").isSome
    | .error _ => false

-- Verify `emittedTextSize` succeeds on `fiveSaveProg`
private def _guard_30 (_ : Unit) : Bool :=
  match emittedTextSize fiveSaveProg wordReps with
    | some sz => sz > 0
    | none => false

/-! ## 4. Cascading Multi-Round Tail-Merging & Negative Certificate Controls -/

-- Synthetic CFG with 2-level identical tails:
--   0: cmp rdi, 0; je 1 else 2
--   1: add rax, 1; jmp 3
--   2: add rax, 1; jmp 4
--   3: xor rax, rax; ret
--   4: xor rax, rax; ret
-- Round 1 merges 3 & 4 → single leaf; Round 2 merges 1 & 2 → single predecessor!
private def cascadeProg : X86.Program :=
  { blocks := #[
      { instructions := #[]
        terminator := .branch cmpMI8 [.reg .rdi, .imm 0] .eq 1 2 },
      { instructions := #[.op addMI8 [.reg .rax, .imm 1]]
        terminator := .jump 3 },
      { instructions := #[.op addMI8 [.reg .rax, .imm 1]]
        terminator := .jump 4 },
      { instructions := #[zeroReg .rax]
        terminator := .ret },
      { instructions := #[zeroReg .rax]
        terminator := .ret }
    ]
    entry := 0 }

private def _guard_31 (_ : Unit) : Bool :=
  (cascadeProg.checkK).isOk
private def _guard_32 (_ : Unit) : Bool :=
  match shareProgramChecked cascadeProg with
    | some (q, map) =>
        checkSharing cascadeProg q map &&
        q.blocks.size == 3 &&
        (q.checkK).isOk &&
        map[1]? == map[2]? &&
        map[3]? == map[4]?
    | none => false

-- Incremental `BlockSharing.State` defaults to `sharing := true` and deduplicates identical blocks
private def _guard_33 (_ : Unit) : Bool :=
  (({} : BlockSharing.State).sharing == true)
private def _guard_34 (_ : Unit) : Bool :=
  match (do
      let b1 ← BlockSharing.emit [zeroReg .rax] .ret
      let b2 ← BlockSharing.emit [zeroReg .rax] .ret
      let st ← get
      pure (b1 == b2 && st.blocks.size == 1)).run {} with
    | .ok (ok, _) => ok
    | .error _ => false

-- Negative controls: `checkSharing` rejects corrupted remappings, tampered blocks, and bad entries
private def _guard_35 (_ : Unit) : Bool :=
  match shareProgramChecked cascadeProg with
    | some (q, map) =>
        -- Wrong map length
        !checkSharing cascadeProg q (map.pop) &&
        -- Out-of-range block index in map
        !checkSharing cascadeProg q (map.set! 3 99) &&
        -- Wrong entry block
        !checkSharing cascadeProg { q with entry := 2 } map &&
        -- Tampered instruction in shared block
        (match q.blocks[map[3]!]? with
         | some b =>
             let tampered := { q with blocks := q.blocks.set! map[3]! { b with instructions := #[] } }
             !checkSharing cascadeProg tampered map
         | none => false) &&
        -- Tampered terminator target in shared block
        (match q.blocks[map[1]!]? with
         | some b =>
             let tampered := { q with blocks := q.blocks.set! map[1]! { b with terminator := .ret } }
             !checkSharing cascadeProg tampered map
         | none => false)
    | none => false


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "X86.CodeSizeTests"
  r.check "L81" (_guard_1 ())
  r.check "L82" (_guard_2 ())
  r.check "L83" (_guard_3 ())
  r.check "L84" (_guard_4 ())
  r.check "L85" (_guard_5 ())
  r.check "L91" (_guard_6 ())
  r.check "L92" (_guard_7 ())
  r.check "L93" (_guard_8 ())
  r.check "L100" (_guard_9 ())
  r.check "L101" (_guard_10 ())
  r.check "L102" (_guard_11 ())
  r.check "L109" (_guard_12 ())
  r.check "L110" (_guard_13 ())
  r.check "L111" (_guard_14 ())
  r.check "L118" (_guard_15 ())
  r.check "L119" (_guard_16 ())
  r.check "L120" (_guard_17 ())
  r.check "L127" (_guard_18 ())
  r.check "L128" (_guard_19 ())
  r.check "L129" (_guard_20 ())
  r.check "L135" (_guard_21 ())
  r.check "L188" (_guard_22 ())
  r.check "L213" (_guard_23 ())
  r.check "L236" (_guard_24 ())
  r.check "L237" (_guard_25 ())
  r.check "L311" (_guard_26 ())
  r.check "L330" (_guard_27 ())
  r.check "L343" (_guard_28 ())
  r.check "L344" (_guard_29 ())
  r.check "L351" (_guard_30 ())
  r.check "L379" (_guard_31 ())
  r.check "L380" (_guard_32 ())
  r.check "L390" (_guard_33 ())
  r.check "L391" (_guard_34 ())
  r.check "L400" (_guard_35 ())
  r.finish

end IxCCTests.X86.CodeSizeTests
