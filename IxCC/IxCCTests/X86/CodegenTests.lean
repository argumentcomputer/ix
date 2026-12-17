import IxCC.X86.CompactProof
import IxCC.X86.Layout.Proof.RelaxShort
import IxCC.X86.EvalExamples
import IxCC.Recheck
import IxCCTests.Src.Support

/-!
# Tests for linearized `Stream.checkK`, short `rel8` jumps/branches, and aligned multi-byte NOPs

Exercises:
- `Table.lookupFast` / `Decode.oneFast` agreement with `Table.lookup` / `Decode.one`;
- `Stream.OffsetTree` lookup and `Stream.checkK` agreement with `Stream.check`;
- `rel8` jump/branch encoding, decoding, boundary checks (`-128`, `127`, `-129`, `128`),
  and byte-level execution;
- canonical multi-byte NOP pads (lengths `2..32`, rejecting `pad = 1`) and exact
  16-byte alignment via `Layout.computeAlignment` / `Layout.planCompact`;
- end-to-end compact encoding, `StreamCompact.checkWithIndexed` / `checkWithK`,
  `ELF.writeChecked`, byte execution vs typed execution agreement, and fail-closed
  corruption rejection on compact streams;
- `rel8` / `rel8+align16` code-size savings and certified ELF validation on the
  K1 fixtures (`fib`, `ackermann`, `tak`);
- before/after `Stream.checkK` timing comparison (legacy list-indexed / linear-decoder
  reference vs linearized `OffsetTree` + `KeyBST` implementation).
-/

namespace IxCCTests.X86.CodegenTests

open IxCC IxCC.X86 IxCC.X86.Compact IxCC.X86.EncodeCompact IxCC.X86.StreamCompact IxCC.X86.Layout

private def need (condition : Bool) (label : String) : IO Unit := do
  unless condition do
    throw (IO.userError s!"CodegenTests failed: {label}")

/-- A loop program with a back-edge, a fall-through branch into the loop header,
a conditional exit branch, and an internal call, exercising `rel8` relaxation,
loop alignment, entry alignment, and fall-through into aligned blocks. -/
private def loopCallProgram : Program := {
  entry := 0
  blocks := #[
    -- Block 0 (entry): push rbp (SysV 16B stack alignment before call); rax := 0; rcx := 10
    { instructions := #[
        .push .rbp,
        .mov .w64 .rax (.imm 0),
        .mov .w64 .rcx (.imm 10)
      ]
      terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rcx, .imm 0] .eq 3 1 .fall },
    -- Block 1 (loop header, targeted by fall-through from 0 AND back-edge from 2):
    -- call helper (block 4), add rcx to rax, decrement rcx, jump back if rcx != 0
    { instructions := #[
        .call 4,
        .alu .add .w64 .rax (.reg .rcx),
        .alu .sub .w64 .rcx (.imm 1)
      ]
      terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rcx, .imm 0] .eq 3 2 .fall },
    -- Block 2 (latch): unconditional back-edge to loop header 1
    { instructions := #[]
      terminator := .jump 1 },
    -- Block 3 (exit): pop rbp; return rax
    { instructions := #[.pop .rbp]
      terminator := .ret },
    -- Block 4 (callee helper): rax := rax + 1; ret
    { instructions := #[.alu .add .w64 .rax (.imm 1)]
      terminator := .ret }
  ]
}

/-- A program with a branch whose target is > 127 bytes away so relaxation
must keep `rel32` for the far branch while shrinking nearby branches to `rel8`. -/
private def mixedNearFarProgram : Program :=
  let filler : Array Instr := Array.replicate 40 (.alu .add .w64 .rax (.imm 1))
  { entry := 0
    blocks := #[
      -- Block 0: far branch to block 3 (> 127 bytes away), false edge falls through to block 1
      { instructions := #[.mov .w64 .rax (.imm 0)]
        terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rax, .imm 99] .eq 3 1 .fall },
      -- Block 1: short branch to block 2 (within 127 bytes), false edge jumps short to block 2
      { instructions := #[.alu .add .w64 .rax (.imm 2)]
        terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rax, .imm 2] .eq 2 2 .rel32 },
      -- Block 2: big filler (> 160 bytes) then a jump to the next block, encoded as zero bytes
      { instructions := filler
        terminator := .jump 3 },
      -- Block 3: ret (result = 42)
      { instructions := #[]
        terminator := .ret }
    ] }

/-- A loop with an out-of-line cold slow path placed after the loop exit that
jumps back to a hot join inside the loop body. DFS back-edge detection must mark
the true loop header (block 1) and NOT the hot join (block 3) whose only
lower-index incoming edge is the cold-path return from block 5. -/
private def coldReturnProgram : Program := {
  entry := 0
  blocks := #[
    -- Block 0 (entry): rax := 0; rcx := 5; fall to block 1
    { instructions := #[
        .mov .w64 .rax (.imm 0),
        .mov .w64 .rcx (.imm 5)
      ]
      terminator := .jump 1 },
    -- Block 1 (true loop header): if rcx == 0 goto exit (4) else fall to body (2)
    { instructions := #[]
      terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rcx, .imm 0] .eq 4 2 .fall },
    -- Block 2 (hot guard): if rcx == 1 goto cold slow path (5) else fall to join (3)
    { instructions := #[.alu .add .w64 .rax (.imm 1)]
      terminator := .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rcx, .imm 1] .eq 5 3 .fall },
    -- Block 3 (hot join — NOT a loop header!): rcx -= 1; back-edge to block 1
    { instructions := #[.alu .sub .w64 .rcx (.imm 1)]
      terminator := .jump 1 },
    -- Block 4 (exit): ret
    { instructions := #[]
      terminator := .ret },
    -- Block 5 (cold slow path placed after exit): rax += 10; return to hot join (3)
    { instructions := #[.alu .add .w64 .rax (.imm 10)]
      terminator := .jump 3 }
  ]
}

private def sentinel : Word := 0xff00
private def textBase : Word := 0x100000

private def runUntilReturn (text : ByteArray) : Nat → ByteEval.State → Except String ByteEval.State
  | 0, _ => .error "fuel exhausted before return"
  | fuel + 1, state => do
      let next ← (ByteEval.step text textBase state).mapError reprStr
      if next.rip == sentinel then
        return next
      runUntilReturn text fuel next

/-- Legacy pre-linearization `Stream.checkK` reference (linear `Decode.one`,
`List.getElem?` target lookup, and repeated per-instruction sizing) used to
measure before/after `Stream.checkK` timing. -/
private def legacyInstructionSizeK (instruction : Instr) : Nat :=
  (Encode.encodeInstrK instruction).bytes.length

private def legacyBlockSizeK (block : Block) : Nat :=
  (block.instructions.toList.map legacyInstructionSizeK).sum + Stream.terminatorSize block.terminator

private def legacyDecodedListK (input : List UInt8) : Option Decode.Decoded := do
  let (operation, rest) ← Decode.one input
  let length := input.length - rest.length
  if 0 < length && length ≤ 15 then some ⟨operation, length⟩ else none

private def legacyDecodeRestK : List UInt8 → Option Decode.Decoded
  | [] => none
  | rest@(_ :: _) => legacyDecodedListK (rest.take 15)

private def legacyDecodesK (rest : List UInt8) (operation : Decode.Operation) (length : Nat) : Bool :=
  legacyDecodeRestK rest == some ⟨operation, length⟩

private def legacyTargetsK (starts : List Nat) (blocks : Nat) (rest : List UInt8) (offset : Nat)
    (operation : Imm32 → Decode.Operation) (length : Nat) (target : BlockId) : Bool :=
  let targetOffset := starts[target.toNat]?.getD 0
  decide (target.toNat < blocks) &&
    Encode.fitsSigned32 ((targetOffset : Int) - (offset + length)) &&
    legacyDecodesK rest (operation (Stream.displacement (offset + length) targetOffset)) length

private def legacyFallsK (starts : List Nat) (blocks : Nat) (offset : Nat) (target : BlockId) : Bool :=
  decide (target.toNat < blocks) && starts[target.toNat]?.getD 0 == offset

private def legacyInstrK (starts : List Nat) (blocks : Nat) (externals : Stream.ExternalTargets)
    (rest : List UInt8) (offset : Nat) (instruction : Instr) : Bool :=
  match instruction with
  | .call target => legacyTargetsK starts blocks rest offset .call 5 target
  | .callRuntime intrinsic =>
      match externals intrinsic with
      | none => legacyDecodesK rest (.call 0) 5
      | some target => Encode.fitsSigned32 (target - (offset + 5)) &&
          legacyDecodesK rest (.call (Stream.externalDisplacement (offset + 5) target)) 5
  | .fused producer pargs consumer cargs =>
      let size := (Encode.encodeList producer pargs).length
      legacyDecodesK rest (.op producer pargs) size &&
        legacyDecodesK (rest.drop size) (.op consumer cargs) (Encode.encodeList consumer cargs).length
  | _ => legacyDecodesK rest (Encode.instructionOperation instruction) (legacyInstructionSizeK instruction)

private def legacyTermK (starts : List Nat) (blocks : Nat) (rest : List UInt8) (offset : Nat) : Terminator → Bool
  | .jump target | .tailCall target => legacyTargetsK starts blocks rest offset .jump 5 target
  | .ret => legacyDecodesK rest .ret 1
  | .branch producer args condition yes no .rel32 =>
      let size := (Encode.encodeList producer args).length
      legacyDecodesK rest (.op producer args) size &&
        legacyTargetsK starts blocks (rest.drop size) (offset + size) (.branch condition) 6 yes &&
        legacyTargetsK starts blocks (rest.drop (size + 6)) (offset + size + 6) .jump 5 no
  | .branch producer args condition yes no .fall =>
      let size := (Encode.encodeList producer args).length
      legacyDecodesK rest (.op producer args) size &&
        legacyTargetsK starts blocks (rest.drop size) (offset + size) (.branch condition) 6 yes &&
        legacyFallsK starts blocks (offset + size + 6) no

private def legacyBodyK (starts : List Nat) (blocks : Nat) (externals : Stream.ExternalTargets)
    (terminator : Terminator) : List Instr → List UInt8 → Nat → Bool
  | [], rest, offset => legacyTermK starts blocks rest offset terminator
  | instruction :: instructions, rest, offset =>
      legacyInstrK starts blocks externals rest offset instruction &&
        legacyBodyK starts blocks externals terminator instructions
          (rest.drop (legacyInstructionSizeK instruction))
          (offset + legacyInstructionSizeK instruction)

private def legacyBlocksK (starts : List Nat) (blocks : Nat) (externals : Stream.ExternalTargets) :
    List Block → List UInt8 → Nat → Bool
  | [], _, _ => true
  | block :: restBlocks, rest, offset =>
      legacyBodyK starts blocks externals block.terminator block.instructions.toList rest offset &&
        legacyBlocksK starts blocks externals restBlocks (rest.drop (legacyBlockSizeK block))
          (offset + legacyBlockSizeK block)

private def legacyRelocsK (starts : List Nat) (blocks : List Block) : List Encode.Relocation :=
  blocks.zipIdx.flatMap fun (block, blockIndex) =>
    block.instructions.toList.zipIdx.filterMap fun (instruction, instructionIndex) =>
      match instruction with
      | .callRuntime intrinsic => some {
          offset := starts[blockIndex]?.getD 0 +
            Stream.prefixSize (block.instructions.toList.map legacyInstructionSizeK) instructionIndex + 1
          symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
      | _ => none

private def legacyCheckK (program : Program) (output : Encode.Output)
    (externals : Stream.ExternalTargets := Stream.unresolved) : Bool :=
  let blocks := program.blocks.toList
  let sizes := blocks.map legacyBlockSizeK
  let starts := (sizes.scanl (· + ·) 0).dropLast
  let total := sizes.sum
  decide (total < UInt64.size) && output.text.size == total &&
    output.blockOffsets.toList == starts && output.relocations.toList == legacyRelocsK starts blocks &&
    legacyBlocksK starts blocks.length externals blocks output.text.data.toList 0

private def mkStreamBenchProgram (n : Nat) : Program :=
  let blocks : Array Block := (List.range n).toArray.map fun i =>
    if i + 1 == n then
      { instructions := #[.mov .w64 .rax (.imm 0)], terminator := .ret }
    else
      let tgt1 := UInt32.ofNat ((i + 1) % n)
      let tgt2 := UInt32.ofNat ((n - 1 - (i % (min n 17))) % n)
      let callTgt := UInt32.ofNat (n - 1)
      { instructions := #[
          .alu .add .w64 .rax (.imm 1),
          .call callTgt,
          .callRuntime .allocate
        ]
        terminator :=
          if i % 2 == 0 then
            .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rax, .imm 0] .eq tgt2 tgt1 .fall
          else
            .branch { mn := .cmp, w := .w64, form := .MI8 } [.reg .rax, .imm 1] .ne tgt1 tgt2 .rel32 }
  { entry := 0, blocks }

private def timeBoolMs (f : Unit → Bool) : IO (Bool × Float) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1e6)

def runTests : IO Unit := do
  -- 1. Signed 8-bit displacement boundary checks
  need (Encode.fitsSigned8 (-128)) "fitsSigned8 (-128)"
  need (Encode.fitsSigned8 127) "fitsSigned8 127"
  need (!Encode.fitsSigned8 (-129)) "!fitsSigned8 (-129)"
  need (!Encode.fitsSigned8 128) "!fitsSigned8 128"
  for disp in ([-128, -1, 0, 1, 127] : List Int) do
    let d8 := Encode.signed8Byte disp
    let jmpBytes := Encode.bytes [0xeb, d8]
    let dec := Decode.decodeAt jmpBytes 0
    need (dec == some ⟨.jump8 d8, 2⟩) s!"jmp rel8 decode ({disp})"
    need (Decode.decodeWindowAt jmpBytes 0 == dec) s!"jmp rel8 window decode ({disp})"
    let stepRes := ByteEval.step jmpBytes 0x1000 ⟨Core.empty 0x8008, 0x1000, {}⟩
    match stepRes with
    | .ok st => need (st.rip == UInt64.ofInt (0x1002 + disp)) s!"jmp rel8 rip ({disp})"
    | .error e => throw (IO.userError s!"jmp rel8 step failed: {repr e}")
    for cond in Condition.all do
      let jccBytes := Encode.bytes [Encode.shortOpcode cond, d8]
      let jdec := Decode.decodeAt jccBytes 0
      need (jdec == some ⟨.branch8 cond d8, 2⟩) s!"jcc rel8 decode ({repr cond}, {disp})"
      need (Decode.decodeWindowAt jccBytes 0 == jdec) s!"jcc rel8 window decode ({repr cond}, {disp})"

  -- 2. Lone 0x90 remains rejected; multi-byte NOPs 2..9 decode and execute as no-ops
  need ((Decode.decodeAt (Encode.byte 0x90) 0).isNone) "lone 0x90 must remain rejected"
  let testCore := (Core.empty 0x8008).setReg .rax 0xdeadbeef |>.setReg .rcx 0x1234
  let testFlags : ByteEval.Flags := ⟨some true, some false, some true, some false⟩
  for len in [2, 3, 4, 5, 6, 7, 8, 9] do
    let r := nopRow len
    let encoded := Encode.encodeOp r.1 r.2
    need (encoded.size == len) s!"nopRow {len} byte length"
    let dec := Decode.decodeAt encoded 0
    need (dec == some ⟨nopOperation len, len⟩) s!"nopRow {len} decode"
    need (Decode.decodeWindowAt encoded 0 == dec) s!"nopRow {len} window decode"
    match ByteEval.step encoded 0x1000 ⟨testCore, 0x1000, testFlags⟩ with
    | .ok st =>
        need (st.rip == 0x1000 + UInt64.ofNat len &&
          st.core.readReg .rax == 0xdeadbeef && st.core.readReg .rcx == 0x1234 &&
          st.flags == testFlags) s!"nopRow {len} semantics"
    | .error e => throw (IO.userError s!"nopRow {len} step failed: {repr e}")

  -- 3. Pad lengths 0 and 2..32 + 16-byte alignment residues 0..15
  for k in (0 :: (List.range 31).map (· + 2)) do
    let pad := nopPadBytes k
    need (pad.size == k) s!"nopPadBytes {k} size"
    need (nopPadMatches pad 0 k) s!"nopPadMatches {k}"
  need (!nopPadMatches ByteArray.empty 0 1) "nopPadMatches rejects pad=1"
  for cursor in List.range 32 do
    let p := padForAlign cursor 16
    need (p != 1) s!"padForAlign {cursor} 16 != 1"
    need ((cursor + p) % 16 == 0) s!"(cursor + padForAlign) % 16 == 0 for {cursor}"

  -- 4. End-to-end compact + aligned encoding, certification, ELF validation & execution
  let testPrograms : List (String × Program × Word) := [
    ("arithmetic", Examples.arithmeticProgram, 42),
    ("stack", Examples.stackProgram, 42),
    ("call", Examples.callProgram, 42),
    ("loopCall", loopCallProgram, 65),      -- sum(1..10) + 10 helper calls = 55 + 10 = 65
    ("mixedNearFar", mixedNearFarProgram, 42)
  ]
  let optSets : List (String × LayoutOpts) := [
    ("default", {}),
    ("rel8", { relaxShort := true }),
    ("align16", { alignLoops := true, alignEntries := true, alignBytes := 16 }),
    ("rel8+align16", { relaxShort := true, alignLoops := true, alignEntries := true, alignBytes := 16 })
  ]
  for (name, prog, expectedRax) in testPrograms do
    let checked ← match prog.check with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"{name}: program check failed: {repr e}")
    let baselineEnc ← match Encode.encode checked with
      | .ok o => pure o
      | .error e => throw (IO.userError s!"{name}: baseline encode failed: {repr e}")
    for (optName, opts) in optSets do
      let plan := planForProgram prog opts
      let cert ← match StreamCompact.encodeWith checked plan with
        | .ok c => pure c
        | .error e => throw (IO.userError s!"{name}/{optName}: StreamCompact.encodeWith failed: {repr e}")
      let output := cert.output
      -- Verify default plan matches baseline bit-for-bit
      if optName == "default" then
        need (output.text == baselineEnc.text && output.blockOffsets == baselineEnc.blockOffsets)
          s!"{name}: default plan differs from baseline"
      -- Verify rel8-only never grows text
      if optName == "rel8" then
        need (output.text.size ≤ baselineEnc.text.size)
          s!"{name}: rel8 grew text ({output.text.size} > {baselineEnc.text.size})"
      -- Verify checkWith, checkWithIndexed, checkWithK all agree and accept
      need (StreamCompact.checkWith prog plan output) s!"{name}/{optName}: checkWith"
      need (StreamCompact.checkWithIndexed prog plan output) s!"{name}/{optName}: checkWithIndexed"
      need (StreamCompact.checkWithK prog plan output) s!"{name}/{optName}: checkWithK"
      -- Verify alignment of loop headers and entries when enabled
      if opts.alignLoops || opts.alignEntries then
        let loops := loopHeaderFlags prog
        let entries := callEntryFlags prog
        for i in List.range prog.blocks.size do
          if (opts.alignLoops && loops[i]!) || (opts.alignEntries && entries[i]!) then
            let off := output.blockOffsets[i]!
            need (off % 16 == 0) s!"{name}/{optName}: block {i} offset {off} not 16-byte aligned"
      -- Verify ELF serialization & validation
      let elfInput : ELF.Input := {
        encoded := output
        entryBlock := prog.entry
        exportName := s!"test_{name}"
        provenance := default
      }
      let elf ← match ELF.writeChecked elfInput with
        | .ok e => pure e
        | .error e => throw (IO.userError s!"{name}/{optName}: ELF.writeChecked failed: {repr e}")
      need (ELF.check elfInput elf.bytes) s!"{name}/{optName}: ELF.check"
      -- Execute byte stream from ELF text & entry and check agreement with typed machine
      let core := { (Core.empty 0x8008) with memory := Memory.flat.write64 0x8008 sentinel }
      let typed := X86.runFrom Runtime.rejecting checked 500 core
      need (typed.status == .halted expectedRax) s!"{name}/{optName}: typed halt mismatch ({repr typed.status})"
      let some elfText := ELFRead.text? elf.bytes | throw (IO.userError s!"{name}/{optName}: missing ELF text")
      let some entryOff := ELF.entry? elf.bytes s!"test_{name}" | throw (IO.userError s!"{name}/{optName}: missing ELF entry")
      let finalByte ← match runUntilReturn elfText 2000 ⟨core, textBase + UInt64.ofNat entryOff, {}⟩ with
        | .ok s => pure s
        | .error e => throw (IO.userError s!"{name}/{optName}: byte run failed: {e}")
      need (finalByte.core.readReg .rax == expectedRax && finalByte.core.readReg .rsp == 0x8010)
        s!"{name}/{optName}: byte result mismatch (rax={finalByte.core.readReg .rax}, rsp={finalByte.core.readReg .rsp})"

  -- 5. Negative corruption tests on compact + aligned stream
  let loopChecked ← match loopCallProgram.check with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"loopCallProgram check failed: {repr e}")
  let compactPlan := planForProgram loopCallProgram
    { relaxShort := true, alignLoops := true, alignEntries := true, alignBytes := 16 }
  let compactCert ← match StreamCompact.encodeWith loopChecked compactPlan with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"loopCallProgram compact encode failed: {repr e}")
  let out := compactCert.output
  -- Flip every single byte of the compact stream one at a time and verify fail-closed rejection
  for pos in List.range out.text.size do
    let bad := { out with text := out.text.set! pos (out.text.get! pos ^^^ 0x01) }
    need (!StreamCompact.checkWithIndexed loopCallProgram compactPlan bad)
      s!"compact checkWithIndexed accepted 1-bit corruption at byte {pos}"
    need (!StreamCompact.checkWithK loopCallProgram compactPlan bad)
      s!"compact checkWithK accepted 1-bit corruption at byte {pos}"
  -- Reject padBefore = 1 plan fail-closed
  let badPadPlan : EncodingPlan := { blocks := compactPlan.blocks.set! 0 { compactPlan.at 0 with padBefore := 1 } }
  match EncodeCompact.encodeWith loopChecked badPadPlan with
  | .error .malformedControl => pure ()
  | _ => throw (IO.userError "EncodeCompact.encodeWith accepted padBefore=1")
  need (!StreamCompact.checkWithIndexed loopCallProgram badPadPlan out)
    "checkWithIndexed accepted padBefore=1"
  need (!StreamCompact.checkWithK loopCallProgram badPadPlan out)
    "checkWithK accepted padBefore=1"
  -- Verify mixedNearFar actually used rel8 for near branch AND rel32 for far branch
  let mfPlan := planForProgram mixedNearFarProgram { relaxShort := true }
  need (!(mfPlan.at 0).jccShort) "mixedNearFar block 0 far jcc must stay rel32"
  need ((mfPlan.at 1).jccShort && (mfPlan.at 1).jmpShort) "mixedNearFar block 1 near branch must relax to rel8"
  need ((mfPlan.at 2).jmpFall && !(mfPlan.at 2).jmpShort)
    "mixedNearFar block 2 jump to the next block must be a zero-byte fallthrough"

  -- 5b. DFS natural loop headers: cold-path return edge (`5 -> 3`) must NOT falsely align join block 3
  let crLoops := loopHeaderFlags coldReturnProgram
  need (crLoops[1]! == true) "coldReturnProgram block 1 (true loop header) must be marked as loop header"
  need (crLoops[3]! == false) "coldReturnProgram block 3 (cold-return join) must NOT be marked as loop header"
  need (crLoops[0]! == false && crLoops[2]! == false && crLoops[4]! == false && crLoops[5]! == false)
    "coldReturnProgram non-header blocks must not be marked as loop headers"
  let crOpts : LayoutOpts := { relaxShort := true, alignLoops := true, alignBytes := 16 }
  let crPlan := planForProgram coldReturnProgram crOpts
  let crPlanK := planForProgramK coldReturnProgram crOpts
  need (crPlan == crPlanK) "coldReturnProgram: planForProgram differs from planForProgramK"
  need ((crPlan.at 3).padBefore == 0) "coldReturnProgram: cold-return join block 3 must have zero alignment pad"
  let crChecked ← match coldReturnProgram.check with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"CodegenTests: coldReturnProgram check failed: {repr e}")
  let crCert ← match StreamCompact.encodeWith crChecked crPlan with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"CodegenTests: coldReturnProgram encodeWith failed: {repr e}")
  need (StreamCompact.checkWithIndexed coldReturnProgram crPlan crCert.output)
    "coldReturnProgram: StreamCompact.checkWithIndexed failed"
  need (StreamCompact.checkWithK coldReturnProgram crPlan crCert.output)
    "coldReturnProgram: StreamCompact.checkWithK failed"
  need (crCert.output.blockOffsets[1]! % 16 == 0)
    s!"coldReturnProgram: loop header block 1 offset {crCert.output.blockOffsets[1]!} not 16B aligned"

  -- 6. K1 benchmark fixtures (fib, ackermann, tak): rel8 savings, 16B alignment & certification
  for name in ["fib", "ackermann", "tak"] do
    let ixePath : System.FilePath := s!"fixtures/ixon-v4/bench-k1/{name}.ixe"
    let ixe ← IO.FS.readBinFile ixePath
    let specs ← IxCCTests.Src.rootSpecsFor ixePath []
    let inp ← match Recheck.ingressAuto ixe specs with
      | .ok i => pure i
      | .error e => throw (IO.userError s!"CodegenTests: {name} ingress: {e.render}")
    let (_, art) ← match Recheck.compileInput {} inp with
      | .ok r => pure r
      | .error e => throw (IO.userError s!"CodegenTests: {name} compile: {e.render}")
    let prog := art.backend.program
    let checked := art.backend.checked
    let expName := art.backend.exportName
    let otherExps := art.backend.exports.filter (·.1 != expName)
    let basePlan := planForProgram prog {}
    let baseCert ← match StreamCompact.encodeWith checked basePlan with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"CodegenTests: {name}/baseline encodeWith: {repr e}")
    need (Stream.checkK prog baseCert.output) s!"{name}: Stream.checkK rejected baseline"
    let defaultPlan := planForProgram prog { relaxShort := true, alignLoops := true }
    let defaultCert ← match StreamCompact.encodeWith checked defaultPlan with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"CodegenTests: {name}/default encodeWith: {repr e}")
    need (defaultCert.output.text == art.backend.encoded.text &&
      defaultCert.output.blockOffsets == art.backend.encoded.blockOffsets)
      s!"{name}: default plan differs from backend"
    need (StreamCompact.checkWithK prog defaultPlan defaultCert.output)
      s!"{name}: StreamCompact.checkWithK rejected default plan"
    let rel8Plan := planForProgram prog { relaxShort := true }
    let rel8Cert ← match StreamCompact.encodeWith checked rel8Plan with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"CodegenTests: {name}/rel8 encodeWith: {repr e}")
    need (StreamCompact.checkWithIndexed prog rel8Plan rel8Cert.output) s!"{name}/rel8: checkWithIndexed"
    need (StreamCompact.checkWithK prog rel8Plan rel8Cert.output) s!"{name}/rel8: checkWithK"
    let rel8ElfInput : ELF.Input := {
      encoded := rel8Cert.output, entryBlock := prog.entry
      exportName := expName, exports := otherExps, provenance := default
    }
    let rel8Elf ← match ELF.writeChecked rel8ElfInput with
      | .ok e => pure e
      | .error e => throw (IO.userError s!"CodegenTests: {name}/rel8 ELF.writeChecked: {repr e}")
    need (ELF.check rel8ElfInput rel8Elf.bytes) s!"{name}/rel8: ELF.check"
    let rel8Stats := compactStats prog rel8Plan
    need (rel8Stats.compactBytes < rel8Stats.baselineBytes)
      s!"{name}: rel8 did not shrink text ({rel8Stats.compactBytes} vs {rel8Stats.baselineBytes})"
    let alignOpts : LayoutOpts := { relaxShort := true, alignLoops := true, alignEntries := true, alignBytes := 16 }
    let alignPlan := planForProgram prog alignOpts
    let alignCert ← match StreamCompact.encodeWith checked alignPlan with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"CodegenTests: {name}/rel8+align16 encodeWith: {repr e}")
    need (StreamCompact.checkWithIndexed prog alignPlan alignCert.output) s!"{name}/rel8+align16: checkWithIndexed"
    need (StreamCompact.checkWithK prog alignPlan alignCert.output) s!"{name}/rel8+align16: checkWithK"
    let loops := loopHeaderFlags prog
    let entries := callEntryFlags prog
    for i in List.range prog.blocks.size do
      if loops[i]! || entries[i]! then
        need (alignCert.output.blockOffsets[i]! % 16 == 0)
          s!"{name}/rel8+align16: block {i} offset {alignCert.output.blockOffsets[i]!} not 16B aligned"
    let alignElfInput : ELF.Input := {
      encoded := alignCert.output, entryBlock := prog.entry
      exportName := expName, exports := otherExps, provenance := default
    }
    let alignElf ← match ELF.writeChecked alignElfInput with
      | .ok e => pure e
      | .error e => throw (IO.userError s!"CodegenTests: {name}/rel8+align16 ELF.writeChecked: {repr e}")
    need (ELF.check alignElfInput alignElf.bytes) s!"{name}/rel8+align16: ELF.check"
    let alignStats := compactStats prog alignPlan
    if name == "fib" then
      let corrupt := { alignCert.output with text := alignCert.output.text.set! 0 (alignCert.output.text.get! 0 ^^^ 0x01) }
      need (!StreamCompact.checkWithK prog alignPlan corrupt) "fib/rel8+align16: checkWithK accepted corrupted text"
    let saved := rel8Stats.baselineBytes - rel8Stats.compactBytes
    let pct := (saved * 1000) / (max 1 rel8Stats.baselineBytes)
    IO.println s!"  K1 {name}: blocks={prog.blocks.size}, base={rel8Stats.baselineBytes}B, rel8={rel8Stats.compactBytes}B (-{saved}B / -{pct / 10}.{pct % 10}%, jcc8={rel8Stats.shortJccCount}, jmp8={rel8Stats.shortJmpCount}), rel8+align16={alignStats.compactBytes}B (aligned={alignStats.alignedBlockCount}, pad={alignStats.totalPadBytes}B)"

  -- 7. Stream.checkK before/after timing & equivalence on multi-block programs
  for n in [500, 1000] do
    let prog := mkStreamBenchProgram n
    let checked ← match prog.check with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"CodegenTests: bench program n={n} check failed: {repr e}")
    let output ← match Encode.encode checked with
      | .ok o => pure o
      | .error e => throw (IO.userError s!"CodegenTests: bench program n={n} encode failed: {repr e}")
    let (rOld, msOld) ← timeBoolMs (fun () => legacyCheckK prog output)
    let (rNew, msNew) ← timeBoolMs (fun () => Stream.checkK prog output)
    let (rIdx, msIdx) ← timeBoolMs (fun () => Stream.checkIndexed prog output)
    need (rOld && rNew && rIdx) s!"Stream.checkK benchmark n={n}: validators disagreed ({rOld}, {rNew}, {rIdx})"
    let bad := { output with text := output.text.set! (output.text.size / 2) (output.text.get! (output.text.size / 2) ^^^ 0x01) }
    need (!legacyCheckK prog bad && !Stream.checkK prog bad && !Stream.checkIndexed prog bad)
      s!"Stream.checkK benchmark n={n}: validator accepted mid-stream corruption"
    if n == 500 then
      let cPlan := planForProgram prog { relaxShort := true }
      let cCert ← match StreamCompact.encodeWith checked cPlan with
        | .ok c => pure c
        | .error e => throw (IO.userError s!"CodegenTests: bench n=500 compact encode failed: {repr e}")
      need (StreamCompact.checkWithK prog cPlan cCert.output) "bench n=500: StreamCompact.checkWithK failed"
      need (cCert.output.text.size < output.text.size) "bench n=500: rel8 did not shrink synthetic benchmark"
    let speedup := if msNew > 0.0 then msOld / msNew else 0.0
    IO.println s!"  StreamK n={n} ({output.text.size}B): legacy={msOld}ms, new_checkK={msNew}ms ({speedup}x), checkIndexed={msIdx}ms"

  IO.println "CodegenTests ok: rel8 boundaries, multi-byte NOPs (2..32), 16B alignment, 5x4 compact/ELF/execution matrix, K1 fib/ackermann/tak compact savings, StreamK before/after timing, exhaustive 1-byte corruption checks"

end IxCCTests.X86.CodegenTests
