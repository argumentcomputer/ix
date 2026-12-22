-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.System
public import X86.Syntax.X87Instr

/-! Every instruction the model decodes; a few only fault or get stuck. `add eax, [rbx]` is
`Instr.arithmetic (.alu .add .b32 (.inPlace (.reg (.low .rax) (.mem address))) .set)`. A constructor
is named by its mnemonic, by the stem that its mnemonics share, or in plain words. Its meaning is
one case of its family's `run`, after `Instr.dispatch` checks that its registers are enabled. -/

@[expose] public section
namespace X86
open Insn

inductive Instr
  /-- Data transfer, NOP and UD2. -/
  | move (i : Move)
  /-- Exchange, compare-and-exchange and atomic updates. -/
  | exchange (i : Exchange)
  /-- Pushes, pops and stack frames. -/
  | stack (i : StackInstr)
  /-- Binary and decimal arithmetic, logic and comparison. -/
  | arithmetic (i : Arithmetic)
  /-- Shifts and rotates. -/
  | shift (i : Shift)
  /-- Bit tests, scans, counts and fields, SETcc and CRC32. -/
  | bitOps (i : BitOps)
  /-- Near jumps, calls and returns. -/
  | branch (i : Branch)
  /-- Far transfers, software interrupts and system calls. -/
  | far (i : FarInstr)
  /-- String instructions. -/
  | string (i : StringInstr)
  /-- Input and output. -/
  | port (i : PortInstr)
  /-- Flag control. -/
  | flag (i : FlagInstr)
  /-- Segment registers and descriptors. -/
  | segment (i : SegmentInstr)
  /-- Fences, cache control and PAUSE. -/
  | cache (i : CacheInstr)
  /-- x87 instructions. -/
  | x87 (i : X87Instr)
  /-- MMX moves. -/
  | mmxMove (i : MmxMove)
  /-- Vector moves, widening and narrowing, gathers and scatters. -/
  | simdMove (i : SimdMove)
  /-- Integer arithmetic and logic on lanes. -/
  | simdInt (i : SimdInt)
  /-- Comparison of integer lanes and strings. -/
  | simdCompare (i : SimdCompare)
  /-- Rearranging lanes. -/
  | simdShuffle (i : SimdShuffle)
  /-- Mask registers. -/
  | opmask (i : Opmask)
  /-- Floating-point arithmetic and comparison. -/
  | simdFloat (i : SimdFloat)
  /-- Rounding, scaling, decomposition, selection, classification and estimates of floats. -/
  | simdMath (i : SimdMath)
  /-- Conversion between number formats. -/
  | simdConvert (i : SimdConvert)
  /-- Cryptography. -/
  | crypto (i : Crypto)
  /-- AMX tiles. -/
  | amx (i : Amx)
  /-- Managing x87 and vector state. -/
  | state (i : StateInstr)
  /-- CPUID, clocks, counters, random numbers, system registers open to user code, PTWRITE, RSM. -/
  | system (i : SystemInstr)
  /-- Instructions that run only at privilege level 0. -/
  | privileged (i : Privileged)
  /-- Waiting for a store, an interrupt or a time. -/
  | wait (i : WaitInstr)
  /-- Transactions. -/
  | tsx (i : TsxInstr)
  /-- Control-flow enforcement. -/
  | cet (i : CetInstr)
  /-- User interrupts. -/
  | uintr (i : UintrInstr)
  /-- Instructions of VMX, Intel's virtual-machine extension. -/
  | vmx (i : VmxOp)
  /-- Instructions of SVM, AMD's virtual-machine extension. -/
  | svm (i : SvmOp)
  /-- Enclaves, trusted launch, memory encryption and wrapped keys. -/
  | confidential (i : Confidential)

end X86
