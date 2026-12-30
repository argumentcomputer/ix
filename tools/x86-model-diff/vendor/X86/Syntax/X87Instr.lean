-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Simd

/-! x87 instructions. -/

@[expose] public section
namespace X86.Insn

/-- The memory formats that arithmetic accepts. -/
inductive ShortFormat | single | double | int16 | int32

inductive X87Format
  | short (format : ShortFormat)
  | extended | int64 | bcd

/-- The operand that an instruction names, beside the implied top of the stack. -/
inductive StMem (Format : Type)
  | reg (i : StackPos)
  | mem (format : Format) (a : Address)

inductive Pop | keep | pop

/-- `fsubr` and `fdivr` swap the operands. -/
inductive X87Op | fadd | fmul | fsub | fsubr | fdiv | fdivr

inductive X87Constant | fldz | fld1 | fldpi | fldl2t | fldl2e | fldlg2 | fldln2

/-- The quotient of FPREM is truncated, and that of FPREM1 rounded to nearest. -/
inductive FpremOp | fprem | fprem1

/-- The flag conditions that FCMOV tests. `unordered` is PF. -/
inductive X87Cond
  | below | equal | belowOrEqual | unordered
  | notBelow | notEqual | notBelowOrEqual | notUnordered

inductive Trigonometric | fsin | fcos | fsincos | fptan

/-- Instructions that work on the stack. -/
inductive X87Numeric
  /-- FLD, FILD and FBLD. -/
  | fld (src : StMem X87Format)
  | fldConst (c : X87Constant)
  /-- FST and FIST. -/
  | fst (dst : StMem ShortFormat)
  /-- FSTP, FISTP and FBSTP. -/
  | fstp (dst : StMem X87Format)
  /-- An alias of FSTP that accepts an empty stack. -/
  | fstpnce (dst : StackPos)
  | fisttp (size : Size16Up) (dst : Address)
  | fxch (other : StackPos)
  | fcmov (cond : X87Cond) (src : StackPos)
  | arithSt0 (op : X87Op) (src : StMem ShortFormat)
  | arithSti (op : X87Op) (dst : StackPos) (after : Pop)
  /-- FCOM, FICOM and their popping forms. -/
  | fcom (src : StMem ShortFormat) (after : Pop)
  | fucom (src : StackPos) (after : Pop)
  /-- FCOMPP and FUCOMPP. -/
  | fcompp (kind : CompareKind)
  /-- FCOMI and FUCOMI. -/
  | fcomi (kind : CompareKind) (src : StackPos) (after : Pop)
  | fprem (op : FpremOp)
  | trigonometric (op : Trigonometric)
  | ffree (target : StackPos) (after : Pop)
  | ftst | fxam | fabs | fchs | fsqrt | frndint | fscale | fxtract
  | f2xm1 | fyl2x | fyl2xp1 | fpatan
  | fincstp | fdecstp | fnop

/-- The width of each field of a saved environment. -/
inductive X87Layout | b16 | b32

inductive X87Instr
  /-- `opcode` is the encoding, which the unit records for exception handlers. -/
  | numeric (opcode : Bits 11) (i : X87Numeric)
  | fldcw (src : Address)
  | fnstcw (dst : Address)
  /-- To AX if no address is given. -/
  | fnstsw (dst : Option Address)
  | fldenv (layout : X87Layout) (src : Address)
  | fnstenv (layout : X87Layout) (dst : Address)
  | frstor (layout : X87Layout) (src : Address)
  | fnsave (layout : X87Layout) (dst : Address)
  | fninit | fnclex | fwait | feni | fdisi | fsetpm

end X86.Insn
