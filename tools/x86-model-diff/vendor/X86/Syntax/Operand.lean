-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Regs
public import X86.Base.Size

/-! The syntax of operands: the places an instruction names. `add eax, [rbx + 4*rcx + 8]` has size
`b32`, a register operand and an `Address`. The types say what kind of thing a position accepts:
a `RegMem` is never a constant, and only a `Reg .b8` can be a high byte. The decoder says which
values have an encoding. Many have none, such as RSP as an index, a 16-bit address relative to
RIP, a multiplication of byte lanes and the SSE form of an AVX-512 operation. -/

@[expose] public section
namespace X86.Insn

/-! ## Addresses -/

inductive Scale | x1 | x2 | x4 | x8

def Scale.shift : Scale → Nat
  | .x1 => 0
  | .x2 => 1
  | .x4 => 2
  | .x8 => 3

structure Index where
  reg : Gpr
  scale : Scale

inductive AddrOrigin
  /-- The address of the next instruction. -/
  | rip
  | regs (base : Option Gpr) (index : Option Index)

/-- `origin + disp`, truncated to `addressSize`, as an offset in segment `seg`. -/
structure Address where
  seg : Seg
  origin : AddrOrigin
  disp : Bits 64
  addressSize : Size16Up

/-- One address per lane of `index` (vector SIB addressing). -/
structure Vsib where
  seg : Seg
  base : Option Gpr
  index : VReg
  scale : Scale
  disp : Bits 64
  addressSize : Size16Up

/-! ## Integer operands -/

/-- The second byte of RAX, RCX, RDX or RBX. -/
inductive HighByte | ah | ch | dh | bh

inductive Reg : Size → Type
  | low {sz : Size} (r : Gpr) : Reg sz
  | high (r : HighByte) : Reg .b8

inductive RegMem (sz : Size)
  | reg (r : Reg sz)
  | mem (a : Address)

inductive RegImm (sz : Size)
  | reg (r : Reg sz)
  | imm (v : Bits sz.bits)

inductive RegMemImm (sz : Size)
  | reg (r : Reg sz)
  | mem (a : Address)
  | imm (v : Bits sz.bits)

/-- Two operands, at most one of them in memory. -/
inductive TwoOperands (sz : Size)
  | reg (left : Reg sz) (right : RegMemImm sz)
  | mem (left : Address) (right : RegImm sz)

/-- The LOCK prefix makes the update of a memory destination one indivisible step. -/
inductive Lock | unlocked | locked
  deriving DecidableEq

/-- An operand that is read and then written. -/
inductive RmwDest (sz : Size)
  | reg (r : Reg sz)
  | mem (lock : Lock) (a : Address)

/-- A destination and a source, at most one of them in memory. -/
inductive RmwOperands (sz : Size)
  | reg (dst : Reg sz) (src : RegMemImm sz)
  | mem (lock : Lock) (dst : Address) (src : RegImm sz)

/-- A result replaces the first source, or goes `into` a register, whose other bits it clears (APX's
new data destination). -/
inductive Ndd (Same Sources : Type)
  | inPlace (operands : Same)
  | into (dst : Gpr) (operands : Sources)

inductive ShiftCount
  | cl
  | imm (k : Bits 8)

/-- Every segment register but CS. -/
inductive LoadableSeg | es | ss | ds | fs | gs

inductive ControlReg | cr0 | cr2 | cr3 | cr4 | cr8

inductive Rep | none | rep | repne
  deriving DecidableEq

/-- Below and above compare unsigned numbers; less and greater compare signed ones. In order: O, NO,
B, AE, E, NE, BE, A, S, NS, P, NP, L, GE, LE, G. -/
inductive Cond
  | overflow | noOverflow | below | aboveOrEqual | equal | notEqual | belowOrEqual | above
  | negative | nonNegative | parityEven | parityOdd | less | greaterOrEqual | lessOrEqual | greater

/-! ## Vector operands -/

/-- The three generations of vector encoding: SSE, AVX and AVX-512. -/
inductive Encoding | legacy | vex | evex
  deriving DecidableEq

inductive VexLength | v128 | v256

inductive Length | v128 | v256 | v512
  deriving DecidableEq

/-- The value of VEX.L or EVEX.L'L. -/
abbrev Length.code : Length → Nat
  | .v128 => 0
  | .v256 => 1
  | .v512 => 2

/-- A mask register that can select lanes: any but K0. -/
inductive Writemask | k1 | k2 | k3 | k4 | k5 | k6 | k7

/-- Lanes whose bit in `k` is clear keep their old value or become zero. -/
inductive Masking
  | none
  | merge (k : Writemask)
  | zero (k : Writemask)

/-- An encoding with its length. `Mask` is the masking the instruction accepts. -/
inductive VecForm (Mask : Type)
  | legacy
  | vex (length : VexLength)
  | evex (length : Length) (mask : Mask)

inductive VecMem
  | reg (v : VReg)
  | mem (a : Address)

inductive VecSource
  | reg (v : VReg)
  | mem (a : Address)
  /-- One lane read from memory and used in every lane. -/
  | broadcast (a : Address)

inductive Rounding
  /-- Round and report exceptions as MXCSR says. -/
  | mxcsr
  /-- Round as MXCSR says and suppress all exceptions. -/
  | sae
  /-- Round as MXCSR says and record exceptions as if all were masked. It has no encoding. -/
  | masked
  /-- Round by `mode` and report nothing. -/
  | static (mode : RoundMode)

/-- The last source of an AVX-512 floating-point instruction. Only a register sets rounding. -/
inductive FloatSource
  | reg (rounding : Rounding) (v : VReg)
  | mem (a : Address)
  | broadcast (a : Address)

inductive FloatScalar
  | reg (rounding : Rounding) (v : VReg)
  | mem (a : Address)

/-! In the shapes below `Last` is the last source of the EVEX form, `length` is that of the widest
operand, and `dst` may also be read. A shape applied to `Empty` has no EVEX form. -/

/-- One source. -/
inductive Unary (Last : Type)
  | legacy (dst : VReg) (src : VecMem)
  | vex (length : VexLength) (dst : VReg) (src : VecMem)
  | evex (length : Length) (masking : Masking) (dst : VReg) (src : Last)

/-- Two sources. In SSE `dst` is also the left source. -/
inductive Packed (Last : Type)
  | legacy (dst : VReg) (right : VecMem)
  | vex (length : VexLength) (dst left : VReg) (right : VecMem)
  | evex (length : Length) (masking : Masking) (dst left : VReg) (right : Last)

/-- Two sources, for instructions that take no mask. -/
inductive Unmasked
  | legacy (dst : VReg) (right : VecMem)
  | vex (length : VexLength) (dst left : VReg) (right : VecMem)
  | evex (length : Length) (dst left : VReg) (right : VecMem)

/-- An operation on the lowest lane; the other lanes come from `left`. -/
inductive Scalar (Last : Type)
  | legacy (dst : VReg) (right : VecMem)
  | vex (dst left : VReg) (right : VecMem)
  | evex (masking : Masking) (dst left : VReg) (right : Last)

/-- The lowest lane as a source, when the result does not go to a vector. -/
inductive ScalarSource
  | legacy (src : VecMem)
  | vex (src : VecMem)
  | evex (src : FloatScalar)

/-- A vector source with a destination in a register or memory. -/
inductive VecDest
  | reg (form : VecForm Masking) (dst src : VReg)
  | mem (form : VecForm (Option Writemask)) (dst : Address) (src : VReg)

/-- A result of one bit per lane; lanes outside `mask` give zero. -/
structure MaskOperands (Last : Type) where
  length : Length
  mask : Option Writemask
  dst : KReg
  left : VReg
  right : Last

/-- The encoding of an instruction on one lane. -/
inductive ScalarForm (Mask : Type)
  | legacy
  | vex
  | evex (mask : Mask)

/-- A source put into part of a 128-bit vector; the rest comes from `left`. -/
inductive Merged (Mask Source : Type)
  | legacy (dst : VReg) (src : Source)
  | vex (dst left : VReg) (src : Source)
  | evex (mask : Mask) (dst left : VReg) (src : Source)

/-- The integer side of a vector move. A write to a register clears its other bits. -/
inductive GprMem
  | reg (r : Gpr)
  | mem (a : Address)
  /-- RSP, written as usual but possibly read as any value. AMD erratum 1513. -/
  | anyRsp

inductive MmxMem
  | reg (m : MReg)
  | mem (a : Address)

/-- Operands of an instruction that also has a 64-bit MMX form. -/
inductive OrMmx (Operands : Type)
  | mmx (dst : MReg) (src : MmxMem)
  | vec (operands : Operands)

/-- The low or high half of a value, or the end that a bit scan starts from. -/
inductive Half | low | high

/-- An aligned move faults unless its address is a multiple of its size. -/
inductive Alignment | unaligned | aligned
  deriving DecidableEq

end X86.Insn
