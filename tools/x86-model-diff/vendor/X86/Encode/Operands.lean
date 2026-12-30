-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Address
public import X86.Decode.Line

/-! What operands put in the fields of an instruction. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

inductive RegField
  | gpr (n : Nat)
  /-- SPL, BPL, SIL and DIL need REX; AH, CH, DH and BH exclude it. -/
  | withRex (n : Nat)
  | noRex (n : Nat)
  | vec (n : Nat)
  /-- A number written as is, with no further rule. -/
  | plain (n : Nat)

inductive RmField
  | inOpcode (r : RegField)
  | reg (r : RegField)
  | mem (origin : AddrOrigin) (disp : Bits 64) (sib : Bool)
  | vsib (base : Option Gpr) (index : Nat) (scale : Scale) (disp : Bits 64)

/-- What an operand asks of the rest of the instruction. -/
inductive Need
  | holds (c : When)
  | fails (c : When)
  | either (c d : When)
  | encoding (e : Encoding)
  | notEncoding (e : Encoding)
  /-- The MMX form of an opcode that also has an SSE form. The MMX form has no prefix. -/
  | mmx | notMmx
  | noRounding | tracked
  /-- The operand cannot be written. -/
  | impossible

structure Operands where
  /-- The size that prefix 66 selects. -/
  size : Option Size16To32
  addressSize : Option Size16Up
  seg : Option Seg
  rep : Option Rep
  /-- Added to the opcode. -/
  low : Nat
  (reg vvvv : Option RegField)
  rm : Option RmField
  length : Option Length
  rounding : Option Rounding
  mask : Option (Bits 3)
  (w lock noTrack zeroing broadcast nd : Bool)
  /-- The bits of opcode and ModRM that an x87 instruction records. -/
  recorded : Option (Bits 11)
  imm : List Byte
  needs : List Need

def blank : Operands :=
  { size := none, addressSize := none, seg := none, rep := none, low := 0, reg := none,
    vvvv := none, rm := none, length := none, rounding := none, mask := none, w := false,
    lock := false, noTrack := false, zeroing := false, broadcast := false, nd := false,
    recorded := none, imm := [], needs := [] }

/-- If both set an optional field, the first wins. -/
def Operands.merge (a b : Operands) : Operands :=
  { size := a.size.or b.size, addressSize := a.addressSize.or b.addressSize, seg := a.seg.or b.seg,
    rep := a.rep.or b.rep, low := a.low + b.low, reg := a.reg.or b.reg, vvvv := a.vvvv.or b.vvvv,
    rm := a.rm.or b.rm, length := a.length.or b.length, rounding := a.rounding.or b.rounding,
    mask := a.mask.or b.mask, w := a.w || b.w, lock := a.lock || b.lock,
    noTrack := a.noTrack || b.noTrack, zeroing := a.zeroing || b.zeroing,
    broadcast := a.broadcast || b.broadcast, nd := a.nd || b.nd,
    recorded := a.recorded.or b.recorded, imm := a.imm ++ b.imm, needs := a.needs ++ b.needs }

def join (parts : List Operands) : Operands := parts.foldr Operands.merge blank

def RegField.number : RegField → Nat
  | .gpr n | .withRex n | .noRex n | .vec n | .plain n => n

def RegField.needsRex : RegField → Bool
  | .withRex _ => true
  | _ => false

def RegField.fits (d : Dialect) (h : Head) : RegField → Bool
  | .gpr n => n <ᵇ 16 || d.apx
  | .withRex _ => h.rex
  | .noRex _ => !h.rex
  | .vec n => n <ᵇ 16 || h.encoding == .evex
  | .plain _ => true

def RmField.register : RmField → RegField
  | .inOpcode r | .reg r => r
  | _ => .plain 0

def RmField.isRegister : RmField → Bool
  | .reg _ => true
  | _ => false

def RmField.isMemory : RmField → Bool
  | .mem .. | .vsib .. => true
  | _ => false

def RmField.base : RmField → Option Gpr
  | .mem origin _ _ => baseOf origin
  | .vsib base _ _ _ => base
  | _ => none

/-- The number whose upper bits are B3 and B4. -/
def RmField.baseNumber : RmField → Nat
  | .reg (.vec n) => n % 16
  | .inOpcode r | .reg r => r.number
  | rm => (rm.base.map Gpr.number).getD 0

/-- The number whose upper bits are X3 and X4. X3 is the fifth bit of a vector register. -/
def RmField.indexNumber : RmField → Nat
  | .reg (.vec n) => n / 16 * 8
  | .mem origin _ _ => ((indexOf origin).map Gpr.number).getD 0
  | .vsib _ index _ _ => index % 16
  | _ => 0

/-- EVEX keeps the fifth bit of a VSIB index where it keeps that of `vvvv`. -/
def RmField.vectorIndex : RmField → Option RegField
  | .vsib _ index _ _ => some (.vec (index / 16 * 16))
  | _ => none

end X86.Encode
