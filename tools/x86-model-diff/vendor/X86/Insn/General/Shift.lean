-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.General.FlagChange

/-! Shifts and rotates. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat} {size : Size}

/-- CF and OF after a shift or rotate of `a` to `x` by a count other than zero. -/
def movedFlags (a x : Bits n) (carry : Bool) (f : Flags) : Flags :=
  { f with cf := carry, of := Bits.msb a != Bits.msb x }

def rotateFlags (u : ChipResult) (a x : Bits n) (k : Nat) (carry : Bool) : FlagChange :=
  if k == 1 then .exact (movedFlags a x carry)
  else .leaving (movedFlags a x carry) [.of] u [a, x, Bits.ofNat n k]

/-- AF is undefined, and so are CF and OF if said so. OF is defined for a count of one. -/
def shiftFlags (u : ChipResult) (a x : Bits n) (k : Nat) (carry : Bool)
    (freeCarry freeOverflow : Bool) : FlagChange :=
  let cf := if freeCarry then [Flag.cf] else []
  let of := if freeOverflow && k != 1 then [Flag.of] else []
  .leaving (fun f => resultFlags x (movedFlags a x carry f)) (.af :: cf ++ of) u
    [a, x, Bits.ofNat n k]

/-- Whether the processor leaves one more flag undefined: CF after a long shift, OF after SAR. -/
def ShiftOp.loose (n k : Nat) : ShiftOp → Sem Bool
  | .rol | .ror => pure false
  | .shl | .shr => do return n ≤ᵇ k && (← quirk .longShiftFreesCarry)
  | .sar => shows .sarFreesOverflow

/-- A `direct` shift is of a register by a constant. -/
def ShiftOp.flags (a x : Bits n) (k : Nat) (carry direct loose : Bool) : ShiftOp → FlagChange
  | .rol => rotateFlags (if direct then .rolImm else .rol) a x k carry
  | .ror => rotateFlags (if direct then .rorImm else .ror) a x k carry
  | .shl => shiftFlags .shl a x k carry loose true
  | .shr => shiftFlags .shr a x k carry loose true
  | .sar => shiftFlags .sar a x k carry false loose

def ShiftCount.masked (count : ShiftCount) (size : Size) : Sem Nat := do
  pure (Bits.field (← count.read) 0 (countBits size))

def ShiftCount.isDirect : ShiftCount → Ndd (RegMem size) (RegMem size) → Bool
  | .imm _, .inPlace (.reg _) | .imm _, .into _ (.reg _) => true
  | _, _ => false

def ShiftCount.isConstant : ShiftCount → Bool
  | .imm _ => true
  | .cl => false

/-- Apply `f`, a shift by `k`, and return the old value. -/
def shiftBy (k : Nat) (f : Bits size.bits → Bits size.bits) :
    Ndd (RegMem size) (RegMem size) → Sem (Bits size.bits)
  | .inPlace (.mem a) => do
    let skips ← showsIf .shiftByZeroSkipsStore (k == 0)
    if skips then readMem size a else modifyMem .unlocked a f
  | dst => dst.unlocked.modify f

/-- Apply `f`, a shift by `k`, and set the flags from the old and new values. -/
def shiftWithFlags (count : ShiftCount) (k : Nat) (f : Bits size.bits → Bits size.bits)
    (dst : Ndd (RegMem size) (RegMem size)) (flags : (old new : Bits size.bits) → Sem Unit) :
    Sem Unit := do
  when (k != 0 && count.isConstant) (dst.unlocked.flagsFirst fun a => flags a (f a))
  let a ← shiftBy k f dst
  when (k != 0) (flags a (f a))

/-- Leave the result and the flags undefined. -/
def shiftTooFar (effect : FlagEffect) (direction : Direction) (fill : Bits size.bits)
    (count : ShiftCount) (k : Nat) (dst : Ndd (RegMem size) (RegMem size)) : Sem Unit := do
  let f ← undefinedResult (direction.pick .longShld .longShrd) size.bits
  shiftWithFlags count k (fun a => f [a.toNat, fill.toNat, k]) dst fun a _ =>
    effect.write (undefinedFlags (direction.pick .shld .shrd) [a, fill, Bits.ofNat size.bits k])

def Shift.run : Shift → Sem Unit
  | .shift op size dst count effect => do
    let k ← count.masked size
    shiftWithFlags count k (fun a => op.apply a k) dst fun a x => do
      effect.write (op.flags a x k (op.carry a x k) (count.isDirect dst) (← op.loose size.bits k))
  | .doubleShift direction size dst fill count effect => do  -- SHLD SHRD
    let k ← count.masked size.size
    let b ← readGpr size.size fill
    if size.bits <ᵇ k then shiftTooFar effect direction b count k dst else
      shiftWithFlags count k (fun a => direction.shiftIn a b k) dst fun a x => effect.write
        (shiftFlags (direction.pick .shld .shrd) a x k (direction.lastOut a k) false true)
  | .carryRotate direction size dst count => do  -- RCL RCR
    let k ← count.masked size
    let carry := (← regs).flags.cf
    let a ← shiftBy k (fun a => Bits.zext size.bits (direction.rotateWithCarry carry a k)) dst
    let x := direction.rotateWithCarry carry a k
    when (k != 0)
      (rotateFlags (direction.pick .rcl .rcr) a (Bits.zext size.bits x) k (Bits.msb x)).write
  | .shiftx plain size dst src count => do  -- SHLX SHRX SARX
    let k := Bits.field (← gpr count) 0 (countBits size.size)
    writeGpr size.size dst (plain.op.apply (← src.read) k)
  | .rorx size dst src count => do
    writeGpr size.size dst (ShiftOp.ror.apply (← src.read) count.toNat)

end X86.Insn
