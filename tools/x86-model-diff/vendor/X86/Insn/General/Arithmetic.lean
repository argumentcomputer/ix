-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.General.FlagChange
public import X86.Insn.General.Decimal

/-! Binary and decimal arithmetic, logic and comparison. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat} {size : Size}

def logicFlags (x : Bits n) : FlagChange :=
  .leaving (fun f => { resultFlags x f with cf := false, of := false }) [.af] .logic [x]

def AluOp.flags (a b x : Bits n) : AluOp → FlagChange
  | .add => .exact (addFlags a b x)
  | .sub => .exact (subFlags a b x)
  | .and | .or | .xor => logicFlags x

def comparePair (p : TwoOperands size) : Sem Unit := do
  let a ← p.left.read
  let b ← p.readRight
  setFlags (compareFlags a b)

def testPair (left : RegMem size) (right : RegImm size) : Sem Unit := do
  (logicFlags ((← left.read) &&& (← right.read))).write

/-- The operands are read even if the condition fails. APX 3.1.3.2.1. -/
def Guard.over (g : Guard) (comparison : Sem Unit) : Sem Unit := do
  let holds := g.cond.holds (← regs).flags
  comparison
  when (!holds) (setFlags fun f =>
    { f with of := g.of, sf := g.sf, zf := g.zf, cf := g.cf, pf := g.cf, af := false })

def productFlags (u : ChipResult) (a b : Bits n) (overflows : Bool) : FlagChange :=
  .leaving (fun f => { f with cf := overflows, of := overflows })
    [.pf, .af, .zf, .sf] u [a, b]

def lowProduct (effect : FlagEffect) (a b : Bits n) : Sem (Bits n) := do
  let product := Sign.signed.product a b
  effect.write (productFlags .imul a b (Sign.signed.overflows n product))
  pure (Bits.slice product 0 n)

/-- The upper half of a product or dividend. -/
def upperHalf : (size : Size) → Reg size
  | .b8 => .high .ah
  | _ => .low .rdx

def Arithmetic.run : Arithmetic → Sem Unit
  | .alu op _ operands effect => do
    let b ← operands.readSource
    operands.dest.modifyWithFlags (fun a => op.apply a b) fun a x => effect.write (op.flags a b x)
  | .withCarry op _ operands => do
    let carry := (← regs).flags.cf
    let b ← operands.readSource
    let a ← operands.dest.modify fun a => op.apply carry a b
    setFlags fun f => op.flags a b (op.apply carry a b) f
  | .adx op size dst src => do
    let flags := (← regs).flags
    let a ← readGpr size.size dst.left
    let b ← src.read
    let x := CarryOp.adc.apply (op.read flags) a b
    dst.write size.size x
    setFlag op.flag (addFlags a b x flags).cf
  | .unary op _ dst effect =>
    dst.modifyWithFlags (fun a => op.apply a) fun a x =>
      effect.write (.exact fun f => op.flags a x f)
  | .not _ dst => void (dst.modify fun a => ~~~a)
  | .cmp _ p => comparePair p
  | .test _ left right => testPair left right
  | .ccmp guard _ p => guard.over (comparePair p)
  | .ctest guard _ left right => guard.over (testPair left right)
  | .mul sign size src effect => do  -- MUL IMUL
    let a ← readGpr size .rax
    let b ← src.read
    let product := sign.product a b
    writeGpr size .rax (Bits.slice product 0 size.bits)
    writeReg (upperHalf size) (Bits.slice product size.bits size.bits)
    effect.write (productFlags (sign.pick .mul .imul) a b (sign.overflows size.bits product))
  | .imul size dst src effect => do
    dst.write size.size (← lowProduct effect (← readGpr size.size dst.left) (← src.read))
  | .imulImm size dst src factor effect => do
    writeGpr size.size dst (← lowProduct effect (← src.read) factor)
  | .imulzu dst src factor effect => do writeGprZx dst (← lowProduct effect (← src.read) factor)
  | .mulx size high low src => do
    let product := Sign.unsigned.product (← readGpr size.size .rdx) (← src.read)
    writeGprPair size.size high low product
  | .div sign size src effect => do  -- DIV IDIV
    let a := (← readReg (upperHalf size)) ++ (← readGpr size .rax)
    let b ← src.read
    let dividend := sign.magnitude (2 * size.bits + 1) a
    let divisor := sign.magnitude (2 * size.bits + 1) b
    let quotient := negateIf (sign.negative a != sign.negative b) (dividend / divisor)
    let remainder := negateIf (sign.negative a) (dividend % divisor)
    raiseIf (b.toNat == 0 || sign.overflows size.bits quotient) .divideError
    writeGpr size .rax (Bits.zext size.bits quotient)
    writeReg (upperHalf size) (Bits.zext size.bits remainder)
    effect.write (undefinedFlags (sign.pick .div .idiv) [a, Bits.zext (size.bits + size.bits) b])
  | .asciiAdjust result => do  -- AAA AAS
    let old ← readGpr .b16 .rax
    let carry ← result.carries
    writeGpr .b16 .rax ((← result.digits carry) &&& 0xFF0F#16)
    setFlags fun f => { f with cf := carry, af := carry }
    undefine (result.pick .aaa .aas) [old] [.pf, .zf, .sf, .of]
  | .decimalAdjust result => do  -- DAA DAS
    let a ← readGpr .b8 .rax
    let low ← lowDigitCarries
    let high := 0x99 <ᵇ a.toNat || (← regs).flags.cf
    let correction := (if low then 0x06#9 else 0#9) + (if high then 0x60#9 else 0#9)
    let x := result.apply (Bits.zext 9 a) correction
    writeGpr .b8 .rax (Bits.zext 8 x)
    setFlags fun f => { resultFlags (Bits.zext 8 x) f with cf := high || Bits.msb x, af := low }
    undefine (result.pick .daa .das) [a] [.of]
  | .aam base => do
    let a ← readGpr .b8 .rax
    raiseIf (base == 0#8) .divideError
    setDigits .aam base (a / base) (a % base)
  | .aad base => do setDigits .aad base 0#8 ((← readReg (.high .ah)) * base + (← readGpr .b8 .rax))

end X86.Insn
