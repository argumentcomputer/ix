-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.FloatLane
public import X86.Insn.Simd.Estimate

/-! Rounding, scaling, decomposition, selection, classification and estimates of floats. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- Whether the value of a lane is computed as if all exceptions were masked. -/
def FloatUnaryOp.asMasked : FloatUnaryOp → Sem Bool
  | .reduce _ => do
    let m := (← regs).mxcsr
    usuallyIf .reduceKeepsDenormal true
      (m.flushToZero && !m.masked.get .underflow && (← quirk .reduceAlwaysFlushes))
  | .round _ | .getexp | .getmant _ _ _ => pure false

def FloatUnaryOp.lane (op : FloatUnaryOp) (p : Precision) (asMasked : Bool) : LaneFn p :=
  fun c _ _ x => op.apply p.format (if asMasked then c.allMasked else c) x

def FloatBinaryOp.lane (op : FloatBinaryOp) (p : Precision) : LaneFn p :=
  fun c old x y => op.apply p.format c old x y

def twoToFour (t : FloatFormat) (x : Bits t.width) : Bool :=
  x.field t.fraction t.exponent == 2 ^ (t.exponent - 1)

/-- A power just above -512, or -4096 for doubles, scales a number from 2 to 4 to a quiet zero. -/
def losingUnderflow (p : Precision) (f : LaneFn p) : LaneFn p := fun c old x y =>
  let t := p.format
  let power := Ieee.unpack t c y
  let whole := Ieee.roundToMultiple .down (Ieee.one t) power
  if twoToFour t x && whole != power && whole == .finite true (2 ^ (t.exponent + 1) * Ieee.one t)
  then ⟨Ieee.pack t (Bits.msb x) 0, []⟩ else f c old x y

def FloatBinaryOp.laneOf (v : Operands) (lanes : List Nat) (encoded : Rounding) (p : Precision) :
    FloatBinaryOp → Sem (LaneFn p)
  | .scalef => do
    let m := (← regs).mxcsr
    let x ← readVec v.shape.bits v.left
    let near := (← activeAmong lanes v.shape.masking).any fun i =>
      twoToFour p.format (x.lane p.format.width i)
    if ← showsIf .scaleLosesUnderflow (m.denormalsAreZero && p.lane != .b16 && near) then do
      when m.flushToZero (maybe (raiseSimdExceptions [.inexact] encoded.neverFaulting))
      pure (losingUnderflow p (FloatBinaryOp.scalef.lane p))
    else pure (FloatBinaryOp.scalef.lane p)
  | op => pure (op.lane p)

def FloatBinaryOp.reporting (encoded : Rounding) : FloatBinaryOp → Sem Rounding
  | .fixupimm _ => do
    let unmasked := ![FloatException.invalid, .zeroDivide].all (← regs).mxcsr.masked.get
    pure (if ← showsIf .fixupNeverFaults unmasked then encoded.neverFaulting else encoded)
  | .scalef | .range _ _ | .minmax _ _ _ => pure encoded

/-- Any denormal becomes half the smallest normal number. -/
def belowNormal (t : FloatFormat) (x : Bits t.width) : Bits t.width :=
  if Ieee.subnormal t (Ieee.unpack t Mxcsr.initial x) then
    Ieee.pack t (Bits.msb x) (Ieee.smallestNormal t / 2)
  else x

def FloatUnaryOp.runPacked (v : Unary FloatSource) : FloatUnaryOp → Precision → Sem Unit
  | .getmant interval sign negatives, .bfloat16 =>
    let f := (FloatUnaryOp.getmant interval sign negatives).lane .bfloat16 false
    (v.operands FloatSource.source .b16).runBfloat16 .bf16DenormalScaled f fun _ old x y =>
      f Mxcsr.initial old x (belowNormal Ieee.bfloat16 y)
  | .reduce grid, .bfloat16 =>
    let f := (FloatUnaryOp.reduce grid).lane .bfloat16 false
    (v.operands FloatSource.source .b16).runBfloat16 .bf16InfinityInvalid f fun c old x y =>
      f c old x (if Ieee.isInfinity Ieee.bfloat16 y then Ieee.defaultNan Ieee.bfloat16 else y)
  | op, p => do v.run p (op.lane p (← op.asMasked))

def FloatBinaryOp.runPacked (v : Packed FloatSource) : FloatBinaryOp → Precision → Sem Unit
  | .scalef, .bfloat16 =>
    (v.operands FloatSource.source .b16).runBfloat16 .bf16ScaleKeepsNan
      (FloatBinaryOp.scalef.lane .bfloat16)
      fun c _ => Ieee.binary Ieee.bfloat16 c (timesPower Ieee.bfloat16)
  | op, p => do
    let x := v.operands FloatSource.source p.lane
    x.runLanes (← op.reporting v.rounding) p (← op.laneOf x x.shape.lanes v.rounding p)

def EstimateOp.runScalar (op : EstimateOp) (a : Accuracy) (v : Operands) : Sem Unit := do
  let x := (← readVec 128 v.left).splice 0 (← readScalar v.shape v.right)
  writeScalar v.shape v.dst (← estimateLanes op a [0] x)

def EstimateOp.runPacked (op : EstimateOp) (a : Accuracy) (v : Operands) : Sem Unit :=
  v.runWhole fun _ x => do estimateLanes op a (← activeLanes v.shape) x

def classify (p : Precision) (s : Shape) (dst : KReg) (classes : Byte) (x : Bits n) : Sem Unit := do
  let c := p.control (← regs).mxcsr
  let t := p.format
  writeBits s dst fun i =>
    i <ᵇ n / t.width && inClasses t classes (Ieee.unpack t c (x.lane t.width i))

def SimdMath.run : SimdMath → Sem Unit
  | .unaryScalar op p v => do v.run p.precision (op.lane p.precision (← op.asMasked))
  | .unaryPacked op p v => op.runPacked v p
  | .binaryScalar op p v => do
    let x := v.operands FloatScalar.source p.precision.lane
    x.runLowest (← op.reporting v.rounding) (·.left) p.precision
      (← op.laneOf x [0] v.rounding p.precision)
  | .binaryPacked op p v => op.runPacked v p
  | .estimateScalar op v => op.runScalar .coarse (v.operands Empty.elim .b32)  -- RCPSS RSQRTSS
  | .estimatePacked op v => op.runPacked .coarse (v.operands Empty.elim .b32)  -- RCPPS RSQRTPS
  | .fineEstimateScalar op p v =>
    op.runScalar (.fine p.precision) (v.operands VecMem.source p.precision.lane)
  | .fineEstimatePacked op p v => op.runPacked (.fine p) (v.operands id p.lane)
  | .fpclassScalar p mask dst src classes => do
    let s : Shape := ⟨.evex, .v128, p.precision.lane, merging mask⟩
    classify p.precision s dst classes (← readScalar s src.source)
  | .fpclassPacked p length mask dst src classes => do
    let s : Shape := ⟨.evex, length, p.lane, merging mask⟩
    classify p s dst classes (← readSource s s.bits src)

end X86.Insn
