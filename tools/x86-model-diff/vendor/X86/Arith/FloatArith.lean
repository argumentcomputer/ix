-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.FloatCompare

/-! Floating-point arithmetic on one lane, under the controls in MXCSR. -/

@[expose] public section
namespace X86.Insn

/-- MXCSR as one instruction sees it. -/
def Rounding.apply (m : Mxcsr) : Rounding → Mxcsr
  | .mxcsr => m
  | .sae | .masked => m.allMasked
  | .static mode => { m.allMasked with mode := mode }

def Rounding.neverFaulting : Rounding → Rounding
  | .mxcsr => .masked
  | rounding => rounding

/-- Half precision ignores the two denormal switches, and bfloat16 all of MXCSR. -/
def Precision.control (m : Mxcsr) : Precision → Mxcsr
  | .half => { m with denormalsAreZero := false, flushToZero := false }
  | .bfloat16 => Mxcsr.flushing
  | .single | .double => m

def Precision.rounding (encoded : Rounding) : Precision → Rounding
  | .bfloat16 => .sae
  | .half | .single | .double => encoded

/-- One lane of the result from the same lane of the old destination and the two sources. -/
abbrev LaneFn (p : Precision) :=
  Mxcsr → (old left right : Bits p.format.width) → FloatResult p.format.width

/-- Flush a result that is tiny before rounding. -/
def flushedEarly (f : LaneFn .bfloat16) : LaneFn .bfloat16 := fun c old x y =>
  let truncated := f { c with mode := .towardZero } old x y
  if truncated.raised.contains .underflow then truncated else f c old x y

def FloatOp.apply (p : Precision) : FloatOp → LaneFn p
  | .add => fun c _ => Ieee.binary p.format c (Ieee.add c.mode)
  | .sub => fun c _ => Ieee.binary p.format c (Ieee.sub c.mode)
  | .mul => fun c _ => Ieee.binary p.format c (Ieee.mul p.format)
  | .div => fun c _ => Ieee.binary p.format c (Ieee.div p.format)
  | .min => fun c _ => pickFloat .less p.format c
  | .max => fun c _ => pickFloat .greater p.format c

def squareRoot (p : Precision) : LaneFn p := fun c _ _ => Ieee.unary p.format c (Ieee.sqrt p.format)

def HorizontalOp.op : HorizontalOp → FloatOp
  | .hadd => .add
  | .hsub => .sub

def AlternatingOp.inLane (i : Nat) : AlternatingOp → FmaOp
  | .fmaddsub => if i % 2 == 0 then .fmsub else .fmadd
  | .fmsubadd => if i % 2 == 0 then .fmadd else .fmsub

def FmaOp.exact (t : FloatFormat) (mode : RoundMode) (a b term : FloatValue) : FmaOp → ExactResult
  | .fmadd => Ieee.mulAdd t mode a b term
  | .fmsub => Ieee.mulAdd t mode a b (Ieee.negate term)
  | .fnmadd => Ieee.mulAdd t mode (Ieee.negate a) b term
  | .fnmsub => Ieee.mulAdd t mode (Ieee.negate a) b (Ieee.negate term)

/-- The order of the operands decides which NaN wins. SDM 1 14.5.2. -/
def FmaOp.apply (op : FmaOp) (t : FloatFormat) (c : Mxcsr) (x y term : Bits t.width) :
    FloatResult t.width :=
  Ieee.ternary t c (fun a b z => op.exact t c.mode a b z) x y term

def FmaOrder.apply (op : FmaOp) (p : Precision) : FmaOrder → LaneFn p
  | .o132 => fun c dst left right => op.apply p.format c dst right left
  | .o213 => fun c dst left right => op.apply p.format c left dst right
  | .o231 => fun c dst left right => op.apply p.format c left right dst

/-- The first of two rounded steps multiplies by the real part of the right source. -/
def ComplexOp.byReal (c : Mxcsr) (old x y : Bits 16) : ComplexOp → FloatResult 16
  | .vfmulc | .vfcmulc => FloatOp.mul.apply .half c old x y
  | .vfmaddc | .vfcmaddc => FmaOp.fmadd.apply Ieee.half c x y old

/-- The part of the result from which the second step subtracts. -/
def ComplexOp.subtractingPart : ComplexOp → Nat
  | .vfmulc | .vfmaddc => 0
  | .vfcmulc | .vfcmaddc => 1

def ComplexOp.part (op : ComplexOp) (c : Mxcsr) (old x y : Bits 32) (i : Nat) : FloatResult 16 :=
  let first := op.byReal c (old.lane 16 i) (x.lane 16 i) (y.lane 16 0)
  let step := if i == op.subtractingPart then FmaOp.fnmadd else FmaOp.fmadd
  let second := step.apply Ieee.half c (x.lane 16 (1 - i)) (y.lane 16 1) first.value
  ⟨second.value, first.raised ++ second.raised⟩

/-- A complex number is two 16-bit floats in a 32-bit lane. -/
def ComplexOp.apply (op : ComplexOp) : LaneFn .single := fun c old x y =>
  let parts := [0, 1].map (op.part (Precision.half.control c) old x y)
  ⟨Bits.ofList 32 (parts.map (·.value)), parts.flatMap (·.raised)⟩

def FloatPredicate.apply (q : FloatPredicate) (p : Precision) : LaneFn p := fun c _ x y =>
  let r := q.bit p.format c x y
  ⟨r.value.sext p.format.width, r.raised⟩

end X86.Insn
