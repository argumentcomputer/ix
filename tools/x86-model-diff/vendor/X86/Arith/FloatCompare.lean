-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Ieee
public import X86.Syntax.Simd

/-! Formats by name, and what a comparison raises and sets. -/

@[expose] public section
namespace X86
namespace Insn

abbrev Precision.format : Precision → FloatFormat
  | .half => Ieee.half
  | .single => Ieee.single
  | .double => Ieee.double
  | .bfloat16 => Ieee.bfloat16

def CompareKind.invalidOn : CompareKind → FloatValue → Bool
  | .quiet => Ieee.isSignaling
  | .signaling => Ieee.isNan

/-- The exceptions of comparing `a` with `b`. -/
def CompareKind.raises (kind : CompareKind) (t : FloatFormat) (a b : FloatValue) :
    List FloatException :=
  if Ieee.isNan a || Ieee.isNan b then Ieee.raisedIf (kind.invalidOn a || kind.invalidOn b) .invalid
  else Ieee.raisedIf (Ieee.subnormal t a || Ieee.subnormal t b) .denormal

/-- `x` if it compares to `y` as `wanted`, and otherwise `y`, even if that is a NaN. -/
def pickFloat (wanted : FloatOrder) (t : FloatFormat) (c : Mxcsr) (x y : Bits t.width) :
    FloatResult t.width :=
  let a := Ieee.unpack t c x
  let b := Ieee.unpack t c y
  ⟨Ieee.asRead t c (if Ieee.compare a b == wanted then x else y),
   CompareKind.signaling.raises t a b⟩

def FloatPredicate.answer (q : FloatPredicate) : FloatOrder → Bool
  | .less => q.less
  | .equal => q.equal
  | .greater => q.greater
  | .unordered => q.unordered

def FloatPredicate.bit (q : FloatPredicate) (t : FloatFormat) (c : Mxcsr) (x y : Bits t.width) :
    FloatResult 1 :=
  let a := Ieee.unpack t c x
  let b := Ieee.unpack t c y
  ⟨Bits.ofBool 1 (q.answer (Ieee.compare a b)), q.kind.raises t a b⟩

end Insn

def FloatOrder.flags (order : FloatOrder) (f : Flags) : Flags :=
  let nan := order == .unordered
  { f with cf := nan || order == .less, pf := nan, zf := nan || order == .equal
           af := false, sf := false, of := false }

/-- Unsigned conditions test for greater and signed ones for less; both fail on a NaN. -/
def FloatOrder.extendedFlags (order : FloatOrder) (f : Flags) : Flags :=
  { order.flags f with
    zf := order == .equal, of := order != .greater, sf := order == .equal || order == .unordered }

end X86
