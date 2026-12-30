-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Insn.Simd.StrCompare
public import X86.Arith.Packed

/-! Comparison of integer lanes and strings. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

def setZeroCarry (zf cf : Bool) : Sem Unit :=
  setFlags fun f =>
    { f with zf, cf, pf := false, af := false, sf := false, of := false }

/-- ZF: no bit of `b` is in `a`. CF: every bit of `b` is in `a`. -/
def setTestFlags (a b : Bits n) : Sem Unit := setZeroCarry (a &&& b == 0#n) (a &&& b == b)

def compareLanes (predicate : IntPredicate) (lane : Size) (v : OrMmx (Packed Empty)) : Sem Unit :=
  v.run (Packed.operands Empty.elim lane) Shape.faultSuppression fun _ _ a b =>
    zipLanes lane.bits (fun x y => filled lane.bits (predicate.holds x y)) a b

def SimdCompare.run : SimdCompare → Sem Unit
  | .pcmpeq lane v => compareLanes .equal lane v
  | .pcmpgt lane v => compareLanes .greater lane v
  | .vpcmp predicate lane v => do  -- VPCMP VPTESTM VPTESTNM
    let (a, b) ← readPair (v.shape lane) v.left v.right
    writeBits (v.shape lane) v.dst fun i =>
      predicate.holds (a.lane lane.bits i) (b.lane lane.bits i)
  | .ptest form left right => do
    let (a, b) ← readPair (form.shape Empty.elim .b64) left right.source
    setTestFlags a b
  | .vtest lane length left right => do
    let (a, b) ← readPair (.whole .vex length.length lane.size) left right.source
    setTestFlags (signBits lane.bits a) (signBits lane.bits b)
  | .vpconflict lane v =>
    (v.operands id lane.size).run Shape.noFaultSuppression fun _ _ _ x =>
      conflicts lane.bits x
  | .vp2intersect lane length pair left right => do
    let (a, b) ← readPair (.whole .evex length lane.size) left right
    writeMask ⟨pair ++ 0#1⟩ (occursIn lane.bits a b)
    writeMask ⟨pair ++ 1#1⟩ (occursIn lane.bits b a)
  | .pcmpstr encoding left right control => control.run encoding left right

end X86.Insn
