-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Syntax.Simd
public import X86.Arith.Packed
public import X86.Syntax.LaneSize

/-! Integer arithmetic and logic on lanes. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- Inactive words of memory are not read, except under `wordShiftReadsAll`. -/
def Shifted.source : Shifted → Size16Up → Sem (Shape → Shape)
  | .evex _ (.merge _) _ (.mem _), .b16 | .evex _ (.zero _) _ (.mem _), .b16 => do
    pure (if ← shows .wordShiftReadsAll then Shape.noFaultSuppression else Shape.faultSuppression)
  | _, _ => pure Shape.faultSuppression

/-- A shift count is 128 bits at every vector length, and is read whatever the mask. -/
def Shape.mem128 (s : Shape) : Shape := { s.noFaultSuppression with length := .v128 }

/-- `f` takes a lane of the old destination and of each source. -/
def runTernary (lane : Size) (v : Packed VecSource)
    (f : (old left right : Bits lane.bits) → Bits lane.bits) : Sem Unit :=
  (v.operands id lane).run Shape.faultSuppression fun _ => zipLanes3 lane.bits f

def SimdInt.run : SimdInt → Sem Unit
  | .binary op lane v =>
    v.run (Packed.operands id lane) Shape.faultSuppression fun _ _ =>
      zipLanes lane.bits fun a b => op.apply a b
  | .floatLogic op p v =>
    (v.operands id p.precision.lane).run Shape.faultSuppression fun _ _ =>
      zipLanes p.precision.lane.bits fun a b => op.packedOp.apply a b
  | .unary op lane v =>
    v.run (Unary.operands id lane) Shape.faultSuppression fun _ _ _ =>
      mapLanes lane.bits fun a => op.apply a
  | .horizontal pair v =>
    v.run (Packed.operands Empty.elim pair.lane) Shape.faultSuppression fun n _ =>
      zipLanes (blockBits n) (pairwise pair.lane.bits fun a b => pair.op.apply a b)
  | .shift op lane (.vec (.legacy dst (.mem a))) =>  -- PSLLW PSRLD PSRAW and so on
    runOnLowHalf dst a (shiftLanes op lane.size)
  | .shift op lane v =>
    v.run (Packed.operands VecMem.source lane.size) Shape.mem128 fun _ _ => shiftLanes op lane.size
  | .shiftImm op lane v count => do  -- the same by an immediate, VPROLD VPRORQ
    v.embed.run (Unary.operands id lane.size) (← v.source lane) fun _ _ _ =>
      mapLanes lane.bits fun a => op.apply a count.toNat
  | .doubleShift direction lane v =>  -- VPSHLDV VPSHRDV
    runTernary lane.size v fun a b count => direction.shiftIn a b (count.toNat % lane.bits)
  | .doubleShiftImm direction lane v count =>  -- VPSHLD VPSHRD
    runTernary lane.size v fun _ a b => direction.shiftIn a b (count.toNat % lane.bits)
  | .pmadd op v =>
    v.run (Packed.operands VecMem.source op.lane) Shape.noFaultSuppression fun _ _ =>
      zipLanes op.lane.bits fun a b => op.apply a b
  | .psadbw v =>
    v.run Unmasked.operands Shape.faultSuppression fun _ _ => zipLanes 64 (byteDistance 64)
  | .slidingSum op v control =>
    (v.operands VecMem.source .b16).run Shape.noFaultSuppression fun n _ x y =>
      Bits.ofLanes n 128 fun i => op.apply control i (x.lane 128 i) (y.lane 128 i)
  | .vpdp element left right overflow v =>
    runTernary .b32 v fun old a b =>
      overflow.add (left.times right) old (dotProduct element.size.bits left right a b)
  | .vpmadd52 half v =>
    runTernary .b64 v fun old a b => old + Bits.zext 64 ((product52 a b).lane 52 half.index)
  | .vbmac sum v => v.operands.run Shape.faultSuppression fun _ => zipLanes3 256 sum.multiplyAdd
  | .vpternlog lane v table =>
    runTernary lane.size v (zipLanes3 1 fun a b c => table.slice (Bits.toNat (a ++ b ++ c)) 1)
  | .phminposuw encoding dst src => runAt encoding .v128 dst dst src fun _ _ => minimumWord

end X86.Insn
