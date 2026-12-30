-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Convert
public import X86.Arith.Shuffle
public import X86.Insn.Simd.FloatEnv
public import X86.Insn.Simd.SimdInt

/-! Floating-point arithmetic and comparison on vector registers. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- One lanewise operation that reports its own exceptions. -/
def reportStage (t : FloatFormat) (f : Mxcsr → Bits t.width → Bits t.width → FloatResult t.width)
    (x y : Bits n) : Sem (Bits n) :=
  computeLanes .mxcsr (List.range (n / t.width)) x fun c i =>
    f c (x.lane t.width i) (y.lane t.width i)

/-- Each lane becomes the sum of itself and the lane at distance `d`, the lower one first. -/
def addPartners (t : FloatFormat) (d : Nat) (x : Bits n) : Sem (Bits n) :=
  reportStage t (fun c => Ieee.binary t c (Ieee.add c.mode))
    (Bits.ofLanes n t.width fun i => x.lane t.width (min i (i ^^^ d)))
    (Bits.ofLanes n t.width fun i => x.lane t.width (max i (i ^^^ d)))

/-- A NaN in lane `i` of `sums` may be any NaN of the same 128 bits of `terms`. -/
def anyNan (t : FloatFormat) (terms : List (Bits n)) (sums : Bits n) (i : Nat) :
    Sem (Bits t.width) :=
  let isNan := fun x => Ieee.isNan (Ieee.unpack t Mxcsr.initial x)
  let count := 128 / t.width
  let block := terms.flatMap fun x => (List.range' (i / count * count) count).map (x.lane t.width)
  let sum := sums.lane t.width i
  if !isNan sum then pure sum else do
    let x := (← undefinedResult .dotNan t.width) (i % count :: block.map Bits.toNat)
    pure (if isNan x && block.contains x then x else sum)

/-- Every product and sum is rounded, and each stage can fault. SDM 1 12.8.4. -/
def innerProduct (t : FloatFormat) (x y : Bits n) : Sem (Bits n) := do
  let products ← reportStage t (fun c => Ieee.binary t c (Ieee.mul t)) x y
  whenShownIf .vdppsHalvesApart (n == 256) do
    void (addPartners t 2 (← addPartners t 1 (products.lane 128 (← anyOf 0 [1]))))
  let pairs ← addPartners t 1 products
  let sums ← if t.width == 64 then pure pairs else addPartners t 2 pairs
  if ← quirk .dotProductLowestNan then pure sums
  else do
    let lanes ← Sem.mapM (anyNan t [products, pairs] sums) (List.range (n / t.width))
    pure (Bits.ofList n lanes)

/-- Add the product of element `i` of two pairs. -/
def addProduct (format : Format16) (a b : Bits 32) (i : Nat) (sum : Bits 32) : Bits 32 :=
  let element := fun (pair : Bits 32) => format.toSingle (pair.lane 16 i)
  Ieee.flushedMulAdd (element a) (element b) sum

/-- Compare the lanes of the low `n` bits. -/
def compareToMask (q : FloatPredicate) (p : Precision) (encoded : Rounding)
    (mask : Option Writemask) (dst : KReg) (left : VReg) (right : Sem (Bits n)) : Sem Unit := do
  let w := p.format.width
  let x ← readVec n left
  let y ← right
  let lanes ← activeAmong (List.range (n / w)) (merging mask)
  writeMask dst (← computeLanes (p.rounding encoded) lanes 0#64 fun c i =>
    q.bit p.format (p.control c) (x.lane w i) (y.lane w i))

def compareLowest (kind : CompareKind) (p : Precision) (left : VReg) (right : ScalarSource) :
    Sem FloatOrder := do
  let s := right.shape p.lane
  let c := p.control (← regs).mxcsr
  let a := Ieee.unpack p.format c (← readVec p.format.width left)
  let b := Ieee.unpack p.format c (Bits.zext p.format.width (← readScalar s right.source))
  raiseSimdExceptions (kind.raises p.format a b) (p.rounding right.rounding)
  pure (Ieee.compare a b)

def SimdFloat.run : SimdFloat → Sem Unit
  | .scalar op p v => v.run p.precision (op.apply p.precision)
  | .packed op p v => v.run p (op.apply p)
  | .sqrtScalar p v => v.run p.precision (squareRoot p.precision)
  | .sqrtPacked p v => v.run p (squareRoot p)
  | .fmaScalar op order p v =>
    (v.operands FloatScalar.source p.precision.lane).runLowest v.rounding (·.dst) p.precision
      (order.apply op p.precision)
  | .fmaPacked op order p v => v.run p (order.apply op p)  -- VFMADD VFMSUB VFNMADD VFNMSUB
  | .fmaAlternating op order p v =>  -- VFMADDSUB VFMSUBADD
    (v.operands FloatSource.source p.precision.lane).runEachLane v.rounding p.precision fun i =>
      order.apply (op.inLane i) p.precision
  | .complexScalar op v =>  -- VFMADDCSH VFCMADDCSH VFMULCSH VFCMULCSH
    (v.operands FloatScalar.source .b32).runLowest v.rounding.neverFaulting (·.left) .single
      op.apply
  | .complexPacked op v =>  -- VFMADDCPH VFCMADDCPH VFMULCPH VFCMULCPH
    (v.operands FloatSource.source .b32).runLanes v.rounding.neverFaulting .single op.apply
  | .addsub p v =>
    (v.operands Empty.elim p.precision.lane).runEachLane .mxcsr p.precision fun i =>
      FloatOp.apply p.precision (if i % 2 == 0 then .sub else .add)
  | .horizontal op p v =>  -- HADDPS HSUBPD and so on
    let t := p.precision.format
    (v.operands Empty.elim p.precision.lane).runWhole fun x y =>
      reportStage t (fun c => op.op.apply p.precision c 0#t.width)
        (alternateLanes t.width 0 x y) (alternateLanes t.width 1 x y)
  | .dpp p v products results =>
    let t := p.precision.format
    (v.operands Empty.elim p.precision.lane).runWhole fun x y => do
      let keep := keepLanes t.width
      pure (keep results (← innerProduct t (keep products x) (keep products y)))
  | .dotPairs format v =>  -- VDPPHPS VDPBF16PS
    runTernary .b32 v fun sum a b => addProduct format a b 0 (addProduct format a b 1 sum)
  | .cmpScalar q p v =>
    (v.operands Empty.elim p.precision.lane).runLowest .mxcsr (·.left) p.precision
      (q.apply p.precision)
  | .cmpPacked q p v =>
    (v.operands Empty.elim p.precision.lane).runLanes .mxcsr p.precision (q.apply p.precision)
  | .cmpScalarToMask q p mask dst left right =>
    compareToMask q p.precision right.rounding mask dst left
      (readScalar ⟨.evex, .v128, p.precision.lane, merging mask⟩ right.source)
  | .cmpPackedToMask q p v =>
    compareToMask q p v.right.rounding v.mask v.dst v.left
      (readSource (v.shape p.lane) v.length.bits v.right.source)
  | .comis kind p left right => do  -- COMISS UCOMISD and so on
    setFlags (← compareLowest kind p left right).flags
  | .vcomx kind p left right => do
    setFlags (← compareLowest kind p.precision left (.evex right)).extendedFlags

end X86.Insn
