-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Convert
public import X86.Arith.Fp8
public import X86.Insn.Simd.FloatEnv

/-! Conversion between number formats. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- Convert the given lanes of `x` and put the results into `rest`. -/
def Conversion.lanes {m : Nat} (k : Conversion) (rounding : Rounding) (lanes : List Nat)
    (x : Bits n) (rest : Bits m) : Sem (Bits m) :=
  computeLanes (k.reporting rounding) lanes rest fun c i =>
    k.apply c k.target.bits (x.lane k.source.bits i)

/-- The same for a source that may be read twice. -/
def Conversion.lanesFrom {m : Nat} (k : Conversion) (rounding : Rounding) (lanes : List Nat)
    (read : VecSource → Sem (Bits n)) (src : VecSource) (rest : Bits m) : Sem (Bits m) :=
  computeFrom (k.reporting rounding) lanes rest read src fun x c i =>
    k.apply c k.target.bits (x.lane k.source.bits i)

def Unary.convert (operands : Unary FloatSource) (k : Conversion) : Sem Unit := do
  let v := operands.operands FloatSource.source k.target
  let count := k.count v.shape.bits
  let read := readSource { v.shape with lane := k.source } (count * k.source.bits)
  let lanes ← activeAmong (List.range count) v.shape.masking
  let rounding := operands.rounding FloatSource.rounding
  writeLanes v.shape v.dst
    (← k.lanesFrom rounding lanes read v.right 0#(count * k.target.bits))

def convertInteger (sz : Size) (k : Conversion) (encoding : Encoding) (rounding : Rounding)
    (dst left : VReg) (src : GprMem) : Sem Unit := do
  writeVec encoding dst (← k.lanes rounding [0] (← src.read sz) (← readVec 128 left))

def Merged.convert (sz : Size) (k : Conversion) (v : Merged Unit GprMem) : Sem Unit :=
  convertInteger sz k v.encoding .mxcsr v.dst v.left v.src

def convertToGpr (k : Conversion) (dst : Gpr) (src : ScalarSource) : Sem Unit := do
  let s := src.shape k.source
  setGpr dst (← k.lanes src.rounding [0] (← readScalar s src.source) 0#64)

/-- A memory access, which Intel exempts from alignment checking. -/
def halfAccess {α : Type} (m : Sem α) : Sem α := do
  if ← quirk .halfConversionUnchecked then withoutAlignmentCheck m else m

/-- Denormal sources are not reported. -/
def execVcvtph2ps (v : Operands) (rounding : Rounding) : Sem Unit := do
  let s := v.shape
  let x ← halfAccess (readSource { s with lane := .b16 } (s.bits / 2) v.right)
  writeLanes s v.dst (← computeLanes rounding (← activeLanes s) 0#s.bits
    fun c i => (convertFloat .half .single c (x.lane 16 i)).without [.denormal])

/-- Fault if writing `n` bits would. -/
def VecDest.probe (s : Shape) (n : Nat) : VecDest → Sem Unit
  | .reg _ _ _ => pure ()
  | .mem (.evex _ (some _)) dst _ => do
    touchMasked n dst .write
    let dst ← opmaskBase dst
    let lanes ← maskedAccess s n dst .write
    probeEnds s.lane dst lanes
    void (lanePieces s.lane dst .write lanes)
  | .mem _ dst _ => void (locateMem dst (n / 8) .write)

/-- The store may fault before or after exceptions are recorded. SDM 3A 7.9. -/
def execVcvtps2ph (v : VecDest) (rounding : Rounding) (mode : Option RoundMode) : Sem Unit := do
  let s := v.shape .b16
  let probes ← shows .halfStoreFaultsFirst
  when probes (halfAccess (v.probe s (s.bits / 2)))
  let x ← readVec s.bits v.src
  let y ← computeLanesOn true rounding (← activeLanes (v.shape .b32)) 0#(s.bits / 2)
    fun c i => convertFloat .single .half { c with mode := mode.getD c.mode } (x.lane 32 i)
  when (!probes || (← anyBool)) commitProgress
  match v with
  | .reg _ dst _ => writeLanes s dst y
  | .mem _ dst _ => halfAccess (storeVec s .ordinary dst y)

def execVcvt2ps2phx (v : Operands) (rounding : Rounding) : Sem Unit := do
  let source := if ← shows .vcvt2ps2phxReadsAll then v.shape.noFaultSuppression else v.shape
  let low ← readSource { source with lane := .b32 } v.shape.bits v.right
  let high ← readVec v.shape.bits v.left
  let quiet ← shows .vcvt2ps2phxNeverFaults
  let reporting := if quiet then rounding.neverFaulting else rounding
  writeLanes v.shape v.dst (← Conversion.lanes (.float .single .half) reporting
    (← activeLanes v.shape) (high ++ low) high)

/-- Lane `i` of the right source gives byte `i` of a result half as long. -/
def Operands.narrowToBytes (v : Operands) (f : Nat → Bits 16 → Bits 8) : Sem Unit := do
  let x ← readSource v.shape.noFaultSuppression v.shape.bits v.right
  let bytes := v.shape.lanes.map fun i => f i (x.lane 16 i)
  writeLanes { v.shape with lane := .b8 } v.dst (Bits.ofList (v.shape.bits / 2) bytes)

def Format8.sparesInfinity : Format8 → ChipResult
  | .bf8 => .bf8SparesInfinity
  | .hf8 => .hf8SparesInfinity

def TooLarge.forInput (tooLarge : TooLarge) (format : Format8) : Sem (Bits 16 → TooLarge) := do
  let infinite := if ← follows format.sparesInfinity then .notFinite else tooLarge
  pure fun x => if Ieee.isInfinity Ieee.half x then infinite else tooLarge

/-- The biases are bytes of `left`. -/
def convertBiased (format : Format8) (rule : Bits 16 → TooLarge) (v : Operands) : Sem Unit := do
  let biases ← readVec v.shape.bits v.left
  let stride := if ← follows .biasesAdjacent then 1 else 2
  let skips ← follows .biasSkipsDenormal
  v.narrowToBytes fun i x =>
    let biased := format.biased (rule x) (biases.lane 8 (stride * i)) x
    let denormal := Ieee.subnormal Ieee.half (Ieee.unpack Ieee.half Mxcsr.initial x)
    if skips && denormal then format.nearest (rule x) x else biased

def Elements.source (a : Address) : Elements → VecSource
  | .broadcast => .broadcast a
  | _ => .mem a

def Elements.pick (x : Bits 32) : Elements → Bits 16
  | .odd => x.lane 16 1
  | _ => x.lane 16 0

def SimdConvert.run : SimdConvert → Sem Unit
  | .packed k v => v.convert k
  | .scalar src dst operands => do
    let v := operands.operands FloatScalar.source dst.precision.lane
    let read := readScalar { v.shape with lane := src.precision.lane }
    let lanes ← activeAmong [0] v.shape.masking
    writeScalar v.shape v.dst (← Conversion.lanesFrom (.float src dst) operands.rounding lanes
      read v.right (← readVec 128 v.left))
  | .fromGpr sign size p v => v.convert size.size (.fromInt sign size.embed p)
  | .fromGprStatic sign size p mode dst left src =>
    convertInteger size.size (.fromInt sign size.embed p) .evex (.static mode) dst left src
  | .toGpr fraction p sign size dst src => convertToGpr (.toInt fraction p sign size.embed) dst src
  | .toGprSaturated p sign size dst src => convertToGpr (.toSaturated p sign size) dst (.evex src)
  | .fromMmx p dst src => do
    let x ← src.read
    writeVec .legacy dst
      (← Conversion.lanes (.fromInt .signed .b32 p.ieee) .mxcsr [0, 1] x (← readVec 128 dst))
  | .toMmx fraction p dst src => do
    let lane := p.precision.lane
    let x ← loadForMmx (readSource (.whole .legacy .v128 lane) (2 * lane.bits) src.source)
    writeMmx dst (← Conversion.lanes (.toInt fraction p.ieee .signed .b32) .mxcsr [0, 1] x 0#64)
  | .vcvtph2ps v =>
    execVcvtph2ps (v.operands FloatScalar.source .b32) (v.rounding FloatScalar.rounding)
  | .vcvtps2ph v mode => execVcvtps2ph v .mxcsr mode
  | .vcvtps2phSae masking dst src mode =>
    execVcvtps2ph (.reg (.evex .v512 masking) dst src) .sae mode
  | .vcvtneps2bf16 operands => do
    let v := operands.operands id .b32
    let x ← readSource v.shape v.shape.bits v.right
    writeLanes { v.shape with lane := .b16 } v.dst (toBfloat16Lanes (v.shape.bits / 2) x)
  | .vcvtne2ps2bf16 v =>
    (v.operands id .b16).run (Shape.allLanesOf .b32)
      fun n _ high low => toBfloat16Lanes n (high ++ low)
  | .vcvt2ps2phx v => execVcvt2ps2phx (v.operands FloatSource.source .b16) v.rounding
  | .halfToFp8 format tooLarge v => do
    let rule ← tooLarge.forInput format
    (v.operands id .b16).narrowToBytes fun _ x => format.nearest (rule x) x
  | .halfPairToFp8 format tooLarge v => do
    let rule ← tooLarge.forInput format
    (v.operands id .b8).run (Shape.allLanesOf .b16)
      fun n _ high low => Bits.ofLanes n 8 fun i =>
        let x := Bits.lane (high ++ low) 16 i
        format.nearest (rule x) x
  | .biasedToFp8 format tooLarge v => do
    convertBiased format (← tooLarge.forInput format) (v.operands id .b16)
  | .vcvthf82ph operands => do
    let v := operands.operands VecMem.source .b16
    let x ← readSource { v.shape with lane := .b8 } (v.shape.bits / 2) v.right
    writeLanes v.shape v.dst (Bits.ofLanes v.shape.bits 16 fun i => Format8.hf8.toHalf (x.lane 8 i))
  | .loadSingles format elements length dst src =>  -- VCVTNEE VCVTNEO VBCSTNE
    Operands.run
      ⟨.whole .vex length.length .b16, dst, dst, elements.source src⟩ Shape.faultSuppression
      fun _ _ _ x => mapLanes 32 (fun pair => format.toSingle (elements.pick pair)) x

end X86.Insn
