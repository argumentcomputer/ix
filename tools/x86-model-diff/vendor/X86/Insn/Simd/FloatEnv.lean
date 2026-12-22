-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Arith.FloatArith
public import X86.Syntax.LaneSize

/-! How vector floating-point instructions use MXCSR. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- Record exceptions in MXCSR, and fault if one is unmasked. An unmasked operand exception
hides the exceptions of rounding. SDM 1 11.5. -/
def raiseSimdExceptions (raised : List FloatException) : Rounding → Sem Unit
  | .sae | .static _ => pure ()
  | .masked => modifyRegs fun s => { s with mxcsr := s.mxcsr.flagging raised }
  | .mxcsr => do
    let r ← regs
    let early := raised.filter (·.isEarly)
    let recorded := if early.all r.mxcsr.masked.get then raised else early
    modifyRegs fun s => { s with mxcsr := s.mxcsr.flagging recorded }
    when (!recorded.all r.mxcsr.masked.get) do
      commitProgress
      raise (if r.cr4.osxmmexcpt then .simdError else .invalidOpcode)

/-- Compute the lanes into `x` and report their exceptions together. A 16-bit overflow or underflow
that faults may also raise what it would if masked. On Intel an underflow does unless
`halfFaultFlagsFree`, with `needsDenormal` only for a denormal operand. SDM 2 VCVTPS2PH and
VCVTSI2SH. -/
def computeLanesOn {n w : Nat} (needsDenormal : Bool) (rounding : Rounding) (lanes : List Nat)
    (x : Bits n) (f : Mxcsr → Nat → FloatResult w) : Sem (Bits n) := do
  let c := rounding.apply (← regs).mxcsr
  let results := lanes.map (f c)
  let raised := results.flatMap (·.raised)
  let asMasked := fun (i : Nat) => do
    let own := (f c i).raised
    let usual := (← quirk .halfUnderflowAsMasked) && !own.contains .overflow &&
      (own.contains .denormal || !needsDenormal)
    let outOfRange := own.any [FloatException.overflow, .underflow].contains
    pure (if ← usuallyIf .halfFaultFlagsFree usual outOfRange then [i] else [])
  let doubtful := if w == 16 && !raised.contains .inexact then lanes else []
  let more := (← Sem.mapM asMasked doubtful).flatten.map (f c.allMasked)
  raiseSimdExceptions (raised ++ more.flatMap (·.raised)) rounding
  pure (setLanes x (lanes.zip (results.map (·.value))))

def computeLanes {n w : Nat} (rounding : Rounding) (lanes : List Nat) (x : Bits n)
    (f : Mxcsr → Nat → FloatResult w) : Sem (Bits n) :=
  computeLanesOn false rounding lanes x f

def VecSource.mayReload : VecSource → Sem Bool
  | .reg _ => pure false
  | .mem _ | .broadcast _ => shows .floatOperandReloaded

/-- Each flag may be set for good, without a fault. -/
def mayFlag (raised : List FloatException) : Rounding → Sem Unit
  | .mxcsr | .masked =>
    Sem.forM (fun e => maybe (persist fun r => { r with mxcsr := r.mxcsr.flagging [e] })) raised
  | .sae | .static _ => pure ()

/-- Read `src`, perhaps twice, and compute. The first value decides the operand exceptions, and
may leave its flags if the second differs or faults. -/
def computeFrom {n w k : Nat} (rounding : Rounding) (lanes : List Nat) (x : Bits n)
    (read : VecSource → Sem (Bits k)) (src : VecSource) (f : Bits k → Mxcsr → Nat → FloatResult w) :
    Sem (Bits n) := do
  let first ← read src
  if ← src.mayReload then do
    let masked := (← regs).mxcsr.allMasked
    let raised := lanes.flatMap fun i => (f first masked i).raised
    let flag := mayFlag (FloatException.all.filter raised.contains) rounding
    let second ← beforeFault (read src) flag
    when (first != second) flag
    computeLanes rounding lanes x fun c i => (f second c i).after (f first c i)
  else computeLanes rounding lanes x (f first)

/-- Lane `i` is computed by `f i`. -/
def Operands.runEachLane (v : Operands) (encoded : Rounding) (p : Precision) (f : Nat → LaneFn p) :
    Sem Unit := do
  let w := p.format.width
  let old ← readVec v.shape.bits v.dst
  let x ← readVec v.shape.bits v.left
  writeLanes v.shape v.dst (← computeFrom (p.rounding encoded) (← activeLanes v.shape) x
    (readSource v.shape v.shape.bits) v.right
    fun y c i => f i (p.control c) (old.lane w i) (x.lane w i) (y.lane w i))

/-- Whether the processor does what the manual prints, as bit 0 of its result for `u` records. -/
def follows (u : ChipResult) : Sem Bool := do return ((← cpu).result u 1 []).bit 0

/-- The lanes are computed by `printed` if the processor follows `r`. -/
def Operands.runBfloat16 (v : Operands) (r : ChipResult) (usual printed : LaneFn .bfloat16) :
    Sem Unit := do
  let f := if ← follows r then printed else usual
  v.runEachLane .sae .bfloat16 fun _ => f

def Operands.runLanes (v : Operands) (encoded : Rounding) : (p : Precision) → LaneFn p → Sem Unit
  | .bfloat16, f => v.runBfloat16 .bf16FlushesEarly f (flushedEarly f)
  | p, f => v.runEachLane encoded p fun _ => f

/-- The other lanes of the result come from `upper`. -/
def Operands.runLowest (v : Operands) (encoded : Rounding) (upper : Operands → VReg) (p : Precision)
    (f : LaneFn p) : Sem Unit := do
  let w := p.format.width
  let old ← readVec w v.dst
  let x ← readVec w v.left
  let lanes ← activeAmong [0] v.shape.masking
  writeScalar v.shape v.dst (← computeFrom (p.rounding encoded) lanes (← readVec 128 (upper v))
    (readScalar v.shape) v.right fun y c _ => f (p.control c) old x (Bits.zext w y))

def Scalar.run (v : Scalar FloatScalar) (p : Precision) (f : LaneFn p) : Sem Unit :=
  (v.operands FloatScalar.source p.lane).runLowest v.rounding (·.left) p f

def Packed.run (v : Packed FloatSource) (p : Precision) (f : LaneFn p) : Sem Unit :=
  (v.operands FloatSource.source p.lane).runLanes v.rounding p f

def Unary.run (v : Unary FloatSource) (p : Precision) (f : LaneFn p) : Sem Unit :=
  (v.operands FloatSource.source p.lane).runLanes (v.rounding FloatSource.rounding) p f

/-- Flag the exceptions that `m` raises when all are masked. -/
def flagAsMasked {n : Nat} (m : Sem (Bits n)) : Sem Unit := do
  let masked := (← regs).mxcsr.masked
  modifyRegs fun r => { r with mxcsr := r.mxcsr.allMasked }
  void m
  modifyRegs fun r => { r with mxcsr.masked := masked }

/-- Read both sources and write the vector that `f` computes. A legacy form that faults may first
flag what it would raise if all were masked, and start again. -/
def Operands.runWhole (v : Operands)
    (f : (left right : Bits v.shape.bits) → Sem (Bits v.shape.bits)) : Sem Unit := do
  let right ← readSource v.shape v.shape.bits v.right
  let result := f (← readVec v.shape.bits v.left) right
  onFault (do writeOrRestart v.shape.encoding (writeLanes v.shape v.dst (← result))) fun e => do
    when (v.shape.encoding == .legacy) (flagAsMasked result)
    writeOrRestart v.shape.encoding (raise e)

end X86.Insn
