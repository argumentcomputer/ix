-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Series
public import X86.Insn.X87.Stack

/-! Arithmetic, comparison and transcendental functions on the x87 stack. -/

@[expose] public section
namespace X86
open Insn Sem
open Extended (one indefinite)

namespace Insn

def X87Op.exact (mode : RoundMode) (a b : FloatValue) : X87Op → ExactResult
  | .fadd => Ieee.add mode a b
  | .fmul => Ieee.mul Extended.format a b
  | .fsub => Ieee.sub mode a b
  | .fsubr => Ieee.sub mode b a
  | .fdiv => Ieee.div Extended.format a b
  | .fdivr => Ieee.div Extended.format b a

/-- Combine a register with `src`. -/
def computeInto (dst : StackPos) (c : X87Control) (op : FloatValue → FloatValue → Sem ExactResult)
    (src : X87Value) : Sem Unit := do
  writeSt dst (← (← compute c op (← valueSt dst) src).report)

def X87Op.run (op : X87Op) (dst : StackPos) (src : X87Value) : Sem Unit := do
  let c ← chosenPrecision
  computeInto dst c (fun a b => pure (op.exact c.mode a b)) src

def changeSign (f : Bool → Bool) : Sem Unit := do
  writeSt st0 (((← readSt st0).map fun x => x.setBit Extended.signBit (f x.msb)).getD indefinite)

def roundToWhole (v : FloatValue) : Sem ExactResult := do
  let whole := Ieee.roundToMultiple (← x87).control.mode one v
  recordX87Exceptions (Ieee.raisedIf (Ieee.compare whole v != .equal) .inexact)
  setC1 (Extended.exceeds whole (Ieee.exactly v))
  pure (Ieee.exactly whole)

/-- Combine the top two registers. A `neutral` second operand leaves a number as it is. -/
def adjustTop (neutral : X87Value → Bool) (op : FloatValue → FloatValue → Sem ExactResult) :
    Sem Unit := do
  let y ← valueSt st1
  let c ← fullPrecision
  let spared := neutral y && !c.masked.get .underflow && (← quirk .identityNeverUnderflows)
  let quiet ← usuallyIf .identityUnderflows true spared
  computeInto st0 (if quiet then { c with masked := c.masked.set .underflow true } else c) op y

def FpremOp.mode : FpremOp → RoundMode
  | .fprem => .towardZero
  | .fprem1 => .nearest

def setQuotientBits (q : Bits 3) : Sem Unit :=
  setX87Status fun s => { s with c0 := q.bit 2, c3 := q.bit 1, c1 := q.bit 0 }

/-- One step toward the remainder of numbers whose exponents are `gap` apart. It leaves the low
three bits of the quotient for the last step. SDM 3B 25.18.7.4. -/
def partialRemainder (u v gap : Nat) : Sem Nat := do
  let extra ← if ← quirk .fixedPartialRemainder then pure (Bits.ofNat 5 gap)
    else do pure ((← undefinedResult .remainderStep 5) [gap])
  setQuotientBits (← if ← shows .partialQuotientFree then anyBits 3 else pure 0#3)
  setC2 true
  pure (u % (v * 2 ^ max 3 (gap - 32 - extra.toNat)))

def FpremOp.remainder (op : FpremOp) : FloatValue → FloatValue → Sem ExactResult
  | .finite s u, .finite _ v =>
    let gap := Nat.log2 u - Nat.log2 v
    let q := Ieee.roundDiv op.mode false u v
    if v == 0 then pure .invalid
    else if 64 ≤ᵇ gap then do pure (.ratio s (← partialRemainder u v gap) 1)
    else do
      setQuotientBits (Bits.ofNat 3 q)
      pure (.ratio (s != (u <ᵇ q * v)) (Extended.distance u (q * v)) 1)
  | .finite s u, _ => do
    setQuotientBits 0#3
    pure (.ratio s u 1)
  | _, _ => pure .invalid

/-! ## Comparison -/

def CompareKind.rejects (kind : CompareKind) : X87Value → Bool
  | .number _ _ => false
  | .nan x => kind.invalidOn (.nan !x.bit Extended.quietBit)
  | .unsupported => true

def CompareKind.order (kind : CompareKind) : X87Value → X87Value → Sem FloatOrder
  | .number a d, .number b e => do
    recordX87Exceptions (Ieee.raisedIf (d || e) .denormal)
    pure (Ieee.compare a b)
  | x, y => do
    recordX87Exceptions (Ieee.raisedIf (kind.rejects x || kind.rejects y) .invalid)
    pure .unordered

/-- A stopped comparison still reports its outcome, except under `stoppedCompareSilent`. -/
def compareTop (kind : CompareKind) (src : Sem X87Value) (pops : Sem Unit)
    (report : (equal unordered less : Bool) → Sem Unit) : Sem Unit := do
  let order ← stoppable operandStops do
    let order ← kind.order (← valueSt st0) (← src)
    pops
    pure order
  let unordered := order == .unordered
  unlessShownIf .stoppedCompareSilent (← x87).pending
    (report (unordered || order == .equal) unordered (unordered || order == .less))

def setCodes (c3 c2 c0 : Bool) : Sem Unit :=
  setX87Status fun s => { s with c3 := c3, c2 := c2, c0 := c0 }

/-- C3, C2 and C0 as a number. -/
def X87Value.classCode : X87Value → Bits 3
  | .unsupported => 0#3
  | .nan _ => 1#3
  | .number (.finite _ u) denormal => if denormal then 6#3 else if u == 0 then 4#3 else 2#3
  | .number _ _ => 3#3

def execFxam : Sem Unit := do
  let f ← x87
  let code := if f.holds st0 then (Extended.unpack (f.st st0)).classCode else 5#3
  setCodes (code.bit 2) (code.bit 1) (code.bit 0)
  setC1 (f.st st0).msb

end Insn

/-! ## Transcendental functions -/

def ChipResult.isScaled (factor : FloatValue) : ChipResult → Bool
  | .log2 | .log2p1 => factor != .finite false one
  | _ => false

/-- The bound on the error, in twentieths of a unit in the last place: 1 unit, or 1.35, and a half
more unless rounding is to nearest. SDM 1 8.3.10, APM 1 6.4.5.1. -/
def ChipResult.bound (f : ChipResult) (mode : RoundMode) (factor : FloatValue) : Sem Nat := do
  let loose := f.isScaled factor && (← quirk .scaledLogarithmLoose)
  pure ((if loose then 27 else 20) + (if mode == .nearest then 0 else 10))

/-- Chips err by less than this many parts in 2 ^ 68 before they round. -/
def ChipResult.slack : ChipResult → Nat
  | .log2 | .log2p1 | .exp2m1 => 14
  | _ => 7

namespace Insn

/-- The processor picks the error, given the registers at `inputs`. The top bit of its answer
says whether the approximation needed rounding; if not, C1 stays clear. -/
def approximated (f : ChipResult) (inputs : List StackPos)
    (op : FloatValue → FloatValue → ExactResult) (x y : X87Value) : Sem (Bits 80) := do
  let c ← fullPrecision
  let start := (← startRegs).x87
  let answer := (← cpu).result f 6 (c.toBits.toNat :: inputs.map fun i => (start.st i).toNat)
  let slack := if ← follows .looseFunctions then none else some f.slack
  let pick := fun a b => do
    let bound ← f.bound c.mode b
    let exact := op a b
    let near := fun (step : Bits 5) => Series.near c.mode bound slack step.toInt exact
    pure (((near (answer.slice 0 5)).or (near 0#5)).getD exact)
  let r ← compute c pick x y
  Rounded.report { r with up := r.up && answer.bit 5 }

def approximatedOne (f : ChipResult) (op : FloatValue → ExactResult) (x : X87Value) :
    Sem (Bits 80) :=
  if x.isZero then computeOne op x else approximated f [st0] (fun a _ => op a) x x

/-- Combine the top two registers and pop. -/
def approximatedTwo (f : ChipResult) (op : FloatValue → FloatValue → ExactResult) : Sem Unit := do
  writeSt st1 (← approximated f [st0, st1] op (← valueSt st0) (← valueSt st1))
  popSt

/-- A sine or cosine never exceeds one. -/
def atMostOne (f : ChipResult) (op : FloatValue → ExactResult) (x : X87Value) : Sem (Bits 80) := do
  let y ← approximatedOne f op x
  pure (if y.slice 64 15 == 0x3FFF#15 then y.splice 0 0#63 else y)

def oneIfFinite : FloatValue → ExactResult
  | .finite _ _ => .ratio false one 1
  | _ => .invalid

def Trigonometric.operand : Trigonometric → Sem X87Value
  | .fsin | .fcos => valueSt st0
  | .fsincos | .fptan => beforePush .unsupported (valueSt st0)

def Trigonometric.apply (x : X87Value) : Trigonometric → Sem Unit
  | .fsin => do writeSt st0 (← atMostOne .sin Series.sin x)
  | .fcos => do writeSt st0 (← atMostOne .cos Series.cos x)
  | .fsincos => do
    writeSt st0 (← atMostOne .pairedSin Series.sin x)
    pushSt (← atMostOne .pairedCos Series.cos x)
  | .fptan => do
    writeSt st0 (← approximatedOne .tan Series.tan x)
    pushSt (← computeOne oneIfFinite x)

def Trigonometric.run (op : Trigonometric) : Sem Unit := do
  let x ← op.operand
  if x.isBeyond (2 ^ 63 * one ≤ᵇ ·) then do
    setC2 true
    whenShown .outsideDomainFree do setC1 (← anyBool)
  else op.apply x

/-- Any result, for an operand outside the domain of an instruction. -/
def outOfDomain (possible : List FloatException) : Sem (Bits 80) := do
  let x ← anyBits 80
  Sem.forM (fun e => maybe (recordX87Exceptions [e])) possible
  setC1 (← anyBool)
  pure x

/-- Chips return a finite operand that they cannot use, as inexact. -/
def unusable (v : FloatValue) : Sem ExactResult := do
  recordX87Exceptions [.inexact]
  pure (Ieee.exactly v)

def exponentialBeyond : FloatValue → Sem ExactResult
  | .infinity true => pure (.ratio true one 1)
  | .infinity false => pure (.infinite false)
  | v => unusable v

def execF2xm1 : Sem Unit := do
  let x ← valueSt st0
  if !(x.isInfinite || x.isBeyond (one <ᵇ ·)) then do
    writeSt st0 (← approximatedOne .exp2m1 Series.f2xm1 x)
  else do
    if ← shows .outsideDomainFree then do writeSt st0 (← outOfDomain [.inexact])
    else do computeInto st0 (← fullPrecision) (fun a _ => exponentialBeyond a) x

/-- For `x` infinite or at most -1. A zero or infinite factor only changes its sign. -/
def logarithmBeyond : (y x : FloatValue) → Sem ExactResult
  | _, .infinity true => pure .invalid
  | .finite _ (.succ _), .finite s u => unusable (.finite s u)
  | y, x => pure (Ieee.mul Extended.format y x)

/-- The domain ends at `1 - √2 / 2`. -/
def execFyl2xp1 : Sem Unit := do
  let x ← valueSt st0
  let outside := x.isInfinite || x.isBeyond fun u => 2 * (one - u) * (one - u) <ᵇ one * one
  let free ← showsIf .outsideDomainFree (outside && (← x87).holds st1)
  let negative := ((← x87).st st0).msb
  if free then do
    writeSt st1 (← outOfDomain FloatException.all)
    popSt
  else if x.isInfinite || (negative && x.isBeyond (one ≤ᵇ ·)) then do
    computeInto st1 (← fullPrecision) logarithmBeyond x
    popSt
  else approximatedTwo .log2p1 Series.fyl2xp1

end Insn
end X86
