-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.FloatEnv

/-! Estimates of `1 / x` and `1 / √x`. The processor picks a number within the documented relative
error; no exception is raised. SDM 2B RCPPS, 2C VRCP14PD and VRCPPH; APM 4 the same;
AVX10.2 7.12 and 7.15. -/

@[expose] public section
namespace X86.Insn
open Sem Ieee

inductive Accuracy
  | coarse
  | fine (precision : Precision)

abbrev Accuracy.precision : Accuracy → Precision
  | .coarse => .single
  | .fine p => p

/-- The bound on the relative error, in multiples of `2 ^ -14`. -/
def Accuracy.error : Accuracy → Nat
  | .coarse => 6
  | .fine .half => 9
  | .fine .bfloat16 => 65
  | .fine _ => 1

/-- The order of the bound: the coarse and half-precision estimates may reach it. -/
def Accuracy.within (x y : Nat) : Accuracy → Bool
  | .coarse | .fine .half => x ≤ᵇ y
  | .fine _ => x <ᵇ y

/-- The result `y` solves `y ^ root * x = 1`. -/
def EstimateOp.root : EstimateOp → Nat
  | .rcp => 1
  | .rsqrt => 2

def EstimateOp.result : EstimateOp → Accuracy → ChipResult
  | .rcp, .coarse => .rcp
  | .rsqrt, .coarse => .rsqrt
  | .rcp, .fine .bfloat16 => .rcpBf16
  | .rsqrt, .fine .bfloat16 => .rsqrtBf16
  | .rcp, .fine _ => .rcp14
  | .rsqrt, .fine _ => .rsqrt14

/-- The true result; a root is rounded down to a whole unit. -/
def EstimateOp.exact (t : FloatFormat) : EstimateOp → FloatValue → ExactResult
  | .rsqrt, .finite false u =>
    if u == 0 then .infinite false else .ratio false (Nat.sqrt (one t ^ 3 / u)) 1
  | .rsqrt, .finite true u => if u == 0 then .infinite true else .invalid
  | .rsqrt, .infinity true => .invalid
  | _, v => div t (.finite false (one t)) v

/-- Whether a magnitude is allowed for an operand of `u` units. An estimate below the normal range
becomes zero, or a denormal that may be off by one more unit. -/
def withinError (t : FloatFormat) (c : Mxcsr) (a : Accuracy) (root u : Nat) (result : FloatValue) :
    Bool :=
  let product := fun v => (2 ^ 14 * v) ^ root * u
  let low := (2 ^ 14 - a.error) ^ root * one t ^ (root + 1)
  let high := (2 ^ 14 + a.error) ^ root * one t ^ (root + 1)
  match result with
  | .finite _ v =>
    if smallestNormal t ≤ᵇ v then a.within low (product v) && a.within (product v) high
    else if c.flushToZero then v == 0 && low <ᵇ product (smallestNormal t)
    else a.within low (product (v + 1)) && a.within (product (v - 1)) high
  | _ => false

/-- A fine estimate is exact when the result is a power of two. SDM 2C VRCP14PD, VRSQRT14PD. -/
def Accuracy.exactOn (root u : Nat) : Accuracy → Bool
  | .coarse => false
  | .fine p => u == 2 ^ Nat.log2 u && (Nat.log2 u + Nat.log2 (one p.format)) % root == 0

/-- Only the two denormal switches matter. -/
def Accuracy.control : Accuracy → Sem Mxcsr
  | .coarse | .fine .bfloat16 => pure Mxcsr.flushing
  | .fine .half => do
    pure (if ← shows .halfEstimateFlushes then .flushing else .initial)
  | .fine _ => do return Rounding.apply (← regs).mxcsr (.static .nearest)

def estimate (op : EstimateOp) (a : Accuracy) (c : Mxcsr) (x : Bits a.precision.format.width) :
    Sem (Bits a.precision.format.width) :=
  let t := a.precision.format
  let best := (unary t c (op.exact t) x).value
  match unpack t c x, unpack t c best with
  | .finite s u, .finite _ _ => do
    if ← usuallyIf .estimateOnlyBounded true (a.exactOn op.root u) then pure best
    else
      boundedResult (op.result a) [Bits.toNat x, if c.flushToZero then 1 else 0]
        (fun y => Bits.msb y == s && withinError t c a op.root u (unpack t Mxcsr.initial y)) best
  | _, _ => pure best

def estimateLanes {n : Nat} (op : EstimateOp) (a : Accuracy) (lanes : List Nat) (x : Bits n) :
    Sem (Bits n) := do
  let c ← a.control
  let results ← Sem.mapM (fun i => estimate op a c (x.lane a.precision.format.width i)) lanes
  pure (setLanes x (lanes.zip results))

end X86.Insn
