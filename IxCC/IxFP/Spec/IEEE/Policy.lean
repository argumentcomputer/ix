/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Basic

/-!
# Architecture policies

The operations (`IEEEFloat.Spec.Generic`) are specified once: unpack the
operands, select a NaN result or handle the special values, otherwise round
the exact rational result.  Everything an architecture decides beyond that
is a field of a `Policy`:

* **NaN rules** (`Policy.nan : NaNRules`): the NaN result, and its flags,
  of an operation with one, two or three operands (in the order of the
  expression: `a ∘ b`, `x * y + z`) when some operand is a NaN, including
  which operand wins and how it is quieted; the default NaN of each format;
  the NaN result of a conversion between formats.  An architecture's
  default-NaN mode (A64 `FPCR.DN`) is part of its NaN rules: it changes the
  selected NaN, not the special-value logic.
* **`fmaZeroInfQNaN`**: whether `±0 × ±∞ + qNaN` (both factors non-NaN, the
  addend a quiet NaN) gives the default NaN and raises invalid (A64), or the
  NaN rules' result (x86: the quiet addend, no invalid).
* **`tininess`**: before or after rounding (IEEE 754-2019 §7.5).
* **`denormalOperand`**: whether a subnormal operand that is not flushed
  raises the denormal flag (x86 `DE`; A64 has no such flag, its `IDC` is
  raised by input flushing).
* **Input flushing** (`flushInput f`): `none`, or the flags raised when a
  subnormal operand of format `f` is replaced by a zero of the same sign.
  It happens when the operands are unpacked, *before* NaN selection and
  special-value handling, so that a flushed divisor is a zero divisor.
* **Output flushing** (`flushOutput f`): `none`, or the flags raised
  (*instead of* underflow and precision) when a nonzero result of format
  `f` that is tiny (under `tininess`) is replaced by a zero of its sign.
  It is part of rounding (`Policy.round`).
* **`exactTinyUnderflow`**: whether a nonzero result that is tiny (under
  `tininess`) raises underflow even when it is exact.  IEEE 754-2019 §7.5
  signals underflow for an exact tiny result only under alternate
  (trapping) exception handling; an architecture's environment layer sets
  this when the underflow trap is enabled (A64 `FPCR.UFE`, x86 `MXCSR.UM`
  clear) and leaves it clear otherwise.  It is independent of output
  flushing: with flushing, a tiny result is flushed whether or not it is
  exact.  `Policy.isTiny` exposes the condition itself.
* **Conversion hook** (`convertHook rm src dst a`): `none`, or a result
  that replaces the generic conversion between formats for this operand in
  rounding mode `rm`.  It is
  consulted before input flushing, so an architecture can give a format a
  different interpretation in conversions: A64 alternative half precision
  (`FPCR.AHP`) decodes a binary16-layout source with exponent field 31 as
  the finite `±(1 + m/2^10) · 2^16` rather than an infinity or a NaN, and
  converting to it turns an infinity or a NaN into an invalid result
  (`0x7FFF` / zero), and a finite value that overflows into the largest
  magnitude with invalid.  The hook receives the operation's rounding mode,
  since such conversions round (`65568` converted to AHP half is the midpoint
  of `0x7C00` and `0x7C01`).  The generic rules apply wherever the hook
  returns `none`.
* **Float to integer** (`intInvalid`): the result and flags of a
  conversion to a `w`-bit integer (signed or not) whose input is a NaN, an
  infinity, or rounds to an integer out of range.

Flushing is a function of the format because architectures control it per
format (A64 `FZ` for single and double, `FZ16` for half).  A policy is a
value, so an architecture whose controls live in an environment register
(A64 FPCR: `FZ`, `FZ16`, `DN`) defines its policy as a function of that
register, and an instruction with its own unpacking rules (A64 `fcvt`, which
ignores `FZ16`) uses a modified policy.  x86's DAZ and FTZ stay in the
x86 environment layer (`X86Float.EnvOps`): the masked x86 specification has
neither, and FTZ interacts with unmasked underflow, which the environment
layer models.

Two policies that differ *only* in their NaN rules (`Policy.EqExceptNaN`)
give the same result bits and flags on non-NaN operands whenever the
result is not a NaN (`IEEEFloat.Theory.PolicyIndependence`).
-/

namespace IEEEFloat

/-- The NaN rules of an architecture. -/
structure NaNRules where
  /-- NaN processing of a one-operand operation: `some` result when the
  operand is a NaN. -/
  nan1 : {f : Format} → Bits f → Option (Bits f × Flags)
  /-- NaN processing of `a ∘ b`: `some` result when an operand is a NaN. -/
  nan2 : {f : Format} → Bits f → Bits f → Option (Bits f × Flags)
  /-- NaN processing of the fused `x * y + z` (operands in that order). -/
  nan3 : {f : Format} → Bits f → Bits f → Bits f → Option (Bits f × Flags)
  /-- The default NaN, the result of an invalid operation without NaN operands. -/
  defaultNaN : (f : Format) → Bits f
  /-- The result of converting a NaN of format `src` to format `dst`. -/
  convert : (src dst : Format) → Bits src → Bits dst × Flags

/-- Well-behaved NaN rules: NaN processing is `none` when no operand is a
NaN, and the default NaN of a well-formed format is a NaN.  The
policy-independence theorems assume this of both policies. -/
structure NaNRules.Lawful (N : NaNRules) : Prop where
  nan1_none : ∀ {f : Format} (a : Bits f), a.isNaN = false → N.nan1 a = none
  nan2_none : ∀ {f : Format} (a b : Bits f), a.isNaN = false → b.isNaN = false → N.nan2 a b = none
  nan3_none : ∀ {f : Format} (x y z : Bits f), x.isNaN = false → y.isNaN = false →
    z.isNaN = false → N.nan3 x y z = none
  defaultNaN_isNaN : ∀ (f : Format), f.WF → (N.defaultNaN f).isNaN = true

/-- An architecture policy; see the module documentation. -/
structure Policy where
  /-- The NaN rules. -/
  nan : NaNRules
  /-- `true`: `±0 × ±∞ + qNaN` (non-NaN factors) is the default NaN with
  invalid; `false`: it is the NaN rules' result. -/
  fmaZeroInfQNaN : Bool
  /-- The tininess-detection rule. -/
  tininess : Tininess
  /-- Does an (unflushed) subnormal operand raise the denormal flag? -/
  denormalOperand : Bool
  /-- Input flushing for operands of each format. -/
  flushInput : Format → Option Flags
  /-- Output flushing for results of each format. -/
  flushOutput : Format → Option Flags
  /-- Does an exact nonzero tiny result raise underflow (trapped underflow)? -/
  exactTinyUnderflow : Bool
  /-- A replacement for the generic conversion between formats, per rounding
  mode and operand. -/
  convertHook : RoundingMode → (src dst : Format) → Bits src → Option (Bits dst × Flags)
  /-- Float to `w`-bit integer (`signed` or not) of a NaN, an infinity or an
  out-of-range input. -/
  intInvalid : {f : Format} → (signed : Bool) → (w : Nat) → Bits f → BitVec w × Flags

namespace Policy

/-- `P` and `Q` differ at most in their NaN rules. -/
def EqExceptNaN (P Q : Policy) : Prop := { P with nan := Q.nan } = Q

variable (P : Policy)

/-- An invalid operation without NaN operands: the default NaN, raising invalid. -/
def invalid (f : Format) : Bits f × Flags := (P.nan.defaultNaN f, { invalid := true })

/-- The denormal-operand flag of a list of operands, if the policy has one. -/
def denormalFlag (f : Format) (ops : List (Bits f)) : Flags :=
  bif P.denormalOperand then Spec.denormalFlag f ops else {}

/-- The denormal-operand flag of a decoded value, if the policy has one. -/
def denormalValue {f : Format} (v : Value f) : Flags :=
  bif P.denormalOperand then { denormal := v.isSubnormal } else {}

end Policy

/-- Flush one operand: a subnormal becomes a zero of the same sign, raising `fl`. -/
def flushIn {f : Format} (fl : Flags) (a : Bits f) : Bits f × Flags :=
  if a.isSubnormal then (encode (Value.zero a.sign), fl) else (a, {})

namespace Policy

variable (P : Policy)

/-- Unpack one operand (input flushing), then continue with `k`; the
flushing flags are added to the result's. -/
def unpack1 {f : Format} {α : Type} (a : Bits f) (k : Bits f → α × Flags) : α × Flags :=
  match P.flushInput f with
  | none => k a
  | some fl =>
    let (a, ga) := flushIn fl a
    let (r, h) := k a
    (r, h ||| ga)

/-- Unpack two operands. -/
def unpack2 {f : Format} {α : Type} (a b : Bits f) (k : Bits f → Bits f → α × Flags) : α × Flags :=
  match P.flushInput f with
  | none => k a b
  | some fl =>
    let (a, ga) := flushIn fl a
    let (b, gb) := flushIn fl b
    let (r, h) := k a b
    (r, h ||| ga ||| gb)

/-- Unpack three operands. -/
def unpack3 {f : Format} {α : Type} (x y z : Bits f) (k : Bits f → Bits f → Bits f → α × Flags) :
    α × Flags :=
  match P.flushInput f with
  | none => k x y z
  | some fl =>
    let (x, gx) := flushIn fl x
    let (y, gy) := flushIn fl y
    let (z, gz) := flushIn fl z
    let (r, h) := k x y z
    (r, h ||| gx ||| gy ||| gz)

/-- Is the exact result `q` nonzero and tiny under the policy's tininess
rule?  (Underflow is raised when it is tiny and inexact, or with
`exactTinyUnderflow` whenever it is tiny.) -/
def isTiny (f : Format) (rm : RoundingMode) (q : Rat) : Bool :=
  decide (q ≠ 0) && isTinyWith P.tininess f rm q

/-- Rounding under the policy: `roundWith` its tininess rule, raising
underflow for an exact tiny result if `exactTinyUnderflow`, with output
flushing of a tiny nonzero result. -/
def round (f : Format) (rm : RoundingMode) (q : Rat) : Value f × Flags :=
  match P.flushOutput f with
  | none =>
    let r := roundWith P.tininess f rm q
    bif P.exactTinyUnderflow && P.isTiny f rm q then (r.1, { r.2 with underflow := true }) else r
  | some fl =>
    if q ≠ 0 ∧ isTinyWith P.tininess f rm q = true then (Value.zero (decide (q < 0)), fl)
    else roundWith P.tininess f rm q

/-- `Policy.round`, then encode. -/
def roundBits (f : Format) (rm : RoundingMode) (q : Rat) : Bits f × Flags :=
  let (v, fl) := P.round f rm q
  (encode v, fl)

/-- A finite result: the exact rational `q`, with sign `zs` if it is zero
(as `Spec.finite`, under the policy's rounding). -/
def finite (f : Format) (rm : RoundingMode) (q : Rat) (zs : Bool) : Bits f × Flags :=
  if q = 0 then (encode (Value.zero zs), {}) else P.roundBits f rm q

end Policy

end IEEEFloat
