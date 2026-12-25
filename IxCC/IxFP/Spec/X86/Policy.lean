/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Generic
import IxFP.Spec.X86.Spec.NaN

open IEEEFloat

/-!
# The x86-64 policy

The `IEEEFloat.Policy` of x86 SSE/SSE2 and FMA3, exceptions masked, DAZ and
FTZ clear (`X86Float.EnvOps` adds the MXCSR environment on top):

* NaN rules: `NaN.propagate` (the first NaN operand in operand order,
  quieted; invalid iff some operand is signalling), the default NaN
  `NaN.default` (sign 1, quiet bit, payload 0: *QNaN floating-point
  indefinite*), and `NaN.convert` for conversions;
* `0 × ∞ + qNaN` returns the quiet addend without invalid (SDM Vol. 1
  Table 14-17), so `fmaZeroInfQNaN = false`;
* tininess after rounding; a subnormal operand raises the denormal flag;
* no input or output flushing (DAZ and FTZ are environment settings);
* underflow only when tiny and inexact (masked underflow; the environment
  layer handles unmasked underflow), and no conversion hook;
* float to integer out of range or NaN: the integer indefinite value
  `0x80…0`, raising invalid.
-/

namespace X86Float

/-- The `w`-bit integer indefinite value `0x80…0`. -/
def intIndefinite (w : Nat) : BitVec w := BitVec.ofNat w (2 ^ (w - 1))

/-- The x86-64 policy. -/
def x86Policy : IEEEFloat.Policy where
  nan :=
    { nan1 := fun a => NaN.propagate [a]
      nan2 := fun a b => NaN.propagate [a, b]
      nan3 := fun x y z => NaN.propagate [x, y, z]
      defaultNaN := NaN.default
      convert := NaN.convert }
  fmaZeroInfQNaN := false
  tininess := .afterRounding
  denormalOperand := true
  flushInput := fun _ => none
  flushOutput := fun _ => none
  exactTinyUnderflow := false
  convertHook := fun _ _ _ _ => none
  intInvalid := fun _ w _ => (intIndefinite w, { invalid := true })

end X86Float
