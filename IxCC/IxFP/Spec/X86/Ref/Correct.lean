/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Ref.RoundCorrect
import IxFP.Spec.IEEE.Ref.BasicCorrect
import IxFP.Spec.X86.Ref.Ops

open IEEEFloat

/-!
# Correctness of the reference implementation at `x86Policy`

`IEEEFloat.Ref.add_eq_spec` and the rest prove the generic reference
implementation equal to the specification for every policy.  Division and
square root also need the policy's two-operand and one-operand NaN rules to
return `none` only when no operand is a NaN; this module proves that of the
x86 rules (`NaN.propagate_none`) and states the two instances.
-/

namespace X86Float

variable {f : Format}

/-- `NaN.propagate` returns `none` only when no operand is a NaN. -/
theorem NaN.propagate_none {ops : List (Bits f)} (h : NaN.propagate ops = none) :
    ∀ x ∈ ops, x.isNaN = false := by
  unfold NaN.propagate at h
  split at h
  · rename_i hf
    intro x hx
    have := List.find?_eq_none.mp hf x hx
    simpa using this
  · cases h

namespace SSE

theorem ref_div_eq_spec (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.div x86Policy f rm a b = Spec.div x86Policy f rm a b :=
  IEEEFloat.Ref.div_eq_spec x86Policy f rm (fun a b h => NaN.propagate_none h b (by simp)) a b

theorem ref_sqrt_eq_spec (f : Format) (rm : RoundingMode) (a : Bits f) :
    Ref.sqrt x86Policy f rm a = Spec.sqrt x86Policy f rm a :=
  IEEEFloat.Ref.sqrt_eq_spec x86Policy f rm (fun a h => NaN.propagate_none h a (by simp)) a

end SSE

end X86Float
