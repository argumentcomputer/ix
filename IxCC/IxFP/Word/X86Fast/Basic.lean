/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Basic
import IxFP.Word.IEEEFast.Core
import IxFP.Word.IEEEFast.Round
import IxFP.Spec.X86.Ref.Correct
import IxFP.Word.IEEEFast.Log2
import IxFP.Spec.IEEE.Spec.Bijection
import IxFP.Spec.IEEE.Spec.Value
import IxFP.Spec.X86.Spec.NaN

open IEEEFloat

/-! The architecture-neutral part is in `IEEEFloat.Fast.Basic`; this module has the x86-specific rest. -/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

variable {f : Format}

theorem propagate2_none {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    NaN.propagate [a, b] = none := by
  simp [NaN.propagate, List.find?, ha, hb]

theorem propagate1_none {a : Bits f} (ha : a.isNaN = false) :
    NaN.propagate [a] = none := by
  simp [NaN.propagate, List.find?, ha]

theorem propagate3_none {a b c : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hc : c.isNaN = false) : NaN.propagate [a, b, c] = none := by
  simp [NaN.propagate, List.find?, ha, hb, hc]

end Fast
end X86Float
