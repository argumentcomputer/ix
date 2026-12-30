/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Format
import IxFP.Spec.IEEE.Policy
import IxFP.Spec.IEEE.Spec.Value
import IxFP.Spec.IEEE.Spec.Bijection
import IxFP.Spec.IEEE.Spec.Round
import IxFP.Spec.IEEE.Spec.Basic
import IxFP.Spec.IEEE.Spec.Generic
import IxFP.Spec.IEEE.Ref.Basic
import IxFP.Spec.IEEE.Ref.Round
import IxFP.Spec.IEEE.Ref.Generic
import IxFP.Spec.IEEE.Ref.BasicCorrect
import IxFP.Spec.IEEE.Ref.RoundCorrect
import IxFP.Spec.IEEE.C.Basic
import IxFP.Spec.IEEE.C.NaNRel
import IxFP.Spec.IEEE.C.Permitted
import IxFP.Spec.IEEE.Theory.BitFields
import IxFP.Spec.IEEE.Theory.Grid
import IxFP.Spec.IEEE.Theory.Representable
import IxFP.Spec.IEEE.Theory.Tininess
import IxFP.Spec.X86.Policy
import IxFP.Spec.X86.Spec.NaN
import IxFP.Spec.X86.Spec.Ops
import IxFP.Spec.X86.Ref.Ops
import IxFP.Spec.X86.Ref.Correct
import IxFP.Spec.X86.Theory.ClassTables
import IxFP.Spec.MLFormats
import IxFP.Spec.Environment
import IxFP.Spec.NaNRel
import IxFP.Spec.ErrorFree

/-!
# `IxFP.Spec`: `Init`-Only Single-Carrier IEEE-754 & ML Float Specification

Imports **nothing** beyond Lean's `Init` (enforced at build time by
`IxCCTests.Fences.IxFPGuards`). Provides:

* Binary interchange formats (`Format`, `Bits f := BitVec f.width`, lossless
  `Value f` bijection for `F16`, `BF16`, `F32`, `F64`, `FP8_E5M2`).
* ML formats & exact superaccumulators (`FP8_E4M3FN`, `MX_E8M0`, `NVFP4_E2M1`,
  `QuireI32`, `QuireI64`) and unified `MLFormat` lossless bijection across all
  10 formats (`mlDecode_mlEncode`, `mlEncode_mlDecode`, `mlToRat?`).
* `x86Policy` (`MXCSR = 0x1F80`), `Environment`, `Flags`, `TwoSumExact`, and
  `TwoProductExact` directly over `Init.Data.Rat`.
* `NaNRel` / `~_qNaN` equivalence, congruence for `{+, -, *, /, sqrt, fma, fcvt, cmp}`,
  and explicit `noSNaN` ingress theorems for `{neg, abs, copysign}`.
-/

namespace IxFP
namespace Spec

export IEEEFloat (Format Bits Value RoundingMode Flags decode encode decode_encode encode_decode)
export IEEEFloat.Spec (Cmp)
export X86Float (x86Policy intIndefinite)

abbrev f16Format : Format := IEEEFloat.Format.binary16
abbrev bf16Format : Format := IEEEFloat.Format.bfloat16
abbrev f32Format : Format := IEEEFloat.Format.binary32
abbrev f64Format : Format := IEEEFloat.Format.binary64

end Spec
end IxFP
