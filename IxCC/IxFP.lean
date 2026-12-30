/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Spec
import IxFP.Word
import IxFP.Transcendental
import IxFP.Bridge

/-!
# `IxFP`: Single-Carrier Deterministic IEEE-754 & ML Floating-Point Library

Mirrors `IxMP`'s in-tree layout inside `IxCC/`:

* `IxFP.Spec` (`Init`-only, fenced by `IxCCTests.Fences.IxFPGuards`):
  IEEE-754 formats (`F16`, `BF16`, `F32`, `F64`, `FP8_E5M2`), ML formats & exact
  superaccumulators (`FP8_E4M3FN`, `MX_E8M0`, `NVFP4_E2M1`, `QuireI32`, `QuireI64`),
  `x86Policy` (`MXCSR = 0x1F80`), `Environment`/`Flags`, `TwoSumExact`,
  `TwoProductExact`, and `NaNRel` / `~_qNaN` congruence + `noSNaN` ingress.
* `IxFP.Word` (`Init` + `IxFP.Spec` only):
  pure `UInt32`/`UInt64` SoftFloat proved equivalent to `IxFP.Spec` (including
  `cvttW_eq_spec` and `toInt64Exact32`/`64`).
* `IxFP.Transcendental`:
  pure-Lean FMA transcendentals (`expf`, `rsqrtf`, `tanhf`, `siluf`, `geluf`,
  `ropeSinf`, `ropeCosf`), strict `< 0.5 ULP` `expfCore`, and domain-discharge lemmas.
* `IxFP.Bridge`:
  canonical `+qNaN` constants, `MXCSR = 0x1F80`, `fpContract`, `Bits ↔ UInt32/UInt64`,
  and `TensorDType` aligned with `crates/ixon/src/tensor_blob.rs` (`0xE9 14`).
-/
