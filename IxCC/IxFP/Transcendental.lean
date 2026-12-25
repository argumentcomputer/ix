/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Transcendental.FastNN
import IxFP.Transcendental.CoreMath
import IxFP.Transcendental.Domains

/-!
# `IxFP.Transcendental`

Pure-Lean deterministic elementary functions compiled through `IxFP.Word`
(zero `libm`, zero `Float32`, zero `@[extern]`):

* Fast NN (`≤ 1–2 ULP`, branchless FMA polynomials): `expf`, `rsqrtf`, `tanhf`,
  `siluf`, `geluf`, `ropeSinf`, `ropeCosf`.
* Strict `< 0.5 ULP` CORE-MATH: `expfCore` (`F64` + Ziv check + double-double fallback).
* Domain-discharge lemmas (`Domains`): Softmax (`s - m ≤ 0`), RMSNorm
  (`meanSq + ε ≥ ε > 0`), RoPE (`pos < L_max`).
-/
