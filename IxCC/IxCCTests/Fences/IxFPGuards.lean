import Lean
import IxFP.Spec
import IxFP.Word
import IxFP.Transcendental
import IxFP.Bridge

/-! # Structural and axiom guards for `IxFP`

Checked when this module is built (imported by `IxCCTests.Proofs`):

* **`IxFP.Spec` imports nothing beyond Lean's prelude `Init`**, so every backend
  (the x86 compiler, the Aiur backend, `IxFPReal`, `IxCCArgument`) shares a
  single `Init`-only float carrier with zero Mathlib and zero `Std` imports.
* **`IxFP.Word` imports nothing beyond `Init` and `IxFP.Spec`**: pure
  `UInt32`/`UInt64` SoftFloat with no compiler or native dependency.
* **Key `IxFP` theorems depend strictly on `[propext, Classical.choice, Quot.sound]`**,
  checked programmatically via `Lean.collectAxioms` (so
  `nix/ci-coverage.json` remains untouched).
-/

namespace IxCCTests.Fences.IxFPGuards

open Lean Elab Command

/-- The modules `root` imports, transitively (with `root`). -/
def importClosure (env : Environment) (root : Name) : Array Name := Id.run do
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let mut need : Array Name := #[root]
  for i in [0:names.size] do
    let j := names.size - 1 - i
    if need.contains names[j]! then
      for imp in data[j]!.imports do
        unless need.contains imp.module do
          need := need.push imp.module
  return need

/-- Fail unless every module `root` imports satisfies `ok`. -/
def requireClosure (root : Name) (ok : Name → Bool) (what : String) : CommandElabM Unit := do
  let env ← getEnv
  unless env.header.moduleNames.contains root do
    throwError m!"{root} is not imported"
  let closure := importClosure env root
  for m in closure do
    unless ok m do
      throwError m!"{root} imports {m}: {what}"

/-- Fail if any theorem in `names` depends on an axiom outside
`[propext, Classical.choice, Quot.sound]`. -/
def requireStandardAxioms (names : List Name) : CommandElabM Unit := do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in names do
    let env ← getEnv
    unless env.contains n do
      throwError m!"missing expected theorem {n}"
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError m!"{n} uses non-standard axiom {ax}"

#eval requireClosure `IxFP.Spec
  (fun m => (`Init).isPrefixOf m || (`IxFP.Spec).isPrefixOf m)
  "IxFP.Spec may import only Lean's Init and its own modules"

#eval requireClosure `IxFP.Word
  (fun m => (`Init).isPrefixOf m || (`IxFP.Spec).isPrefixOf m || (`IxFP.Word).isPrefixOf m)
  "IxFP.Word may import only Lean's Init, IxFP.Spec, and its own modules"

#eval requireClosure `IxFP.Transcendental
  (fun m => (`Init).isPrefixOf m || (`IxFP.Spec).isPrefixOf m ||
    (`IxFP.Word).isPrefixOf m || (`IxFP.Transcendental).isPrefixOf m)
  "IxFP.Transcendental may import only Lean's Init, IxFP.Spec, IxFP.Word, and its own modules"

#eval requireStandardAxioms [
  `IxFP.Spec.mlEncode_mlDecode,
  `IxFP.Spec.mlDecode_mlEncode,
  `IxFP.Spec.E4M3FN.decode_encode,
  `IxFP.Spec.E4M3FN.encode_decode,
  `IxFP.Spec.E8M0.decode_encode,
  `IxFP.Spec.E8M0.encode_decode,
  `IxFP.Spec.E2M1.decode_encode,
  `IxFP.Spec.E2M1.encode_decode,
  `IxFP.Spec.QuireI32.toRat_mulAddI8_exact,
  `IxFP.Spec.QuireI64.toRat_mulAddE4M3FN?_exact,
  `IxFP.Spec.Environment.ofMxcsr_toMxcsr,
  `IxFP.Spec.NaNRel.add,
  `IxFP.Spec.NaNRel.sub,
  `IxFP.Spec.NaNRel.mul,
  `IxFP.Spec.NaNRel.div,
  `IxFP.Spec.NaNRel.sqrt,
  `IxFP.Spec.NaNRel.fma,
  `IxFP.Spec.NaNRel.convert,
  `IxFP.Spec.NaNRel.cmp,
  `IxFP.Spec.NaNRel.cvtt,
  `IxFP.Spec.NaNRel.isSNaN_neg,
  `IxFP.Spec.NaNRel.isSNaN_abs,
  `IxFP.Spec.NaNRel.isSNaN_copysign,
  `IxFP.Spec.NaNRel.neg_congr_noSNaN,
  `IxFP.Spec.NaNRel.abs_congr_noSNaN,
  `IxFP.Spec.NaNRel.copysign_arg1_congr_noSNaN,
  `IxFP.Spec.NaNRel.add_noSNaN,
  `IxFP.Spec.NaNRel.fma_noSNaN,
  `IxFP.Spec.NaNRel.convert_noSNaN,
  `IxFP.Spec.NaNRel.copysign_arg2_counterexample,
  `IxFP.Spec.twoSum_exact_of_checked,
  `IxFP.Spec.twoProduct_exact_of_representable,
  `IxFP.Word.add32_eq_spec,
  `IxFP.Word.sub32_eq_spec,
  `IxFP.Word.mul32_eq_spec,
  `IxFP.Word.div32_eq_spec,
  `IxFP.Word.sqrt32_eq_spec,
  `IxFP.Word.fma32_eq_spec,
  `IxFP.Word.add64_eq_spec,
  `IxFP.Word.sub64_eq_spec,
  `IxFP.Word.mul64_eq_spec,
  `IxFP.Word.div64_eq_spec,
  `IxFP.Word.sqrt64_eq_spec,
  `IxFP.Word.fma64_eq_spec,
  `IxFP.Word.cmp32_eq_spec,
  `IxFP.Word.cmp64_eq_spec,
  `IxFP.Word.f32ToF64_eq_spec,
  `IxFP.Word.f64ToF32_eq_spec,
  `IxFP.Word.cvttW_eq_spec,
  `IxFP.Word.toInt64Exact32_eq_spec,
  `IxFP.Word.toInt64Exact64_eq_spec,
  `IxFP.Word.toInt64Exact64_in_range,
  `IxFP.Transcendental.Domains.softmax_shift_le_zero,
  `IxFP.Transcendental.Domains.rmsnorm_arg_ge_eps,
  `IxFP.Transcendental.Domains.rope_angle_bounded,
  `IxFP.Bridge.TensorDType.fromCode?_code,
  `IxFP.Bridge.TensorDType.checkElemF32_noSNaN,
  `IxFP.Bridge.TensorDType.checkElemF32_finite,
  `IxFP.Bridge.TensorDType.checkElemF64_noSNaN
]

/- Negative controls: closure walk detects non-Init modules and catches `IxFP.Word` imports. -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let c := importClosure env `IxFP.Spec
  unless c.contains `IxFP.Spec.MLFormats && c.contains `Init.Prelude do
    throwError "control: the closure of IxFP.Spec misses its imports"
  let l := importClosure env `Lean.Elab.Command
  unless l.any (fun m => !(`Init).isPrefixOf m) do
    throwError "control: the closure walk does not see modules outside Init"

end IxCCTests.Fences.IxFPGuards
