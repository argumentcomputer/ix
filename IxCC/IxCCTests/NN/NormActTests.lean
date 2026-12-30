/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxNN.Elemwise
import IxNN.RMSNorm
import IxNN.Softmax

/-!
# `IxCCTests.NN.NormActTests`: Batch-Invariance, Accuracy, Tail-Stability, & TCB Gates

Executable verification suite for `IxNN.{Elemwise, RMSNorm, Softmax}`:

1. **Multi-Batch & Multi-Dim Bit-Invariance Matrix:**
   Tests `RMSNorm`, `Softmax`, `SwiGLU`, `siluf`, `geluf`, `tanhf`, `addResidual`, and `mulElem`
   across ALL combinations of `B ∈ {1, 3, 8, 17}` and `d ∈ {1, 7, 16, 17, 256, 257, 513}`
   (plus multi-thread token partitions `[1, 16]`, `[5, 7, 5]`, `[3, 3, 3, 3, 5]` for `B = 17`),
   asserting **0 bit diffs** against single-token `B = 1` execution!
2. **Numerical Accuracy & Edge-Case Matrix:**
   - `RMSNorm` unit-variance accuracy (`|mean(y_i^2) - 1.0| < 1e-3`) across all `d`.
   - `Softmax` probability sum (`|∑ y_i - 1.0| < 1e-4`), simplex bounds, and extreme-logit
     stability (`[-1000, 0, +1000]`, `[-3e38, +3e38]`, all `-200`, all equal).
   - Portable `detMaxWord32` (`P0-3.1`) NaN propagation, `sNaN` quieting, and `±0.0f` commutativity.
   - Negative-tail & `±∞` stability (`P1-3.3`) at `x = -100.0f`, `x = -∞`, `x = +∞` for
     `siluRowF32`, `geluRowF32`, `swigluRowF32`, plus analytical spot checks.
3. **Programmatic Import-Closure & Axiom Hygiene Gates:**
   Verifies `IxNN.{Elemwise, RMSNorm, Softmax}` import ONLY `Init` and `IxFP`, and every
   headline theorem uses axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

namespace IxCCTests.NN.NormActTests

open Lean Elab Command
open IxFP.Word IxFP.Transcendental
open IxNN.Elemwise IxNN.RMSNorm IxNN.Softmax

/-! ## Deterministic Test-Vector Generation & Exact F32 Helpers -/

private def lcgNext (s : UInt32) : UInt32 := s * 1664525 + 1013904223

/-- Convert integer `k ∈ [-5000, 5000]` to deterministic `F32` `k / 1000.0f` via `IxFP.Word`. -/
private def f32Milli (k : Int) : UInt32 :=
  div32v (ofInt32 k).1 (ofInt32 1000).1

/-- Deterministic pseudo-random `F32` value in `[-2.5, +2.5]` from seed index `(tag, b, i)`. -/
private def detVal (tag b i : Nat) : UInt32 :=
  let h0 : UInt32 := (tag.toUInt32 * 2654435761) ^^^ (b.toUInt32 * 2246822519) ^^^ (i.toUInt32 * 3266489917)
  let h := lcgNext (lcgNext h0)
  let m : Int := ((h.toNat % 5001) : Int) - 2500
  f32Milli m

private def mkBatch (tag B d : Nat) : Array UInt32 :=
  Array.ofFn (n := B * d) fun idx => detVal tag (idx.val / d) (idx.val % d)

private def mkOnes (d : Nat) : Array UInt32 := Array.replicate d 0x3F80_0000

private def mkWeights (d : Nat) : Array UInt32 :=
  Array.ofFn (n := d) fun i => f32Milli (((i.val * 37 + 17) % 1500 : Nat) + 500)

/-- Deterministic input with every entry bounded away from zero (`|x[i]| ∈ [0.5, 2.5]`)
so `mean(x^2) ≥ 0.25` for every hidden dimension `d ≥ 1`, ensuring `eps / mean(x^2) ≪ 1e-3`. -/
private def mkUnitVarInput (d : Nat) : Array UInt32 :=
  Array.ofFn (n := d) fun i =>
    let h := lcgNext (lcgNext ((7 : UInt32) * 2654435761 ^^^ (i.val.toUInt32 * 3266489917)))
    let mag : Int := ((h.toNat % 2001) : Int) + 500
    f32Milli (if (h &&& 1) == 0 then mag else -mag)

private def hex32 (u : UInt32) : String :=
  String.ofList (Nat.toDigits 16 u.toNat)

private def f32IsFinite (u : UInt32) : Bool := (u &&& 0x7F80_0000) != 0x7F80_0000

private def f32AbsDiffLe (a b tol : UInt32) : Bool :=
  let diff := (sub32v a b) &&& 0x7FFF_FFFF
  f32IsFinite a && f32IsFinite b && (cmp32 diff tol != .gt)

private def countBitDiffs (a b : Array UInt32) : Nat := Id.run do
  if a.size != b.size then return max a.size b.size + 1
  let mut diffs := 0
  for i in [0:a.size] do
    if a[i]! != b[i]! then diffs := diffs + 1
  return diffs

/-! ## Test Suite Runner -/

private def eps1e5 : UInt32 := 0x3727_C5AC -- 1e-5f
private def tol1e3 : UInt32 := 0x3A83_126F -- 1e-3f
private def tol1e4 : UInt32 := 0x38D1_B717 -- 1e-4f
private def tol1e2 : UInt32 := 0x3C23_D70A -- 1e-2f
private def fOne   : UInt32 := 0x3F80_0000
private def fZero  : UInt32 := 0x0000_0000
private def fNeg0  : UInt32 := 0x8000_0000
private def fInf   : UInt32 := 0x7F80_0000
private def fNegInf : UInt32 := 0xFF80_0000
private def fQNaN  : UInt32 := 0x7FC0_0000

private def runAllTests : IO String := do
  let batches : List Nat := [1, 3, 8, 17]
  let dims : List Nat := [1, 7, 16, 17, 256, 257, 513]
  let mut totalElemChecks : Nat := 0
  let mut totalBitDiffs : Nat := 0
  let mut rmsAccuracyChecks : Nat := 0
  let mut softmaxSumChecks : Nat := 0

  -- 1. Full (B, d) batch-invariance matrix for RMSNorm, Softmax, SwiGLU, siluf, geluf, tanhf, addResidual, mulElem
  for d in dims do
    let w := mkWeights d
    let wOnes := mkOnes d
    for B in batches do
      let xs := mkBatch 1 B d
      let ys := mkBatch 2 B d
      let outAdd := addResidualBatchF32 xs ys B d
      let outMul := mulElemBatchF32 xs ys B d
      let outSilu := siluBatchF32 xs B d
      let outGelu := geluBatchF32 xs B d
      let outTanh := tanhBatchF32 xs B d
      let outSwiglu := swigluBatchF32 xs ys B d
      let outRms := rmsnormBatchF32 xs w eps1e5 B d
      let outSm := softmaxBatchF32 xs B d

      -- Check every token b < B against single-token B = 1 execution
      for b in [0:B] do
        let rx := IxNN.Elemwise.extractRowF32 xs d b
        let ry := IxNN.Elemwise.extractRowF32 ys d b
        let dAdd := countBitDiffs (IxNN.Elemwise.extractRowF32 outAdd d b) (addResidualBatchF32 rx ry 1 d)
        let dMul := countBitDiffs (IxNN.Elemwise.extractRowF32 outMul d b) (mulElemBatchF32 rx ry 1 d)
        let dSilu := countBitDiffs (IxNN.Elemwise.extractRowF32 outSilu d b) (siluBatchF32 rx 1 d)
        let dGelu := countBitDiffs (IxNN.Elemwise.extractRowF32 outGelu d b) (geluBatchF32 rx 1 d)
        let dTanh := countBitDiffs (IxNN.Elemwise.extractRowF32 outTanh d b) (tanhBatchF32 rx 1 d)
        let dSwiglu := countBitDiffs (IxNN.Elemwise.extractRowF32 outSwiglu d b) (swigluBatchF32 rx ry 1 d)
        let dRms := countBitDiffs (IxNN.RMSNorm.extractRowF32 outRms d b) (rmsnormBatchF32 rx w eps1e5 1 d)
        let dSm := countBitDiffs (IxNN.Softmax.extractRowF32 outSm d b) (softmaxBatchF32 rx 1 d)
        let dSum := dAdd + dMul + dSilu + dGelu + dTanh + dSwiglu + dRms + dSm
        if dSum != 0 then
          throw <| IO.userError s!"Bit diff detected at B={B} d={d} b={b}: add={dAdd} mul={dMul} silu={dSilu} gelu={dGelu} tanh={dTanh} swiglu={dSwiglu} rms={dRms} sm={dSm}"
        totalBitDiffs := totalBitDiffs + dSum
        totalElemChecks := totalElemChecks + 8 * d

      -- Multi-thread / dynamic-batching partition invariance for B = 17
      if B == 17 then
        for splits in [[1, 16], [5, 7, 5], [3, 3, 3, 3, 5]] do
          let pRms := rmsnormBatchPartitionedF32 xs w eps1e5 d splits
          let pSm := softmaxBatchPartitionedF32 xs d splits
          let dr := countBitDiffs pRms outRms
          let ds := countBitDiffs pSm outSm
          if dr != 0 || ds != 0 then
            throw <| IO.userError s!"Partition diff at d={d} splits={splits}: rms={dr} sm={ds}"

    -- 2. RMSNorm unit-variance accuracy check on each hidden dim d (unit weights, eps = 1e-5)
    let x0 := mkUnitVarInput d
    let yRms := rmsnormRowF32 x0 wOnes eps1e5
    for i in [0:d] do
      if !f32IsFinite yRms[i]! then
        throw <| IO.userError s!"Non-finite RMSNorm output at d={d} i={i}"
    let meanSqOut := div32v (sumSqKTile16C256F32 yRms) (ofInt32 d).1
    if !f32AbsDiffLe meanSqOut fOne tol1e3 then
      throw <| IO.userError s!"RMSNorm unit-variance check failed at d={d}: meanSqOut=0x{hex32 meanSqOut}"
    rmsAccuracyChecks := rmsAccuracyChecks + 1

    -- 3. Softmax sum ≈ 1.0f & simplex bounds check on each hidden dim d
    let ySm := softmaxRowF32 x0
    for i in [0:d] do
      let yi := ySm[i]!
      if !f32IsFinite yi || cmp32 yi fZero == .lt || cmp32 yi (f32Milli 1001) == .gt then
        throw <| IO.userError s!"Softmax simplex violation at d={d} i={i}"
    let smSum := IxNN.Softmax.leftSplitFold add32v fZero ySm.toList
    if !f32AbsDiffLe smSum fOne tol1e4 then
      throw <| IO.userError s!"Softmax sum check failed at d={d}: sum=0x{hex32 smSum}"
    softmaxSumChecks := softmaxSumChecks + 1

  -- 4. Extreme-logit Softmax stability (no overflow, no NaN, sum ≈ 1.0f)
  let extremeCases : List (String × Array UInt32) := [
    ("[-1000, 0, +1000]", #[0xC47A_0000, 0x0000_0000, 0x447A_0000]),
    ("[-3e38, +3e38]", #[0xFF61_AE14, 0x7F61_AE14]),
    ("all -200.0f", #[0xC348_0000, 0xC348_0000, 0xC348_0000, 0xC348_0000]),
    ("single 0x7F7F_FFFF (F32_MAX)", #[0x7F7F_FFFF]),
    ("single 0xFF7F_FFFF (-F32_MAX)", #[0xFF7F_FFFF])
  ]
  for (label, row) in extremeCases do
    let y := softmaxRowF32 row
    for i in [0:y.size] do
      if !f32IsFinite y[i]! then
        throw <| IO.userError s!"Extreme Softmax non-finite for {label} at i={i}"
    let s := IxNN.Softmax.leftSplitFold add32v fZero y.toList
    if !f32AbsDiffLe s fOne tol1e4 then
      throw <| IO.userError s!"Extreme Softmax sum != 1 for {label}"

  -- 5. Portable detMaxWord32 (P0-3.1) checks
  if detMaxWord32 fQNaN fZero != fQNaN then
    throw <| IO.userError "detMaxWord32 failed left-NaN propagation"
  if detMaxWord32 fZero 0x7F80_0001 != fQNaN then
    throw <| IO.userError "detMaxWord32 failed right-sNaN quieting"
  if detMaxWord32 fNeg0 fZero != fZero || detMaxWord32 fZero fNeg0 != fZero then
    throw <| IO.userError "detMaxWord32 failed signed-zero commutativity"

  -- 6. Negative-tail & ±∞ stability (P1-3.3): x = -100.0f (0xC2C8_0000), -∞ (0xFF80_0000), +∞ (0x7F80_0000)
  let xNeg100 : UInt32 := 0xC2C8_0000
  let siluNeg100 := (siluRowF32 #[xNeg100])[0]!
  let geluNeg100 := (geluRowF32 #[xNeg100])[0]!
  let swigluNeg100 := (swigluRowF32 #[xNeg100] #[fOne])[0]!
  let tolTail : UInt32 := 0x0D80_0000 -- ~2^-100
  if !f32AbsDiffLe siluNeg100 fZero tolTail then
    throw <| IO.userError s!"silu(-100.0f) unstable: 0x{hex32 siluNeg100}"
  if !f32AbsDiffLe geluNeg100 fZero tolTail then
    throw <| IO.userError s!"gelu(-100.0f) unstable: 0x{hex32 geluNeg100}"
  if !f32AbsDiffLe swigluNeg100 fZero tolTail then
    throw <| IO.userError s!"swiglu(-100.0f, 1.0f) unstable: 0x{hex32 swigluNeg100}"
  if (siluRowF32 #[fNegInf])[0]! != fNeg0 || (siluRowF32 #[fInf])[0]! != fInf then
    throw <| IO.userError "siluf ±∞ guard mismatch"
  if (geluRowF32 #[fNegInf])[0]! != fNeg0 || (geluRowF32 #[fInf])[0]! != fInf then
    throw <| IO.userError "geluf ±∞ guard mismatch"
  if (swigluRowF32 #[fNegInf] #[fOne])[0]! != fNeg0 then
    throw <| IO.userError "swiglu(-∞, 1.0f) mismatch"

  -- 7. Analytical activation spot checks: silu(1) ≈ 0.73106, gelu(1) ≈ 0.84119, tanh(1) ≈ 0.76159
  if !f32AbsDiffLe (siluRowF32 #[fOne])[0]! (f32Milli 731) tol1e2 then
    throw <| IO.userError "silu(1.0f) accuracy check failed"
  if !f32AbsDiffLe (geluRowF32 #[fOne])[0]! (f32Milli 841) tol1e2 then
    throw <| IO.userError "gelu(1.0f) accuracy check failed"
  if !f32AbsDiffLe (tanhRowF32 #[fOne])[0]! (f32Milli 762) tol1e2 then
    throw <| IO.userError "tanh(1.0f) accuracy check failed"

  pure s!"PASS NormActTests: {totalElemChecks} elementwise/norm/softmax bit comparisons across B∈{batches} × d∈{dims} ({totalBitDiffs} bit diffs), {rmsAccuracyChecks}/7 RMSNorm unit-variance checks, {softmaxSumChecks}/7 Softmax sum checks, 5/5 extreme-logit checks, detMaxF32 P0-3.1 checks, negative-tail (-100/-∞/+∞) P1-3.3 checks"

#eval show CommandElabM Unit from do
  let msg ← liftIO runAllTests
  logInfo m!"{msg}"

/-! ## Programmatic Import-Closure & Axiom Hygiene Gates -/

private def importClosure (env : Environment) (root : Name) : Array Name := Id.run do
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

private def requireClosure (root : Name) (ok : Name → Bool) (what : String) : CommandElabM Unit := do
  let env ← getEnv
  unless env.header.moduleNames.contains root do
    throwError m!"{root} is not imported"
  for m in importClosure env root do
    unless ok m do
      throwError m!"{root} imports forbidden module {m}: {what}"

private def requireStandardAxioms (names : List Name) : CommandElabM Unit := do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in names do
    let env ← getEnv
    unless env.contains n do
      throwError m!"missing expected theorem {n}"
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError m!"{n} uses non-standard axiom {ax}"

#eval requireClosure `IxNN.Elemwise
  (fun m => (`Init).isPrefixOf m || (`IxFP).isPrefixOf m || m == `IxNN.Elemwise)
  "IxNN.Elemwise must import ONLY Init and IxFP"

#eval requireClosure `IxNN.RMSNorm
  (fun m => (`Init).isPrefixOf m || (`IxFP).isPrefixOf m || m == `IxNN.RMSNorm)
  "IxNN.RMSNorm must import ONLY Init and IxFP"

#eval requireClosure `IxNN.Softmax
  (fun m => (`Init).isPrefixOf m || (`IxFP).isPrefixOf m || m == `IxNN.Softmax)
  "IxNN.Softmax must import ONLY Init and IxFP"

#eval requireStandardAxioms [
  -- IxNN.Elemwise
  `IxNN.Elemwise.elemwise_unary_batch_invariant,
  `IxNN.Elemwise.elemwise_binary_batch_invariant,
  `IxNN.Elemwise.elemwise_batch_invariant,
  `IxNN.Elemwise.elemwise_batch_chunk_invariant,
  `IxNN.Elemwise.elemwise_binary_batch_chunk_invariant,
  `IxNN.Elemwise.addResidual_finite,
  `IxNN.Elemwise.mulElem_finite,
  `IxNN.Elemwise.expf_nonpos_finite_bounds,
  `IxNN.Elemwise.siluf_finite_bound,
  `IxNN.Elemwise.siluf_finite,
  `IxNN.Elemwise.siluRow_finite,
  `IxNN.Elemwise.swiglu_finite_of_finite,
  `IxNN.Elemwise.tanhf_finite_bound,
  `IxNN.Elemwise.tanhf_finite,
  `IxNN.Elemwise.tanhRow_finite,
  `IxNN.Elemwise.geluf_finite,
  `IxNN.Elemwise.geluRow_finite,
  -- IxNN.RMSNorm
  `IxNN.RMSNorm.rmsnorm_batch_invariant,
  `IxNN.RMSNorm.rmsnorm_batch_chunk_invariant,
  `IxNN.RMSNorm.rmsnorm_batch_partition_invariant,
  `IxNN.RMSNorm.sumSqKTile16C256F32_bound,
  `IxNN.RMSNorm.rmsnorm_meanSq_bound,
  `IxNN.RMSNorm.rmsnorm_arg_ge_eps,
  `IxNN.RMSNorm.rsqrtf_pos_finite_bounds,
  `IxNN.RMSNorm.rmsnorm_finite_noNaN,
  `IxNN.RMSNorm.rmsnorm_finite_noNaN_std,
  -- IxNN.Softmax
  `IxNN.Softmax.detMaxWord32_eq_detMaxF32,
  `IxNN.Softmax.detMaxWord32_nanRel_congr,
  `IxNN.Softmax.detMaxWord32_noSNaN,
  `IxNN.Softmax.detMaxWord32_signed_zero_comm,
  `IxNN.Softmax.softmax_batch_invariant,
  `IxNN.Softmax.softmax_batch_chunk_invariant,
  `IxNN.Softmax.softmax_batch_partition_invariant,
  `IxNN.Softmax.softmaxMaxF32_attained_ge,
  `IxNN.Softmax.softmax_shift_nonpos,
  `IxNN.Softmax.softmax_denom_ge_one,
  `IxNN.Softmax.softmax_finite_noNaN
]

end IxCCTests.NN.NormActTests
