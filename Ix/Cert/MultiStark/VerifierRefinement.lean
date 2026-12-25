import Ix.Cert.MultiStark.VerifierRefinement.Basic
import Ix.Cert.MultiStark.VerifierRefinement.Ood
import Ix.Cert.MultiStark.VerifierRefinement.Transcript
import Ix.Cert.MultiStark.VerifierRefinement.Shape
import Ix.Cert.MultiStark.VerifierRefinement.Pcs
import Ix.Cert.MultiStark.VerifierRefinement.Batch

/-! # Inner Aiur Protocol `v6` native Lean verifier refinement (`Ix.Cert.MultiStark.VerifierRefinement`)

Umbrella module for the refinement of the Mathlib-free **inner Aiur Protocol `v6` batch verifier**
`Ix.Cert.MultiStark.verifyBatch` / `verifyBatchTensorCapped` (`logFinalPolyLen = 0`,
`maxLogArity = 1`, binary folding) to CertiFRI's `Cryptix.CertiFRI.Stark.verifyBatchTensor` with
**C1 (`shapeOk`) and C6 (`verifyClaimsFromTensor`, `widthsOk`, `logMaxHeight ≤ 32`) discharged**.
Multi-arity Endpoint 1 shrunk proofs (`maxLogArity = 3`, `logFinalPolyLen = 8`) and `v6-zk`
hiding-PCS proofs require the multi-arity verifier extension and are not verified by this binary
Protocol `v6` batch verifier.

* `VerifierRefinement.Basic`: canonical byte encodings (round trip and injectivity),
  `ChallengerState` against `challenger3V6Batch`, the `v6` preamble state
  `v6BatchInit`, the `toCertiFri` translation, and the accumulator, power and
  extension-arithmetic bridges.
* `VerifierRefinement.Ood`: the per-circuit out-of-domain check `checkCircuitOod` refines
  `Cryptix.CertiFRI.Stark.circuitOk` (`checkCircuitOod_refines_circuitOk`). The parts are the selectors,
  the constraint-graph sweep, the grouped LogUp composition in `Fp^3[Y]/(Y^3 - Y - 1)` and the
  quotient recombination.
* `VerifierRefinement.Transcript`: the batch and per-shard Fiat–Shamir transcripts against
  `challenger3V6Batch` (`batchChallenger_refines`, `shardAirChallenges_refines`).
* `VerifierRefinement.Shape`: discharges residual **C1** (`Cryptix.CertiFRI.Stark.shapeOk`,
  `shard_shapeOk`) and extracts `PcsInputsSpec` from `buildPcsInputsWithOpts?`.
* `VerifierRefinement.Pcs`: discharges the full PCS verification of residual **C6**
  (`Cryptix.CertiFRI.Fri.verifyClaimsFromTensor`, including `widthsUniform`, `openingClaims` equality,
  `shardFriChallenges` = `transcriptFromTensor`, `widthsOk` derived from `prunedMmcs` Merkle
  openings, and `logMaxHeight ≤ 32`).
* `VerifierRefinement.Batch`:
  - `verifyBatch_refines_verifyBatchTensor` and `verifyBatchBytesUnpinned_refines_verifyBatchTensor`
    (C1 and C6 PCS completely discharged; only the explicit 1-line arithmetic cap
    `shardTensorChallengeCapOk`, i.e. `kCol + kOpen ≤ 32`, remains because the closure-manifest-pinned
    `verifyBatch` definition is untouched);
  - `verifyBatchTensorCapped_refines_verifyBatchTensor` and
    `verifyBatchBytesTensorCappedUnpinned_refines_verifyBatchTensor` (**zero** residual hypotheses).
-/
