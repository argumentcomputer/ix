import Ix.Cert.MultiStark.VerifierRefinement.Basic
import Ix.Cert.MultiStark.VerifierRefinement.Ood
import Ix.Cert.MultiStark.VerifierRefinement.Transcript
import Ix.Cert.MultiStark.VerifierRefinement.Batch

/-! # Endpoint 1 native Lean verifier refinement (`Ix.Cert.MultiStark.VerifierRefinement`)

Umbrella module for the refinement of the Mathlib-free Protocol `v6` batch verifier
`Ix.Cert.MultiStark.verifyBatch` to CertiFRI's `CertiFri.Stark.verifyBatchTensor`.

* `VerifierRefinement.Basic`: canonical byte encodings (round trip and injectivity),
  `ChallengerState` against `challenger3V6Batch`, the `v6` preamble state
  `v6BatchInit`, the `toCertiFri` translation, and the accumulator, power and
  extension-arithmetic bridges.
* `VerifierRefinement.Ood`: the per-circuit out-of-domain check `checkCircuitOod` refines
  `CertiFri.Stark.circuitOk` (`checkCircuitOod_refines_circuitOk`). The parts are the selectors,
  the constraint-graph sweep, the grouped LogUp composition in `Fp^3[Y]/(Y^3 - Y - 1)` and the
  quotient recombination.
* `VerifierRefinement.Transcript`: the batch and per-shard Fiat–Shamir transcripts against
  `challenger3V6Batch` (`batchChallenger_refines`, `shardAirChallenges_refines`).
* `VerifierRefinement.Batch`: `verifyBatch_refines_verifyBatchTensor` and its byte-level corollary
  `verifyBatchBytes_refines_verifyBatchTensor`. The residual hypotheses C1 (`shapeOk`) and
  C6 (`ShardPcsOk`) are explicit; see that module.
-/
