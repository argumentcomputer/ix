import IxCCAiur.FirFacts
import IxCCAiur.Lower
import IxCCAiur.Gadgets
import IxCCAiur.Backward
import IxCCAiur.Compose
import IxCCAiur.World
import IxCCAiur.Claim
import IxCCAiur.Progress
import IxCCAiur.Instance
import IxCCAiur.Fib
import IxCCAiur.Gcd
import IxCCAiur.Roots
import IxCCAiur.Hints
import IxCCAiur.Schedule
import IxCCAiur.ScheduleJson
import IxCCAiur.IxonSchedule
import IxCCAiur.FuelErase
import IxCCAiur.DeadFieldErase
import IxCCAiur.SplitFastpath
import IxCCAiur.PolyFunSpecialize
import IxCCAiur.PolyShapeInfer
import IxCCAiur.TypedRep
import IxCCAiur.PtrEqReflect
import IxCCAiur.Peephole
import IxCCAiur.InlineFuse
import IxCCAiur.TypedLower
import IxCCAiur.TypedWorld
import IxCCAiur.TypedGadgets
import IxCCAiur.Blake3Spec
import IxCCAiur.Blake3KeyedSpec
import IxCCAiur.InlineFuseProof
import IxCCAiur.InlineFuseCheck
import IxCCAiur.TypedBackward
import IxCCAiur.FirPassCompose
import IxCCAiur.StructuredEntryProof
import IxCCAiur.RecursiveEntrySound
import IxCCAiur.AggrRangeABISound
import IxCCAiur.TypedClaim
import IxCCAiur.PolySpec
import IxCCAiur.TypedClaimExt
import IxCCAiur.PolyContainer
import IxCCAiur.GuessLower
import IxCCAiur.GuessLowerProof
import IxCCAiur.PartialEval
import IxCCAiur.PartialEvalProof
import IxCCAiur.FieldLower
import IxCCAiur.FieldLowerProof
import IxCCAiur.WitnessIO
import IxCCAiur.WitnessIOProofs
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.KernelPrimSpec
import IxCCAiur.KernelPrimLink
import IxCCAiur.BytesPrimSpec
import IxCCAiur.BytesPrimLink
import IxCCAiur.CodecPrimSpec
import IxCCAiur.CodecPrimLink
import IxCCAiur.CodecAdapterWorld
import IxCCAiur.DigestSourceFallbackProof
import IxCCAiur.ContainerPrimSpec
import IxCCAiur.ContainerPrimLink
import IxCCAiur.BigNatLower
import IxCCAiur.BigNatProof
import IxCCAiur.BigNatGlMulProof
import IxCCAiur.GoldilocksLimbMulSourceProof
import IxCCAiur.TypedWordBackward
import IxCCAiur.CompiledCert
import IxCCAiur.ArtifactReplay
import IxCCAiur.EvalAbi
import IxCCAiur.Driver
import IxCCAiur.GroundCompose
import IxCCAiur.Audit

/-! # IxCCAiur: Certified Lean-to-Formal-Aiur Compiler

Standalone Lake package (`ix-cc-aiur`) bridging `IxCC.Fir` to Formal Aiur (`Aiur.Modules.Program`)
so `IxCC` and `IxCK` stay strictly Mathlib-free while `IxCCAiur` composes `IxCC` with `Aiur`
(Mathlib algebraic field hierarchy). Nothing in `Ix`, `IxCK`, or `IxCC` imports `IxCCAiur`.

### Pipeline & Certified Passes
1. **Frontend contract (`open scoped Ix.Circuit`):** pure Lean 4 annotations emit sidecar
   schedules and Tier-2 guesses (`ix compile --circuit-schedule-out --circuit-guesses-out`)
   without changing Ixon addresses or expanding the TCB.
2. **Front-half recheck:** `IxCC.Recheck.ingress` / `produceFir` / `runFir` produces a
   certified `IxCC.Fir.Program`.
3. **Certified lowering & optimization:** `GuessLower` → `TypedLower` + `Peephole` →
   `InlineFuse` → `PartialEval` → `FieldLower` / `CompressionIntrinsics` / `WitnessIO`
   (existential NP advice checked in-circuit), targeting Goldilocks (`IxVM-C` and Endpoint 1
   STARK shrinker), BN254 `Fr`, or BLS12-381 `Fr` (legacy pairing demonstrations).
4. **Single-source compiled `IxVM-C` (default in 0.5):** compiles `IxCK` directly into the
   shipped `IxVM-C` circuit pinned in `tools/formal-aiur.keys` (`ixvm-c`, `ixvm-c-pin`,
   `aggregation-c`), with `CompiledIxVMClosureManifest` (202 roots, standard Lean axioms only)
   and all 4 `IxCCAiur.Frontend.*` circuits certified separately. See `IxCCAiur/README.md` for
   CLI commands and `docs/claims.md` for the exact open adapter/composition assumptions. -/
