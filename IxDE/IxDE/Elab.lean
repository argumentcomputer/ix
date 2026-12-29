import IxDE.Elab.PreIxonBridge
import IxDE.Elab.WarmEnv
import IxDE.Elab.ProofOps

/-!
# `IxDE.Elab` — Gate G2 Warm Elaboration & Proof Workbench Barrel Module

Re-exports:
- `IxDE.Elab.PreIxonBridge`: Dual `.lean` & `.ixp` (`PreIxon` `E9 1D`) → `VerifyElabV2` + `ElabClaimV2` + `verifyPairedElabV2`
- `IxDE.Elab.WarmEnv`: Warm frozen `LoadedImportEnv` cache (`E9 1C`), frozen-base/overlay split, cooperative `CancelToken`
- `IxDE.Elab.ProofOps`: Structured `declarations`/`show`/`context`/`goals`, `B2M16` `nearestSorryConstants`,
  isolated-baseline `verify`, warm multi-decl `prove-session` (`E9 0E`) with 8-try CAS rebase, & `extract-*`
-/
