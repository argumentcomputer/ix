# IxVM-A Refinement (`IxVMRefinement/`): Isolated Independent-TCB Soundness Proof

> **TCB Isolation Notice:** This proof tree (`IxVMRefinement/`, planned to be renamed
> `IxVMARefinement/` in the post-merge namespace refactor) proves source-to-circuit soundness
> for **IxVM-A** (the standalone Aiur-authored bootstrapping program in `IxVM/`). It is
> **NOT** part of the default Release 0.5.0 compiled **IxVM-C** (`IxCC` → `IxCCAiur`)
> proving/verification path or the `Ix/Cli/` verification runtime.

## Role in the Architecture

1. **Independent Non-Circular Soundness Proof:** `IxVMRefinement/` proves end-to-end
   soundness of `IxVM::verify_claim` (`IxVMRefinement.Endpoint.{ComposedResidual,ConditionalShards}`)
   directly against `IxCK` and `Aiur`, with zero dependency on `IxCC` or `IxCCAiur`.
2. **Machine-Checked TCB Disjointness (`Scripts/CheckTcbDisjointness.lean`):**
   - **Fence 1 (Forward):** **0** direct and **0** transitive imports from `IxVM/` or
     `IxVMRefinement/` into `IxCC*` or `IxCCAiur*`.
   - **Fence 2 (Reverse):** `IxVM-A` endpoint theorems (`IxVMRefinement.Endpoint.*`,
     `Ix.Cert.Aggr.IxVMAAggregateSpec`) are separated from `IxCCAiur/Compression/AggregateSpec.lean`
     and `IxCCAiur/Compression/Refine/H3/Together.lean` (cross-TCB environment compatibility
     is checked separately in `Tests/Ix/TogetherCompat.lean`).
   - **Fence 3 (CLI):** `Ix/Cli/` has **0** direct and **0** transitive imports of
     `IxVM*` or `IxVMRefinement*`.

## Keeping This Tree Isolated

- Do **not** import `IxCC*` or `IxCCAiur*` anywhere inside `IxVMRefinement/`.
- Do **not** import `IxVMRefinement.*` from new `IxCC*`, `IxCCAiur*`, `Aiur.*`, or
  `Ix/Cli/*` modules. Neutral stream/list/table helpers belong in `Aiur.*`
  (`Aiur.Generic.Refinement.Stream`, `Aiur.Library.List.SourceSpec`,
  `Aiur.Library.U8.StaticTables`).
- Run `lean --run Scripts/CheckTcbDisjointness.lean` to verify all TCB fences locally.
