# IxVM-A Refinement (`IxVMRefinement/`): Isolated Independent-TCB Soundness Proof

> **TCB Isolation Notice:** This proof tree (`IxVMRefinement/`) proves source-to-circuit soundness
> for **IxVM-A** (the standalone Aiur-authored bootstrapping program in `IxVM/`). It is
> **NOT** part of the default Release 0.5.0 compiled **IxVM-C** (`IxCC` → `IxCCAiur`)
> proving/verification path or the `Ix/Cli/` verification runtime.

## Role in the Architecture

1. **Handwritten circuit scope.** `IxVM.Refinement.Endpoint.circuitComposed` requires two
   accepted circuit runs, one for the typing claim and one for the same table's binding
   claim. It gives a model of the claimed records' environment in every set theory or
   a BLAKE3 collision. It establishes neither Lean kernel typing nor acceptance by IxCK.
   A single `ix verify --ixvm-a` typing proof leaves the binding premise open unless a
   corresponding binding proof is also verified. Applying the circuit theorem to
   verifier acceptance also requires the verifier-to-circuit link.
2. **Machine-Checked TCB Disjointness (`Scripts/CheckTcbDisjointness.lean`):**
   - **Fence 1 (Forward):** **0** direct and **0** transitive imports from `IxVM/` or
     `IxVMRefinement/` into `IxCC*` or `IxCCAiur*`.
   - **Fence 2 (Reverse):** `IxVM-A` endpoint theorems (`IxVMRefinement.Endpoint.*`,
     `Ix.Cert.Aggr.IxVMAAggregateSpec`) are separated from `IxCCAiur/IxCCAiur/Compression/AggregateSpec.lean`
     and `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/Together.lean` (cross-TCB environment compatibility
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
