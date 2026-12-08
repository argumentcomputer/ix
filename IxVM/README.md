# IxVM-A (`IxVM/`): Isolated Independent-TCB Aiur-Authored Bootstrapping Program

> **TCB Isolation Notice:** This package tree (`IxVM/`, planned to be renamed `IxVMA/` in the
> post-merge namespace refactor) contains **IxVM-A** — the standalone, Aiur-authored IxVM
> circuit program (`--ixvm-handwritten` / independent bootstrapper). It is **NOT** part of
> the default Release 0.5.0 compiled **IxVM-C** (`IxCC` → `IxCCAiur`) proving/verification
> path or the `Ix/Cli/` verification runtime.

## Role in the Architecture

1. **Non-Circular Compiler Bootstrapper:** IxVM-A provides an independent, Aiur-authored
   implementation of `IxVM::verify_claim` whose soundness is proved directly against the
   certified Lean kernel (`IxCK`) in `IxVMRefinement/` without passing through `IxCC` or
   `IxCCAiur`.
2. **Independent TCB Guarantee (Machine-Checked in CI):**
   `Scripts/CheckTcbDisjointness.lean` enforces static import-graph disjointness across the
   entire repository:
   - **Fence 0 (`Aiur/` neutrality):** Neutral Aiur library primitives (`Aiur.Library.U8.StaticTables`,
     `Aiur.Generic.Derive.MirrorOverrides`, `Aiur.Generic.Refinement.Stream`,
     `Aiur.Library.List.SourceSpec`) have **0** direct and **0** transitive imports of
     `IxVM*`, `IxVMRefinement*`, or `IxCC*`.
   - **Fence 1 (Forward TCB Disjointness):** Every module in `IxVM/` and `IxVMRefinement/`
     has **0** direct and **0** transitive imports of `IxCC*` or `IxCCAiur*`.
   - **Fence 2 (Reverse TCB Disjointness):** `IxCC/`, `IxCCAiur/Examples/`,
     `IxCCAiur/Compression/AggregateSpec.lean`, and core `IxCCAiur/IxCCAiur/` modules are
     isolated from `IxVM-A` (`IxVM/` and `IxVMRefinement/`), with an exact tight CI ratchet
     preventing any new cross-TCB edges.
   - **Fence 3 (CLI / Verify Isolation):** `Ix/Cli/` has **0** direct and **0** transitive
     imports of `IxVM*` or `IxVMRefinement*`.

## Keeping This Tree Isolated

- Do **not** import `IxVM.*` from new `IxCC*`, `IxCCAiur*`, `Aiur.*`, or `Ix/Cli/*` modules.
  Shared Goldilocks `UInt8` tables, mirror overrides, stream lemmas, list specs, and packed
  claim digests live in neutral modules (`Aiur.Library.U8.StaticTables`,
  `Aiur.Generic.Derive.MirrorOverrides`, `Aiur.Generic.Refinement.Stream`,
  `Aiur.Library.List.SourceSpec`, and `Ix.Cert.IxVMBridge.Digest`).
- Do **not** import `IxCC*` or `IxCCAiur*` anywhere inside `IxVM/`.
- Run `lean --run Scripts/CheckTcbDisjointness.lean` to verify all TCB fences locally.
