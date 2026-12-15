import Aiur.Modules.Function
import Aiur.Modules.Correctness
import Aiur.Optimized.Program

/-! # Formal Aiur Modules & Program Composition (`Aiur.Modules`)

Verified module linker and embedded Lean syntax (`aiur_library%`, `aiur_module`, `aiur_fn⟦ … ⟧`,
`aiur⟦ … ⟧`) for composing Aiur circuits without external source reads at runtime.

* **Shared libraries (`Aiur/Aiur/Library/`):** `U8` (checked fixed-table bytes), `U32` (byte/compact
  words over any field injective below `3 * 2^32`, instantiated for Goldilocks in `U32/Goldilocks`),
  `U64` (`2^56` bound), polymorphic `List` & `List/Word`, `Option`, `Bytes`, `Blake3`,
  `Field/Goldilocks` ($\mathbb{F}_p[X]/(X^3 - X - 1)$), and `Field/BLS12381/Prime` (pure-Lean
  Lucas primality certificate). Signatures enforce opacity so hints cannot forge opaque types.
* **Applications:**
  - `IxVM_A/IxVM_A/Source/*.lean` (`IxVM_A/IxVM_A/Program.lean`) composes the handwritten `IxVM-A`
    circuit; `KernelRoleSpec.lean` is generated from IxCK's specification digest via `ix codegen`
    and checked in CI by `ix codegen --check`.
  - `MultiStark/MultiStark/Modules/*.lean` (`MultiStark/MultiStark/Program.lean`) composes a
    single shared STARK verifier implementation into `MultiStark::verify_multi_stark_proof`
    (`recursionSource`) and `MultiStark::ix_aggr` (`aggregateSource`), plus the EP1 `FixedHop` /
    `CompressWrap` tiling2 exporters (`MultiStark/MultiStark/Export/TilingExport2.lean`).
* **Build-time digests & caching:** Each composed program computes a build-time BLAKE3 digest
  (`IxVM.programDigest`, `MultiStark.recursionDigest`, `MultiStark.aggregateDigest`); `ix` caches
  exported `.ixa` artifacts under `.lake/aiur` keyed by exporter binary + program digest.
* **Embedded syntax notes:** Comments are Lean comments, block labels use `@name`, unary minus
  requires spacing (`a - -b`), chained projections need parens (`(p.0).f`), and nested generics
  close like Rust (`List<List<Field>>`). -/
