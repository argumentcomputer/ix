import Aiur.Mutable.AST
import Aiur.Mutable.Typecheck
import Aiur.Mutable.Memory
import Aiur.Mutable.Runtime
import Aiur.Mutable.Eval
import Aiur.Mutable.Semantics
import Aiur.Mutable.EvalCorrectness
import Aiur.Mutable.Frontend
import Aiur.Mutable.Execution
import Aiur.Mutable.Export
import Aiur.Mutable.Circuit.Telescoping
import Aiur.Mutable.Circuit.OfflineRam
import Aiur.Mutable.Circuit.NoMemoize
import Aiur.Mutable.Circuit.Slice
import Aiur.Mutable.Circuit.Basic
import Aiur.Mutable.Circuit.Compile
import Aiur.Mutable.Circuit.CompileFacts
import Aiur.Mutable.Circuit.Soundness
import Aiur.Mutable.Circuit.Completeness
import Aiur.Mutable.MultiStark
import Aiur.Mutable.Circuit.Optimize
import Aiur.Mutable.Circuit.SortedRam

/-!
# Mutable Aiur (`Aiur.Mutable`)

Umbrella module re-exporting all Mutable Aiur components:
- AST, type layouts, and certified wire encoding (`AST`)
- Static type and effect checker (`Typecheck`)
- Dual-store immutable ROM + mutable RAM memory model with safe `MutSlice<T>`
  (`Memory`, `Runtime`)
- Fueled evaluator, big-step semantics, and soundness/completeness proofs
  (`Eval`, `Semantics`, `EvalCorrectness`)
- Embedded and string surface syntax elaborators supporting global `no_memo;`
  and `&mut [T]` slices (`Frontend`)
- Execution bytecode compiler and `.ixa` v2/v3 + JSON wire export
  (`Execution`, `Export`)
- Telescoping timestamps, offline-checked RAM, global `noMemoize` cycle-free
  pure derivation soundness (`Circuit.NoMemoize`), safe width-bucketed
  `MutSlice<T>` bounds and `<SLICE_INIT:w>` bulk initialization (`Circuit.Slice`),
  certified circuit compiler, soundness, completeness, and Multi-STARK lowering
  bridge (`Circuit.*`, `MultiStark`)
-/
