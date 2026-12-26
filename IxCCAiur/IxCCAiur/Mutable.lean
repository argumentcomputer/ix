import IxCCAiur.Mutable.Rep
import IxCCAiur.Mutable.PrimSpec
import IxCCAiur.Mutable.Runtime
import IxCCAiur.Mutable.Lower
import IxCCAiur.Mutable.HeapModel
import IxCCAiur.Mutable.RuntimeSpecs
import IxCCAiur.Mutable.Backward
import IxCCAiur.Mutable.Examples

set_option autoImplicit false

/-!
# Perceus/FBIP Mutable Aiur Backend (`IxCCAiur.Mutable`)

Umbrella module re-exporting the certified Perceus/FBIP `IxCC.Fir → Aiur.Mutable`
compiler pipeline, runtime proofs, Goldilocks STARK soundness, and benchmarks:

- **Representation (`Rep`):** uniform tagged values (`Val`), non-nullary constructor
  payloads (`ObjBody`), and intrusive RC + free-list heap cells (`Cell`, `OptCell`),
  with 100% `MutPtr` heap references, zero immutable pointers, and valid inline
  enum layouts (`repEnums_valid`).
- **Pure `no_memoize` arithmetic primitives (`PrimSpec`):** 31-bit byte-decomposition
  range checks (`u8_range`, `u7_range`, `p_range31`) and 9 small-`Nat` primitives
  using the append-only push log with zero function memoization, certified for
  soundness and hint completeness over `SmallCast` fields including Goldilocks.
- **Runtime helpers (`Runtime`):** intrusive reference counting and free-list
  recycling helpers (`isMutable = true`) with zero `.store`/`.load` operations and
  zero memoized functions.
- **Lowering (`Lower`):** fail-closed pipeline (`compileFirToMutable`) running
  `IxCC.Own.Plain.Live.liveMapDeep` and `IxCC.Own.Plain.checkOwnedAuto`, then
  lowering join points, static/dynamic FBIP `reset`/`reuse`, and intrusive
  free-list recycling to `Aiur.Mutable.MutProgram Nat`.
- **Physical heap model (`HeapModel`):** executable intrusive free-list RAM
  (`PhysState`) and forward/backward simulation (`SimHeap`) against
  `IxCC.Own.Plain.Semantics`, proving zero-growth free-list reuse, in-place FBIP
  cell reuse, and no Goldilocks reference-count wraparound.
- **Runtime specs (`RuntimeSpecs`):** concrete `RamRel` bridge and certified
  big-step backward specifications for all six Perceus runtime helpers.
- **Backward & STARK soundness (`Backward`):** end-to-end backward simulation
  from `Aiur.Mutable` and Goldilocks `AcceptedMutTrace` STARK proofs to
  `IxCC.Own.Plain.evalCall` and `IxCC.Fir.evalCall`, with a non-vacuity witness.
- **Benchmarks & wire export (`Examples`):** FBIP in-place list pipeline,
  shared-vs-unique dynamic reuse, and pure numeric recursion benchmarks, plus
  Goldilocks v3 `.ixa`/JSON export and circuit compilation invariants.
-/
