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

- **Representation (`Rep`):** uniform tagged values (`Val` with 64-bit 2-limb
  `N(Field, Field)`, `E`, `C0(Field)`, `Arr0`, `P(&mut Cell)`), dynamic array and
  non-nullary constructor payloads (`ObjBody` with `Shell`, `Arr(Field, &mut [Val])`,
  and `B<idx>(...)`), and intrusive RC + free-list heap cells (`Cell`, `OptCell`),
  with 100% `MutPtr`/`MutSlice` heap references, zero immutable pointers, and valid
  inline enum layouts (`repEnums_valid`).
- **Pure `no_memoize` 64-bit & word primitives (`PrimSpec`):** compact precommitted
  tables (`u8_range`, `u7_range`, `nibble_bitops`, `pow2_u32`; 672 rows total) and
  42 pure (`isMutable = false`) helpers under global `MutProgram.noMemoize = true`
  covering 31-bit runtime arithmetic, 64-bit `Nat` ops, and Stage-W1 `UInt8/16/32/64`
  word/bitwise/shift ops, certified for backward soundness and hint completeness over
  `SmallCast` fields including Goldilocks.
- **Runtime helpers (`Runtime`):** pure recursive `p_gcd` and `p_pow` plus 24 mutable
  Perceus RC, intrusive free-list, and O(1) `MutSlice<Val>` dynamic `Array` helpers
  (`isMutable = true`) with zero `.store`/`.load` operations.
- **Lowering (`Lower`):** fail-closed pipeline (`compileFirToMutable`) running the
  certified ownership producer cascade gated by `IxCC.Own.Plain.checkOwnedAuto`, then
  lowering join points, static/dynamic FBIP `reset`/`reuse`, all 16 `Nat` ops, all 15
  Stage-W1 `WordOp`s, and all 12 list-model `ArrOp`s to `Aiur.Mutable.MutProgram Nat`
  with global `noMemoize = true`.
- **Physical heap model (`HeapModel`):** executable intrusive free-list RAM
  (`PhysState`) and forward/backward simulation (`SimHeap`) against
  `IxCC.Own.Plain.Semantics`, covering free-list reuse, in-place FBIP cell reuse,
  and all `IxCC.Src.ArrOp` in-place / copy-on-write operations with no Goldilocks
  reference-count wraparound.
- **Runtime specs (`RuntimeSpecs`):** monotonic `cellAddr` + disjoint-`MutSlice`
  `RamRel` bridge and certified big-step backward specifications for `p_gcd`, `p_pow`,
  all 6 Perceus helpers, all 6 loop helpers, and all 12 `ArrOp` entry helpers.
- **Backward & STARK soundness (`Backward`):** end-to-end backward simulation
  from `Aiur.Mutable` and Goldilocks `AcceptedMutTrace` STARK proofs (including
  `<SLICE_INIT:w>` bounds) to `IxCC.Own.Plain.evalCall` and `IxCC.Fir.evalCall`,
  with a concrete Goldilocks non-vacuity witness.
- **Benchmarks & wire export (`Examples`):** FBIP in-place list pipeline,
  shared-vs-unique dynamic reuse, pure numeric recursion, and `MutSlice<Val>` dynamic
  `Array` + 64-bit `UInt64` hash FBIP benchmarks, plus Goldilocks v3 `.ixa`/JSON
  export and circuit compilation invariants.
-/
