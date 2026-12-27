import IxCCAiur.Mutable.Rep
import IxCCAiur.Mutable.Pass
import IxCCAiur.Mutable.StarkFirOpt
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

- **Representation (`Rep`):** 3 size-class cell buckets (`CellS` width 10, `CellM`
  width 19, `CellL` arity ≥ 6) with arity-bucketed payloads (`ObjBodyS`/`ObjBodyM`/
  `ObjBodyL`), 3-bucket intrusive free-list tuple (`freeListsTy`), uniform tagged
  values (`Val` with 64-bit 2-limb `N(Field, Field)`, `E`, `C0(Field)`, `Arr0`,
  `PS`/`PM`/`PL`), and valid inline enum layouts (`repEnums_valid`) with zero
  immutable pointers.
- **Certified STARK-friendly FIR optimization (`Pass`, `StarkFirOpt`):** eliminates
  dead join points (`DeadJpErase`), propagates copies/literals, performs dominated `.proj`
  CSE and local ctor-proj deforestation, folds in-range fixed-width word identities,
  eliminates dead pure primitives (`dcePurePrimFir`), sinks total constructors into
  unique `case` arms (`sinkTotalCtorFir`), and compacts binders (`AlphaRename`) with
  unconditional exact two-way `evalCall` equivalence (`starkFirOpt_evalCall_eq`).
- **Pure `no_memoize` 64-bit & word primitives (`PrimSpec`):** 9 precommitted tables /
  5 maps sharing 65,536-row `u8_pair_in` (`u8_pair_range` + 8-bit `u8_bitops`, max
  height `2^16`) and 47 pure (`isMutable = false`) helpers under global
  `MutProgram.noMemoize = true`, including 32-bit bitwise fast paths (`p_land32`/
  `p_lor32`/`p_xor32`), `hi == 0` arithmetic fast paths, and direct `pow2_u32`-backed
  shifts (`p_u64_shr_k`/`p_u64_shl_k`, zero `divmod`).
- **Runtime helpers (`Runtime`):** pure recursive `p_gcd` and `p_pow` plus 34 mutable
  size-class Perceus RC (`rt_free_push_{s,m,l}`, `rt_alloc_cell_{s,m,l}`, `rt_rc_inc`,
  arity-bucketed `rt_rc_dec_{s,m,l}`, `rt_drop_slot`, `rt_ensure_unique_{s,m,l}`) and
  O(1) `MutSlice<Val>` dynamic `Array` helpers (`isMutable = true`) with zero `.store`/`.load`.
- **Lowering (`Lower`):** fail-closed pipeline (`compileFirToMutable`) applying
  `dcePurePrimFir`, running the certified ownership producer cascade gated by
  `IxCC.Own.Plain.checkOwnedAuto`, eliminating/inlining non-recursive join points,
  inlining hot 0-hint primitives (`natBeq`, `maskWidthE .w32`, widening `convert`),
  and lowering size-class FBIP `reset`/`reuse` (with cross-class fallback), all 16
  `Nat` ops, all 15 Stage-W1 `WordOp`s, and all 12 `ArrOp`s to `MutProgram Nat`
  with global `noMemoize = true`.
- **Physical heap model (`HeapModel`):** executable 3-bucket intrusive free-list RAM
  (`PhysState`) and forward/backward simulation (`SimHeap`) against
  `IxCC.Own.Plain.Semantics`, covering cross-class `reuseSlot` and all `ArrOp`s with
  no Goldilocks reference-count wraparound.
- **Runtime specs (`RuntimeSpecs`):** monotonic `cellAddr` + `cellClass` + disjoint-
  `MutSlice` `RamRel` bridge and certified big-step backward specifications for
  `p_gcd`, `p_pow`, all size-class Perceus helpers, all 6 loop helpers, and all 12
  `ArrOp` entry helpers.
- **Backward & STARK soundness (`Backward`):** end-to-end backward simulation from
  `Aiur.Mutable`, Goldilocks `AcceptedMutTrace`, and certified optimized circuits
  (`Aiur.Mutable.Circuit.Optimize.checkMutSystemOpt`) directly to `IxCC.Fir.evalCall`,
  with a concrete Goldilocks non-vacuity witness.
- **Benchmarks & wire export (`Examples`):** FBIP list, shared-reuse, fib, dynamic
  `Array`, and 3-size-class + DCE + JP-inlining benchmarks, plus Goldilocks v3 `.ixa`/JSON
  export and circuit compilation invariants.
-/
