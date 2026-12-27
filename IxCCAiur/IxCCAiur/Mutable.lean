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

Umbrella module re-exporting the certified Full-RC leaking Perceus/FBIP
`IxCC.Fir → Aiur.Mutable` compiler pipeline, runtime proofs, Goldilocks STARK
soundness, and benchmarks:

- **Representation (`Rep`):** 8 inline enums (`repEnums_valid`) with 3 size-class
  1-constructor irrefutable live cell buckets (`CellS` width 9, `CellM` width 18,
  `CellL` arity ≥ 6; exact `rc ≥ 1`, 0 tag columns, zero free lists), arity-bucketed
  payloads (`ObjBodyS`/`ObjBodyM`/`ObjBodyL`), uniform tagged values (`Val` with
  64-bit 2-limb `N(Field, Field)`, `E`, `C0(Field)`, `Arr0`, `PS`/`PM`/`PL`), and
  zero immutable pointers.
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
- **Runtime helpers (`Runtime`):** pure recursive `p_gcd` and `p_pow` plus 30 mutable
  Full-RC leaking Perceus helpers (split `rt_rc_inc_{s,m,l}` + `rt_rc_inc`, leaking
  arity-bucketed `rt_rc_dec_{s,m,l}` + `rt_rc_dec`, write-first inline-`.alloc`
  `rt_ensure_unique_{s,m,l}` + `rt_ensure_unique`) and O(1) `MutSlice<Val>` dynamic
  `Array` helpers (`isMutable = true`) with zero free-list threading and zero `.store`/`.load`.
- **Lowering (`Lower`):** fail-closed pipeline (`compileFirToMutable`) applying
  `starkFirOpt`, running the certified ownership producer cascade gated by
  `IxCC.Own.Plain.checkOwnedAuto`, eliminating/inlining non-recursive join points,
  inlining hot 0-hint primitives (`natBeq`, `maskWidthE .w32`, widening `convert`),
  emitting inline `.alloc` for constructors and cross-class/none `reuseE`, 0-instruction
  `.dropSlot`, write-first `resetE`, and zero-overhead `ram = []` entry wrappers for
  all 16 `Nat` ops, all 15 Stage-W1 `WordOp`s, and all 12 `ArrOp`s with global
  `noMemoize = true`.
- **Physical heap model (`HeapModel`):** executable Full-RC leaking RAM (`PhysState`,
  1-constructor `PhysCell.live`, total `allocCell`/`dropSlot`, write-first `resetCell`/
  `ensureUnique`/CoW arrays) and forward/backward simulation (`SimHeap`) against
  `IxCC.Own.Plain.Semantics`, covering cross-class `reuseSlot` and all `ArrOp`s with
  no Goldilocks reference-count wraparound.
- **Runtime specs (`RuntimeSpecs`):** monotonic `cellAddr : Nat → Option Nat` +
  `cellClass` + disjoint-`MutSlice` `RamRel` bridge (starting from `ram = []`) and
  certified big-step backward specifications for `p_gcd`, `p_pow`, all 12 core Perceus
  helpers, all 6 loop helpers, and all 12 `ArrOp` entry helpers (unified via
  `rt_arr_op_spec`).
- **Backward & STARK soundness (`Backward`):** end-to-end backward simulation from
  `Aiur.Mutable`, Goldilocks `AcceptedMutTrace`, and certified optimized circuits
  (`Aiur.Mutable.Circuit.Optimize.checkMutSystemOpt`) directly to `IxCC.Fir.evalCall`,
  with a concrete Goldilocks non-vacuity witness (`ram = []`).
- **Benchmarks & wire export (`Examples`):** FBIP list, shared-reuse, fib, dynamic
  `Array`, and 3-size-class + DCE + JP-inlining benchmarks, plus Goldilocks v3 `.ixa`/JSON
  export and circuit compilation invariants.
-/
