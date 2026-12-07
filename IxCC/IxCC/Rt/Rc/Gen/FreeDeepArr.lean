import IxCC.Rt.Rc.Gen.Procs

/-! # Count-free iterative deep free for constructors & boxed arrays (`IxCC.Rt.Rc.Gen.FreeDeepArr`)

Count-free release procedure for values statically proved deeply unique (`DeepUniqVal`) over the
unified counted heap (constructors `scan ≤ 254`, packed arrays `scan = 0`, and boxed arrays
`scan = arrayScan = 0xFF`): every reachable heap cell is guaranteed `.live 1 .dyn` with zero
external owners, so `freeDeepArr` never reads, tests, or decrements any live cell's refcount word.

On each non-immediate cell:
* reads only the scan byte (`+0`):
  - `0` (scalar constructor or packed array `.w8`/`.w16`/`.w32`/`.w64`): recycles onto its class's
    free list at once (block 8);
  - `arrayScan` (`0xFF`, boxed array): reads `size` (`+8`); if `0`, recycles at once (block 8);
    otherwise detaches `elem[size - 1]` at `+24`, threads the dead parent link through `+8`, and
    stores the remaining-element countdown `size - 1` into the already-dead cell's `+4` scratch
    slot (block 14);
  - `1 .. 254` (constructor): detaches the first field at `+8`, threads the dead parent link
    through `+8`, and stores the remaining-field countdown `scan - 1` into the already-dead cell's
    `+4` scratch slot (block 10).
* finished dead parents (both constructors and boxed arrays share the `+8` parent-link slot) are
  pushed onto their class's free list (block 6).

Zero recursive calls, zero live refcount reads/tests/writes, 15 blocks (vs `Gen.decArr`'s 18),
bounded caller-saved register footprint. Whole-operation simulation, exact balance, tag
preservation, and memory frame preservation over `UnifiedAllocatorReady` are proved in
`IxCC.Rt.Rc.Gen.Proof.FreeDeepArr`. -/

set_option autoImplicit false
namespace IxCC.Rt.Rc.Gen
open Lir
open IxCC.Rt.Rc.Procs (v i to cellAddr)

/-- Count-free iterative deep free for a deeply unique root value `v0` on the unified counted
heap (constructors, packed arrays, and boxed arrays). -/
def freeDeepArr : Func where
  name := "rt_rc_free_deep_arr"
  params := [0]
  results := 0
  blocks := #[
    -- 0: current value and empty parent chain
    { term := .jump (to 1 [v 0, i 0]) },
    -- 1: dispatch current value v1; v2 is the parent chain (no refcount read or test)
    { params := [1, 2]
      term := .br .tnz .w64 (v 1) (i 1) (to 3 [v 2]) (to 2) },
    -- 2: guaranteed unique live dynamic cell: check scan byte
    { body := #[.assign 5 (.load .w8 .zero (cellAddr 1))]
      term := .br .eq .w64 (v 5) (i 0) (to 8) (to 9) },
    -- 3: advance continuation, or finish
    { params := [8]
      term := .br .eq .w64 (v 8) (i 0) (to 7) (to 4) },
    -- 4: load remaining count (dead parent's scratch slot +4) and scan byte
    { body := #[.assign 9 (.load .w32 .zero (cellAddr 8 4)),
        .assign 10 (.load .w8 .zero (cellAddr 8))]
      term := .br .eq .w64 (v 9) (i 0) (to 6) (to 5) },
    -- 5: suspended parent is a boxed array (`arrayScan`) or a constructor
    { term := .br .eq .w64 (v 10) (i arrayScan) (to 13) (to 11) },
    -- 6: recycle finished dead parent onto its class's free list; resume predecessor
    { body := #[.assign 11 (.load .w8 .zero (cellAddr 8 1)),
        .assign 15 (.load .w64 .zero (cellAddr 8 8)),
        .assign 16 (.load .w64 .zero { base := some .ctx, index := some (11, .eight) }),
        .store .w64 (cellAddr 8) (v 16),
        .store .w64 { base := some .ctx, index := some (11, .eight) } (v 8)]
      term := .jump (to 3 [v 15]) },
    -- 7: done
    { term := .ret [] },
    -- 8: recycle a cell with nothing to scan (scalar ctor, packed array, empty boxed array)
    { body := #[.assign 17 (.load .w8 .zero (cellAddr 1 1)),
        .assign 18 (.load .w64 .zero { base := some .ctx, index := some (17, .eight) }),
        .store .w64 (cellAddr 1) (v 18),
        .store .w64 { base := some .ctx, index := some (17, .eight) } (v 1)]
      term := .jump (to 3 [v 2]) },
    -- 9: dead cell with scan != 0: boxed array (`arrayScan`) vs ordinary constructor
    { term := .br .eq .w64 (v 5) (i arrayScan) (to 12) (to 10) },
    -- 10: constructor: detach first field; parent link in +8, `scan - 1` in dead scratch +4
    { body := #[.assign 6 (.load .w64 .zero (cellAddr 1 8)),
        .assign 7 (.bin .sub .w64 (v 5) (i 1)),
        .store .w64 (cellAddr 1 8) (v 2), .store .w32 (cellAddr 1 4) (v 7)]
      term := .jump (to 1 [v 6, v 1]) },
    -- 11: constructor next field is `scan - remaining`
    { body := #[.assign 12 (.bin .sub .w64 (v 10) (v 9)),
        .assign 13 (.load .w64 .zero { base := some (.v 8), index := some (12, .eight), disp := 8 }),
        .assign 14 (.bin .sub .w64 (v 9) (i 1)), .store .w32 (cellAddr 8 4) (v 14)]
      term := .jump (to 1 [v 13, v 8]) },
    -- 12: dead boxed array: load size; empty array recycled at once
    { body := #[.assign 19 (.load .w64 .zero (cellAddr 1 8))]
      term := .br .eq .w64 (v 19) (i 0) (to 8) (to 14) },
    -- 13: boxed array next element is `remaining - 1`
    { body := #[.assign 20 (.bin .sub .w64 (v 9) (i 1)),
        .assign 21 (.load .w64 .zero { base := some (.v 8), index := some (20, .eight), disp := 24 }),
        .store .w32 (cellAddr 8 4) (v 20)]
      term := .jump (to 1 [v 21, v 8]) },
    -- 14: boxed array: detach last element; parent link in +8, `size - 1` in dead scratch +4
    { body := #[.assign 22 (.bin .sub .w64 (v 19) (i 1)),
        .assign 23 (.load .w64 .zero { base := some (.v 1), index := some (22, .eight), disp := 24 }),
        .store .w64 (cellAddr 1 8) (v 2), .store .w32 (cellAddr 1 4) (v 22)]
      term := .jump (to 1 [v 23, v 1]) }]

end IxCC.Rt.Rc.Gen
