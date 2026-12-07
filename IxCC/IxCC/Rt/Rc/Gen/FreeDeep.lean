import IxCC.Rt.Rc.Gen.Procs

/-! # Count-free iterative deep free (`IxCC.Rt.Rc.Gen.FreeDeep`)

Count-free release procedure for values statically proved deeply unique (`DeepUniqVal`): every
reachable heap cell is guaranteed `.live 1 .dyn` with zero external owners, so `freeDeep` never
reads, tests, or decrements any live cell's refcount word.

On each non-immediate cell:
* reads only the scan byte (`+0`): if `0`, recycles onto its class's free list at once (block 8);
* otherwise detaches the first field, threads the dead parent link through `+8`, and stores the
  remaining-field countdown `scan - 1` into the already-dead cell's `+4` scratch slot (block 9).
* finished dead parents are pushed onto their class's free list (block 6).

Zero recursive calls, zero live refcount reads/tests/writes, bounded caller-saved register footprint.
Whole-operation simulation, exact balance, and memory frame preservation are proved in
`IxCC.Rt.Rc.Gen.Proof.FreeDeep`. -/

set_option autoImplicit false
namespace IxCC.Rt.Rc.Gen
open Lir
open IxCC.Rt.Rc.Procs (v i to cellAddr)

/-- Count-free iterative deep free for a deeply unique root value `v0`. -/
def freeDeep : Func where
  name := "rt_rc_free_deep"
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
    -- 4: load remaining field count (dead parent's scratch slot +4) and scan count
    { body := #[.assign 9 (.load .w32 .zero (cellAddr 8 4)),
        .assign 10 (.load .w8 .zero (cellAddr 8))]
      term := .br .eq .w64 (v 9) (i 0) (to 6) (to 5) },
    -- 5: next field is `scan - remaining`
    { body := #[.assign 12 (.bin .sub .w64 (v 10) (v 9)),
        .assign 13 (.load .w64 .zero { base := some (.v 8), index := some (12, .eight), disp := 8 }),
        .assign 14 (.bin .sub .w64 (v 9) (i 1)), .store .w32 (cellAddr 8 4) (v 14)]
      term := .jump (to 1 [v 13, v 8]) },
    -- 6: recycle finished dead parent onto its class's free list; resume predecessor
    { body := #[.assign 11 (.load .w8 .zero (cellAddr 8 1)),
        .assign 15 (.load .w64 .zero (cellAddr 8 8)),
        .assign 16 (.load .w64 .zero { base := some .ctx, index := some (11, .eight) }),
        .store .w64 (cellAddr 8) (v 16),
        .store .w64 { base := some .ctx, index := some (11, .eight) } (v 8)]
      term := .jump (to 3 [v 15]) },
    -- 7: done
    { term := .ret [] },
    -- 8: recycle a cell without scanned fields; continue with parent chain
    { body := #[.assign 17 (.load .w8 .zero (cellAddr 1 1)),
        .assign 18 (.load .w64 .zero { base := some .ctx, index := some (17, .eight) }),
        .store .w64 (cellAddr 1) (v 18),
        .store .w64 { base := some .ctx, index := some (17, .eight) } (v 1)]
      term := .jump (to 3 [v 2]) },
    -- 9: detach first field; parent link in +8, remaining `scan - 1` in dead cell's scratch +4
    { body := #[.assign 6 (.load .w64 .zero (cellAddr 1 8)),
        .assign 7 (.bin .sub .w64 (v 5) (i 1)),
        .store .w64 (cellAddr 1 8) (v 2), .store .w32 (cellAddr 1 4) (v 7)]
      term := .jump (to 1 [v 6, v 1]) }]

end IxCC.Rt.Rc.Gen
