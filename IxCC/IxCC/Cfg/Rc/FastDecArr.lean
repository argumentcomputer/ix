import IxCC.Cfg.Rc.FastDec

/-! # Fast Specialized Release with Boxed Arrays (`Cfg.Rc.FastDecArr`)

`fastDecArr` is `FastDec.fastDec` with `Rt.Rc.Gen.decArr`'s boxed-array cases, installed at
`l.decProc` of a program whose release is `decArr`. It executes `decArr`'s memory accesses in
`decArr`'s order on every input state:

* a dead cell whose scan byte is neither `0`, `1` nor `2` is tested against `Gen.arrayScan` (block
  24) before the general constructor detach (block 25, `fastDec`'s block 24); a dead array (block
  26) is recycled at once when empty (block 21) and otherwise has its last element detached (block
  27), as `decArr`'s blocks 15 and 17 do;
* a suspended parent with fields left is tested against `Gen.arrayScan` (block 8) before the
  constructor's next field (block 22, `fastDec`'s block 8 without the scan load, followed by
  `fastDec`'s blocks 22 and 23 as blocks 23 and 28); an array's next element is `remaining − 1`
  (block 29, `decArr`'s block 16).

The fast paths for scan counts `1` and `2` are `fastDec`'s and never meet an array (its scan byte is
`Gen.arrayScan`). Every new edge is forward except the jumps back to block 1 and the jump from an
empty array (block 26) to block 21, which correspond to `decArr`'s own backward jumps (blocks 16
and 17 to block 1, block 15 to block 11). -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.FastDecArr

open IxCC.Cfg.Rc.Native
open IxCC.Rt.Rc.Procs (v i to cellAddr)

def fastDecArr : Lir.Func where
  name := "rt_rc_dec"
  params := [0]
  results := 0
  blocks := #[
    -- 0: entry
    { term := .jump (to 1 [v 0, i 0]) },
    -- 1: dispatch v1 (cur), v2 (parent)
    { params := [1, 2]
      term := .br .tnz .w64 (v 1) (i 1) (to 6 [v 2]) (to 2 [v 1, v 2]) },
    -- 2: heap pointer v20, parent v21; load rc and check == 0 first
    { params := [20, 21]
      body := #[.assign 3 (.load .w32 .zero (cellAddr 20 4))]
      term := .br .eq .w32 (v 3) (i 0) (to 5) (to 3) },
    -- 3: non-zero count: static (<s 0) skips, else shared (> 0) decrements
    { term := .br .slt .w32 (v 3) (i 0) (to 6 [v 21]) (to 4) },
    -- 4: shared cell: rc -= 1
    { body := #[.assign 4 (.bin .sub .w32 (v 3) (i 1)),
        .store .w32 (cellAddr 20 4) (v 4)]
      term := .jump (to 6 [v 21]) },
    -- 5: dead cell: load scan byte, specialize scan == 2
    { body := #[.assign 5 (.load .w8 .zero (cellAddr 20))]
      term := .br .eq .w64 (v 5) (i 2) (to 11) (to 14) },
    -- 6: advance parent chain v8, or finish
    { params := [8]
      term := .br .eq .w64 (v 8) (i 0) (to 10) (to 7) },
    -- 7: load the remaining count `[v8+4]` first
    { body := #[.assign 9 (.load .w32 .zero (cellAddr 8 4))]
      term := .br .eq .w64 (v 9) (i 0) (to 9) (to 8) },
    -- 8: parent with fields or elements left: load its scan byte; a boxed array or a constructor
    { body := #[.assign 10 (.load .w8 .zero (cellAddr 8))]
      term := .br .eq .w64 (v 10) (i Rt.Rc.Gen.arrayScan) (to 29) (to 22) },
    -- 9: recycle finished parent v8 onto its class's free list; resume predecessor
    { body := #[.assign 11 (.load .w8 .zero (cellAddr 8 1)),
        .assign 15 (.load .w64 .zero (cellAddr 8 8)),
        .assign 16 (.load .w64 .zero { base := some .ctx, index := some (11, .eight) }),
        .store .w64 (cellAddr 8) (v 16),
        .store .w64 { base := some .ctx, index := some (11, .eight) } (v 8)]
      term := .jump (to 6 [v 15]) },
    -- 10: done
    { term := .ret [] },
    -- 11: scan == 2 fast path: load f0
    { body := #[.assign 22 (.load .w64 .zero (cellAddr 20 8))]
      term := .br .tnz .w64 (v 22) (i 1) (to 12) (to 18) },
    -- 12: scan == 2 & f0 immediate: guard v20 == 0 (cold) before skipping b6(v20)
    { term := .br .eq .w64 (v 20) (i 0) (to 25) (to 13) },
    -- 13: scan == 2 & f0 immediate & v20 != 0: load f1
    { body := #[.assign 23 (.load .w64 .zero (cellAddr 20 16))]
      term := .br .tnz .w64 (v 23) (i 1) (to 19) (to 20 [v 23]) },
    -- 14: scan != 2: check scan == 0 -> b21 | b15
    { term := .br .eq .w64 (v 5) (i 0) (to 21) (to 15) },
    -- 15: scan ∉ {0, 2}: check scan == 1 -> b16 | b24
    { term := .br .eq .w64 (v 5) (i 1) (to 16) (to 24) },
    -- 16: scan == 1 fast path: load f0
    { body := #[.assign 27 (.load .w64 .zero (cellAddr 20 8))]
      term := .br .tnz .w64 (v 27) (i 1) (to 17) (to 20 [v 27]) },
    -- 17: scan == 1 & f0 immediate: guard v20 == 0 (cold) before skipping b6(v20)
    { term := .br .eq .w64 (v 20) (i 0) (to 25) (to 19) },
    -- 18: scan == 2 & f0 pointer: store parent & rem = 1, jump directly to b2(f0, v20)
    { body := #[.store .w64 (cellAddr 20 8) (v 21),
        .store .w32 (cellAddr 20 4) (i 1)]
      term := .jump (to 2 [v 22, v 20]) },
    -- 19: fast leaf recycle (scan == 2 imm/imm OR scan == 1 imm, v20 != 0)
    { body := #[.store .w64 (cellAddr 20 8) (v 21),
        .assign 24 (.load .w8 .zero (cellAddr 20 1)),
        .assign 25 (.load .w64 .zero { base := some .ctx, index := some (24, .eight) }),
        .store .w64 (cellAddr 20) (v 25),
        .store .w64 { base := some .ctx, index := some (24, .eight) } (v 20)]
      term := .jump (to 6 [v 21]) },
    -- 20: scan == 2 (f0 imm, f1 ptr) OR scan == 1 (f0 ptr): `[v20+4]` already 0
    { params := [26]
      body := #[.store .w64 (cellAddr 20 8) (v 21)]
      term := .jump (to 2 [v 26, v 20]) },
    -- 21: recycle a cell with nothing to scan; continue with parent chain
    { body := #[.assign 17 (.load .w8 .zero (cellAddr 20 1)),
        .assign 18 (.load .w64 .zero { base := some .ctx, index := some (17, .eight) }),
        .store .w64 (cellAddr 20) (v 18),
        .store .w64 { base := some .ctx, index := some (17, .eight) } (v 20)]
      term := .jump (to 6 [v 21]) },
    -- 22: a constructor's next field is `scan − remaining`
    { body := #[.assign 12 (.bin .sub .w64 (v 10) (v 9)),
        .assign 13 (.load .w64 .zero { base := some (.v 8), index := some (12, .eight), disp := 8 }),
        .assign 14 (.bin .sub .w64 (v 9) (i 1)),
        .store .w32 (cellAddr 8 4) (v 14)]
      term := .br .tnz .w64 (v 13) (i 1) (to 23) (to 28) },
    -- 23: from b22 when v13 is immediate: if v14 == 0 recycle v8 directly, else loop to b7
    { term := .br .eq .w32 (v 14) (i 0) (to 9) (to 7) },
    -- 24: scan ∉ {0, 1, 2}: a dead boxed array or a constructor
    { term := .br .eq .w64 (v 5) (i Rt.Rc.Gen.arrayScan) (to 26) (to 25) },
    -- 25: general dead constructor (scan ≥ 3, or cold v20 == 0 fallback)
    { body := #[.assign 6 (.load .w64 .zero (cellAddr 20 8)),
        .assign 7 (.bin .sub .w64 (v 5) (i 1)),
        .store .w64 (cellAddr 20 8) (v 21),
        .store .w32 (cellAddr 20 4) (v 7)]
      term := .jump (to 1 [v 6, v 20]) },
    -- 26: a dead boxed array: its size; an empty one is recycled at once
    { body := #[.assign 28 (.load .w64 .zero (cellAddr 20 8))]
      term := .br .eq .w64 (v 28) (i 0) (to 21) (to 27) },
    -- 27: detach the last element; the parent link goes in the size word, `size − 1` in the count
    -- word
    { body := #[.assign 29 (.bin .sub .w64 (v 28) (i 1)),
        .assign 30 (.load .w64 .zero { base := some (.v 20), index := some (29, .eight), disp := 24 }),
        .store .w64 (cellAddr 20 8) (v 21), .store .w32 (cellAddr 20 4) (v 29)]
      term := .jump (to 1 [v 30, v 20]) },
    -- 28: from b22 when v13 is pointer: jump directly to b2(v13, v8)
    { term := .jump (to 2 [v 13, v 8]) },
    -- 29: an array's next element is `remaining − 1`
    { body := #[.assign 31 (.bin .sub .w64 (v 9) (i 1)),
        .assign 32 (.load .w64 .zero { base := some (.v 8), index := some (31, .eight), disp := 24 }),
        .store .w32 (cellAddr 8 4) (v 31)]
      term := .jump (to 1 [v 32, v 8]) }]

/-- Install `fastDecArr` at `l.decProc` if that slot currently holds `Rt.Rc.Gen.decArr`. -/
def install (l : Layout) (p : Lir.Program) : Lir.Program :=
  { p with
    funcs := p.funcs.mapIdx fun idx F =>
      if idx == l.decProc && F == Rt.Rc.Gen.decArr then fastDecArr else F }

end IxCC.Cfg.Rc.FastDecArr
