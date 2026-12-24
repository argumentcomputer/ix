import IxCC.Rt.Rc.Array.Wrappers

/-! # The count-free `push` of a statically unique packed array (`IxCC.Rt.Rc.Array.PushUniq`)

Lane D, D3 (`notes/drop.md`). `Ops.push` reads the count word to choose between its in-place paths
(count word `0`: unique) and its copying path. When the ownership checker has proved the array
statically unique (`Cfg.Rc.DropUniq`), the test has a fixed outcome, and what remains is `push`'s
unique paths: `pushUniq` is `Ops.push` without the count load and its branch. Its two paths are
`Ops.push`'s blocks 2 (in place) and 3 (grow: move the elements to a larger cell, recycle the old
one) verbatim. It reads no count word; the grow path allocates, writing the new cell's header.

`wrapPushUniqRawK` is the static packed wrapper `wrapPushK` with its non-empty path calling
`pushUniq`: the empty array (the immediate `1`) becomes a fresh cell of capacity one.

The array lowering calls the wrapper only at a `push` onto a variable the classification proves
unique, for a packed element kind (`Cfg.Rc.ArrayNative.staticPush`); its specification is
`Cfg.Rc.Proof.Array.arr_wrapPushUniq_spec`. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Rc.Procs (v i to cellAddr)

namespace Ops

/-- `x` appended to a unique array (one reference): `push`'s unique paths, with no count word read.
Consumes the array and `x`. -/
def pushUniq (t : Fns) (k : ElemKind) : Func where
  name := s!"rt_arr_push_uniq_{kindName k}"
  params := [0, 1]
  results := 1
  blocks := #[
    -- 0: size, capacity; room?
    { body := #[.assign 2 (.load .w64 .zero (cellAddr 0 8)),
        .assign 3 (.load .w64 .zero (cellAddr 0 16))]
      term := .br .ult .w64 (v 2) (v 3) (to 1) (to 2) },
    -- 1: in place (`push`'s block 2)
    { body := #[.store k.width (elemAt k 0 2) (v 1),
        .assign 5 (.bin .add .w64 (v 2) (i 1)),
        .store .w64 (cellAddr 0 8) (v 5)]
      term := .ret [v 0] },
    -- 2: grow: move the elements to a larger cell, recycle the old one (`push`'s block 3)
    { body := #[.assign 6 (.bin .add .w64 (v 2) (i 1)),
        .assign 7 (.bin .shl .w64 (v 2) (i 1)),
        .assign 8 (.select .ugt .w64 (v 7) (v 6) (v 7) (v 6)),
        .assign 9 (.select .ult .w64 (i k.maxCap) (v 7) (v 6) (v 8)),
        .call [10] t.alloc [v 9],
        .call [] t.copy [v 0, i 0, v 10, i 0, v 2],
        .store .w64 (cellAddr 10 8) (v 2),
        .store k.width (elemAt k 10 2) (v 1),
        .store .w64 (cellAddr 10 8) (v 6),
        .assign 11 (.load .w8 .zero (cellAddr 0 1)),
        .assign 12 (.load .w64 .zero (headAt 11)),
        .store .w64 (cellAddr 0) (v 12),
        .store .w64 (headAt 11) (v 0)]
      term := .ret [v 10] }]

end Ops

/-- Static packed count-free `arrPush(a, val : rawW) -> a'` on a statically unique array: the empty
immediate `1` becomes a fresh cell of capacity one holding `[val]` (as `wrapPushK`); a cell goes
to `Ops.pushUniq` at `pushFn`. -/
def wrapPushUniqRawK (t : ArrWrapperFns) (k : ElemKind) (pushFn : FunId) : Func where
  name := s!"rt_rc_arr_push_uniq_raw{wrapKindSuffix k}"
  params := [0, 1]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { body := #[
        .call [2] t.ops.alloc [i 1],
        .store k.width (cellAddr 2 24) (v 1),
        .store .w64 (cellAddr 2 8) (i 1)]
      term := .ret [v 2] },
    { body := #[.call [3] pushFn [v 0, v 1]]
      term := .ret [v 3] }]

end IxCC.Rt.Rc.Array
