import IxCC.Rt.Rc.Array.Ops
import IxCC.Src.ArrayOp

/-! # Certified RC Array Wrappers (`IxCC.Rt.Rc.Array.Wrappers`)

Thin tagged-ABI LIR wrapper procedures bridging `Cfg.Rc` / `Own.Plain.evalArr`
to the verified boxed array runtime procedures in `IxCC.Rt.Rc.Array.Ops` and
`IxCC.Rt.Rc.Gen.decArr`.

Representation invariant on the certified RC route:
* Every `Nat` argument or result is a tagged immediate `2 * n + 1` (`n < 2^63`).
* The empty array `.ctor0 (Fir.arrInfo 0)` is the odd tagged immediate `1` (`ctor0Word 0`).
* Every non-empty array is an even heap pointer to an `ArrCell ... .boxed xs` with `0 < xs.length`.
* Boxed `List` values follow `ListLayout` (defaulting to Lean's `List` constructor tags:
  `nilTag = 0` → odd immediate `1`, `consTag = 1` → 2-field class-3 cell with head at `+8`,
  tail at `+16`, header `dynamicHeader 2 3 consTag 1`).

All 12 `Src.ArrOp`s are lowered on the certified RC array route:
`empty`, `replicate`, `size`, `get`, `set`, `push`, `pop`, `append`, `extract`, `copySlice`,
`ofList`, and `toList`. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open Lir
open IxCC.Rt.Rc.Procs (v i to cellAddr)

/-- Constructor tag layout for boxed `List` cells used by `wrapOfList` and `wrapToList`.
Defaults to Lean's standard `List` constructor tags (`nil = 0`, `cons = 1`). -/
structure ListLayout where
  nilTag : Nat := 0
  consTag : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- Size class of a 2-field boxed `List.cons` cell (`smallClass 2 = 3 = minArrayClass`, 24 bytes). -/
def ListLayout.consCls : Nat := 3

/-- Tagged odd immediate representing `List.nil` (`2 * nilTag + 1`). -/
def ListLayout.nilWord (ll : ListLayout) : Word := Rt.ctor0Word ll.nilTag

/-- Initial physical header word of a freshly allocated `List.cons` cell (`scan = 2`,
`cls = 3`, `tag = consTag`, `refs = 1`). -/
def ListLayout.consHeader (ll : ListLayout) : Word :=
  Rt.Rc.dynamicHeader 2 ListLayout.consCls ll.consTag 1

/-- Whether both `List` constructor tags fit in the physical header and immediate encoding. -/
def ListLayout.ok (ll : ListLayout) : Bool :=
  decide (ll.nilTag ≤ Rt.maxTag ∧ ll.consTag ≤ Rt.maxTag)

theorem ListLayout.ok_default : ({} : ListLayout).ok = true := by decide

/-- All 12 `Src.ArrOp`s are supported on the certified RC array route. -/
def supportedArrOp (_ : Src.ArrOp) : Bool := true

/-- Ordered list of all 12 supported `Src.ArrOp`s (matches wrapper table indexing). -/
def supportedArrOps : List Src.ArrOp :=
  [ .empty, .replicate, .size, .get, .set, .push, .pop, .append, .extract, .copySlice,
    .ofList, .toList ]

/-- Index of a `Src.ArrOp` in `supportedArrOps`. -/
def arrOpIndex : Src.ArrOp → Option Nat
  | .empty => some 0
  | .replicate => some 1
  | .size => some 2
  | .get => some 3
  | .set => some 4
  | .push => some 5
  | .pop => some 6
  | .append => some 7
  | .extract => some 8
  | .copySlice => some 9
  | .ofList => some 10
  | .toList => some 11

theorem supportedArrOp_iff_arrOpIndex (op : Src.ArrOp) :
    supportedArrOp op = true ↔ (arrOpIndex op).isSome = true := by
  cases op <;> decide

theorem arrOpIndex_lt {op : Src.ArrOp} {idx : Nat} (h : arrOpIndex op = some idx) :
    idx < supportedArrOps.length := by
  cases op <;> simp [arrOpIndex] at h <;> subst h <;> decide

theorem supportedArrOps_getElem? {op : Src.ArrOp} {idx : Nat} (h : arrOpIndex op = some idx) :
    supportedArrOps[idx]? = some op := by
  cases op <;> simp [arrOpIndex] at h <;> subst h <;> rfl

/-- Function indices of the underlying `Ops` boxed array procedures called by the wrappers. -/
structure ArrWrapperFns where
  ops : Ops.Fns
  size : FunId
  get : FunId
  set : FunId
  push : FunId
  pop : FunId
  extract : FunId
  copySlice : FunId
  ofList : FunId
  consCell : FunId
  toList : FunId
  deriving DecidableEq, Repr, Inhabited

/-- `arrEmpty(cap) -> 1` (the empty array immediate `.ctor0 (Fir.arrInfo 0)`). -/
def wrapEmpty : Func where
  name := "rt_rc_arr_empty"
  params := [0]
  results := 1
  blocks := #[
    { term := .ret [i 1] }]

/-- `arrReplicate(n, v) -> a`:
* `n' = n >>> 1`; if `n' == 0`, releases `v` via `decArr` and returns `1`;
* otherwise allocates a boxed array cell of capacity `n'`, stores `v` at slot `0`,
  increments `v` and stores it into slots `1 ..< n'`, sets size `= n'`, and returns the cell. -/
def wrapReplicate (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_replicate"
  params := [0, 1]
  results := 1
  blocks := #[
    -- 0: untag n, branch on n == 0
    { body := #[.assign 2 (.bin .shr .w64 (v 0) (i 1))]
      term := .br .eq .w64 (v 2) (i 0) (to 1) (to 2) },
    -- 1: n == 0 -> drop v, return empty immediate 1
    { body := #[.call [] t.ops.dec [v 1]]
      term := .ret [i 1] },
    -- 2: n > 0 -> alloc boxed cell of capacity n, store v at [0], loop j = 1 ..< n
    { body := #[
        .call [3] t.ops.alloc [v 2],
        .store .w64 (cellAddr 3 24) (v 1)]
      term := .jump (to 3 [i 1]) },
    -- 3: loop header j = v4 < n
    { params := [4]
      term := .br .ult .w64 (v 4) (v 2) (to 4) (to 5) },
    -- 4: inc v, store at [j], j := j + 1
    { body := #[
        .call [] t.ops.inc [v 1],
        .store .w64 (Ops.elemAt .boxed 3 4) (v 1),
        .assign 5 (.bin .add .w64 (v 4) (i 1))]
      term := .jump (to 3 [v 5]) },
    -- 5: set size = n, return cell
    { body := #[.store .w64 (cellAddr 3 8) (v 2)]
      term := .ret [v 3] }]

/-- `arrSize(a) -> tagged size`:
returns `1` (tagged `0`) on the empty array immediate, else `(Ops.size a <<< 1) ||| 1`. -/
def wrapSize (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_size"
  params := [0]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [i 1] },
    { body := #[
        .call [1] t.size [v 0],
        .assign 2 (.bin .shl .w64 (v 1) (i 1)),
        .assign 3 (.bin .or .w64 (v 2) (i 1))]
      term := .ret [v 3] }]

/-- `arrGet(a, idx) -> elem`:
traps on empty array or out-of-bounds index; otherwise returns borrowed element `a[idx >>> 1]`. -/
def wrapGet (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_get"
  params := [0, 1]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .trap, cold := true },
    { body := #[
        .assign 2 (.bin .shr .w64 (v 1) (i 1)),
        .call [3] t.get [v 0, v 2]]
      term := .ret [v 3] }]

/-- `arrSet(a, idx, val) -> a'`:
traps on empty array or out-of-bounds index; otherwise delegates to `Ops.set .boxed`,
releases the overwritten element via `decArr`, and returns `a'`. -/
def wrapSet (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_set"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .trap, cold := true },
    { body := #[
        .assign 3 (.bin .shr .w64 (v 1) (i 1)),
        .call [4, 5] t.set [v 0, v 3, v 2],
        .call [] t.ops.dec [v 5]]
      term := .ret [v 4] }]

/-- `arrPush(a, val) -> a'`:
on the empty immediate, allocates a fresh capacity-1 boxed cell holding `[val]`;
on a non-empty array, delegates to `Ops.push .boxed`. -/
def wrapPush (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_push"
  params := [0, 1]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { body := #[
        .call [2] t.ops.alloc [i 1],
        .store .w64 (cellAddr 2 24) (v 1),
        .store .w64 (cellAddr 2 8) (i 1)]
      term := .ret [v 2] },
    { body := #[.call [3] t.push [v 0, v 1]]
      term := .ret [v 3] }]

/-- `arrPop(a) -> a'`:
* empty immediate -> returns `1`;
* size 1 -> releases `a` via `decArr` and returns `1`;
* size >= 2 -> delegates to `Ops.pop .boxed`, releases dropped last element via `decArr`, returns `a'`. -/
def wrapPop (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_pop"
  params := [0]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [i 1] },
    { body := #[.call [1] t.size [v 0]]
      term := .br .eq .w64 (v 1) (i 1) (to 3) (to 4) },
    { body := #[.call [] t.ops.dec [v 0]]
      term := .ret [i 1] },
    { body := #[
        .call [2, 3] t.pop [v 0],
        .call [] t.ops.dec [v 3]]
      term := .ret [v 2] }]

/-- `arrAppend(a, b) -> a ++ b`:
consumes `a`, reads `b`. Handles empty immediates cleanly and delegates the non-empty case
to `Ops.copySlice .boxed (b, 0, a, |a|, |b|)`. -/
def wrapAppend (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_append"
  params := [0, 1]
  results := 1
  blocks := #[
    -- 0: a empty?
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 4) },
    -- 1: a empty; b empty?
    { term := .br .tnz .w64 (v 1) (i 1) (to 2) (to 3) },
    -- 2: both empty
    { term := .ret [i 1] },
    -- 3: a empty, b non-empty -> fresh copy of b
    { body := #[
        .call [2] t.size [v 1],
        .call [3] t.extract [v 1, i 0, v 2]]
      term := .ret [v 3] },
    -- 4: a non-empty; b empty?
    { term := .br .tnz .w64 (v 1) (i 1) (to 5) (to 6) },
    -- 5: a non-empty, b empty -> fresh copy of a, release a
    { body := #[
        .call [4] t.size [v 0],
        .call [5] t.extract [v 0, i 0, v 4],
        .call [] t.ops.dec [v 0]]
      term := .ret [v 5] },
    -- 6: both non-empty -> copySlice(src := b, sOff := 0, dst := a, dOff := |a|, len := |b|)
    { body := #[
        .call [6] t.size [v 0],
        .call [7] t.size [v 1],
        .call [8] t.copySlice [v 1, i 0, v 0, v 6, v 7]]
      term := .ret [v 8] }]

/-- `arrExtract(a, start, stop) -> extractList a start stop`:
returns `1` when `a` is empty or the slice is empty; otherwise delegates to `Ops.extract .boxed`. -/
def wrapExtract (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_extract"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [i 1] },
    { body := #[
        .call [3] t.size [v 0],
        .assign 4 (.bin .shr .w64 (v 1) (i 1)),
        .assign 5 (.bin .shr .w64 (v 2) (i 1)),
        .assign 6 (.select .ult .w64 (v 5) (v 3) (v 5) (v 3))]
      term := .br .ult .w64 (v 4) (v 6) (to 3) (to 4) },
    { body := #[.call [7] t.extract [v 0, v 4, v 5]]
      term := .ret [v 7] },
    { term := .ret [i 1] }]

/-- `arrCopySlice(src, sOff, dst, dOff, len) -> copySliceList src sOff dst dOff len`:
reads `src`, consumes `dst`. Handles empty `dst` / empty `src` cleanly and delegates the
both-non-empty case to `Ops.copySlice .boxed`. -/
def wrapCopySlice (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_copy_slice"
  params := [0, 1, 2, 3, 4]
  results := 1
  blocks := #[
    -- 0: dst empty?
    { term := .br .tnz .w64 (v 2) (i 1) (to 1) (to 5) },
    -- 1: dst empty; src empty?
    { term := .br .tnz .w64 (v 0) (i 1) (to 2) (to 3) },
    -- 2: both empty
    { term := .ret [i 1] },
    -- 3: dst empty, src non-empty -> extract src sOff (sOff + len)
    { body := #[
        .call [5] t.size [v 0],
        .assign 6 (.bin .shr .w64 (v 1) (i 1)),
        .assign 7 (.bin .shr .w64 (v 4) (i 1)),
        .assign 8 (.bin .add .w64 (v 6) (v 7)),
        .assign 9 (.select .ult .w64 (v 8) (v 5) (v 8) (v 5))]
      term := .br .ult .w64 (v 6) (v 9) (to 4) (to 8) },
    -- 4: non-empty extract from src
    { body := #[.call [10] t.extract [v 0, v 6, v 8]]
      term := .ret [v 10] },
    -- 5: dst non-empty; src empty?
    { term := .br .tnz .w64 (v 0) (i 1) (to 6) (to 7) },
    -- 6: src empty, dst non-empty -> fresh copy of dst, release dst
    { body := #[
        .call [11] t.size [v 2],
        .call [12] t.extract [v 2, i 0, v 11],
        .call [] t.ops.dec [v 2]]
      term := .ret [v 12] },
    -- 7: both non-empty -> Ops.copySlice .boxed
    { body := #[
        .assign 13 (.bin .shr .w64 (v 1) (i 1)),
        .assign 14 (.bin .shr .w64 (v 3) (i 1)),
        .assign 15 (.bin .shr .w64 (v 4) (i 1)),
        .call [16] t.copySlice [v 0, v 13, v 2, v 14, v 15]]
      term := .ret [v 16] },
    -- 8: empty extract from src into empty dst
    { term := .ret [i 1] }]

/-- `arrOfList(l) -> a`:
reads boxed list `l` (odd = `nil`, even = `cons` cell with head at `+8`, tail at `+16`).
* empty list (odd word) -> returns the empty array immediate `1`;
* non-empty list (even pointer) -> delegates to `Ops.ofList .boxed`, returning a fresh non-empty
  boxed `ArrCell` whose elements have each been incremented. -/
def wrapOfList (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_of_list"
  params := [0]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [i 1] },
    { body := #[.call [1] t.ofList [v 0]]
      term := .ret [v 1] }]

/-- `arrToList(a) -> l`:
reads boxed array `a` (odd `1` = empty immediate, even = non-empty `ArrCell`).
* empty array immediate -> returns `ll.nilWord` (`List.nil`);
* non-empty array -> delegates to `Ops.toList .boxed`, allocating fresh `cons` cells via
  `Ops.allocCell ListLayout.consCls ll.consHeader` and incrementing every copied element. -/
def wrapToList (t : ArrWrapperFns) (ll : ListLayout := {}) : Func where
  name := "rt_rc_arr_to_list"
  params := [0]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [.imm ll.nilWord] },
    { body := #[.call [1] t.toList [v 0]]
      term := .ret [v 1] }]

/-- The wrapper `Lir.Func` for a `Src.ArrOp`. -/
def arrOpWrapperFunc (t : ArrWrapperFns) (ll : ListLayout := {}) : Src.ArrOp → Option Func
  | .empty => some wrapEmpty
  | .replicate => some (wrapReplicate t)
  | .size => some (wrapSize t)
  | .get => some (wrapGet t)
  | .set => some (wrapSet t)
  | .push => some (wrapPush t)
  | .pop => some (wrapPop t)
  | .append => some (wrapAppend t)
  | .extract => some (wrapExtract t)
  | .copySlice => some (wrapCopySlice t)
  | .ofList => some (wrapOfList t)
  | .toList => some (wrapToList t ll)

/-- The 12 wrapper functions in `supportedArrOps` order. -/
def arrWrapperFuncs (t : ArrWrapperFns) (ll : ListLayout := {}) : List Func :=
  [ wrapEmpty, wrapReplicate t, wrapSize t, wrapGet t, wrapSet t,
    wrapPush t, wrapPop t, wrapAppend t, wrapExtract t, wrapCopySlice t,
    wrapOfList t, wrapToList t ll ]

theorem arrWrapperFuncs_length (t : ArrWrapperFns) (ll : ListLayout := {}) :
    (arrWrapperFuncs t ll).length = supportedArrOps.length := rfl

theorem arrWrapperFuncs_getElem? (t : ArrWrapperFns) (ll : ListLayout := {})
    {op : Src.ArrOp} {idx : Nat} (h : arrOpIndex op = some idx) :
    (arrWrapperFuncs t ll)[idx]? = arrOpWrapperFunc t ll op := by
  cases op <;> simp [arrOpIndex] at h <;> subst h <;> rfl

/-- The 15 underlying `Ops` procedures installed before the 12 wrappers on the certified RC array
route (`arrClassFor`, `arrClassWords`, `alloc .boxed`, `copy .boxed`, `incs`, `size`, `get .boxed`,
`set .boxed`, `push .boxed`, `pop .boxed`, `extract .boxed`, `copySlice .boxed`, `ofList .boxed`,
`allocCell ListLayout.consCls ll.consHeader`, `toList .boxed`). -/
def arrBaseProcs (t : Ops.Fns) (consCellFn : FunId) (ll : ListLayout := {}) : List Func :=
  [ arrClassFor, arrClassWords,
    Ops.alloc t .boxed, Ops.copy .boxed, Ops.incs t,
    Ops.size, Ops.get .boxed, Ops.set t .boxed, Ops.push t .boxed,
    Ops.pop t .boxed, Ops.extract t .boxed, Ops.copySlice t .boxed,
    Ops.ofList t .boxed, Ops.allocCell ListLayout.consCls ll.consHeader,
    Ops.toList t .boxed consCellFn ll.nilWord ]

theorem arrBaseProcs_length (t : Ops.Fns) (consCellFn : FunId) (ll : ListLayout := {}) :
    (arrBaseProcs t consCellFn ll).length = 15 := rfl

/-! ## ElemKind-Parametric Certified RC Array Wrappers (DR3 Packed `UInt8`/`UInt16`/`UInt32`/`UInt64` + Boxed)

Generalizes the 12 certified RC array wrappers and 15 base runtime procedures over any
`k : ElemKind` (`.boxed`, `.packed .w8`, `.packed .w16`, `.packed .w32`, `.packed .w64`).
For `.packed w`:
* Elements are unboxed `w`-bit values (`k.scan = 0`, never incremented or decremented).
* `Ops.set` and `Ops.pop` return 1 result (the updated array) with zero element-drop calls.
* Releasing any packed array cell via `Gen.decArr` takes the O(1) leaf fast path (`scan = 0`,
  block 5 → block 11) and returns the cell directly to its size-class free list.
* For `k = .boxed`, every `K`-generalized wrapper and `arrBaseProcsK` coincides identically
  with the existing boxed definitions (`rfl`). -/

/-- Name suffix for ElemKind-parametric wrappers (empty for `.boxed` so `.boxed` is identical). -/
def wrapKindSuffix : ElemKind → String
  | .boxed => ""
  | .packed .w8 => "_u8"
  | .packed .w16 => "_u16"
  | .packed .w32 => "_u32"
  | .packed .w64 => "_u64"

/-- ElemKind-parametric `arrReplicate(n, v) -> a`:
* For `.boxed`, identical to `wrapReplicate t` (counts `v` via `inc`/`dec`).
* For `.packed w`, fills raw `w`-bit element `v` into slots `0 ..< n` with zero RC calls on `v`. -/
def wrapReplicateK (t : ArrWrapperFns) (k : ElemKind) : Func :=
  if k.isBoxed then wrapReplicate t else
  { name := s!"rt_rc_arr_replicate{wrapKindSuffix k}"
    params := [0, 1]
    results := 1
    blocks := #[
      -- 0: untag n, branch on n == 0
      { body := #[.assign 2 (.bin .shr .w64 (v 0) (i 1))]
        term := .br .eq .w64 (v 2) (i 0) (to 1) (to 2) },
      -- 1: n == 0 -> return empty immediate 1 (packed v is uncounted)
      { term := .ret [i 1] },
      -- 2: n > 0 -> alloc packed cell of capacity n, loop j = 0 ..< n
      { body := #[.call [3] t.ops.alloc [v 2]]
        term := .jump (to 3 [i 0]) },
      -- 3: loop header j = v4 < n
      { params := [4]
        term := .br .ult .w64 (v 4) (v 2) (to 4) (to 5) },
      -- 4: store raw w-bit v at [j], j := j + 1
      { body := #[
          .store k.width (Ops.elemAt k 3 4) (v 1),
          .assign 5 (.bin .add .w64 (v 4) (i 1))]
        term := .jump (to 3 [v 5]) },
      -- 5: set size = n, return cell
      { body := #[.store .w64 (cellAddr 3 8) (v 2)]
        term := .ret [v 3] }] }

/-- ElemKind-parametric `arrSet(a, idx, val) -> a'`:
* For `.boxed`, identical to `wrapSet t` (calls 2-result `Ops.set .boxed` and drops overwritten element).
* For `.packed w`, calls 1-result `Ops.set (.packed w)` with zero element-drop call. -/
def wrapSetK (t : ArrWrapperFns) (k : ElemKind) : Func :=
  if k.isBoxed then wrapSet t else
  { name := s!"rt_rc_arr_set{wrapKindSuffix k}"
    params := [0, 1, 2]
    results := 1
    blocks := #[
      { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
      { term := .trap, cold := true },
      { body := #[
          .assign 3 (.bin .shr .w64 (v 1) (i 1)),
          .call [4] t.set [v 0, v 3, v 2]]
        term := .ret [v 4] }] }

/-- ElemKind-parametric `arrPush(a, val) -> a'`:
* For `.boxed`, identical to `wrapPush t`.
* For `.packed w`, stores raw `w`-bit `val` at `cellAddr 2 24` when growing from empty immediate `1`. -/
def wrapPushK (t : ArrWrapperFns) (k : ElemKind) : Func :=
  if k.isBoxed then wrapPush t else
  { name := s!"rt_rc_arr_push{wrapKindSuffix k}"
    params := [0, 1]
    results := 1
    blocks := #[
      { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
      { body := #[
          .call [2] t.ops.alloc [i 1],
          .store k.width (cellAddr 2 24) (v 1),
          .store .w64 (cellAddr 2 8) (i 1)]
        term := .ret [v 2] },
      { body := #[.call [3] t.push [v 0, v 1]]
        term := .ret [v 3] }] }

/-- ElemKind-parametric `arrPop(a) -> a'`:
* For `.boxed`, identical to `wrapPop t` (drops popped element via `decArr`).
* For `.packed w`, size 1 recycles the leaf cell in O(1) via `Gen.decArr`; size ≥ 2 calls
  1-result `Ops.pop (.packed w)` with zero element-drop call. -/
def wrapPopK (t : ArrWrapperFns) (k : ElemKind) : Func :=
  if k.isBoxed then wrapPop t else
  { name := s!"rt_rc_arr_pop{wrapKindSuffix k}"
    params := [0]
    results := 1
    blocks := #[
      { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
      { term := .ret [i 1] },
      { body := #[.call [1] t.size [v 0]]
        term := .br .eq .w64 (v 1) (i 1) (to 3) (to 4) },
      { body := #[.call [] t.ops.dec [v 0]]
        term := .ret [i 1] },
      { body := #[.call [2] t.pop [v 0]]
        term := .ret [v 2] }] }

/-- ElemKind-parametric wrapper `Lir.Func` for a `Src.ArrOp`. -/
def arrOpWrapperFuncK (t : ArrWrapperFns) (k : ElemKind) (ll : ListLayout := {}) :
    Src.ArrOp → Option Func
  | .empty => some wrapEmpty
  | .replicate => some (wrapReplicateK t k)
  | .size => some (wrapSize t)
  | .get => some (wrapGet t)
  | .set => some (wrapSetK t k)
  | .push => some (wrapPushK t k)
  | .pop => some (wrapPopK t k)
  | .append => some (wrapAppend t)
  | .extract => some (wrapExtract t)
  | .copySlice => some (wrapCopySlice t)
  | .ofList => some (wrapOfList t)
  | .toList => some (wrapToList t ll)

/-- All 12 ElemKind-parametric wrapper functions in `supportedArrOps` order. -/
def arrWrapperFuncsK (t : ArrWrapperFns) (k : ElemKind) (ll : ListLayout := {}) : List Func :=
  [ wrapEmpty, wrapReplicateK t k, wrapSize t, wrapGet t, wrapSetK t k,
    wrapPushK t k, wrapPopK t k, wrapAppend t, wrapExtract t, wrapCopySlice t,
    wrapOfList t, wrapToList t ll ]

/-- The 15 underlying `Ops` procedures instantiated at element kind `k` (`.boxed` or `.packed w`). -/
def arrBaseProcsK (t : Ops.Fns) (k : ElemKind) (consCellFn : FunId) (ll : ListLayout := {}) :
    List Func :=
  [ arrClassFor, arrClassWords,
    Ops.alloc t k, Ops.copy k, Ops.incs t,
    Ops.size, Ops.get k, Ops.set t k, Ops.push t k,
    Ops.pop t k, Ops.extract t k, Ops.copySlice t k,
    Ops.ofList t k, Ops.allocCell ListLayout.consCls ll.consHeader,
    Ops.toList t k consCellFn ll.nilWord ]

theorem arrWrapperFuncsK_boxed (t : ArrWrapperFns) (ll : ListLayout := {}) :
    arrWrapperFuncsK t .boxed ll = arrWrapperFuncs t ll := rfl

theorem arrBaseProcsK_boxed (t : Ops.Fns) (consCellFn : FunId) (ll : ListLayout := {}) :
    arrBaseProcsK t .boxed consCellFn ll = arrBaseProcs t consCellFn ll := rfl

theorem arrWrapperFuncsK_length (t : ArrWrapperFns) (k : ElemKind) (ll : ListLayout := {}) :
    (arrWrapperFuncsK t k ll).length = supportedArrOps.length := rfl

theorem arrBaseProcsK_length (t : Ops.Fns) (k : ElemKind) (consCellFn : FunId) (ll : ListLayout := {}) :
    (arrBaseProcsK t k consCellFn ll).length = 15 := rfl

theorem arrWrapperFuncsK_getElem? (t : ArrWrapperFns) (k : ElemKind) (ll : ListLayout := {})
    {op : Src.ArrOp} {idx : Nat} (h : arrOpIndex op = some idx) :
    (arrWrapperFuncsK t k ll)[idx]? = arrOpWrapperFuncK t k ll op := by
  cases op <;> simp [arrOpIndex] at h <;> subst h <;> rfl

/-! ## Adaptive Certified Packed + Boxed Array Wrappers (`.packed .w8` / `.packed .w32` / `.boxed`)

Dynamically represents every non-empty array cell in the tightest fitting `ElemKind`:
* `.packed .w8` (`tag = 0x7F02`, `scan = 0`): odd immediate elements `2 * b + 1` with `b < 256`
  (`(w &&& maskNotU8) == 1`), stored as raw bytes `b = w >>> 1` (8× smaller, O(1) leaf `decArr`).
* `.packed .w32` (`tag = 0x7F04`, `scan = 0`): odd immediate elements `2 * u + 1` with `u < 2^32`
  (`(w &&& maskNotU32) == 1`), stored as raw 32-bit words `u = w >>> 1` (2× smaller, O(1) leaf `decArr`).
* `.boxed` (`tag = 0x7F01`, `scan = 0xFF`): arbitrary tagged 64-bit words (pointers or `Nat ≥ 2^32`).

When a `set`, `push`, or cross-kind `copySlice` introduces an element wider than the cell's
current kind, the cold promotion helper (`promote`) widens the cell to the target kind seamlessly. -/

/-- Bitmask testing whether a tagged 64-bit word `w` encodes a byte `2 * b + 1` (`b < 256`):
`(w &&& maskNotU8) == 1 ↔ w % 2 = 1 ∧ w < 512`. -/
def maskNotU8 : Word := 0xFFFFFFFFFFFFFE01

/-- Bitmask testing whether a tagged 64-bit word `w` encodes a 32-bit immediate `2 * u + 1`
(`u < 2^32`): `(w &&& maskNotU32) == 1 ↔ w % 2 = 1 ∧ w < 2^33`. -/
def maskNotU32 : Word := 0xFFFFFFFE00000001

/-- Header tag word of `.packed .w8` (`0x7F02`). -/
def tagU8Word : Word := UInt64.ofNat (ElemKind.packed .w8).tag

/-- Header tag word of `.packed .w32` (`0x7F04`). -/
def tagU32Word : Word := UInt64.ofNat (ElemKind.packed .w32).tag

/-- Function indices for one packed element kind's underlying `Ops` procedures. -/
structure PackedKindFns where
  ops : Ops.Fns
  get : FunId
  set : FunId
  push : FunId
  pop : FunId
  extract : FunId
  copySlice : FunId
  ofList : FunId
  toList : FunId
  deriving DecidableEq, Repr, Inhabited

/-- Complete function-index table for the adaptive `.packed .w8` / `.packed .w32` / `.boxed`
certified RC array runtime. Preserves `boxed : ArrWrapperFns` at its exact original indices. -/
structure ArrAdaptiveFns where
  boxed : ArrWrapperFns
  u8 : PackedKindFns
  u32 : PackedKindFns
  widenU8ToU32 : FunId
  widenU8ToBoxed : FunId
  widenU32ToBoxed : FunId
  promoteU8ToU32 : FunId
  promoteU8ToBoxed : FunId
  promoteU32ToBoxed : FunId
  copySliceU8U32 : FunId
  copySliceU8Boxed : FunId
  copySliceU32U8 : FunId
  copySliceU32Boxed : FunId
  copySliceBoxedU8 : FunId
  copySliceBoxedU32 : FunId
  extractAny : FunId
  copySliceAny : FunId
  deriving DecidableEq, Repr, Inhabited

/-- Copy `n` elements from `src[sOff ..< sOff + n]` of packed kind `kSrc` into
`dst[dOff ..< dOff + n]` of wider kind `kDst` (zero-extending `.w8 → .w32`, or retagging
`(x <<< 1) ||| 1` into `.boxed`). Uses the exact same 5-argument ABI as `Ops.copy`:
`[src=0, sOff=1, dst=2, dOff=3, n=4]`. -/
def widenCopy (kSrc kDst : ElemKind) : Func where
  name := s!"rt_arr_widen_{Ops.kindName kSrc}_to_{Ops.kindName kDst}"
  params := [0, 1, 2, 3, 4]
  results := 0
  blocks := #[
    { term := .jump (to 1 [i 0]) },
    { params := [5]
      term := .br .ult .w64 (v 5) (v 4) (to 2) (to 3) },
    { body := if kDst.isBoxed then
          #[.assign 6 (.bin .add .w64 (v 1) (v 5)),
            .assign 7 (.load kSrc.width .zero (Ops.elemAt kSrc 0 6)),
            .assign 8 (.bin .shl .w64 (v 7) (i 1)),
            .assign 9 (.bin .or .w64 (v 8) (i 1)),
            .assign 10 (.bin .add .w64 (v 3) (v 5)),
            .store .w64 (Ops.elemAt .boxed 2 10) (v 9),
            .assign 11 (.bin .add .w64 (v 5) (i 1))]
        else
          #[.assign 6 (.bin .add .w64 (v 1) (v 5)),
            .assign 7 (.load kSrc.width .zero (Ops.elemAt kSrc 0 6)),
            .assign 10 (.bin .add .w64 (v 3) (v 5)),
            .store kDst.width (Ops.elemAt kDst 2 10) (v 7),
            .assign 11 (.bin .add .w64 (v 5) (i 1))]
      term := .jump (to 1 [v 11]) },
    { term := .ret [] }]

/-- Allocate a fresh unique array cell of kind `kDst` with capacity `≥ |src| + extra`, widen all
`|src|` elements from packed kind `kSrc` into `kDst` via `widenFn`, set its size to `|src|`, and
return it. Reads `src` without releasing it. -/
def promote (allocFn widenFn : FunId) (kSrc kDst : ElemKind) : Func where
  name := s!"rt_arr_promote_{Ops.kindName kSrc}_to_{Ops.kindName kDst}"
  params := [0, 1]
  results := 1
  blocks := #[
    { body := #[
        .assign 2 (.load .w64 .zero (cellAddr 0 8)),
        .assign 3 (.bin .add .w64 (v 2) (v 1)),
        .call [4] allocFn [v 3],
        .call [] widenFn [v 0, i 0, v 4, i 0, v 2],
        .store .w64 (cellAddr 4 8) (v 2)]
      term := .ret [v 4] }]

/-- Single-allocation cross-kind `copySlice(src, sOff, dst, dOff, len)` where `kSrc ≠ kDst` and
`kRes` is the wider of `kSrc` and `kDst`. Increments only the boxed operand's copied elements (if
any), allocates the result cell of kind `kRes` once, copies/widens the three segments directly into
the result, releases `dst`, and returns the result. -/
def copySliceMixed (tRes : Ops.Fns) (widenFn : FunId) (kSrc kDst kRes : ElemKind) : Func :=
  let dstCopyFn := if kDst == kRes then tRes.copy else widenFn
  let srcCopyFn := if kSrc == kRes then tRes.copy else widenFn
  { name := s!"rt_arr_copy_slice_{Ops.kindName kSrc}_{Ops.kindName kDst}"
    params := [0, 1, 2, 3, 4]
    results := 1
    blocks := #[
      -- 0: identical index arithmetic to `Ops.copySlice`
      { body := #[.assign 5 (.load .w64 .zero (cellAddr 0 8)),
          .assign 6 (.load .w64 .zero (cellAddr 2 8)),
          .assign 7 (.bin .sub .w64 (v 5) (v 1)),
          .assign 8 (.select .ult .w64 (v 1) (v 5) (v 7) (i 0)),
          .assign 9 (.select .ult .w64 (v 4) (v 8) (v 4) (v 8)),
          .assign 15 (.select .ult .w64 (v 1) (v 5) (v 1) (i 0)),
          .assign 10 (.select .ult .w64 (v 3) (v 6) (v 3) (v 6)),
          .assign 11 (.bin .add .w64 (v 10) (v 9)),
          .assign 12 (.select .ult .w64 (v 11) (v 6) (v 6) (v 11)),
          .assign 16 (.select .ult .w64 (v 11) (v 6) (v 11) (v 6)),
          .assign 13 (.bin .sub .w64 (v 6) (v 16)),
          .assign 17 (.bin .add .w64 (v 15) (v 9))]
        term := .jump (to 1) },
      -- 1: increment only the boxed operand's copied slices (packed slices need zero RC work)
      { body :=
          if kDst.isBoxed then
            #[.call [] tRes.incs [v 2, i 0, v 10], .call [] tRes.incs [v 2, v 16, v 6]]
          else if kSrc.isBoxed then
            #[.call [] tRes.incs [v 0, v 15, v 17]]
          else #[]
        term := .jump (to 2) },
      -- 2: single alloc of kRes, three copy/widen calls, store size, release dst
      { body := #[.call [18] tRes.alloc [v 12],
          .call [] dstCopyFn [v 2, i 0, v 18, i 0, v 10],
          .call [] srcCopyFn [v 0, v 15, v 18, v 10, v 9],
          .call [] dstCopyFn [v 2, v 16, v 18, v 16, v 13],
          .store .w64 (cellAddr 18 8) (v 12),
          .call [] tRes.dec [v 2]]
        term := .ret [v 18] }] }

/-- Kind-dispatching `extract` on any non-empty array cell (`src, start, stop -> fresh array`). -/
def extractAnyProc (t : ArrAdaptiveFns) : Func where
  name := "rt_arr_extract_any"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    { body := #[.assign 3 (.load .w16 .zero (cellAddr 0 2))]
      term := .br .eq .w64 (v 3) (.imm tagU8Word) (to 1) (to 2) },
    { body := #[.call [4] t.u8.extract [v 0, v 1, v 2]]
      term := .ret [v 4] },
    { term := .br .eq .w64 (v 3) (.imm tagU32Word) (to 3) (to 4) },
    { body := #[.call [5] t.u32.extract [v 0, v 1, v 2]]
      term := .ret [v 5] },
    { body := #[.call [6] t.boxed.extract [v 0, v 1, v 2]]
      term := .ret [v 6] }]

/-- Kind-dispatching `copySlice` on any two non-empty array cells `(src, sOff, dst, dOff, len)`,
routing same-kind pairs to `Ops.copySlice k` and cross-kind pairs to single-allocation
`copySliceMixed`. Reads `src`, consumes `dst`. -/
def copySliceAnyProc (t : ArrAdaptiveFns) : Func where
  name := "rt_arr_copy_slice_any"
  params := [0, 1, 2, 3, 4]
  results := 1
  blocks := #[
    -- 0: load tags of src (v5) and dst (v6)
    { body := #[
        .assign 5 (.load .w16 .zero (cellAddr 0 2)),
        .assign 6 (.load .w16 .zero (cellAddr 2 2))]
      term := .br .eq .w64 (v 5) (.imm tagU8Word) (to 1) (to 6) },
    -- 1: src is u8; check dst
    { term := .br .eq .w64 (v 6) (.imm tagU8Word) (to 2) (to 3) },
    -- 2: u8, u8
    { body := #[.call [7] t.u8.copySlice [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 7] },
    -- 3: src is u8, dst is u32 or boxed
    { term := .br .eq .w64 (v 6) (.imm tagU32Word) (to 4) (to 5) },
    -- 4: u8, u32
    { body := #[.call [8] t.copySliceU8U32 [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 8] },
    -- 5: u8, boxed
    { body := #[.call [9] t.copySliceU8Boxed [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 9] },
    -- 6: src is u32 or boxed
    { term := .br .eq .w64 (v 5) (.imm tagU32Word) (to 7) (to 12) },
    -- 7: src is u32; check dst
    { term := .br .eq .w64 (v 6) (.imm tagU8Word) (to 8) (to 9) },
    -- 8: u32, u8
    { body := #[.call [10] t.copySliceU32U8 [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 10] },
    -- 9: src is u32, dst is u32 or boxed
    { term := .br .eq .w64 (v 6) (.imm tagU32Word) (to 10) (to 11) },
    -- 10: u32, u32
    { body := #[.call [11] t.u32.copySlice [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 11] },
    -- 11: u32, boxed
    { body := #[.call [12] t.copySliceU32Boxed [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 12] },
    -- 12: src is boxed; check dst
    { term := .br .eq .w64 (v 6) (.imm tagU8Word) (to 13) (to 14) },
    -- 13: boxed, u8
    { body := #[.call [13] t.copySliceBoxedU8 [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 13] },
    -- 14: src is boxed, dst is u32 or boxed
    { term := .br .eq .w64 (v 6) (.imm tagU32Word) (to 15) (to 16) },
    -- 15: boxed, u32
    { body := #[.call [14] t.copySliceBoxedU32 [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 14] },
    -- 16: boxed, boxed
    { body := #[.call [15] t.boxed.copySlice [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 15] }]

/-- Adaptive `arrReplicate(n, v) -> a`: allocates `.packed .w8` when `v` fits in a byte,
`.packed .w32` when `v` fits in 32 bits, else `.boxed`. -/
def wrapReplicateAdaptive (t : ArrAdaptiveFns) : Func where
  name := "rt_rc_arr_replicate"
  params := [0, 1]
  results := 1
  blocks := #[
    -- 0: untag n, branch on n == 0
    { body := #[.assign 2 (.bin .shr .w64 (v 0) (i 1))]
      term := .br .eq .w64 (v 2) (i 0) (to 1) (to 2) },
    -- 1: n == 0 -> drop v, return empty immediate 1
    { body := #[.call [] t.boxed.ops.dec [v 1]]
      term := .ret [i 1] },
    -- 2: check u8 fit
    { body := #[.assign 3 (.bin .and .w64 (v 1) (.imm maskNotU8))]
      term := .br .eq .w64 (v 3) (i 1) (to 3) (to 7) },
    -- 3: packed u8
    { body := #[
        .assign 4 (.bin .shr .w64 (v 1) (i 1)),
        .call [5] t.u8.ops.alloc [v 2]]
      term := .jump (to 4 [i 0]) },
    { params := [6]
      term := .br .ult .w64 (v 6) (v 2) (to 5) (to 6) },
    { body := #[
        .store .w8 (Ops.elemAt (.packed .w8) 5 6) (v 4),
        .assign 7 (.bin .add .w64 (v 6) (i 1))]
      term := .jump (to 4 [v 7]) },
    { body := #[.store .w64 (cellAddr 5 8) (v 2)]
      term := .ret [v 5] },
    -- 7: check u32 fit
    { body := #[.assign 8 (.bin .and .w64 (v 1) (.imm maskNotU32))]
      term := .br .eq .w64 (v 8) (i 1) (to 8) (to 12) },
    -- 8: packed u32
    { body := #[
        .assign 9 (.bin .shr .w64 (v 1) (i 1)),
        .call [10] t.u32.ops.alloc [v 2]]
      term := .jump (to 9 [i 0]) },
    { params := [11]
      term := .br .ult .w64 (v 11) (v 2) (to 10) (to 11) },
    { body := #[
        .store .w32 (Ops.elemAt (.packed .w32) 10 11) (v 9),
        .assign 12 (.bin .add .w64 (v 11) (i 1))]
      term := .jump (to 9 [v 12]) },
    { body := #[.store .w64 (cellAddr 10 8) (v 2)]
      term := .ret [v 10] },
    -- 12: boxed
    { body := #[
        .call [13] t.boxed.ops.alloc [v 2],
        .store .w64 (cellAddr 13 24) (v 1)]
      term := .jump (to 13 [i 1]) },
    { params := [14]
      term := .br .ult .w64 (v 14) (v 2) (to 14) (to 15) },
    { body := #[
        .call [] t.boxed.ops.inc [v 1],
        .store .w64 (Ops.elemAt .boxed 13 14) (v 1),
        .assign 15 (.bin .add .w64 (v 14) (i 1))]
      term := .jump (to 13 [v 15]) },
    { body := #[.store .w64 (cellAddr 13 8) (v 2)]
      term := .ret [v 13] }]

/-- Adaptive `arrGet(a, idx) -> elem`: checks empty and bounds first, then dispatches on the
16-bit header tag at `[a + 2]` (`.w8` / `.w32` / `.boxed`), retagging packed loads `(x <<< 1) ||| 1`. -/
def wrapGetAdaptive (t : ArrAdaptiveFns) : Func where
  name := "rt_rc_arr_get"
  params := [0, 1]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .trap, cold := true },
    { body := #[
        .assign 2 (.bin .shr .w64 (v 1) (i 1)),
        .assign 3 (.load .w64 .zero (cellAddr 0 8))]
      term := .br .ult .w64 (v 2) (v 3) (to 3) (to 1) },
    { body := #[.assign 4 (.load .w16 .zero (cellAddr 0 2))]
      term := .br .eq .w64 (v 4) (.imm tagU8Word) (to 4) (to 5) },
    { body := #[
        .call [5] t.u8.get [v 0, v 2],
        .assign 6 (.bin .shl .w64 (v 5) (i 1)),
        .assign 7 (.bin .or .w64 (v 6) (i 1))]
      term := .ret [v 7] },
    { term := .br .eq .w64 (v 4) (.imm tagU32Word) (to 6) (to 7) },
    { body := #[
        .call [8] t.u32.get [v 0, v 2],
        .assign 9 (.bin .shl .w64 (v 8) (i 1)),
        .assign 10 (.bin .or .w64 (v 9) (i 1))]
      term := .ret [v 10] },
    { body := #[.call [11] t.boxed.get [v 0, v 2]]
      term := .ret [v 11] }]

/-- Adaptive `arrSet(a, idx, val) -> a'`: traps on empty or OOB, updates in place (or COW) when
`val` fits the cell's element kind, and promotes to a wider kind otherwise. -/
def wrapSetAdaptive (t : ArrAdaptiveFns) : Func where
  name := "rt_rc_arr_set"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .trap, cold := true },
    { body := #[
        .assign 3 (.bin .shr .w64 (v 1) (i 1)),
        .assign 4 (.load .w64 .zero (cellAddr 0 8))]
      term := .br .ult .w64 (v 3) (v 4) (to 3) (to 1) },
    { body := #[.assign 5 (.load .w16 .zero (cellAddr 0 2))]
      term := .br .eq .w64 (v 5) (.imm tagU8Word) (to 4) (to 9) },
    -- 4: u8 cell
    { body := #[.assign 6 (.bin .and .w64 (v 2) (.imm maskNotU8))]
      term := .br .eq .w64 (v 6) (i 1) (to 5) (to 6) },
    -- 5: u8 fits
    { body := #[
        .assign 7 (.bin .shr .w64 (v 2) (i 1)),
        .call [8] t.u8.set [v 0, v 3, v 7]]
      term := .ret [v 8] },
    -- 6: u8 cell, check u32 fit
    { body := #[.assign 9 (.bin .and .w64 (v 2) (.imm maskNotU32))]
      term := .br .eq .w64 (v 9) (i 1) (to 7) (to 8) },
    -- 7: promote u8 -> u32, dec old, write u32
    { body := #[
        .call [10] t.promoteU8ToU32 [v 0, i 0],
        .call [] t.boxed.ops.dec [v 0],
        .assign 11 (.bin .shr .w64 (v 2) (i 1)),
        .store .w32 (Ops.elemAt (.packed .w32) 10 3) (v 11)]
      term := .ret [v 10] },
    -- 8: promote u8 -> boxed, dec old, write boxed
    { body := #[
        .call [12] t.promoteU8ToBoxed [v 0, i 0],
        .call [] t.boxed.ops.dec [v 0],
        .store .w64 (Ops.elemAt .boxed 12 3) (v 2)]
      term := .ret [v 12] },
    -- 9: u32 or boxed
    { term := .br .eq .w64 (v 5) (.imm tagU32Word) (to 10) (to 13) },
    -- 10: u32 cell
    { body := #[.assign 13 (.bin .and .w64 (v 2) (.imm maskNotU32))]
      term := .br .eq .w64 (v 13) (i 1) (to 11) (to 12) },
    -- 11: u32 fits
    { body := #[
        .assign 14 (.bin .shr .w64 (v 2) (i 1)),
        .call [15] t.u32.set [v 0, v 3, v 14]]
      term := .ret [v 15] },
    -- 12: promote u32 -> boxed, dec old, write boxed
    { body := #[
        .call [16] t.promoteU32ToBoxed [v 0, i 0],
        .call [] t.boxed.ops.dec [v 0],
        .store .w64 (Ops.elemAt .boxed 16 3) (v 2)]
      term := .ret [v 16] },
    -- 13: boxed cell
    { body := #[
        .call [17, 18] t.boxed.set [v 0, v 3, v 2],
        .call [] t.boxed.ops.dec [v 18]]
      term := .ret [v 17] }]

/-- Adaptive `arrPush(a, val) -> a'`: chooses the tightest kind on empty arrays, delegates to
`Ops.push k` when `val` fits, and promotes once when `val` requires a wider kind. -/
def wrapPushAdaptive (t : ArrAdaptiveFns) : Func where
  name := "rt_rc_arr_push"
  params := [0, 1]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 6) },
    -- 1: empty array -> check u8 fit
    { body := #[.assign 2 (.bin .and .w64 (v 1) (.imm maskNotU8))]
      term := .br .eq .w64 (v 2) (i 1) (to 2) (to 3) },
    -- 2: empty -> u8
    { body := #[
        .call [3] t.u8.ops.alloc [i 1],
        .assign 4 (.bin .shr .w64 (v 1) (i 1)),
        .store .w8 (cellAddr 3 24) (v 4),
        .store .w64 (cellAddr 3 8) (i 1)]
      term := .ret [v 3] },
    -- 3: empty -> check u32 fit
    { body := #[.assign 5 (.bin .and .w64 (v 1) (.imm maskNotU32))]
      term := .br .eq .w64 (v 5) (i 1) (to 4) (to 5) },
    -- 4: empty -> u32
    { body := #[
        .call [6] t.u32.ops.alloc [i 1],
        .assign 7 (.bin .shr .w64 (v 1) (i 1)),
        .store .w32 (cellAddr 6 24) (v 7),
        .store .w64 (cellAddr 6 8) (i 1)]
      term := .ret [v 6] },
    -- 5: empty -> boxed
    { body := #[
        .call [8] t.boxed.ops.alloc [i 1],
        .store .w64 (cellAddr 8 24) (v 1),
        .store .w64 (cellAddr 8 8) (i 1)]
      term := .ret [v 8] },
    -- 6: non-empty -> dispatch on tag
    { body := #[.assign 9 (.load .w16 .zero (cellAddr 0 2))]
      term := .br .eq .w64 (v 9) (.imm tagU8Word) (to 7) (to 12) },
    -- 7: u8 cell
    { body := #[.assign 10 (.bin .and .w64 (v 1) (.imm maskNotU8))]
      term := .br .eq .w64 (v 10) (i 1) (to 8) (to 9) },
    -- 8: u8 fits
    { body := #[
        .assign 11 (.bin .shr .w64 (v 1) (i 1)),
        .call [12] t.u8.push [v 0, v 11]]
      term := .ret [v 12] },
    -- 9: u8 cell, check u32 fit
    { body := #[.assign 13 (.bin .and .w64 (v 1) (.imm maskNotU32))]
      term := .br .eq .w64 (v 13) (i 1) (to 10) (to 11) },
    -- 10: promote u8 -> u32 (extra = 1), dec old, append u32
    { body := #[
        .call [14] t.promoteU8ToU32 [v 0, i 1],
        .call [] t.boxed.ops.dec [v 0],
        .assign 15 (.load .w64 .zero (cellAddr 14 8)),
        .assign 16 (.bin .shr .w64 (v 1) (i 1)),
        .store .w32 (Ops.elemAt (.packed .w32) 14 15) (v 16),
        .assign 17 (.bin .add .w64 (v 15) (i 1)),
        .store .w64 (cellAddr 14 8) (v 17)]
      term := .ret [v 14] },
    -- 11: promote u8 -> boxed (extra = 1), dec old, append boxed
    { body := #[
        .call [18] t.promoteU8ToBoxed [v 0, i 1],
        .call [] t.boxed.ops.dec [v 0],
        .assign 19 (.load .w64 .zero (cellAddr 18 8)),
        .store .w64 (Ops.elemAt .boxed 18 19) (v 1),
        .assign 20 (.bin .add .w64 (v 19) (i 1)),
        .store .w64 (cellAddr 18 8) (v 20)]
      term := .ret [v 18] },
    -- 12: u32 or boxed
    { term := .br .eq .w64 (v 9) (.imm tagU32Word) (to 13) (to 16) },
    -- 13: u32 cell
    { body := #[.assign 21 (.bin .and .w64 (v 1) (.imm maskNotU32))]
      term := .br .eq .w64 (v 21) (i 1) (to 14) (to 15) },
    -- 14: u32 fits
    { body := #[
        .assign 22 (.bin .shr .w64 (v 1) (i 1)),
        .call [23] t.u32.push [v 0, v 22]]
      term := .ret [v 23] },
    -- 15: promote u32 -> boxed (extra = 1), dec old, append boxed
    { body := #[
        .call [24] t.promoteU32ToBoxed [v 0, i 1],
        .call [] t.boxed.ops.dec [v 0],
        .assign 25 (.load .w64 .zero (cellAddr 24 8)),
        .store .w64 (Ops.elemAt .boxed 24 25) (v 1),
        .assign 26 (.bin .add .w64 (v 25) (i 1)),
        .store .w64 (cellAddr 24 8) (v 26)]
      term := .ret [v 24] },
    -- 16: boxed cell
    { body := #[.call [27] t.boxed.push [v 0, v 1]]
      term := .ret [v 27] }]

/-- Adaptive `arrPop(a) -> a'`: handles empty/size-1 identically, then dispatches on tag
(`.w8` / `.w32` call 1-result packed `Ops.pop` with zero element drop; `.boxed` drops popped elem). -/
def wrapPopAdaptive (t : ArrAdaptiveFns) : Func where
  name := "rt_rc_arr_pop"
  params := [0]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [i 1] },
    { body := #[.call [1] t.boxed.size [v 0]]
      term := .br .eq .w64 (v 1) (i 1) (to 3) (to 4) },
    { body := #[.call [] t.boxed.ops.dec [v 0]]
      term := .ret [i 1] },
    { body := #[.assign 2 (.load .w16 .zero (cellAddr 0 2))]
      term := .br .eq .w64 (v 2) (.imm tagU8Word) (to 5) (to 6) },
    { body := #[.call [3] t.u8.pop [v 0]]
      term := .ret [v 3] },
    { term := .br .eq .w64 (v 2) (.imm tagU32Word) (to 7) (to 8) },
    { body := #[.call [4] t.u32.pop [v 0]]
      term := .ret [v 4] },
    { body := #[
        .call [5, 6] t.boxed.pop [v 0],
        .call [] t.boxed.ops.dec [v 6]]
      term := .ret [v 5] }]

/-- Adaptive `arrOfList(l) -> a`: scans the non-empty list once to determine the tightest
element kind (`0` = `.w8`, `1` = `.w32`, `2` = `.boxed`) and delegates directly to `Ops.ofList k`. -/
def wrapOfListAdaptive (t : ArrAdaptiveFns) : Func where
  name := "rt_rc_arr_of_list"
  params := [0]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [i 1] },
    { term := .jump (to 3 [v 0, i 0]) },
    -- 3: scan loop cur = v1, kind = v2 (0 = u8, 1 = u32, 2 = boxed)
    { params := [1, 2]
      term := .br .tnz .w64 (v 1) (i 1) (to 8) (to 4) },
    -- 4: read head/tail
    { body := #[
        .assign 3 (.load .w64 .zero (cellAddr 1 8)),
        .assign 4 (.load .w64 .zero (cellAddr 1 16))]
      term := .br .eq .w64 (v 2) (i 0) (to 5) (to 6) },
    -- 5: currently u8 -> check u8 fit
    { body := #[.assign 5 (.bin .and .w64 (v 3) (.imm maskNotU8))]
      term := .br .eq .w64 (v 5) (i 1) (to 3 [v 4, i 0]) (to 6) },
    -- 6: check if already boxed
    { term := .br .eq .w64 (v 2) (i 2) (to 3 [v 4, i 2]) (to 7) },
    -- 7: check u32 fit
    { body := #[.assign 6 (.bin .and .w64 (v 3) (.imm maskNotU32))]
      term := .br .eq .w64 (v 6) (i 1) (to 3 [v 4, i 1]) (to 3 [v 4, i 2]) },
    -- 8: dispatch on kind v2
    { term := .br .eq .w64 (v 2) (i 0) (to 9) (to 10) },
    { body := #[.call [7] t.u8.ofList [v 0]]
      term := .ret [v 7] },
    { term := .br .eq .w64 (v 2) (i 1) (to 11) (to 12) },
    { body := #[.call [8] t.u32.ofList [v 0]]
      term := .ret [v 8] },
    { body := #[.call [9] t.boxed.ofList [v 0]]
      term := .ret [v 9] }]

/-- Adaptive `arrToList(a) -> l`: returns `ll.nilWord` on empty, else dispatches on header tag
to `Ops.toList (.packed .w8)` / `(.packed .w32)` / `.boxed`. -/
def wrapToListAdaptive (t : ArrAdaptiveFns) (ll : ListLayout := {}) : Func where
  name := "rt_rc_arr_to_list"
  params := [0]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [.imm ll.nilWord] },
    { body := #[.assign 1 (.load .w16 .zero (cellAddr 0 2))]
      term := .br .eq .w64 (v 1) (.imm tagU8Word) (to 3) (to 4) },
    { body := #[.call [2] t.u8.toList [v 0]]
      term := .ret [v 2] },
    { term := .br .eq .w64 (v 1) (.imm tagU32Word) (to 5) (to 6) },
    { body := #[.call [3] t.u32.toList [v 0]]
      term := .ret [v 3] },
    { body := #[.call [4] t.boxed.toList [v 0]]
      term := .ret [v 4] }]

/-- Helper `ArrWrapperFns` view routing `extract` and `copySlice` through `extractAny`/`copySliceAny`
so `wrapAppend`, `wrapExtract`, and `wrapCopySlice` work polymorphically across all 3 kinds. -/
def ArrAdaptiveFns.polyView (t : ArrAdaptiveFns) : ArrWrapperFns :=
  { t.boxed with extract := t.extractAny, copySlice := t.copySliceAny }

/-- Adaptive wrapper `Lir.Func` for a `Src.ArrOp`. -/
def arrOpWrapperFuncAdaptive (t : ArrAdaptiveFns) (ll : ListLayout := {}) :
    Src.ArrOp → Option Func
  | .empty => some wrapEmpty
  | .replicate => some (wrapReplicateAdaptive t)
  | .size => some (wrapSize t.boxed)
  | .get => some (wrapGetAdaptive t)
  | .set => some (wrapSetAdaptive t)
  | .push => some (wrapPushAdaptive t)
  | .pop => some (wrapPopAdaptive t)
  | .append => some (wrapAppend t.polyView)
  | .extract => some (wrapExtract t.polyView)
  | .copySlice => some (wrapCopySlice t.polyView)
  | .ofList => some (wrapOfListAdaptive t)
  | .toList => some (wrapToListAdaptive t ll)

/-- All 12 adaptive wrapper functions in `supportedArrOps` order. -/
def arrWrapperFuncsAdaptive (t : ArrAdaptiveFns) (ll : ListLayout := {}) : List Func :=
  [ wrapEmpty, wrapReplicateAdaptive t, wrapSize t.boxed, wrapGetAdaptive t, wrapSetAdaptive t,
    wrapPushAdaptive t, wrapPopAdaptive t, wrapAppend t.polyView, wrapExtract t.polyView,
    wrapCopySlice t.polyView, wrapOfListAdaptive t, wrapToListAdaptive t ll ]

/-- The 10 per-kind `Ops` procedures for one packed element kind `k` (reusing shared `classFor`,
`classWords`, `size`, `allocCell`). -/
def packedKindProcs (t : Ops.Fns) (k : ElemKind) (consCellFn : FunId) (ll : ListLayout := {}) :
    List Func :=
  [ Ops.alloc t k, Ops.copy k, Ops.get k, Ops.set t k, Ops.push t k,
    Ops.pop t k, Ops.extract t k, Ops.copySlice t k, Ops.ofList t k,
    Ops.toList t k consCellFn ll.nilWord ]

/-- The 34 extra adaptive procedures appended after the 15 base boxed procs + 12 wrappers:
10 `.packed .w8` `Ops` + 10 `.packed .w32` `Ops` + 3 `widenCopy` + 3 `promote` + 6 `copySliceMixed`
+ `extractAny` + `copySliceAny`. -/
def arrExtraProcsAdaptive (t : ArrAdaptiveFns) (ll : ListLayout := {}) : List Func :=
  packedKindProcs t.u8.ops (.packed .w8) t.boxed.consCell ll ++
  packedKindProcs t.u32.ops (.packed .w32) t.boxed.consCell ll ++
  [ widenCopy (.packed .w8) (.packed .w32),
    widenCopy (.packed .w8) .boxed,
    widenCopy (.packed .w32) .boxed,
    promote t.u32.ops.alloc t.widenU8ToU32 (.packed .w8) (.packed .w32),
    promote t.boxed.ops.alloc t.widenU8ToBoxed (.packed .w8) .boxed,
    promote t.boxed.ops.alloc t.widenU32ToBoxed (.packed .w32) .boxed,
    copySliceMixed t.u32.ops t.widenU8ToU32 (.packed .w8) (.packed .w32) (.packed .w32),
    copySliceMixed t.boxed.ops t.widenU8ToBoxed (.packed .w8) .boxed .boxed,
    copySliceMixed t.u32.ops t.widenU8ToU32 (.packed .w32) (.packed .w8) (.packed .w32),
    copySliceMixed t.boxed.ops t.widenU32ToBoxed (.packed .w32) .boxed .boxed,
    copySliceMixed t.boxed.ops t.widenU8ToBoxed .boxed (.packed .w8) .boxed,
    copySliceMixed t.boxed.ops t.widenU32ToBoxed .boxed (.packed .w32) .boxed,
    extractAnyProc t,
    copySliceAnyProc t ]

theorem arrWrapperFuncsAdaptive_length (t : ArrAdaptiveFns) (ll : ListLayout := {}) :
    (arrWrapperFuncsAdaptive t ll).length = supportedArrOps.length := rfl

theorem arrExtraProcsAdaptive_length (t : ArrAdaptiveFns) (ll : ListLayout := {}) :
    (arrExtraProcsAdaptive t ll).length = 34 := rfl

theorem arrWrapperFuncsAdaptive_getElem? (t : ArrAdaptiveFns) (ll : ListLayout := {})
    {op : Src.ArrOp} {idx : Nat} (h : arrOpIndex op = some idx) :
    (arrWrapperFuncsAdaptive t ll)[idx]? = arrOpWrapperFuncAdaptive t ll op := by
  cases op <;> simp [arrOpIndex] at h <;> subst h <;> rfl

end IxCC.Rt.Rc.Array
