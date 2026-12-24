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

/-- The 12 list `Src.ArrOp`s, which have a wrapper at every kind (`arrOpIndex`). The two
representation primitives of `Nat` (`toLimbs`, `ofLimbs`) have no table wrapper (`routeArrOp`
admits `toLimbs` at the packed limb kind). -/
def supportedArrOp : Src.ArrOp → Bool
  | .toLimbs | .ofLimbs => false
  | _ => true

/-- Whether the certified RC array route lowers `op` at static kind `k`: the twelve list
operations at every kind, and `toLimbs` at `.packed .w64`, the kind of the limb array it returns. -/
def routeArrOp : ElemKind → Src.ArrOp → Bool
  | .packed .w64, .toLimbs => true
  | _, op => supportedArrOp op

theorem routeArrOp_of_supported {op : Src.ArrOp} (h : supportedArrOp op = true) (k : ElemKind) :
    routeArrOp k op = true := by
  cases op <;> simp [supportedArrOp] at h <;> cases k <;> simp [routeArrOp, supportedArrOp]
  all_goals rename_i pw; cases pw <;> rfl

theorem supportedArrOp_of_route {k : ElemKind} {op : Src.ArrOp} (h : routeArrOp k op = true)
    (hne : op ≠ .toLimbs) : supportedArrOp op = true := by
  cases k with
  | boxed => exact h
  | packed pw => cases pw <;> cases op <;> first | exact absurd rfl hne | exact h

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
  | .toLimbs | .ofLimbs => none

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
* `n'` is `n` decoded by `ror (n - 1), 1`; if `n' == 0`, releases `v` via `decArr` and returns `1`;
* otherwise allocates a boxed array cell of capacity `n'`, stores `v` at slot `0`,
  increments `v` and stores it into slots `1 ..< n'`, sets size `= n'`, and returns the cell.
  A natural held in a leaf cell decodes to `n' ≥ 2^63`, above every capacity, so the
  allocation is refused. -/
def wrapReplicate (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_replicate"
  params := [0, 1]
  results := 1
  blocks := #[
    -- 0: decode n, branch on n == 0
    { body := #[.assign 6 (.bin .sub .w64 (v 0) (i 1)), .assign 2 (.bin .ror .w64 (v 6) (i 1))]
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
traps on empty array or out-of-bounds index; otherwise returns borrowed element `a[n]` of the
natural `n` that `idx` denotes. `idx` is decoded by `ror (w - 1), 1`: a natural held in a leaf cell
decodes to a word `≥ 2^63`, which the bounds test of `Ops.get` sends to the trap. -/
def wrapGet (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_get"
  params := [0, 1]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .trap, cold := true },
    { body := #[
        .assign 4 (.bin .sub .w64 (v 1) (i 1)),
        .assign 2 (.bin .ror .w64 (v 4) (i 1)),
        .call [3] t.get [v 0, v 2]]
      term := .ret [v 3] }]

/-- `arrSet(a, idx, val) -> a'`:
traps on empty array or out-of-bounds index; otherwise delegates to `Ops.set .boxed`,
releases the overwritten element via `decArr`, and returns `a'`. `idx` is decoded as in
`wrapGet`. -/
def wrapSet (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_set"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .trap, cold := true },
    { body := #[
        .assign 6 (.bin .sub .w64 (v 1) (i 1)),
        .assign 3 (.bin .ror .w64 (v 6) (i 1)),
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
returns `1` when `a` is empty or the slice is empty; otherwise delegates to `Ops.extract .boxed`.
`start` and `stop` are decoded by `ror (w - 1), 1`: a natural held in a leaf cell decodes to a word
`≥ 2^63`, which the clamp and the comparison treat as any bound past the end. -/
def wrapExtract (t : ArrWrapperFns) : Func where
  name := "rt_rc_arr_extract"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [i 1] },
    { body := #[
        .call [3] t.size [v 0],
        .assign 8 (.bin .sub .w64 (v 1) (i 1)),
        .assign 4 (.bin .ror .w64 (v 8) (i 1)),
        .assign 9 (.bin .sub .w64 (v 2) (i 1)),
        .assign 5 (.bin .ror .w64 (v 9) (i 1)),
        .assign 6 (.select .ult .w64 (v 5) (v 3) (v 5) (v 3))]
      term := .br .ult .w64 (v 4) (v 6) (to 3) (to 4) },
    { body := #[.call [7] t.extract [v 0, v 4, v 5]]
      term := .ret [v 7] },
    { term := .ret [i 1] }]

/-- `arrCopySlice(src, sOff, dst, dOff, len) -> copySliceList src sOff dst dOff len`:
reads `src`, consumes `dst`. Handles empty `dst` / empty `src` cleanly and delegates the
both-non-empty case to `Ops.copySlice .boxed`. The natural operands are decoded by `ror (w - 1), 1`
(a natural held in a leaf cell decodes to a word `≥ 2^63`). With `dst` empty the result is
`extractList src sOff (sOff + len)`; `sOff` and `len` are first clamped to `|src|`, which gives the
same slice and keeps `sOff + len` below `2^64`. -/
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
        .assign 17 (.bin .sub .w64 (v 1) (i 1)),
        .assign 18 (.bin .ror .w64 (v 17) (i 1)),
        .assign 19 (.bin .sub .w64 (v 4) (i 1)),
        .assign 20 (.bin .ror .w64 (v 19) (i 1)),
        .assign 6 (.select .ult .w64 (v 18) (v 5) (v 18) (v 5)),
        .assign 7 (.select .ult .w64 (v 20) (v 5) (v 20) (v 5)),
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
        .assign 21 (.bin .sub .w64 (v 1) (i 1)),
        .assign 13 (.bin .ror .w64 (v 21) (i 1)),
        .assign 22 (.bin .sub .w64 (v 3) (i 1)),
        .assign 14 (.bin .ror .w64 (v 22) (i 1)),
        .assign 23 (.bin .sub .w64 (v 4) (i 1)),
        .assign 15 (.bin .ror .w64 (v 23) (i 1)),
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
  | .toLimbs | .ofLimbs => none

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

/-! ## Static Packed Raw-ABI Certified RC Array Wrappers (`.w8` / `.w16` / `.w32` / `.w64`)

Static `ElemKind`-specialized wrappers driven by verified `Fir.Shape` + `Cfg.Rc.Raw.ArrLayout`:
* Indices and counts are passed directly as raw 64-bit unsigned words (zero `shr 1` untagging);
* Packed elements are passed and returned directly as raw `w`-bit unsigned words (zero tagging,
  zero `fitMask` check, zero dynamic tag dispatch, zero widening/promotion fallback);
* `empty` (`1`) and `size` (tagged `(sz <<< 1) ||| 1`) remain shared across all 5 kinds;
* `.boxed` keeps `arrBaseProcs` (`+0..14`) and `arrWrapperFuncs` (`+15..26`) at exact original indices. -/

/-- Function indices for one packed element kind's underlying 10 `Ops` procedures. -/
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

/-- Lift a `PackedKindFns` table into an `ArrWrapperFns` view using shared `size` and `consCell`. -/
def PackedKindFns.toWrapperFns (t : PackedKindFns) (sizeFn consCellFn : FunId) : ArrWrapperFns where
  ops := t.ops
  size := sizeFn
  get := t.get
  set := t.set
  push := t.push
  pop := t.pop
  extract := t.extract
  copySlice := t.copySlice
  ofList := t.ofList
  consCell := consCellFn
  toList := t.toList

/-- Complete function-index table for the static-kind certified RC array runtime (`.boxed` +
all 4 packed widths `.w8`, `.w32`, `.w64`, `.w16`). Preserves `boxed` at `+0..14` and `.w8`/`.w32`
at `+27..46` for exact clobber compatibility. -/
structure ArrStaticFns where
  boxed : ArrWrapperFns
  u8 : PackedKindFns
  u32 : PackedKindFns
  u64 : PackedKindFns
  u16 : PackedKindFns
  deriving DecidableEq, Repr, Inhabited

/-- Project a packed width's `PackedKindFns` from `ArrStaticFns`. -/
def ArrStaticFns.packed (t : ArrStaticFns) : X86.Width → PackedKindFns
  | .w8 => t.u8
  | .w16 => t.u16
  | .w32 => t.u32
  | .w64 => t.u64

/-- Project any `ElemKind`'s `ArrWrapperFns` view from `ArrStaticFns`. -/
def ArrStaticFns.forKind (t : ArrStaticFns) : ElemKind → ArrWrapperFns
  | .boxed => t.boxed
  | .packed pw => (t.packed pw).toWrapperFns t.boxed.size t.boxed.consCell

/-- Index of a kind-specific `Src.ArrOp` in the 10-entry packed wrapper block (`empty` and `size`
are shared and return `none`). -/
def packedOpIndex : Src.ArrOp → Option Nat
  | .empty => none
  | .replicate => some 0
  | .size => none
  | .get => some 1
  | .set => some 2
  | .push => some 3
  | .pop => some 4
  | .append => some 5
  | .extract => some 6
  | .copySlice => some 7
  | .ofList => some 8
  | .toList => some 9
  | .toLimbs | .ofLimbs => none

/-- Ordered list of the 10 kind-specific `Src.ArrOp`s. -/
def packedArrOps : List Src.ArrOp :=
  [.replicate, .get, .set, .push, .pop, .append, .extract, .copySlice, .ofList, .toList]

/-- Static packed `arrReplicate(n : raw64, v : rawW) -> a`:
zero `shr 1` on `n`, zero RC calls on `v`. -/
def wrapReplicateRawK (t : ArrWrapperFns) (k : ElemKind) : Func where
  name := s!"rt_rc_arr_replicate_raw{wrapKindSuffix k}"
  params := [0, 1]
  results := 1
  blocks := #[
    -- 0: branch on raw n == 0
    { term := .br .eq .w64 (v 0) (i 0) (to 1) (to 2) },
    -- 1: n == 0 -> return empty immediate 1
    { term := .ret [i 1] },
    -- 2: n > 0 -> alloc packed cell of capacity n, loop j = 0 ..< n
    { body := #[.call [2] t.ops.alloc [v 0]]
      term := .jump (to 3 [i 0]) },
    -- 3: loop header j = v3 < n
    { params := [3]
      term := .br .ult .w64 (v 3) (v 0) (to 4) (to 5) },
    -- 4: store raw w-bit v at [j], j := j + 1
    { body := #[
        .store k.width (Ops.elemAt k 2 3) (v 1),
        .assign 4 (.bin .add .w64 (v 3) (i 1))]
      term := .jump (to 3 [v 4]) },
    -- 5: set size = n, return cell
    { body := #[.store .w64 (cellAddr 2 8) (v 0)]
      term := .ret [v 2] }]

/-- Static packed `arrGet(a, idx : raw64) -> elem : rawW`:
traps on empty array or out-of-bounds index; zero `shr 1`, zero retag. -/
def wrapGetRawK (t : ArrWrapperFns) (k : ElemKind) : Func where
  name := s!"rt_rc_arr_get_raw{wrapKindSuffix k}"
  params := [0, 1]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .trap, cold := true },
    { body := #[.call [2] t.get [v 0, v 1]]
      term := .ret [v 2] }]

/-- Static packed `arrSet(a, idx : raw64, val : rawW) -> a'`:
traps on empty array or out-of-bounds index; calls 1-result `Ops.set k` with zero `shr 1` and zero `dec`. -/
def wrapSetRawK (t : ArrWrapperFns) (k : ElemKind) : Func where
  name := s!"rt_rc_arr_set_raw{wrapKindSuffix k}"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .trap, cold := true },
    { body := #[.call [3] t.set [v 0, v 1, v 2]]
      term := .ret [v 3] }]

/-- Static packed `arrPush(a, val : rawW) -> a'`:
identical to `wrapPushK` for packed `k` (element is already raw `w`-bit). -/
def wrapPushRawK (t : ArrWrapperFns) (k : ElemKind) : Func :=
  wrapPushK t k

/-- Static packed `arrExtract(a, start : raw64, stop : raw64) -> c`:
returns `1` when `a` is empty or `start ≥ min stop |a|`; otherwise delegates to `Ops.extract k`. -/
def wrapExtractRawK (t : ArrWrapperFns) (k : ElemKind) : Func where
  name := s!"rt_rc_arr_extract_raw{wrapKindSuffix k}"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    { term := .ret [i 1] },
    { body := #[
        .call [3] t.size [v 0],
        .assign 4 (.select .ult .w64 (v 2) (v 3) (v 2) (v 3))]
      term := .br .ult .w64 (v 1) (v 4) (to 3) (to 4) },
    { body := #[.call [5] t.extract [v 0, v 1, v 2]]
      term := .ret [v 5] },
    { term := .ret [i 1] }]

/-- Static packed `arrCopySlice(src, sOff : raw64, dst, dOff : raw64, len : raw64) -> c`:
overflow-free raw-index wrapper delegating to `Ops.copySlice k` / `Ops.extract k`. -/
def wrapCopySliceRawK (t : ArrWrapperFns) (k : ElemKind) : Func where
  name := s!"rt_rc_arr_copy_slice_raw{wrapKindSuffix k}"
  params := [0, 1, 2, 3, 4]
  results := 1
  blocks := #[
    -- 0: dst empty?
    { term := .br .tnz .w64 (v 2) (i 1) (to 1) (to 5) },
    -- 1: dst empty; src empty?
    { term := .br .tnz .w64 (v 0) (i 1) (to 2) (to 3) },
    -- 2: both empty
    { term := .ret [i 1] },
    -- 3: dst empty, src non-empty -> n = min len (|src| - sOff), stop = sOff + n (never overflows)
    { body := #[
        .call [5] t.size [v 0],
        .assign 6 (.bin .sub .w64 (v 5) (v 1)),
        .assign 7 (.select .ult .w64 (v 1) (v 5) (v 6) (i 0)),
        .assign 8 (.select .ult .w64 (v 4) (v 7) (v 4) (v 7)),
        .assign 9 (.bin .add .w64 (v 1) (v 8))]
      term := .br .ult .w64 (i 0) (v 8) (to 4) (to 8) },
    -- 4: non-empty extract from src
    { body := #[.call [10] t.extract [v 0, v 1, v 9]]
      term := .ret [v 10] },
    -- 5: dst non-empty; src empty?
    { term := .br .tnz .w64 (v 0) (i 1) (to 6) (to 7) },
    -- 6: src empty, dst non-empty -> fresh copy of dst, release dst
    { body := #[
        .call [11] t.size [v 2],
        .call [12] t.extract [v 2, i 0, v 11],
        .call [] t.ops.dec [v 2]]
      term := .ret [v 12] },
    -- 7: both non-empty -> Ops.copySlice k
    { body := #[.call [13] t.copySlice [v 0, v 1, v 2, v 3, v 4]]
      term := .ret [v 13] },
    -- 8: empty extract from src into empty dst
    { term := .ret [i 1] }]

/-- `natToLimbs(n) -> a`, with `t` the `.packed .w64` table: the limbs of a natural as a fresh
`.packed .w64` array. The argument is a tagged immediate `2m + 1` or the address of the
natural's leaf cell (`NatCells.NatLeafCell`, an even word), which is read, not released:
* `m = 0` has no limb: the empty array immediate `1`;
* `0 < m < 2^63` is one limb: a fresh cell holding `m`;
* a leaf cell's limbs are copied by `extract` into a fresh array cell. A leaf cell and an array
  cell share their physical layout but not their `Own` body, so the result is never the leaf
  cell itself. -/
def wrapToLimbs (t : ArrWrapperFns) : Func where
  name := "rt_rc_nat_to_limbs"
  params := [0]
  results := 1
  blocks := #[
    -- 0: an immediate, or a leaf cell
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 3) },
    -- 1: the immediate's natural
    { body := #[.assign 1 (.bin .shr .w64 (v 0) (i 1))]
      term := .br .eq .w64 (v 1) (i 0) (to 4) (to 2) },
    -- 2: one limb
    { body := #[
        .call [2] t.ops.alloc [i 1],
        .store .w64 (cellAddr 2 24) (v 1),
        .store .w64 (cellAddr 2 8) (i 1)]
      term := .ret [v 2] },
    -- 3: a copy of the leaf cell's limbs
    { body := #[
        .assign 3 (.load .w64 .zero (cellAddr 0 8)),
        .call [4] t.extract [v 0, i 0, v 3]]
      term := .ret [v 4] },
    -- 4: zero has no limb
    { term := .ret [i 1] }]

/-- `natOfLimbs(a) -> n`, with `t` the `.packed .w64` table: the natural whose 64-bit limbs,
least significant first, are the elements of `a` (the empty array immediate `1`, or a
`.packed .w64` array cell, read, not released). High zero limbs are skipped by a backward scan
to the count `L` of significant limbs; then
* `L = 0` is `0`, the immediate `1`;
* one limb below `2^63` is the immediate `2 · limb + 1`;
* otherwise the natural is at least `2^63` and its leaf cell is a fresh copy of the first `L`
  limbs (`extract`), which are canonical. -/
def wrapOfLimbs (t : ArrWrapperFns) : Func where
  name := "rt_rc_nat_of_limbs"
  params := [0]
  results := 1
  blocks := #[
    -- 0: the empty array, or a cell
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 2) },
    -- 1: no limb
    { term := .ret [i 1] },
    -- 2: the size
    { body := #[.assign 1 (.load .w64 .zero (cellAddr 0 8))]
      term := .jump (to 3 [v 1]) },
    -- 3: the scan, at `L` limbs
    { params := [2]
      term := .br .eq .w64 (v 2) (i 0) (to 9) (to 4) },
    -- 4: the limb below `L`; a zero one is skipped
    { body := #[
        .assign 3 (.bin .sub .w64 (v 2) (i 1)),
        .assign 4 (.load .w64 .zero (Ops.elemAt (.packed .w64) 0 3))]
      term := .br .eq .w64 (v 4) (i 0) (to 3 [v 3]) (to 5) },
    -- 5: one significant limb?
    { term := .br .eq .w64 (v 2) (i 1) (to 6) (to 8) },
    -- 6: below `2^63`?
    { term := .br .ult .w64 (v 4) (i 9223372036854775808) (to 7) (to 8) },
    -- 7: the immediate
    { body := #[
        .assign 5 (.bin .shl .w64 (v 4) (i 1)),
        .assign 6 (.bin .or .w64 (v 5) (i 1))]
      term := .ret [v 6] },
    -- 8: the leaf cell of the first `L` limbs
    { body := #[.call [7] t.extract [v 0, i 0, v 2]]
      term := .ret [v 7] },
    -- 9: every limb is zero
    { term := .ret [i 1] }]

/-- The 10 per-kind `Ops` procedures for one packed element kind `k` (reusing shared `classFor`,
`classWords`, `size`, `allocCell`). -/
def packedKindProcs (t : Ops.Fns) (k : ElemKind) (consCellFn : FunId) (ll : ListLayout := {}) :
    List Func :=
  [ Ops.alloc t k, Ops.copy k, Ops.get k, Ops.set t k, Ops.push t k,
    Ops.pop t k, Ops.extract t k, Ops.copySlice t k, Ops.ofList t k,
    Ops.toList t k consCellFn ll.nilWord ]

theorem packedKindProcs_length (t : Ops.Fns) (k : ElemKind) (consCellFn : FunId)
    (ll : ListLayout := {}) : (packedKindProcs t k consCellFn ll).length = 10 := rfl

/-- The static packed raw-ABI wrapper `Func` for a kind-specific `Src.ArrOp`. -/
def packedOpWrapperFunc (t : ArrWrapperFns) (k : ElemKind) (ll : ListLayout := {}) :
    Src.ArrOp → Option Func
  | .empty | .size => none
  | .replicate => some (wrapReplicateRawK t k)
  | .get => some (wrapGetRawK t k)
  | .set => some (wrapSetRawK t k)
  | .push => some (wrapPushRawK t k)
  | .pop => some (wrapPopK t k)
  | .append => some (wrapAppend t)
  | .extract => some (wrapExtractRawK t k)
  | .copySlice => some (wrapCopySliceRawK t k)
  | .ofList => some (wrapOfList t)
  | .toList => some (wrapToList t ll)
  | .toLimbs | .ofLimbs => none

/-- The 10 static packed raw-ABI wrapper functions for element kind `k` in `packedArrOps` order. -/
def packedWrapperFuncs (t : ArrWrapperFns) (k : ElemKind) (ll : ListLayout := {}) : List Func :=
  [ wrapReplicateRawK t k, wrapGetRawK t k, wrapSetRawK t k, wrapPushRawK t k,
    wrapPopK t k, wrapAppend t, wrapExtractRawK t k, wrapCopySliceRawK t k,
    wrapOfList t, wrapToList t ll ]

theorem packedWrapperFuncs_length (t : ArrWrapperFns) (k : ElemKind) (ll : ListLayout := {}) :
    (packedWrapperFuncs t k ll).length = 10 := rfl

theorem packedWrapperFuncs_getElem? (t : ArrWrapperFns) (k : ElemKind) (ll : ListLayout := {})
    {op : Src.ArrOp} {idx : Nat} (h : packedOpIndex op = some idx) :
    (packedWrapperFuncs t k ll)[idx]? = packedOpWrapperFunc t k ll op := by
  cases op <;> simp [packedOpIndex] at h <;> subst h <;> rfl

/-- All 80 static packed procedures appended after the 15 base boxed procs + 12 boxed wrappers:
4 × 10 packed `Ops` (`.w8`, `.w32`, `.w64`, `.w16`) + 4 × 10 static packed raw-ABI wrappers. -/
def arrPackedProcs (t : ArrStaticFns) (ll : ListLayout := {}) : List Func :=
  packedKindProcs t.u8.ops (.packed .w8) t.boxed.consCell ll ++
  packedKindProcs t.u32.ops (.packed .w32) t.boxed.consCell ll ++
  packedKindProcs t.u64.ops (.packed .w64) t.boxed.consCell ll ++
  packedKindProcs t.u16.ops (.packed .w16) t.boxed.consCell ll ++
  packedWrapperFuncs (t.forKind (.packed .w8)) (.packed .w8) ll ++
  packedWrapperFuncs (t.forKind (.packed .w32)) (.packed .w32) ll ++
  packedWrapperFuncs (t.forKind (.packed .w64)) (.packed .w64) ll ++
  packedWrapperFuncs (t.forKind (.packed .w16)) (.packed .w16) ll

theorem arrPackedProcs_length (t : ArrStaticFns) (ll : ListLayout := {}) :
    (arrPackedProcs t ll).length = 80 := rfl

end IxCC.Rt.Rc.Array
