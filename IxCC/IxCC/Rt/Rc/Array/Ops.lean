import IxCC.Rt.Rc.Array.Kind
import IxCC.Rt.Rc.Array.Procs

/-! # The array procedures of the certified route

One text per operation, for every element kind (`ElemKind`), placed at any function index: every
callee is named by a table (`Fns`), never by a fixed index, so a program can hold the procedures
anywhere and the specifications (`Proof/Ops*.lean`) hold in every program that does.

Values cross the interface as machine words: an array is the address of its cell, an index, a
size or a capacity a raw word, an element a word of the kind's width (a boxed element a tagged
word). The procedures are:

| procedure | arguments | results | paths |
| --- | --- | --- | --- |
| `alloc k` | capacity | the cell | free list, bump, refused |
| `copy k` | source, offset, destination, offset, count | — | the loop |
| `incs` | array, from, to | — | the loop (boxed only) |
| `size` | array | size | |
| `get k` | array, index | element | in range, trap |
| `set k` | array, index, element | array (and the element to drop, boxed) | unique, copied, trap |
| `setIfInBounds k` | array, index, element | as `set`, or the array (and the element) | in range: `set`; out of range |
| `swap k` | array, index, index | array | unique, copied |
| `push k` | array, element | array | unique with room, unique grown, copied |
| `pop k` | array | array (and the element to drop, boxed) | empty, unique, copied |
| `extract k` | array, start, stop | fresh array | the copy |
| `copySlice k` | source, offset, destination, offset, length | fresh array | the three copies |
| `ofList k` | list | fresh array | the two passes |
| `toList k` | array | fresh list | the loop (cells from `allocCell`) |
| `allocCell cls hdr` | — | a fresh cell with header `hdr` | free list, bump, refused |

* **Uniqueness** is the one-word test of `Gen.isUnique`: the count word `0`. A static cell's count
  is negative, so it is never written: it takes the copying path.
* **The copying path** (a shared or static array) increments the elements it keeps (boxed only,
  `incs`, by the one increment `Procs.inc`), allocates a cell of the kind, copies the elements
  (`copy`), and releases the old array by the one release (`Gen.decArr`), which on a shared or
  static cell only lowers the count or does nothing.
* **Growth** of a unique array moves its elements to a cell of at least twice the capacity, with
  no increment or release (the references move), and recycles the old cell at once.
* **The element to drop.** A boxed `set` or `pop` on a unique array removes a reference the array
  held; the procedure returns it as its second result and the caller releases it with the one
  release. (On the copying path the second result is the element as copied, which the copy's
  increment paid for.) So no array procedure releases an arbitrary value, and every path's
  specification closes over the array invariant.
* **Out of range** `get` and `set` trap (design D2). `pop` of an empty array returns it. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array.Ops

open Lir
open IxCC.Rt (bumpOff limitOff)
open IxCC.Rt.Rc.Procs (v i to cellAddr ctx)

/-- Where the procedures an array operation calls are. -/
structure Fns where
  /-- `Rt.Rc.Procs.inc` -/
  inc : FunId
  /-- `Rt.Rc.Gen.decArr` -/
  dec : FunId
  /-- `arrClassFor` -/
  classFor : FunId
  /-- `arrClassWords` -/
  classWords : FunId
  /-- `alloc k`, for the operation's kind -/
  alloc : FunId
  /-- `copy k`, for the operation's kind -/
  copy : FunId
  /-- `incs` -/
  incs : FunId
  deriving DecidableEq, Repr, Inhabited

/-- A short name of the kind, for symbol names. -/
def kindName : ElemKind → String
  | .boxed => "boxed"
  | .packed .w8 => "u8"
  | .packed .w16 => "u16"
  | .packed .w32 => "u32"
  | .packed .w64 => "u64"

/-- Element `idx` of the cell in `base`: `[base + idx · bytes + 24]`. -/
def elemAt (k : ElemKind) (base idx : VReg) : Addr :=
  { base := some (.v base), index := some (idx, k.scale), disp := 24 }

/-- The free-list head of the class in register `cls`: `[ctx + cls · 8]`. -/
def headAt (cls : VReg) : Addr := { base := some .ctx, index := some (cls, .eight) }

/-! ## Allocation and the two loops -/

/-- An empty cell of kind `k` with capacity at least `n`: the class of `3 + ⌈n · bytes / 8⌉`
words, from its free list or the bump pointer, with one reference, size `0` and the class's
capacity. A capacity above `k.maxCap`, or an exhausted arena, is a heap failure. -/
def alloc (t : Fns) (k : ElemKind) : Func where
  name := s!"rt_arr_alloc_{kindName k}"
  params := [0]
  results := 1
  blocks := #[
    -- 0: a capacity no class holds is refused
    { term := .br .ugt .w64 (v 0) (i k.maxCap) (to 7) (to 1) },
    -- 1: the words, the class, the class's words, the class's free list
    { body := #[.assign 1 (.bin .shl .w64 (v 0) (i k.shift)),
        .assign 2 (.bin .add .w64 (v 1) (i 7)),
        .assign 3 (.bin .shr .w64 (v 2) (i 3)),
        .assign 4 (.bin .add .w64 (v 3) (i 3)),
        .call [5] t.classFor [v 4],
        .call [6] t.classWords [v 5],
        .assign 7 (.load .w64 .zero (headAt 5))]
      term := .br .eq .w64 (v 7) (i 0) (to 3) (to 2) },
    -- 2: pop the free list
    { body := #[.assign 8 (.load .w64 .zero (cellAddr 7)),
        .store .w64 (headAt 5) (v 8)]
      term := .jump (to 6 [v 7]) },
    -- 3: the bump pointer and the class's bytes
    { body := #[.assign 9 (.load .w64 .zero (ctx bumpOff)),
        .assign 10 (.load .w64 .zero (ctx limitOff)),
        .assign 11 (.bin .shl .w64 (v 6) (i 3))]
      term := .brOvf .addC 12 (v 9) (v 11) (to 4) (to 7) },
    -- 4: below the limit
    { term := .br .ule .w64 (v 12) (v 10) (to 5) (to 7) },
    -- 5: commit the bump pointer
    { body := #[.store .w64 (ctx bumpOff) (v 12)]
      term := .jump (to 6 [v 9]) },
    -- 6: header (one reference), size 0, the class's capacity
    { params := [13]
      body := #[.assign 14 (.bin .shl .w64 (v 5) (i 8)),
        .assign 15 (.bin .or .w64 (.imm k.template) (v 14)),
        .assign 16 (.bin .sub .w64 (v 6) (i 3)),
        .assign 17 (.bin .shl .w64 (v 16) (i (3 - k.shift))),
        .store .w64 (cellAddr 13) (v 15),
        .store .w64 (cellAddr 13 8) (i 0),
        .store .w64 (cellAddr 13 16) (v 17)]
      term := .ret [v 13] },
    -- 7: refused, or the arena is exhausted
    { term := .fail .heap, cold := true }]

/-- Block array of the 8×-unrolled pointer-striding copy for `.packed .w64`. -/
def copyU64Blocks : Array Block := #[
    -- 0: sp = src + srcOff * 8 + 24, dp = dst + dstOff * 8 + 24
    { body := #[
        .assign 5 (.bin .shl .w64 (v 1) (i 3)),
        .assign 6 (.bin .add .w64 (v 0) (v 5)),
        .assign 7 (.bin .add .w64 (v 6) (i 24)),
        .assign 8 (.bin .shl .w64 (v 3) (i 3)),
        .assign 9 (.bin .add .w64 (v 2) (v 8)),
        .assign 10 (.bin .add .w64 (v 9) (i 24))]
      term := .jump (to 1 [v 7, v 10, v 4]) },
    -- 1: sp = v11, dp = v12, rem = v13; fewer than 8 words left?
    { params := [11, 12, 13]
      term := .br .ult .w64 (v 13) (i 8) (to 3 [v 11, v 12, v 13]) (to 2) },
    -- 2: 8 words (64 bytes) per iteration
    { body := #[
        .assign 14 (.load .w64 .zero (cellAddr 11 0)),
        .store .w64 (cellAddr 12 0) (v 14),
        .assign 15 (.load .w64 .zero (cellAddr 11 8)),
        .store .w64 (cellAddr 12 8) (v 15),
        .assign 16 (.load .w64 .zero (cellAddr 11 16)),
        .store .w64 (cellAddr 12 16) (v 16),
        .assign 17 (.load .w64 .zero (cellAddr 11 24)),
        .store .w64 (cellAddr 12 24) (v 17),
        .assign 18 (.load .w64 .zero (cellAddr 11 32)),
        .store .w64 (cellAddr 12 32) (v 18),
        .assign 19 (.load .w64 .zero (cellAddr 11 40)),
        .store .w64 (cellAddr 12 40) (v 19),
        .assign 20 (.load .w64 .zero (cellAddr 11 48)),
        .store .w64 (cellAddr 12 48) (v 20),
        .assign 21 (.load .w64 .zero (cellAddr 11 56)),
        .store .w64 (cellAddr 12 56) (v 21),
        .assign 22 (.bin .add .w64 (v 11) (i 64)),
        .assign 23 (.bin .add .w64 (v 12) (i 64)),
        .assign 24 (.bin .sub .w64 (v 13) (i 8))]
      term := .jump (to 1 [v 22, v 23, v 24]) },
    -- 3: tail loop (0..7 words): sp = v25, dp = v26, rem = v27
    { params := [25, 26, 27]
      term := .br .eq .w64 (v 27) (i 0) (to 5) (to 4) },
    -- 4: 1 word
    { body := #[
        .assign 28 (.load .w64 .zero (cellAddr 25 0)),
        .store .w64 (cellAddr 26 0) (v 28),
        .assign 29 (.bin .add .w64 (v 25) (i 8)),
        .assign 30 (.bin .add .w64 (v 26) (i 8)),
        .assign 31 (.bin .sub .w64 (v 27) (i 1))]
      term := .jump (to 3 [v 29, v 30, v 31]) },
    -- 5: done
    { term := .ret [] }]

/-- Fast 8×-unrolled pointer-striding copy for 64-bit packed arrays (`ElemKind.packed .w64`):
computes `sp = src + srcOff * 8 + 24` and `dp = dst + dstOff * 8 + 24` once, then copies 8 words
(64 bytes, one cache line) per iteration via `[sp + disp8]` → `[dp + disp8]` with 4 live registers
and zero SIB addressing, followed by a 1-word tail loop for the remaining `n % 8` words. -/
def copyU64 : Func where
  name := "rt_arr_copy_u64"
  params := [0, 1, 2, 3, 4]
  results := 0
  blocks := copyU64Blocks

/-- Block array of the word-wise element copy for non-`w64` element kinds. -/
def copyGeneralBlocks (k : ElemKind) : Array Block := #[
    { term := .jump (to 1 [i 0]) },
    -- 1: j = v5; fewer than `k.perWord` elements left?
    { params := [5]
      body := #[.assign 10 (.bin .sub .w64 (v 4) (v 5))]
      term := .br .ult .w64 (v 10) (i k.perWord) (to 3 [v 5]) (to 2) },
    -- 2: one word: dst[dstOff + j ..] := src[srcOff + j ..]
    { body := #[.assign 6 (.bin .add .w64 (v 1) (v 5)),
        .assign 7 (.load .w64 .zero (elemAt k 0 6)),
        .assign 8 (.bin .add .w64 (v 3) (v 5)),
        .store .w64 (elemAt k 2 8) (v 7),
        .assign 9 (.bin .add .w64 (v 5) (i k.perWord))]
      term := .jump (to 1 [v 9]) },
    -- 3: the tail, j = v11
    { params := [11]
      term := .br .ult .w64 (v 11) (v 4) (to 4) (to 5) },
    -- 4: dst[dstOff + j] := src[srcOff + j]
    { body := #[.assign 12 (.bin .add .w64 (v 1) (v 11)),
        .assign 13 (.load k.width .zero (elemAt k 0 12)),
        .assign 14 (.bin .add .w64 (v 3) (v 11)),
        .store k.width (elemAt k 2 14) (v 13),
        .assign 15 (.bin .add .w64 (v 11) (i 1))]
      term := .jump (to 3 [v 15]) },
    { term := .ret [] }]

/-- Word-wise element copy for non-`w64` element kinds (`k.perWord` elements per 64-bit word, then
one element per step). -/
def copyGeneral (k : ElemKind) : Func where
  name := s!"rt_arr_copy_{kindName k}"
  params := [0, 1, 2, 3, 4]
  results := 0
  blocks := copyGeneralBlocks k

/-- Copy `n` elements of kind `k` from `src` at `srcOff` to `dst` at `dstOff`, first to last:
for `.packed .w64`, uses the 8×-unrolled pointer-striding `copyU64` (64 bytes per step, then 1 word
per step); for other kinds, `k.perWord` elements (one 64-bit word) per step while a whole word
remains, then one element per step. The memory model has no alignment rule, so the word moves need
no alignment test. -/
def copy (k : ElemKind) : Func where
  name := s!"rt_arr_copy_{kindName k}"
  params := [0, 1, 2, 3, 4]
  results := 0
  blocks := match k with
    | .boxed => copyGeneralBlocks .boxed
    | .packed w => match w with
      | .w8 => copyGeneralBlocks (.packed .w8)
      | .w16 => copyGeneralBlocks (.packed .w16)
      | .w32 => copyGeneralBlocks (.packed .w32)
      | .w64 => copyU64Blocks

/-- Increment the elements `from ..< to` of a boxed array, by the one increment. -/
def incs (t : Fns) : Func where
  name := "rt_arr_incs"
  params := [0, 1, 2]
  results := 0
  blocks := #[
    { term := .jump (to 1 [v 1]) },
    -- 1: j = v3
    { params := [3]
      term := .br .ult .w64 (v 3) (v 2) (to 2) (to 3) },
    { body := #[.assign 4 (.load .w64 .zero (elemAt .boxed 0 3)),
        .call [] t.inc [v 4],
        .assign 5 (.bin .add .w64 (v 3) (i 1))]
      term := .jump (to 1 [v 5]) },
    { term := .ret [] }]

/-! ## Reads -/

/-- The size of an array (live or static, of any kind). -/
def size : Func where
  name := "rt_arr_size"
  params := [0]
  results := 1
  blocks := #[{ body := #[.assign 1 (.load .w64 .zero (cellAddr 0 8))], term := .ret [v 1] }]

/-- Element `i`; out of range traps. A boxed element is returned borrowed. -/
def get (k : ElemKind) : Func where
  name := s!"rt_arr_get_{kindName k}"
  params := [0, 1]
  results := 1
  blocks := #[
    { body := #[.assign 2 (.load .w64 .zero (cellAddr 0 8))]
      term := .br .ult .w64 (v 1) (v 2) (to 1) (to 2) },
    { body := #[.assign 3 (.load k.width .zero (elemAt k 0 1))]
      term := .ret [v 3] },
    { term := .trap, cold := true }]

/-! ## Updates -/

/-- The results of a `set` or `pop`: the array, and for a boxed kind the element to drop. -/
def results (k : ElemKind) (arr drop : Arg) : List Arg := if k.isBoxed then [arr, drop] else [arr]

/-- The increments of the copying path, for a boxed kind: elements `from ..< to` of `arr`. -/
def keepStmts (t : Fns) (k : ElemKind) (arr lo hi : Arg) : Array Stmt :=
  if k.isBoxed then #[.call [] t.incs [arr, lo, hi]] else #[]

/-- Element `i` replaced by `x`; out of range traps. Consumes the array and `x`. -/
def set (t : Fns) (k : ElemKind) : Func where
  name := s!"rt_arr_set_{kindName k}"
  params := [0, 1, 2]
  results := if k.isBoxed then 2 else 1
  blocks := #[
    -- 0: the size; out of range traps
    { body := #[.assign 3 (.load .w64 .zero (cellAddr 0 8))]
      term := .br .ult .w64 (v 1) (v 3) (to 1) (to 5) },
    -- 1: unique (count word 0)?
    { body := #[.assign 4 (.load .w32 .zero (cellAddr 0 4))]
      term := .br .eq .w32 (v 4) (i 0) (to 2) (to 3) },
    -- 2: in place: the old element is returned to drop
    { body := #[.assign 5 (.load k.width .zero (elemAt k 0 1)),
        .store k.width (elemAt k 0 1) (v 2)]
      term := .ret (results k (v 0) (v 5)) },
    -- 3: shared or static: keep the elements
    { body := keepStmts t k (v 0) (i 0) (v 3)
      term := .jump (to 4) },
    -- 4: a fresh cell, the copy, the new element; the old array released
    { body := #[.call [6] t.alloc [v 3],
        .call [] t.copy [v 0, i 0, v 6, i 0, v 3],
        .store .w64 (cellAddr 6 8) (v 3),
        .assign 7 (.load k.width .zero (elemAt k 6 1)),
        .store k.width (elemAt k 6 1) (v 2),
        .call [] t.dec [v 0]]
      term := .ret (results k (v 6) (v 7)) },
    -- 5: out of range
    { term := .trap, cold := true }]

/-- `set` when `i` is in range (a call of `set k` at `setFn`); otherwise the array as it is, and
for a boxed kind `x` returned as the element to drop. Consumes the array and `x`. -/
def setIfInBounds (k : ElemKind) (setFn : FunId) : Func where
  name := s!"rt_arr_set_if_in_bounds_{kindName k}"
  params := [0, 1, 2]
  results := if k.isBoxed then 2 else 1
  blocks := #[
    { body := #[.assign 3 (.load .w64 .zero (cellAddr 0 8))]
      term := .br .ult .w64 (v 1) (v 3) (to 1) (to 2) },
    -- 1: in range
    { body := if k.isBoxed then #[.call [4, 5] setFn [v 0, v 1, v 2]]
        else #[.call [4] setFn [v 0, v 1, v 2]]
      term := .ret (results k (v 4) (v 5)) },
    -- 2: out of range
    { term := .ret (results k (v 0) (v 2)) }]

/-- The capacity a unique full array grows to: twice its size, at least one more, at most the
largest. -/
def growCap (k : ElemKind) (size : Nat) : Nat :=
  if k.maxCap < 2 * size then size + 1 else max (2 * size) (size + 1)

/-- `x` appended. Consumes the array and `x`. -/
def push (t : Fns) (k : ElemKind) : Func where
  name := s!"rt_arr_push_{kindName k}"
  params := [0, 1]
  results := 1
  blocks := #[
    -- 0: size, capacity, count word; unique?
    { body := #[.assign 2 (.load .w64 .zero (cellAddr 0 8)),
        .assign 3 (.load .w64 .zero (cellAddr 0 16)),
        .assign 4 (.load .w32 .zero (cellAddr 0 4))]
      term := .br .eq .w32 (v 4) (i 0) (to 1) (to 4) },
    -- 1: room?
    { term := .br .ult .w64 (v 2) (v 3) (to 2) (to 3) },
    -- 2: in place
    { body := #[.store k.width (elemAt k 0 2) (v 1),
        .assign 5 (.bin .add .w64 (v 2) (i 1)),
        .store .w64 (cellAddr 0 8) (v 5)]
      term := .ret [v 0] },
    -- 3: grow: move the elements to a larger cell, recycle the old one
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
      term := .ret [v 10] },
    -- 4: shared or static: keep the elements
    { body := keepStmts t k (v 0) (i 0) (v 2)
      term := .jump (to 5) },
    -- 5: a fresh cell of one more, the copy, the new element; the old array released
    { body := #[.assign 13 (.bin .add .w64 (v 2) (i 1)),
        .call [14] t.alloc [v 13],
        .call [] t.copy [v 0, i 0, v 14, i 0, v 2],
        .store .w64 (cellAddr 14 8) (v 2),
        .store k.width (elemAt k 14 2) (v 1),
        .store .w64 (cellAddr 14 8) (v 13),
        .call [] t.dec [v 0]]
      term := .ret [v 14] }]

/-- Elements `i` and `j` exchanged, both in range (the caller holds the proofs). Consumes the
array: a unique array in place; a shared or static one copied first (boxed: the elements kept
incremented), the old array released, then the exchange in the copy. -/
def swap (t : Fns) (k : ElemKind) : Func where
  name := s!"rt_arr_swap_{kindName k}"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    -- 0: the size; unique?
    { body := #[.assign 3 (.load .w64 .zero (cellAddr 0 8)),
        .assign 4 (.load .w32 .zero (cellAddr 0 4))]
      term := .br .eq .w32 (v 4) (i 0) (to 1 [v 0]) (to 2) },
    -- 1: the exchange in the unique array v5
    { params := [5]
      body := #[.assign 6 (.load k.width .zero (elemAt k 5 1)),
        .assign 7 (.load k.width .zero (elemAt k 5 2)),
        .store k.width (elemAt k 5 1) (v 7),
        .store k.width (elemAt k 5 2) (v 6)]
      term := .ret [v 5] },
    -- 2: shared or static: keep the elements
    { body := keepStmts t k (v 0) (i 0) (v 3)
      term := .jump (to 3) },
    -- 3: a fresh cell, the copy; the old array released
    { body := #[.call [8] t.alloc [v 3],
        .call [] t.copy [v 0, i 0, v 8, i 0, v 3],
        .store .w64 (cellAddr 8 8) (v 3),
        .call [] t.dec [v 0]]
      term := .jump (to 1 [v 8]) }]

/-- The last element removed (an empty array is returned as it is). Consumes the array. -/
def pop (t : Fns) (k : ElemKind) : Func where
  name := s!"rt_arr_pop_{kindName k}"
  params := [0]
  results := if k.isBoxed then 2 else 1
  blocks := #[
    -- 0: empty?
    { body := #[.assign 1 (.load .w64 .zero (cellAddr 0 8))]
      term := .br .eq .w64 (v 1) (i 0) (to 1) (to 2) },
    -- 1: empty: nothing to drop
    { term := .ret (results k (v 0) (i 1)) },
    -- 2: unique?
    { body := #[.assign 2 (.bin .sub .w64 (v 1) (i 1)),
        .assign 3 (.load .w32 .zero (cellAddr 0 4))]
      term := .br .eq .w32 (v 3) (i 0) (to 3) (to 4) },
    -- 3: in place: the last element is returned to drop
    { body := #[.assign 4 (.load k.width .zero (elemAt k 0 2)),
        .store .w64 (cellAddr 0 8) (v 2)]
      term := .ret (results k (v 0) (v 4)) },
    -- 4: shared or static: keep all but the last
    { body := keepStmts t k (v 0) (i 0) (v 2)
      term := .jump (to 5) },
    -- 5: a fresh cell, the copy; the old array released
    { body := #[.call [5] t.alloc [v 2],
        .call [] t.copy [v 0, i 0, v 5, i 0, v 2],
        .store .w64 (cellAddr 5 8) (v 2),
        .call [] t.dec [v 0]]
      term := .ret (results k (v 5) (i 1)) }]

/-- `ArraySpec.extractList a start stop` as a fresh array. Reads the array. -/
def extract (t : Fns) (k : ElemKind) : Func where
  name := s!"rt_arr_extract_{kindName k}"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    -- 0: stop' = min stop size; len = stop' - start, or 0
    { body := #[.assign 3 (.load .w64 .zero (cellAddr 0 8)),
        .assign 4 (.select .ult .w64 (v 2) (v 3) (v 2) (v 3)),
        .assign 5 (.bin .sub .w64 (v 4) (v 1)),
        .assign 6 (.select .ult .w64 (v 1) (v 4) (v 5) (i 0)),
        .assign 9 (.select .ult .w64 (v 1) (v 4) (v 1) (i 0)),
        .assign 7 (.bin .add .w64 (v 9) (v 6))]
      term := .jump (to 1) },
    -- 1: keep the elements copied
    { body := keepStmts t k (v 0) (v 9) (v 7)
      term := .jump (to 2) },
    -- 2: a fresh cell, the copy (from `start`, or from 0 when nothing is copied)
    { body := #[.call [8] t.alloc [v 6],
        .call [] t.copy [v 0, v 9, v 8, i 0, v 6],
        .store .w64 (cellAddr 8 8) (v 6)]
      term := .ret [v 8] }]

/-- `ArraySpec.copySliceList src srcOff dest destOff len` as a fresh array, built from three
copies: `dest`'s first `d₀ = min destOff |dest|` elements, `n = min len (|src| − srcOff)`
elements of `src` from `srcOff`, and `dest`'s elements from `min (d₀ + n) |dest|` on. Reads
`src`; consumes `dest` (released by the one release once the copies are made). -/
def copySlice (t : Fns) (k : ElemKind) : Func where
  name := s!"rt_arr_copy_slice_{kindName k}"
  params := [0, 1, 2, 3, 4]
  results := 1
  blocks := #[
    -- 0: the sizes (5, 6); the run of `src`: length n (9) from s₀ (15), to s₀ + n (17); d₀ (10);
    --    e = d₀ + n (11); the new size max |dest| e (12); the suffix from s₃ = min e |dest| (16),
    --    of length |dest| − s₃ (13)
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
    -- 1: keep the elements copied
    { body := if k.isBoxed then #[.call [] t.incs [v 2, i 0, v 10],
          .call [] t.incs [v 0, v 15, v 17], .call [] t.incs [v 2, v 16, v 6]] else #[]
      term := .jump (to 2) },
    -- 2: a fresh cell, the three copies, its size; `dest` released
    { body := #[.call [18] t.alloc [v 12],
        .call [] t.copy [v 2, i 0, v 18, i 0, v 10],
        .call [] t.copy [v 0, v 15, v 18, v 10, v 9],
        .call [] t.copy [v 2, v 16, v 18, v 16, v 13],
        .store .w64 (cellAddr 18 8) (v 12),
        .call [] t.dec [v 2]]
      term := .ret [v 18] }]

/-! ## Lists

A list is a word: an odd word is `nil` (a field-less constructor), an even word a `cons` cell
with the head at `+8` and the tail at `+16` (the ordinary constructor-cell layout). A head is a
value word: for a packed kind the immediate `2x + 1` of the element `x`, for the boxed kind the
element itself. Both conversions read their argument (design: `ofList` and `toList` borrow it)
and return a fresh value. -/

/-- The array of the elements of a list. -/
def ofList (t : Fns) (k : ElemKind) : Func where
  name := s!"rt_arr_of_list_{kindName k}"
  params := [0]
  results := 1
  blocks := #[
    { term := .jump (to 1 [v 0, i 0]) },
    -- 1: pass 1, the length: cur = v1, n = v2
    { params := [1, 2]
      term := .br .tnz .w64 (v 1) (i 1) (to 3) (to 2) },
    -- 2: the next cell
    { body := #[.assign 3 (.load .w64 .zero (cellAddr 1 16)),
        .assign 4 (.bin .add .w64 (v 2) (i 1))]
      term := .jump (to 1 [v 3, v 4]) },
    -- 3: a fresh cell of capacity n
    { body := #[.call [5] t.alloc [v 2]]
      term := .jump (to 4 [v 0, i 0]) },
    -- 4: pass 2, the elements: cur = v6, j = v7
    { params := [6, 7]
      term := .br .ult .w64 (v 7) (v 2) (to 5) (to 6) },
    -- 5: element j is the head (boxed: incremented; packed: unboxed); the next cell
    { body := if k.isBoxed then
          #[.assign 8 (.load .w64 .zero (cellAddr 6 8)),
            .call [] t.inc [v 8],
            .assign 9 (.arg (v 8)),
            .store k.width (elemAt k 5 7) (v 9),
            .assign 10 (.load .w64 .zero (cellAddr 6 16)),
            .assign 11 (.bin .add .w64 (v 7) (i 1))]
        else
          #[.assign 8 (.load .w64 .zero (cellAddr 6 8)),
            .assign 9 (.bin .shr .w64 (v 8) (i 1)),
            .store k.width (elemAt k 5 7) (v 9),
            .assign 10 (.load .w64 .zero (cellAddr 6 16)),
            .assign 11 (.bin .add .w64 (v 7) (i 1))]
      term := .jump (to 4 [v 10, v 11]) },
    -- 6: the size
    { body := #[.store .w64 (cellAddr 5 8) (v 2)]
      term := .ret [v 5] }]

/-- A cell of class `cls` whose header word is `hdr` (one reference, the constructor's layout):
from the class's free list or the bump pointer; an exhausted arena is a heap failure. The caller
names the class and the header from the program's constructor table. -/
def allocCell (cls : Nat) (hdr : Word) : Func where
  name := s!"rt_alloc_cell_{cls}"
  params := []
  results := 1
  blocks := #[
    -- 0: the class's free list
    { body := #[.assign 6 (.arg (i cls)),
        .assign 0 (.load .w64 .zero (headAt 6))]
      term := .br .eq .w64 (v 0) (i 0) (to 2) (to 1) },
    -- 1: pop it
    { body := #[.assign 1 (.load .w64 .zero (cellAddr 0)),
        .store .w64 (headAt 6) (v 1)]
      term := .jump (to 5 [v 0]) },
    -- 2: the bump pointer and the class's bytes
    { body := #[.assign 2 (.load .w64 .zero (ctx bumpOff)),
        .assign 3 (.load .w64 .zero (ctx limitOff))]
      term := .brOvf .addC 4 (v 2) (i (IxCC.Rt.Rc.classBytes cls)) (to 3) (to 6) },
    -- 3: below the limit
    { term := .br .ule .w64 (v 4) (v 3) (to 4) (to 6) },
    -- 4: commit the bump pointer
    { body := #[.store .w64 (ctx bumpOff) (v 4)]
      term := .jump (to 5 [v 2]) },
    -- 5: the header
    { params := [5]
      body := #[.store .w64 (cellAddr 5) (.imm hdr)]
      term := .ret [v 5] },
    -- 6: the arena is exhausted
    { term := .fail .heap, cold := true }]

/-- The largest word with an immediate: `2⁶³ − 1`. -/
def maxImm : Word := 0x7fffffffffffffff

/-- The list of the elements of an array (`nilW` the word of `nil`), built from the last element
to the first, each `cons` cell from `allocCell` at `cellFn` (boxed: each element incremented;
packed: each element boxed as the immediate `2x + 1`). A packed element of `2⁶³` or more has no
immediate on the counted route: the procedure stops with `natOverflow`, the runtime's outcome
of a failed retag (a `UInt64` in a tagged position, `Rt.Lower`). -/
def toList (t : Fns) (k : ElemKind) (cellFn : FunId) (nilW : Word) : Func where
  name := s!"rt_arr_to_list_{kindName k}"
  params := [0]
  results := 1
  blocks := if k.isBoxed then #[
    { body := #[.assign 1 (.load .w64 .zero (cellAddr 0 8))]
      term := .jump (to 1 [v 1, .imm nilW]) },
    -- 1: j = v2 elements left, the list so far v3
    { params := [2, 3]
      term := .br .eq .w64 (v 2) (i 0) (to 3) (to 2) },
    -- 2: element j − 1, incremented, in a cell in front of the list so far
    { body := #[.assign 4 (.bin .sub .w64 (v 2) (i 1)),
        .assign 5 (.load k.width .zero (elemAt k 0 4)),
        .call [] t.inc [v 5],
        .assign 7 (.arg (v 5)),
        .call [8] cellFn [],
        .store .w64 (cellAddr 8 8) (v 7),
        .store .w64 (cellAddr 8 16) (v 3)]
      term := .jump (to 1 [v 4, v 8]) },
    { term := .ret [v 3] }]
  else #[
    { body := #[.assign 1 (.load .w64 .zero (cellAddr 0 8))]
      term := .jump (to 1 [v 1, .imm nilW]) },
    -- 1: j = v2 elements left, the list so far v3
    { params := [2, 3]
      term := .br .eq .w64 (v 2) (i 0) (to 3) (to 2) },
    -- 2: element j − 1; one without an immediate stops the run
    { body := #[.assign 4 (.bin .sub .w64 (v 2) (i 1)),
        .assign 5 (.load k.width .zero (elemAt k 0 4))]
      term := .br .ugt .w64 (v 5) (.imm maxImm) (to 5) (to 4) },
    { term := .ret [v 3] },
    -- 4: its immediate, in a cell in front of the list so far
    { body := #[.assign 6 (.bin .shl .w64 (v 5) (i 1)),
        .assign 7 (.bin .add .w64 (v 6) (i 1)),
        .call [8] cellFn [],
        .store .w64 (cellAddr 8 8) (v 7),
        .store .w64 (cellAddr 8 16) (v 3)]
      term := .jump (to 1 [v 4, v 8]) },
    -- 5: no immediate
    { term := .fail .natOverflow, cold := true }]

end IxCC.Rt.Rc.Array.Ops
