import IxCC.Rt.Procs.Entry
import IxCC.Rt.Rc.Array.Kind
import IxCC.Nat.Rep

/-! # The literal pool of the counted route (obligation O13 of lane nat-rc, option B)

A natural literal at or above `2^63` is not a tagged word. On the counted route it is a **static
natural cell** in the region: the cell `NatCell` describes (a packed 64-bit array cell holding the
canonical limbs), with the static header (count word `INT32_MIN`, `Rt.immortalRc`), so the one
increment and the one release leave it alone and every operation that would write it copies it.

The cells are the **literal pool**: they follow the context block, at fixed offsets from `ctx`
(`Pool.start = 576`, then one cell after another, `Pool.offset`), and the code names a literal as
`ctx + Pool.offset pool i`. `cx_init` writes them (`cxInitPool pool`): it is `cx_init`
(`Rt.Procs.cxInit`) with the first object moved past the pool (`Pool.bytes pool` more bytes before
the alignment) and one store per pool word after the context words. A program without big
literals keeps `cx_init` itself.

The pool fits in the smallest region `cx_init` accepts when `Pool.bytes pool ≤ Pool.maxBytes`
(3392 bytes: 424 words); the lowering refuses a larger pool. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Pool

open IxCC.Lir
open IxCC.Rt (ctxOffset ctxBlockBytes objectAlign minRegion stackBudgetOff bumpOff limitOff
  regionBaseOff reservedOffs headClasses headOffset)

/-- The words of the static cell of the natural `n`: the static header of the packed 64-bit kind,
the size and the capacity (both the limb count), and the canonical limbs. -/
def cellWords (n : Nat) : List Word :=
  Array.ElemKind.staticHeader (.packed .w64) :: UInt64.ofNat (NatRep.toLimbs n).size ::
    UInt64.ofNat (NatRep.toLimbs n).size :: (NatRep.toLimbs n).toList

/-- The pool's words, cell after cell. -/
def words : List Nat → List Word
  | [] => []
  | n :: ns => cellWords n ++ words ns

/-- The pool's bytes. -/
def bytes (pool : List Nat) : Nat := 8 * (words pool).length

/-- The pool's first byte, from `ctx`: the end of the context block. -/
def start : Nat := ctxBlockBytes - ctxOffset

/-- Literal `i`'s cell, from `ctx`. -/
def offset (pool : List Nat) (i : Nat) : Nat := start + 8 * (words (pool.take i)).length

/-- The largest pool the smallest accepted region holds after the context block, with the first
object aligned. -/
def maxBytes : Nat := minRegion - (ctxBlockBytes + objectAlign)

/-- The store of word `w` as pool word `j`. -/
def store (j : Nat) (w : Word) : Stmt :=
  .store .w64 { base := some .ctx, disp := ((start + 8 * j : Nat) : Int) } (.imm w)

/-- The stores of the words `ws` as pool words `j, j + 1, …`. -/
def stores (j : Nat) : List Word → List Stmt
  | [] => []
  | w :: ws => store j w :: stores (j + 1) ws

/-- Block 8 of `cxInitPool`: `cx_init`'s, with the first object past the pool and the pool's
stores after the zeroed words. -/
def body (pool : List Nat) : List Stmt :=
  [.assign 5 (.addr { base := some (.v 2), disp := ((ctxBlockBytes + bytes pool + objectAlign - 1 : Nat) : Int) }),
    .assign 6 (.bin .and .w64 (.v 5) (.imm (0 - UInt64.ofNat objectAlign))),
    .store .w64 { base := some .ctx, disp := stackBudgetOff } (.v 1),
    .store .w64 { base := some .ctx, disp := bumpOff } (.v 6),
    .store .w64 { base := some .ctx, disp := limitOff } (.v 4),
    .store .w64 { base := some .ctx, disp := regionBaseOff } (.v 2)] ++
  (reservedOffs ++ headClasses.map headOffset).map
    (fun d => .store .w64 { base := some .ctx, disp := d } (.imm 0)) ++
  stores 0 (words pool) ++
  [.assign 7 (.bin .sub .w64 (.v 4) (.v 6))]

end Pool

/-- **`cx_init` with a literal pool.** Blocks 0–7 are `cx_init`'s checks; block 8 sets up the
context words as `cx_init` does, with the first object past the pool, and writes the pool. -/
def cxInitPool (pool : List Nat) : Lir.Func where
  name := Procs.initSymbol
  params := [0, 1]
  results := 1
  conv := .sysvExport Procs.initSymbol
  blocks := #[
    { body := #[.assign 2 (.addr { base := some .ctx, disp := -(ctxOffset : Int) }),
        .assign 3 (.bin .and .w64 (.v 2) (.imm (UInt64.ofNat 7)))]
      term := .br .ne .w64 (.v 3) (.imm (UInt64.ofNat 0)) ⟨1, []⟩ ⟨2, []⟩ },
    { term := .fail .heap, cold := true },
    { term := .br .ult .w64 (.v 0) (.imm (UInt64.ofNat minRegion)) ⟨3, []⟩ ⟨4, []⟩ },
    { term := .fail .heap, cold := true },
    { term := .brOvf .addC 4 (.v 2) (.v 0) ⟨5, []⟩ ⟨6, []⟩ },
    { term := .br .slt .w64 (.v 4) (.imm (UInt64.ofNat 0)) ⟨7, []⟩ ⟨8, []⟩ },
    { term := .fail .heap, cold := true },
    { term := .fail .heap, cold := true },
    { body := (Pool.body pool).toArray, term := .ret [.v 7] }]

end IxCC.Rt.Rc
