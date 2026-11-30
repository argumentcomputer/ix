import IxCC.Rt.Rc.Array.Ops

/-! # The representation primitives of `Nat`, natively (obligation O15 of lane nat-rc)

`toLimbs` and `ofLimbs` (`Src.ArrOp.toLimbs`/`ofLimbs`, the representation primitives
`IxCC.NatRep.toLimbs`/`ofLimbs`) convert between a natural and the array of its 64-bit limbs. On
the counted heap a natural below `2^63` is a tagged word `2n+1`, and one at or above `2^63` is a
natural cell (`NatCell`): a packed 64-bit array cell holding the canonical little-endian limbs,
which is the layout and the header of an `Array UInt64`. The two kinds share their bytes, so on a
cell with one reference the conversion is in place, and otherwise it is a copy:

| procedure | argument (consumed) | result | paths |
| --- | --- | --- | --- |
| `toLimbs t` | a natural | a packed 64-bit array | `0` and one limb: a fresh cell; a unique cell: itself; a shared or static cell: a copy, the cell released |
| `ofLimbs t` | a packed 64-bit array | a natural | the limbs trimmed (the trailing zero limbs, by a loop from the top); then below `2^63`: the tagged word, the array released; unique: itself with its size lowered; shared or static: a copy of the trimmed limbs, the array released |

The table `t` is the packed 64-bit kind's (`Fns`): `alloc (.packed .w64)`, `copy (.packed .w64)` and
the one release `Gen.decArr`. A packed cell is a leaf, so neither procedure increments anything,
and the release of a shared or static array only lowers its count or does nothing.

Both procedures consume their argument (a unique cell changes kind only when its reference
moves). The specifications per path are in `Proof/OpsLimbs.lean`. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array.Ops

open Lir
open IxCC.Rt.Rc.Procs (v i to cellAddr)

/-- The limbs of a natural as a packed 64-bit array. Consumes the natural. -/
def toLimbs (t : Fns) : Func where
  name := "rt_nat_to_limbs"
  params := [0]
  results := 1
  blocks := #[
    -- 0: a tagged word or a cell?
    { term := .br .tnz .w64 (v 0) (i 1) (to 1) (to 4) },
    -- 1: the tagged word's number
    { body := #[.assign 1 (.bin .shr .w64 (v 0) (i 1))]
      term := .br .eq .w64 (v 1) (i 0) (to 2) (to 3) },
    -- 2: `0`: a fresh empty array
    { body := #[.call [2] t.alloc [i 0]]
      term := .ret [v 2] },
    -- 3: one limb: a fresh array holding it
    { body := #[.call [3] t.alloc [i 1],
        .store .w64 (cellAddr 3 24) (v 1),
        .store .w64 (cellAddr 3 8) (i 1)]
      term := .ret [v 3] },
    -- 4: a natural cell: unique?
    { body := #[.assign 4 (.load .w32 .zero (cellAddr 0 4))]
      term := .br .eq .w32 (v 4) (i 0) (to 5) (to 6) },
    -- 5: unique: the cell is the array
    { term := .ret [v 0] },
    -- 6: shared or static: a fresh cell, the copy; the natural released
    { body := #[.assign 5 (.load .w64 .zero (cellAddr 0 8)),
        .call [6] t.alloc [v 5],
        .call [] t.copy [v 0, i 0, v 6, i 0, v 5],
        .store .w64 (cellAddr 6 8) (v 5),
        .call [] t.dec [v 0]]
      term := .ret [v 6] }]

/-- The natural the limbs of a packed 64-bit array denote. Consumes the array. -/
def ofLimbs (t : Fns) : Func where
  name := "rt_nat_of_limbs"
  params := [0]
  results := 1
  blocks := #[
    -- 0: the size
    { body := #[.assign 1 (.load .w64 .zero (cellAddr 0 8))]
      term := .jump (to 1 [v 1]) },
    -- 1: `m = v2` limbs left; none?
    { params := [2]
      term := .br .eq .w64 (v 2) (i 0) (to 3) (to 2) },
    -- 2: the top limb; zero: drop it
    { body := #[.assign 3 (.bin .sub .w64 (v 2) (i 1)),
        .assign 4 (.load .w64 .zero (elemAt (.packed .w64) 0 3))]
      term := .br .eq .w64 (v 4) (i 0) (to 1 [v 3]) (to 4) },
    -- 3: `0`: the array released
    { body := #[.call [] t.dec [v 0]]
      term := .ret [i 1] },
    -- 4: one limb?
    { term := .br .eq .w64 (v 2) (i 1) (to 5) (to 7) },
    -- 5: below `2^63`?
    { term := .br .ult .w64 (v 4) (i 0x8000000000000000) (to 6) (to 7) },
    -- 6: the tagged word; the array released
    { body := #[.assign 5 (.bin .add .w64 (v 4) (v 4)),
        .assign 6 (.bin .add .w64 (v 5) (i 1)),
        .call [] t.dec [v 0]]
      term := .ret [v 6] },
    -- 7: a natural cell: unique?
    { body := #[.assign 7 (.load .w32 .zero (cellAddr 0 4))]
      term := .br .eq .w32 (v 7) (i 0) (to 8) (to 9) },
    -- 8: unique: the array is the cell, its size lowered to the trimmed limbs
    { body := #[.store .w64 (cellAddr 0 8) (v 2)]
      term := .ret [v 0] },
    -- 9: shared or static: a fresh cell, the copy of the trimmed limbs; the array released
    { body := #[.call [8] t.alloc [v 2],
        .call [] t.copy [v 0, i 0, v 8, i 0, v 2],
        .store .w64 (cellAddr 8 8) (v 2),
        .call [] t.dec [v 0]]
      term := .ret [v 8] }]

end IxCC.Rt.Rc.Array.Ops
