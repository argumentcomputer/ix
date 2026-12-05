import IxCC.Rt.Rc.Procs

/-! # The static drop of a leaf value (`IxCC.Rt.Rc.FreeLeaf`)

The release of a value that the ownership checker has proved statically unique, for cells with no
reference inside (a packed limb array: its elements are raw words). Lane D, D2 (`notes/drop.md`).

`Gen.decArr` releases one token: it reads the count word, decrements it or, at the last reference,
scans the fields and recycles the cell. When the value is known to be the cell's only reference and
the cell holds no reference, every one of those tests has a fixed outcome, and what remains is
`decArr`'s block 11: push the cell on its class's free list. `freeLeaf` is that block alone, with
the immediate test in front: it reads the cell's class byte and the free-list head, and writes the
cell's first word and the head. It reads no count word.

It is called in place of the release marker (`Cfg.Rc.decrementWrapper`), so it returns the marker's
dummy result, the tagged `0` (the word `1`). Its specification is
`Rt.Rc.Array.freeLeaf_release_unified` (`Rt/Rc/Array/Proof/FreeLeaf.lean`); the array lowering emits a
call to it only at a release the classification of `Cfg.Rc.DropUniq` proves unique, for a value of
packed array shape. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Gen

open Lir
open IxCC.Rt.Rc.Procs (v i to cellAddr)

/-- **The static drop.** `v0` is the released value's word:
* an immediate (odd word, such as the empty array `1`) needs nothing;
* a cell is pushed on the free list of its class (class byte at `+1`): its first word becomes the
  list's head and the head becomes the cell. Its count word is neither read nor written.
Returns the marker's dummy result `1`. -/
def freeLeaf : Func where
  name := "rt_rc_free_leaf"
  params := [0]
  results := 1
  blocks := #[
    -- 0: an immediate has nothing to free
    { term := .br .tnz .w64 (v 0) (i 1) (to 2) (to 1) },
    -- 1: push the cell on its class's free list (as `decArr`'s block 11), no count word read
    { body := #[.assign 1 (.load .w8 .zero (cellAddr 0 1)),
        .assign 2 (.load .w64 .zero { base := some .ctx, index := some (1, .eight) }),
        .store .w64 (cellAddr 0) (v 2),
        .store .w64 { base := some .ctx, index := some (1, .eight) } (v 0)]
      term := .ret [i 1] },
    -- 2: done
    { term := .ret [i 1] }]

end IxCC.Rt.Rc.Gen
