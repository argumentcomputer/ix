import IxMP.Word
import IxCK.Source.AssertsAttr

/-!
# Schoolbook rows (`IxMP.Mpn.Row`)

The rows of a schoolbook product, over the whole of the operand `a`:

* `mulRow dst a m`: `dst[0, a.size + 1) := a * m`;
* `addMulRow dst j a m`: `dst[j, j + a.size + 1) := dst[j, j + a.size) + a * m` (the old limb
  `dst[j + a.size]` is overwritten by the carry).

Values in `IxMP.Mpn.Proof.Row`. They compute what `IxMP.Mpn.mul1` and `addMul1` compute on these
windows, in a shape the certified route compiles better at a run-time offset `j`.

**Code shape (lane M finding 9).** On the certified route a loop function with more than six
parameters, erased proof parameters included, is not if-converted: its compare-and-select carries
become mispredicted branches (33.7 against 7.1 cycles per limb product, the same row with one
unused parameter added; `notes/mpn.md`). The likely cause: entry-level odd versioning
(`findVersionOddFuncSite`, `IxCC/Lir/Opt/Unroll.lean`) refuses functions with more than six
parameters. So these loops take six parameters or fewer and no proof parameter: the length is
`a.size`, and the bounds are tested at run time (`if h : j + i < dst.size`), which value numbering
merges with the array access's own test; under the specification's hypothesis the tests always
pass. Loads: destination first, operand last (finding 8). Carries: as in
`IxMP.Mpn.Mul`, `IxMP.Word.addCarryLo/Out` with carry in `0`.
-/

set_option autoImplicit false

open scoped Ix.Modes

namespace IxMP.Mpn

/-- The loop of `mulRow` from limb `i`, with carry limb `c`. -/
@[no_alloc, bounded_stack]
def mulRowLoop (dst a : Array UInt64) (m : UInt64) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    if hk : i < dst.size then
      let x := a[i]
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let r := IxMP.Word.addCarryLo lw c 0
      let k := IxMP.Word.addCarryOut lw c 0
      let c' := hw + k
      mulRowLoop (dst.set i r hk) a m (i + 1) c'
    else dst
  else if h : a.size < dst.size then dst.set a.size c h else dst
termination_by a.size - i

/-- **`mulRow`**: `dst[0, a.size + 1) := a * m` (when `a.size < dst.size`). -/
def mulRow (dst a : Array UInt64) (m : UInt64) : Array UInt64 := mulRowLoop dst a m 0 0

/-- The loop of `addMulRow` from limb `i`, with carry limb `c`. -/
@[no_alloc, bounded_stack]
def addMulRowLoop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64) (i : Nat)
    (c : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    if hk : j + i < dst.size then
      let d := dst[j + i]
      let x := a[i]
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let s := IxMP.Word.addCarryLo lw d 0
      let k1 := IxMP.Word.addCarryOut lw d 0
      let r := IxMP.Word.addCarryLo s c 0
      let k2 := IxMP.Word.addCarryOut s c 0
      let c' := hw + k1 + k2
      addMulRowLoop (dst.set (j + i) r hk) j a m (i + 1) c'
    else dst
  else if h : j + a.size < dst.size then dst.set (j + a.size) c h else dst
termination_by a.size - i

/-- **`addMulRow`**: `dst[j, j + a.size + 1) := dst[j, j + a.size) + a * m` (when
`j + a.size < dst.size`). -/
def addMulRow (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64) : Array UInt64 :=
  addMulRowLoop dst j a m 0 0

end IxMP.Mpn
