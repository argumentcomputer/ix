import IxCC.Rt.BigNat.Cell
import IxCC.Rt.Rc.Array.Cell
import IxCC.Own.Heap

/-! # A natural's leaf cell on the counted array heap (`IxCC.Rt.BigNat.LeafCell`)

In the big-`Nat` mode the model places a natural `n ≥ Own.natCellMin` that a `Nat` primitive
computes in a counted leaf cell `Own.natBody n` (`Own.Plain.placeNat`). On the counted array heap
that cell is a dynamic `LimbArray` cell: the unified array cell `ArrCell` of element kind
`ElemKind.packed .w64` (header tag `bigNatTag`, scan 0) whose elements are the canonical limbs of
`n`. `NatLeafCell` states this, and this module connects it to the runtime's `Nat` word relation
`NatVal` and to the arbitrary-precision readback:

* `ArrCell.toLiveLimbs`: a unified `.packed .w64` cell is a side-path `LimbArray` cell
  (the converse of `LiveArrayCell.toArrCell`).
* `NatLeafCell.natVal`: the cell's address is a `NatVal` of `n` (the `.big` case).
* `NatLeafCell.readbackBig`: it reads back as `n` through `Rt.readbackBig`.
* `NatLeafCell.unique`: the natural a word denotes is unique, across immediates and cells.
* `NatLeafCell.even`: the word is even (and `n ≥ 2^63` by the field `ge`), so the
  one-bit test that selects the fast path is exact. -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC.Lir (Word)
open IxCC.Rt
open IxCC.Rt.Rc.Array
open IxCC.X86 (Memory)

/-- **A natural's leaf cell at `addr`**: a live counted `LimbArray` cell with `refs` references in
size class `cls` and capacity `cap`, whose limbs are canonical (`WF`) and denote `n ≥ 2^63`. -/
structure NatLeafCell (mem : Memory) (addr : Word) (refs cls cap : Nat) (limbs : List Word)
    (n : Nat) : Prop where
  cell : ArrCell mem addr refs cls cap (.packed .w64) limbs
  wf : IxCC.BigNat.WF limbs.toArray
  val : IxCC.BigNat.toNat limbs.toArray = n
  ge : Own.natCellMin ≤ n

/-- A unified `.packed .w64` array cell is a side-path `LimbArray` cell. -/
theorem ArrCell.toLiveLimbs {mem : Memory} {addr : Word} {refs cls cap : Nat} {xs : List Word}
    (h : ArrCell mem addr refs cls cap (.packed .w64) xs) :
    LiveArrayCell mem addr refs cls cap (.limbs xs) where
  aligned := h.shell.aligned
  nonzero := h.shell.nonzero
  cls_lo := h.shell.cls_lo
  cls_hi := h.shell.cls_hi
  refs_pos := h.shell.refs_pos
  refs_le := h.shell.refs_le
  fit := h.shell.fit
  size_le := h.shell.size_le
  cap_fit := by
    have hc := h.shell.cap_fit
    rw [ElemKind.limbs_capOfClass] at hc
    exact hc
  access := h.shell.access
  header_word := by
    have hw := h.shell.header_word
    rw [show (ElemKind.packed .w64) = ArrayKind.limbs.elem from rfl, ArrayKind.elem_header] at hw
    exact hw
  size_word := h.shell.size_word
  cap_word := h.shell.cap_word
  payload := fun j hj => ValAt.toWordAt (h.elems j hj)

namespace NatLeafCell

variable {mem : Memory} {addr : Word} {refs cls cap n : Nat} {limbs : List Word}

theorem bigNatCell (h : NatLeafCell mem addr refs cls cap limbs n) : BigNatCell mem addr limbs where
  storage := .live refs cls cap (ArrCell.toLiveLimbs h.cell)
  wf := h.wf
  ge_limit := by rw [h.val]; exact h.ge

/-- The cell's address is the runtime word of `n`. -/
theorem natVal (h : NatLeafCell mem addr refs cls cap limbs n) : NatVal mem n addr := by
  have hv := NatVal.big h.bigNatCell
  rw [h.val] at hv
  exact hv

/-- The cell reads back as `n`. -/
theorem readbackBig (h : NatLeafCell mem addr refs cls cap limbs n) {sig : Sig} {fuel : Nat} :
    Rt.readbackBig sig fuel mem .nat addr = some (.nat n) :=
  h.natVal.readbackBig

/-- The cell's address is even: the fast path's low-bit test sends it to the slow path. -/
theorem even (h : NatLeafCell mem addr refs cls cap limbs n) : addr &&& 1 = 0 :=
  h.bigNatCell.even_word

/-- The natural a word denotes is unique: a leaf cell's address denotes no other natural, as an
immediate or as a cell. -/
theorem unique (h : NatLeafCell mem addr refs cls cap limbs n) {m : Nat} (hm : NatVal mem m addr) :
    m = n :=
  NatVal.unique_val hm h.natVal

/-- A cell none of whose bytes is touched. -/
theorem frame {m' : Memory} {t : Nat → Prop} (h : NatLeafCell mem addr refs cls cap limbs n)
    (hf : MemFrame mem m' t)
    (hout : ∀ x, addr.toNat ≤ x → x < addr.toNat + Rc.classBytes cls → ¬ t x) :
    NatLeafCell m' addr refs cls cap limbs n :=
  ⟨hf.arrCell h.cell hout, h.wf, h.val, h.ge⟩

/-- The count word stored. -/
theorem withCount (h : NatLeafCell mem addr refs cls cap limbs n) {refs' : Nat} (hpos' : 0 < refs')
    (hmax' : refs' ≤ Rc.maxCount) :
    NatLeafCell (Rc.Procs.storeCount mem addr (UInt64.ofNat (refs' - 1))) addr refs' cls cap limbs n :=
  ⟨h.cell.withCount hpos' hmax', h.wf, h.val, h.ge⟩

end NatLeafCell

end IxCC.Rt.BigNat
