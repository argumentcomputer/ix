import IxCC.Rt.Rc.Array.Cell
import IxCC.Rt.BigNat.Cell
import IxCC.Nat.Rep

/-! # A natural's leaf cell in memory (obligation O4 of lane nat-rc)

On the reference-counted route a `Nat` at or above `2^63` is, at Own level, a counted leaf cell
`Own.natBody n` (lane nat-own's model). Natively it is a live **packed 64-bit array cell**
(`ElemKind.packed .w64`: header scan `0`, tag `0x7F03`, then size, capacity and the limbs),
holding the canonical little-endian limbs of `n` (no leading zero limb, value at least `2^63`):
`NatCell mem addr refs cls n`. That is the live storage of `Rt.BigNat.NatVal` (`NatCell.natVal`,
the form the slow path's contract speaks of), and the layout an `Array UInt64` has, so the
representation primitives can change a unique cell's kind in place.

The facts the unified counted heap needs of a live cell are the shell's (`NatCell.shell`): count,
class and scan loads, frame, count update. A natural cell is a leaf: its scan byte is `0`, so
`rt_rc_dec` recycles it at once on its last reference. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

open IxCC.Lir (Word loadWord Cond)
open IxCC.Rt.Proof (WordAt)
open IxCC.Rt.Rc (maxClass classBytes maxCount)
open IxCC.Rt.Rc.Procs (storeCount)
open IxCC.X86 (Memory)

/-- **A natural's leaf cell**: a live packed 64-bit array cell of class `cls` with `refs`
references holding the canonical limbs of `n ≥ 2^63`. -/
def NatCell (mem : Memory) (addr : Word) (refs cls n : Nat) : Prop :=
  ∃ cap limbs, ArrCell mem addr refs cls cap (.packed .w64) limbs ∧
    IxCC.BigNat.WF limbs.toArray ∧ Rt.natLimit ≤ IxCC.BigNat.toNat limbs.toArray ∧
    IxCC.BigNat.toNat limbs.toArray = n

namespace NatCell

variable {mem : Memory} {addr : Word} {refs cls n : Nat}

theorem shell (h : NatCell mem addr refs cls n) :
    ∃ cap size, ArrShell mem addr refs cls cap (.packed .w64) size := by
  obtain ⟨cap, limbs, hc, -⟩ := h
  exact ⟨cap, limbs.length, hc.shell⟩

theorem big (h : NatCell mem addr refs cls n) : Rt.natLimit ≤ n := by
  obtain ⟨_, _, _, _, hge, rfl⟩ := h
  exact hge

theorem positive (h : NatCell mem addr refs cls n) : 0 < refs := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.refs_pos

theorem bounded (h : NatCell mem addr refs cls n) : refs ≤ maxCount := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.refs_le

theorem nonzero (h : NatCell mem addr refs cls n) : addr ≠ 0 := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.nonzero

theorem aligned (h : NatCell mem addr refs cls n) : addr.toNat % 8 = 0 := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.aligned

theorem cls_bounds (h : NatCell mem addr refs cls n) : 1 ≤ cls ∧ cls ≤ maxClass := by
  obtain ⟨_, _, hs⟩ := h.shell
  have hlo := hs.cls_lo
  unfold minArrayClass at hlo
  exact ⟨by omega, hs.cls_hi⟩

theorem classBytes_ge_24 (h : NatCell mem addr refs cls n) : 24 ≤ classBytes cls := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.classBytes_ge_24

theorem fit (h : NatCell mem addr refs cls n) : addr.toNat + classBytes cls < 2 ^ 63 := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.fit

theorem access (h : NatCell mem addr refs cls n) :
    ∀ j < classBytes cls,
      mem.readable (addr + UInt64.ofNat j) = true ∧ mem.writable (addr + UInt64.ofNat j) = true := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.access

theorem count_load (h : NatCell mem addr refs cls n) :
    loadWord mem .w32 .zero (addr + 4) = some (UInt64.ofNat (refs - 1)) := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.count_load

theorem class_load (h : NatCell mem addr refs cls n) :
    loadWord mem .w8 .zero (addr + 1) = some (UInt64.ofNat cls) := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.class_load

/-- A natural cell is a leaf: its scan byte is `0`. -/
theorem scan_load (h : NatCell mem addr refs cls n) :
    loadWord mem .w8 .zero addr = some (UInt64.ofNat 0) := by
  obtain ⟨_, _, hs⟩ := h.shell; exact hs.scan_load

/-- The cell across any memory change outside its bytes. -/
theorem frame {m' : Memory} {t : Nat → Prop} (h : NatCell mem addr refs cls n)
    (hf : MemFrame mem m' t)
    (hout : ∀ x, addr.toNat ≤ x → x < addr.toNat + classBytes cls → ¬ t x) :
    NatCell m' addr refs cls n := by
  obtain ⟨cap, limbs, hc, hwf, hge, hval⟩ := h
  exact ⟨cap, limbs, hf.arrCell hc hout, hwf, hge, hval⟩

/-- The cell after its count word is set to `refs' - 1`. -/
theorem withCount (h : NatCell mem addr refs cls n) {refs' : Nat} (hpos' : 0 < refs')
    (hmax' : refs' ≤ maxCount) :
    NatCell (storeCount mem addr (UInt64.ofNat (refs' - 1))) addr refs' cls n := by
  obtain ⟨cap, limbs, hc, hwf, hge, hval⟩ := h
  exact ⟨cap, limbs, hc.withCount hpos' hmax', hwf, hge, hval⟩

/-! ## The slow path's form: `Rt.BigNat.NatVal` -/

/-- A packed 64-bit array cell is the side path's live limb array cell. -/
theorem liveArrayCell {cap : Nat} {limbs : List Word}
    (hc : ArrCell mem addr refs cls cap (.packed .w64) limbs) :
    LiveArrayCell mem addr refs cls cap (.limbs limbs) where
  aligned := hc.shell.aligned
  nonzero := hc.shell.nonzero
  cls_lo := hc.shell.cls_lo
  cls_hi := hc.shell.cls_hi
  refs_pos := hc.shell.refs_pos
  refs_le := hc.shell.refs_le
  fit := hc.shell.fit
  size_le := hc.shell.size_le
  cap_fit := by
    have h := hc.shell.cap_fit
    rw [ElemKind.limbs_capOfClass] at h
    exact h
  access := hc.shell.access
  header_word := by
    have h := hc.shell.header_word
    rw [show (ElemKind.packed .w64) = ArrayKind.elem .limbs from rfl, ArrayKind.elem_header] at h
    exact h
  size_word := hc.shell.size_word
  cap_word := hc.shell.cap_word
  payload := fun j hj => by
    have hv := hc.elems j hj
    exact hv.toWordAt

/-- **A natural cell is a `NatVal` word**: the slow path's contract applies to it. -/
theorem natVal (h : NatCell mem addr refs cls n) : Rt.BigNat.NatVal mem n addr := by
  obtain ⟨cap, limbs, hc, hwf, hge, rfl⟩ := h
  exact .big { storage := .live refs cls cap (liveArrayCell hc), wf := hwf, ge_limit := hge }

/-- A `NatVal` word held in a live limb array cell is a natural cell. -/
theorem of_live {cap : Nat} {limbs : List Word}
    (hc : LiveArrayCell mem addr refs cls cap (.limbs limbs))
    (hwf : IxCC.BigNat.WF limbs.toArray) (hge : Rt.natLimit ≤ IxCC.BigNat.toNat limbs.toArray) :
    NatCell mem addr refs cls (IxCC.BigNat.toNat limbs.toArray) :=
  ⟨cap, limbs, hc.toArrCell, hwf, hge, rfl⟩

end NatCell

/-- **A natural's static cell** (a literal at or above `2^63` in the literal pool): a static packed
64-bit array cell holding the canonical limbs of `n`, capacity the limb count. Its count word is
negative, so the one increment and the one release leave it alone. -/
def StaticNatCell (mem : Memory) (addr : Word) (n : Nat) : Prop :=
  StaticArrCell mem addr (IxCC.NatRep.toLimbs n).size (.packed .w64) (IxCC.NatRep.toLimbs n).toList

end IxCC.Rt.Rc.Array
