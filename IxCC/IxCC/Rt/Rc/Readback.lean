import IxCC.Rt.Rc.Layout
import IxCC.Rt.Readback

/-! Constructor-tree readback for dynamic headers. The same observation is
used for immortal and counted cells; liveness is a separate heap invariant. -/

namespace IxCC.Rt.Rc

open IxCC.Lir (Word)

/-- Readback observes the constructor shape and fields independently of its
size class and reference count. Heap liveness remains a separate invariant. -/
theorem readback_cell_header {sig : Sig} {fuel : Nat} {m : X86.Memory}
    {i n cls tag rc : Nat} {w : Word} {tys : List FoTy}
    (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .ok (header n cls tag rc))
    (hn : n < 256) (hcls : cls < 256) (ht : tag < 65536) (hr : rc < 2 ^ 32)
    (hc : sig.ctor? i tag = some tys) (hl : tys.length = n) (hpos : 0 < n) :
    readback sig (fuel + 1) m (.ind i) w =
      (tys.zipIdx.mapM fun (t, j) =>
        match m.read64? (w + UInt64.ofNat (8 + 8 * j)) with
        | .ok v => readback sig fuel m t v
        | .error _ => none).map (.ctor tag) := by
  conv => lhs; unfold readback
  simp [hw, hh, header_scan hn hcls ht hr, header_tag hn hcls ht hr, hc, hl, hpos]
  rfl

/-- A counted constructor-layout cell read at an array type: its `n` fields are the elements. -/
theorem readback_arr_cell_header {sig : Sig} {fuel : Nat} {m : X86.Memory}
    {n cls tag rc : Nat} {w : Word} {t : FoTy}
    (hw : w &&& 1 ≠ 1) (hh : m.read64? w = .ok (header n cls tag rc))
    (hn : n < 256) (hcls : cls < 256) (ht : tag ≤ maxTag) (hr : rc < 2 ^ 32) :
    readback sig (fuel + 1) m (.arr t) w =
      ((List.replicate n t).zipIdx.mapM fun (t', j) =>
        match m.read64? (w + UInt64.ofNat (8 + 8 * j)) with
        | .ok v => readback sig fuel m t' v
        | .error _ => none).map .arr := by
  have ht' : tag < 65536 := by unfold maxTag at ht; omega
  have hodd : (w &&& 1 == 1) = false := by simpa using hw
  have hk : arrayKindOfTag ((header n cls tag rc >>> 16) &&& 0xFFFF).toNat = none := by
    rw [header_tag hn hcls ht' hr]; exact arrayKindOfTag_ctor ht
  rw [readback.eq_def]
  simp only [hodd, Bool.false_eq_true, ↓reduceIte, hh]
  rw [arrCell_ctor hk, header_scan hn hcls ht' hr]
  rfl

end IxCC.Rt.Rc
