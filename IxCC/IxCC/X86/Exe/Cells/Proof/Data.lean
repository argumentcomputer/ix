import IxCC.X86.Exe.CellsCode
import IxCC.X86.Exe.Plain.Proof.Decimal
import IxCC.Rt.PlaceNat
import IxCC.Rt.NatCells.Cell

/-! # Facts of the cells shell's data and of the cells it places

The read-only data of the cells shell (`Cells.dataBytes`) begins with `--exe`'s data byte for
byte, so the filter, its `struct sock_fprog` and the messages sit where `--exe`'s shell has them;
the size classes' words follow at `Cells.tableOffset`. A cell the shell places holds the
canonical limbs of its natural (`Rt.natLimbs`): limb lists with a nonzero top limb are determined
by their value (`natLimbs_eq_of_top`), and the shell's multiply-add keeps the top limb nonzero
(`mulAddLimbs_top`). The header and capacity words it computes are `Rt.leafCellWords`'s
(`leafHeader_eq`, `leafCap_eq`). -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.Rt (limbsToNatList natLimbs)
open IxCC.X86.Exe.Plain (mulAddLimbs mulAddLimbs_spec)

/-! ## The read-only data -/

private theorem byteArray_getElem?_data (a : ByteArray) (i : Nat) : a[i]? = a.data[i]? := by
  by_cases h : i < a.size
  · rw [getElem?_pos a i h, Array.getElem?_eq_getElem (show i < a.data.size from h),
      ByteArray.getElem_eq_getElem_data]
  · rw [getElem?_neg a i h, Array.getElem?_eq_none (show a.data.size ≤ i from Nat.le_of_not_lt h)]

private theorem byteArray_mk_getElem? (l : List UInt8) (i : Nat) :
    (⟨l.toArray⟩ : ByteArray)[i]? = l[i]? := by
  rw [byteArray_getElem?_data, List.getElem?_toArray]

private theorem sum_eight : ∀ n : Nat, ((List.range n).map fun _ => 8).sum = 8 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_eight n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem byteArray_mk_size (l : List UInt8) : (⟨l.toArray⟩ : ByteArray).size = l.length := by
  simp [ByteArray.size]

private theorem le64_length (v : Nat) : (le64 v).length = 8 := by
  simp [le64]

/-- `--exe`'s data has the same size at every address. -/
theorem exe_dataBytes_size (arity a b : Nat) :
    (X86.Exe.dataBytes arity a).size = (X86.Exe.dataBytes arity b).size := by
  simp only [X86.Exe.dataBytes, byteArray_mk_size, List.length_append, le64_length]

theorem tableOffset_ge (arity addr : Nat) : (X86.Exe.dataBytes arity addr).size ≤ tableOffset arity := by
  unfold tableOffset
  rw [exe_dataBytes_size arity addr 0]
  omega

theorem tableOffset_aligned (arity : Nat) : tableOffset arity % 8 = 0 := by
  unfold tableOffset
  omega

/-- **The cells data begins with `--exe`'s.** -/
theorem dataBytes_prefix (arity addr i : Nat) (h : i < (X86.Exe.dataBytes arity addr).size) :
    (dataBytes arity addr)[i]? = (X86.Exe.dataBytes arity addr)[i]? := by
  unfold dataBytes
  rw [byteArray_mk_getElem?, List.append_assoc, List.getElem?_append_left (by simpa using h)]
  rw [byteArray_getElem?_data, Array.getElem?_toList]

theorem classTable_getElem? (i j : Nat) (hi : i < Rt.Rc.maxClass) (hj : j < 8) :
    classTable[8 * i + j]? = some (UInt8.ofNat (Rt.Rc.classWords (i + 1) / 256 ^ j)) := by
  unfold classTable
  have hgen : ∀ (n : Nat) (f : Nat → Nat) (i : Nat), i < n →
      ((List.range n).flatMap fun k => le64 (f k))[8 * i + j]? = some (UInt8.ofNat (f i / 256 ^ j)) := by
    intro n
    induction n with
    | zero => intro _ _ h; omega
    | succ n ih =>
      intro f i hi
      rw [List.range_succ, List.flatMap_append]
      have hlen : ((List.range n).flatMap fun k => le64 (f k)).length = 8 * n := by
        simp [List.length_flatMap, le64_length, sum_eight]
      by_cases hin : i < n
      · rw [List.getElem?_append_left (by rw [hlen]; omega)]
        exact ih f i hin
      · have hie : i = n := by omega
        subst hie
        rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
        simp [le64, hj]
  exact hgen Rt.Rc.maxClass (fun k => Rt.Rc.classWords (k + 1)) i hi

/-- **The class table**: byte `j` of word `i` is byte `j` of the words of class `i + 1`. -/
theorem dataBytes_table (arity addr i j : Nat) (hi : i < Rt.Rc.maxClass) (hj : j < 8) :
    (dataBytes arity addr)[tableOffset arity + 8 * i + j]? =
      some (UInt8.ofNat (Rt.Rc.classWords (i + 1) / 256 ^ j)) := by
  unfold dataBytes
  have hge := tableOffset_ge arity addr
  rw [byteArray_mk_getElem?]
  have hpre : (((X86.Exe.dataBytes arity addr).data.toList ++
      List.replicate (tableOffset arity - (X86.Exe.dataBytes arity addr).size) (0 : UInt8))).length =
      tableOffset arity := by
    simp only [List.length_append, Array.length_toList, List.length_replicate]
    have : (X86.Exe.dataBytes arity addr).data.size = (X86.Exe.dataBytes arity addr).size := rfl
    omega
  rw [List.getElem?_append_right (by omega), hpre, Nat.add_assoc, Nat.add_sub_cancel_left]
  exact classTable_getElem? i j hi hj

theorem dataBytes_size (arity addr : Nat) :
    (dataBytes arity addr).size = tableOffset arity + 8 * Rt.Rc.maxClass := by
  unfold dataBytes
  have hge := tableOffset_ge arity addr
  have : (X86.Exe.dataBytes arity addr).data.size = (X86.Exe.dataBytes arity addr).size := rfl
  simp only [byteArray_mk_size, List.length_append, Array.length_toList, List.length_replicate]
  have ht : classTable.length = 8 * Rt.Rc.maxClass := by
    simp [classTable, List.length_flatMap, le64_length, sum_eight]
  omega

/-! ## The size classes the placement scans -/

/-- The least class holding `w` words, as the shell's scan finds it: the first table entry,
from entry `i` on, of at least `w` words. -/
theorem classFor_scan (w : Nat) (hw : w ≠ 0) :
    Rt.Rc.classFor w = (List.range' 1 Rt.Rc.maxClass).find? (fun c => decide (w ≤ Rt.Rc.classWords c)) := by
  simp [Rt.Rc.classFor, hw]

/-- One step of the scan from entry `i`: entry `i` is class `i + 1`. -/
theorem range'_scan_step (i : Nat) (hi : i < Rt.Rc.maxClass) :
    List.range' (i + 1) (Rt.Rc.maxClass - i) =
      (i + 1) :: List.range' (i + 2) (Rt.Rc.maxClass - (i + 1)) := by
  have : Rt.Rc.maxClass - i = (Rt.Rc.maxClass - (i + 1)) + 1 := by omega
  rw [this, List.range'_succ]

/-! ## Header and capacity words -/

/-- The header word of a leaf cell of class `cls` with one reference: the class in the second
byte, the limb-array tag in the third and fourth. -/
theorem leafHeader_eq (cls : Nat) (h : cls < 256) :
    (Rt.Rc.Array.ElemKind.packed .w64).header cls 1 =
      (UInt64.ofNat cls <<< 8) + UInt64.ofNat (65536 * X86.ELFRodata.tagLimbArray) := by
  have hs : UInt64.size = 2 ^ 64 := rfl
  have hc : (UInt64.ofNat cls <<< 8).toNat = cls * 256 := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (by omega), Nat.shiftLeft_eq]
    have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  apply UInt64.toNat.inj
  simp only [Rt.Rc.Array.ElemKind.header, Rt.Rc.dynamicHeader, Rt.header, Rt.headerLow,
    Rt.Rc.Array.ElemKind.scan, Rt.Rc.Array.ElemKind.tag, X86.ELFRodata.tagLimbArray, Nat.sub_self,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  rw [UInt64.toNat_add, hc, UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]
  omega

/-- The capacity of a leaf cell of class `cls`: its words less the three header words. -/
theorem leafCap_eq (cls : Nat) :
    (Rt.Rc.Array.ElemKind.packed .w64).capOfClass cls = Rt.Rc.classWords cls - Rt.Rc.Array.arrayHeaderWords := by
  simp [Rt.Rc.Array.ElemKind.capOfClass, Rt.Rc.Array.ElemKind.perWord, Rt.Rc.Array.ElemKind.shift]

/-! ## Canonical limbs -/

/-- A limb list whose top limb, if any, is nonzero. -/
def TopNonzero (ls : List Word) : Prop := ∀ w, ls.getLast? = some w → w ≠ 0

private theorem split_last {ls : List Word} (h : ls ≠ []) : ∃ init w, ls = init ++ [w] :=
  ⟨ls.dropLast, ls.getLast h, (List.dropLast_concat_getLast h).symm⟩

theorem topNonzero_concat {init : List Word} {w : Word} : TopNonzero (init ++ [w]) ↔ w ≠ 0 := by
  unfold TopNonzero
  simp

theorem topNonzero_wf {ls : List Word} (h : TopNonzero ls) : IxCC.NatLib.WF ls.toArray := by
  unfold IxCC.NatLib.WF IxCC.NatLib.getLimb
  by_cases hn : ls = []
  · subst hn; left; rfl
  · obtain ⟨init, w, rfl⟩ := split_last hn
    right
    have hw := topNonzero_concat.mp h
    simpa using hw

/-- **Canonical limbs are determined by their value**: a limb list with a nonzero top limb is
`natLimbs` of its value. -/
theorem natLimbs_eq_of_top {ls : List Word} (h : TopNonzero ls) :
    natLimbs (limbsToNatList ls) = ls := by
  unfold natLimbs
  have he : IxCC.NatLib.ofNat (limbsToNatList ls) = ls.toArray := by
    apply IxCC.NatLib.toNat_inj (IxCC.NatLib.wf_ofNat _) (topNonzero_wf h)
    rw [IxCC.NatLib.toNat_ofNat, IxCC.Rt.NatCells.limbsToNatList_eq_toNat]
  rw [he, List.toList_toArray]

private theorem pow_succ64 (n : Nat) : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

theorem limbsToNatList_lt : ∀ ls : List Word, limbsToNatList ls < 2 ^ (64 * ls.length)
  | [] => by simp [limbsToNatList]
  | w :: ws => by
    have ih := limbsToNatList_lt ws
    have hw := w.toNat_lt
    simp only [limbsToNatList, List.length_cons]
    rw [pow_succ64]
    have : 2 ^ 64 * limbsToNatList ws + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * ws.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    omega

theorem limbsToNatList_concat : ∀ (init : List Word) (w : Word),
    limbsToNatList (init ++ [w]) = limbsToNatList init + 2 ^ (64 * init.length) * w.toNat
  | [], w => by simp [limbsToNatList]
  | a :: as, w => by
    simp only [List.cons_append, limbsToNatList, List.length_cons]
    rw [limbsToNatList_concat as w, pow_succ64, Nat.mul_add, Nat.mul_assoc]
    omega

/-- A limb list of value at least `2^(64·(n−1))`, `n` its length, has a nonzero top limb. -/
theorem topNonzero_of_ge {ls : List Word} (h : 2 ^ (64 * (ls.length - 1)) ≤ limbsToNatList ls) :
    TopNonzero ls := by
  by_cases hn : ls = []
  · subst hn; intro w hw; simp at hw
  · obtain ⟨init, w, rfl⟩ := split_last hn
    refine topNonzero_concat.mpr fun hz => ?_
    rw [limbsToNatList_concat, hz] at h
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at h
    have := limbsToNatList_lt init
    have h0 : (0 : Word).toNat = 0 := rfl
    rw [h0, Nat.mul_zero, Nat.add_zero] at h
    omega

/-- A nonempty limb list with a nonzero top limb has value at least `2^(64·(n−1))`. -/
theorem ge_of_topNonzero {ls : List Word} (hn : ls ≠ []) (h : TopNonzero ls) :
    2 ^ (64 * (ls.length - 1)) ≤ limbsToNatList ls := by
  obtain ⟨init, w, rfl⟩ := split_last hn
  have hw := topNonzero_concat.mp h
  have hw1 : 1 ≤ w.toNat := by
    refine Nat.pos_of_ne_zero fun hz => hw (UInt64.toNat.inj ?_)
    rw [hz]; rfl
  rw [limbsToNatList_concat]
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have := Nat.mul_le_mul_left (2 ^ (64 * init.length)) hw1
  omega

theorem mulAddLimbs_length_le {m : Nat} : ∀ (c : Nat) (ls : List Word),
    (mulAddLimbs m c ls).length ≤ ls.length + 1
  | c, [] => by unfold mulAddLimbs; split <;> simp
  | c, w :: ws => by
    simp only [mulAddLimbs, List.length_cons]
    exact Nat.succ_le_succ (mulAddLimbs_length_le _ ws)

theorem mulAddLimbs_length_ge {m : Nat} : ∀ (c : Nat) (ls : List Word),
    ls.length ≤ (mulAddLimbs m c ls).length
  | c, [] => by simp
  | c, w :: ws => by
    simp only [mulAddLimbs, List.length_cons]
    exact Nat.succ_le_succ (mulAddLimbs_length_ge _ ws)

/-- A multiply-add that adds a limb adds a nonzero one: the final carry. -/
theorem mulAddLimbs_grow_top {m : Nat} (hm : m < 2 ^ 64) : ∀ (c : Nat) (ls : List Word), c < 2 ^ 64 →
    (mulAddLimbs m c ls).length = ls.length + 1 → TopNonzero (mulAddLimbs m c ls)
  | c, [], hc, hl => by
    by_cases hc0 : c = 0
    · simp [mulAddLimbs, hc0] at hl
    · simp only [mulAddLimbs, hc0, ↓reduceIte] at hl ⊢
      intro w hw
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hw
      intro hz
      have := congrArg UInt64.toNat hz
      rw [UInt64.toNat_ofNat_of_lt' hc] at this
      exact hc0 (by simpa using this)
  | c, w :: ws, hc, hl => by
    have hw := w.toNat_lt
    have hcarry : (w.toNat * m + c) / 2 ^ 64 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      have : w.toNat * m ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have : (2 ^ 64 - 1) * (2 ^ 64 - 1) + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := by decide
      omega
    simp only [mulAddLimbs, List.length_cons] at hl ⊢
    have ih := mulAddLimbs_grow_top hm _ ws hcarry (by omega)
    intro w' hw'
    revert hl ih hw'
    generalize mulAddLimbs m ((w.toNat * m + c) / 2 ^ 64) ws = t
    intro hl ih hw'
    cases t with
    | nil => simp only [List.length_nil] at hl; omega
    | cons a as => exact ih w' (by simpa [List.getLast?_cons_cons] using hw')

/-- **The multiply-add keeps limbs canonical**: with a multiplier `1 ≤ m < 2^64` and a carry
below `2^64`, a list with a nonzero top limb (or empty) stays so. -/
theorem mulAddLimbs_top {m : Nat} (hm1 : 1 ≤ m) (hm : m < 2 ^ 64) (c : Nat) (hc : c < 2 ^ 64)
    (ls : List Word) (h : TopNonzero ls) : TopNonzero (mulAddLimbs m c ls) := by
  have hl1 := mulAddLimbs_length_le (m := m) c ls
  have hl2 := mulAddLimbs_length_ge (m := m) c ls
  rcases Nat.lt_or_eq_of_le hl1 with hlt | heq
  · have hle : (mulAddLimbs m c ls).length = ls.length := by omega
    by_cases hn : ls = []
    · intro w hw
      rw [List.eq_nil_of_length_eq_zero (hle.trans (by rw [hn]; rfl))] at hw
      simp at hw
    · apply topNonzero_of_ge
      have hge := ge_of_topNonzero hn h
      rw [mulAddLimbs_spec hm c _ hc, hle]
      have : limbsToNatList ls ≤ limbsToNatList ls * m :=
        Nat.le_mul_of_pos_right _ hm1
      exact Nat.le_trans hge (Nat.le_trans this (Nat.le_add_right _ _))
  · exact mulAddLimbs_grow_top hm c ls hc heq

end IxCC.X86.Exe.Cells
