import IxCCAiur.Compression.Refine.Pcs.FriValid
import IxCCAiur.Compression.Refine.Mmcs.Verify

/-! # The MMCS verifier at the PCS's representations (`Refine.Pcs.MmcsBridge`)

The PCS passes the MMCS verifier the proof's data in the representations of `Refine`
(`Rep/Proof.lean`: a digest pointer is a cell holding the digest) and its own bit lists; the
MMCS refinement (`Refine.Mmcs.mmcs_verify_multi_refines`) reads the same values through
`loadValue` (`Refine.Mmcs.RepDigestP`) and its own list instances. The two agree: a pointer
to a cell holding `digestV d` loads `digestV d`, the list instance names coincide, and the
mirror lists' element lists are the same.

`mmcs_verify_multi_pcs`: on the PCS's representations, under the MMCS side conditions
`LeavesOk` and `ListsCanon`, a derivation of `Mmcs::mmcs_verify_multi` returning `1` makes
the mirror's `mmcsVerifyMulti` accept. `leavesOk_of`: the index half of `LeavesOk` from the
shape of sampled query indices (`IndicesShape`, at most `32` bits each), the row half from a
bound on the rows' widths. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## Representations -/

theorem repLinked_imp {α : Type} {E : String} {R S : Heap F → α → SourceValue F → Prop}
    {h : Heap F} (hRS : ∀ {x : α} {v : SourceValue F}, R h x v → S h x v) :
    ∀ {xs : List α} {v : SourceValue F},
      Aiur.Library.List.RepList E R h xs v → Aiur.Library.List.RepList E S h xs v
  | _, _, .nil cell => .nil cell
  | _, _, .cons cell hx rest => .cons cell (hRS hx) (repLinked_imp hRS rest)

theorem repLinked_conv {α : Type} {E E' : String} {R S : Heap F → α → SourceValue F → Prop}
    {h : Heap F} (hE : E = E') (hRS : ∀ {x : α} {v : SourceValue F}, R h x v → S h x v)
    {xs : List α} {v : SourceValue F}
    (r : Aiur.Library.List.RepList E R h xs v) : Aiur.Library.List.RepList E' S h xs v := by
  subst hE
  exact repLinked_imp hRS r

theorem digestP_mmcs {h : Heap F} {d : DigestBytes} {v : SourceValue F} (r : RepDigestP h d v) :
    Refine.Mmcs.RepDigestP h d v := by
  obtain ⟨a, rfl, ha, hd⟩ := r
  refine ⟨?_, hd⟩
  simp [loadValue, ha, digestV_type]

theorem digsL_eq : ∀ ds : DigestBytesList, ds.toL = Refine.Mmcs.digsL ds
  | .nil => rfl
  | .cons d ds => by simp [DigestBytesList.toL, Refine.Mmcs.digsL, digsL_eq ds]

theorem rows3L_eq : ∀ q : U64List3, q.toL = Refine.Mmcs.rows3L q
  | .nil => rfl
  | .cons r rs => by simp [U64List3.toL, Refine.Mmcs.rows3L, rows3L_eq rs]

theorem bitsL_eq_mmcs : ∀ bs : BitList, bitsL bs = Refine.Mmcs.bitsL bs
  | .nil => rfl
  | .cons b bs => by simp [bitsL, Refine.Mmcs.bitsL, bitsL_eq_mmcs bs]

theorem cap_mmcs {h : Heap F} {c : DigestBytesList} {v : SourceValue F} (r : RepMerkleCap h c v) :
    Refine.Mmcs.RepDigestList h c v := by
  unfold RepMerkleCap at r
  unfold Refine.Mmcs.RepDigestList
  rw [← digsL_eq]
  exact repLinked_conv (by decide +kernel) digestP_mmcs r

theorem rows3_mmcs {h : Heap F} {q : U64List3} {v : SourceValue F} (r : RepU64List3 h q v) :
    Refine.Mmcs.RepU64List3 h q v := by
  unfold RepU64List3 at r
  unfold Refine.Mmcs.RepU64List3
  rw [← rows3L_eq]
  exact repLinked_conv (by decide +kernel) id r

theorem bits_mmcs {h : Heap F} {bs : BitList} {v : SourceValue F} (r : RepBitList h bs v) :
    Refine.Mmcs.RepBitList h bs v := by
  unfold RepBitList at r
  unfold Refine.Mmcs.RepBitList
  rw [← bitsL_eq_mmcs]
  exact repLinked_conv (by decide +kernel) id r

theorem bitss_mmcs {h : Heap F} {idx : BitListList} {v : SourceValue F}
    (r : RepBitListList h idx v) : Refine.Mmcs.RepBitListList h idx v := by
  unfold RepBitListList at r
  unfold Refine.Mmcs.RepBitListList
  rw [← bitssL_eq_mmcs]
  exact repLinked_conv (by decide +kernel) bits_mmcs r

/-! ## The verifier's answer -/

theorem digestBytesEq_le (a b : DigestBytes) : digestBytesEq a b ≤ 1 := by
  unfold digestBytesEq; split <;> omega

theorem mmcsVerifyMulti_le (cap : DigestBytesList) (rows : U64List3) (lhs : NatList)
    (idx : BitListList) (proof : DigestBytesList) (lm : Nat) :
    mmcsVerifyMulti cap rows lhs idx proof lm ≤ 1 := by
  unfold mmcsVerifyMulti
  dsimp only []
  repeat' split
  all_goals first | omega | exact digestBytesEq_le _ _

/-- **`Mmcs::mmcs_verify_multi` on the PCS's representations**: a derivation returning `1`
makes the mirror's `mmcsVerifyMulti` accept, under the MMCS side conditions. -/
theorem mmcs_verify_multi_pcs {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {idx : BitListList} {proof : DigestBytesList} {logMax : Nat}
    {vc vr vl vi vp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hc : RepMerkleCap h cap vc) (hr : RepU64List3 h rows vr) (hl : RepNatList h lhs vl)
    (hi : RepBitListList h idx vi) (hp : RepMerkleCap h proof vp) (hlm : Canon logMax)
    (ok : Refine.Mmcs.LeavesOk idx rows) (lens : Refine.Mmcs.ListsCanon rows idx proof)
    (ob : ObsFn W "Mmcs::mmcs_verify_multi" [vc, vr, vl, vi, vp, natV logMax] h r h' cs) :
    Heap.Extends h h' ∧ (r = .field 1 → mmcsVerifyMulti cap rows lhs idx proof logMax = 1) := by
  obtain ⟨ext, hres⟩ := Refine.Mmcs.mmcs_verify_multi_refines (cap_mmcs hc) (rows3_mmcs hr) hl
    (bitss_mmcs hi) (cap_mmcs hp) hlm ok lens ob.erase
  refine ⟨ext, fun h1 => ?_⟩
  rw [hres] at h1
  have hle := mmcsVerifyMulti_le cap rows lhs idx proof logMax
  exact natCast_inj (by unfold Canon p; show _ < 18446744069414584321; omega)
    (by unfold Canon p; show 1 < 18446744069414584321; omega)
    (by simpa [natV] using h1)

/-! ## The side conditions -/

/-- Every row of every query has fewer than `2^61` words. -/
def RowsNarrow (rows : U64List3) : Prop :=
  ∀ q ∈ rows.toL, ∀ row ∈ q.toL, row.toL.length < 2 ^ 61

theorem rowsU_flatten_len : ∀ q : U64ListList,
    (Refine.Mmcs.rowsU q).flatten.length = (q.toL.map (fun row => row.toL.length)).sum
  | .nil => by simp [Refine.Mmcs.rowsU, U64ListList.toL]
  | .cons row rest => by
    have := rowsU_flatten_len rest
    simp only [Refine.Mmcs.rowsU, U64ListList.toL, List.map_cons, List.flatten_cons,
      List.length_append, List.sum_cons, Refine.Mmcs.rowU, List.length_map] at this ⊢
    omega

/-- **The MMCS side conditions** from indices of at most `32` bits and rows per query whose
words fit the leaf hash. -/
theorem leavesOk_of {g : Nat} (hg : g ≤ 32) {idx : BitListList} {rows : U64List3}
    (hs : IndicesShape g idx) (hn : ∀ q ∈ rows.toL, Refine.Mmcs.LeafNative q) :
    Refine.Mmcs.LeavesOk idx rows :=
  ⟨indicesOk_mmcs hg hs, fun q hq => hn q (by rw [rows3L_eq]; exact hq)⟩

/-- A single row of fewer than `2^61` words fits the leaf hash. -/
theorem leafNative_single {row : U64List} (hr : row.toL.length < 2 ^ 61) :
    Refine.Mmcs.LeafNative (.cons row .nil) := by
  unfold Refine.Mmcs.LeafNative
  rw [rowsU_flatten_len]
  simp only [U64ListList.toL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

end Refine.Pcs
