import Ix.Cert.MultiStarkSource.Rows
import Ix.Cert.MultiStarkSource.FriFold
import Ix.Cert.MultiStarkSource.Obs.Sampling

set_option autoImplicit false

/-! # The Merkle leaf digest `Pcs::leaf_hash_at`

`Pcs::leaf_hash_at(rows, lhs, target)` is the only caller of `StarkHash::b3_rows` in the
aggregator. It hashes `Pcs::select_rows(rows, lhs, target)`: the rows whose log-height in `lhs` is
`target` and which are nonempty, in order (`selectRows`). The rows it passes to `b3_rows` are
therefore nonempty, the first side condition of `Rows.b3_rows_rowBytes_spec`, and they are a
sublist of `rows`, so the second (fewer than `2^64` bytes) follows from fewer than `2^61` elements
in `rows`.

* `select_rows_spec`: `select_rows` returns a list holding `selectRows target rows lhs`;
* `leaf_hash_at_spec`: the result points to the digest of CertiFRI's
  `Blake3Domain.merkleLeaf.hash` of `Hashers.rowBytes` of the concatenation of the selected
  rows, as Goldilocks elements. -/

namespace MultiStarkSource.Aggregate.LeafHash

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate.Rows (ElemList RowList rowNode elemNode)
open MultiStarkSource.Aggregate.FriFold (FList)
open IxVM.Refinement.Ingress (vecV)

/-- The rows of log-height `t` that are nonempty, in order: the rows `Pcs::select_rows` keeps. -/
def selectRows (t : F) : List (List UInt64) → List F → List (List UInt64)
  | [], _ => []
  | _ :: _, [] => []
  | q :: rs, l :: ls => if l = t ∧ q ≠ [] then q :: selectRows t rs ls else selectRows t rs ls

theorem selectRows_ne_nil (t : F) :
    ∀ (rs : List (List UInt64)) (ls : List F), ∀ q ∈ selectRows t rs ls, q ≠ []
  | [], _ => by simp [selectRows]
  | _ :: _, [] => by simp [selectRows]
  | q :: rs, l :: ls => by
    intro q' hq'
    simp only [selectRows] at hq'
    split at hq'
    · rename_i hc
      rcases List.mem_cons.mp hq' with rfl | hm
      · exact hc.2
      · exact selectRows_ne_nil t rs ls q' hm
    · exact selectRows_ne_nil t rs ls q' hq'

theorem selectRows_sublist (t : F) :
    ∀ (rs : List (List UInt64)) (ls : List F), (selectRows t rs ls).Sublist rs
  | [], _ => by simp [selectRows]
  | _ :: _, [] => by simp [selectRows]
  | q :: rs, l :: ls => by
    simp only [selectRows]
    split
    · exact (selectRows_sublist t rs ls).cons_cons q
    · exact (selectRows_sublist t rs ls).cons q

/-- The selected rows have no more elements than the rows. -/
theorem selectRows_flatten_length (t : F) (rs : List (List UInt64)) (ls : List F) :
    (selectRows t rs ls).flatten.length ≤ rs.flatten.length :=
  ((selectRows_sublist t rs ls).flatten).length_le

theorem sub_eval {a b : F} {v : SourceValue F} (hv : evalBinOp .sub (.field a) (.field b) = .ok v) :
    v = .field (a - b) := by
  have : evalBinOp .sub (.field a : SourceValue F) (.field b) = .ok (.field (a - b)) := rfl
  rw [this] at hv
  exact (Except.ok.inj hv).symm

theorem one_ne_zero_F : (1 : F) ≠ 0 := one_ne_zero

theorem select_rows_obs (t : F) : ∀ (rs : List (List UInt64)) {ls : List F}
    {rp lp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RowList h rs rp → FList h ls lp →
    ObsFn W "Pcs::select_rows" [rp, lp, .field t] h r h' cs →
    Heap.Extends h h' ∧ RowList h' (selectRows t rs ls) r
  | rs, ls, rp, lp, r, h, h', cs, hr, hl, ev => by
    have ext := ev.heap_extends
    rcases Obs.«Pcs::select_rows».obs ev with
      ⟨ld, hres, hh, -⟩ |
      ⟨q, rrest, lh, lrest, m, cs1, v, cs2, ld, ldl, hsub, evz, evr, -⟩ |
      ⟨q, rrest, lh, lrest, z, m, cs1, v, cs2, ld, ldl, hsub, evz, hz, ldq, evr, -⟩ |
      ⟨q, rrest, lh, lrest, z, m, cs1, v, w, rv, m', cs2, ld, ldl, hsub, evz, hz, ldq, hne, hres,
        hh, evr, -⟩
    · rcases hr.inv ld with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · subst hres hh
        exact ⟨ext, .nil (by simp)⟩
      · simp at he
    · rcases hr.inv ld with ⟨-, he⟩ | ⟨row, rows, a, b, rfl, he, hrow, hrows⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases hl.inv ldl with ⟨-, he⟩ | ⟨x, xs, c, rfl, he, hxs⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain rfl := sub_eval hsub
      obtain ⟨hz, rfl⟩ := Keyed.fields_isZero_k' evz
      have hxt : x ≠ t := by
        intro hxt
        subst hxt
        simp only [sub_self, ↓reduceIte, Value.field.injEq] at hz
        exact one_ne_zero_F hz.symm
      obtain ⟨ext1, hsel⟩ := select_rows_obs t rows hrows hxs evr
      refine ⟨ext1, ?_⟩
      simp only [selectRows, hxt, false_and, ↓reduceIte]
      exact hsel
    · rcases hr.inv ld with ⟨-, he⟩ | ⟨row, rows, a, b, rfl, he, hrow, hrows⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases hl.inv ldl with ⟨-, he⟩ | ⟨x, xs, c, rfl, he, hxs⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨-, rfl⟩ := Keyed.fields_isZero_k' ((sub_eval hsub) ▸ evz)
      have hrow0 : row = [] := by
        rcases hrow.inv ldq with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
        · rfl
        · simp at he
      subst hrow0
      obtain ⟨ext1, hsel⟩ := select_rows_obs t rows hrows hxs evr
      refine ⟨ext1, ?_⟩
      simp only [selectRows, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      exact hsel
    · rcases hr.inv ld with ⟨-, he⟩ | ⟨row, rows, a, b, rfl, he, hrow, hrows⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases hl.inv ldl with ⟨-, he⟩ | ⟨x, xs, c, rfl, he, hxs⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain rfl := sub_eval hsub
      obtain ⟨hz', rfl⟩ := Keyed.fields_isZero_k' evz
      have hxt : x = t := by
        by_contra hxt
        simp only [sub_ne_zero.mpr hxt, ↓reduceIte] at hz'
        exact hz hz'
      have hrow0 : row ≠ [] := by
        rintro rfl
        rcases hrow.inv ldq with ⟨-, he⟩ | ⟨_, _, _, he, _⟩
        · exact hne [] rfl he
        · simp at he
      obtain ⟨ext1, hsel⟩ := select_rows_obs t rows hrows hxs evr
      subst hres hh
      refine ⟨ext1.trans (Heap.Extends.snoc _ _), ?_⟩
      simp only [selectRows, hxt, ne_eq, hrow0, not_false_eq_true, and_self, ↓reduceIte]
      exact .cons (by simp) ((hrow.mono ext1).mono (Heap.Extends.snoc _ _))
        (hsel.mono (Heap.Extends.snoc _ _))

/-- **`Pcs::select_rows(rows, lhs, target)`** on lists holding the rows `rs` and their
log-heights `ls` returns a list holding the rows of log-height `target` that are nonempty
(`selectRows`), in an extension of the heap. -/
theorem select_rows_spec {t : F} {rs : List (List UInt64)} {ls : List F}
    {rp lp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::select_rows" [rp, lp, .field t] h r h')
    (hr : RowList h rs rp) (hl : FList h ls lp) :
    Heap.Extends h h' ∧ RowList h' (selectRows t rs ls) r := by
  obtain ⟨_, ob⟩ := ev.observe
  exact select_rows_obs t rs hr hl ob

/-- The bytes of a chaining value determine it as a CertiFRI digest. -/
theorem digestToCV_of_toBytes {d : Cryptix.CertiFRI.P3.Digest} {cv : _root_.Blake3.Pure.CV}
    (hb : d.toBytes = ByteArray.mk (_root_.Blake3.Pure.cvBytes cv).toArray) :
    Ix.Cert.MultiStark.digestToCV d = cv := by
  have h1 := Ix.Cert.MultiStark.digest_toBytes_eq_cvBytes d
  rw [hb] at h1
  exact Aiur.Library.Blake3.cvBytes_inj (Vector.toArray_inj.mp h1.symm)

/-- **`Pcs::leaf_hash_at(rows, lhs, target)`** on lists holding rows `rs` of fewer than `2^61`
elements in all and their log-heights `ls`: the rows of log-height `target` that are nonempty
(`selectRows`) are the canonical words of rows `gs` of Goldilocks elements, and the result points
to the digest of CertiFRI's `Blake3Domain.merkleLeaf.hash` of `Hashers.rowBytes` of the
concatenation of `gs`, in an extension of the heap. -/
theorem leaf_hash_at_spec {t : F} {rs : List (List UInt64)} {ls : List F}
    {rp lp r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::leaf_hash_at" [rp, lp, .field t] h r h')
    (hr : RowList h rs rp) (hl : FList h ls lp) (native : 8 * rs.flatten.length < 2 ^ 64) :
    Heap.Extends h h' ∧ ∃ gs : List (List Cryptix.CertiFRI.P3.Goldilocks),
      gs.map (·.map (·.val)) = selectRows t rs ls ∧
      loadValue h' r = .ok (Mmcs.digV (Ix.Cert.MultiStark.digestToCV
        (Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.hash
          (Cryptix.CertiFRI.P3.Hashers.rowBytes gs.flatten.toArray)))) := by
  have ext := ev.heap_extends
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨dv, m, cs0, cvv, m1, cs1, sel, m2, cs2, hres, hh, evs, evb, evd, -⟩ :=
    Obs.«Pcs::leaf_hash_at».obs ob
  obtain ⟨-, hsel⟩ := select_rows_obs t rs hr hl evs
  have nlen : (Keyed.flatBytes (selectRows t rs ls).flatten).length < 2 ^ 64 := by
    rw [Keyed.flatBytes_length]
    have := selectRows_flatten_length t rs ls
    omega
  obtain ⟨-, gs, hgs, cv, rfl, hcv⟩ :=
    Rows.b3_rows_rowBytes_spec evb.erase hsel (selectRows_ne_nil t rs ls) nlen
  obtain ⟨rfl, rfl⟩ := Mmcs.b3_to_digest_spec evd.erase
  subst hres hh
  refine ⟨ext, gs, hgs, ?_⟩
  rw [digestToCV_of_toBytes hcv]
  exact IxVM.Refinement.Ingress.loadValue_snoc _ _

end MultiStarkSource.Aggregate.LeafHash
