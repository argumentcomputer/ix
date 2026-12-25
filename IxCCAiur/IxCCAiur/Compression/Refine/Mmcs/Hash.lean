import IxCCAiur.Compression.Refine.Mmcs.Rep

/-! # The MMCS hashes against the mirror (`Refine.Mmcs.Hash`)

* `mmcs_compress_refines`: `Mmcs::mmcs_compress` computes `StarkWire.v6MerkleCompress`;
* `select_rows_refines`: `Pcs::select_rows` computes `CompressWrapPure.selectRows`;
* `leaf_hash_at_refines`: `Pcs::leaf_hash_at` computes `CompressWrapPure.leafHashAt`, which
  accepts.

Each goes through the source-level contract (`MultiStarkSource.Aggregate.Mmcs.mmcs_compress_load`,
`LeafHash.select_rows_spec`, `LeafHash.leaf_hash_at_spec`), which names a CertiFRI object, and
the mirror-side equality (`WireBridge.v6MerkleCompress_eq`,
`WireBridge.v6MerkleLeafHashChecked_eq`) naming the same object.

The leaf hash carries the contract's side condition `LeafNative q`: the rows hold fewer than
`2^61` words, so that their bytes stay within BLAKE3's 64-bit length. -/

set_option autoImplicit false

namespace Refine.Mmcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Aiur.Library.List (RepList)
open MultiStarkSource.Aggregate (W)

/-! ## The CertiFRI hashes of the two sides -/

theorem v6Hasher_compress (a b : Cryptix.CertiFRI.P3.Digest) :
    WireBridge.v6Hasher.compress a b = Cryptix.CertiFRI.P3.Blake3Domain.merkleCompress.hashPair a b := by
  apply Cryptix.CertiFRI.P3.DomainSep.digest_toBytes_injective
  rw [Ix.Cert.MultiStark.baseHasherSep_compress_eq_pure,
    Ix.Cert.MultiStark.blake3Domain_hashPair_eq_pure]
  rfl

theorem v6Hasher_hashRows (row : Array Cryptix.CertiFRI.P3.Goldilocks) :
    WireBridge.v6Hasher.hashRows row =
      Cryptix.CertiFRI.P3.Blake3Domain.merkleLeaf.hash (Cryptix.CertiFRI.P3.Hashers.rowBytes row) := by
  apply Cryptix.CertiFRI.P3.DomainSep.digest_toBytes_injective
  rw [Ix.Cert.MultiStark.baseHasherSep_hashRows_eq_pure,
    Ix.Cert.MultiStark.blake3Domain_deriveKey_hash_eq_pure _ _ rfl]
  rfl

/-! ## `Mmcs::mmcs_compress` -/

/-- **`Mmcs::mmcs_compress(ap, bp)`** on pointers to the digests `a` and `b` returns a pointer
to `v6MerkleCompress a b`, in an extension of the heap. -/
theorem mmcs_compress_refines {a b : DigestBytes} {ap bp r : SourceValue F} {h h' : Heap F}
    (ha : RepDigestP h a ap) (hb : RepDigestP h b bp)
    (ev : EvalFn W "Mmcs::mmcs_compress" [ap, bp] h r h') :
    Heap.Extends h h' ∧ RepDigestP h' (v6MerkleCompress a b) r := by
  obtain ⟨ext, hl⟩ := MultiStarkSource.Aggregate.Mmcs.mmcs_compress_load ev ha.load hb.load
  refine ⟨ext, ?_⟩
  rw [WireBridge.v6MerkleCompress_eq, v6Hasher_compress]
  exact repDigestP_of_load hl

/-! ## Rows back from the contracts -/

/-- The words of mirror rows are checked bytes. -/
def RowsOk (q : U64ListList) : Prop := ∀ r ∈ q.toL, ∀ x ∈ r.toL, U64Ok x

theorem rowsOk_of_rep' {h : Heap F} :
    ∀ {xs : List U64Bytes} {v : SourceValue F}, RepList u64NodeEnum RepU64 h xs v →
      ∀ x ∈ xs, U64Ok x
  | _, _, .nil _ => by simp
  | _, _, .cons _ ⟨_, hx⟩ rest => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact rowsOk_of_rep' rest y hy

theorem rowsOk_of_rep'' {h : Heap F} :
    ∀ {xs : List U64List} {v : SourceValue F}, RepList u64ListNodeEnum RepU64List h xs v →
      ∀ r ∈ xs, ∀ x ∈ r.toL, U64Ok x
  | _, _, .nil _ => by simp
  | _, _, .cons _ hr rest => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact rowsOk_of_rep' hr
    · exact rowsOk_of_rep'' rest y hy

theorem rowsOk_of_rep {h : Heap F} {q : U64ListList} {v : SourceValue F}
    (r : RepU64ListList h q v) : RowsOk q :=
  rowsOk_of_rep'' r

theorem wordU_inj {x y : U64Bytes} (hx : U64Ok x) (hy : U64Ok y) (e : wordU x = wordU y) :
    x = y := by
  have e' := congrArg UInt64.toNat e
  rw [wordU_toNat hx, wordU_toNat hy] at e'
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := y
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hx
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hy
  simp only [WireBridge.u64Val] at e' a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
  simp only [U64Bytes.mk.injEq]
  omega

theorem rep_of_elemList {h : Heap F} :
    ∀ (xs : List U64Bytes) {v : SourceValue F}, (∀ x ∈ xs, U64Ok x) →
      MultiStarkSource.Aggregate.Rows.ElemList h (xs.map wordU) v →
        RepList u64NodeEnum RepU64 h xs v
  | [], v, _, e => by
    cases e with
    | nil cell =>
      rw [← elemNode_eq] at cell ⊢
      exact .nil cell
  | x :: xs, v, ok, e => by
    cases e with
    | cons cell rest =>
      have ih := rep_of_elemList xs (fun y hy => ok y (by simp [hy])) rest
      have hx := ok x (by simp)
      rw [← elemNode_eq, ← u64V_eq_u64v hx] at cell
      rw [← elemNode_eq]
      exact .cons cell ⟨rfl, hx⟩ ih

theorem rep_of_rowList {h : Heap F} :
    ∀ (xs : List U64List) {v : SourceValue F}, (∀ r ∈ xs, ∀ x ∈ r.toL, U64Ok x) →
      MultiStarkSource.Aggregate.Rows.RowList h (xs.map rowU) v →
        RepList u64ListNodeEnum RepU64List h xs v
  | [], v, _, e => by
    cases e with
    | nil cell =>
      rw [← rowNode_eq] at cell ⊢
      exact .nil cell
  | x :: xs, v, ok, e => by
    cases e with
    | cons cell row rest =>
      have ih := rep_of_rowList xs (fun y hy => ok y (by simp [hy])) rest
      have hr := rep_of_elemList x.toL (ok x (by simp)) row
      rw [← rowNode_eq] at cell ⊢
      exact .cons cell hr ih

/-! ## `Pcs::select_rows` -/

/-- The mirror's naturals are canonical. -/
def NatsCanon (l : NatList) : Prop := ∀ n ∈ l.toL, Canon n

theorem natsCanon_of_rep' {h : Heap F} :
    ∀ {xs : List Nat} {v : SourceValue F}, RepList fieldNodeEnum RepNat h xs v →
      ∀ n ∈ xs, Canon n
  | _, _, .nil _ => by simp
  | _, _, .cons _ ⟨_, hx⟩ rest => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact natsCanon_of_rep' rest y hy

theorem natsCanon_of_rep {h : Heap F} {l : NatList} {v : SourceValue F}
    (r : RepNatList h l v) : NatsCanon l :=
  natsCanon_of_rep' r

theorem rowU_eq_nil {r : U64List} : rowU r = [] ↔ r = .nil := by
  cases r <;> simp [rowU, U64List.toL]

/-- The mirror's row selection, read on machine words, is the contract's. -/
theorem rowsU_selectRows {t : Nat} (ht : Canon t) :
    ∀ (q : U64ListList) (lhs : NatList), NatsCanon lhs →
      rowsU (selectRows q lhs t) =
        MultiStarkSource.Aggregate.LeafHash.selectRows (t : F) (rowsU q) (fieldsF lhs)
  | .nil, lhs, _ => by
    cases lhs <;> simp [selectRows, rowsU, fieldsF, U64ListList.toL, NatList.toL,
      MultiStarkSource.Aggregate.LeafHash.selectRows]
  | .cons r rs, .nil, _ => by
    simp [selectRows, rowsU, fieldsF, U64ListList.toL, NatList.toL,
      MultiStarkSource.Aggregate.LeafHash.selectRows]
  | .cons r rs, .cons l ls, hc => by
    have hl : Canon l := hc l (by simp [NatList.toL])
    have ih := rowsU_selectRows ht rs ls (fun n hn => hc n (by simp [NatList.toL, hn]))
    have hiff : ((l : F) = (t : F)) ↔ l = t :=
      ⟨natCast_inj hl ht, fun e => by rw [e]⟩
    simp only [rowsU, fieldsF, U64ListList.toL, NatList.toL, List.map_cons,
      MultiStarkSource.Aggregate.LeafHash.selectRows] at ih ⊢
    simp only [selectRows]
    by_cases hlt : l = t
    · subst hlt
      cases r with
      | nil => simp [ih, rowU, U64List.toL]
      | cons x xs =>
        simp only [beq_self_eq_true, ↓reduceIte, U64ListList.toL, List.map_cons, ih]
        simp [rowU, U64List.toL]
    · have hne : (l == t) = false := by simpa using hlt
      have hne' : ¬ ((l : F) = (t : F)) := fun e => hlt (hiff.mp e)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, ih, hne', false_and]

/-- **`Pcs::select_rows(rows, lhs, target)`** returns the rows `selectRows q lhs t`, in an
extension of the heap. -/
theorem select_rows_refines {q : U64ListList} {lhs : NatList} {t : Nat}
    {rp lp r : SourceValue F} {h h' : Heap F}
    (hq : RepU64ListList h q rp) (hl : RepNatList h lhs lp) (ht : Canon t)
    (ev : EvalFn W "Pcs::select_rows" [rp, lp, natV t] h r h') :
    Heap.Extends h h' ∧ RepU64ListList h' (selectRows q lhs t) r := by
  obtain ⟨ext, hsel⟩ :=
    MultiStarkSource.Aggregate.LeafHash.select_rows_spec ev (rowList_of_rep hq) (fList_of_rep hl)
  rw [← rowsU_selectRows ht q lhs (natsCanon_of_rep hl)] at hsel
  refine ⟨ext, rep_of_rowList _ ?_ hsel⟩
  intro row hrow x hx
  exact rowsOk_of_rep hq row (selectRows_mem hrow) x hx
where
  selectRows_mem {row : U64List} : ∀ {q : U64ListList} {lhs : NatList},
      row ∈ (selectRows q lhs t).toL → row ∈ q.toL := by
    intro q
    induction q with
    | nil => intro lhs hm; cases lhs <;> simp [selectRows, U64ListList.toL] at hm
    | cons r rs ih =>
      intro lhs hm
      cases lhs with
      | nil => simp [selectRows, U64ListList.toL] at hm
      | cons l ls =>
        simp only [selectRows] at hm
        simp only [U64ListList.toL, List.mem_cons]
        split at hm
        · split at hm
          · exact .inr (ih hm)
          · simp only [U64ListList.toL, List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact .inl rfl
            · exact .inr (ih hm)
        · exact .inr (ih hm)

/-! ## `Pcs::leaf_hash_at` -/


theorem lrel_of_map {xs : List U64Bytes} {gs : List Cryptix.CertiFRI.P3.Goldilocks}
    (ok : ∀ x ∈ xs, U64Ok x) (e : gs.map (·.val) = xs.map wordU) :
    WireBridge.LRel WireBridge.WRel xs gs := by
  induction xs generalizing gs with
  | nil =>
    cases gs with
    | nil => trivial
    | cons _ _ => simp at e
  | cons x xs ih =>
    cases gs with
    | nil => simp at e
    | cons g gs =>
      simp only [List.map_cons, List.cons.injEq] at e
      have hx := ok x (by simp)
      refine ⟨⟨hx, ?_⟩, ih (fun y hy => ok y (by simp [hy])) e.2⟩
      show WireBridge.u64Val x = g.val.toNat
      rw [e.1, wordU_toNat hx]

theorem flatWords_map (q : U64ListList) :
    (WireBridge.flatWords q).map wordU = (rowsU q).flatten := by
  induction q with
  | nil => rfl
  | cons r rs ih =>
    simp only [WireBridge.flatWords, WireBridge.u64ListListToList, List.flatMap_cons,
      List.map_append, rowsU, U64ListList.toL, List.map_cons, List.flatten_cons] at ih ⊢
    rw [← ih]
    congr 1
    simp only [rowU]
    congr 1
    induction r with
    | nil => rfl
    | cons x xs ihr => simp [WireBridge.u64ListToList, U64List.toL, ihr]

theorem mem_flatWords {q : U64ListList} {x : U64Bytes} (hx : x ∈ WireBridge.flatWords q) :
    ∃ r ∈ q.toL, x ∈ r.toL := by
  induction q with
  | nil => simp [WireBridge.flatWords, WireBridge.u64ListListToList] at hx
  | cons r rs ih =>
    simp only [WireBridge.flatWords, WireBridge.u64ListListToList, List.flatMap_cons,
      List.mem_append] at hx
    rcases hx with hx | hx
    · refine ⟨r, by simp [U64ListList.toL], ?_⟩
      clear ih
      induction r with
      | nil => simp [WireBridge.u64ListToList] at hx
      | cons y ys ihr =>
        simp only [WireBridge.u64ListToList, List.mem_cons] at hx
        simp only [U64List.toL, List.mem_cons]
        rcases hx with rfl | hx
        · exact .inl rfl
        · exact .inr (ihr hx)
    · obtain ⟨r', hr', hx'⟩ := ih hx
      exact ⟨r', by simp [U64ListList.toL, hr'], hx'⟩

/-- **`Pcs::leaf_hash_at(rows, lhs, target)`** on rows of fewer than `2^61` words: the mirror's
`leafHashAt` accepts, and the result points to its digest, in an extension of the heap. -/
theorem leaf_hash_at_refines {q : U64ListList} {lhs : NatList} {t : Nat}
    {rp lp r : SourceValue F} {h h' : Heap F}
    (hq : RepU64ListList h q rp) (hl : RepNatList h lhs lp) (ht : Canon t)
    (native : LeafNative q)
    (ev : EvalFn W "Pcs::leaf_hash_at" [rp, lp, natV t] h r h') :
    Heap.Extends h h' ∧ (leafHashAt q lhs t).ok = 1 ∧
      RepDigestP h' (leafHashAt q lhs t).digest r := by
  obtain ⟨ext, gs, hgs, hload⟩ :=
    MultiStarkSource.Aggregate.LeafHash.leaf_hash_at_spec ev (rowList_of_rep hq)
      (fList_of_rep hl) native
  rw [← rowsU_selectRows ht q lhs (natsCanon_of_rep hl)] at hgs
  have okq := rowsOk_of_rep hq
  have oksel : ∀ x ∈ WireBridge.flatWords (selectRows q lhs t), U64Ok x := by
    intro x hx
    obtain ⟨row, hrow, hx⟩ := mem_flatWords hx
    exact okq row (select_rows_refines.selectRows_mem hrow) x hx
  have hmap : gs.flatten.map (·.val) = (WireBridge.flatWords (selectRows q lhs t)).map wordU := by
    rw [flatWords_map, ← hgs, List.map_flatten]
  have hrel := lrel_of_map oksel hmap
  have hlen : 8 * gs.flatten.length ≤ 1024 * 2 ^ 64 := by
    have := congrArg List.length hmap
    simp only [List.length_map] at this
    have hle : (WireBridge.flatWords (selectRows q lhs t)).length ≤ (rowsU q).flatten.length := by
      rw [← List.length_map (f := wordU), flatWords_map,
        rowsU_selectRows ht q lhs (natsCanon_of_rep hl)]
      exact MultiStarkSource.Aggregate.LeafHash.selectRows_flatten_length _ _ _
    unfold LeafNative at native
    omega
  obtain ⟨hok, hdig⟩ := WireBridge.v6MerkleLeafHashChecked_eq hrel hlen
  refine ⟨ext, hok, ?_⟩
  show RepDigestP h' (v6MerkleLeafHashChecked (selectRows q lhs t)).digest r
  rw [hdig, v6Hasher_hashRows]
  exact repDigestP_of_load hload

end Refine.Mmcs
