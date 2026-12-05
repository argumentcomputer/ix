import IxCCAiur.Compression.Refine.Mmcs.Level
import Ix.Cert.MultiStarkSource.Obs.MLib

/-! # The batched MMCS check against the mirror (`Refine.Mmcs.Verify`)

* `frontier_leaves_refines`: `Mmcs::frontier_leaves` is `CompressWrapPure.frontierLeaves`,
  which accepts;
* `mmcs_verify_multi_refines`: `Mmcs::mmcs_verify_multi` returns the field element of
  `mmcsVerifyMulti`.

**Side conditions.**
* `LeavesOk indices rows`: every query index is a list of bits (`ValidBits`) shorter than `64`,
  so that the deployed field comparisons of indices and of their parents decide the mirror's
  natural ones; every query's rows are within the leaf hash contract's size (`LeafNative`).
* `ListsCanon rows indices proof`: the numbers of queries (rows and indices) and of proof
  digests are canonical. The deployed function compares list lengths in the field
  (`Lists::length(rows) - Lists::length(indices)` is zero, `Lists::length(rest) = 0`,
  `Lists::length(no_more) = 0`); the mirror compares them as naturals. The fold leaves a suffix
  of the proof and at most as many nodes as queries (`frontierFold_len`, `frontierLeaves_len`),
  so these three bounds cover every length the deployed function tests. -/

set_option autoImplicit false

namespace Refine.Mmcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Aiur.Library.List (RepList)
open MultiStarkSource.Aggregate (W)

/-! ## `Lists::length` -/

theorem length_obs {α : Type} {t : Generic.Ty} {R : Heap F → α → SourceValue F → Prop} :
    ∀ (xs : List α) {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W (Instance.mk "Lists::length" [t]).symbol [l] h r h' cs →
    RepList (Instance.mk "Lists::Node" [t]).symbol R h xs l →
    r = .field (xs.length : F) ∧ h' = h
  | [], l, r, h, h', cs, ev, hl => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::length».obs ev with ⟨ld, rfl, rfl, -⟩ |
      ⟨w, rest, x, m, cs', ld, ev', rfl, op, -⟩
    · simp
    · rcases repList_inv hl ld with ⟨-, he⟩ | ⟨_, _, _, _, he, -⟩
      · ctor_absurd he
      · cases he
  | z :: zs, l, r, h, h', cs, ev, hl => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::length».obs ev with ⟨ld, rfl, rfl, -⟩ |
      ⟨w, rest, x, m, cs', ld, ev', rfl, op, -⟩
    · rcases repList_inv hl ld with ⟨he, -⟩ | ⟨_, _, _, _, -, he, -⟩
      · cases he
      · ctor_absurd he
    · rcases repList_inv hl ld with ⟨-, he⟩ | ⟨y, ys, hv, tp, he, hw, -, hys⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hw
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨rfl, rfl⟩ := length_obs zs ev' hys
      simp only [evalBinOp, Except.ok.injEq] at op
      subst op
      simp

theorem rows3L_length : ∀ q : U64List3, (rows3L q).length = u64List3Len q
  | .nil => by simp [rows3L, u64List3Len]
  | .cons _ q => by simp [rows3L, u64List3Len, rows3L_length q]; omega

theorem bitssL_length : ∀ q : BitListList, (bitssL q).length = bitListListLen q
  | .nil => by simp [bitssL, bitListListLen]
  | .cons _ q => by simp [bitssL, bitListListLen, bitssL_length q]; omega

theorem digsL_length : ∀ q : DigestBytesList, (digsL q).length = digestBytesListLen q
  | .nil => by simp [digsL, digestBytesListLen]
  | .cons _ q => by simp [digsL, digestBytesListLen, digsL_length q]; omega

theorem nodesL_length : ∀ q : FrontierList, (nodesL q).length = frontierLen q
  | .nil => by simp [nodesL, frontierLen_nil]
  | .cons _ q => by simp [nodesL, frontierLen_cons, nodesL_length q]

abbrev rows3T : Generic.Ty :=
  (Generic.Ty.named "Lists::Node" [(Generic.Ty.named "Lists::Node" [Generic.Ty.array .field 8]).ptr]).ptr
abbrev bitsT : Generic.Ty := (Generic.Ty.named "Lists::Node" [.field]).ptr
abbrev digestT : Generic.Ty := (Generic.Ty.array (Generic.Ty.array .field 8) 4).ptr
abbrev nodeT : Generic.Ty := Generic.Ty.named "Pcs::FrontierNode" []

theorem length_rows3 {q : U64List3} {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&Lists::Node<&Lists::Node<[Field; 8]>>>»
      [l] h r h' cs)
    (hl : RepU64List3 h q l) : r = .field (u64List3Len q : F) ∧ h' = h := by
  rw [show MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&Lists::Node<&Lists::Node<[Field; 8]>>>» =
    (Instance.mk "Lists::length" [rows3T]).symbol by decide +kernel] at ev
  have hl' : RepList (Instance.mk "Lists::Node" [rows3T]).symbol RepU64ListList h (rows3L q) l := by
    rw [show (Instance.mk "Lists::Node" [rows3T]).symbol = rows3NodeEnum by decide +kernel]
    exact hl
  rw [← rows3L_length]
  exact length_obs _ ev hl'

theorem length_bitss {q : BitListList} {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&Lists::Node<Field>>»
      [l] h r h' cs)
    (hl : RepBitListList h q l) : r = .field (bitListListLen q : F) ∧ h' = h := by
  rw [show MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&Lists::Node<Field>>» =
    (Instance.mk "Lists::length" [bitsT]).symbol by decide +kernel] at ev
  have hl' : RepList (Instance.mk "Lists::Node" [bitsT]).symbol RepBitList h (bitssL q) l := by
    rw [show (Instance.mk "Lists::Node" [bitsT]).symbol = bitsNodeEnum by decide +kernel]
    exact hl
  rw [← bitssL_length]
  exact length_obs _ ev hl'

theorem length_digests {q : DigestBytesList} {l r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&[[Field; 8]; 4]>»
      [l] h r h' cs)
    (hl : RepDigestList h q l) : r = .field (digestBytesListLen q : F) ∧ h' = h := by
  rw [show MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&[[Field; 8]; 4]>» =
    (Instance.mk "Lists::length" [digestT]).symbol by decide +kernel] at ev
  have hl' : RepList (Instance.mk "Lists::Node" [digestT]).symbol RepDigestP h (digsL q) l := by
    rw [show (Instance.mk "Lists::Node" [digestT]).symbol = digestNodeEnum by decide +kernel]
    exact hl
  rw [← digsL_length]
  exact length_obs _ ev hl'

theorem length_frontier {q : FrontierList} {l r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<Pcs::FrontierNode>»
      [l] h r h' cs)
    (hl : RepFrontier h q l) : r = .field (frontierLen q : F) ∧ h' = h := by
  rw [show MultiStarkSource.Aggregate.Obs.Names.«Lists::length<Pcs::FrontierNode>» =
    (Instance.mk "Lists::length" [nodeT]).symbol by decide +kernel] at ev
  have hl' : RepList (Instance.mk "Lists::Node" [nodeT]).symbol RepNode h (nodesL q) l := by
    rw [show (Instance.mk "Lists::Node" [nodeT]).symbol = frontierNodeEnum by decide +kernel]
    exact hl
  rw [← nodesL_length]
  exact length_obs _ ev hl'

/-- A canonical length that is zero in the field is zero. -/
theorem len_zero {n : Nat} (hn : Canon n) (e : (.field (n : F) : SourceValue F) = .field 0) :
    n = 0 :=
  natCast_inj hn canon_zero (by simpa using Value.field.inj e)

/-! ## The mirror's lengths -/

theorem frontierMergeFuel_len : ∀ (fuel : Nat) (xs ys : FrontierList),
    frontierLen (frontierMergeFuel fuel xs ys).nodes ≤ frontierLen xs + frontierLen ys
  | 0, xs, ys => by simp [frontierMergeFuel]
  | _ + 1, .nil, ys => by simp [frontierMergeFuel, frontierLen_nil]
  | _ + 1, .cons _ _, .nil => by simp [frontierMergeFuel, frontierLen_nil]
  | f + 1, .cons x xr, .cons y yr => by
    have h1 := frontierMergeFuel_len f xr (.cons y yr)
    have h2 := frontierMergeFuel_len f xr yr
    have h3 := frontierMergeFuel_len f (.cons x xr) yr
    simp only [frontierLen_cons] at h1 h2 h3
    simp only [frontierMergeFuel]
    split_ifs <;> simp only [frontierLen_cons] <;> omega

theorem frontierSortFuel_len : ∀ (fuel : Nat) (xs : FrontierList),
    frontierLen (frontierSortFuel fuel xs).nodes ≤ frontierLen xs
  | 0, xs => by simp [frontierSortFuel]
  | _ + 1, .nil => by simp [frontierSortFuel]
  | _ + 1, .cons _ .nil => by simp [frontierSortFuel]
  | f + 1, .cons x (.cons y t) => by
    have hs := frontierSplit_len (.cons x (.cons y t))
    have hl := frontierSortFuel_len f (frontierSplit (.cons x (.cons y t))).left
    have hr := frontierSortFuel_len f (frontierSplit (.cons x (.cons y t))).right
    have hm := frontierMergeFuel_len
      (frontierLen (frontierSortFuel f (frontierSplit (.cons x (.cons y t))).left).nodes +
        frontierLen (frontierSortFuel f (frontierSplit (.cons x (.cons y t))).right).nodes + 1)
      (frontierSortFuel f (frontierSplit (.cons x (.cons y t))).left).nodes
      (frontierSortFuel f (frontierSplit (.cons x (.cons y t))).right).nodes
    simp only [frontierSortFuel]
    omega

theorem frontierLevelFuel_len : ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList)
    (lhs : NatList) (nl : Nat),
    frontierLen (frontierLevelFuel fuel nodes proof lhs nl).nodes ≤ frontierLen nodes ∧
      digestBytesListLen (frontierLevelFuel fuel nodes proof lhs nl).proof ≤
        digestBytesListLen proof
  | 0, nodes, proof, lhs, nl => by simp [frontierLevelFuel]
  | _ + 1, .nil, proof, lhs, nl => by simp [frontierLevelFuel, frontierLen_nil]
  | f + 1, .cons a rest, proof, lhs, nl => by
    obtain ⟨ai, abits, ar, ad⟩ := a
    cases abits with
    | nil => simp [frontierLevelFuel, frontierLen_nil]
    | cons abit apb =>
      cases rest with
      | nil =>
        cases proof with
        | nil => simp [frontierLevelFuel, frontierLen_nil]
        | cons s ps =>
          simp only [frontierLevelFuel, frontierLen_cons, frontierLen_nil]
          rw [digestBytesListLen]
          omega
      | cons b brest =>
        obtain ⟨bi, bbits, br, bd⟩ := b
        cases bbits with
        | nil => simp [frontierLevelFuel, frontierLen_nil]
        | cons bbit bpb =>
          have i1 := frontierLevelFuel_len f brest proof lhs nl
          by_cases hpe : bitsToNum apb = bitsToNum bpb
          · have hpe' : (bitsToNum apb == bitsToNum bpb) = true := by simpa using hpe
            simp only [frontierLevelFuel, hpe', ↓reduceIte, frontierLen_cons]
            omega
          · have hpe' : (bitsToNum apb == bitsToNum bpb) = false := by simpa using hpe
            cases proof with
            | nil =>
              simp only [frontierLevelFuel, hpe', Bool.false_eq_true, ↓reduceIte, frontierLen_nil]
              omega
            | cons s ps =>
              have i2 := frontierLevelFuel_len f (.cons ⟨bi, .cons bbit bpb, br, bd⟩ brest) ps lhs nl
              simp only [frontierLevelFuel, hpe', Bool.false_eq_true, ↓reduceIte, frontierLen_cons]
              rw [digestBytesListLen]
              simp only [frontierLen_cons] at i2
              omega

theorem frontierFold_len : ∀ (levels : Nat) (nodes : FrontierList) (proof : DigestBytesList)
    (lhs : NatList),
    frontierLen (frontierFold nodes proof lhs levels).nodes ≤ frontierLen nodes ∧
      digestBytesListLen (frontierFold nodes proof lhs levels).proof ≤ digestBytesListLen proof
  | 0, nodes, proof, lhs => by simp [frontierFold]
  | k + 1, nodes, proof, lhs => by
    have hl := frontierLevelFuel_len (frontierLen nodes + 1) nodes proof lhs k
    have ih := frontierFold_len k (frontierLevelFuel (frontierLen nodes + 1) nodes proof lhs k).nodes
      (frontierLevelFuel (frontierLen nodes + 1) nodes proof lhs k).proof lhs
    simp only [frontierFold]
    split
    · simp [frontierLen_nil, digestBytesListLen]
    · exact ⟨ih.1.trans hl.1, ih.2.trans hl.2⟩

theorem frontierLeaves_len : ∀ (indices : BitListList) (rows : U64List3) (lhs : NatList)
    (lm : Nat), frontierLen (frontierLeaves indices rows lhs lm).nodes ≤ bitListListLen indices
  | .nil, rows, _, _ => by cases rows <;> simp [frontierLeaves, frontierLen_nil]
  | .cons _ _, .nil, _, _ => by simp [frontierLeaves, frontierLen_nil]
  | .cons b ir, .cons r rr, lhs, lm => by
    have := frontierLeaves_len ir rr lhs lm
    simp only [frontierLeaves, frontierLen_cons]
    rw [bitListListLen]
    omega

/-! ## `Mmcs::frontier_leaves` -/

/-- **The leaves' side condition**: every query index is a list of bits shorter than `64`, and
every query's rows are within the leaf hash contract's size. -/
abbrev LeavesOk (indices : BitListList) (rows : U64List3) : Prop :=
  (∀ bits ∈ bitssL indices, CompressWrapSpec.ValidBits bits ∧ bitListLen bits < 64) ∧
    ∀ q ∈ rows3L rows, LeafNative q

theorem frontier_leaves_obs : ∀ (indices : BitListList) {rows : U64List3} {lhs : NatList}
    {lm : Nat} {ip rp lp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBitListList h indices ip → RepU64List3 h rows rp → RepNatList h lhs lp → Canon lm →
    Canon (u64List3Len rows) → LeavesOk indices rows →
    ObsFn W "Mmcs::frontier_leaves" [ip, rp, lp, natV lm] h r h' cs →
    Heap.Extends h h' ∧ (frontierLeaves indices rows lhs lm).ok = 1 ∧
      RepFrontier h' (frontierLeaves indices rows lhs lm).nodes r
  | indices, rows, lhs, lm, ip, rp, lp, r, h, h', cs, hi, hr, hl, hlm, hlen, ok, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Mmcs::frontier_leaves».obs ev with
      ⟨v, m, cs1, ld, evl, hv, hres, hh, -⟩ |
      ⟨bits, irest, rr, rrest, d, m1, cs1, vt, vi, m2, cs2, m3, cs3, ldi, ldr, evh, hres, hh, evb,
        evrec, -⟩
    · -- no index left: no rows either
      have hin : indices = .nil := by
        rcases repList_inv hi ld with ⟨he, -⟩ | ⟨_, _, _, _, -, he, -⟩
        · cases indices with
          | nil => rfl
          | cons _ _ => simp [bitssL] at he
        · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := length_rows3 evl hr
      have hz := len_zero hlen hv
      have hrn : rows = .nil := by
        cases rows with
        | nil => rfl
        | cons _ _ => rw [u64List3Len] at hz; omega
      subst hin hrn hres hh
      exact ⟨ext, by simp [frontierLeaves], by simpa [frontierLeaves] using repFrontier_nil _⟩
    · -- one more query
      rcases repList_inv hi ldi with ⟨-, he⟩ | ⟨bs, bss, bv, btp, hbe, hbw, hbits, hbss⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hbw
      rcases repList_inv hr ldr with ⟨-, he⟩ | ⟨q, qs, qv, qtp, hqe, hqw, hq, hqs⟩
      · ctor_absurd he
      obtain ⟨rfl, rfl⟩ := cons_inj hqw
      cases indices with
      | nil => simp [bitssL] at hbe
      | cons bits0 ir =>
      cases rows with
      | nil => simp [rows3L] at hqe
      | cons q0 rr0 =>
      simp only [bitssL, List.cons.injEq] at hbe
      simp only [rows3L, List.cons.injEq] at hqe
      obtain ⟨rfl, rfl⟩ := hbe
      obtain ⟨rfl, rfl⟩ := hqe
      obtain ⟨⟨vb, lb⟩, okr⟩ : (CompressWrapSpec.ValidBits bits0 ∧ bitListLen bits0 < 64) ∧
          LeavesOk ir rr0 :=
        ⟨ok.1 bits0 (by simp [bitssL]), fun b hb => ok.1 b (by simp [bitssL, hb]),
          fun x hx => ok.2 x (by simp [rows3L, hx])⟩
      have nq : LeafNative q0 := ok.2 q0 (by simp [rows3L])
      obtain ⟨e1, hok, hd⟩ := leaf_hash_at_refines hq hl hlm nq evh.erase
      obtain ⟨rfl, rfl⟩ := bits_to_num_obs bits0 (repBitList_mono e1 hbits) evb
      have hlen' : Canon (u64List3Len rr0) := by
        have := hlen
        unfold Canon at this ⊢
        rw [u64List3Len] at this
        omega
      obtain ⟨e3, tok, ht⟩ := frontier_leaves_obs ir (repBitListList_mono e1 hbss)
        (repU64List3_mono e1 hqs) (repNatList_mono e1 hl) hlm hlen' okr evrec
      subst hres hh
      have hnode : RepNode m3
          { idx := bitsToNum bits0, bits := bits0, rows := q0, digest := (leafHashAt q0 lhs lm).digest }
          (.construct "Pcs::FrontierNode" "Mk" [natV (bitsToNum bits0), bits, rr, d]) :=
        RepNode.mk (canon_bits vb lb) (repBitList_mono (e1.trans e3) hbits) vb lb
          (repU64ListList_mono (e1.trans e3) hq) nq (repDigestP_mono e3 hd)
      refine ⟨ext, ?_, ?_⟩
      · simp only [frontierLeaves, hok, tok, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · simp only [frontierLeaves]
        exact repFrontier_cons hnode ht

/-- **`Mmcs::frontier_leaves(indices, rows, lhs, log_max)`** is the mirror's
`frontierLeaves indices rows lhs log_max`, which accepts. -/
theorem frontier_leaves_refines {indices : BitListList} {rows : U64List3} {lhs : NatList}
    {lm : Nat} {ip rp lp r : SourceValue F} {h h' : Heap F}
    (hi : RepBitListList h indices ip) (hr : RepU64List3 h rows rp) (hl : RepNatList h lhs lp)
    (hlm : Canon lm) (hlen : Canon (u64List3Len rows)) (ok : LeavesOk indices rows)
    (ev : EvalFn W "Mmcs::frontier_leaves" [ip, rp, lp, natV lm] h r h') :
    Heap.Extends h h' ∧ (frontierLeaves indices rows lhs lm).ok = 1 ∧
      RepFrontier h' (frontierLeaves indices rows lhs lm).nodes r := by
  obtain ⟨_, ob⟩ := ev.observe
  exact frontier_leaves_obs indices hi hr hl hlm hlen ok ob

/-! ## `Mmcs::mmcs_verify_multi` -/

/-- **The lengths the deployed check compares in the field are canonical**: the numbers of
queries (rows and indices) and of proof digests. -/
abbrev ListsCanon (rows : U64List3) (indices : BitListList) (proof : DigestBytesList) : Prop :=
  Canon (u64List3Len rows) ∧ Canon (bitListListLen indices) ∧ Canon (digestBytesListLen proof)

/-- **`Mmcs::mmcs_verify_multi(cap, rows, lhs, indices, proof, log_max)`** returns the mirror's
answer `mmcsVerifyMulti cap rows lhs indices proof log_max` (as a field element), and the heap
is extended. -/
theorem mmcs_verify_multi_refines {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {indices : BitListList} {proof : DigestBytesList} {lm : Nat}
    {cp rp lp ip pp r : SourceValue F} {h h' : Heap F}
    (hcap : RepDigestList h cap cp) (hrows : RepU64List3 h rows rp) (hl : RepNatList h lhs lp)
    (hi : RepBitListList h indices ip) (hp : RepDigestList h proof pp) (hlm : Canon lm)
    (ok : LeavesOk indices rows) (lens : ListsCanon rows indices proof)
    (ev : EvalFn W "Mmcs::mmcs_verify_multi" [cp, rp, lp, ip, pp, natV lm] h r h') :
    Heap.Extends h h' ∧ r = natV (mmcsVerifyMulti cap rows lhs indices proof lm) := by
  obtain ⟨cr, ci, cpr⟩ := lens
  have ext := ev.heap_extends
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨vz, m1, cs1, vsub, m2, lr, li, m3, cs2, cs3, vs, m4, cs4, vl, m5, cs5, m6, cs6, roots,
    rest, vrest, m7, cs7, nomore, vnm, m8, cs8, capidx, rbits, rrows, rdig, expected, caprest,
    cs9, evlr, evli, hsub, evz, hz, evleaves, evsort, evfold, evrest, hrest, ldroots, evnm, hnm,
    hcapidx, ldcap, ldcaprest, evdeq, -⟩ := MultiStarkSource.Aggregate.Obs.«Mmcs::mmcs_verify_multi».obs ob
  obtain ⟨rfl, rfl⟩ := length_rows3 evlr hrows
  obtain ⟨rfl, rfl⟩ := length_bitss evli hi
  obtain ⟨hiff, rfl⟩ := is_zero_sub cr ci hsub evz
  have hlen : u64List3Len rows = bitListListLen indices := hiff.mp hz
  obtain ⟨e1, ok1, hlv⟩ := frontier_leaves_refines hi hrows hl hlm cr ok evleaves.erase
  obtain ⟨e2, ok2, hsv⟩ := frontier_sort_refines
    (fuel := frontierLen (frontierLeaves indices rows lhs lm).nodes + 2) (by omega) hlv evsort.erase
  obtain ⟨e3, ok3, np, pp', htp, hnp, hpp⟩ := frontier_fold_refines hlm hsv
    (repDigestList_mono (e1.trans e2) hp) (repNatList_mono (e1.trans e2) hl) evfold.erase
  obtain ⟨rfl, rfl⟩ : roots = np ∧ rest = pp' := by simpa using htp
  -- the bounds of the fold's lengths
  have lf := frontierFold_len lm
    (frontierSortFuel (frontierLen (frontierLeaves indices rows lhs lm).nodes + 2)
      (frontierLeaves indices rows lhs lm).nodes).nodes proof lhs
  have ls := frontierSortFuel_len (frontierLen (frontierLeaves indices rows lhs lm).nodes + 2)
    (frontierLeaves indices rows lhs lm).nodes
  have ll := frontierLeaves_len indices rows lhs lm
  -- no proof digest is left
  obtain ⟨rfl, rfl⟩ := length_digests evrest hpp
  have hpr : digestBytesListLen (frontierFold (frontierSortFuel
      (frontierLen (frontierLeaves indices rows lhs lm).nodes + 2)
      (frontierLeaves indices rows lhs lm).nodes).nodes proof lhs lm).proof = 0 :=
    len_zero (Nat.lt_of_le_of_lt lf.2 cpr) hrest
  -- one root, of index `0`
  obtain ⟨root, nm, hroots, rfl, croot, -, -, -, -, -, hrd, hnmr⟩ := frontier_cons_inv hnp ldroots
  obtain ⟨rfl, rfl⟩ := length_frontier evnm hnmr
  have hnm0 : frontierLen nm = 0 := by
    have hl1 : frontierLen nm < bitListListLen indices + 1 := by
      have := lf.1
      rw [hroots, frontierLen_cons] at this
      omega
    exact len_zero (Nat.lt_of_le_of_lt (by omega : frontierLen nm ≤ bitListListLen indices) ci) hnm
  have hnmn : nm = .nil := by
    cases nm with
    | nil => rfl
    | cons _ _ => rw [frontierLen_cons] at hnm0; omega
  have hidx : root.idx = 0 := natV_inj croot canon_zero (by simpa using hcapidx)
  -- the cap is one digest
  obtain ⟨e, cr', rfl, he, hcr⟩ := digests_cons_inv (repDigestList_mono (((e1.trans e2).trans e3))
    hcap) ldcap
  have hcrn : cr' = .nil := by
    rcases repList_inv hcr ldcaprest with ⟨he', -⟩ | ⟨_, _, _, _, -, he', -⟩
    · cases cr' with
      | nil => rfl
      | cons _ _ => simp [digsL] at he'
    · ctor_absurd he'
  subst hcrn
  obtain ⟨rfl, hr⟩ := digest_eq_refines he hrd evdeq.erase
  refine ⟨ext, ?_⟩
  rw [hr]
  have hprn : (frontierFold (frontierSortFuel
      (frontierLen (frontierLeaves indices rows lhs lm).nodes + 2)
      (frontierLeaves indices rows lhs lm).nodes).nodes proof lhs lm).proof = .nil := by
    revert hpr
    cases (frontierFold (frontierSortFuel
      (frontierLen (frontierLeaves indices rows lhs lm).nodes + 2)
      (frontierLeaves indices rows lhs lm).nodes).nodes proof lhs lm).proof with
    | nil => intro _; rfl
    | cons _ _ => intro e; rw [digestBytesListLen] at e; omega
  have hlen' : (u64List3Len rows != bitListListLen indices) = false := by simpa using hlen
  subst hnmn
  simp only [mmcsVerifyMulti, hlen', ok1, ok2, ok3, hprn, hroots, hidx, Bool.false_eq_true,
    ↓reduceIte, Nat.one_ne_zero, beq_iff_eq, bne_self_eq_false]
