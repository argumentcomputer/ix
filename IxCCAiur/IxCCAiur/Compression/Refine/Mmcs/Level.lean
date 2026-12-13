import IxCCAiur.Compression.Refine.Mmcs.Frontier

/-! # The MMCS frontier's leaves and levels against the mirror (`Refine.Mmcs.Level`)

* `frontier_leaves_refines`: `Mmcs::frontier_leaves` is `CompressWrapPure.frontierLeaves`,
  which accepts;
* `frontier_level_refines`: `Mmcs::frontier_level` is `frontierLevelFuel fuel` for every
  `fuel ≥ len nodes + 1`, which accepts;
* `frontier_fold_refines`: `Mmcs::frontier_fold` is `frontierFold`, which accepts.

**Fuel.** Every step of `frontierLevelFuel` consumes at least one node and the last step one more
unit, so `len nodes + 1` suffices; `frontierFold` passes exactly that. `frontierFold` itself
recurses structurally on the number of levels, which the deployed function counts down in the
field (`levels` canonical).

**Side conditions** (on `frontier_leaves`, from where the indices and rows come):
`LeavesOk indices rows`: every index is a list of bits (`ValidBits`) shorter than `64`, so its
value and every parent's value are canonical; every query's rows are within the leaf hash
contract's size (`LeafNative`). And `Canon (u64List3Len rows)`: the deployed function checks
`Lists::length(rows) = 0` in the field when the indices run out. -/

set_option autoImplicit false

namespace Refine.Mmcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Aiur.Library.List (RepList)
open MultiStarkSource.Aggregate (W)

/-! ## Inversions -/

theorem bits_cons_inv {h : Heap F} {bs : BitList} {p x y : SourceValue F}
    (hb : RepBitList h bs p)
    (hl : loadValue h p = .ok (.construct MultiStarkSource.Aggregate.FriFold.fieldNode "Cons" [x, y])) :
    ∃ b rest, bs = .cons b rest ∧ x = natV b ∧ Canon b ∧ RepBitList h rest y := by
  rcases repList_inv hb hl with ⟨-, he⟩ | ⟨b, bs', hv, tp, he, hw, ⟨rfl, hc⟩, ht⟩
  · ctor_absurd he
  obtain ⟨rfl, rfl⟩ := cons_inj hw
  cases bs with
  | nil => simp [bitsL] at he
  | cons b0 rest =>
    simp only [bitsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨b0, rest, rfl, rfl, hc, ht⟩

theorem frontier_cons_inv {h : Heap F} {nodes : FrontierList} {p ai abits ar ad rest : SourceValue F}
    (hx : RepFrontier h nodes p)
    (hl : loadValue h p = .ok (.construct frontierNodeEnum "Cons"
      [.construct "Pcs::FrontierNode" "Mk" [ai, abits, ar, ad], rest])) :
    ∃ a nodes', nodes = .cons a nodes' ∧ ai = natV a.idx ∧ Canon a.idx ∧
      RepBitList h a.bits abits ∧ CompressWrapSpec.ValidBits a.bits ∧ bitListLen a.bits < 64 ∧
      RepU64ListList h a.rows ar ∧ LeafNative a.rows ∧ RepDigestP h a.digest ad ∧
      RepFrontier h nodes' rest := by
  rcases RepFrontier.inv hx hl with ⟨-, he⟩ | ⟨a, nodes', hv, tp, rfl, hw, hn, ht⟩
  · ctor_absurd he
  obtain ⟨rfl, rfl⟩ := cons_inj hw
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := RepNode.mk_inv hn
  exact ⟨a, nodes', rfl, e1, e2, e3, e4, e5, e6, e7, e8, ht⟩

theorem frontier_nil_inv {h : Heap F} {nodes : FrontierList} {p : SourceValue F}
    (hx : RepFrontier h nodes p)
    (hl : loadValue h p = .ok (.construct frontierNodeEnum "Nil" [])) : nodes = .nil := by
  rcases RepFrontier.inv hx hl with ⟨rfl, -⟩ | ⟨_, _, _, _, -, he, -⟩
  · rfl
  · ctor_absurd he

theorem digests_cons_inv {h : Heap F} {ds : DigestBytesList} {p x y : SourceValue F}
    (hd : RepDigestList h ds p)
    (hl : loadValue h p = .ok (.construct digestNodeEnum "Cons" [x, y])) :
    ∃ d rest, ds = .cons d rest ∧ RepDigestP h d x ∧ RepDigestList h rest y := by
  rcases repList_inv hd hl with ⟨-, he⟩ | ⟨d, ds', hv, tp, he, hw, hx, ht⟩
  · ctor_absurd he
  obtain ⟨rfl, rfl⟩ := cons_inj hw
  cases ds with
  | nil => simp [digsL] at he
  | cons d0 rest =>
    simp only [digsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨d0, rest, rfl, hx, ht⟩

/-- Bits shorter than `64` have a canonical value. -/
theorem canon_bits {bits : BitList} (hv : CompressWrapSpec.ValidBits bits)
    (hl : bitListLen bits < 64) : Canon (bitsToNum bits) := by
  have h1 := WireBridge.bitsToNum_lt hv
  have h2 : 2 ^ bitListLen bits ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  show bitsToNum bits < 18446744069414584321
  omega

theorem bitListLen_cons (b : Nat) (bs : BitList) : bitListLen (.cons b bs) = 1 + bitListLen bs := by
  rw [bitListLen]

/-! ## `Mmcs::frontier_level` -/

theorem frontier_level_le : ∀ (n : Nat) (nodes : FrontierList) (fuel : Nat)
    {proof : DigestBytesList} {lhs : NatList} {nl : Nat}
    {vn vp lp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    frontierLen nodes ≤ n → frontierLen nodes + 1 ≤ fuel →
    RepFrontier h nodes vn → RepDigestList h proof vp → RepNatList h lhs lp → Canon nl →
    ObsFn W "Mmcs::frontier_level" [vn, vp, lp, natV nl] h r h' cs →
    Heap.Extends h h' ∧ (frontierLevelFuel fuel nodes proof lhs nl).ok = 1 ∧
      ∃ np pp, r = .tuple [np, pp] ∧
        RepFrontier h' (frontierLevelFuel fuel nodes proof lhs nl).nodes np ∧
        RepDigestList h' (frontierLevelFuel fuel nodes proof lhs nl).proof pp
  | n, nodes, fuel, proof, lhs, nl, vn, vp, lp, r, h, h', cs, hn, hf, hx, hp, hl, hnl, ev => by
    have ext := ev.heap_extends
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rcases MultiStarkSource.Aggregate.Obs.«Mmcs::frontier_level».obs ev with
      ⟨m0, ld, hr, hm, hh, -⟩ |
      ⟨rest, ai, abits, ar, ad, abit, apb, apv, m1, cs1, brest, bi, bbits, br, bd, bbit, bpb, mq,
        csq, vix, mt, bpv, csn, vdw, mmf, csm, vcl, vwx, mcm, csj, mfy, csmm, vdm, mcy, csy, vep,
        mwj, csp, maf, csq2, tail, p2, mgz, ldn, ldab, evna, ldr, ldbb, evnb, hsub, evz, evsa, evsb,
        evsc, hdw, evc, evi, evr, hr, hgz, hh, -⟩ |
      ⟨rest, ai, abits, ar, ad, abit, apb, apv, m1, cs1, brest, bi, bbits, br, bd, bbit, bpb, zv,
        mq, csq, vix, mt, bpv, csn, sib, prest, vfn, mrf, csl, vfl, mpv, csr, mqf, csy, tail, p2,
        mtq, ldn, ldab, evna, ldr, ldbb, evnb, hsub, evz, hz, ldp, evco, evi, evr, hr, htq, hh, -⟩ |
      ⟨rest, ai, abits, ar, ad, abit, apb, apv, m1, cs1, sib, prest, vhak, mtu, csn, vrm, mbf, csr,
        mg, mo, ldn, ldab, evna, ldr, ldp, evco, evi, hr, hg, ho, hh, -⟩
    · -- no node
      obtain rfl := frontier_nil_inv hx ld
      subst hr hm hh
      refine ⟨ext, by simp [frontierLevelFuel], _, _, rfl, ?_, ?_⟩
      · simpa [frontierLevelFuel] using repFrontier_nil (h := h)
      · simpa [frontierLevelFuel] using repDigestList_mono (Heap.Extends.snoc _ _) hp
    all_goals
      obtain ⟨a, nodes', rfl, rfl, ca, hab, va, la, har, na, had, htx⟩ := frontier_cons_inv hx ldn
      obtain ⟨b0, abr, hbits, rfl, cb0, habr⟩ := bits_cons_inv hab ldab
      rw [hbits] at va la
      obtain ⟨va0, vabr⟩ := va
      rw [bitListLen_cons] at la
      have cpa : Canon (bitsToNum abr) := canon_bits vabr (show bitListLen abr < 64 by omega)
      obtain ⟨rfl, rfl⟩ := bits_to_num_obs abr habr evna
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [frontierLen_cons] at hn; omega⟩
      simp only [frontierLen_cons] at hn hf
    · -- two nodes with one parent: their rows agree below the parent's height, no sibling
      obtain ⟨b, brest', rfl, rfl, cb, hbb, vb, lb, hbr, nb, hbd, htb⟩ := frontier_cons_inv htx ldr
      simp only [frontierLen_cons] at hn hf
      obtain ⟨bb0, bbr, hbbits, rfl, -, hbbr⟩ := bits_cons_inv hbb ldbb
      rw [hbbits] at vb lb
      rw [bitListLen_cons] at lb
      have cpb : Canon (bitsToNum bbr) := canon_bits vb.2 (by omega)
      obtain ⟨rfl, rfl⟩ := bits_to_num_obs bbr hbbr evnb
      obtain ⟨hiff, rfl⟩ := is_zero_sub cpa cpb hsub evz
      have hpe : bitsToNum abr = bitsToNum bbr := hiff.mp rfl
      obtain ⟨e1, sa⟩ := select_rows_le_obs nl hnl a.rows har hl evsa
      obtain ⟨e2, sb⟩ := select_rows_le_obs nl hnl b.rows (repU64ListList_mono e1 hbr)
        (repNatList_mono e1 hl) evsb
      obtain ⟨rfl, hsame, -⟩ := assert_same_claims_obs _ (repU64ListList_mono e2 sa) sb evsc
      obtain ⟨e4, hcmp⟩ := mmcs_compress_refines (repDigestP_mono (e1.trans e2) had)
        (repDigestP_mono (e1.trans e2) hbd) evc.erase
      obtain ⟨e5, hok, hinj⟩ := inject_maybe_refines
        (repU64ListList_mono ((e1.trans e2).trans e4) har)
        (repNatList_mono ((e1.trans e2).trans e4) hl) hnl na hcmp evi.erase
      obtain ⟨e6, tok, np, pp, htp, hnp, hpp⟩ := frontier_level_le n brest' f (by omega) (by omega)
        (repFrontier_mono (((e1.trans e2).trans e4).trans e5) htb)
        (repDigestList_mono (((e1.trans e2).trans e4).trans e5) hp)
        (repNatList_mono (((e1.trans e2).trans e4).trans e5) hl) hnl evr
      obtain ⟨rfl, rfl⟩ : tail = np ∧ p2 = pp := by simpa using htp
      have e126 := ((((e1.trans e2).trans e4).trans e5).trans e6)
      subst hr hh
      have hpe' : (bitsToNum abr == bitsToNum bbr) = true := by simpa using hpe
      have hnode : RepNode maf
          { idx := bitsToNum abr, bits := abr, rows := a.rows,
            digest := (injectMaybe a.rows lhs nl (v6MerkleCompress a.digest b.digest)).digest }
          (.construct "Pcs::FrontierNode" "Mk" [natV (bitsToNum abr), apb, ar, vdm]) :=
        RepNode.mk cpa (repBitList_mono e126 habr) vabr (show bitListLen abr < 64 by omega)
          (repU64ListList_mono e126 har) na (repDigestP_mono e6 hinj)
      rw [hgz] at ext ⊢
      refine ⟨ext, ?_, _, _, rfl, ?_, ?_⟩
      · simp only [frontierLevelFuel, hbits, hbbits, hpe', hsame, hok, tok, ↓reduceIte,
          beq_self_eq_true, Bool.and_self]
      · simp only [frontierLevelFuel, hbits, hbbits, hpe', ↓reduceIte]
        exact repFrontier_cons hnode hnp
      · simp only [frontierLevelFuel, hbits, hbbits, hpe', ↓reduceIte]
        exact repDigestList_mono (Heap.Extends.snoc _ _) hpp
    · -- two nodes with different parents: the first takes a sibling from the proof
      obtain ⟨b, brest', rfl, rfl, cb, hbb, vb, lb, hbr, nb, hbd, htb⟩ := frontier_cons_inv htx ldr
      simp only [frontierLen_cons] at hn hf
      obtain ⟨bb0, bbr, hbbits, rfl, -, hbbr⟩ := bits_cons_inv hbb ldbb
      rw [hbbits] at vb lb
      rw [bitListLen_cons] at lb
      have cpb : Canon (bitsToNum bbr) := canon_bits vb.2 (by omega)
      obtain ⟨rfl, rfl⟩ := bits_to_num_obs bbr hbbr evnb
      obtain ⟨hiff, rfl⟩ := is_zero_sub cpa cpb hsub evz
      have hpe : bitsToNum abr ≠ bitsToNum bbr := fun e => hz (hiff.mpr e)
      obtain ⟨s, prest', rfl, hs, hps⟩ := digests_cons_inv hp ldp
      obtain ⟨e3, hco⟩ := compress_ordered_refines cb0 had hs evco.erase
      obtain ⟨e4, hok, hinj⟩ := inject_maybe_refines (repU64ListList_mono e3 har)
        (repNatList_mono e3 hl) hnl na hco evi.erase
      obtain ⟨e5, tok, np, pp, htp, hnp, hpp⟩ := frontier_level_le n (.cons b brest') f
        (by simp only [frontierLen_cons]; omega) (by simp only [frontierLen_cons]; omega)
        (repFrontier_mono (e3.trans e4) htx) (repDigestList_mono (e3.trans e4) hps)
        (repNatList_mono (e3.trans e4) hl) hnl evr
      obtain ⟨rfl, rfl⟩ : tail = np ∧ p2 = pp := by simpa using htp
      subst hr hh htq
      have hpe' : (bitsToNum abr == bitsToNum bbr) = false := by simpa using hpe
      have hnode : RepNode mqf
          { idx := bitsToNum abr, bits := abr, rows := a.rows,
            digest := (injectMaybe a.rows lhs nl (compressOrdered b0 a.digest s)).digest }
          (.construct "Pcs::FrontierNode" "Mk" [natV (bitsToNum abr), apb, ar, vfn]) :=
        RepNode.mk cpa (repBitList_mono ((e3.trans e4).trans e5) habr) vabr
          (show bitListLen abr < 64 by omega)
          (repU64ListList_mono ((e3.trans e4).trans e5) har) na (repDigestP_mono e5 hinj)
      refine ⟨ext, ?_, _, _, rfl, ?_, ?_⟩
      · simp only [frontierLevelFuel, hbits, hbbits, hpe', hok, tok, ↓reduceIte,
          Bool.false_eq_true, beq_self_eq_true, Bool.and_self]
      · simp only [frontierLevelFuel, hbits, hbbits, hpe', ↓reduceIte, Bool.false_eq_true]
        exact repFrontier_cons hnode hnp
      · simp only [frontierLevelFuel, hbits, hbbits, hpe', ↓reduceIte, Bool.false_eq_true]
        exact repDigestList_mono (Heap.Extends.snoc _ _) hpp
    · -- the last node: it takes a sibling from the proof
      obtain rfl := frontier_nil_inv htx ldr
      obtain ⟨s, prest', rfl, hs, hps⟩ := digests_cons_inv hp ldp
      obtain ⟨e3, hco⟩ := compress_ordered_refines cb0 had hs evco.erase
      obtain ⟨e4, hok, hinj⟩ := inject_maybe_refines (repU64ListList_mono e3 har)
        (repNatList_mono e3 hl) hnl na hco evi.erase
      subst hr hh hg ho
      have e34 := e3.trans e4
      have hnode : RepNode (mtu ++ [.construct frontierNodeEnum "Nil" []])
          { idx := bitsToNum abr, bits := abr, rows := a.rows,
            digest := (injectMaybe a.rows lhs nl (compressOrdered b0 a.digest s)).digest }
          (.construct "Pcs::FrontierNode" "Mk" [natV (bitsToNum abr), apb, ar, vhak]) :=
        RepNode.mk cpa (repBitList_mono (e34.trans (Heap.Extends.snoc _ _)) habr) vabr
          (show bitListLen abr < 64 by omega)
          (repU64ListList_mono (e34.trans (Heap.Extends.snoc _ _)) har) na
          (repDigestP_mono (Heap.Extends.snoc _ _) hinj)
      refine ⟨ext, ?_, _, _, rfl, ?_, ?_⟩
      · simp only [frontierLevelFuel, hbits, hok]
      · simp only [frontierLevelFuel, hbits]
        exact repFrontier_cons hnode (repFrontier_nil mtu)
      · simp only [frontierLevelFuel, hbits]
        exact repDigestList_mono (e34.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))
          hps

/-- **`Mmcs::frontier_level(nodes, proof, lhs, next_lh)`** is one level of the mirror,
`frontierLevelFuel fuel nodes proof lhs next_lh`, for every `fuel` above `len nodes`; the mirror
accepts. -/
theorem frontier_level_refines {nodes : FrontierList} {fuel : Nat} {proof : DigestBytesList}
    {lhs : NatList} {nl : Nat} {vn vp lp r : SourceValue F} {h h' : Heap F}
    (hf : frontierLen nodes + 1 ≤ fuel) (hx : RepFrontier h nodes vn)
    (hp : RepDigestList h proof vp) (hl : RepNatList h lhs lp) (hnl : Canon nl)
    (ev : EvalFn W "Mmcs::frontier_level" [vn, vp, lp, natV nl] h r h') :
    Heap.Extends h h' ∧ (frontierLevelFuel fuel nodes proof lhs nl).ok = 1 ∧
      ∃ np pp, r = .tuple [np, pp] ∧
        RepFrontier h' (frontierLevelFuel fuel nodes proof lhs nl).nodes np ∧
        RepDigestList h' (frontierLevelFuel fuel nodes proof lhs nl).proof pp := by
  obtain ⟨_, ob⟩ := ev.observe
  exact frontier_level_le _ nodes fuel le_rfl hf hx hp hl hnl ob

/-! ## `Mmcs::frontier_fold` -/

theorem sub_one_eval (k : Nat) {v : SourceValue F}
    (hv : evalBinOp .sub (natV (k + 1)) (.field 1) = .ok v) : v = natV k := by
  have : evalBinOp .sub (natV (k + 1) : SourceValue F) (.field 1) =
      .ok (.field (((k + 1 : Nat) : F) - 1)) := rfl
  rw [this] at hv
  rw [← Except.ok.inj hv]
  simp

theorem frontier_fold_obs : ∀ (levels : Nat) (nodes : FrontierList) {proof : DigestBytesList}
    {lhs : NatList} {vn vp lp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon levels → RepFrontier h nodes vn → RepDigestList h proof vp → RepNatList h lhs lp →
    ObsFn W "Mmcs::frontier_fold" [vn, vp, lp, natV levels] h r h' cs →
    Heap.Extends h h' ∧ (frontierFold nodes proof lhs levels).ok = 1 ∧
      ∃ np pp, r = .tuple [np, pp] ∧
        RepFrontier h' (frontierFold nodes proof lhs levels).nodes np ∧
        RepDigestList h' (frontierFold nodes proof lhs levels).proof pp
  | levels, nodes, proof, lhs, vn, vp, lp, r, h, h', cs, hc, hx, hp, hl, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Mmcs::frontier_fold».obs ev with
      ⟨hz, hr, hh, -⟩ | ⟨m1, cs1, v1, nx, p2, cs2, v2, hz, hs1, evl, hs2, evf, -⟩
    · have e : levels = 0 := natV_inj hc canon_zero (by simpa using hz)
      subst e hr hh
      exact ⟨Heap.Extends.refl _, by simp [frontierFold], _, _, rfl,
        by simpa [frontierFold] using hx, by simpa [frontierFold] using hp⟩
    · obtain ⟨k, rfl⟩ : ∃ k, levels = k + 1 := by
        cases levels with
        | zero => exact absurd (by simp) hz
        | succ k => exact ⟨k, rfl⟩
      obtain rfl := sub_one_eval k hs1
      obtain rfl := sub_one_eval k hs2
      have ck : Canon k := Nat.lt_of_succ_lt hc
      obtain ⟨e1, ok1, np, pp, htp, hnp, hpp⟩ := frontier_level_refines le_rfl hx hp hl ck evl.erase
      obtain ⟨rfl, rfl⟩ : nx = np ∧ p2 = pp := by simpa using htp
      obtain ⟨e2, ok2, np2, pp2, h2, hnp2, hpp2⟩ :=
        frontier_fold_obs k _ ck hnp hpp (repNatList_mono e1 hl) evf
      refine ⟨e1.trans e2, ?_, np2, pp2, h2, ?_, ?_⟩
      · simp only [frontierFold, ok1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
        exact ok2
      · simp only [frontierFold, ok1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
        exact hnp2
      · simp only [frontierFold, ok1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
        exact hpp2

/-- **`Mmcs::frontier_fold(nodes, proof, lhs, levels)`** is the mirror's
`frontierFold nodes proof lhs levels`, which accepts. -/
theorem frontier_fold_refines {levels : Nat} {nodes : FrontierList} {proof : DigestBytesList}
    {lhs : NatList} {vn vp lp r : SourceValue F} {h h' : Heap F} (hc : Canon levels)
    (hx : RepFrontier h nodes vn) (hp : RepDigestList h proof vp) (hl : RepNatList h lhs lp)
    (ev : EvalFn W "Mmcs::frontier_fold" [vn, vp, lp, natV levels] h r h') :
    Heap.Extends h h' ∧ (frontierFold nodes proof lhs levels).ok = 1 ∧
      ∃ np pp, r = .tuple [np, pp] ∧
        RepFrontier h' (frontierFold nodes proof lhs levels).nodes np ∧
        RepDigestList h' (frontierFold nodes proof lhs levels).proof pp := by
  obtain ⟨_, ob⟩ := ev.observe
  exact frontier_fold_obs levels nodes hc hx hp hl ob

end Refine.Mmcs
