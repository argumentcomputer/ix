import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.DerivedObsGCore
import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Refine.Mmcs.Hash
import IxCCAiur.Compression.Refine.Mmcs.Pcs
import IxCCAiur.Compression.Refine.Mmcs.Level
import IxCCAiur.Compression.Refine.Mmcs.Verify

/-! # Oracle-parametric refinement of the batched MMCS verifier (`RefineG.Mmcs`)

Lifts the six oracle-calling MMCS and PCS-helper refinements from `Refine.Mmcs.{Pcs, Level, Verify}`
from concrete `ObsFn W` against `keyedDigest` to `Oracle.ObsFnGBridge.ObsFnV6 W G` against an
arbitrary byte oracle `G : CompressWrapPureG.ByteOracleFn`, matching `CompressWrapPureG.*G G` and
proving query-log inclusion `∀ e ∈ (CallsLogBase.*GWithLog G ...).2, e ∈ log`:

* `compress_ordered_refinesG`: `Pcs::compress_ordered` refines `compressOrderedG G`;
* `inject_maybe_refinesG`: `Pcs::inject_maybe` refines `injectMaybeG G`;
* `frontier_level_refinesG`: `Mmcs::frontier_level` refines `frontierLevelFuelG G fuel`;
* `frontier_fold_refinesG`: `Mmcs::frontier_fold` refines `frontierFoldG G`;
* `frontier_leaves_refinesG`: `Mmcs::frontier_leaves` refines `frontierLeavesG G`;
* `mmcs_verify_multi_refinesG`: `Mmcs::mmcs_verify_multi` refines `mmcsVerifyMultiG G`.

All hash-free helper calls are discharged via a single closed oracle-free template closure
(`mmcsSafe_closed`, verified by `checkClosedSafeKeys`) using `obsFnG_v6_toObsFn_of_closedSafe` and
`obsFnG_v6_toObsFn_of_closedSafe_plain`, reusing the existing `Refine.Mmcs` refinement lemmas. -/

set_option autoImplicit false

namespace RefineG.Mmcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapPureG CallsLogBase
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Oracle.ObsFnGBridge
open Refine (Canon natV natCast_inj RepNatList RepU64ListList repNatList_mono repU64ListList_mono)
open Refine.Mmcs

/-! ## Closed oracle-free helper set -/

private def mmcsSafeNames : List String :=
  [ "StarkHash::digest_eq",
    "Mmcs::frontier_merge",
    "Mmcs::frontier_split",
    "Mmcs::frontier_sort",
    "Lists::length",
    "UInt64::eq",
    "StarkVerifier::assert_same_limbs",
    "StarkVerifier::assert_same_claims",
    "UInt8::to_field",
    "UInt32::compact",
    "UInt8::range_pair",
    "UInt8::from_fields",
    "UInt32::from_fields",
    "UInt32::less_than_fields",
    "Pcs::select_rows_le",
    "Pcs::bits_to_num",
    "Fields::is_zero",
    "Pcs::has_height" ]

private theorem mmcsSafe_check :
    checkClosedSafeKeys MultiStarkSource.Aggregate.source.program mmcsSafeNames = true := by
  decide +kernel

private theorem mmcsSafe_closed :
    ClosedSafe MultiStarkSource.Aggregate.source.program (· ∈ mmcsSafeNames) :=
  closedSafe_of_checkClosedSafeKeys mmcsSafe_check

private theorem dropPlain {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hmem : name ∈ mmcsSafeNames)
    (ev : ObsFnV6 W G name args h r h' cs log) :
    ObsFn W name args h r h' cs ∧ log = [] :=
  obsFnG_v6_toObsFn_of_closedSafe_plain mmcsSafe_closed hmem ev

private theorem dropLength {G : ByteOracleFn} {name : String} {t : Generic.Ty}
    {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (hname : name = (Instance.mk "Lists::length" [t]).symbol)
    (hroot : v6IsOracle name = false)
    (ev : ObsFnV6 W G name [l] h r h' cs log) :
    ObsFn W name [l] h r h' cs ∧ log = [] := by
  subst hname
  refine obsFnG_v6_toObsFn_of_closedSafe mmcsSafe_closed hroot (fun k hk => ?_) ev
  have hof := Instance.ofSymbol_symbol ⟨"Lists::length", [t]⟩ (fun _ => by dsimp; decide)
  rw [hof] at hk
  cases hk
  simp [mmcsSafeNames]

/-! ## `Pcs::compress_ordered` -/

/-- **`Pcs::compress_ordered(bit, d, s)`** under `ObsFnV6 W G` computes `compressOrderedG G bit d s`,
extends the heap, and logs every entry of `(compressOrderedGWithLog G bit d s).2`. -/
theorem compress_ordered_refinesG {G : ByteOracleFn}
    {bit : Nat} {d s : DigestBytes} {dp sp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hb : Canon bit) (hd : RepDigestP h d dp) (hs : RepDigestP h s sp)
    (ev : ObsFnV6 W G "Pcs::compress_ordered" [natV bit, dp, sp] h r h' cs log) :
    Heap.Extends h h' ∧
      RepDigestP h' (compressOrderedG G bit d s) r ∧
      ∀ e ∈ (compressOrderedGWithLog G bit d s).2, e ∈ log := by
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::compress_ordered».obsG rfl ev with
    ⟨_, _, hz, evc, _, hlog⟩ | ⟨_, _, hz, evc, _, hlog⟩
  · have e : bit = 0 := natV_inj hb canon_zero (by simpa using hz)
    subst e
    obtain ⟨ext, hdig, -, hlc⟩ := mmcs_compress_refinesG hd hs evc
    refine ⟨ext, by simpa [compressOrderedG] using hdig, fun x hx => ?_⟩
    simpa only [compressOrderedGWithLog, beq_self_eq_true, ↓reduceIte, hlog, hlc] using hx
  · have e : bit ≠ 0 := by
      rintro rfl
      exact hz (by simp)
    have e' : (bit == 0) = false := by simpa using e
    obtain ⟨ext, hdig, -, hlc⟩ := mmcs_compress_refinesG hs hd evc
    refine ⟨ext, ?_, fun x hx => ?_⟩
    · simp only [compressOrderedG, e', Bool.false_eq_true, ↓reduceIte]
      exact hdig
    · simp only [compressOrderedGWithLog, e', Bool.false_eq_true, ↓reduceIte] at hx
      rwa [hlog, hlc]

/-! ## `Pcs::inject_maybe` -/

/-- **`Pcs::inject_maybe(rows, lhs, lh, d)`** under `ObsFnV6 W G` on rows of fewer than `2^61`
words: `injectMaybeG G` accepts, the result points to its digest, the heap is extended, and every
entry of `(injectMaybeGWithLog G q lhs lh d).2` lies in `log`. -/
theorem inject_maybe_refinesG {G : ByteOracleFn}
    {q : U64ListList} {lhs : NatList} {lh : Nat} {d : DigestBytes}
    {rp lp dp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hq : RepU64ListList h q rp) (hl : RepNatList h lhs lp) (ht : Canon lh)
    (native : LeafNative q) (hd : RepDigestP h d dp)
    (ev : ObsFnV6 W G "Pcs::inject_maybe" [rp, lp, natV lh, dp] h r h' cs log) :
    Heap.Extends h h' ∧
      (injectMaybeG G q lhs lh d).ok = 1 ∧
      RepDigestP h' (injectMaybeG G q lhs lh d).digest r ∧
      ∀ e ∈ (injectMaybeGWithLog G q lhs lh d).2, e ∈ log := by
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::inject_maybe».obsG rfl ev with
    ⟨m, cs1, lg1, evh, hr, hh, _, hlog⟩ |
    ⟨hv, m, cs1, lg1, cs2, lg2, lv, m2, cs3, lg3, evh, hz, evl, evc, _, hlog⟩
  · obtain ⟨evh', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evh
    obtain ⟨rfl, hres⟩ := has_height_obs lhs hl ht evh'
    have h0 : hasHeight lhs lh = 0 := by
      have := Value.field.inj hres
      have c : Canon (hasHeight lhs lh) := by
        rcases WireBridge.hasHeight_zero_or_one lhs lh with e | e <;> rw [e]
        · exact canon_zero
        · exact show (1 : Nat) < 18446744069414584321 by norm_num
      exact natCast_inj c canon_zero (by rw [← this]; simp)
    subst hr hh hlog
    simp only [injectMaybeG, injectMaybeGWithLog, h0, beq_self_eq_true, ↓reduceIte, mem_logPure_snd]
    exact ⟨Heap.Extends.refl _, trivial, hd, fun _ hx => hx.elim⟩
  · obtain ⟨evh', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evh
    obtain ⟨rfl, rfl⟩ := has_height_obs lhs hl ht evh'
    have h1 : hasHeight lhs lh ≠ 0 := by
      intro e
      rw [e] at hz
      exact hz (by simp)
    obtain ⟨ext1, hok, hld, -, hll⟩ := leaf_hash_at_refinesG hq hl ht native evl
    obtain ⟨ext2, hc, -, hlc⟩ := mmcs_compress_refinesG (repDigestP_mono ext1 hd) hld evc
    have h1' : (hasHeight lhs lh == 0) = false := by simpa using h1
    have hval := (leafHashAtGWithLog_tracksV6 q lhs lh).val_eq G
    refine ⟨ext1.trans ext2, ?_, ?_, fun x hx => ?_⟩
    · simp only [injectMaybeG, h1', Bool.false_eq_true, ↓reduceIte]
      exact hok
    · simp only [injectMaybeG, h1', Bool.false_eq_true, ↓reduceIte]
      exact hc
    · simp only [injectMaybeGWithLog, h1', Bool.false_eq_true, ↓reduceIte, mem_logBind_snd,
        mem_logMap_snd, hval] at hx
      subst hlog
      simp only [List.nil_append, List.mem_append, hll, hlc]
      exact hx

/-! ## `Mmcs::frontier_level` -/

set_option maxRecDepth 2048 in
private theorem frontier_level_leG {G : ByteOracleFn} :
    ∀ (n : Nat) (nodes : FrontierList) (fuel : Nat)
      {proof : DigestBytesList} {lhs : NatList} {nl : Nat}
      {vn vp lp r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      frontierLen nodes ≤ n → frontierLen nodes + 1 ≤ fuel →
      RepFrontier h nodes vn → RepDigestList h proof vp → RepNatList h lhs lp → Canon nl →
      ObsFnV6 W G "Mmcs::frontier_level" [vn, vp, lp, natV nl] h r h' cs log →
      Heap.Extends h h' ∧
        (frontierLevelFuelG G fuel nodes proof lhs nl).ok = 1 ∧
        (∃ np pp, r = .tuple [np, pp] ∧
          RepFrontier h' (frontierLevelFuelG G fuel nodes proof lhs nl).nodes np ∧
          RepDigestList h' (frontierLevelFuelG G fuel nodes proof lhs nl).proof pp) ∧
        ∀ e ∈ (frontierLevelFuelGWithLog G fuel nodes proof lhs nl).2, e ∈ log
  | n, nodes, fuel, proof, lhs, nl, vn, vp, lp, r, h, h', cs, log, hn, hf, hx, hp, hl, hnl, ev => by
    have ext := obsFnG_v6_heap_extends ev
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rcases MultiStarkSource.Aggregate.Obs.«Mmcs::frontier_level».obsG rfl ev with
      ⟨m0, ld, hr, hm, hh, _, hlog⟩ |
      ⟨rest, ai, abits, ar, ad, abit, apb, apv, m1, cs1, lg1, brest, bi, bbits, br, bd, bbit, bpb,
        mq, csq, lgq, vix, mt, bpv, csn, lgn, vdw, mmf, csm, lgm, vcl, vwx, mcm, csj, lgj, mfy,
        csmm, lgmm, vdm, mcy, csy, lgy, vep, mwj, csp, lgp, maf, csq2, lgq2, tail, p2, mgz, ldn,
        ldab, evna, ldr, ldbb, evnb, hsub, evz, evsa, evsb, evsc, hdw, evc, evi, evr, hr, hgz, hh,
        _, hlog⟩ |
      ⟨rest, ai, abits, ar, ad, abit, apb, apv, m1, cs1, lg1, brest, bi, bbits, br, bd, bbit, bpb,
        zv, mq, csq, lgq, vix, mt, bpv, csn, lgn, sib, prest, vfn, mrf, csl, lgl, vfl, mpv, csr,
        lgr, mqf, csy, lgy, tail, p2, mtq, ldn, ldab, evna, ldr, ldbb, evnb, hsub, evz, hz, ldp,
        evco, evi, evr, hr, htq, hh, _, hlog⟩ |
      ⟨rest, ai, abits, ar, ad, abit, apb, apv, m1, cs1, lg1, sib, prest, vhak, mtu, csn, lgn, vrm,
        mbf, csr, lgr, mg, mo, ldn, ldab, evna, ldr, ldp, evco, evi, hr, hg, ho, hh, _, hlog⟩
    · -- empty frontier
      obtain rfl := frontier_nil_inv hx ld
      subst hr hm hh
      refine ⟨ext, by simp [frontierLevelFuelG], ⟨_, _, rfl, ?_, ?_⟩, fun _ hx => by
        simp [frontierLevelFuelGWithLog] at hx⟩
      · simpa [frontierLevelFuelG] using repFrontier_nil (h := h)
      · simpa [frontierLevelFuelG] using repDigestList_mono (Heap.Extends.snoc _ _) hp
    all_goals
      obtain ⟨a, nodes', rfl, rfl, ca, hab, va, la, har, na, had, htx⟩ := frontier_cons_inv hx ldn
      obtain ⟨b0, abr, hbits, rfl, cb0, habr⟩ := bits_cons_inv hab ldab
      rw [hbits] at va la
      obtain ⟨va0, vabr⟩ := va
      rw [bitListLen_cons] at la
      have cpa : Canon (bitsToNum abr) := canon_bits vabr (show bitListLen abr < 64 by omega)
      obtain ⟨evna', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evna
      obtain ⟨rfl, rfl⟩ := bits_to_num_obs abr habr evna'
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [frontierLen_cons] at hn; omega⟩
      simp only [frontierLen_cons] at hn hf
    · -- two nodes sharing a parent: rows agree below the parent's height, no sibling consumed
      obtain ⟨b, brest', rfl, rfl, cb, hbb, vb, lb, hbr, nb, hbd, htb⟩ := frontier_cons_inv htx ldr
      simp only [frontierLen_cons] at hn hf
      obtain ⟨bb0, bbr, hbbits, rfl, -, hbbr⟩ := bits_cons_inv hbb ldbb
      rw [hbbits] at vb lb
      rw [bitListLen_cons] at lb
      have cpb : Canon (bitsToNum bbr) := canon_bits vb.2 (by omega)
      obtain ⟨evnb', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evnb
      obtain ⟨rfl, rfl⟩ := bits_to_num_obs bbr hbbr evnb'
      obtain ⟨evz', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evz
      obtain ⟨hiff, rfl⟩ := is_zero_sub cpa cpb hsub evz'
      have hpe : bitsToNum abr = bitsToNum bbr := hiff.mp rfl
      obtain ⟨evsa', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evsa
      obtain ⟨e1, sa⟩ := select_rows_le_obs nl hnl a.rows har hl evsa'
      obtain ⟨evsb', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evsb
      obtain ⟨e2, sb⟩ := select_rows_le_obs nl hnl b.rows (repU64ListList_mono e1 hbr)
        (repNatList_mono e1 hl) evsb'
      obtain ⟨evsc', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evsc
      obtain ⟨rfl, hsame, -⟩ := assert_same_claims_obs _ (repU64ListList_mono e2 sa) sb evsc'
      obtain ⟨e4, hcmp, -, hlc⟩ := mmcs_compress_refinesG (repDigestP_mono (e1.trans e2) had)
        (repDigestP_mono (e1.trans e2) hbd) evc
      obtain ⟨e5, hok, hinj, hli⟩ := inject_maybe_refinesG
        (repU64ListList_mono ((e1.trans e2).trans e4) har)
        (repNatList_mono ((e1.trans e2).trans e4) hl) hnl na hcmp evi
      obtain ⟨e6, tok, ⟨np, pp, htp, hnp, hpp⟩, hlr⟩ :=
        frontier_level_leG n brest' f (by omega) (by omega)
          (repFrontier_mono (((e1.trans e2).trans e4).trans e5) htb)
          (repDigestList_mono (((e1.trans e2).trans e4).trans e5) hp)
          (repNatList_mono (((e1.trans e2).trans e4).trans e5) hl) hnl evr
      obtain ⟨rfl, rfl⟩ : tail = np ∧ p2 = pp := by simpa using htp
      have e126 := (((e1.trans e2).trans e4).trans e5).trans e6
      subst hr hh
      have hpe' : (bitsToNum abr == bitsToNum bbr) = true := by simpa using hpe
      have hnode : RepNode maf
          { idx := bitsToNum abr, bits := abr, rows := a.rows,
            digest := (injectMaybeG G a.rows lhs nl (v6MerkleCompressG G a.digest b.digest)).digest }
          (.construct "Pcs::FrontierNode" "Mk" [natV (bitsToNum abr), apb, ar, vdm]) :=
        RepNode.mk cpa (repBitList_mono e126 habr) vabr (show bitListLen abr < 64 by omega)
          (repU64ListList_mono e126 har) na (repDigestP_mono e6 hinj)
      have hvc := (v6MerkleCompressGWithLog_tracksV6 a.digest b.digest).val_eq G
      rw [hgz] at ext ⊢
      refine ⟨ext, ?_, ⟨_, _, rfl, ?_, ?_⟩, fun x hx => ?_⟩
      · simp only [frontierLevelFuelG, hbits, hbbits, hpe', hsame, hok, tok, ↓reduceIte,
          beq_self_eq_true, Bool.and_self]
      · simp only [frontierLevelFuelG, hbits, hbbits, hpe', ↓reduceIte]
        exact repFrontier_cons hnode hnp
      · simp only [frontierLevelFuelG, hbits, hbbits, hpe', ↓reduceIte]
        exact repDigestList_mono (Heap.Extends.snoc _ _) hpp
      · simp only [frontierLevelFuelGWithLog, hbits, hbbits, hpe', ↓reduceIte, mem_logBind_snd,
          mem_logMap_snd, hvc] at hx
        rw [hlog]
        simp only [List.nil_append, List.mem_append, hlc]
        rcases hx with hxc | hxi | hxr
        · exact Or.inl hxc
        · exact Or.inr (Or.inl (hli x hxi))
        · exact Or.inr (Or.inr (hlr x hxr))
    · -- two nodes with distinct parents: the first consumes a sibling from the proof
      obtain ⟨b, brest', rfl, rfl, cb, hbb, vb, lb, hbr, nb, hbd, htb⟩ := frontier_cons_inv htx ldr
      simp only [frontierLen_cons] at hn hf
      obtain ⟨bb0, bbr, hbbits, rfl, -, hbbr⟩ := bits_cons_inv hbb ldbb
      rw [hbbits] at vb lb
      rw [bitListLen_cons] at lb
      have cpb : Canon (bitsToNum bbr) := canon_bits vb.2 (by omega)
      obtain ⟨evnb', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evnb
      obtain ⟨rfl, rfl⟩ := bits_to_num_obs bbr hbbr evnb'
      obtain ⟨evz', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evz
      obtain ⟨hiff, rfl⟩ := is_zero_sub cpa cpb hsub evz'
      have hpe : bitsToNum abr ≠ bitsToNum bbr := fun e => hz (hiff.mpr e)
      obtain ⟨s, prest', rfl, hs, hps⟩ := digests_cons_inv hp ldp
      obtain ⟨e3, hco, hlco⟩ := compress_ordered_refinesG cb0 had hs evco
      obtain ⟨e4, hok, hinj, hli⟩ := inject_maybe_refinesG (repU64ListList_mono e3 har)
        (repNatList_mono e3 hl) hnl na hco evi
      obtain ⟨e5, tok, ⟨np, pp, htp, hnp, hpp⟩, hlr⟩ :=
        frontier_level_leG n (.cons b brest') f
          (by simp only [frontierLen_cons]; omega) (by simp only [frontierLen_cons]; omega)
          (repFrontier_mono (e3.trans e4) htx) (repDigestList_mono (e3.trans e4) hps)
          (repNatList_mono (e3.trans e4) hl) hnl evr
      obtain ⟨rfl, rfl⟩ : tail = np ∧ p2 = pp := by simpa using htp
      subst hr hh htq
      have hpe' : (bitsToNum abr == bitsToNum bbr) = false := by simpa using hpe
      have hnode : RepNode mqf
          { idx := bitsToNum abr, bits := abr, rows := a.rows,
            digest := (injectMaybeG G a.rows lhs nl (compressOrderedG G b0 a.digest s)).digest }
          (.construct "Pcs::FrontierNode" "Mk" [natV (bitsToNum abr), apb, ar, vfn]) :=
        RepNode.mk cpa (repBitList_mono ((e3.trans e4).trans e5) habr) vabr
          (show bitListLen abr < 64 by omega)
          (repU64ListList_mono ((e3.trans e4).trans e5) har) na (repDigestP_mono e5 hinj)
      have hvco := (compressOrderedGWithLog_tracksV6 b0 a.digest s).val_eq G
      refine ⟨ext, ?_, ⟨_, _, rfl, ?_, ?_⟩, fun x hx => ?_⟩
      · simp only [frontierLevelFuelG, hbits, hbbits, hpe', hok, tok, ↓reduceIte,
          Bool.false_eq_true, beq_self_eq_true, Bool.and_self]
      · simp only [frontierLevelFuelG, hbits, hbbits, hpe', ↓reduceIte, Bool.false_eq_true]
        exact repFrontier_cons hnode hnp
      · simp only [frontierLevelFuelG, hbits, hbbits, hpe', ↓reduceIte, Bool.false_eq_true]
        exact repDigestList_mono (Heap.Extends.snoc _ _) hpp
      · simp only [frontierLevelFuelGWithLog, hbits, hbbits, hpe', ↓reduceIte, Bool.false_eq_true,
          mem_logBind_snd, mem_logMap_snd, hvco] at hx
        rw [hlog]
        simp only [List.nil_append, List.mem_append]
        rcases hx with hxco | hxi | hxr
        · exact Or.inl (hlco x hxco)
        · exact Or.inr (Or.inl (hli x hxi))
        · exact Or.inr (Or.inr (hlr x hxr))
    · -- single trailing node: consumes a sibling from the proof
      obtain rfl := frontier_nil_inv htx ldr
      obtain ⟨s, prest', rfl, hs, hps⟩ := digests_cons_inv hp ldp
      obtain ⟨e3, hco, hlco⟩ := compress_ordered_refinesG cb0 had hs evco
      obtain ⟨e4, hok, hinj, hli⟩ := inject_maybe_refinesG (repU64ListList_mono e3 har)
        (repNatList_mono e3 hl) hnl na hco evi
      subst hr hh hg ho
      have e34 := e3.trans e4
      have hnode : RepNode (mtu ++ [.construct frontierNodeEnum "Nil" []])
          { idx := bitsToNum abr, bits := abr, rows := a.rows,
            digest := (injectMaybeG G a.rows lhs nl (compressOrderedG G b0 a.digest s)).digest }
          (.construct "Pcs::FrontierNode" "Mk" [natV (bitsToNum abr), apb, ar, vhak]) :=
        RepNode.mk cpa (repBitList_mono (e34.trans (Heap.Extends.snoc _ _)) habr) vabr
          (show bitListLen abr < 64 by omega)
          (repU64ListList_mono (e34.trans (Heap.Extends.snoc _ _)) har) na
          (repDigestP_mono (Heap.Extends.snoc _ _) hinj)
      have hvco := (compressOrderedGWithLog_tracksV6 b0 a.digest s).val_eq G
      refine ⟨ext, ?_, ⟨_, _, rfl, ?_, ?_⟩, fun x hx => ?_⟩
      · simp only [frontierLevelFuelG, hbits, hok]
      · simp only [frontierLevelFuelG, hbits]
        exact repFrontier_cons hnode (repFrontier_nil mtu)
      · simp only [frontierLevelFuelG, hbits]
        exact repDigestList_mono (e34.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))
          hps
      · simp only [frontierLevelFuelGWithLog, hbits, mem_logBind_snd, mem_logMap_snd, hvco] at hx
        rw [hlog]
        simp only [List.nil_append, List.mem_append]
        rcases hx with hxco | hxi
        · exact Or.inl (hlco x hxco)
        · exact Or.inr (hli x hxi)

/-- **`Mmcs::frontier_level(nodes, proof, lhs, next_lh)`** under `ObsFnV6 W G` computes one level
`frontierLevelFuelG G fuel nodes proof lhs next_lh` for every `fuel ≥ frontierLen nodes + 1`,
accepts, extends the heap, and logs every entry of
`(frontierLevelFuelGWithLog G fuel nodes proof lhs next_lh).2`. -/
theorem frontier_level_refinesG {G : ByteOracleFn}
    {nodes : FrontierList} {fuel : Nat} {proof : DigestBytesList}
    {lhs : NatList} {nl : Nat} {vn vp lp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hf : frontierLen nodes + 1 ≤ fuel) (hx : RepFrontier h nodes vn)
    (hp : RepDigestList h proof vp) (hl : RepNatList h lhs lp) (hnl : Canon nl)
    (ev : ObsFnV6 W G "Mmcs::frontier_level" [vn, vp, lp, natV nl] h r h' cs log) :
    Heap.Extends h h' ∧
      (frontierLevelFuelG G fuel nodes proof lhs nl).ok = 1 ∧
      (∃ np pp, r = .tuple [np, pp] ∧
        RepFrontier h' (frontierLevelFuelG G fuel nodes proof lhs nl).nodes np ∧
        RepDigestList h' (frontierLevelFuelG G fuel nodes proof lhs nl).proof pp) ∧
      ∀ e ∈ (frontierLevelFuelGWithLog G fuel nodes proof lhs nl).2, e ∈ log :=
  frontier_level_leG _ nodes fuel le_rfl hf hx hp hl hnl ev

/-! ## `Mmcs::frontier_fold` -/

private theorem frontier_fold_obsG {G : ByteOracleFn} :
    ∀ (levels : Nat) (nodes : FrontierList) {proof : DigestBytesList}
      {lhs : NatList} {vn vp lp r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      Canon levels → RepFrontier h nodes vn → RepDigestList h proof vp → RepNatList h lhs lp →
      ObsFnV6 W G "Mmcs::frontier_fold" [vn, vp, lp, natV levels] h r h' cs log →
      Heap.Extends h h' ∧
        (frontierFoldG G nodes proof lhs levels).ok = 1 ∧
        (∃ np pp, r = .tuple [np, pp] ∧
          RepFrontier h' (frontierFoldG G nodes proof lhs levels).nodes np ∧
          RepDigestList h' (frontierFoldG G nodes proof lhs levels).proof pp) ∧
        ∀ e ∈ (frontierFoldGWithLog G nodes proof lhs levels).2, e ∈ log
  | levels, nodes, proof, lhs, vn, vp, lp, r, h, h', cs, log, hc, hx, hp, hl, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Mmcs::frontier_fold».obsG rfl ev with
      ⟨hz, hr, hh, _, hlog⟩ |
      ⟨m1, cs1, lg1, v1, nx, p2, cs2, lg2, v2, hz, hs1, evl, hs2, evf, _, hlog⟩
    · have e : levels = 0 := natV_inj hc canon_zero (by simpa using hz)
      subst e hr hh
      refine ⟨Heap.Extends.refl _, by simp [frontierFoldG],
        ⟨_, _, rfl, by simpa [frontierFoldG] using hx, by simpa [frontierFoldG] using hp⟩,
        fun _ hx => by simp [frontierFoldGWithLog] at hx⟩
    · obtain ⟨k, rfl⟩ : ∃ k, levels = k + 1 := by
        cases levels with
        | zero => exact absurd (by simp) hz
        | succ k => exact ⟨k, rfl⟩
      obtain rfl := sub_one_eval k hs1
      obtain rfl := sub_one_eval k hs2
      have ck : Canon k := Nat.lt_of_succ_lt hc
      obtain ⟨e1, ok1, ⟨np, pp, htp, hnp, hpp⟩, hll⟩ :=
        frontier_level_refinesG le_rfl hx hp hl ck evl
      obtain ⟨rfl, rfl⟩ : nx = np ∧ p2 = pp := by simpa using htp
      obtain ⟨e2, ok2, ⟨np2, pp2, h2, hnp2, hpp2⟩, hlf⟩ :=
        frontier_fold_obsG k _ ck hnp hpp (repNatList_mono e1 hl) evf
      have hvl :=
        (frontierLevelFuelGWithLog_tracksV6 (frontierLen nodes + 1) nodes proof lhs k).val_eq G
      refine ⟨e1.trans e2, ?_, ⟨np2, pp2, h2, ?_, ?_⟩, fun x hx => ?_⟩
      · simp only [frontierFoldG, ok1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
        exact ok2
      · simp only [frontierFoldG, ok1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
        exact hnp2
      · simp only [frontierFoldG, ok1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]
        exact hpp2
      · simp only [frontierFoldGWithLog, mem_logBind_snd, hvl, ok1, Nat.one_ne_zero, beq_iff_eq,
          ↓reduceIte] at hx
        rw [hlog, List.mem_append]
        rcases hx with hxl | hxf
        · exact Or.inl (hll x hxl)
        · exact Or.inr (hlf x hxf)

/-- **`Mmcs::frontier_fold(nodes, proof, lhs, levels)`** under `ObsFnV6 W G` computes
`frontierFoldG G nodes proof lhs levels`, accepts, extends the heap, and logs every entry of
`(frontierFoldGWithLog G nodes proof lhs levels).2`. -/
theorem frontier_fold_refinesG {G : ByteOracleFn}
    {levels : Nat} {nodes : FrontierList} {proof : DigestBytesList}
    {lhs : NatList} {vn vp lp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hc : Canon levels) (hx : RepFrontier h nodes vn)
    (hp : RepDigestList h proof vp) (hl : RepNatList h lhs lp)
    (ev : ObsFnV6 W G "Mmcs::frontier_fold" [vn, vp, lp, natV levels] h r h' cs log) :
    Heap.Extends h h' ∧
      (frontierFoldG G nodes proof lhs levels).ok = 1 ∧
      (∃ np pp, r = .tuple [np, pp] ∧
        RepFrontier h' (frontierFoldG G nodes proof lhs levels).nodes np ∧
        RepDigestList h' (frontierFoldG G nodes proof lhs levels).proof pp) ∧
      ∀ e ∈ (frontierFoldGWithLog G nodes proof lhs levels).2, e ∈ log :=
  frontier_fold_obsG levels nodes hc hx hp hl ev

/-! ## Oracle-parametric mirror length bounds -/

/-- `frontierLevelFuelG` neither increases the number of frontier nodes nor the remaining proof
length. -/
theorem frontierLevelFuelG_len (G : ByteOracleFn) :
    ∀ (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList) (lhs : NatList) (nl : Nat),
      frontierLen (frontierLevelFuelG G fuel nodes proof lhs nl).nodes ≤ frontierLen nodes ∧
        digestBytesListLen (frontierLevelFuelG G fuel nodes proof lhs nl).proof ≤
          digestBytesListLen proof
  | 0, nodes, proof, lhs, nl => by simp [frontierLevelFuelG]
  | _ + 1, .nil, proof, lhs, nl => by simp [frontierLevelFuelG, frontierLen_nil]
  | f + 1, .cons a rest, proof, lhs, nl => by
    obtain ⟨ai, abits, ar, ad⟩ := a
    cases abits with
    | nil => simp [frontierLevelFuelG, frontierLen_nil]
    | cons abit apb =>
      cases rest with
      | nil =>
        cases proof with
        | nil => simp [frontierLevelFuelG, frontierLen_nil]
        | cons s ps =>
          simp only [frontierLevelFuelG, frontierLen_cons, frontierLen_nil]
          rw [digestBytesListLen]
          omega
      | cons b brest =>
        obtain ⟨bi, bbits, br, bd⟩ := b
        cases bbits with
        | nil => simp [frontierLevelFuelG, frontierLen_nil]
        | cons bbit bpb =>
          have i1 := frontierLevelFuelG_len G f brest proof lhs nl
          by_cases hpe : bitsToNum apb = bitsToNum bpb
          · have hpe' : (bitsToNum apb == bitsToNum bpb) = true := by simpa using hpe
            simp only [frontierLevelFuelG, hpe', ↓reduceIte, frontierLen_cons]
            omega
          · have hpe' : (bitsToNum apb == bitsToNum bpb) = false := by simpa using hpe
            cases proof with
            | nil =>
              simp only [frontierLevelFuelG, hpe', Bool.false_eq_true, ↓reduceIte, frontierLen_nil]
              omega
            | cons s ps =>
              have i2 := frontierLevelFuelG_len G f (.cons ⟨bi, .cons bbit bpb, br, bd⟩ brest)
                ps lhs nl
              simp only [frontierLevelFuelG, hpe', Bool.false_eq_true, ↓reduceIte, frontierLen_cons]
              rw [digestBytesListLen]
              simp only [frontierLen_cons] at i2
              omega

/-- `frontierFoldG` neither increases the number of frontier nodes nor the remaining proof
length. -/
theorem frontierFoldG_len (G : ByteOracleFn) :
    ∀ (levels : Nat) (nodes : FrontierList) (proof : DigestBytesList) (lhs : NatList),
      frontierLen (frontierFoldG G nodes proof lhs levels).nodes ≤ frontierLen nodes ∧
        digestBytesListLen (frontierFoldG G nodes proof lhs levels).proof ≤ digestBytesListLen proof
  | 0, nodes, proof, lhs => by simp [frontierFoldG]
  | k + 1, nodes, proof, lhs => by
    have hl := frontierLevelFuelG_len G (frontierLen nodes + 1) nodes proof lhs k
    have ih := frontierFoldG_len G k
      (frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs k).nodes
      (frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs k).proof lhs
    simp only [frontierFoldG]
    split
    · simp [frontierLen_nil, digestBytesListLen]
    · exact ⟨ih.1.trans hl.1, ih.2.trans hl.2⟩

/-- `frontierLeavesG` produces at most as many nodes as query indices. -/
theorem frontierLeavesG_len (G : ByteOracleFn) :
    ∀ (indices : BitListList) (rows : U64List3) (lhs : NatList) (lm : Nat),
      frontierLen (frontierLeavesG G indices rows lhs lm).nodes ≤ bitListListLen indices
  | .nil, rows, _, _ => by cases rows <;> simp [frontierLeavesG, frontierLen_nil]
  | .cons _ _, .nil, _, _ => by simp [frontierLeavesG, frontierLen_nil]
  | .cons b ir, .cons r rr, lhs, lm => by
    have := frontierLeavesG_len G ir rr lhs lm
    simp only [frontierLeavesG, frontierLen_cons]
    rw [bitListListLen]
    omega

/-! ## `Mmcs::frontier_leaves` -/

private theorem frontier_leaves_obsG {G : ByteOracleFn} :
    ∀ (indices : BitListList) {rows : U64List3} {lhs : NatList}
      {lm : Nat} {ip rp lp r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)} {log : List V6Entry},
      RepBitListList h indices ip → RepU64List3 h rows rp → RepNatList h lhs lp → Canon lm →
      Canon (u64List3Len rows) → LeavesOk indices rows →
      ObsFnV6 W G "Mmcs::frontier_leaves" [ip, rp, lp, natV lm] h r h' cs log →
      Heap.Extends h h' ∧
        (frontierLeavesG G indices rows lhs lm).ok = 1 ∧
        RepFrontier h' (frontierLeavesG G indices rows lhs lm).nodes r ∧
        ∀ e ∈ (frontierLeavesGWithLog G indices rows lhs lm).2, e ∈ log
  | indices, rows, lhs, lm, ip, rp, lp, r, h, h', cs, log, hi, hr, hl, hlm, hlen, ok, ev => by
    have ext := obsFnG_v6_heap_extends ev
    rcases MultiStarkSource.Aggregate.Obs.«Mmcs::frontier_leaves».obsG rfl ev with
      ⟨v, m, cs1, lg1, ld, evl, hv, hres, hh, _, hlog⟩ |
      ⟨bits, irest, rr, rrest, d, m1, cs1, lg1, vt, vi, m2, cs2, lg2, m3, cs3, lg3, ldi, ldr, evh,
        hres, hh, evb, evrec, _, hlog⟩
    · -- no index left: no rows either
      have hin : indices = .nil := by
        rcases repList_inv hi ld with ⟨he, -⟩ | ⟨_, _, _, _, -, he, -⟩
        · cases indices with
          | nil => rfl
          | cons _ _ => simp [bitssL] at he
        · ctor_absurd he
      obtain ⟨evl', rfl⟩ := dropLength (t := rows3T) (by decide +kernel) (by decide +kernel) evl
      obtain ⟨rfl, rfl⟩ := length_rows3 evl' hr
      have hz := len_zero hlen hv
      have hrn : rows = .nil := by
        cases rows with
        | nil => rfl
        | cons _ _ => rw [u64List3Len] at hz; omega
      subst hin hrn hres hh
      exact ⟨ext, by simp [frontierLeavesG], by simpa [frontierLeavesG] using repFrontier_nil _,
        fun _ hx => by simp [frontierLeavesGWithLog] at hx⟩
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
      obtain ⟨e1, hok, hd, -, hlh⟩ := leaf_hash_at_refinesG hq hl hlm nq evh
      obtain ⟨evb', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evb
      obtain ⟨rfl, rfl⟩ := bits_to_num_obs bits0 (repBitList_mono e1 hbits) evb'
      have hlen' : Canon (u64List3Len rr0) := by
        have := hlen
        unfold Canon at this ⊢
        rw [u64List3Len] at this
        omega
      obtain ⟨e3, tok, ht, hlrec⟩ := frontier_leaves_obsG ir (repBitListList_mono e1 hbss)
        (repU64List3_mono e1 hqs) (repNatList_mono e1 hl) hlm hlen' okr evrec
      subst hres hh
      have hnode : RepNode m3
          { idx := bitsToNum bits0, bits := bits0, rows := q0,
            digest := (leafHashAtG G q0 lhs lm).digest }
          (.construct "Pcs::FrontierNode" "Mk" [natV (bitsToNum bits0), bits, rr, d]) :=
        RepNode.mk (canon_bits vb lb) (repBitList_mono (e1.trans e3) hbits) vb lb
          (repU64ListList_mono (e1.trans e3) hq) nq (repDigestP_mono e3 hd)
      refine ⟨ext, ?_, ?_, fun x hx => ?_⟩
      · simp only [frontierLeavesG, hok, tok, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      · simp only [frontierLeavesG]
        exact repFrontier_cons hnode ht
      · simp only [frontierLeavesGWithLog, mem_logBind_snd, mem_logMap_snd] at hx
        rw [hlog]
        simp only [List.nil_append, List.mem_append, hlh]
        rcases hx with hxh | hxr
        · exact Or.inl hxh
        · exact Or.inr (hlrec x hxr)

/-- **`Mmcs::frontier_leaves(indices, rows, lhs, log_max)`** under `ObsFnV6 W G` computes
`frontierLeavesG G indices rows lhs log_max`, accepts, extends the heap, and logs every entry of
`(frontierLeavesGWithLog G indices rows lhs log_max).2`. -/
theorem frontier_leaves_refinesG {G : ByteOracleFn}
    {indices : BitListList} {rows : U64List3} {lhs : NatList}
    {lm : Nat} {ip rp lp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hi : RepBitListList h indices ip) (hr : RepU64List3 h rows rp) (hl : RepNatList h lhs lp)
    (hlm : Canon lm) (hlen : Canon (u64List3Len rows)) (ok : LeavesOk indices rows)
    (ev : ObsFnV6 W G "Mmcs::frontier_leaves" [ip, rp, lp, natV lm] h r h' cs log) :
    Heap.Extends h h' ∧
      (frontierLeavesG G indices rows lhs lm).ok = 1 ∧
      RepFrontier h' (frontierLeavesG G indices rows lhs lm).nodes r ∧
      ∀ e ∈ (frontierLeavesGWithLog G indices rows lhs lm).2, e ∈ log :=
  frontier_leaves_obsG indices hi hr hl hlm hlen ok ev

/-! ## `Mmcs::mmcs_verify_multi` -/

/-- **`Mmcs::mmcs_verify_multi(cap, rows, lhs, indices, proof, log_max)`** under `ObsFnV6 W G`
returns the field element of `mmcsVerifyMultiG G cap rows lhs indices proof log_max`, extends the
heap, and logs every entry of `(mmcsVerifyMultiGWithLog G cap rows lhs indices proof log_max).2`. -/
theorem mmcs_verify_multi_refinesG {G : ByteOracleFn}
    {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {indices : BitListList} {proof : DigestBytesList} {lm : Nat}
    {cp rp lp ip pp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hcap : RepDigestList h cap cp) (hrows : RepU64List3 h rows rp) (hl : RepNatList h lhs lp)
    (hi : RepBitListList h indices ip) (hp : RepDigestList h proof pp) (hlm : Canon lm)
    (ok : LeavesOk indices rows) (lens : ListsCanon rows indices proof)
    (ev : ObsFnV6 W G "Mmcs::mmcs_verify_multi" [cp, rp, lp, ip, pp, natV lm] h r h' cs log) :
    Heap.Extends h h' ∧
      r = natV (mmcsVerifyMultiG G cap rows lhs indices proof lm) ∧
      ∀ e ∈ (mmcsVerifyMultiGWithLog G cap rows lhs indices proof lm).2, e ∈ log := by
  obtain ⟨cr, ci, cpr⟩ := lens
  have ext := obsFnG_v6_heap_extends ev
  obtain ⟨vz, m1, cs1, lg1, vsub, m2, lr, li, m3, cs2, lg2, cs3, lg3, vs, m4, cs4, lg4, vl, m5,
    cs5, lg5, m6, cs6, lg6, roots, rest, vrest, m7, cs7, lg7, nomore, vnm, m8, cs8, lg8, capidx,
    rbits, rrows, rdig, expected, caprest, cs9, lg9, evlr, evli, hsub, evz, hz, evleaves, evsort,
    evfold, evrest, hrest, ldroots, evnm, hnm, hcapidx, ldcap, ldcaprest, evdeq, _, hlog⟩ :=
    MultiStarkSource.Aggregate.Obs.«Mmcs::mmcs_verify_multi».obsG rfl ev
  obtain ⟨evlr', rfl⟩ := dropLength (t := rows3T) (by decide +kernel) (by decide +kernel) evlr
  obtain ⟨rfl, rfl⟩ := length_rows3 evlr' hrows
  obtain ⟨evli', rfl⟩ := dropLength (t := bitsT) (by decide +kernel) (by decide +kernel) evli
  obtain ⟨rfl, rfl⟩ := length_bitss evli' hi
  obtain ⟨evz', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evz
  obtain ⟨hiff, rfl⟩ := is_zero_sub cr ci hsub evz'
  have hlen : u64List3Len rows = bitListListLen indices := hiff.mp hz
  obtain ⟨e1, ok1, hlv, hllv⟩ := frontier_leaves_refinesG hi hrows hl hlm cr ok evleaves
  obtain ⟨evsort', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evsort
  obtain ⟨e2, ok2, hsv⟩ := frontier_sort_refines
    (fuel := frontierLen (frontierLeavesG G indices rows lhs lm).nodes + 2) (by omega) hlv
    evsort'.erase
  obtain ⟨e3, ok3, ⟨np, pp', htp, hnp, hpp⟩, hlfd⟩ := frontier_fold_refinesG hlm hsv
    (repDigestList_mono (e1.trans e2) hp) (repNatList_mono (e1.trans e2) hl) evfold
  obtain ⟨rfl, rfl⟩ : roots = np ∧ rest = pp' := by simpa using htp
  -- bounds on the fold's output lengths
  have lf := frontierFoldG_len G lm
    (frontierSortFuel (frontierLen (frontierLeavesG G indices rows lhs lm).nodes + 2)
      (frontierLeavesG G indices rows lhs lm).nodes).nodes proof lhs
  have ls := frontierSortFuel_len (frontierLen (frontierLeavesG G indices rows lhs lm).nodes + 2)
    (frontierLeavesG G indices rows lhs lm).nodes
  have ll := frontierLeavesG_len G indices rows lhs lm
  -- no proof digest remains
  obtain ⟨evrest', rfl⟩ := dropLength (t := digestT) (by decide +kernel) (by decide +kernel) evrest
  obtain ⟨rfl, rfl⟩ := length_digests evrest' hpp
  have hpr : digestBytesListLen (frontierFoldG G (frontierSortFuel
      (frontierLen (frontierLeavesG G indices rows lhs lm).nodes + 2)
      (frontierLeavesG G indices rows lhs lm).nodes).nodes proof lhs lm).proof = 0 :=
    len_zero (Nat.lt_of_le_of_lt lf.2 cpr) hrest
  -- single root of index `0`
  obtain ⟨root, nm, hroots, rfl, croot, -, -, -, -, -, hrd, hnmr⟩ := frontier_cons_inv hnp ldroots
  obtain ⟨evnm', rfl⟩ := dropLength (t := nodeT) (by decide +kernel) (by decide +kernel) evnm
  obtain ⟨rfl, rfl⟩ := length_frontier evnm' hnmr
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
  -- the cap is a single digest
  obtain ⟨e, cr', rfl, he, hcr⟩ :=
    digests_cons_inv (repDigestList_mono ((e1.trans e2).trans e3) hcap) ldcap
  have hcrn : cr' = .nil := by
    rcases repList_inv hcr ldcaprest with ⟨he', -⟩ | ⟨_, _, _, _, -, he', -⟩
    · cases cr' with
      | nil => rfl
      | cons _ _ => simp [digsL] at he'
    · ctor_absurd he'
  subst hcrn
  obtain ⟨evdeq', rfl⟩ := dropPlain (by simp [mmcsSafeNames]) evdeq
  obtain ⟨rfl, hr⟩ := digest_eq_refines he hrd evdeq'.erase
  have hprn : (frontierFoldG G (frontierSortFuel
      (frontierLen (frontierLeavesG G indices rows lhs lm).nodes + 2)
      (frontierLeavesG G indices rows lhs lm).nodes).nodes proof lhs lm).proof = .nil := by
    revert hpr
    cases (frontierFoldG G (frontierSortFuel
      (frontierLen (frontierLeavesG G indices rows lhs lm).nodes + 2)
      (frontierLeavesG G indices rows lhs lm).nodes).nodes proof lhs lm).proof with
    | nil => intro _; rfl
    | cons _ _ => intro e; rw [digestBytesListLen] at e; omega
  have hlen' : (u64List3Len rows != bitListListLen indices) = false := by simpa using hlen
  have hvlv := (frontierLeavesGWithLog_tracksV6 indices rows lhs lm).val_eq G
  subst hnmn
  refine ⟨ext, ?_, fun x hx => ?_⟩
  · rw [hr]
    simp only [mmcsVerifyMultiG, hlen', ok1, ok2, ok3, hprn, hroots, hidx, Bool.false_eq_true,
      ↓reduceIte, Nat.one_ne_zero, beq_iff_eq, bne_self_eq_false]
  · simp only [mmcsVerifyMultiGWithLog, hlen', Bool.false_eq_true, ↓reduceIte, mem_logBind_snd,
      hvlv, ok1, ok2, Nat.one_ne_zero, beq_iff_eq, mem_logMap_snd] at hx
    rw [hlog]
    simp only [List.nil_append, List.append_nil, List.mem_append]
    rcases hx with hxlv | hxfd
    · exact Or.inl (hllv x hxlv)
    · exact Or.inr (hlfd x hxfd)

/-! ## Axiom checks -/

section AxiomChecks

/--
info: 'RefineG.Mmcs.inject_maybe_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inject_maybe_refinesG

/--
info: 'RefineG.Mmcs.frontier_fold_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frontier_fold_refinesG

/--
info: 'RefineG.Mmcs.frontier_leaves_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frontier_leaves_refinesG

/--
info: 'RefineG.Mmcs.mmcs_verify_multi_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mmcs_verify_multi_refinesG

end AxiomChecks

end RefineG.Mmcs
