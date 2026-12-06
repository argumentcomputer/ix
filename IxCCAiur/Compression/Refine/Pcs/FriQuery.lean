import IxCCAiur.Compression.Refine.Pcs.FriFlat

/-! # A query's fold chain against the mirror (`Refine.Pcs`)

`Pcs::verify_query(folded, betas, openings, domidx, log_cur, ro_rest, log_final)` folds one query
through the commit-phase rounds: per round it places the folded value and the sibling by the
low index bit (`recon_evals`), folds the pair (`fri_fold2`), rolls in the reduced opening of the
next height (`rollin`), recurses on the remaining bits at height `log_cur - 1`, and returns the
final value with the rows it opened (`flatten2`). The mirror's `verifyQueryMulti` does the same
for every arity schedule; the deployed verifier folds at arity `1` only, so its schedule is
`onesFor openings` (one `1` per round).

`verify_query_refines`: on a derivation, the mirror accepts with the schedule of ones, and the
results represent the mirror's folded value and rows. The side conditions are the height
bookkeeping the caller (`pcs_fri_verify`) checks: `log_cur = log_final + rounds`, `log_cur ≤ 32`
(`log_gmax < 33` is asserted), and as many challenges as rounds (both are the number of
commit-phase commitments). -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## The mirror -/

/-- The arity schedule of the deployed verifier: `1` per round. -/
def onesFor : ExtGlListList → NatList
  | .nil => .nil
  | .cons _ rest => .cons 1 (onesFor rest)

/-- The reconstructed row of a round with one sibling. -/
abbrev vqE (b0 : Nat) (f sib : ExtGl) : Evals2 := reconEvals2 b0 f (.cons sib .nil)

/-- The roll-in after the fold of a round. -/
abbrev vqRi (f beta sib : ExtGl) (b0 : Nat) (idx : BitList) (logCur : Nat) (rb : RollBucketList) :
    RollinOut :=
  rollinArity (friFold2 idx (logCur - 1) beta (vqE b0 f sib).e0 (vqE b0 f sib).e1) (logCur - 1)
    1 beta rb

/-- The remaining rounds. -/
abbrev vqRec (f beta sib : ExtGl) (b0 : Nat) (idx : BitList) (logCur : Nat) (rb : RollBucketList)
    (betas : ExtGlList) (ops : ExtGlListList) (las : NatList) (logFinal maxLA : Nat) :
    VerifyQueryOut :=
  verifyQueryMulti (vqRi f beta sib b0 idx logCur rb).folded betas ops las idx (logCur - 1)
    (vqRi f beta sib b0 idx logCur rb).rest logFinal maxLA

theorem vqm_nil (f : ExtGl) (idx : BitList) (logFinal maxLA : Nat) :
    verifyQueryMulti f .nil .nil .nil idx logFinal .nil logFinal maxLA =
      { ok := 1, folded := f, remBits := idx, rows := .nil } := by
  simp [verifyQueryMulti]

theorem vqm_cons (f beta sib : ExtGl) (betas : ExtGlList) (ops : ExtGlListList) (las : NatList)
    (b0 : Nat) (idx : BitList) (logCur : Nat) (rb : RollBucketList) (logFinal maxLA : Nat)
    (hm : 1 ≤ maxLA) (hc : 1 ≤ logCur) :
    verifyQueryMulti f (.cons beta betas) (.cons (.cons sib .nil) ops) (.cons 1 las)
        (.cons b0 idx) logCur rb logFinal maxLA =
      { ok := (vqRec f beta sib b0 idx logCur rb betas ops las logFinal maxLA).ok
        folded := (vqRec f beta sib b0 idx logCur rb betas ops las logFinal maxLA).folded
        remBits := (vqRec f beta sib b0 idx logCur rb betas ops las logFinal maxLA).remBits
        rows := .cons (flatten2 (vqE b0 f sib).e0 (vqE b0 f sib).e1)
          (vqRec f beta sib b0 idx logCur rb betas ops las logFinal maxLA).rows } := by
  have h1 : ¬ maxLA < 1 := by omega
  have h2 : ¬ logCur < 1 := by omega
  by_cases hb : b0 = 0 <;> simp [verifyQueryMulti, reconEvals2, h1, h2, hb, vqRec, vqRi, vqE]

theorem vqE_ok {b0 : Nat} {f sib : ExtGl} (hf : ExtOk f) (hs : ExtOk sib) :
    ExtOk (vqE b0 f sib).e0 ∧ ExtOk (vqE b0 f sib).e1 := by
  by_cases hb : b0 = 0 <;> simp [vqE, reconEvals2, hb, hf, hs]

/-! ## `Pcs::recon_evals` -/

/-- **`Pcs::recon_evals(bit, folded, sib)`** is the mirror's `reconEvals2` with one sibling. -/
theorem recon_evals_obs {b : Nat} {f s : ExtGl} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hb : Canon b)
    (ev : ObsFn W "Pcs::recon_evals" [natV b, extV f, extV s] h r h' cs) :
    h' = h ∧ r = .tuple [extV (vqE b f s).e0, extV (vqE b f s).e1] := by
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::recon_evals».obs ev with
    ⟨hb0, hr, hh, -⟩ | ⟨hb0, hr, hh, -⟩
  · have e : b = 0 := (cast_eq_zero_iff hb).1 (Value.field.inj hb0)
    subst e hr hh
    exact ⟨rfl, by simp [vqE, reconEvals2]⟩
  · have e : b ≠ 0 := by
      rintro rfl
      exact hb0 (by simp)
    subst hr hh
    exact ⟨rfl, by simp [vqE, reconEvals2, e]⟩

/-! ## Rows in the heap -/

theorem u64ListNodeEnum_eq' :
    u64ListNodeEnum = MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» := by
  decide +kernel

theorem rows_nil_snoc (m : Heap F) :
    RepU64ListList (m ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Nil" []])
      .nil (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>»)
        m.length) := by
  unfold RepU64ListList
  rw [u64ListNodeEnum_eq']
  exact .nil (by simp)

theorem rows_cons_snoc {m : Heap F} {x : U64List} {xs : U64ListList} {hv tl : SourceValue F}
    (hx : RepU64List m x hv) (hxs : RepU64ListList m xs tl) :
    RepU64ListList (m ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Cons" [hv, tl]])
      (.cons x xs)
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>»)
        m.length) := by
  have ext := Heap.Extends.snoc m (.construct
    MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Cons" [hv, tl])
  have hxs' := repU64ListList_mono ext hxs
  unfold RepU64ListList at hxs' ⊢
  rw [u64ListNodeEnum_eq'] at hxs' ⊢
  exact .cons (by simp) (repU64List_mono ext hx) hxs'

/-! ## `Pcs::verify_query` -/

theorem extGlListListLen_cons (x : ExtGlList) (xs : ExtGlListList) :
    extGlListListLen (.cons x xs) = 1 + extGlListListLen xs := rfl

theorem extGlListLen_cons (x : ExtGl) (xs : ExtGlList) :
    extGlListLen (.cons x xs) = 1 + extGlListLen xs := rfl

/-- **`Pcs::verify_query`** is the mirror's `verifyQueryMulti` with the arity schedule of ones,
for any arity bound `maxLA ≥ 1`. -/
theorem verify_query_obs (maxLA : Nat) (hm : 1 ≤ maxLA) : ∀ (ops : ExtGlListList) {f : ExtGl}
    {betas : ExtGlList} {idx : BitList} {logCur logFinal : Nat} {rb : RollBucketList}
    {bp op ip rp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ExtOk f → RepExtList h betas bp → RepExtListList h ops op → RepBitList h idx ip →
    RepRollBucketList h rb rp → Canon logFinal → logCur = logFinal + extGlListListLen ops →
    logCur ≤ 32 → extGlListLen betas = extGlListListLen ops →
    ObsFn W "Pcs::verify_query" [extV f, bp, op, ip, natV logCur, rp, natV logFinal] h r h' cs →
    (verifyQueryMulti f betas ops (onesFor ops) idx logCur rb logFinal maxLA).ok = 1 ∧
      Heap.Extends h h' ∧ ∃ fv rv, r = .tuple [fv, rv] ∧
        RepExt h' (verifyQueryMulti f betas ops (onesFor ops) idx logCur rb logFinal maxLA).folded
          fv ∧
        RepU64ListList h' (verifyQueryMulti f betas ops (onesFor ops) idx logCur rb logFinal
          maxLA).rows rv
  | .nil, f, betas, idx, logCur, logFinal, rb, bp, op, ip, rp, r, h, h', cs, hf, hbp, hop, hip,
      hrp, hlf, hlc, h32, hlen, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::verify_query».obs ev with
      ⟨viz, m, cs1, vsub, m2, ld, hsub, eiz, hviz, ldr, hr, hm2, hh, -⟩ |
      ⟨xsibs, xopr, xbeta, xbr, xsib, xsibn, xibit, xidr, vlf, m1, cs1, xe0, xe1, vfold, m2, cs2,
        m3, cs3, xf2, xrr2, m4, cs4, xres, xrows, m5, vflat, m6, cs6, ldo, ldb, lds, ldsn, ldi,
        hsub, erec, efold, eroll, ercur, hr, hsc, eflat, hh, -⟩
    · obtain rfl : vsub = _ := (Except.ok.inj hsub).symm
      obtain ⟨-, rfl⟩ := fields_is_zero_spec eiz.erase
      have hrb : rb = .nil := by
        rcases repList_load hrp ldr with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
        · cases rb with
          | nil => rfl
          | cons _ _ => simp [rollBucketsL] at hx
        · exact absurd (Value.construct.inj he).2.1 (by decide)
      subst hrb
      have hb : betas = .nil := by
        cases betas with
        | nil => rfl
        | cons _ _ => simp [extGlListLen, extGlListListLen] at hlen
      subst hb
      simp only [extGlListListLen, Nat.add_zero] at hlc
      subst hlc hr hm2 hh
      rw [show onesFor .nil = .nil from rfl, vqm_nil]
      exact ⟨rfl, Heap.Extends.snoc _ _, _, _, rfl, ⟨rfl, hf⟩, rows_nil_snoc _⟩
    · rcases repList_load hop ldo with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, -, -, -⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      · simp [ExtGlListList.toL] at hx
  | .cons s opRest, f, betas, idx, logCur, logFinal, rb, bp, op, ip, rp, r, h, h', cs, hf, hbp,
      hop, hip, hrp, hlf, hlc, h32, hlen, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::verify_query».obs ev with
      ⟨viz, m, cs1, vsub, m2, ld, hsub, eiz, hviz, ldr, hr, hm2, hh, -⟩ |
      ⟨xsibs, xopr, xbeta, xbr, xsib, xsibn, xibit, xidr, vlf, m1, cs1, xe0, xe1, vfold, m2, cs2,
        m3, cs3, xf2, xrr2, m4, cs4, xres, xrows, m5, vflat, m6, cs6, ldo, ldb, lds, ldsn, ldi,
        hsub, erec, efold, eroll, ercur, hr, hsc, eflat, hh, -⟩
    · rcases repList_load hop ld with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · simp [ExtGlListList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    rcases repList_load hop ldo with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hsr, hopr⟩
    · exact absurd (Value.construct.inj he).2.1 (by decide)
    simp only [ExtGlListList.toL, List.cons.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    have ha := construct_args he
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨rfl, rfl⟩ := ha
    -- the challenge
    rcases betas with _ | ⟨beta, betaRest⟩
    · rcases repList_load hbp ldb with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, -, -, -⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      · simp [ExtGlList.toL] at hx
    rcases repList_load hbp ldb with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hbeta, hbr⟩
    · exact absurd (Value.construct.inj he).2.1 (by decide)
    simp only [ExtGlList.toL, List.cons.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    have ha := construct_args he
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, -⟩ := hbeta
    -- the sibling row
    rcases s with _ | ⟨sib, sRest⟩
    · rcases repList_load hsr lds with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, -, -, -⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      · simp [ExtGlList.toL] at hx
    rcases repList_load hsr lds with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hsib, hsr'⟩
    · exact absurd (Value.construct.inj he).2.1 (by decide)
    simp only [ExtGlList.toL, List.cons.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    have ha := construct_args he
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, hsok⟩ := hsib
    have hsn : sRest = .nil := by
      rcases repList_load hsr' ldsn with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · cases sRest with
        | nil => rfl
        | cons _ _ => simp [ExtGlList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    subst hsn
    -- the index bit
    rcases idx with _ | ⟨b0, idRest⟩
    · rcases repList_load hip ldi with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, -, -, -⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      · simp [bitsL] at hx
    rcases repList_load hip ldi with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hbit, hidr⟩
    · exact absurd (Value.construct.inj he).2.1 (by decide)
    simp only [bitsL, List.cons.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    have ha := construct_args he
    simp only [List.cons.injEq, and_true] at ha
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, hb0⟩ := hbit
    -- the heights
    rw [extGlListListLen_cons] at hlc
    rw [extGlListLen_cons, extGlListListLen_cons] at hlen
    have hc1 : 1 ≤ logCur := by omega
    have hvlf : vlf = natV (logCur - 1) := by
      have e := (Except.ok.inj hsub).symm
      rw [e]
      simp [Nat.cast_sub hc1]
    subst hvlf
    have hcanon : Canon (logCur - 1) := (canon_iff _).2 (by rw [glPrime_val]; omega)
    -- the row and the fold
    obtain ⟨rfl, hrec⟩ := recon_evals_obs hb0 erec
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrec
    obtain ⟨rfl, rfl⟩ := hrec
    obtain ⟨he0, he1⟩ := vqE_ok (b0 := b0) hf hsok
    obtain ⟨ext12, rfl, hfo⟩ := fri_fold2_refines (by omega) hidr efold.erase
    -- the roll-in
    obtain ⟨rfl, fv, pv, hfp, hF2, hR2⟩ := rollin_refines hfo hcanon
      (repRollBucketList_mono ext12 hrp) eroll.erase
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hfp
    obtain ⟨rfl, rfl⟩ := hfp
    obtain ⟨rfl, hf2ok⟩ := hF2
    -- the remaining rounds
    obtain ⟨okRec, ext34, fv', rv', hres, hRf, hRrows⟩ := verify_query_obs maxLA hm opRest
      hf2ok (repExtList_mono ext12 hbr) (repExtListList_mono ext12 hopr)
      (repBitList_mono ext12 hidr) hR2 hlf (by omega) (by omega) (by omega) ercur
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
    obtain ⟨rfl, rfl⟩ := hres
    -- the opened row
    obtain ⟨ext46, hflat⟩ := flatten2_obs he0 he1 eflat
    subst hr hsc hh
    have ext6 := Heap.Extends.snoc m6 (.construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Cons"
        [vflat, xrows])
    rw [show onesFor (.cons (.cons sib .nil) opRest) = .cons 1 (onesFor opRest) from rfl,
      vqm_cons _ _ _ _ _ _ _ _ _ _ _ _ hm hc1]
    exact ⟨okRec, ext12.trans (ext34.trans (ext46.trans ext6)), xres, _, rfl,
      repExt_mono (ext46.trans ext6) hRf,
      rows_cons_snoc hflat (repU64ListList_mono ext46 hRrows)⟩


theorem verify_query_refines (maxLA : Nat) (hm : 1 ≤ maxLA) {ops : ExtGlListList} {f : ExtGl}
    {betas : ExtGlList} {idx : BitList} {logCur logFinal : Nat} {rb : RollBucketList}
    {bp op ip rp r : SourceValue F} {h h' : Heap F}
    (hf : ExtOk f) (hbp : RepExtList h betas bp) (hop : RepExtListList h ops op)
    (hip : RepBitList h idx ip) (hrp : RepRollBucketList h rb rp) (hlf : Canon logFinal)
    (hlc : logCur = logFinal + extGlListListLen ops) (h32 : logCur ≤ 32)
    (hlen : extGlListLen betas = extGlListListLen ops)
    (ev : EvalFn W "Pcs::verify_query" [extV f, bp, op, ip, natV logCur, rp, natV logFinal] h r
      h') :
    (verifyQueryMulti f betas ops (onesFor ops) idx logCur rb logFinal maxLA).ok = 1 ∧
      Heap.Extends h h' ∧ ∃ fv rv, r = .tuple [fv, rv] ∧
        RepExt h' (verifyQueryMulti f betas ops (onesFor ops) idx logCur rb logFinal maxLA).folded
          fv ∧
        RepU64ListList h' (verifyQueryMulti f betas ops (onesFor ops) idx logCur rb logFinal
          maxLA).rows rv :=
  let ⟨_, ob⟩ := ev.observe
  verify_query_obs maxLA hm ops hf hbp hop hip hrp hlf hlc h32 hlen ob

end Refine.Pcs
