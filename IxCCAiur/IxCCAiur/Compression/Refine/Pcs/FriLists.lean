import IxCCAiur.Compression.Refine.Pcs.FriBits
import IxCCAiur.Compression.Refine.Pcs.OpenLib

/-! # The list plumbing of the commit phase against the mirror (`Refine.Pcs`)

* `extract_step_sibs_obs`: the sibling values of every commit-phase step (`extractStepSibs`);
* `peel_step_sibs_obs`: the first sibling row of every step, and the remaining rows
  (`peelStepSibs`); the deployed function requires every step to have a row, and the mirror
  accepts (`ok = 1`) exactly then;
* `peel_round_rows_obs`: the first opened row of every query as a one-row matrix, and the
  remaining rows (`peelRoundRows`);
* `drop_index_bits_obs`: every query index without its low `n` bits (`dropIndexBits`); the
  deployed `Lists::drop` fails when an index is shorter than `n`.

Each new list is a sequence of cells appended to the heap, so the heap is extended and the
lists represented before a call stay represented after it. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## Appending list cells -/

theorem list_nil_snoc {α : Type} (e : String) (R : Heap F → α → SourceValue F → Prop)
    (m : Heap F) :
    Aiur.Library.List.RepList e R (m ++ [.construct e "Nil" []]) [] (.ptr (.enum e) m.length) :=
  .nil (by simp)

theorem list_cons_snoc {α : Type} {e : String} {R : Heap F → α → SourceValue F → Prop}
    (hR : HeapMono₂ R) {m : Heap F} {x : α} {xs : List α} {hv tl : SourceValue F}
    (hx : R m x hv) (hxs : Aiur.Library.List.RepList e R m xs tl) :
    Aiur.Library.List.RepList e R (m ++ [.construct e "Cons" [hv, tl]]) (x :: xs)
      (.ptr (.enum e) m.length) :=
  .cons (by simp) (hR (Heap.Extends.snoc _ _) hx)
    (Aiur.Library.List.repList_heapMono₂ e hR (Heap.Extends.snoc _ _) hxs)

/-! ## `Pcs::extract_step_sibs` -/

/-- **`Pcs::extract_step_sibs(steps)`** is the mirror's `extractStepSibs`. -/
theorem extract_step_sibs_obs : ∀ (steps : CommitPhaseMultiStepList) {p r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepCommitStepList h steps p →
    ObsFn W "Pcs::extract_step_sibs" [p] h r h' cs →
    Heap.Extends h h' ∧ RepOpenedRound h' (extractStepSibs steps) r
  | steps, p, r, h, h', cs, hs, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::extract_step_sibs».obs ev with
      ⟨ld, hr, hh, -⟩ | ⟨xrest, xla, xsibs, xproof, v, m, cs1, ld, hr, hh, ev1, -⟩
    · rcases repList_load hs ld with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · cases steps with
        | nil =>
          subst hr hh
          refine ⟨Heap.Extends.snoc _ _, ?_⟩
          unfold RepOpenedRound
          rw [roundNodeEnum_eq]
          exact list_nil_snoc _ _ h
        | cons _ _ => simp [CommitPhaseMultiStepList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hs ld with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hst, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases steps with
      | nil => simp [CommitPhaseMultiStepList.toL] at hx
      | cons st rest =>
        simp only [CommitPhaseMultiStepList.toL, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have ha := construct_args he
        simp only [List.cons.injEq, and_true] at ha
        obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨a, pp, hv', -, hsib, -⟩ := hst
        have hargs := construct_args hv'
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨-, rfl, -⟩ := hargs
        obtain ⟨ext, hrec⟩ := extract_step_sibs_obs rest hrest ev1
        subst hr hh
        refine ⟨ext.trans (Heap.Extends.snoc _ _), ?_⟩
        unfold RepOpenedRound at hrec ⊢
        rw [roundNodeEnum_eq] at hrec ⊢
        exact list_cons_snoc repExtListList_mono (repExtListList_mono ext hsib) hrec

/-! ## `Pcs::peel_step_sibs` -/

/-- **`Pcs::peel_step_sibs(step_sibs)`** is the mirror's `peelStepSibs`, which accepts. -/
theorem peel_step_sibs_obs : ∀ (ss : OpenedRound) {p r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepOpenedRound h ss p →
    ObsFn W "Pcs::peel_step_sibs" [p] h r h' cs →
    (peelStepSibs ss).ok = 1 ∧ Heap.Extends h h' ∧ ∃ a b, r = .tuple [a, b] ∧
      RepExtListList h' (peelStepSibs ss).qSibs a ∧ RepOpenedRound h' (peelStepSibs ss).rem b
  | ss, p, r, h, h', cs, hs, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::peel_step_sibs».obs ev with
      ⟨m1, m2, ld, hr, hm1, hm2, hh, -⟩ |
      ⟨xsibs, xrest, xq, xsr, m, cs1, xql, xrl, m1, m2, ld, lds, ev1, hr, hm1, hm2, hh, -⟩
    · rcases repList_load hs ld with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · cases ss with
        | nil =>
          subst hm1 hm2 hh hr
          refine ⟨rfl, (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), _, _, rfl, ?_, ?_⟩
          · have := list_nil_snoc extListNodeEnum RepExtList h
            rw [extListNodeEnum_eq] at this
            unfold RepExtListList
            rw [extListNodeEnum_eq]
            exact Aiur.Library.List.repList_heapMono₂ _ repExtList_mono
              (Heap.Extends.snoc _ _) this
          · unfold RepOpenedRound
            rw [roundNodeEnum_eq]
            exact list_nil_snoc _ _ _
        | cons _ _ => simp [OpenedRound.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hs ld with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hsib, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases ss with
      | nil => simp [OpenedRound.toL] at hx
      | cons sibs rest =>
        simp only [OpenedRound.toL, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have ha := construct_args he
        simp only [List.cons.injEq, and_true] at ha
        obtain ⟨rfl, rfl⟩ := ha
        rcases repList_load hsib lds with ⟨-, he⟩ | ⟨y, ys', hw, q', hy, he', hq, hsr⟩
        · exact absurd (Value.construct.inj he).2.1 (by decide)
        cases sibs with
        | nil => simp [ExtGlListList.toL] at hy
        | cons qs sibsRest =>
          simp only [ExtGlListList.toL, List.cons.injEq] at hy
          obtain ⟨rfl, rfl⟩ := hy
          have ha := construct_args he'
          simp only [List.cons.injEq, and_true] at ha
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨okr, ext, a, b, hab, hqa, hrb⟩ := peel_step_sibs_obs rest hrest ev1
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hab
          obtain ⟨rfl, rfl⟩ := hab
          subst hm1 hm2 hh hr
          have e1 := Heap.Extends.snoc m (.construct
            MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>»
            "Cons" [xq, xql] : SourceValue F)
          refine ⟨by simpa [peelStepSibs] using okr,
            ext.trans (e1.trans (Heap.Extends.snoc _ _)), _, _, rfl, ?_, ?_⟩
          · have hqa' := hqa
            unfold RepExtListList at hqa' ⊢
            rw [extListNodeEnum_eq] at hqa' ⊢
            exact Aiur.Library.List.repList_heapMono₂ _ repExtList_mono (Heap.Extends.snoc _ _)
              (list_cons_snoc repExtList_mono (repExtList_mono ext hq) hqa')
          · have hsr' := repExtListList_mono (ext.trans e1) hsr
            have hrb' := repOpenedRound_mono e1 hrb
            unfold RepOpenedRound at hrb' ⊢
            rw [roundNodeEnum_eq] at hrb' ⊢
            exact list_cons_snoc repExtListList_mono hsr' hrb'

/-! ## `Pcs::peel_round_rows` -/

abbrev rowsNode : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>»

/-- A matrix of one row, appended to the heap as its two cells. -/
theorem one_row_snoc {m : Heap F} {x : U64List} {hv : SourceValue F} (hx : RepU64List m x hv) :
    RepU64ListList (m ++ [(.construct rowsNode "Nil" [] : SourceValue F)] ++
        [(.construct rowsNode "Cons" [hv, .ptr (.enum rowsNode) m.length] : SourceValue F)])
      (.cons x .nil)
      (.ptr (.enum rowsNode) (m ++ [(.construct rowsNode "Nil" [] : SourceValue F)]).length) := by
  unfold RepU64ListList
  rw [u64ListNodeEnum_eq]
  exact list_cons_snoc repU64List_mono (repU64List_mono (Heap.Extends.snoc _ _) hx)
    (list_nil_snoc _ _ m)

/-- **`Pcs::peel_round_rows(all_rows)`** is the mirror's `peelRoundRows`, which accepts. -/
theorem peel_round_rows_obs : ∀ (rows : U64List3) {p r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepU64List3 h rows p →
    ObsFn W "Pcs::peel_round_rows" [p] h r h' cs →
    (peelRoundRows rows).ok = 1 ∧ Heap.Extends h h' ∧ ∃ a b, r = .tuple [a, b] ∧
      RepU64List3 h' (peelRoundRows rows).roundRows a ∧
      RepU64List3 h' (peelRoundRows rows).remRows b
  | rows, p, r, h, h', cs, hs, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::peel_round_rows».obs ev with
      ⟨m1, m2, ld, hr, hm1, hm2, hh, -⟩ |
      ⟨xq, xrest, xrow, xqr, m, cs1, xrr, xrem, mdd, mul, mpc, mfb, ld, ldq, ev1, hr, hdd, hul,
        hpc, hfb, hh, -⟩
    · rcases repList_load hs ld with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · cases rows with
        | nil =>
          subst hm1 hm2 hh hr
          refine ⟨rfl, (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), _, _, rfl, ?_, ?_⟩
          · have := list_nil_snoc u64List3NodeEnum RepU64ListList h
            rw [u64List3NodeEnum_eq] at this
            unfold RepU64List3
            rw [u64List3NodeEnum_eq]
            exact Aiur.Library.List.repList_heapMono₂ _ repU64ListList_mono
              (Heap.Extends.snoc _ _) this
          · unfold RepU64List3
            rw [u64List3NodeEnum_eq]
            exact list_nil_snoc _ _ _
        | cons _ _ => simp [U64List3.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hs ld with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hq, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases rows with
      | nil => simp [U64List3.toL] at hx
      | cons qrows rest =>
        simp only [U64List3.toL, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have ha := construct_args he
        simp only [List.cons.injEq, and_true] at ha
        obtain ⟨rfl, rfl⟩ := ha
        rcases repList_load hq ldq with ⟨-, he⟩ | ⟨y, ys', hw, q', hy, he', hrow, hqr⟩
        · exact absurd (Value.construct.inj he).2.1 (by decide)
        cases qrows with
        | nil => simp [U64ListList.toL] at hy
        | cons rRow qrest =>
          simp only [U64ListList.toL, List.cons.injEq] at hy
          obtain ⟨rfl, rfl⟩ := hy
          have ha := construct_args he'
          simp only [List.cons.injEq, and_true] at ha
          obtain ⟨rfl, rfl⟩ := ha
          obtain ⟨okr, ext, a, b, hab, hra, hrb⟩ := peel_round_rows_obs rest hrest ev1
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hab
          obtain ⟨rfl, rfl⟩ := hab
          subst hpc hul hdd hfb hh hr
          refine ⟨by simpa [peelRoundRows] using okr,
            ext.trans ((((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
              (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _)), _, _, rfl, ?_, ?_⟩
          · -- the one-row matrix, then the list of them
            have hone := one_row_snoc (m := m) (repU64List_mono ext hrow)
            have hra' := hra
            unfold RepU64List3 at hra'
            rw [u64List3NodeEnum_eq] at hra'
            have := list_cons_snoc repU64ListList_mono hone
              (Aiur.Library.List.repList_heapMono₂ _ repU64ListList_mono
                ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) hra')
            unfold RepU64List3
            rw [u64List3NodeEnum_eq]
            exact Aiur.Library.List.repList_heapMono₂ _ repU64ListList_mono
              (Heap.Extends.snoc _ _) this
          · have hrb' := hrb
            unfold RepU64List3 at hrb' ⊢
            rw [u64List3NodeEnum_eq] at hrb' ⊢
            exact list_cons_snoc repU64ListList_mono
              (repU64ListList_mono (ext.trans (((Heap.Extends.snoc _ _).trans
                (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _))) hqr)
              (Aiur.Library.List.repList_heapMono₂ _ repU64ListList_mono
                (((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
                  (Heap.Extends.snoc _ _)) hrb')

/-! ## `Pcs::drop_index_bits` -/

theorem bitsL_drop : ∀ (n : Nat) (bs : BitList), bitsL (bitListDrop n bs) = (bitsL bs).drop n
  | 0, bs => by simp [bitListDrop]
  | n + 1, .nil => by simp [bitListDrop, bitsL]
  | n + 1, .cons b bs => by simp [bitListDrop, bitsL, bitsL_drop n bs]

theorem dropIndexBits_nil (n : Nat) : dropIndexBits .nil n = .nil := by simp [dropIndexBits]

theorem dropNameField :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::drop<Field>» = (Instance.mk "Lists::drop" [.field]).symbol := by
  decide +kernel

theorem fieldNodeName :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» = (Instance.mk "Lists::Node" [.field]).symbol := by
  decide +kernel

/-- **`Pcs::drop_index_bits(indices, n)`** is the mirror's `dropIndexBits`. -/
theorem drop_index_bits_obs : ∀ (idx : BitListList) {n : Nat} {p r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon n → RepBitListList h idx p →
    ObsFn W "Pcs::drop_index_bits" [p, natV n] h r h' cs →
    Heap.Extends h h' ∧ RepBitListList h' (dropIndexBits idx n) r
  | idx, n, p, r, h, h', cs, hn, hs, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::drop_index_bits».obs ev with
      ⟨ld, hr, hh, -⟩ | ⟨xbits, xrest, vd, vr, m1, cs1, m2, cs2, ld, hr, hh, evd, ev1, -⟩
    · rcases repList_load hs ld with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · cases idx with
        | nil =>
          subst hr hh
          exact ⟨Heap.Extends.refl _, by rw [dropIndexBits_nil]; exact hs⟩
        | cons _ _ => simp [bitssL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hs ld with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hbits, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases idx with
      | nil => simp [bitssL] at hx
      | cons bs rest =>
        simp only [bitssL, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have ha := construct_args he
        simp only [List.cons.injEq, and_true] at ha
        obtain ⟨rfl, rfl⟩ := ha
        rw [dropNameField] at evd
        have hb' : Aiur.Library.List.RepList (Instance.mk "Lists::Node" [.field]).symbol RepNat h
            (bitsL bs) xbits := by
          rw [← fieldNodeName]; exact hbits
        obtain ⟨-, hd, rfl⟩ := drop_spec (R := RepNat) (n := (n : F)) _ rfl evd hb'
        rw [val_natCast hn, ← fieldNodeName, ← bitsL_drop] at hd
        obtain ⟨ext, hrec⟩ := drop_index_bits_obs rest hn hrest ev1
        subst hr hh
        refine ⟨ext.trans (Heap.Extends.snoc _ _), ?_⟩
        show Aiur.Library.List.RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<Field>>» RepBitList _
          (bitListDrop n bs :: bitssL (dropIndexBits rest n)) _
        exact list_cons_snoc repBitList_mono (repBitList_mono ext hd) hrec

end Refine.Pcs
