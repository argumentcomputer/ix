import IxCCAiur.Compression.Refine.ProofDes.Lists

/-! # The record readers of `ProofDeserialize` and `read_batch` (`Refine.ProofDes.Struct`)

Each record reader `read_x(i)` reads its fields in order, each with a reader of
`Refine.ProofDes.Lists` or of this file, and builds the record `ProofDeserialize::X::Mk(…)`.
Its shape (`ElemShape`) is the mirror record of the fields' shapes. The headline is
`read_batch_shape`: `read_batch(i, pin)` returns a well-formed mirror batch proof
(`BatchProofOk pin B`) represented in the heap, and the cursor after its `szBatch pin B` bytes.

The two checks inside the records: `read_merkle_cap_at` asserts a count of `1` (one digest per
cap), and `assert_u64_list_lt_p` / `assert_u64_list_list_lt_p` assert every claim and message
word below the Goldilocks order (`AllLtP`). -/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Refine.ProofDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire
open MultiStark (F)
open Aiur.Library.List (RepList)

/-- An element reader's shape, read off an observed call. -/
theorem ElemShape.run {α : Type} {E : String} {R : Heap F → α → SourceValue F → Prop}
    {P : α → Prop} {sz : α → Nat} (el : ElemShape E R P sz) {i : F} {h m : Heap F}
    {xv xj : SourceValue F} {cs : List (Call F)}
    (ev : ObsFn W E [.field i] h (.tuple [xv, xj]) m cs) :
    Heap.Extends h m ∧ ∃ x, P x ∧ R m x xv ∧ xj = .field (i + (sz x : F)) := by
  obtain ⟨ext, x, v, hx, hv, hres⟩ := el ev.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
  obtain ⟨rfl, rfl⟩ := hres
  exact ⟨ext, x, hx, hv, rfl⟩

/-- The generic list reader: a count and a loop whose step is a plain element reader. -/
theorem vec_shape {α β : Type} {V fname enm : String} {R : Heap F → α → SourceValue F → Prop}
    {P : α → Prop} {sz : α → Nat} (hR : HeapMono₂ R) (step : LoopStep fname enm R P sz)
    (mk : List α → β) (toL : β → List α) (toL_mk : ∀ l, toL (mk l) = l)
    (path : ∀ {i : F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)},
      ObsFn W V [.field i] h r h' cs → ∃ (m : Heap F) (xn xj : SourceValue F)
        (cs1 cs2 : List (Call F)),
        ObsFn W "ProofDeserialize::read_count_at" [.field i] h (.tuple [xn, xj]) m cs1 ∧
        ObsFn W fname [xj, xn] m r h' cs2) :
    ElemShape V (fun h b v => RepList enm R h (toL b) v)
      (fun b => (toL b).length < countBound ∧ ∀ x ∈ toL b, P x)
      (fun b => 8 + sumSz sz (toL b)) := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨m, xn, xj, cs1, cs2, ec, el⟩ := path ob
  obtain ⟨ext, xs, ptr, hl, hP, hr, hrep⟩ := vec_of_loop hR step ec el
  refine ⟨ext, mk xs, ptr, ⟨by simp only [toL_mk]; exact hl, by simp only [toL_mk]; exact hP⟩,
    by simp only [toL_mk]; exact hrep, by simp only [toL_mk]; exact hr⟩

/-! ## Merkle caps -/

/-- **`read_merkle_cap_at(i)`**: a cap of one digest (the count is asserted `1`). -/
theorem read_merkle_cap_at_shape :
    ElemShape "ProofDeserialize::read_merkle_cap_at" RepDigests CapWf szDigests := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, md, _, _, _, _, _, _, ec, -, ed, hr, hm, hm2, hm3, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_merkle_cap_at».obs ob
  obtain ⟨rfl, c, -, hres⟩ := read_count_at_shape ec.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
  obtain ⟨rfl, rfl⟩ := hres
  obtain ⟨rfl, d, hd, hres⟩ := read_digest_at_shape ed.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
  obtain ⟨rfl, rfl⟩ := hres
  subst hr hh hm hm2 hm3
  refine ⟨(Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)),
    .cons d .nil, _, ⟨d, rfl, hd⟩, ?_, tup_eq ?_⟩
  · refine RepLinkedList.cons (by simp) ⟨hd, md.length, rfl, by simp⟩
      (RepLinkedList.nil (addr := (md ++ [digestV d]).length) (by simp))
  · simp only [szDigests, digestsL, sumSz, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    push_cast
    ring

theorem cap_step : LoopStep "ProofDeserialize::read_merkle_cap_vec_n" Enum.cap RepDigests CapWf
    szDigests := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_merkle_cap_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repDigests_mono read_merkle_cap_at_shape hn e1 sub e2 hr hm hh hc)

/-- **`read_merkle_cap_vec(i)`**: a list of caps. -/
theorem read_merkle_cap_vec_shape :
    ElemShape "ProofDeserialize::read_merkle_cap_vec" RepCaps (CapListWf countBound) szCaps :=
  vec_shape repDigests_mono cap_step mkCaps capsL toL_mkCaps fun ob => by
    obtain ⟨m, _, xn, xj, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_merkle_cap_vec».obs ob
    exact ⟨m, xn, xj, _, _, ec, el⟩

/-- **`read_commitments(i)`**: the three trace commitments, one cap each. -/
theorem read_commitments_shape :
    ElemShape "ProofDeserialize::read_commitments" RepCommitments CommitmentsWf
      szCommitments := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_commitments».obs ob
  obtain ⟨x1, a, ha, hra, rfl⟩ := read_merkle_cap_at_shape.run e1
  obtain ⟨x2, b, hb, hrb, rfl⟩ := read_merkle_cap_at_shape.run e2
  obtain ⟨x3, c, hc, hrc, rfl⟩ := read_merkle_cap_at_shape.run e3
  subst hr hh
  refine ⟨x1.trans (x2.trans x3), ⟨a, b, c⟩, _, ⟨ha, hb, hc⟩,
    ⟨_, _, _, rfl, repDigests_mono (x2.trans x3) hra, repDigests_mono x3 hrb, hrc⟩, tup_eq ?_⟩
  simp only [szCommitments]
  push_cast
  ring

/-! ## FRI proof -/

/-- **`read_batch_opening(i)`**: the opened rows per query and their opening path. -/
theorem read_batch_opening_shape :
    ElemShape "ProofDeserialize::read_batch_opening" RepOpening (BatchOpeningWf countBound)
      szOpening := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, e1, e2, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_batch_opening».obs ob
  obtain ⟨x1, a, ha, hra, rfl⟩ := read_u64_vec_vec_vec_shape.run e1
  obtain ⟨x2, b, hb, hrb, rfl⟩ := read_digest_vec_at_shape.run e2
  subst hr hh
  refine ⟨x1.trans x2, ⟨a, b⟩, _, ⟨ha, hb⟩, ⟨_, _, rfl, repWords3_mono x2 hra, hrb⟩, tup_eq ?_⟩
  simp only [szOpening]
  push_cast
  ring

theorem opening_step : LoopStep "ProofDeserialize::read_batch_opening_vec_n" Enum.opening
    RepOpening (BatchOpeningWf countBound) szOpening := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_batch_opening_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repOpening_mono read_batch_opening_shape hn e1 sub e2 hr hm hh hc)

theorem read_batch_opening_vec_shape :
    ElemShape "ProofDeserialize::read_batch_opening_vec" RepOpenings
      (BatchOpeningListWf countBound) szOpenings :=
  vec_shape repOpening_mono opening_step mkOpenings openingsL toL_mkOpenings fun ob => by
    obtain ⟨m, _, xn, xj, _, ec, el, -⟩ :=
      MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_batch_opening_vec».obs ob
    exact ⟨m, xn, xj, _, _, ec, el⟩

/-- **`read_commit_phase_step(i)`**: a log arity byte, the sibling values and their path. -/
theorem read_commit_phase_step_shape :
    ElemShape "ProofDeserialize::read_commit_phase_step" RepStep (CommitStepWf countBound)
      szStep := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_commit_phase_step».obs ob
  obtain ⟨x1, a, ha, hra, rfl⟩ := u8_elem.run e1
  obtain ⟨x2, b, hb, hrb, rfl⟩ := read_ext_vec_vec_shape.run e2
  obtain ⟨x3, c, hc, hrc, rfl⟩ := read_digest_vec_at_shape.run e3
  obtain ⟨rfl, -⟩ := hra
  subst hr hh
  refine ⟨x1.trans (x2.trans x3), ⟨a, b, c⟩, _, ⟨ha, hb, hc⟩,
    ⟨_, _, rfl, ha, repExtss_mono x3 hrb, hrc⟩, tup_eq ?_⟩
  simp only [szStep]
  push_cast
  ring

theorem step_step : LoopStep "ProofDeserialize::read_commit_phase_step_vec_n" Enum.step
    RepStep (CommitStepWf countBound) szStep := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_commit_phase_step_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repStep_mono read_commit_phase_step_shape hn e1 sub e2 hr hm hh hc)

theorem read_commit_phase_step_vec_shape :
    ElemShape "ProofDeserialize::read_commit_phase_step_vec" RepSteps
      (CommitStepListWf countBound) szSteps :=
  vec_shape repStep_mono step_step mkSteps stepsL toL_mkSteps fun ob => by
    obtain ⟨m, _, xn, xj, _, ec, el, -⟩ :=
      MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_commit_phase_step_vec».obs ob
    exact ⟨m, xn, xj, _, _, ec, el⟩

/-- **`read_fri_proof(i)`**: the FRI proof. -/
theorem read_fri_proof_shape :
    ElemShape "ProofDeserialize::read_fri_proof" RepFri (FriProofWf countBound) szFri := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e1, e2, e3, e4, e5, e6, hr, hh, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_fri_proof».obs ob
  obtain ⟨x1, a, ha, hra, rfl⟩ := read_merkle_cap_vec_shape.run e1
  obtain ⟨x2, b, hb, hrb, rfl⟩ := read_u64_vec_shape.run e2
  obtain ⟨x3, c, hc, hrc, rfl⟩ := read_batch_opening_vec_shape.run e3
  obtain ⟨x4, d, hd, hrd, rfl⟩ := read_commit_phase_step_vec_shape.run e4
  obtain ⟨x5, e, he, hre, rfl⟩ := read_ext_vec_shape.run e5
  obtain ⟨x6, q, hq, hrq, rfl⟩ := u64_elem.run e6
  obtain ⟨rfl, -⟩ := hrq
  subst hr hh
  refine ⟨x1.trans (x2.trans (x3.trans (x4.trans (x5.trans x6)))), ⟨a, b, c, d, e, q⟩, _,
    ⟨ha, hb, hc, hd, he, hq⟩,
    ⟨_, _, _, _, _, rfl, repCaps_mono (x2.trans (x3.trans (x4.trans (x5.trans x6)))) hra,
      repWords_mono (x3.trans (x4.trans (x5.trans x6))) hrb,
      repOpenings_mono (x4.trans (x5.trans x6)) hrc, repSteps_mono (x5.trans x6) hrd,
      repExts_mono x6 hre, hq⟩, tup_eq ?_⟩
  simp only [szFri]
  push_cast
  ring

/-! ## Shard proofs -/

/-- **`read_preprocessed(i)`**: a tag byte `0` (none) or `1` and an opened round. -/
theorem read_preprocessed_shape :
    ElemShape "ProofDeserialize::read_preprocessed" RepPrep (PrepWf countBound) szPrep := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_preprocessed».obs ob with
    ⟨_, _, _, _, _, _, e1, etf, hr, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, e1, etf, er, hr, hh, -⟩
  · obtain ⟨x1, b, -, hrb, rfl⟩ := u8_elem.run e1
    obtain ⟨rfl, -⟩ := hrb
    obtain ⟨-, rfl⟩ := toField etf
    subst hr hh
    exact ⟨x1, .noPreprocessed, _, trivial, rfl, tup_eq (by simp [szPrep])⟩
  · obtain ⟨x1, b, -, hrb, rfl⟩ := u8_elem.run e1
    obtain ⟨rfl, -⟩ := hrb
    obtain ⟨-, rfl⟩ := toField etf
    obtain ⟨x2, rr, hrr, hrep, rfl⟩ := read_opened_round_shape.run er
    subst hr hh
    refine ⟨x1.trans x2, .somePreprocessed rr, _, hrr, ⟨_, rfl, hrep⟩, tup_eq ?_⟩
    simp only [szPrep]
    push_cast
    ring

/-- **`read_proof(i)`**: a shard proof. -/
theorem read_proof_shape :
    ElemShape "ProofDeserialize::read_proof" RepProof (ShardProofWf countBound) szProof := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, e1, e2, e3, e4, e5, e6, e7, e8, e9, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_proof».obs ob
  obtain ⟨x1, a, ha, hra, rfl⟩ := read_active_shape.run e1
  obtain ⟨x2, c, hc, hrc, rfl⟩ := read_commitments_shape.run e2
  obtain ⟨x3, ia, hia, hri, rfl⟩ := read_ext_vec_shape.run e3
  obtain ⟨x4, l, hl, hrl, rfl⟩ := read_u8_vec_shape.run e4
  obtain ⟨x5, f, hf, hrf, rfl⟩ := read_fri_proof_shape.run e5
  obtain ⟨x6, q, hq, hrq, rfl⟩ := read_opened_round_shape.run e6
  obtain ⟨x7, pr, hpr, hrpr, rfl⟩ := read_preprocessed_shape.run e7
  obtain ⟨x8, s1, hs1, hrs1, rfl⟩ := read_opened_round_shape.run e8
  obtain ⟨x9, s2, hs2, hrs2, rfl⟩ := read_opened_round_shape.run e9
  subst hr hh
  have y8 := x9
  have y7 := x8.trans y8
  have y6 := x7.trans y7
  have y5 := x6.trans y6
  have y4 := x5.trans y5
  have y3 := x4.trans y4
  have y2 := x3.trans y3
  have y1 := x2.trans y2
  refine ⟨x1.trans y1, ⟨a, c, ia, l, f, q, pr, s1, s2⟩, _,
    ⟨ha, hc, hia, hl, hf, hq, hpr, hs1, hs2⟩,
    ⟨_, _, _, _, _, _, _, _, _, rfl, repU8s_mono y1 hra, repCommitments_mono y2 hrc,
      repExts_mono y3 hri, repU8s_mono y4 hrl, repFri_mono y5 hrf, repRound_mono y6 hrq,
      repPrep_mono y7 hrpr, repRound_mono y8 hrs1, hrs2⟩, tup_eq ?_⟩
  simp only [szProof]
  push_cast
  ring

theorem proof_step : LoopStep "ProofDeserialize::read_proof_vec_n" Enum.proof RepProof
    (ShardProofWf countBound) szProof := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_proof_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repProof_mono read_proof_shape hn e1 sub e2 hr hm hh hc)

theorem read_proof_vec_shape :
    ElemShape "ProofDeserialize::read_proof_vec" RepProofs (ShardProofListWf countBound)
      szProofs :=
  vec_shape repProof_mono proof_step mkProofs proofsL toL_mkProofs fun ob => by
    obtain ⟨m, _, xn, xj, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_proof_vec».obs ob
    exact ⟨m, xn, xj, _, _, ec, el⟩

/-! ## Canonicity checks -/

theorem rep_inv {α : Type} {enm : String} {R : Heap F → α → SourceValue F → Prop} {h : Heap F}
    {xs : List α} {p v : SourceValue F} (hs : RepList enm R h xs p)
    (hl : loadValue h p = .ok v) :
    (xs = [] ∧ v = .construct enm "Nil" []) ∨
    (∃ x xs' hv tp, xs = x :: xs' ∧ v = .construct enm "Cons" [hv, tp] ∧ R h x hv ∧
      RepList enm R h xs' tp) := by
  cases hs with
  | nil cell =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell hr tl =>
    rw [IxVM.Refinement.Ingress.load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, rfl, rfl, hr, tl⟩

/-- **`assert_u64_list_lt_p(xs)`** returning `1` on a word list: every word is below the
Goldilocks order. It leaves the heap. -/
theorem assert_list_lt_p : ∀ (xs : List U64Bytes) {p r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepList Enum.word RepU64 h xs p →
    ObsFn W "ProofDeserialize::assert_u64_list_lt_p" [p] h r h' cs →
    h' = h ∧ (r = .field 1 → ∀ x ∈ xs, glLtPBytes x = 1)
  | xs, p, r, h, h', cs, hs, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::assert_u64_list_lt_p».obs ev with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, ld, eg, hv, er, -⟩
    · rcases rep_inv hs ld with ⟨rfl, -⟩ | ⟨x, xs', hv, tp, rfl, he, -⟩
      · exact ⟨hh, fun _ x hx => absurd hx (by simp)⟩
      · simp at he
    · rcases rep_inv hs ld with ⟨rfl, he⟩ | ⟨x, xs', xv, tp, rfl, he, hxv, htl⟩
      · simp at he
      · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨rfl, hx⟩ := hxv
        obtain ⟨rfl, hlt⟩ := gl_lt_p_word hx eg
        obtain ⟨rfl, hrest⟩ := assert_list_lt_p xs' htl er
        refine ⟨rfl, fun h1 y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (hlt hv).2
        · exact hrest h1 y hy

/-- **`assert_u64_list_list_lt_p(xss)`** returning `1`: every word of every list is below the
Goldilocks order. It leaves the heap. -/
theorem assert_list_list_lt_p : ∀ (xss : List U64List) {p r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepList Enum.words RepWords h xss p →
    ObsFn W "ProofDeserialize::assert_u64_list_list_lt_p" [p] h r h' cs →
    h' = h ∧ (r = .field 1 → ∀ xs ∈ xss, AllLtP xs)
  | xss, p, r, h, h', cs, hs, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::assert_u64_list_list_lt_p».obs ev with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, ld, eg, hv, er, -⟩
    · rcases rep_inv hs ld with ⟨rfl, -⟩ | ⟨x, xs', hv, tp, rfl, he, -⟩
      · exact ⟨hh, fun _ x hx => absurd hx (by simp)⟩
      · simp at he
    · rcases rep_inv hs ld with ⟨rfl, he⟩ | ⟨x, xs', xv, tp, rfl, he, hxv, htl⟩
      · simp at he
      · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨rfl, hlt⟩ := assert_list_lt_p _ hxv eg
        obtain ⟨rfl, hrest⟩ := assert_list_list_lt_p xs' htl er
        refine ⟨rfl, fun h1 y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt hv
        · exact hrest h1 y hy

/-! ## Headers and messages -/

/-- **`read_header(i)`**: a shard header; its claims are asserted below the Goldilocks
order. -/
theorem read_header_shape :
    ElemShape "ProofDeserialize::read_header" RepHeader (ShardHeaderWf countBound) szHeader := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e1, e2, e3, e4, ea, hv, hr, hh, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_header».obs ob
  obtain ⟨x1, a, ha, hra, rfl⟩ := read_active_shape.run e1
  obtain ⟨x2, s, hs, hrs, rfl⟩ := read_merkle_cap_at_shape.run e2
  obtain ⟨x3, l, hl, hrl, rfl⟩ := read_u8_vec_shape.run e3
  obtain ⟨x4, c, hc, hrc, rfl⟩ := read_u64_vec_vec_shape.run e4
  obtain ⟨rfl, hlt⟩ := assert_list_list_lt_p _ hrc ea
  subst hr hh
  refine ⟨x1.trans (x2.trans (x3.trans x4)), ⟨a, s, l, c⟩, _,
    ⟨ha, hs, hl, hc, hlt hv⟩,
    ⟨_, _, _, _, rfl, repU8s_mono (x2.trans (x3.trans x4)) hra,
      repDigests_mono (x3.trans x4) hrs, repU8s_mono x4 hrl, hrc⟩, tup_eq ?_⟩
  simp only [szHeader]
  push_cast
  ring

theorem header_step : LoopStep "ProofDeserialize::read_header_vec_n" Enum.header RepHeader
    (ShardHeaderWf countBound) szHeader := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_header_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repHeader_mono read_header_shape hn e1 sub e2 hr hm hh hc)

theorem read_header_vec_shape :
    ElemShape "ProofDeserialize::read_header_vec" RepHeaders (ShardHeaderListWf countBound)
      szHeaders :=
  vec_shape repHeader_mono header_step mkHeaders headersL toL_mkHeaders fun ob => by
    obtain ⟨m, _, xn, xj, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_header_vec».obs ob
    exact ⟨m, xn, xj, _, _, ec, el⟩

/-- **`read_message(i)`**: a message; its arguments and multiplicity are asserted below the
Goldilocks order. -/
theorem read_message_shape :
    ElemShape "ProofDeserialize::read_message" RepMessage (BatchMessageWf countBound)
      szMessage := by
  intro i h h' r ev
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    e1, ea, hv, e2, eg, hv2, hr, hh, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_message».obs ob
  obtain ⟨x1, a, ha, hra, rfl⟩ := read_u64_vec_shape.run e1
  obtain ⟨rfl, hlt⟩ := assert_list_lt_p _ hra ea
  obtain ⟨x2, q, hq, hrq, rfl⟩ := u64_elem.run e2
  obtain ⟨rfl, -⟩ := hrq
  obtain ⟨rfl, hlq⟩ := gl_lt_p_word hq eg
  subst hr hh
  refine ⟨x1.trans x2, ⟨a, q⟩, _, ⟨ha, hlt hv, hq, (hlq hv2).2⟩,
    ⟨_, rfl, repWords_mono x2 hra, hq⟩, tup_eq ?_⟩
  simp only [szMessage]
  push_cast
  ring

theorem message_step : LoopStep "ProofDeserialize::read_message_vec_n" Enum.message RepMessage
    (BatchMessageWf countBound) szMessage := by
  intro i n h h' r cs ev
  rcases MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_message_vec_n».obs ev with
    ⟨_, hn, hr, hm, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hn, e1, sub, e2, hr, hm, hh, hc⟩
  · exact .inl (std_nil hn hr hm hh)
  · exact .inr (std_cons repMessage_mono read_message_shape hn e1 sub e2 hr hm hh hc)

theorem read_message_vec_shape :
    ElemShape "ProofDeserialize::read_message_vec" RepMessages (BatchMessageListWf countBound)
      szMessages :=
  vec_shape repMessage_mono message_step mkMessages messagesL toL_mkMessages fun ob => by
    obtain ⟨m, _, xn, xj, _, ec, el, -⟩ := MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_message_vec».obs ob
    exact ⟨m, xn, xj, _, _, ec, el⟩

/-! ## The batch -/

/-- **`ProofDeserialize::read_batch(i, pin)`** on the key's pinning flag `pin` returns a
well-formed mirror batch proof `B` (`BatchProofOk pin B`: every byte a byte, every word eight
bytes, every extension coordinate canonical, one digest per cap, claims and messages below the
Goldilocks order, the pinned values read exactly under pinning, every list shorter than `2^56`),
represented in an extension of the heap, and the cursor after its `szBatch pin B` bytes. -/
theorem read_batch_shape {i : F} {pin : Nat} (hpin : Canon pin) {r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn W "ProofDeserialize::read_batch" [.field i, natV pin] h r h') :
    Heap.Extends h h' ∧ ∃ (B : BatchProof) (bv : SourceValue F), BatchProofOk pin B ∧
      RepBatch h' B bv ∧ r = .tuple [bv, .field (i + (szBatch pin B : F))] := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, seg, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«ProofDeserialize::read_batch».obs ob
  obtain ⟨x1, hs, hhs, hrh, rfl⟩ := read_header_vec_shape.run e1
  obtain ⟨x2, ms, hms, hrm, rfl⟩ := read_message_vec_shape.run e2
  obtain ⟨x3, ps, hps, hrp, rfl⟩ := read_proof_vec_shape.run e3
  subst hr hh
  rcases seg with ⟨_, hp0, hr, hm, hh, -⟩ | ⟨_, -, hp1, er, -⟩
  · have hpin0 : pin = 0 :=
      natCast_inj hpin (by unfold Canon p; norm_num) (by simpa using Value.field.inj hp0)
    subst hpin0
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, rfl⟩ := hr
    subst hh hm
    refine ⟨x1.trans (x2.trans (x3.trans (Heap.Extends.snoc _ _))), ⟨hs, ms, ps, .nil⟩, _,
      ⟨hhs, hms, hps, .inl ⟨rfl, rfl⟩⟩,
      ⟨_, _, _, _, rfl, repHeaders_mono (x2.trans (x3.trans (Heap.Extends.snoc _ _))) hrh,
        repMessages_mono (x3.trans (Heap.Extends.snoc _ _)) hrm,
        repProofs_mono (Heap.Extends.snoc _ _) hrp,
        RepLinkedList.nil (addr := List.length _) (by simp)⟩, tup_eq ?_⟩
    simp only [szBatch, szPinned]
    push_cast
    ring
  · have hpin1 : pin = 1 :=
      natCast_inj hpin (by unfold Canon p; norm_num) (by simpa using Value.field.inj hp1)
    subst hpin1
    obtain ⟨x4, rr, hrr, hrep, rfl⟩ := read_opened_round_shape.run er
    refine ⟨x1.trans (x2.trans (x3.trans x4)), ⟨hs, ms, ps, rr⟩, _,
      ⟨hhs, hms, hps, .inr ⟨rfl, hrr⟩⟩,
      ⟨_, _, _, _, rfl, repHeaders_mono (x2.trans (x3.trans x4)) hrh,
        repMessages_mono (x3.trans x4) hrm, repProofs_mono x4 hrp, hrep⟩, tup_eq ?_⟩
    simp only [szBatch, szPinned]
    push_cast
    ring

end Refine.ProofDes
