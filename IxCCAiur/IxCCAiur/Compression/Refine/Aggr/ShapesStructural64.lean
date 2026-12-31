import IxCCAiur.Compression.Refine.Aggr.ShapesPath64

/-! # Structural merge of complete 64-byte addresses

Each constructor records the exact checked choice for this visit to a candidate.
These records make no assumption that IO returns identical bytes on repeated visits. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open Refine.Aggr.B2M16 (Addr64 RepAddr64)
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open WireBridge (ofBytes)

/-- A successful discharge requires a right-only candidate. -/
theorem discharge_choice64_right_only {a l r : Addr64} {s : Nat} {bytes : ByteList}
    (h : aggrVerifyDischargeChoice64 a s l r bytes = ⟨1, 1, .nil⟩) : s = 2 := by
  have result := aggrVerifyDischargeChoice64_sound a s l r bytes (by rw [h])
  dsimp only at result
  rw [h] at result
  rcases result with bad | ⟨_, src, _⟩
  · cases bad
  · exact src

inductive StructuralMerge64 (leftRoot rightRoot : Addr64) :
    List Addr64 → List Addr64 → List Addr64 → Prop where
  | done : StructuralMerge64 leftRoot rightRoot [] [] []
  | carry {L M lr rr O a s} (bytes : List UInt8)
      (next : aggrNextAssumption64 L M = .more a s lr rr)
      (check : aggrVerifyDischargeChoice64 a s leftRoot rightRoot (ofBytes bytes) = ⟨1, 0, .nil⟩)
      (tail : StructuralMerge64 leftRoot rightRoot lr rr O) :
      StructuralMerge64 leftRoot rightRoot L M (a :: O)
  | discharge {L M lr rr O a} (bytes : List UInt8)
      (next : aggrNextAssumption64 L M = .more a 2 lr rr)
      (check : aggrVerifyDischargeChoice64 a 2 leftRoot rightRoot (ofBytes bytes) = ⟨1, 1, .nil⟩)
      (tail : StructuralMerge64 leftRoot rightRoot lr rr O) :
      StructuralMerge64 leftRoot rightRoot L M O

private theorem next64_done {L M : List Addr64} (h : aggrNextAssumption64 L M = .done) :
    L = [] ∧ M = [] := by
  cases L <;> cases M <;> simp [aggrNextAssumption64] at h ⊢
  split_ifs at h

theorem assert_structural_difference64_execution : ∀ (n : Nat) (L M O : List Addr64)
    {leftRoot rightRoot : Addr64} {x y lr rr o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL64 h L x → RepAL64 h M y →
    RepAddr64 h leftRoot lr → RepAddr64 h rightRoot rr → RepAL64 h O o →
    ObsFn W "Aggregation::aggr_assert_structural_difference" [x, y, lr, rr, o] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ StructuralMerge64 leftRoot rightRoot L M O
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _, _, _, _, _, _, _ => by omega
  | n + 1, L, M, O, leftRoot, rightRoot, x, y, lr, rr, o, r, h, h', cs,
      hn, hx, hy, hl, hr, ho, ob, hb => by
    cases «Aggregation::aggr_assert_structural_difference».obs ob with
    | Done m cs1 nx ld _ hh _ =>
      subst hh
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      obtain rfl := repAL64_nil ho ld
      refine ⟨Heap.Extends.refl _, ?_⟩
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done =>
        obtain ⟨rfl, rfl⟩ := next64_done hgN
        exact .done
      | more c s lr' rr' =>
        obtain ⟨_, _, _, he, -⟩ := hN
        simp [nextEnum] at he
    | More_n1 m1 cs1 cand src lrV rrV m2 cs2 cs3 nx dc rec hcs =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done => simp [RepNext64, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv', rv', he, hc, hlr, hrr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        have hsCanon : Canon s := lt_of_le_of_lt (next64_src_le L M hgN) (by decide)
        obtain ⟨eDc, cb, v, hv01, hfv, hdc⟩ :=
          discharge_choice64_refines hsCanon hc hl hr dc (by rw [hcs] at hb; exact hb.mono fun x hx => by simp [hx])
        have hv1 : v = 1 := eq_one_of_natV hv01 hfv.symm
        subst hv1
        have hlen := next64_len L M hgN
        obtain ⟨eRec, hrec⟩ := assert_structural_difference64_execution n lr' rr' O
          (by omega) (repAL64_mono eDc hlr) (repAL64_mono eDc hrr)
          (hl.mono eDc) (hr.mono eDc) (repAL64_mono eDc ho)
          rec (by rw [hcs] at hb; exact hb.mono fun x hx => by simp [hx])
        obtain rfl := discharge_choice64_right_only hdc
        exact ⟨eDc.trans eRec, .discharge cb hgN hdc hrec⟩
    | More_other m1 cs1 cand src lrV rrV vdc m2 cs2 act orest veq m3 cs3 cs4
        nx dc hne1 ld aeq hveq rec hcs =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done => simp [RepNext64, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv', rv', he, hc, hlr, hrr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        have hsCanon : Canon s := lt_of_le_of_lt (next64_src_le L M hgN) (by decide)
        obtain ⟨eDc, cb, v, hv01, rfl, hdc⟩ :=
          discharge_choice64_refines hsCanon hc hl hr dc (by rw [hcs] at hb; exact hb.mono fun x hx => by simp [hx])
        have hv0 : v = 0 := hv01.resolve_right fun h1 => hne1 (by simp [natV, h1])
        subst hv0
        obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons (repAL64_mono eDc ho) ld
        obtain ⟨rfl, rfl⟩ := address_eq64_refines (hc.mono eDc) hg aeq
        have heq1 := addr64_eq_of_natV_one hveq
        subst g
        have hlen := next64_len L M hgN
        obtain ⟨eRec, hrec⟩ := assert_structural_difference64_execution n lr' rr' G
          (by omega) (repAL64_mono eDc hlr) (repAL64_mono eDc hrr)
          (hl.mono eDc) (hr.mono eDc) hG
          rec (by rw [hcs] at hb; exact hb.mono fun x hx => by simp [hx])
        exact ⟨eDc.trans eRec, .carry cb hgN hdc hrec⟩

/-- **`Aggregation::aggr_assert_structural_difference` records all checked choices.** -/
theorem assert_structural_difference64_execution' {L M O : List Addr64}
    {leftRoot rightRoot : Addr64} {x y lr rr o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (hl : RepAddr64 h leftRoot lr) (hr : RepAddr64 h rightRoot rr) (ho : RepAL64 h O o)
    (ob : ObsFn W "Aggregation::aggr_assert_structural_difference" [x, y, lr, rr, o] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ StructuralMerge64 leftRoot rightRoot L M O := by
  exact assert_structural_difference64_execution (L.length + M.length + 1) L M O (by omega) hx hy hl hr ho ob hb

private theorem next64_split {L M lr rr : List Addr64} {a : Addr64} {s : Nat}
    (h : aggrNextAssumption64 L M = .more a s lr rr) :
    (s = 0 ∧ L = a :: lr ∧ M = rr) ∨
    (s = 1 ∧ L = a :: lr ∧ M = a :: rr) ∨
    (s = 2 ∧ L = lr ∧ M = a :: rr) := by
  cases L with
  | nil =>
    cases M with
    | nil => cases h
    | cons b br =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  | cons b bl =>
    cases M with
    | nil =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      exact .inl ⟨rfl, rfl, rfl⟩
    | cons c cr =>
      by_cases hz : aggrAddressOrder64 b c = 0
      · simp [aggrNextAssumption64, hz] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact .inl ⟨rfl, rfl, rfl⟩
      by_cases ho : aggrAddressOrder64 b c = 1
      · simp [aggrNextAssumption64, ho] at h
        have eq := (aggrAddressOrder64_eq_one b c).mp ho
        subst c
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact .inr (.inl ⟨rfl, rfl, rfl⟩)
      · simp [aggrNextAssumption64, hz, ho] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact .inr (.inr ⟨rfl, rfl, rfl⟩)

/-- Every left assumption survives. Each right assumption either survives or
comes with a checked choice proving a path to the left root. No new element
can enter the output. -/
theorem StructuralMerge64.membership {l r : Addr64} {L M O : List Addr64}
    (run : StructuralMerge64 l r L M O) (x : Addr64) :
    (x ∈ L → x ∈ O) ∧
    (x ∈ M → x ∈ O ∨ ∃ bs : List UInt8,
      aggrVerifyDischargeChoice64 x 2 l r (ofBytes bs) = ⟨1, 1, .nil⟩) ∧
    (x ∈ O → x ∈ L ∨ x ∈ M) := by
  induction run with
  | done => simp
  | carry bytes next check tail ih =>
    rcases next64_split next with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · refine ⟨?_, fun hx => (ih.2.1 hx).imp_left (List.mem_cons_of_mem _), ?_⟩
      · intro hx
        exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right ih.1)
      · intro hx
        rcases List.mem_cons.mp hx with he | ht
        · exact .inl (List.mem_cons.mpr (.inl he))
        · exact (ih.2.2 ht).imp_left (List.mem_cons_of_mem _)
    · refine ⟨?_, ?_, ?_⟩
      · intro hx
        exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right ih.1)
      · intro hx
        rcases List.mem_cons.mp hx with he | ht
        · exact .inl (List.mem_cons.mpr (.inl he))
        · exact (ih.2.1 ht).imp_left (List.mem_cons_of_mem _)
      · intro hx
        rcases List.mem_cons.mp hx with he | ht
        · exact .inl (List.mem_cons.mpr (.inl he))
        · exact (ih.2.2 ht).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · refine ⟨fun hx => (List.mem_cons_of_mem _) (ih.1 hx), ?_, ?_⟩
      · intro hx
        rcases List.mem_cons.mp hx with he | ht
        · exact .inl (List.mem_cons.mpr (.inl he))
        · exact (ih.2.1 ht).imp_left (List.mem_cons_of_mem _)
      · intro hx
        rcases List.mem_cons.mp hx with he | ht
        · exact .inr (List.mem_cons.mpr (.inl he))
        · exact (ih.2.2 ht).imp_right (List.mem_cons_of_mem _)
  | discharge bytes next check tail ih =>
    rcases next64_split next with ⟨h, -⟩ | ⟨h, -⟩ | ⟨_, rfl, rfl⟩
    · cases h
    · cases h
    · refine ⟨ih.1, ?_, fun hx => (ih.2.2 hx).imp_right (List.mem_cons_of_mem _)⟩
      intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr ⟨bytes, check⟩
      · exact ih.2.1 hx

end Refine.Aggregation
