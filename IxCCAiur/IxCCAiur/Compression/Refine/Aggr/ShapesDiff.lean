import IxCCAiur.Compression.Refine.Aggr.ShapesUnion

/-! # The flat assumption difference on 64-byte `B2M16` addresses (`Refine.Aggregation`)

`Aggregation::aggr_assert_difference(left, right, left_subjects, output)` merges two sorted
64-byte `B2M16` assumption lists (`aggr_next_assumption`), drops every right-only candidate
(`source = 2`) found in the sorted subject list (`aggr_seek_subject`), preserves all left-only
(`source = 0`) and shared (`source = 1`) candidates, and checks that the remaining candidates are
`output`, in order. Against the 64-byte pure mirrors:

* `next_assumption_refines`: `aggr_next_assumption` is `aggrNextAssumption64` (`RepNext64`);
* `seek_subject_refines`: `aggr_seek_subject` is `aggrSeekSubject64`;
* `assert_difference_refines` / `assert_difference_refines'`: `aggr_assert_difference` is
  `aggrAssertDifference64Fuel` at every fuel above the two assumption lengths, in particular
  `aggrAssertDifference64` (`aggrAssertDifference64_sound`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open Refine.Aggr.B2M16 (Addr64 RepAddr64 address64_eq_refines)

/-- The deployed enum `Aggregation::AggrNextAssumption`. -/
def nextEnum : String := "Aggregation::AggrNextAssumption"

/-- Merge-cursor step for two sorted 64-byte `B2M16` assumption lists
(`Aggregation::AggrNextAssumption`). -/
inductive NextAssumption64 where
  | done
  | more (candidate : Addr64) (source : Nat) (leftRest rightRest : List Addr64)
  deriving BEq, DecidableEq, Repr

/-- Result of seeking a 64-byte target in a sorted subject list
(`Aggregation::aggr_seek_subject`). -/
structure SeekSubjectOut64 where
  found : Nat
  rest : List Addr64
  deriving BEq, DecidableEq, Repr

/-- **A deployed merge step** holding the 64-byte mirror's `NextAssumption64`. -/
def RepNext64 (h : Heap F) : NextAssumption64 → SourceValue F → Prop
  | .done, v => v = .construct nextEnum "Done" []
  | .more c s lr rr, v => ∃ cv lv rv, v = .construct nextEnum "More" [cv, natV s, lv, rv] ∧
      RepAddr64 h c cv ∧ RepAL64 h lr lv ∧ RepAL64 h rr rv

/-- Pop the minimum next assumption from two sorted 64-byte lists
(`Aggregation::aggr_next_assumption`): `source = 0` (left only), `1` (both), `2` (right only). -/
def aggrNextAssumption64 (left right : List Addr64) : NextAssumption64 :=
  match left with
  | [] =>
    match right with
    | [] => .done
    | b :: br => .more b 2 [] br
  | a :: ar =>
    match right with
    | [] => .more a 0 ar []
    | b :: br =>
      let ord := aggrAddressOrder64 a b
      if ord = 0 then .more a 0 ar (b :: br)
      else if ord = 1 then .more a 1 ar br
      else .more b 2 (a :: ar) br

/-- Seek `target` inside a sorted 64-byte subject list (`Aggregation::aggr_seek_subject`). -/
def aggrSeekSubject64 (target : Addr64) : List Addr64 → SeekSubjectOut64
  | [] => ⟨0, []⟩
  | subj :: rest =>
    let ord := aggrAddressOrder64 subj target
    if ord = 0 then aggrSeekSubject64 target rest
    else if ord = 1 then ⟨1, rest⟩
    else ⟨0, subj :: rest⟩

/-- Pure 64-byte mirror of `Aggregation::aggr_assert_difference`. -/
def aggrAssertDifference64Fuel : Nat → List Addr64 → List Addr64 → List Addr64 → List Addr64 → Nat
  | 0, _, _, _, _ => 0
  | fuel + 1, left, right, leftSubjects, output =>
    match aggrNextAssumption64 left right with
    | .done =>
      match output with
      | [] => 1
      | _ :: _ => 0
    | .more cand source leftRest rightRest =>
      if source = 2 then
        let seek := aggrSeekSubject64 cand leftSubjects
        if seek.found = 1 then
          aggrAssertDifference64Fuel fuel leftRest rightRest seek.rest output
        else
          match output with
          | [] => 0
          | actual :: outRest =>
            if cand = actual then
              aggrAssertDifference64Fuel fuel leftRest rightRest seek.rest outRest
            else 0
      else
        match output with
        | [] => 0
        | actual :: outRest =>
          if cand = actual then
            aggrAssertDifference64Fuel fuel leftRest rightRest leftSubjects outRest
          else 0

/-- Pure 64-byte `aggrAssertDifference64` with sufficient structural fuel. -/
def aggrAssertDifference64 (left right leftSubjects output : List Addr64) : Nat :=
  aggrAssertDifference64Fuel (left.length + right.length + 1) left right leftSubjects output

/-! ## Pure specifications of `aggrNextAssumption64`, `aggrSeekSubject64`, and `aggrAssertDifference64` -/

/-- Each merge step removes at least one candidate. -/
theorem next64_len (L M : List Addr64) {c : Addr64} {s : Nat} {lr rr : List Addr64}
    (e : aggrNextAssumption64 L M = .more c s lr rr) :
    lr.length + rr.length < L.length + M.length := by
  cases L with
  | nil =>
    cases M with
    | nil => simp [aggrNextAssumption64] at e
    | cons g G =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at e
      obtain ⟨-, -, rfl, rfl⟩ := e
      simp
  | cons d D =>
    cases M with
    | nil =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at e
      obtain ⟨-, -, rfl, rfl⟩ := e
      simp
    | cons g G =>
      simp only [aggrNextAssumption64] at e
      split_ifs at e <;> simp only [NextAssumption64.more.injEq] at e <;>
        (obtain ⟨-, -, rfl, rfl⟩ := e; simp only [List.length_cons]; omega)

/-- The source tag produced by `aggrNextAssumption64` is in `{0, 1, 2}`. -/
theorem next64_src_le (L M : List Addr64) {c : Addr64} {s : Nat} {lr rr : List Addr64}
    (e : aggrNextAssumption64 L M = .more c s lr rr) : s ≤ 2 := by
  cases L with
  | nil =>
    cases M with
    | nil => simp [aggrNextAssumption64] at e
    | cons g G =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at e
      omega
  | cons d D =>
    cases M with
    | nil =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at e
      omega
    | cons g G =>
      simp only [aggrNextAssumption64] at e
      split_ifs at e <;> simp only [NextAssumption64.more.injEq] at e <;> omega

theorem aggrNextAssumption64_lt_rest {L M : List Addr64}
    (hsL : StrictSorted64 L) (hsR : StrictSorted64 M)
    {cand : Addr64} {src : Nat} {lr rr : List Addr64}
    (hna : aggrNextAssumption64 L M = .more cand src lr rr) :
    (∀ x ∈ lr, addr64Key cand < addr64Key x) ∧ (∀ x ∈ rr, addr64Key cand < addr64Key x) := by
  cases L with
  | nil =>
    cases M with
    | nil => simp [aggrNextAssumption64] at hna
    | cons b br =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at hna
      obtain ⟨rfl, -, rfl, rfl⟩ := hna
      exact ⟨(fun _ hx => by cases hx), hsR.1⟩
  | cons a ar =>
    cases M with
    | nil =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at hna
      obtain ⟨rfl, -, rfl, rfl⟩ := hna
      exact ⟨hsL.1, fun _ hx => by cases hx⟩
    | cons b br =>
      simp only [aggrNextAssumption64] at hna
      by_cases h0 : aggrAddressOrder64 a b = 0
      · simp only [h0, ↓reduceIte, NextAssumption64.more.injEq] at hna
        obtain ⟨rfl, -, rfl, rfl⟩ := hna
        have hlt := (aggrAddressOrder64_spec a b).1.mp h0
        refine ⟨hsL.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hlt
        · exact Nat.lt_trans hlt (hsR.1 x htl)
      · simp only [h0, ↓reduceIte] at hna
        by_cases h1 : aggrAddressOrder64 a b = 1
        · simp only [h1, ↓reduceIte, NextAssumption64.more.injEq] at hna
          obtain ⟨rfl, -, rfl, rfl⟩ := hna
          have hab := (aggrAddressOrder64_spec a b).2.1.mp h1
          rw [← hab] at hsR
          exact ⟨hsL.1, hsR.1⟩
        · simp only [h1, ↓reduceIte, NextAssumption64.more.injEq] at hna
          obtain ⟨rfl, -, rfl, rfl⟩ := hna
          have h2 : aggrAddressOrder64 a b = 2 := order64_eq_two h0 h1
          have hgt := (aggrAddressOrder64_spec a b).2.2.mp h2
          refine ⟨fun x hx => ?_, hsR.1⟩
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hgt
          · exact Nat.lt_trans hgt (hsL.1 x htl)

theorem aggrNextAssumption64_sub {L M : List Addr64}
    {cand : Addr64} {src : Nat} {lr rr : List Addr64}
    (hna : aggrNextAssumption64 L M = .more cand src lr rr) :
    (cand ∈ L ∨ cand ∈ M) ∧ (∀ x ∈ lr, x ∈ L) ∧ (∀ x ∈ rr, x ∈ M) := by
  cases L with
  | nil =>
    cases M with
    | nil => simp [aggrNextAssumption64] at hna
    | cons b br =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at hna
      obtain ⟨rfl, -, rfl, rfl⟩ := hna
      exact ⟨.inr List.mem_cons_self, (fun _ h => by cases h),
        (fun _ h => List.mem_cons_of_mem _ h)⟩
  | cons a ar =>
    cases M with
    | nil =>
      simp only [aggrNextAssumption64, NextAssumption64.more.injEq] at hna
      obtain ⟨rfl, -, rfl, rfl⟩ := hna
      exact ⟨.inl List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h, fun _ h => by cases h⟩
    | cons b br =>
      simp only [aggrNextAssumption64] at hna
      split_ifs at hna <;> simp only [NextAssumption64.more.injEq] at hna <;>
        obtain ⟨rfl, -, rfl, rfl⟩ := hna
      · exact ⟨.inl List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
      · exact ⟨.inl List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h,
          fun _ h => List.mem_cons_of_mem _ h⟩
      · exact ⟨.inr List.mem_cons_self, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩

/-- Structural specification of `aggrNextAssumption64` on strictly sorted 64-byte lists. -/
theorem aggrNextAssumption64_spec {L M : List Addr64}
    (hsL : StrictSorted64 L) (hsR : StrictSorted64 M) :
    match aggrNextAssumption64 L M with
    | .done => L = [] ∧ M = []
    | .more cand src lr rr =>
      StrictSorted64 lr ∧ StrictSorted64 rr ∧
      (src = 0 ∨ src = 1 ∨ src = 2) ∧
      (src = 0 → cand ∈ L ∧ cand ∉ M ∧ (∀ x, x ∈ L ↔ x = cand ∨ x ∈ lr) ∧ rr = M) ∧
      (src = 1 → cand ∈ L ∧ cand ∈ M ∧ (∀ x, x ∈ L ↔ x = cand ∨ x ∈ lr) ∧
        (∀ x, x ∈ M ↔ x = cand ∨ x ∈ rr)) ∧
      (src = 2 → cand ∉ L ∧ cand ∈ M ∧ lr = L ∧ (∀ x, x ∈ M ↔ x = cand ∨ x ∈ rr)) := by
  cases L with
  | nil =>
    cases M with
    | nil => simp [aggrNextAssumption64]
    | cons b br =>
      dsimp only [aggrNextAssumption64]
      exact ⟨trivial, hsR.2, .inr (.inr rfl), fun h => by omega, fun h => by omega,
        fun _ => ⟨by simp, List.mem_cons_self, rfl, fun x => List.mem_cons⟩⟩
  | cons a ar =>
    cases M with
    | nil =>
      dsimp only [aggrNextAssumption64]
      exact ⟨hsL.2, trivial, .inl rfl,
        fun _ => ⟨List.mem_cons_self, by simp, fun x => List.mem_cons, rfl⟩,
        fun h => by omega, fun h => by omega⟩
    | cons b br =>
      dsimp only [aggrNextAssumption64]
      split_ifs with h0 h1
      · have hlt := (aggrAddressOrder64_spec a b).1.mp h0
        have haNotM : a ∉ b :: br := fun hm => by
          rcases List.mem_cons.mp hm with rfl | htl
          · exact Nat.lt_irrefl _ hlt
          · exact Nat.lt_irrefl _ (Nat.lt_trans hlt (hsR.1 a htl))
        exact ⟨hsL.2, hsR, .inl rfl,
          fun _ => ⟨List.mem_cons_self, haNotM, fun x => List.mem_cons, rfl⟩,
          fun h => by omega, fun h => by omega⟩
      · have hab := (aggrAddressOrder64_spec a b).2.1.mp h1
        subst hab
        exact ⟨hsL.2, hsR.2, .inr (.inl rfl), fun h => by omega,
          fun _ => ⟨List.mem_cons_self, List.mem_cons_self, fun x => List.mem_cons,
            fun x => List.mem_cons⟩,
          fun h => by omega⟩
      · have h2 : aggrAddressOrder64 a b = 2 := order64_eq_two h0 h1
        have hgt := (aggrAddressOrder64_spec a b).2.2.mp h2
        have hbNotL : b ∉ a :: ar := fun hm => by
          rcases List.mem_cons.mp hm with rfl | htl
          · exact Nat.lt_irrefl _ hgt
          · exact Nat.lt_irrefl _ (Nat.lt_trans hgt (hsL.1 b htl))
        exact ⟨hsL, hsR.2, .inr (.inr rfl), fun h => by omega, fun h => by omega,
          fun _ => ⟨hbNotL, List.mem_cons_self, rfl, fun x => List.mem_cons⟩⟩

theorem seek64_found_01 (t : Addr64) : ∀ S : List Addr64,
    (aggrSeekSubject64 t S).found = 0 ∨ (aggrSeekSubject64 t S).found = 1
  | [] => by simp [aggrSeekSubject64]
  | a :: S => by
    simp only [aggrSeekSubject64]
    split_ifs
    · exact seek64_found_01 t S
    · simp
    · simp

theorem aggrSeekSubject64_spec (t : Addr64) : ∀ {S : List Addr64}, StrictSorted64 S →
    StrictSorted64 (aggrSeekSubject64 t S).rest ∧
    ((aggrSeekSubject64 t S).found = 1 → t ∈ S) ∧
    (∀ x ∈ (aggrSeekSubject64 t S).rest, x ∈ S)
  | [], _ => ⟨trivial, fun h => by simp [aggrSeekSubject64] at h, fun _ h => h⟩
  | a :: S, hs => by
    simp only [aggrSeekSubject64]
    by_cases h0 : aggrAddressOrder64 a t = 0
    · simp only [h0, ↓reduceIte]
      obtain ⟨hs', hf, hsub⟩ := aggrSeekSubject64_spec t hs.2
      exact ⟨hs', fun h => List.mem_cons_of_mem _ (hf h),
        fun x hx => List.mem_cons_of_mem _ (hsub x hx)⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : aggrAddressOrder64 a t = 1
      · simp only [h1, ↓reduceIte]
        have hat := (aggrAddressOrder64_spec a t).2.1.mp h1
        subst hat
        exact ⟨hs.2, fun _ => List.mem_cons_self, fun _ hx => List.mem_cons_of_mem _ hx⟩
      · simp only [h1, ↓reduceIte]
        exact ⟨hs, (fun h => by cases h), fun _ hx => hx⟩

theorem aggrAssertDifference64Fuel_sound :
    ∀ (fuel : Nat) (L M S O : List Addr64),
      StrictSorted64 L → StrictSorted64 M → StrictSorted64 S →
      aggrAssertDifference64Fuel fuel L M S O = 1 →
      (∀ a ∈ L, a ∈ O) ∧ (∀ a ∈ M, a ∉ O → a ∈ S) ∧ (∀ a ∈ O, a ∈ L ∨ a ∈ M)
  | 0, _, _, _, _, _, _, _, h => by simp [aggrAssertDifference64Fuel] at h
  | fuel + 1, L, M, S, O, hsL, hsM, hsS, h => by
    unfold aggrAssertDifference64Fuel at h
    have hsp := aggrNextAssumption64_spec hsL hsM
    cases hna : aggrNextAssumption64 L M with
    | done =>
      simp only [hna] at h hsp
      obtain ⟨rfl, rfl⟩ := hsp
      cases O with
      | nil =>
        exact ⟨(fun _ ha => by cases ha), (fun _ ha _ => by cases ha), (fun _ ha => by cases ha)⟩
      | cons _ _ => cases h
    | more cand src lr rr =>
      simp only [hna] at h hsp
      obtain ⟨hslr, hsrr, hsrc, hs0, hs1, hs2⟩ := hsp
      obtain ⟨hcmem, hlrSub, hrrSub⟩ := aggrNextAssumption64_sub hna
      by_cases h2 : src = 2
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨hcNotL, hcM, rfl, hMiff⟩ := hs2 h2
        obtain ⟨hsSr, hfound, hSrSub⟩ := aggrSeekSubject64_spec cand hsS
        by_cases hf : (aggrSeekSubject64 cand S).found = 1
        · simp only [hf, ↓reduceIte] at h
          obtain ⟨ihL, ihM, ihO⟩ :=
            aggrAssertDifference64Fuel_sound fuel lr rr (aggrSeekSubject64 cand S).rest O
              hslr hsrr hsSr h
          refine ⟨ihL, fun a ha hna => ?_, fun a ha => (ihO a ha).imp id (hrrSub a)⟩
          rcases (hMiff a).mp ha with rfl | hrr
          · exact hfound hf
          · exact hSrSub a (ihM a hrr hna)
        · simp only [hf, ↓reduceIte] at h
          cases O with
          | nil => cases h
          | cons act outRest =>
            dsimp only at h
            split_ifs at h with hca
            subst hca
            obtain ⟨ihL, ihM, ihO⟩ :=
              aggrAssertDifference64Fuel_sound fuel lr rr (aggrSeekSubject64 cand S).rest outRest
                hslr hsrr hsSr h
            refine ⟨fun a ha => List.mem_cons_of_mem _ (ihL a ha),
              fun a ha hna => ?_,
              fun a ha => ?_⟩
            · rcases (hMiff a).mp ha with rfl | hrr
              · exact absurd List.mem_cons_self hna
              · exact hSrSub a (ihM a hrr fun hm => hna (List.mem_cons_of_mem _ hm))
            · rcases List.mem_cons.mp ha with rfl | htl
              · exact .inr hcM
              · exact (ihO a htl).imp id (hrrSub a)
      · simp only [h2, ↓reduceIte] at h
        cases O with
        | nil => cases h
        | cons act outRest =>
          dsimp only at h
          split_ifs at h with hca
          subst hca
          obtain ⟨ihL, ihM, ihO⟩ :=
            aggrAssertDifference64Fuel_sound fuel lr rr S outRest hslr hsrr hsS h
          rcases hsrc with rfl | rfl | rfl
          · obtain ⟨hcL, _, hLiff, rfl⟩ := hs0 rfl
            refine ⟨fun a ha => ?_, fun a ha hna => ?_, fun a ha => ?_⟩
            · rcases (hLiff a).mp ha with rfl | hlr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ihL a hlr)
            · exact ihM a ha fun hm => hna (List.mem_cons_of_mem _ hm)
            · rcases List.mem_cons.mp ha with rfl | htl
              · exact .inl hcL
              · exact (ihO a htl).imp (hlrSub a) id
          · obtain ⟨hcL, _, hLiff, hMiff⟩ := hs1 rfl
            refine ⟨fun a ha => ?_, fun a ha hna => ?_, fun a ha => ?_⟩
            · rcases (hLiff a).mp ha with rfl | hlr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ihL a hlr)
            · rcases (hMiff a).mp ha with rfl | hrr
              · exact absurd List.mem_cons_self hna
              · exact ihM a hrr fun hm => hna (List.mem_cons_of_mem _ hm)
            · rcases List.mem_cons.mp ha with rfl | htl
              · exact .inl hcL
              · exact (ihO a htl).imp (hlrSub a) (hrrSub a)
          · exact absurd rfl h2

theorem aggrAssertDifference64_sound {L M S O : List Addr64}
    (hsL : StrictSorted64 L) (hsM : StrictSorted64 M) (hsS : StrictSorted64 S)
    (h : aggrAssertDifference64 L M S O = 1) :
    (∀ a ∈ L, a ∈ O) ∧ (∀ a ∈ M, a ∉ O → a ∈ S) ∧ (∀ a ∈ O, a ∈ L ∨ a ∈ M) :=
  aggrAssertDifference64Fuel_sound _ L M S O hsL hsM hsS h

/-! ## Circuit refinements -/

/-- **`Aggregation::aggr_next_assumption`** on represented 64-byte `B2M16` address lists is
`aggrNextAssumption64`; no allocation. -/
theorem next_assumption_refines {L M : List Addr64} {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (ob : ObsFn W "Aggregation::aggr_next_assumption" [x, y] h r h' cs) :
    h' = h ∧ RepNext64 h (aggrNextAssumption64 L M) r := by
  rcases «Aggregation::aggr_next_assumption».obs ob with
    ⟨lx, ly, rfl, rfl, -⟩ | ⟨a, ar, lx, ly, rfl, rfl, -⟩ | ⟨b, br, lx, ly, rfl, rfl, -⟩ |
    ⟨a, ar, b, br, m, cs1, lx, ly, eo, rfl, rfl, -⟩ |
    ⟨a, ar, b, br, m, cs1, lx, ly, eo, rfl, rfl, -⟩ |
    ⟨a, ar, b, br, v, m, cs1, lx, ly, eo, n0, n1, rfl, rfl, -⟩
  · obtain rfl := repAL64_nil hx lx
    obtain rfl := repAL64_nil hy ly
    exact ⟨rfl, by simp [aggrNextAssumption64, RepNext64, nextEnum]⟩
  · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
    obtain rfl := repAL64_nil hy ly
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption64, RepNext64]
    exact ⟨a, ar, y, by simp [nextEnum], hd, hD, hy⟩
  · obtain rfl := repAL64_nil hx lx
    obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption64, RepNext64]
    exact ⟨b, x, br, by simp [nextEnum], hg, hx, hG⟩
  · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
    obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
    obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
    have hord := order64_eq_zero ho.symm
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption64, hord, RepNext64, ↓reduceIte]
    exact ⟨a, ar, y, by simp [nextEnum], hd, hD, hy⟩
  · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
    obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
    obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
    have hord := order64_eq_one ho.symm
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption64, hord, RepNext64]
    exact ⟨a, ar, br, by simp [nextEnum], hd, hD, hG⟩
  · obtain ⟨d, D, rfl, hd, hD⟩ := repAL64_cons hx lx
    obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons hy ly
    obtain ⟨rfl, rfl⟩ := address_order_refines hd hg eo
    have h0 := order64_ne (k := 0) (by simpa using n0)
    have h1 := order64_ne (k := 1) (by simpa using n1)
    have hord := order64_eq_two h0 h1
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption64, hord, RepNext64]
    exact ⟨b, x, br, by simp [nextEnum], hg, hx, hG⟩

private theorem src_eq_two_of_isZero_one {s : Nat} (hs : s ≤ 2) {vsub : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : evalBinOp BinOp.sub (natV s) (.field 2) = .ok vsub)
    (hiz : ObsFn W "Fields::is_zero" [vsub] h (.field 1) h' cs) :
    s = 2 ∧ h' = h := by
  simp only [evalBinOp, Except.ok.injEq] at hsub
  subst hsub
  obtain ⟨heq, rfl⟩ := MultiStarkSource.Aggregate.Keyed.fields_isZero_k' hiz
  have hzero : (s : F) - 2 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, Value.field.injEq] at heq
    exact one_ne_zero heq
  have hcast : natV s = .field ((2 : Nat) : F) := by
    simp only [natV, Value.field.injEq, Nat.cast_ofNat]
    exact sub_eq_zero.mp hzero
  exact ⟨small_of_natV hs (k := 2) (by omega) hcast, rfl⟩

private theorem src_ne_two_of_isZero_ne_one {s : Nat} {vsub viz : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : evalBinOp BinOp.sub (natV s) (.field 2) = .ok vsub)
    (hiz : ObsFn W "Fields::is_zero" [vsub] h viz h' cs)
    (hne : viz ≠ .field 1) :
    s ≠ 2 ∧ h' = h := by
  simp only [evalBinOp, Except.ok.injEq] at hsub
  subst hsub
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.fields_isZero_k' hiz
  refine ⟨?_, rfl⟩
  intro hs2
  apply hne
  subst hs2
  simp

/-- **`Aggregation::aggr_seek_subject(target, subjects)`** on 64-byte `B2M16` addresses is
`aggrSeekSubject64`; no allocation. -/
theorem seek_subject_refines {t : Addr64} {tv : SourceValue F} :
    ∀ (S : List Addr64) {sv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAddr64 h t tv → RepAL64 h S sv →
    ObsFn W "Aggregation::aggr_seek_subject" [tv, sv] h r h' cs →
    h' = h ∧ ∃ rv, r = .tuple [natV (aggrSeekSubject64 t S).found, rv] ∧
      RepAL64 h (aggrSeekSubject64 t S).rest rv := by
  intro S
  induction S with
  | nil =>
    intro sv r h h' cs ht hs ob
    rcases «Aggregation::aggr_seek_subject».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, m, cs1, cs2, ld, -⟩ | ⟨a, ar, m, cs1, ld, -⟩ |
      ⟨a, ar, v, m, cs1, ld, -⟩
    · exact ⟨rfl, sv, by simp [aggrSeekSubject64], by simpa [aggrSeekSubject64] using hs⟩
    all_goals
      obtain ⟨_, _, he, -, -⟩ := repAL64_cons hs ld
      cases he
  | cons d D ih =>
    intro sv r h h' cs ht hs ob
    rcases «Aggregation::aggr_seek_subject».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, m, cs1, cs2, ld, eo, rec, -⟩ |
      ⟨a, ar, m, cs1, ld, eo, rfl, rfl, -⟩ | ⟨a, ar, v, m, cs1, ld, eo, n0, n1, rfl, rfl, -⟩
    · cases repAL64_nil hs ld
    · obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hs ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨ho, rfl⟩ := address_order_refines hd ht eo
      have hord := order64_eq_zero ho.symm
      have e : aggrSeekSubject64 t (d :: D) = aggrSeekSubject64 t D := by
        simp [aggrSeekSubject64, hord]
      rw [e]
      exact ih ht hD rec
    · obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hs ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨ho, rfl⟩ := address_order_refines hd ht eo
      have hord := order64_eq_one ho.symm
      have e : aggrSeekSubject64 t (d :: D) = { found := 1, rest := D } := by
        simp [aggrSeekSubject64, hord]
      rw [e]
      exact ⟨rfl, ar, by simp, hD⟩
    · obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hs ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨rfl, rfl⟩ := address_order_refines hd ht eo
      have h0 := order64_ne (k := 0) (by simpa using n0)
      have h1 := order64_ne (k := 1) (by simpa using n1)
      have e : aggrSeekSubject64 t (d :: D) = { found := 0, rest := d :: D } := by
        simp [aggrSeekSubject64, h0, h1]
      rw [e]
      exact ⟨rfl, sv, by simp, hs⟩

/-- **`Aggregation::aggr_assert_difference`** on represented 64-byte `B2M16` address lists is
`aggrAssertDifference64Fuel` at every fuel above the two assumption lengths; no allocation. -/
theorem assert_difference_refines : ∀ (n : Nat) (L M S O : List Addr64)
    {x y z o r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL64 h L x → RepAL64 h M y → RepAL64 h S z → RepAL64 h O o →
    ObsFn W "Aggregation::aggr_assert_difference" [x, y, z, o] h r h' cs →
    aggrAssertDifference64Fuel n L M S O = 1 ∧ h' = h := by
  intro n
  induction n with
  | zero => intro L M S O x y z o r h h' cs hn; omega
  | succ n ih =>
    intro L M S O x y z o r h h' cs hn hx hy hz ho ob
    cases «Aggregation::aggr_assert_difference».obs ob with
    | Done m cs1 nx ld _ hh _ =>
      subst hh
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      obtain rfl := repAL64_nil ho ld
      refine ⟨?_, rfl⟩
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done => simp [aggrAssertDifference64Fuel, hgN]
      | more c s lr' rr' =>
        obtain ⟨_, _, _, he, -⟩ := hN
        simp [nextEnum] at he
    | More_n1_n1 m cs1 cand src lr rr m1 cs2 vsub m2 cs3 srest cs4 nx hsub hiz sk rec _ =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done => simp [RepNext64, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv, rv, he, hc, hl, hr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨hs2, rfl⟩ := src_eq_two_of_isZero_one (next64_src_le L M hgN) hsub hiz
        obtain ⟨rfl, sv, hsv, hsr⟩ := seek_subject_refines S hc hz sk
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsv
        obtain ⟨hf, rfl⟩ := hsv
        have hf1 := eq_one_of_natV (seek64_found_01 _ _) hf.symm
        have hlen := next64_len L M hgN
        obtain ⟨hrec, rfl⟩ := ih lr' rr' _ O (by omega) hl hr hsr ho rec
        exact ⟨by simp [aggrAssertDifference64Fuel, hgN, hs2, hf1, hrec], rfl⟩
    | More_n1_other m cs1 cand src lr rr m1 cs2 vsub m2 cs3 disc srest act orest v m3 cs4 cs5
        nx hsub hiz sk hne ld eq e1 rec _ =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done => simp [RepNext64, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv, rv, he, hc, hl, hr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨hs2, rfl⟩ := src_eq_two_of_isZero_one (next64_src_le L M hgN) hsub hiz
        obtain ⟨rfl, sv, hsv, hsr⟩ := seek_subject_refines S hc hz sk
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsv
        obtain ⟨rfl, rfl⟩ := hsv
        have hf1 : (aggrSeekSubject64 c S).found ≠ 1 := fun e => hne (by rw [e]; simp)
        obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons ho ld
        obtain ⟨hreq, rfl⟩ := address64_eq_refines hc hg eq
        have hcg : c = g := by by_contra hne'; rw [hreq] at e1; simp [hne'] at e1
        have hlen := next64_len L M hgN
        obtain ⟨hrec, rfl⟩ := ih lr' rr' _ G (by omega) hl hr hsr hG rec
        subst hcg
        exact ⟨by simp [aggrAssertDifference64Fuel, hgN, hs2, hf1, hrec], rfl⟩
    | More_other m cs1 cand src lr rr viz m1 cs2 vsub act orest v m2 cs3 cs4
        nx hsub hiz hne ld eq e1 rec _ =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption64 L M = N at hN
      cases N with
      | done => simp [RepNext64, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv, rv, he, hc, hl, hr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨hs2, rfl⟩ := src_ne_two_of_isZero_ne_one hsub hiz hne
        obtain ⟨g, G, rfl, hg, hG⟩ := repAL64_cons ho ld
        obtain ⟨hreq, rfl⟩ := address64_eq_refines hc hg eq
        have hcg : c = g := by by_contra hne'; rw [hreq] at e1; simp [hne'] at e1
        have hlen := next64_len L M hgN
        obtain ⟨hrec, rfl⟩ := ih lr' rr' S G (by omega) hl hr hz hG rec
        subst hcg
        exact ⟨by simp [aggrAssertDifference64Fuel, hgN, hs2, hrec], rfl⟩

/-- **`aggr_assert_difference` is `aggrAssertDifference64`.** -/
theorem assert_difference_refines' {L M S O : List Addr64} {x y z o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL64 h L x) (hy : RepAL64 h M y)
    (hz : RepAL64 h S z) (ho : RepAL64 h O o)
    (ob : ObsFn W "Aggregation::aggr_assert_difference" [x, y, z, o] h r h' cs) :
    aggrAssertDifference64 L M S O = 1 ∧ h' = h :=
  assert_difference_refines _ L M S O (by omega) hx hy hz ho ob

/-- info: 'Refine.Aggregation.next_assumption_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms next_assumption_refines

/-- info: 'Refine.Aggregation.seek_subject_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seek_subject_refines

/-- info: 'Refine.Aggregation.assert_difference_refines'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_difference_refines'

end Refine.Aggregation
