import Ix.Cert.ProgramBridge.DynMemsegBuild

set_option autoImplicit false

/-! # Disjointness Adjacency Layer (`disjAdj`) of `BoolAnalysis.build`

This module proves the specifications of the three `disjAdj`-building loops in
`BoolAnalysis.buildInner` (`BI.loop2`, `BI.loop3`, `BI.loop5`) and the final
`d3.map sortedDedup` lookup:

1. **Sizes:** `d1.size = st.affs.size`, `d2.size = st.affs.size`, `d3.size = st.affs.size`.
2. **Direct pairs (`BI.loop2`):** every zero-constant, non-empty product pair `(pi, qi)` whose
   sides resolve via `boolIdOf` to `pai` and `qai` inserts both edges `(pai, qai)` and `(qai, pai)`
   into `d1`.
3. **Monotonicity:** `BI.loop3` and `BI.loop5` preserve every existing `AdjHas` edge (for an
   arbitrary `tg : Std.HashMap.Raw Nat (Array (Nat × Nat))`, without requiring `tg.WF`).
4. **Positive-sum zero rule (`exclusive_zero`, `BI.loop3`):** if `(pi, qi)` has `pAff.c = 0`,
   `qAff.c = 0`, `2 ≤ qAff.terms.size`, `boolIdOf st pi = some pai`, and every term of `qAff` is a
   current-row boolean variable with uniform coefficient `+1` or `-1` (`GOLDILOCKS_P_MINUS_1`),
   then every term's boolean id `bid ≠ pai` gets both edges `(pai, bid)` and `(bid, pai)` in `d2`.
5. **Final lookup:** `AdjHas d3 i j` with `i < st.affs.size` implies
   `sortedContains (d3.map sortedDedup)[i]! j = true`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis

/-! ## Core Definitions & Basic Primitives -/

/-- `j` is present in the `i`-th adjacency bucket `d[i]!`. -/
def AdjHas (d : Array (Array Nat)) (i j : Nat) : Prop :=
  j ∈ d[i]!.toList

/-- The boolean affine ID resolved for `pi`: `pi` itself if `st.isBool[pi]!`, otherwise the
interned negation `st.affs[pi]!.neg` if it is marked boolean. -/
def boolIdOf (st : BuildState) (pi : Nat) : Option Nat :=
  if st.isBool[pi]! = true then some pi
  else match st.internMap[st.affs[pi]!.neg]? with
    | some id => if st.isBool[id]! = true then some id else none
    | none => none

theorem isBool_lt_affs_size {st : BuildState} (hi : BSInv st) {id : Nat}
    (hb : st.isBool[id]! = true) : id < st.affs.size := by
  by_cases hlt : id < st.isBool.size
  · rw [← hi.boolSz]; exact hlt
  · exfalso
    have hge : st.isBool.size ≤ id := by omega
    simp [getElem!_def, Array.getElem?_eq_none hge] at hb

theorem boolIdOf_spec {st : BuildState} (hi : BSInv st) {pi id : Nat}
    (h : boolIdOf st pi = some id) : st.isBool[id]! = true ∧ id < st.affs.size := by
  unfold boolIdOf at h
  by_cases hb : st.isBool[pi]! = true
  · simp only [hb, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨hb, isBool_lt_affs_size hi hb⟩
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : st.internMap[st.affs[pi]!.neg]? with
    | none =>
      rw [hm] at h
      cases h
    | some id' =>
      rw [hm] at h
      by_cases hb' : st.isBool[id']! = true
      · simp only [hb', ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨hb', isBool_lt_affs_size hi hb'⟩
      · simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
        cases h

private theorem boolIdOf_cases {st : BuildState} {pi pai : Nat} (h : boolIdOf st pi = some pai) :
    (st.isBool[pi]! = true ∧ pai = pi) ∨
    (st.isBool[pi]! = false ∧ st.internMap[st.affs[pi]!.neg]? = some pai ∧ st.isBool[pai]! = true) := by
  unfold boolIdOf at h
  by_cases hb : st.isBool[pi]! = true
  · simp only [hb, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨hb, h.symm⟩
  · have hbf : st.isBool[pi]! = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : st.internMap[st.affs[pi]!.neg]? with
    | none => rw [hm] at h; cases h
    | some id' =>
      rw [hm] at h
      by_cases hb' : st.isBool[id']! = true
      · simp only [hb', ↓reduceIte, Option.some.injEq] at h
        subst h
        exact Or.inr ⟨hbf, rfl, hb'⟩
      · simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem AdjHas.lt_size {d : Array (Array Nat)} {i j : Nat} (h : AdjHas d i j) :
    i < d.size := by
  by_cases hlt : i < d.size
  · exact hlt
  · exfalso
    have hge : d.size ≤ i := by omega
    have h0 : d[i]! = #[] := by simp [getElem!_def, Array.getElem?_eq_none hge]; rfl
    unfold AdjHas at h
    rw [h0] at h
    cases h

theorem adjPush_size (d : Array (Array Nat)) (k x : Nat) :
    (d.set! k (d[k]!.push x)).size = d.size := by
  simp [Array.set!_eq_setIfInBounds]

theorem adjPush_mono (d : Array (Array Nat)) (k x : Nat) {i j : Nat} (h : AdjHas d i j) :
    AdjHas (d.set! k (d[k]!.push x)) i j := by
  unfold AdjHas
  by_cases hki : k = i
  · subst hki
    have hk : k < d.size := h.lt_size
    rw [set!_getElem!_self d _ hk, Array.toList_push, List.mem_append]
    exact Or.inl h
  · rw [set!_getElem!_ne d _ hki]
    exact h

theorem adjPush_self (d : Array (Array Nat)) {k : Nat} (hk : k < d.size) (x : Nat) :
    AdjHas (d.set! k (d[k]!.push x)) k x := by
  unfold AdjHas
  rw [set!_getElem!_self d _ hk, Array.toList_push, List.mem_append, List.mem_singleton]
  exact Or.inr rfl

theorem adjPush2_size (d : Array (Array Nat)) (a b : Nat) :
    ((d.set! a (d[a]!.push b)).set! b ((d.set! a (d[a]!.push b))[b]!.push a)).size = d.size := by
  rw [adjPush_size, adjPush_size]

theorem adjPush2_mono (d : Array (Array Nat)) (a b : Nat) {i j : Nat} (h : AdjHas d i j) :
    AdjHas ((d.set! a (d[a]!.push b)).set! b ((d.set! a (d[a]!.push b))[b]!.push a)) i j :=
  adjPush_mono _ b a (adjPush_mono d a b h)

theorem adjPush2_both (d : Array (Array Nat)) {a b : Nat} (ha : a < d.size) (hb : b < d.size) :
    let d1 := d.set! a (d[a]!.push b)
    let d2 := d1.set! b (d1[b]!.push a)
    AdjHas d2 a b ∧ AdjHas d2 b a := by
  dsimp only
  have h1 : AdjHas (d.set! a (d[a]!.push b)) a b := adjPush_self d ha b
  have hb1 : b < (d.set! a (d[a]!.push b)).size := by rw [adjPush_size]; exact hb
  exact ⟨adjPush_mono _ b a h1, adjPush_self _ hb1 a⟩

/-! ## Generic Loop Invariants (`Std.Legacy.Range` and `Std.HashMap.Raw`) -/

/-- `forIn` invariant over an arbitrary `Std.Legacy.Range` (including non-zero start). -/
theorem forIn_range_gen_inv {σ : Type} (P : σ → Prop) (r : Std.Legacy.Range) (init : σ)
    (f : Nat → σ → Id (ForInStep σ)) (hinit : P init)
    (hstep : ∀ i s, P s → P (f i s).run.value) :
    P (forIn (m := Id) r init f).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list_inv P _ init f hinit (fun i _ s hs => hstep i s hs)

private theorem assocList_forInStep_cons {α : Type} {β : α → Type} {σ : Type}
    (a : α) (b : β a) (t : Std.DHashMap.Internal.AssocList α β) (init : σ)
    (f : (a : α) → β a → σ → Id (ForInStep σ)) :
    (Std.DHashMap.Internal.AssocList.cons a b t).forInStep init f =
      (f a b init >>= fun
        | .done d => pure (.done d)
        | .yield d => t.forInStep d f) := rfl

private theorem assocList_forInStep_inv {α : Type} {β : α → Type} {σ : Type} (P : σ → Prop)
    (f : (a : α) → β a → σ → Id (ForInStep σ))
    (hstep : ∀ a b s, P s → P (f a b s).run.value) :
    ∀ (l : Std.DHashMap.Internal.AssocList α β) (init : σ),
      P init → P (l.forInStep init f).run.value
  | .nil, init, hinit => hinit
  | .cons a b t, init, hinit => by
    rw [assocList_forInStep_cons, Id.run_bind]
    have h1 := hstep a b init hinit
    cases hfx : (f a b init).run with
    | done d =>
      rw [hfx] at h1
      exact h1
    | yield d =>
      rw [hfx] at h1
      exact assocList_forInStep_inv P f hstep t d h1

/-- `forIn` invariant over an arbitrary `Std.HashMap.Raw` (no `WF` assumption needed). -/
theorem forIn_hashMapRaw_inv {α β σ : Type} (P : σ → Prop) (m : Std.HashMap.Raw α β)
    (init : σ) (f : α × β → σ → Id (ForInStep σ)) (hinit : P init)
    (hstep : ∀ x s, P s → P (f x s).run.value) :
    P (forIn (m := Id) m init f).run := by
  change P (forIn (m := Id) m.inner.buckets init fun bucket acc =>
    bucket.forInStep acc (fun k v s => f (k, v) s)).run
  refine forIn_array_inv P m.inner.buckets init _ hinit (fun bucket _ s hs => ?_)
  exact assocList_forInStep_inv P (fun k v s => f (k, v) s)
    (fun k v s hs => hstep (k, v) s hs) bucket s hs

/-! ## Loop 2 (`BI.loop2`): Size, Monotonicity, and Direct Pairs -/

theorem loop2_step (st : BuildState) (x : Nat × Nat) (d : Array (Array Nat)) :
    ∃ d', (BI.loop2 st x d).run = .yield d' ∧ d'.size = d.size ∧
      ∀ i j, AdjHas d i j → AdjHas d' i j := by
  obtain ⟨pi, qi⟩ := x
  unfold BI.loop2
  dsimp only
  by_cases hc : (st.affs[pi]!.c == 0 && st.affs[qi]!.c == 0 &&
      !st.affs[pi]!.terms.isEmpty && !st.affs[qi]!.terms.isEmpty) = true
  · simp only [hc, ↓reduceIte]
    split
    · rename_i pai qai _ _
      exact ⟨_, rfl, adjPush2_size d pai qai, fun _ _ h => adjPush2_mono d pai qai h⟩
    · exact ⟨d, rfl, rfl, fun _ _ h => h⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨d, rfl, rfl, fun _ _ h => h⟩

theorem loop2_step_fire (st : BuildState) (hi : BSInv st) {pi qi pai qai : Nat}
    (d : Array (Array Nat)) (hsz : d.size = st.affs.size)
    (hpc : st.affs[pi]!.c = 0) (hqc : st.affs[qi]!.c = 0)
    (hpne : st.affs[pi]!.terms.isEmpty = false) (hqne : st.affs[qi]!.terms.isEmpty = false)
    (hpa : boolIdOf st pi = some pai) (hqa : boolIdOf st qi = some qai) :
    ∀ d', (BI.loop2 st (pi, qi) d).run = .yield d' →
      AdjHas d' pai qai ∧ AdjHas d' qai pai := by
  intro d' hstep
  unfold BI.loop2 at hstep
  dsimp only at hstep
  have hc : (st.affs[pi]!.c == 0 && st.affs[qi]!.c == 0 &&
      !st.affs[pi]!.terms.isEmpty && !st.affs[qi]!.terms.isEmpty) = true := by
    simp [hpc, hqc, hpne, hqne]
  simp only [hc, ↓reduceIte] at hstep
  have hpai : pai < d.size := by rw [hsz]; exact (boolIdOf_spec hi hpa).2
  have hqai : qai < d.size := by rw [hsz]; exact (boolIdOf_spec hi hqa).2
  rcases boolIdOf_cases hpa with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩
  · simp only [h1, ↓reduceIte] at hstep
    rcases boolIdOf_cases hqa with ⟨h4, rfl⟩ | ⟨h4, h5, h6⟩
    · simp only [h4, ↓reduceIte] at hstep
      cases hstep
      exact adjPush2_both d hpai hqai
    · simp only [h4, h5, h6, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hstep
      exact adjPush2_both d hpai hqai
  · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hstep
    rcases boolIdOf_cases hqa with ⟨h4, rfl⟩ | ⟨h4, h5, h6⟩
    · simp only [h4, ↓reduceIte] at hstep
      cases hstep
      exact adjPush2_both d hpai hqai
    · simp only [h4, h5, h6, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hstep
      exact adjPush2_both d hpai hqai

theorem loop2_run_size (st : BuildState) (d : Array (Array Nat)) :
    (forIn st.prodPairs d (BI.loop2 st)).run.size = d.size := by
  refine forIn_array_inv (fun s => s.size = d.size) st.prodPairs d (BI.loop2 st) rfl ?_
  intro x _ s hs
  obtain ⟨s', hst, hsz, -⟩ := loop2_step st x s
  rw [hst]
  exact hsz.trans hs

/-! ## Loop 3 (`BI.loop3`): Size, Monotonicity, and `exclusive_zero` -/

private theorem loop3_push_inv (termIds : Array Nat) (pai : Nat) (d : Array (Array Nat)) :
    let res := (forIn (m := Id) termIds d fun bid __s =>
      if (bid != pai) = true then
        have disjAdj := __s.set! pai (__s[pai]!.push bid)
        have disjAdj := disjAdj.set! bid (disjAdj[bid]!.push pai)
        pure (ForInStep.yield disjAdj)
      else pure (ForInStep.yield __s)).run
    res.size = d.size ∧ ∀ i j, AdjHas d i j → AdjHas res i j := by
  refine forIn_array_inv (fun s => s.size = d.size ∧ ∀ i j, AdjHas d i j → AdjHas s i j)
    termIds d _ ⟨rfl, fun _ _ h => h⟩ ?_
  intro bid _ s hs
  dsimp only
  by_cases hne : (bid != pai) = true
  · simp only [hne, ↓reduceIte]
    exact ⟨(adjPush2_size s pai bid).trans hs.1, fun i j h => adjPush2_mono s pai bid (hs.2 i j h)⟩
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact hs

private theorem loop3_push_witness (termIds : Array Nat) (pai bid0 : Nat) (d : Array (Array Nat))
    (hpai : pai < d.size) (hbid0 : bid0 < d.size)
    (hmem : bid0 ∈ termIds.toList) (hne : bid0 ≠ pai) :
    let res := (forIn (m := Id) termIds d fun bid __s =>
      if (bid != pai) = true then
        have disjAdj := __s.set! pai (__s[pai]!.push bid)
        have disjAdj := disjAdj.set! bid (disjAdj[bid]!.push pai)
        pure (ForInStep.yield disjAdj)
      else pure (ForInStep.yield __s)).run
    AdjHas res pai bid0 ∧ AdjHas res bid0 pai := by
  dsimp only
  rw [← Array.forIn_toList]
  refine forIn_list_witness (fun s => s.size = d.size)
    (fun s => AdjHas s pai bid0 ∧ AdjHas s bid0 pai)
    termIds.toList d _ rfl ?_ ?_ bid0 hmem ?_
  · intro bid _ s hs
    by_cases h : (bid != pai) = true
    · simp only [h, ↓reduceIte]
      exact ⟨_, rfl, (adjPush2_size s pai bid).trans hs⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s, rfl, hs⟩
  · intro bid _ s s' _ hq hstep
    by_cases h : (bid != pai) = true
    · simp only [h, ↓reduceIte] at hstep
      cases hstep
      exact ⟨adjPush2_mono s pai bid hq.1, adjPush2_mono s pai bid hq.2⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hstep
      cases hstep
      exact hq
  · intro s s' hs hstep
    have h : (bid0 != pai) = true := bne_iff_ne.mpr hne
    simp only [h, ↓reduceIte] at hstep
    cases hstep
    exact adjPush2_both s (by omega) (by omega)

private theorem loop3_collect_spec (st : BuildState) (firstC : Nat) :
    ∀ (L : List (Nat × Nat)) (acc : Array Nat),
      (∀ t ∈ L, t.1 % 2 = 0 ∧ t.2 = firstC ∧
        ∃ bid, st.internMap[Affine.mainCur (t.1 / 2)]? = some bid ∧ st.isBool[bid]! = true) →
      let res := (forIn (m := Id) L (acc, true) fun x __s =>
        have termIds := __s.fst
        have allBoolVars := __s.snd
        match x with
        | (k, coeff) =>
          if (k % 2 != 0 || coeff != firstC) = true then
            have allBoolVars := false
            pure (ForInStep.done (termIds, allBoolVars))
          else
            match st.internMap[Affine.mainCur (k / 2)]? with
            | some bid =>
              if st.isBool[bid]! = true then
                have termIds := termIds.push bid
                pure (ForInStep.yield (termIds, allBoolVars))
              else
                have allBoolVars := false
                pure (ForInStep.done (termIds, allBoolVars))
            | none =>
              have allBoolVars := false
              pure (ForInStep.done (termIds, allBoolVars))).run
      res.2 = true ∧
      (∀ b ∈ acc.toList, b ∈ res.1.toList) ∧
      (∀ t ∈ L, ∀ bid, st.internMap[Affine.mainCur (t.1 / 2)]? = some bid → bid ∈ res.1.toList)
  | [], acc, _ => ⟨rfl, fun _ h => h, fun _ h => by cases h⟩
  | (k, coeff) :: rest, acc, hall => by
    obtain ⟨hk, hcoeff, bid0, hget0, hbool0⟩ := hall (k, coeff) (List.mem_cons_self ..)
    dsimp only at hk hcoeff hget0
    have hrest : ∀ t ∈ rest, t.1 % 2 = 0 ∧ t.2 = firstC ∧
        ∃ bid, st.internMap[Affine.mainCur (t.1 / 2)]? = some bid ∧ st.isBool[bid]! = true :=
      fun t ht => hall t (List.mem_cons_of_mem _ ht)
    have hbad : (k % 2 != 0 || coeff != firstC) = false := by
      simp [hk, hcoeff]
    dsimp only
    rw [List.forIn_cons, Id.run_bind]
    dsimp only
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, hget0, hbool0]
    have ih := loop3_collect_spec st firstC rest (acc.push bid0) hrest
    dsimp only at ih
    refine ⟨ih.1, ?_, ?_⟩
    · intro b hb
      apply ih.2.1
      rw [Array.toList_push, List.mem_append]
      exact Or.inl hb
    · intro t ht bid hget
      rcases List.mem_cons.mp ht with rfl | ht'
      · rw [hget0] at hget
        cases hget
        apply ih.2.1
        rw [Array.toList_push, List.mem_append, List.mem_singleton]
        exact Or.inr rfl
      · exact ih.2.2 t ht' bid hget

theorem loop3_step (st : BuildState) (x : Nat × Nat) (d : Array (Array Nat)) :
    ∃ d', (BI.loop3 st x d).run = .yield d' ∧ d'.size = d.size ∧
      ∀ i j, AdjHas d i j → AdjHas d' i j := by
  obtain ⟨pi, qi⟩ := x
  unfold BI.loop3
  dsimp only
  by_cases hc : (st.affs[pi]!.c == 0 && st.affs[qi]!.c == 0 &&
      decide (st.affs[qi]!.terms.size ≥ 2)) = true
  · simp only [hc, ↓reduceIte]
    split
    · rename_i pai _
      by_cases hfc : (st.affs[qi]!.terms[0]!.2 == 1 ||
          st.affs[qi]!.terms[0]!.2 == GOLDILOCKS_P_MINUS_1) = true
      · simp only [hfc, ↓reduceIte]
        rw [Id.run_bind]
        generalize (forIn (m := Id) st.affs[qi]!.terms (#[], true) _).run = col
        obtain ⟨termIds, allBoolVars⟩ := col
        dsimp only
        by_cases hab : allBoolVars = true
        · simp only [hab, ↓reduceIte]
          rw [Id.run_bind]
          obtain ⟨hsz, hmono⟩ := loop3_push_inv termIds pai d
          exact ⟨_, rfl, hsz, hmono⟩
        · simp only [hab, Bool.false_eq_true, ↓reduceIte]
          exact ⟨d, rfl, rfl, fun _ _ h => h⟩
      · simp only [hfc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, rfl, rfl, fun _ _ h => h⟩
    · exact ⟨d, rfl, rfl, fun _ _ h => h⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨d, rfl, rfl, fun _ _ h => h⟩

private theorem loop3_inner_fire (st : BuildState) (hi : BSInv st) {qi pai : Nat}
    (d : Array (Array Nat)) (hsz : d.size = st.affs.size) (hpai : pai < d.size)
    (hfc : st.affs[qi]!.terms[0]!.2 = 1 ∨ st.affs[qi]!.terms[0]!.2 = GOLDILOCKS_P_MINUS_1)
    (hterms : ∀ t ∈ st.affs[qi]!.terms.toList, t.1 % 2 = 0 ∧ t.2 = st.affs[qi]!.terms[0]!.2 ∧
      ∃ bid, st.internMap[Affine.mainCur (t.1 / 2)]? = some bid ∧ st.isBool[bid]! = true)
    {t : Nat × Nat} (ht : t ∈ st.affs[qi]!.terms.toList)
    {bid : Nat} (hget : st.internMap[Affine.mainCur (t.1 / 2)]? = some bid) (hne : bid ≠ pai)
    (d' : Array (Array Nat))
    (hstep : (if (st.affs[qi]!.terms[0]!.2 == 1 ||
        st.affs[qi]!.terms[0]!.2 == GOLDILOCKS_P_MINUS_1) = true then (do
      let __s ← forIn (m := Id) st.affs[qi]!.terms (#[], true) fun x __s =>
        if (x.1 % 2 != 0 || x.2 != st.affs[qi]!.terms[0]!.2) = true then
          pure (ForInStep.done (__s.1, false))
        else match st.internMap[Affine.mainCur (x.1 / 2)]? with
          | some bid =>
            if st.isBool[bid]! = true then pure (ForInStep.yield (__s.1.push bid, __s.2))
            else pure (ForInStep.done (__s.1, false))
          | none => pure (ForInStep.done (__s.1, false))
      if __s.2 = true then do
        let __s ← forIn (m := Id) __s.1 d fun bid __s =>
          if (bid != pai) = true then
            pure (ForInStep.yield ((__s.set! pai (__s[pai]!.push bid)).set! bid
              ((__s.set! pai (__s[pai]!.push bid))[bid]!.push pai)))
          else pure (ForInStep.yield __s)
        pure (ForInStep.yield __s)
      else pure (ForInStep.yield d) : Id (ForInStep (Array (Array Nat))))
      else pure (ForInStep.yield d)).run = ForInStep.yield d') :
    AdjHas d' pai bid ∧ AdjHas d' bid pai := by
  have hfcB : (st.affs[qi]!.terms[0]!.2 == 1 ||
      st.affs[qi]!.terms[0]!.2 == GOLDILOCKS_P_MINUS_1) = true := by
    rcases hfc with h | h <;> simp [h]
  simp only [hfcB, ↓reduceIte] at hstep
  rw [Id.run_bind, ← Array.forIn_toList] at hstep
  have hcol := loop3_collect_spec st st.affs[qi]!.terms[0]!.2 st.affs[qi]!.terms.toList #[] hterms
  generalize hcolEq : (forIn (m := Id) st.affs[qi]!.terms.toList (#[], true) _).run = col at hcol hstep
  obtain ⟨termIds, allBoolVars⟩ := col
  dsimp only at hcol hstep
  obtain ⟨hab, -, hmemTerm⟩ := hcol
  simp only [hab, ↓reduceIte] at hstep
  rw [Id.run_bind] at hstep
  cases hstep
  have hbidMem : bid ∈ termIds.toList := hmemTerm t ht bid hget
  obtain ⟨-, -, bid0, hget0, hbool0⟩ := hterms t ht
  rw [hget0] at hget
  cases hget
  have hbidLt : bid < d.size := by rw [hsz]; exact isBool_lt_affs_size hi hbool0
  exact loop3_push_witness termIds pai bid d hpai hbidLt hbidMem hne

theorem loop3_step_fire (st : BuildState) (hi : BSInv st) {pi qi pai : Nat}
    (d : Array (Array Nat)) (hsz : d.size = st.affs.size)
    (hpc : st.affs[pi]!.c = 0) (hqc : st.affs[qi]!.c = 0)
    (hsz2 : 2 ≤ st.affs[qi]!.terms.size)
    (hpa : boolIdOf st pi = some pai)
    (hfc : st.affs[qi]!.terms[0]!.2 = 1 ∨ st.affs[qi]!.terms[0]!.2 = GOLDILOCKS_P_MINUS_1)
    (hterms : ∀ t ∈ st.affs[qi]!.terms.toList, t.1 % 2 = 0 ∧ t.2 = st.affs[qi]!.terms[0]!.2 ∧
      ∃ bid, st.internMap[Affine.mainCur (t.1 / 2)]? = some bid ∧ st.isBool[bid]! = true)
    {t : Nat × Nat} (ht : t ∈ st.affs[qi]!.terms.toList)
    {bid : Nat} (hget : st.internMap[Affine.mainCur (t.1 / 2)]? = some bid) (hne : bid ≠ pai) :
    ∀ d', (BI.loop3 st (pi, qi) d).run = .yield d' →
      AdjHas d' pai bid ∧ AdjHas d' bid pai := by
  intro d' hstep
  unfold BI.loop3 at hstep
  dsimp only at hstep
  have hc : (st.affs[pi]!.c == 0 && st.affs[qi]!.c == 0 &&
      decide (st.affs[qi]!.terms.size ≥ 2)) = true := by
    simp [hpc, hqc, hsz2]
  simp only [hc, ↓reduceIte] at hstep
  have hpai : pai < d.size := by rw [hsz]; exact (boolIdOf_spec hi hpa).2
  rcases boolIdOf_cases hpa with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩
  · simp only [h1, ↓reduceIte] at hstep
    exact loop3_inner_fire st hi d hsz hpai hfc hterms ht hget hne d' hstep
  · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hstep
    exact loop3_inner_fire st hi d hsz hpai hfc hterms ht hget hne d' hstep

theorem loop3_run_size (st : BuildState) (d : Array (Array Nat)) :
    (forIn st.prodPairs d (BI.loop3 st)).run.size = d.size := by
  refine forIn_array_inv (fun s => s.size = d.size) st.prodPairs d (BI.loop3 st) rfl ?_
  intro x _ s hs
  obtain ⟨s', hst, hsz, -⟩ := loop3_step st x s
  rw [hst]
  exact hsz.trans hs

theorem loop3_run_mono (st : BuildState) (d : Array (Array Nat)) {i j : Nat}
    (h : AdjHas d i j) :
    AdjHas (forIn st.prodPairs d (BI.loop3 st)).run i j := by
  refine forIn_array_inv (fun s => AdjHas s i j) st.prodPairs d (BI.loop3 st) h ?_
  intro x _ s hs
  obtain ⟨s', hst, -, hmono⟩ := loop3_step st x s
  rw [hst]
  exact hmono i j hs

theorem loop3_run_exclusive_zero (st : BuildState) (hi : BSInv st) (d : Array (Array Nat))
    (hsz : d.size = st.affs.size) {pi qi pai : Nat}
    (hmem : (pi, qi) ∈ st.prodPairs.toList)
    (hpc : st.affs[pi]!.c = 0) (hqc : st.affs[qi]!.c = 0)
    (hsz2 : 2 ≤ st.affs[qi]!.terms.size)
    (hpa : boolIdOf st pi = some pai)
    (hfc : st.affs[qi]!.terms[0]!.2 = 1 ∨ st.affs[qi]!.terms[0]!.2 = GOLDILOCKS_P_MINUS_1)
    (hterms : ∀ t ∈ st.affs[qi]!.terms.toList, t.1 % 2 = 0 ∧ t.2 = st.affs[qi]!.terms[0]!.2 ∧
      ∃ bid, st.internMap[Affine.mainCur (t.1 / 2)]? = some bid ∧ st.isBool[bid]! = true) :
    ∀ t ∈ st.affs[qi]!.terms.toList, ∀ bid,
      st.internMap[Affine.mainCur (t.1 / 2)]? = some bid → bid ≠ pai →
      AdjHas (forIn st.prodPairs d (BI.loop3 st)).run pai bid ∧
        AdjHas (forIn st.prodPairs d (BI.loop3 st)).run bid pai := by
  intro t ht bid hget hne
  rw [← Array.forIn_toList]
  refine forIn_list_witness (fun s => s.size = st.affs.size)
    (fun s => AdjHas s pai bid ∧ AdjHas s bid pai)
    st.prodPairs.toList d (BI.loop3 st) hsz ?_ ?_ (pi, qi) hmem ?_
  · intro x _ s hs
    obtain ⟨s', hst, hsz', -⟩ := loop3_step st x s
    exact ⟨s', hst, hsz'.trans hs⟩
  · intro x _ s s' _ hq hst
    obtain ⟨s'', hst', -, hmono⟩ := loop3_step st x s
    rw [hst] at hst'
    cases hst'
    exact ⟨hmono pai bid hq.1, hmono bid pai hq.2⟩
  · intro s s' hs hst
    exact loop3_step_fire st hi s hs hpc hqc hsz2 hpa hfc hterms ht hget hne s' hst

/-! ## Loop 5 (`BI.loop5`): Size and Monotonicity -/

theorem loop5_step (x : Nat × Array (Nat × Nat)) (d : Array (Array Nat)) :
    ∃ d', (BI.loop5 x d).run = .yield d' ∧ d'.size = d.size ∧
      ∀ i j, AdjHas d i j → AdjHas d' i j := by
  obtain ⟨k, rawEntries⟩ := x
  unfold BI.loop5
  dsimp only
  rw [Id.run_bind]
  generalize (forIn (m := Id) (rawEntries.qsort _) (#[] : Array (Nat × Nat)) _).run = entries
  by_cases hle : entries.size ≤ 512
  · simp only [hle, ↓reduceIte]
    rw [Id.run_bind]
    have houter : (forIn (m := Id) [:entries.size] d fun i __s =>
        have disjAdj := __s
        match entries[i]! with
        | (id1, v1) => do
          let __s ←
            forIn [i + 1:entries.size] disjAdj fun j __s =>
              have disjAdj := __s
              match entries[j]! with
              | (id2, v2) =>
                if (id1 != id2 && v1 != v2) = true then
                  have disjAdj := disjAdj.set! id1 (disjAdj[id1]!.push id2)
                  have disjAdj := disjAdj.set! id2 (disjAdj[id2]!.push id1)
                  pure (ForInStep.yield disjAdj)
                else pure (ForInStep.yield disjAdj)
          have disjAdj : Array (Array Nat) := __s
          pure (ForInStep.yield disjAdj)).run.size = d.size ∧
        ∀ a b, AdjHas d a b →
          AdjHas (forIn (m := Id) [:entries.size] d fun i __s =>
            have disjAdj := __s
            match entries[i]! with
            | (id1, v1) => do
              let __s ←
                forIn [i + 1:entries.size] disjAdj fun j __s =>
                  have disjAdj := __s
                  match entries[j]! with
                  | (id2, v2) =>
                    if (id1 != id2 && v1 != v2) = true then
                      have disjAdj := disjAdj.set! id1 (disjAdj[id1]!.push id2)
                      have disjAdj := disjAdj.set! id2 (disjAdj[id2]!.push id1)
                      pure (ForInStep.yield disjAdj)
                    else pure (ForInStep.yield disjAdj)
              have disjAdj : Array (Array Nat) := __s
              pure (ForInStep.yield disjAdj)).run a b := by
      refine forIn_range_gen_inv
        (fun s => s.size = d.size ∧ ∀ a b, AdjHas d a b → AdjHas s a b)
        [:entries.size] d _ ⟨rfl, fun _ _ h => h⟩ ?_
      intro i s hs
      dsimp only
      generalize entries[i]! = p1
      obtain ⟨id1, v1⟩ := p1
      dsimp only
      rw [Id.run_bind]
      refine forIn_range_gen_inv
        (fun s' => s'.size = d.size ∧ ∀ a b, AdjHas d a b → AdjHas s' a b)
        [i + 1:entries.size] s _ hs ?_
      intro j s' hs'
      generalize entries[j]! = p2
      obtain ⟨id2, v2⟩ := p2
      dsimp only
      by_cases hcond : (id1 != id2 && v1 != v2) = true
      · simp only [hcond, ↓reduceIte]
        exact ⟨(adjPush2_size s' id1 id2).trans hs'.1,
          fun a b h => adjPush2_mono s' id1 id2 (hs'.2 a b h)⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact hs'
    exact ⟨_, rfl, houter.1, houter.2⟩
  · simp only [hle, ↓reduceIte]
    exact ⟨d, rfl, rfl, fun _ _ h => h⟩

theorem loop5_run_size (tg : Std.HashMap.Raw Nat (Array (Nat × Nat))) (d : Array (Array Nat)) :
    (forIn tg d BI.loop5).run.size = d.size := by
  refine forIn_hashMapRaw_inv (fun s => s.size = d.size) tg d BI.loop5 rfl ?_
  intro x s hs
  obtain ⟨s', hst, hsz, -⟩ := loop5_step x s
  rw [hst]
  exact hsz.trans hs

theorem loop5_run_mono (tg : Std.HashMap.Raw Nat (Array (Nat × Nat))) (d : Array (Array Nat))
    {i j : Nat} (h : AdjHas d i j) :
    AdjHas (forIn tg d BI.loop5).run i j := by
  refine forIn_hashMapRaw_inv (fun s => AdjHas s i j) tg d BI.loop5 h ?_
  intro x s hs
  obtain ⟨s', hst, -, hmono⟩ := loop5_step x s
  rw [hst]
  exact hmono i j hs

/-! ## Final `sortedDedup` / `sortedContains` Bridge -/

theorem sortedContains_map_sortedDedup {d : Array (Array Nat)} {i j : Nat}
    (h : AdjHas d i j) (hlt : i < d.size) :
    sortedContains (d.map sortedDedup)[i]! j = true := by
  have hget : (d.map sortedDedup)[i]! = sortedDedup d[i]! := by
    simp only [getElem!_def, Array.getElem?_map, Array.getElem?_eq_getElem hlt]
    rfl
  rw [hget]
  obtain ⟨hsort, hmem⟩ := sortedDedup_spec d[i]!
  exact sortedContains_eq_true_of_mem hsort ((hmem j).mpr h)

/-! ## Headline Theorems (Deliverables 1–5) -/

/-- Deliverable 1 (a): `d1.size = st.affs.size`. -/
theorem disjAdj_d1_size (st : BuildState) (hi : BSInv st) :
    (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run.size =
      st.affs.size := by
  let _ := hi
  rw [loop2_run_size, Array.size_replicate]

/-- Deliverable 1 (b): `d2.size = st.affs.size`. -/
theorem disjAdj_d2_size (st : BuildState) (hi : BSInv st) :
    (forIn st.prodPairs
      (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
      (BI.loop3 st)).run.size = st.affs.size := by
  rw [loop3_run_size, disjAdj_d1_size st hi]

/-- Deliverable 1 (c): `d3.size = st.affs.size`. -/
theorem disjAdj_d3_size (st : BuildState) (tg : Std.HashMap.Raw Nat (Array (Nat × Nat)))
    (hi : BSInv st) :
    (forIn tg
      (forIn st.prodPairs
        (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
        (BI.loop3 st)).run
      BI.loop5).run.size = st.affs.size := by
  rw [loop5_run_size, disjAdj_d2_size st hi]

/-- Deliverable 2: direct pairs recorded in `d1`. -/
theorem disjAdj_d1_direct_pair (st : BuildState) (hi : BSInv st) {pi qi pai qai : Nat}
    (hmem : (pi, qi) ∈ st.prodPairs.toList)
    (hpc : st.affs[pi]!.c = 0) (hqc : st.affs[qi]!.c = 0)
    (hpne : st.affs[pi]!.terms.isEmpty = false) (hqne : st.affs[qi]!.terms.isEmpty = false)
    (hpa : boolIdOf st pi = some pai) (hqa : boolIdOf st qi = some qai) :
    AdjHas (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
        pai qai ∧
      AdjHas (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
        qai pai := by
  rw [← Array.forIn_toList]
  refine forIn_list_witness (fun s => s.size = st.affs.size)
    (fun s => AdjHas s pai qai ∧ AdjHas s qai pai)
    st.prodPairs.toList (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)
    (Array.size_replicate) ?_ ?_ (pi, qi) hmem ?_
  · intro x _ s hs
    obtain ⟨s', hst, hsz, -⟩ := loop2_step st x s
    exact ⟨s', hst, hsz.trans hs⟩
  · intro x _ s s' _ hq hst
    obtain ⟨s'', hst', -, hmono⟩ := loop2_step st x s
    rw [hst] at hst'
    cases hst'
    exact ⟨hmono pai qai hq.1, hmono qai pai hq.2⟩
  · intro s s' hs hst
    exact loop2_step_fire st hi s hs hpc hqc hpne hqne hpa hqa s' hst

/-- Deliverable 3 (a): `d1 → d2` monotonicity. -/
theorem disjAdj_d2_mono (st : BuildState) (hi : BSInv st) {i j : Nat} :
    AdjHas (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
        i j →
      AdjHas (forIn st.prodPairs
        (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
        (BI.loop3 st)).run i j := by
  let _ := hi
  exact loop3_run_mono st _

/-- Deliverable 3 (b): `d2 → d3` monotonicity. -/
theorem disjAdj_d3_mono (st : BuildState) (tg : Std.HashMap.Raw Nat (Array (Nat × Nat)))
    (hi : BSInv st) {i j : Nat} :
    AdjHas (forIn st.prodPairs
        (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
        (BI.loop3 st)).run i j →
      AdjHas (forIn tg
        (forIn st.prodPairs
          (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
          (BI.loop3 st)).run
        BI.loop5).run i j := by
  let _ := hi
  exact loop5_run_mono tg _

/-- Deliverable 4: `exclusive_zero` rule recorded in `d2`. -/
theorem disjAdj_d2_exclusive_zero (st : BuildState) (hi : BSInv st) {pi qi pai : Nat}
    (hmem : (pi, qi) ∈ st.prodPairs.toList)
    (hpc : st.affs[pi]!.c = 0) (hqc : st.affs[qi]!.c = 0)
    (hsz : 2 ≤ st.affs[qi]!.terms.size)
    (hpa : boolIdOf st pi = some pai)
    (hfc : st.affs[qi]!.terms[0]!.2 = 1 ∨ st.affs[qi]!.terms[0]!.2 = GOLDILOCKS_P_MINUS_1)
    (hterms : ∀ t ∈ st.affs[qi]!.terms.toList, t.1 % 2 = 0 ∧ t.2 = st.affs[qi]!.terms[0]!.2 ∧
      ∃ bid, st.internMap[Affine.mainCur (t.1 / 2)]? = some bid ∧ st.isBool[bid]! = true) :
    ∀ t ∈ st.affs[qi]!.terms.toList, ∀ bid,
      st.internMap[Affine.mainCur (t.1 / 2)]? = some bid → bid ≠ pai →
      AdjHas (forIn st.prodPairs
          (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
          (BI.loop3 st)).run pai bid ∧
        AdjHas (forIn st.prodPairs
          (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
          (BI.loop3 st)).run bid pai :=
  loop3_run_exclusive_zero st hi _ (disjAdj_d1_size st hi) hmem hpc hqc hsz hpa hfc hterms

/-- Deliverable 5: final `sortedContains` lookup on `d3.map sortedDedup`. -/
theorem disjAdj_d3_sortedContains (st : BuildState)
    (tg : Std.HashMap.Raw Nat (Array (Nat × Nat))) (hi : BSInv st) {i j : Nat} :
    AdjHas (forIn tg
        (forIn st.prodPairs
          (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
          (BI.loop3 st)).run
        BI.loop5).run i j →
      i < st.affs.size →
      sortedContains ((forIn tg
        (forIn st.prodPairs
          (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
          (BI.loop3 st)).run
        BI.loop5).run.map sortedDedup)[i]! j = true := by
  intro hadj hlt
  have hlt' : i < (forIn tg
      (forIn st.prodPairs
        (forIn st.prodPairs (Array.replicate st.affs.size (#[] : Array Nat)) (BI.loop2 st)).run
        (BI.loop3 st)).run
      BI.loop5).run.size := by
    rw [disjAdj_d3_size st tg hi]; exact hlt
  exact sortedContains_map_sortedDedup hadj hlt'

/-! ## Axiom Fences -/

section DisjAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.disjAdj_d1_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disjAdj_d1_size

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.disjAdj_d2_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disjAdj_d2_size

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.disjAdj_d3_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disjAdj_d3_size

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.disjAdj_d1_direct_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disjAdj_d1_direct_pair

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.disjAdj_d2_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disjAdj_d2_mono

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.disjAdj_d3_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disjAdj_d3_mono

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.disjAdj_d2_exclusive_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disjAdj_d2_exclusive_zero

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.disjAdj_d3_sortedContains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disjAdj_d3_sortedContains

end DisjAxiomFences

end Ix.Cert.ProgramBridge.DynamicMemsegCert
