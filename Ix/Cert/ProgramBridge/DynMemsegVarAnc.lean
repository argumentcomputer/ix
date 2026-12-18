import Ix.Cert.ProgramBridge.DynMemsegBuild

set_option autoImplicit false

/-! # `varBool`, `varAnc`, and `varsDisjoint` Layer for Dynamic-Channel `MEMSEG` Certificates

Proves the post-fixpoint extraction layer of `BoolAnalysis.build`:

1. `loop6_wf` / `loop6_contains`: the `varBool` scan (`BI.loop6`) produces a `WF` `Std.HashSet.Raw Nat`
   containing every column `col` with `StHasBool st (Affine.mainCur col)`.
2. `bfsAncestors_start`: `bfsAncestors le fuel start` always contains `start`.
3. `loop10_varAnc`: the `varAnc` loop (`BI.loop10`) maps every `v ∈ vb` with
   `st.internMap[Affine.mainCur v]? = some vid` to an ancestor array containing `vid`.
4. `varsDisjoint_of_adj`: any disjointness edge `sortedContains ba.disjAdj[s]! t = true` between
   ancestors `s ∈ au` and `t ∈ av` of distinct columns `u ≠ v` forces `ba.varsDisjoint u v = true`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis

/-! ## Section 1: `BI.loop6` (`varBool` well-formedness and completeness) -/

/-- One step of `BI.loop6`: always yields, preserves `WF`, and is monotone on `contains`. -/
theorem loop6_step (st : BuildState) (id : Nat) (s : Std.HashSet.Raw Nat × Array Nat)
    (hwf : s.1.WF) :
    ∃ s', (BI.loop6 st id s).run = .yield s' ∧ s'.1.WF ∧
      ∀ x, s.1.contains x = true → s'.1.contains x = true := by
  obtain ⟨vb, mb⟩ := s
  dsimp only at hwf ⊢
  unfold BI.loop6
  dsimp only
  by_cases hnb : (!st.isBool[id]!) = true
  · simp only [hnb, ↓reduceIte]
    exact ⟨(vb, mb), rfl, hwf, fun _ hx => hx⟩
  · simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    have hjp : ∀ vb' : Std.HashSet.Raw Nat, vb'.WF →
        (∀ x, vb.contains x = true → vb'.contains x = true) →
        ∃ s' : Std.HashSet.Raw Nat × Array Nat,
          ((if (st.affs[id]!.c == 0 && decide (st.affs[id]!.terms.size ≥ 2) &&
              st.affs[id]!.terms.all fun x => match x with | (k, _) => k % 2 == 0) = true then
            pure (ForInStep.yield (vb', mb.push id))
          else pure (ForInStep.yield (vb', mb))) :
            Id (ForInStep (Std.HashSet.Raw Nat × Array Nat))).run = .yield s' ∧
          s'.1.WF ∧ ∀ x, vb.contains x = true → s'.1.contains x = true := by
      intro vb' hwf' hmono
      by_cases hm : (st.affs[id]!.c == 0 && decide (st.affs[id]!.terms.size ≥ 2) &&
          st.affs[id]!.terms.all fun x => match x with | (k, _) => k % 2 == 0) = true
      · simp only [hm, ↓reduceIte]
        exact ⟨(vb', mb.push id), rfl, hwf', hmono⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact ⟨(vb', mb), rfl, hwf', hmono⟩
    by_cases h1 : (st.affs[id]!.c == 0 && st.affs[id]!.terms.size == 1) = true
    · simp only [h1, ↓reduceIte]
      generalize st.affs[id]!.terms[0]! = kv
      obtain ⟨k, v⟩ := kv
      dsimp only
      by_cases h2 : (k % 2 == 0 && v == 1) = true
      · simp only [h2, ↓reduceIte]
        refine hjp (vb.insert (k / 2)) hwf.insert (fun x hx => ?_)
        rw [Std.HashSet.Raw.contains_insert hwf]
        simp [hx]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact hjp vb hwf (fun _ hx => hx)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact hjp vb hwf (fun _ hx => hx)

/-- One step of `BI.loop6` at a boolean `Affine.mainCur col` inserts `col` into `varBool`. -/
theorem loop6_step_mainCur (st : BuildState) (id col : Nat) (s : Std.HashSet.Raw Nat × Array Nat)
    (hwf : s.1.WF) (hbool : st.isBool[id]! = true) (haff : st.affs[id]! = Affine.mainCur col) :
    ∃ s', (BI.loop6 st id s).run = .yield s' ∧ s'.1.contains col = true := by
  obtain ⟨vb, mb⟩ := s
  dsimp only at hwf ⊢
  unfold BI.loop6
  dsimp only
  have hnb : (!st.isBool[id]!) = false := by simp [hbool]
  simp only [hnb, Bool.false_eq_true, ↓reduceIte, haff]
  have hc : (Affine.mainCur col).c = 0 := rfl
  have hsz : (Affine.mainCur col).terms.size = 1 := rfl
  have ht0 : (Affine.mainCur col).terms[0]! = (2 * col, 1) := rfl
  have h1 : ((Affine.mainCur col).c == 0 && (Affine.mainCur col).terms.size == 1) = true := by
    simp [hc, hsz]
  have h2 : ((2 * col) % 2 == 0 && (1 : Nat) == 1) = true := by simp
  have hdiv : (2 * col) / 2 = col := by omega
  simp only [h1, ht0, h2, hdiv, ↓reduceIte]
  have hcont : (vb.insert col).contains col = true := by
    rw [Std.HashSet.Raw.contains_insert hwf]
    simp
  by_cases hm : ((Affine.mainCur col).c == 0 && decide ((Affine.mainCur col).terms.size ≥ 2) &&
      (Affine.mainCur col).terms.all fun x => match x with | (k, _) => k % 2 == 0) = true
  · simp only [hm, ↓reduceIte]
    exact ⟨(vb.insert col, mb.push id), rfl, hcont⟩
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(vb.insert col, mb), rfl, hcont⟩

theorem loop6_wf (st : BuildState) :
    ((forIn [:st.affs.size] ((rawSetEmpty : Std.HashSet.Raw Nat), (#[] : Array Nat))
      (BI.loop6 st)).run).1.WF := by
  refine forIn_range_inv (fun s : Std.HashSet.Raw Nat × Array Nat => s.1.WF)
    st.affs.size (rawSetEmpty, #[]) (BI.loop6 st) rawSetEmpty_wf ?_
  intro id _ s hs
  obtain ⟨s', hrun, hwf', _⟩ := loop6_step st id s hs
  rw [hrun]
  exact hwf'

theorem loop6_contains (st : BuildState) (hi : BSInv st) (col : Nat)
    (hb : StHasBool st (Affine.mainCur col)) :
    ((forIn [:st.affs.size] ((rawSetEmpty : Std.HashSet.Raw Nat), (#[] : Array Nat))
      (BI.loop6 st)).run).1.contains col = true := by
  obtain ⟨id, hid, hbool⟩ := hb
  obtain ⟨hlt, haff⟩ := hi.intern_sound (Affine.mainCur col) id hid
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_list_witness
    (fun s : Std.HashSet.Raw Nat × Array Nat => s.1.WF)
    (fun s : Std.HashSet.Raw Nat × Array Nat => s.1.contains col = true)
    _ (rawSetEmpty, #[]) (BI.loop6 st) rawSetEmpty_wf
    (fun i _ s hs => by
      obtain ⟨s', hrun, hwf', _⟩ := loop6_step st i s hs
      exact ⟨s', hrun, hwf'⟩)
    (fun i _ s s' hs hq hrun => by
      obtain ⟨s'', hrun', _, hmono⟩ := loop6_step st i s hs
      rw [hrun] at hrun'
      cases hrun'
      exact hmono col hq)
    id ?_
    (fun s s' hs hrun => by
      obtain ⟨s'', hrun', hcont⟩ := loop6_step_mainCur st id col s hs hbool haff
      rw [hrun] at hrun'
      cases hrun'
      exact hcont)
  rw [mem_range'_iff]
  simp only [Std.Legacy.Range.size]
  omega

/-! ## Section 2: `bfsAncestors` contains its starting node -/

private theorem bfsAncestorsFold_list_preserves (x : Nat) :
    ∀ (xs : List Nat) (acc : Std.HashSet.Raw Nat × Array Nat),
      acc.1.WF → acc.1.contains x = true →
      let res := xs.foldl (init := acc) fun (vis, q) nxt =>
        if vis.contains nxt then (vis, q) else (vis.insert nxt, q.push nxt)
      res.1.WF ∧ res.1.contains x = true
  | [], acc, hwf, hx => ⟨hwf, hx⟩
  | nxt :: xs, acc, hwf, hx => by
    obtain ⟨vis, q⟩ := acc
    dsimp only [List.foldl_cons] at hwf hx ⊢
    by_cases hc : vis.contains nxt = true
    · simp only [hc, ↓reduceIte]
      exact bfsAncestorsFold_list_preserves x xs (vis, q) hwf hx
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hx' : (vis.insert nxt).contains x = true := by
        rw [Std.HashSet.Raw.contains_insert hwf]
        simp [hx]
      exact bfsAncestorsFold_list_preserves x xs (vis.insert nxt, q.push nxt) hwf.insert hx'

private theorem bfsAncestorsFold_preserves (x : Nat) (nexts : Array Nat)
    (acc : Std.HashSet.Raw Nat × Array Nat) (hwf : acc.1.WF) (hx : acc.1.contains x = true) :
    let res := nexts.foldl (init := acc) fun (vis, q) nxt =>
      if vis.contains nxt then (vis, q) else (vis.insert nxt, q.push nxt)
    res.1.WF ∧ res.1.contains x = true := by
  rw [← Array.foldl_toList]
  exact bfsAncestorsFold_list_preserves x nexts.toList acc hwf hx

private theorem bfsAncestorsGo_preserves (le : Std.HashMap.Raw Nat (Array Nat)) (x : Nat) :
    ∀ (fuel : Nat) (visited : Std.HashSet.Raw Nat) (queue : Array Nat) (head : Nat),
      visited.WF → visited.contains x = true →
      (bfsAncestorsGo le fuel visited queue head).WF ∧
        (bfsAncestorsGo le fuel visited queue head).contains x = true
  | 0, visited, _, _, hwf, hx => by
    rw [bfsAncestorsGo.eq_1]
    exact ⟨hwf, hx⟩
  | fuel + 1, visited, queue, head, hwf, hx => by
    rw [bfsAncestorsGo.eq_2]
    by_cases h : head < queue.size
    · simp only [h, ↓reduceDIte]
      cases hle : le[queue[head]]? with
      | none =>
        exact bfsAncestorsGo_preserves le x fuel visited queue (head + 1) hwf hx
      | some nexts =>
        dsimp only
        have hfold := bfsAncestorsFold_preserves x nexts (visited, queue) hwf hx
        generalize nexts.foldl (init := (visited, queue))
          (fun (vis, q) nxt => if vis.contains nxt then (vis, q) else (vis.insert nxt, q.push nxt)) = p at hfold ⊢
        obtain ⟨visited', queue'⟩ := p
        exact bfsAncestorsGo_preserves le x fuel visited' queue' (head + 1) hfold.1 hfold.2
    · simp only [h, ↓reduceDIte]
      exact ⟨hwf, hx⟩

theorem bfsAncestors_start (le : Std.HashMap.Raw Nat (Array Nat)) (fuel start : Nat) :
    start ∈ (bfsAncestors le fuel start).toList := by
  unfold bfsAncestors
  dsimp only
  have hv0_wf : ((rawSetEmpty : Std.HashSet.Raw Nat).insert start).WF := rawSetEmpty_wf.insert
  have hv0_cont : ((rawSetEmpty : Std.HashSet.Raw Nat).insert start).contains start = true := by
    rw [Std.HashSet.Raw.contains_insert rawSetEmpty_wf]
    simp
  obtain ⟨hwf, hcont⟩ := bfsAncestorsGo_preserves le start fuel _ #[start] 0 hv0_wf hv0_cont
  rw [(sortedDedup_spec _).2]
  rw [Array.mem_toList_iff, Std.HashSet.Raw.mem_toArray hwf, Std.HashSet.Raw.mem_iff_contains]
  exact hcont

/-! ## Section 3: `BI.loop10` (`varAnc` contains each boolean variable's own id) -/

/-- One step of `BI.loop10`: always yields, preserves `varAnc.WF`, and updates `varAnc` at `w`
exactly when `st.internMap[Affine.mainCur w]?` is `some wid`. -/
theorem loop10_step (st : BuildState) (leVec : Std.HashMap.Raw Nat (Array Nat))
    (w : Nat) (s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Array Nat))
    (hwf : s.2.WF) :
    ∃ s', (BI.loop10 st leVec w s).run = .yield s' ∧ s'.2.WF ∧
      match st.internMap[Affine.mainCur w]? with
      | some wid => s'.2 = s.2.insert w (bfsAncestors leVec (st.affs.size + 1) wid)
      | none => s'.2 = s.2 := by
  obtain ⟨vl, va⟩ := s
  dsimp only at hwf ⊢
  unfold BI.loop10
  dsimp only
  cases hget : st.internMap[Affine.mainCur w]? with
  | none =>
    exact ⟨(vl, va), rfl, hwf, rfl⟩
  | some wid =>
    dsimp only
    rw [Id.run_bind]
    exact ⟨_, rfl, hwf.insert, rfl⟩

theorem loop10_varAnc (st : BuildState) (leVec : Std.HashMap.Raw Nat (Array Nat))
    (vb : Std.HashSet.Raw Nat) (hvb : vb.WF)
    (vl1 : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat))
    (v vid : Nat) (hv : vb.contains v = true)
    (hvid : st.internMap[Affine.mainCur v]? = some vid) :
    ∃ arr, ((forIn vb (vl1, (rawMapEmpty : Std.HashMap.Raw Nat (Array Nat)))
      (BI.loop10 st leVec)).run).2[v]? = some arr ∧ vid ∈ arr.toList := by
  rw [Std.HashSet.Raw.forIn_eq_forIn_toList hvb]
  have hvMem : v ∈ vb.toList :=
    (Std.HashSet.Raw.mem_toList hvb).mpr (Std.HashSet.Raw.mem_iff_contains.mpr hv)
  refine forIn_list_witness
    (fun s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Array Nat) => s.2.WF)
    (fun s : Std.HashMap.Raw Nat (Std.HashSet.Raw Nat) × Std.HashMap.Raw Nat (Array Nat) =>
      ∃ arr, s.2[v]? = some arr ∧ vid ∈ arr.toList)
    vb.toList (vl1, rawMapEmpty) (BI.loop10 st leVec) rawMapEmpty_wf
    (fun w _ s hs => by
      obtain ⟨s', hrun, hwf', _⟩ := loop10_step st leVec w s hs
      exact ⟨s', hrun, hwf'⟩)
    (fun w _ s s' hs hq hrun => by
      obtain ⟨s'', hrun', _, heq⟩ := loop10_step st leVec w s hs
      rw [hrun] at hrun'
      cases hrun'
      by_cases hwv : w = v
      · subst hwv
        rw [hvid] at heq
        rw [heq, Std.HashMap.Raw.getElem?_insert hs]
        simp only [beq_self_eq_true, ↓reduceIte]
        exact ⟨bfsAncestors leVec (st.affs.size + 1) vid, rfl,
          bfsAncestors_start leVec (st.affs.size + 1) vid⟩
      · cases hget : st.internMap[Affine.mainCur w]? with
        | none =>
          rw [hget] at heq
          rw [heq]
          exact hq
        | some wid =>
          rw [hget] at heq
          rw [heq, Std.HashMap.Raw.getElem?_insert hs]
          simp only [beq_false_of_ne hwv, Bool.false_eq_true, ↓reduceIte]
          exact hq)
    v hvMem
    (fun s s' hs hrun => by
      obtain ⟨s'', hrun', _, heq⟩ := loop10_step st leVec v s hs
      rw [hrun] at hrun'
      cases hrun'
      rw [hvid] at heq
      rw [heq, Std.HashMap.Raw.getElem?_insert hs]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨bfsAncestors leVec (st.affs.size + 1) vid, rfl,
        bfsAncestors_start leVec (st.affs.size + 1) vid⟩)

/-! ## Section 4: `varsDisjoint_of_adj` -/

namespace VarsDisjointLoops
split_forIn_bodies BoolAnalysis.varsDisjoint as VD
end VarsDisjointLoops

/-- If `sortedContains arr t = true`, then `arr` is non-empty. -/
private theorem sortedContains_isEmpty_false {arr : Array Nat} {t : Nat}
    (h : sortedContains arr t = true) : arr.isEmpty = false := by
  cases he : arr.isEmpty
  · rfl
  · exfalso
    have hsz : arr.size = 0 := by simpa [Array.isEmpty] using he
    unfold sortedContains at h
    rw [hsz, sortedContainsGo.eq_1] at h
    cases h

/-- Generic early-return witness for an `Option Bool × Unit` loop that only ever yields `(none, ())`
or returns `.done (some true, ())`. -/
private theorem forIn_list_early_true {α : Type} :
    ∀ (L : List α) (f : α → Option Bool × Unit → Id (ForInStep (Option Bool × Unit))),
      (∀ x ∈ L, (f x (none, ())).run = .yield (none, ()) ∨
        (f x (none, ())).run = .done (some true, ())) →
      ∀ x0 ∈ L, (f x0 (none, ())).run = .done (some true, ()) →
      (forIn (m := Id) L (none, ()) f).run.1 = some true
  | [], _, _, _, hx0, _ => by cases hx0
  | x :: xs, f, hstep, x0, hx0, hfire => by
    rw [List.forIn_cons, Id.run_bind]
    rcases hstep x (List.mem_cons_self ..) with hy | hd
    · rw [hy]
      dsimp only
      rcases List.mem_cons.mp hx0 with rfl | hmem
      · rw [hfire] at hy
        cases hy
      · exact forIn_list_early_true xs f
          (fun y hy' => hstep y (List.mem_cons_of_mem x hy')) x0 hmem hfire
    · rw [hd]
      rfl

/-- One step of `varsDisjoint`'s route-2 loop (`VD.loop1`) only ever yields `none` or returns
`some true`. -/
private theorem vd_loop1_step (ba : BoolAnalysis) (vUps : Array Nat) (a : Nat)
    (s : Option Bool × Unit) :
    (VarsDisjointLoops.VD.loop1 ba vUps a s).run.value.1 = none ∨
      (VarsDisjointLoops.VD.loop1 ba vUps a s).run.value.1 = some true := by
  unfold VarsDisjointLoops.VD.loop1
  dsimp only
  cases ba.varPosSums[a]? with
  | none => exact Or.inl rfl
  | some sa =>
    dsimp only
    rw [Id.run_bind]
    generalize hri : (forIn (m := Id) vUps ((none : Option Bool), ()) _).run = ri
    have hri_inv : ri.1 = none ∨ ri.1 = some true := by
      rw [← hri]
      refine forIn_array_inv (fun p : Option Bool × Unit => p.1 = none ∨ p.1 = some true)
        vUps (none, ()) _ (Or.inl rfl) ?_
      intro b _ _ _
      by_cases hab : (a != b) = true
      · simp only [hab, ↓reduceIte]
        cases ba.varPosSums[b]? with
        | none => exact Or.inl rfl
        | some sb =>
          by_cases hc : sortedHasCommon sa sb = true
          · simp only [hc, ↓reduceIte]; exact Or.inr rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl
      · simp only [hab, Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl
    rcases hri_inv with h0 | h1
    · rw [h0]; exact Or.inl rfl
    · rw [h1]; exact Or.inr rfl

/-- Route-2 loop (`VD.loop1`) only ever finishes with `none` or `some true`. -/
private theorem vd_loop1_inv (ba : BoolAnalysis) (uUps vUps : Array Nat) :
    (forIn (m := Id) uUps ((none : Option Bool), ()) (VarsDisjointLoops.VD.loop1 ba vUps)).run.1 = none ∨
      (forIn (m := Id) uUps ((none : Option Bool), ()) (VarsDisjointLoops.VD.loop1 ba vUps)).run.1 = some true :=
  forIn_array_inv (fun p : Option Bool × Unit => p.1 = none ∨ p.1 = some true)
    uUps (none, ()) (VarsDisjointLoops.VD.loop1 ba vUps) (Or.inl rfl)
    (fun a _ s _ => vd_loop1_step ba vUps a s)

/-- Route-3 inner loop (`for t in av`) only ever finishes with `none` or `some true`. -/
private theorem vd_loop2_inner_inv (adj av : Array Nat) :
    let r := (forIn (m := Id) av ((none : Option Bool), ()) fun t _ =>
      if sortedContains adj t = true then pure (.done (some true, ()))
      else pure (.yield (none, ()))).run
    r.1 = none ∨ r.1 = some true := by
  refine forIn_array_inv (fun s : Option Bool × Unit => s.1 = none ∨ s.1 = some true)
    av (none, ()) _ (Or.inl rfl) ?_
  intro t _ _ _
  by_cases hc : sortedContains adj t = true
  · simp only [hc, ↓reduceIte]; exact Or.inr rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl

/-- Route-3 inner loop returns `some true` when `t ∈ av.toList` satisfies `sortedContains adj t = true`. -/
private theorem vd_loop2_inner_true (adj av : Array Nat) {t : Nat}
    (ht : t ∈ av.toList) (hadj : sortedContains adj t = true) :
    (forIn (m := Id) av ((none : Option Bool), ()) fun t' _ =>
      if sortedContains adj t' = true then pure (.done (some true, ()))
      else pure (.yield (none, ()))).run.1 = some true := by
  rw [← Array.forIn_toList]
  refine forIn_list_early_true av.toList _ ?_ t ht ?_
  · intro t' _
    by_cases hc : sortedContains adj t' = true
    · simp only [hc, ↓reduceIte]; exact Or.inr rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl
  · simp only [hadj, ↓reduceIte]
    rfl

/-- One step of `varsDisjoint`'s route-3 loop (`VD.loop2`) either yields `(none, ())` or stops with
`(some true, ())`. -/
private theorem vd_loop2_step (ba : BoolAnalysis) (av : Array Nat) (s : Nat) :
    (VarsDisjointLoops.VD.loop2 ba av s (none, ())).run = .yield (none, ()) ∨
      (VarsDisjointLoops.VD.loop2 ba av s (none, ())).run = .done (some true, ()) := by
  unfold VarsDisjointLoops.VD.loop2
  dsimp only
  by_cases he : ba.disjAdj[s]!.isEmpty = true
  · simp only [he, ↓reduceIte]; exact Or.inl rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    rw [Id.run_bind]
    have hinner := vd_loop2_inner_inv ba.disjAdj[s]! av
    generalize (forIn (m := Id) av ((none : Option Bool), ()) _).run = r at hinner ⊢
    rcases hinner with h0 | h1
    · rw [h0]; exact Or.inl rfl
    · rw [h1]; exact Or.inr rfl

/-- One step of `VD.loop2` fires `.done (some true, ())` when `ba.disjAdj[s]!` contains `t ∈ av`. -/
private theorem vd_loop2_step_fire (ba : BoolAnalysis) (av : Array Nat) {s t : Nat}
    (ht : t ∈ av.toList) (hadj : sortedContains ba.disjAdj[s]! t = true) :
    (VarsDisjointLoops.VD.loop2 ba av s (none, ())).run = .done (some true, ()) := by
  unfold VarsDisjointLoops.VD.loop2
  dsimp only
  have hne : ba.disjAdj[s]!.isEmpty = false := sortedContains_isEmpty_false hadj
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [Id.run_bind]
  have hinner := vd_loop2_inner_true ba.disjAdj[s]! av ht hadj
  generalize (forIn (m := Id) av ((none : Option Bool), ()) _).run = r at hinner ⊢
  rw [hinner]
  rfl

/-- Route-3 loop (`VD.loop2`) returns `some true` when `s ∈ au` has neighbor `t ∈ av`. -/
private theorem vd_loop2_true (ba : BoolAnalysis) (au av : Array Nat) {s t : Nat}
    (hs : s ∈ au.toList) (ht : t ∈ av.toList) (hadj : sortedContains ba.disjAdj[s]! t = true) :
    (forIn (m := Id) au ((none : Option Bool), ()) (VarsDisjointLoops.VD.loop2 ba av)).run.1 = some true := by
  rw [← Array.forIn_toList]
  exact forIn_list_early_true au.toList (VarsDisjointLoops.VD.loop2 ba av)
    (fun s' _ => vd_loop2_step ba av s') s hs (vd_loop2_step_fire ba av ht hadj)

theorem varsDisjoint_of_adj (ba : BoolAnalysis) {u v : Nat} (huv : u ≠ v)
    {au av : Array Nat} (hu : ba.varAnc[u]? = some au) (hv : ba.varAnc[v]? = some av)
    {s t : Nat} (hs : s ∈ au.toList) (ht : t ∈ av.toList)
    (hadj : sortedContains ba.disjAdj[s]! t = true) :
    ba.varsDisjoint u v = true := by
  unfold varsDisjoint
  rw [ite_eq_right (show ¬ (u == v) = true by simp [huv])]
  prog_step 1
  cases ba.varPosSums[u]? <;> cases ba.varPosSums[v]?
  case some.some su sv =>
    prog_step 1
    by_cases hc : sortedHasCommon su sv = true
    · rw [ite_eq_left hc]; rfl
    · rw [ite_eq_right hc]
      prog_step 3
      rw [Id.run_bind]
      generalize hr2 : (forIn (m := Id) (#[u] ++ (ba.varLe.getD u rawSetEmpty).toArray)
        ((none : Option Bool), ()) _).run = r2
      replace hr2 : (forIn (m := Id) (#[u] ++ (ba.varLe.getD u rawSetEmpty).toArray)
        ((none : Option Bool), ()) (VarsDisjointLoops.VD.loop1 ba (#[v] ++ (ba.varLe.getD v rawSetEmpty).toArray))).run = r2 := hr2
      have hr2_inv := vd_loop1_inv ba (#[u] ++ (ba.varLe.getD u rawSetEmpty).toArray)
        (#[v] ++ (ba.varLe.getD v rawSetEmpty).toArray)
      rw [hr2] at hr2_inv
      prog_step 1
      rcases hr2_inv with hnone | htrue
      · rw [hnone]
        prog_step 1
        rw [hu]
        prog_step 1
        rw [hv]
        prog_step 1
        rw [Id.run_bind]
        generalize hr3 : (forIn (m := Id) au ((none : Option Bool), ()) _).run = r3
        replace hr3 : (forIn (m := Id) au ((none : Option Bool), ()) (VarsDisjointLoops.VD.loop2 ba av)).run = r3 := hr3
        have hr3_true := vd_loop2_true ba au av hs ht hadj
        rw [hr3] at hr3_true
        prog_step 1
        rw [hr3_true]
        rfl
      · rw [htrue]
        rfl
  all_goals
    prog_step 4
    rw [Id.run_bind]
    generalize hr2 : (forIn (m := Id) (#[u] ++ (ba.varLe.getD u rawSetEmpty).toArray)
      ((none : Option Bool), ()) _).run = r2
    replace hr2 : (forIn (m := Id) (#[u] ++ (ba.varLe.getD u rawSetEmpty).toArray)
      ((none : Option Bool), ()) (VarsDisjointLoops.VD.loop1 ba (#[v] ++ (ba.varLe.getD v rawSetEmpty).toArray))).run = r2 := hr2
    have hr2_inv := vd_loop1_inv ba (#[u] ++ (ba.varLe.getD u rawSetEmpty).toArray)
      (#[v] ++ (ba.varLe.getD v rawSetEmpty).toArray)
    rw [hr2] at hr2_inv
    prog_step 1
    rcases hr2_inv with hnone | htrue
    · rw [hnone]
      prog_step 1
      rw [hu]
      prog_step 1
      rw [hv]
      prog_step 1
      rw [Id.run_bind]
      generalize hr3 : (forIn (m := Id) au ((none : Option Bool), ()) _).run = r3
      replace hr3 : (forIn (m := Id) au ((none : Option Bool), ()) (VarsDisjointLoops.VD.loop2 ba av)).run = r3 := hr3
      have hr3_true := vd_loop2_true ba au av hs ht hadj
      rw [hr3] at hr3_true
      prog_step 1
      rw [hr3_true]
      rfl
    · rw [htrue]
      rfl

/-! ## Section 5: Axiom Fences -/

section VarAncAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.loop6_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loop6_wf

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.loop6_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loop6_contains

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.bfsAncestors_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bfsAncestors_start

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.loop10_varAnc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loop10_varAnc

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.varsDisjoint_of_adj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms varsDisjoint_of_adj

end VarAncAxiomFences

end Ix.Cert.ProgramBridge.DynamicMemsegCert
