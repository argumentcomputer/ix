import IxCC.X86.Layout.Order

/-!
# What `Order.check` guarantees (layout step 2 of 3)

`Order.check` accepts an order exactly when its flattening is a
duplicate-free list of blocks of the program that contains the entry and
every reachable block, is closed under block targets (`placedClosed`), and
respects the groups (each group's list names only its blocks, a reachable
group entry first), with an optional trailing global `.text.cold` list
containing only non-entry cold blocks of groups in the shape. `Order.check_sound`
states these as propositions over the flattened list, which is what linearisation
renumbers by.
-/

namespace IxCC.X86.Layout.Proof

open IxCC.X86

/-! ## Sets built from lists -/

/-- The set of a list's elements. -/
def setOf (l : List Nat) : NatSet := l.foldl (fun acc b => acc.insert b) {}

theorem contains_foldl_insert :
    ∀ (l : List Nat) (acc : NatSet) (b : Nat),
      (l.foldl (fun acc b => acc.insert b) acc).contains b = true ↔ b ∈ l ∨ acc.contains b = true
  | [], acc, b => by simp
  | x :: xs, acc, b => by
      simp only [List.foldl_cons, List.mem_cons]
      rw [contains_foldl_insert xs (acc.insert x) b, Std.TreeSet.contains_insert]
      simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq]
      constructor
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h.symm)
        · exact .inr h
      · rintro ((h | h) | h)
        · exact .inr (.inl h.symm)
        · exact .inl h
        · exact .inr (.inr h)

theorem contains_setOf {l : List Nat} {b : Nat} : (setOf l).contains b = true ↔ b ∈ l := by
  rw [setOf, contains_foldl_insert]
  simp

theorem size_foldl_insert :
    ∀ (l : List Nat) (acc : NatSet),
      (l.foldl (fun acc b => acc.insert b) acc).size ≤ acc.size + l.length ∧
        ((l.foldl (fun acc b => acc.insert b) acc).size = acc.size + l.length →
          l.Nodup ∧ ∀ x ∈ l, acc.contains x = false)
  | [], acc => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, List.length_cons, List.nodup_cons, List.mem_cons]
      obtain ⟨le, eq⟩ := size_foldl_insert xs (acc.insert x)
      have hsize := Std.TreeSet.size_insert (t := acc) (k := x)
      refine ⟨?_, ?_⟩
      · split at hsize <;> omega
      · intro equal
        have inserted : (acc.insert x).size = acc.size + 1 := by split at hsize <;> omega
        have fresh : acc.contains x = false := by
          cases hc : acc.contains x
          · rfl
          · rw [hc] at hsize
            simp only [ite_true] at hsize
            omega
        obtain ⟨nodup, disjoint⟩ := eq (by omega)
        have notIn : x ∉ xs := fun mem => by
          have := disjoint x mem
          rw [Std.TreeSet.contains_insert] at this
          simp at this
        refine ⟨⟨notIn, nodup⟩, ?_⟩
        rintro y (rfl | mem)
        · exact fresh
        · have := disjoint y mem
          rw [Std.TreeSet.contains_insert] at this
          simp only [Bool.or_eq_false_iff] at this
          exact this.2

theorem nodup_of_setOf_size {l : List Nat} (h : (setOf l).size = l.length) : l.Nodup :=
  ((size_foldl_insert l {}).2 (by simpa [setOf] using h)).1

/-! ## Soundness -/

/-- What an accepted order guarantees, over its flattening. -/
structure OrderSound (p : Program) (s : Shape) (o : Order) : Prop where
  groups : o.length = s.groups.length ∨ o.length = s.groups.length + 1
  coldSuffix : ∀ coldTail, o.drop s.groups.length = [coldTail] →
    ∀ b ∈ coldTail, isColdInShape s b = true
  nodup : o.flatten.Nodup
  inRange : ∀ b ∈ o.flatten, b < p.blocks.size
  groupBlocks : ∀ g bs, (g, bs) ∈ s.groups.zip o → ∀ b ∈ bs, g.contains b = true
  groupEntry : ∀ g bs e, (g, bs) ∈ s.groups.zip o → g.entry = some e →
    (reachable p s.roots).contains e = true → bs.head? = some e
  reachable : ∀ b, (reachable p s.roots).contains b = true → b ∈ o.flatten
  entry : p.entry.toNat ∈ o.flatten
  closed : ∀ b ∈ o.flatten, ∀ blk, p.blocks[b]? = some blk → ∀ t ∈ blk.targets, t.toNat ∈ o.flatten

theorem Order.check_sound {p : Program} {s : Shape} {o : Order} (h : Order.check p s o = true) :
    OrderSound p s o := by
  simp only [Order.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨htail, hsize⟩, hrange⟩, hgroup⟩, hreach⟩, hentry⟩, hclosed⟩ := h
  have hgroups : o.length = s.groups.length ∨ o.length = s.groups.length + 1 := by
    cases hd : o.drop s.groups.length with
    | nil =>
        rw [hd] at htail
        simp only [beq_iff_eq] at htail
        exact .inl htail
    | cons c rest =>
        cases rest with
        | nil =>
            have hlen := congrArg List.length hd
            simp only [List.length_drop, List.length_singleton] at hlen
            exact .inr (by omega)
        | cons _ _ =>
            rw [hd] at htail
            cases htail
  have hcold : ∀ coldTail, o.drop s.groups.length = [coldTail] →
      ∀ b ∈ coldTail, isColdInShape s b = true := by
    intro coldTail hd b hb
    rw [hd] at htail
    exact (List.all_eq_true.1 htail) b hb
  have placed : ∀ b, (o.flatten.foldl (fun acc b => acc.insert b) ({} : NatSet)).contains b = true ↔
      b ∈ o.flatten := fun b => contains_setOf
  refine ⟨hgroups, hcold, nodup_of_setOf_size hsize, hrange, ?_, ?_, ?_, (placed _).1 hentry, ?_⟩
  · intro g bs member b hb
    exact (hgroup (g, bs) member).1 b hb
  · intro g bs e member he hseen
    have := (hgroup (g, bs) member).2
    simp only [he, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    rcases this with h | h
    · rw [hseen] at h
      cases h
    · exact h
  · intro b hb
    refine (placed b).1 (hreach b ?_)
    rw [Std.TreeSet.mem_toList]
    exact Std.TreeSet.mem_iff_contains.2 hb
  · intro b hb blk found t ht
    simp only [placedClosed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hclosed
    have mem : (blk, b) ∈ p.blocks.toList.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simpa using found
    rcases hclosed (blk, b) mem with h | h
    · rw [(placed b).2 hb] at h
      cases h
    · exact (placed _).1 (h t ht)

/-! ## Global `.text.cold` separation properties of `Order.produce` -/

theorem groupHotCold_cold_valid (m : NatMap Block) (seen : NatSet) (g : Group) {b : Nat}
    (hb : b ∈ (groupHotCold m seen g).2) :
    g.contains b = true ∧ g.cold.contains b = true ∧ (g.entry != some b) = true := by
  simp only [groupHotCold, List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨i, hi, rfl⟩, -⟩, hcold, hne⟩ := hb
  have hmem : g.start + i ∈ g.cold := (contains_setOf (l := g.cold) (b := g.start + i)).1 hcold
  refine ⟨?_, List.contains_iff_mem.2 hmem, hne⟩
  simp only [Group.contains, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem produce_coldSuffix_valid (p : Program) (s : Shape) {coldTail : List Nat}
    (h : (Order.produce p s).drop s.groups.length = [coldTail]) :
    ∀ b ∈ coldTail, isColdInShape s b = true := by
  unfold Order.produce at h
  dsimp only at h
  have hlen : (List.map (fun x => x.1)
      (List.map (groupHotCold (blockMap p) (reachable p s.roots)) s.groups)).length = s.groups.length := by
    simp
  split at h
  · rw [← hlen, List.drop_length] at h
    cases h
  · rw [List.drop_append, ← hlen, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append] at h
    simp only [List.cons.injEq, and_true] at h
    subst h
    intro b hb
    simp only [List.mem_flatten, List.mem_map] at hb
    obtain ⟨cs, ⟨hc, ⟨g, hg, rfl⟩, rfl⟩, hb⟩ := hb
    obtain ⟨hcont, hcold, hne⟩ := groupHotCold_cold_valid (blockMap p) (reachable p s.roots) g hb
    simp only [isColdInShape, List.any_eq_true, Bool.and_eq_true]
    exact ⟨g, hg, ⟨hcont, hcold⟩, hne⟩

private theorem pickBest_mem (score : Nat → Nat) :
    ∀ (l : List Nat) (y : Nat), pickBest score l = some y → y ∈ l
  | [], _, hy => by cases hy
  | c :: cs, y, hy => by
      unfold pickBest at hy
      cases hc : pickBest score cs with
      | none =>
          rw [hc] at hy
          cases hy
          exact List.mem_cons_self
      | some d =>
          rw [hc] at hy
          by_cases hlt : score d < score c
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hy
            subst hy
            exact List.mem_cons_of_mem _ (pickBest_mem score cs d hc)
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hy
            subst hy
            exact List.mem_cons_self

private theorem dropPlaced_mem (d : NatSet) :
    ∀ (l : List Nat) (y : Nat), y ∈ dropPlaced d l → y ∈ l
  | [], _, hy => hy
  | a :: as, y, hy => by
      unfold dropPlaced at hy
      split at hy
      · exact List.mem_cons_of_mem _ (dropPlaced_mem d as y hy)
      · exact hy

private theorem extendChain_mem_inv (m : NatMap Block) (ok : Nat → Bool) (shared : Nat → Nat → Nat)
    (P : Nat → Prop) (hok : ∀ t, ok t = true → P t) :
    ∀ fuel done order b, (∀ x ∈ order, P x) → P b →
      ∀ x ∈ (extendChain m ok shared fuel (done, order) b).2, P x
  | 0, _, _, _, hord, _, x, hx => hord x hx
  | fuel + 1, done, order, b, hord, hb, x, hx => by
      unfold extendChain at hx
      dsimp only at hx
      have hord' : ∀ y ∈ b :: order, P y := fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hb
        · exact hord y hy
      cases hp : pickBest (shared b) ((succsIn m ok b).filter fun t => !(done.insert b).contains t) with
      | none =>
          rw [hp] at hx
          exact hord' x hx
      | some t =>
          rw [hp] at hx
          have ht := pickBest_mem _ _ t hp
          have hokt : ok t = true := by
            simp only [succsIn, List.mem_filter] at ht
            exact ht.1.2
          exact extendChain_mem_inv m ok shared P hok fuel (done.insert b) (b :: order) t hord' (hok t hokt) x hx

private theorem treeMap_getD_insert_ne {α : Type} (m : NatMap α) {k k' : Nat} (v : α) (d : α) (hne : k' ≠ k) :
    (m.insert k v).getD k' d = m.getD k' d := by
  simp [Std.TreeMap.getD_insert, Ne.symm hne]

private theorem treeMap_get?_insert_ne {α : Type} (m : NatMap α) {k k' : Nat} (v : α) (hne : k' ≠ k) :
    (m.insert k v).get? k' = m.get? k' := by
  change (m.insert k v)[k']? = m[k']?
  simp [Std.TreeMap.getElem?_insert, Ne.symm hne]

private theorem loopStart_inv (done : NatSet) (P : Nat → Prop) :
    ∀ (ls : List (Nat × Nat)) (best : Option (Nat × Nat)) (cs : NatMap (List Nat)),
      (∀ s y, best = some (s, y) → P y) →
      (∀ h cur, cs.getD h [] = cur → ∀ y ∈ cur, P y) →
      (∀ y, (loopStart done ls best cs).1 = some y → P y) ∧
      (∀ h cur, (loopStart done ls best cs).2.getD h [] = cur → ∀ y ∈ cur, P y)
  | [], best, cs, hbest, hcs => by
      unfold loopStart
      refine ⟨fun y hy => ?_, hcs⟩
      cases best with
      | none => cases hy
      | some p => cases hy; exact hbest p.1 p.2 rfl
  | (size, h) :: rest, best, cs, hbest, hcs => by
      have hcs' : ∀ k cur, (cs.insert h (dropPlaced done (cs.getD h []))).getD k [] = cur →
          ∀ y ∈ cur, P y := by
        intro k cur hget y hy
        by_cases heq : k = h
        · subst heq
          rw [Std.TreeMap.getD_insert_self] at hget
          subst hget
          exact hcs k _ rfl y (dropPlaced_mem done _ y hy)
        · rw [treeMap_getD_insert_ne cs _ _ heq] at hget
          exact hcs k cur hget y hy
      have hstep : ∀ (hb : ∀ s y, best = some (s, y) → P y),
          (∀ y, (let cur := dropPlaced done (cs.getD h [])
                 let cursors := cs.insert h cur
                 match cur with
                 | [] => loopStart done rest best cursors
                 | x :: _ =>
                     let best' := match best with
                       | some (_, y) => some (size, min x y)
                       | none => some (size, x)
                     loopStart done rest best' cursors).1 = some y → P y) ∧
          (∀ k cur', (let cur := dropPlaced done (cs.getD h [])
                 let cursors := cs.insert h cur
                 match cur with
                 | [] => loopStart done rest best cursors
                 | x :: _ =>
                     let best' := match best with
                       | some (_, y) => some (size, min x y)
                       | none => some (size, x)
                     loopStart done rest best' cursors).2.getD k [] = cur' → ∀ y ∈ cur', P y) := by
        intro hb
        dsimp only
        cases hcur' : dropPlaced done (cs.getD h []) with
        | nil =>
            rw [hcur'] at hcs'
            exact loopStart_inv done P rest best _ hb hcs'
        | cons y ys =>
            have hyP : P y := hcs h _ rfl y (dropPlaced_mem done _ y (by rw [hcur']; exact List.mem_cons_self))
            rw [hcur'] at hcs'
            dsimp only
            apply loopStart_inv done P rest _ _ ?_ hcs'
            intro s z hz
            cases best with
            | none => cases hz; exact hyP
            | some p =>
                cases hz
                by_cases hle : y ≤ p.2
                · rw [Nat.min_eq_left hle]; exact hyP
                · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; exact hb p.1 p.2 rfl
      cases best with
      | none =>
          unfold loopStart
          dsimp only
          exact hstep hbest
      | some p =>
          unfold loopStart
          by_cases hlt : p.1 < size
          · simp only [hlt, decide_true, ↓reduceIte]
            refine ⟨fun y hy => ?_, hcs⟩
            cases hy
            exact hbest p.1 p.2 rfl
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact hstep hbest

private theorem chains_mem_inv (m : NatMap Block) (ok : Nat → Bool) (shared : Nat → Nat → Nat)
    (byBlock : NatMap (List (Nat × Nat))) (bound : Nat) (P : Nat → Prop)
    (hok : ∀ t, ok t = true → P t) :
    ∀ fuel done order pending cursors,
      (∀ x ∈ order, P x) →
      (∀ x ∈ pending, P x) →
      (∀ h cur, cursors.getD h [] = cur → ∀ x ∈ cur, P x) →
      ∀ x ∈ (chains m ok shared byBlock bound fuel (done, order) pending cursors).2, P x
  | 0, _, _, _, _, hord, _, _, x, hx => hord x hx
  | fuel + 1, done, order, pending, cursors, hord, hpend, hcur, x, hx => by
      unfold chains at hx
      cases hd : dropPlaced done pending with
      | nil =>
          rw [hd] at hx
          exact hord x hx
      | cons first rest =>
          rw [hd] at hx
          have hfirst : P first := hpend first (dropPlaced_mem done pending first (by rw [hd]; exact List.mem_cons_self))
          have hpend' : ∀ y ∈ first :: rest, P y :=
            fun y hy => hpend y (dropPlaced_mem done pending y (by rw [hd]; exact hy))
          cases hhead : order.head? with
          | none =>
              rw [hhead] at hx
              dsimp only at hx
              have hord' := extendChain_mem_inv m ok shared P hok bound done order first hord hfirst
              exact chains_mem_inv m ok shared byBlock bound P hok fuel _ _ (first :: rest) cursors
                hord' hpend' hcur x hx
          | some last =>
              rw [hhead] at hx
              dsimp only at hx
              have ⟨hs1, hs2⟩ := loopStart_inv done P (byBlock.getD last []) none cursors
                (fun _ _ h => by cases h) hcur
              have hstartP : P ((loopStart done (byBlock.getD last []) none cursors).1.getD first) := by
                cases h1 : (loopStart done (byBlock.getD last []) none cursors).1 with
                | none => exact hfirst
                | some y => exact hs1 y h1
              have hord' := extendChain_mem_inv m ok shared P hok bound done order _ hord hstartP
              exact chains_mem_inv m ok shared byBlock bound P hok fuel _ _ (first :: rest) _
                hord' hpend' hs2 x hx

private theorem loopBody_mem_inv (preds : NatMap (List Nat)) (P : Nat → Prop)
    (hpreds : ∀ b, ∀ u ∈ preds.getD b [], P u) :
    ∀ fuel body frontier,
      (∀ x, body.contains x = true → P x) →
      (∀ x ∈ frontier, P x) →
      ∀ x, (loopBody preds fuel body frontier).contains x = true → P x
  | 0, _, _, hbody, _, x, hx => hbody x hx
  | _ + 1, _, [], hbody, _, x, hx => hbody x hx
  | fuel + 1, body, a :: as, hbody, hfront, x, hx => by
      unfold loopBody at hx
      dsimp only at hx
      have hfold : ∀ (l : List Nat) (s : NatSet) (acc : List Nat),
          (∀ y ∈ l, P y) →
          (∀ y, s.contains y = true → P y) →
          (∀ y ∈ acc, P y) →
          let r := l.foldl (init := (s, acc)) fun (s, acc) b =>
            if s.contains b then (s, acc) else (s.insert b, b :: acc)
          (∀ y, r.1.contains y = true → P y) ∧ (∀ y ∈ r.2, P y) := by
        intro l
        induction l with
        | nil => intro s acc _ hs hacc; exact ⟨hs, hacc⟩
        | cons u us ih =>
            intro s acc hl hs hacc
            simp only [List.foldl_cons]
            split
            · exact ih s acc (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hs hacc
            · apply ih (s.insert u) (u :: acc) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
              · intro y hy
                rw [Std.TreeSet.contains_insert] at hy
                simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq] at hy
                rcases hy with rfl | hy
                · exact hl u List.mem_cons_self
                · exact hs y hy
              · intro y hy
                rcases List.mem_cons.1 hy with rfl | hy
                · exact hl y List.mem_cons_self
                · exact hacc y hy
      have ⟨hbody', _⟩ := hfold (a :: as) body [] hfront hbody (fun _ h => by cases h)
      apply loopBody_mem_inv preds P hpreds fuel _ _ hbody' _ x hx
      intro y hy
      rw [List.mem_flatMap] at hy
      obtain ⟨w, _, hyw⟩ := hy
      exact hpreds w y hyw

private theorem backEdges_inv (m : NatMap Block) (ok : Nat → Bool) (P : Nat → Prop)
    (hok : ∀ t, ok t = true → P t) :
    ∀ fuel onPath seen backs b,
      (∀ x, onPath.contains x = true → P x) →
      (∀ u h, (u, h) ∈ backs → P u ∧ P h) →
      P b →
      ∀ u h, (u, h) ∈ (backEdges m ok fuel onPath (seen, backs) b).2 → P u ∧ P h
  | 0, _, _, _, _, _, hbacks, _, u, h, huh => hbacks u h huh
  | fuel + 1, onPath, seen, backs, b, honPath, hbacks, hb, u, h, huh => by
      unfold backEdges at huh
      dsimp only at huh
      have honPath' : ∀ x, (onPath.insert b).contains x = true → P x := by
        intro x hx
        rw [Std.TreeSet.contains_insert] at hx
        simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq] at hx
        rcases hx with rfl | hx
        · exact hb
        · exact honPath x hx
      have hfold : ∀ (ts : List Nat) (acc : NatSet × List (Nat × Nat)),
          (∀ t ∈ ts, P t) →
          (∀ x y, (x, y) ∈ acc.2 → P x ∧ P y) →
          ∀ x y, (x, y) ∈ (ts.foldl (init := acc) fun (seen, backs) t =>
            if (onPath.insert b).contains t then (seen, (b, t) :: backs)
            else if seen.contains t then (seen, backs)
            else backEdges m ok fuel (onPath.insert b) (seen, backs) t).2 → P x ∧ P y := by
        intro ts
        induction ts with
        | nil => intro acc _ hacc x y hxy; exact hacc x y hxy
        | cons t rest ih =>
            intro acc hts hacc x y hxy
            simp only [List.foldl_cons] at hxy
            have htP : P t := hts t List.mem_cons_self
            have hrestP : ∀ z ∈ rest, P z := fun z hz => hts z (List.mem_cons_of_mem _ hz)
            apply ih _ hrestP _ x y hxy
            split
            · intro a c hac
              rcases List.mem_cons.1 hac with h1 | h2
              · cases h1; exact ⟨hb, htP⟩
              · exact hacc a c h2
            · split
              · exact hacc
              · exact backEdges_inv m ok P hok fuel (onPath.insert b) acc.1 acc.2 t honPath' hacc htP
      have hsuccs : ∀ t ∈ succsIn m ok b, P t := by
        intro t ht
        simp only [succsIn, List.mem_filter] at ht
        exact hok t ht.2
      exact hfold (succsIn m ok b) (seen.insert b, backs) hsuccs hbacks u h huh

private theorem predsIn_inv (m : NatMap Block) (ok : Nat → Bool) (P : Nat → Prop) :
    ∀ (members : List Nat), (∀ b ∈ members, P b) →
      ∀ t, ∀ u ∈ (predsIn m ok members).getD t [], P u := by
  intro members hmem
  have hfold : ∀ (ms : List Nat) (acc : NatMap (List Nat)),
      (∀ b ∈ ms, P b) →
      (∀ t, ∀ u ∈ acc.getD t [], P u) →
      ∀ t, ∀ u ∈ (ms.foldl (init := acc) fun acc b =>
        (succsIn m ok b).foldl (init := acc) fun acc t => acc.insert t (b :: acc.getD t [])).getD t [], P u := by
    intro ms
    induction ms with
    | nil => intro acc _ hacc; exact hacc
    | cons b bs ih =>
        intro acc hms hacc
        simp only [List.foldl_cons]
        have hbP : P b := hms b List.mem_cons_self
        have hinner : ∀ (ts : List Nat) (a : NatMap (List Nat)),
            (∀ t, ∀ u ∈ a.getD t [], P u) →
            ∀ t, ∀ u ∈ (ts.foldl (init := a) fun a t => a.insert t (b :: a.getD t [])).getD t [], P u := by
          intro ts
          induction ts with
          | nil => intro a ha; exact ha
          | cons t' rest' ih' =>
              intro a ha
              simp only [List.foldl_cons]
              apply ih'
              intro t u hu
              by_cases heq : t = t'
              · subst heq
                rw [Std.TreeMap.getD_insert_self] at hu
                rcases List.mem_cons.1 hu with rfl | hu
                · exact hbP
                · exact ha t u hu
              · rw [treeMap_getD_insert_ne a _ _ heq] at hu
                exact ha t u hu
        exact ih _ (fun z hz => hms z (List.mem_cons_of_mem _ hz)) (hinner (succsIn m ok b) acc hacc)
  exact hfold members {} hmem (fun _ _ hu => by simp at hu)

/-- Every block placed in the hot partition of `groupHotCold` is non-cold in `g`. -/
theorem groupHotCold_hot_not_cold (m : NatMap Block) (seen : NatSet) (g : Group) {b : Nat}
    (hb : b ∈ (groupHotCold m seen g).1) :
    (g.cold.contains b && g.entry != some b) = false := by
  unfold groupHotCold at hb
  dsimp only at hb
  rw [List.mem_reverse] at hb
  let coldSet : NatSet := g.cold.foldl (fun s b => s.insert b) {}
  let members := ((List.range g.count).map (g.start + ·)).filter seen.contains
  let isCold (x : Nat) : Bool := coldSet.contains x && g.entry != some x
  let hot := members.filter (!isCold ·)
  let ok (t : Nat) : Bool := g.contains t && seen.contains t && !isCold t
  let start := match g.entry with | some e => if seen.contains e then [e] else [] | none => []
  let pending := start ++ hot
  let fuel := members.length + 1
  let backs := (pending.foldl (init := (({} : NatSet), ([] : List (Nat × Nat)))) fun acc r =>
    if acc.1.contains r then acc else backEdges m ok fuel {} acc r).2
  let preds := predsIn m ok hot
  let latches : NatMap (List Nat) := backs.foldl (init := {}) fun acc (u, h) => acc.insert h (u :: acc.getD h [])
  let loops : List (Nat × NatSet) :=
    latches.toList.map fun (h, us) => (h, loopBody preds fuel (({} : NatSet).insert h) us)
  let cursors : NatMap (List Nat) := loops.foldl (init := {}) fun acc (h, body) => acc.insert h body.toList
  let P (x : Nat) : Prop := isCold x = false
  have hokP : ∀ t, ok t = true → P t := by
    intro t ht
    simp only [ok, Bool.and_eq_true, Bool.not_eq_true'] at ht
    exact ht.2
  have hhotP : ∀ x ∈ hot, P x := by
    intro x hx
    simp only [hot, List.mem_filter, Bool.not_eq_true'] at hx
    exact hx.2
  have hpendP : ∀ x ∈ pending, P x := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hst | hhot
    · cases he : g.entry with
      | none => simp [start, he] at hst
      | some e =>
          simp only [start, he] at hst
          split at hst
          · simp only [List.mem_singleton] at hst
            subst hst
            simp [P, isCold, he]
          · cases hst
    · exact hhotP x hhot
  have hbacks : ∀ u h, (u, h) ∈ backs → P u ∧ P h := by
    have hfold : ∀ (rs : List Nat) (acc : NatSet × List (Nat × Nat)),
        (∀ r ∈ rs, P r) →
        (∀ u h, (u, h) ∈ acc.2 → P u ∧ P h) →
        ∀ u h, (u, h) ∈ (rs.foldl (init := acc) fun acc r =>
          if acc.1.contains r then acc else backEdges m ok fuel {} acc r).2 →
        P u ∧ P h := by
      intro rs
      induction rs with
      | nil => intro acc _ hacc; exact hacc
      | cons r rest ih =>
          intro acc hrs hacc
          simp only [List.foldl_cons]
          apply ih _ (fun z hz => hrs z (List.mem_cons_of_mem _ hz))
          split
          · exact hacc
          · exact backEdges_inv m ok P hokP fuel {} acc.1 acc.2 r (fun _ hx => by simp at hx) hacc
              (hrs r List.mem_cons_self)
    exact hfold pending ({}, []) hpendP (fun _ _ h => by cases h)
  have hlatches : ∀ h us, (h, us) ∈ latches.toList → P h ∧ ∀ u ∈ us, P u := by
    have hfold : ∀ (bs : List (Nat × Nat)) (acc : NatMap (List Nat)),
        (∀ u h, (u, h) ∈ bs → P u ∧ P h) →
        (∀ h us, acc.get? h = some us → P h ∧ ∀ u ∈ us, P u) →
        ∀ h us, (bs.foldl (init := acc) fun acc (u, h) => acc.insert h (u :: acc.getD h [])).get? h = some us →
          P h ∧ ∀ u ∈ us, P u := by
      intro bs
      induction bs with
      | nil => intro acc _ hacc; exact hacc
      | cons uh rest ih =>
          intro acc hbs hacc
          simp only [List.foldl_cons]
          apply ih _ (fun a c hac => hbs a c (List.mem_cons_of_mem _ hac))
          intro h us hget
          have huh := hbs uh.1 uh.2 List.mem_cons_self
          by_cases heq : h = uh.2
          · subst heq
            have hself : (acc.insert uh.2 (uh.1 :: acc.getD uh.2 [])).get? uh.2 = some (uh.1 :: acc.getD uh.2 []) := by
              change (acc.insert uh.2 (uh.1 :: acc.getD uh.2 []))[uh.2]? = some (uh.1 :: acc.getD uh.2 [])
              simp
            rw [hself] at hget
            cases hget
            refine ⟨huh.2, fun u hu => ?_⟩
            rcases List.mem_cons.1 hu with rfl | hu
            · exact huh.1
            · rw [Std.TreeMap.getD_eq_getD_getElem?] at hu
              cases hold : acc[uh.2]? with
              | none => simp [hold] at hu
              | some prev =>
                  simp [hold] at hu
                  exact (hacc uh.2 prev hold).2 u hu
          · rw [treeMap_get?_insert_ne acc _ heq] at hget
            exact hacc h us hget
    intro h us hmem
    have hget : latches.get? h = some us := by
      change latches[h]? = some us
      exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hmem
    exact hfold backs {} hbacks (fun _ _ h => by simp at h) h us hget
  have hpreds := predsIn_inv m ok P hot hhotP
  have hcur : ∀ h cur, cursors.getD h [] = cur → ∀ x ∈ cur, P x := by
    have hfold : ∀ (ls : List (Nat × NatSet)) (acc : NatMap (List Nat)),
        (∀ h body, (h, body) ∈ ls → ∀ x, body.contains x = true → P x) →
        (∀ h cur, acc.getD h [] = cur → ∀ x ∈ cur, P x) →
        ∀ h cur, (ls.foldl (init := acc) fun acc (h, body) => acc.insert h body.toList).getD h [] = cur →
          ∀ x ∈ cur, P x := by
      intro ls
      induction ls with
      | nil => intro acc _ hacc; exact hacc
      | cons hb' rest ih =>
          intro acc hls hacc
          simp only [List.foldl_cons]
          apply ih _ (fun h body hm => hls h body (List.mem_cons_of_mem _ hm))
          intro h cur hget x hx
          by_cases heq : h = hb'.1
          · subst heq
            rw [Std.TreeMap.getD_insert_self] at hget
            subst hget
            exact hls hb'.1 hb'.2 List.mem_cons_self x
              (Std.TreeSet.mem_iff_contains.1 (Std.TreeSet.mem_toList.1 hx))
          · rw [treeMap_getD_insert_ne acc _ _ heq] at hget
            exact hacc h cur hget x hx
    apply hfold loops {} _ (fun _ _ h => by simp at h; subst h; intro _ hx; cases hx)
    intro h body hmem x hx
    rw [List.mem_map] at hmem
    obtain ⟨⟨h', us⟩, hlmem, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have ⟨hhP, husP⟩ := hlatches h' us hlmem
    apply loopBody_mem_inv preds P hpreds fuel _ us _ husP x hx
    intro y hy
    rw [Std.TreeSet.contains_insert] at hy
    simp only [Bool.or_eq_true, beq_iff_eq, Nat.compare_eq_eq] at hy
    rcases hy with rfl | hy
    · exact hhP
    · simp at hy
  have hPb : P b := chains_mem_inv m ok _ _ fuel P hokP fuel {} [] pending cursors
    (fun _ h => by cases h) hpendP hcur b hb
  have hiff : coldSet.contains b = g.cold.contains b := by
    cases hc : g.cold.contains b with
    | true =>
        exact (contains_setOf (l := g.cold) (b := b)).2 (List.contains_iff_mem.1 hc)
    | false =>
        cases hs : coldSet.contains b with
        | false => rfl
        | true =>
            have hmem := (contains_setOf (l := g.cold) (b := b)).1 hs
            rw [List.contains_iff_mem.2 hmem] at hc
            cases hc
  simp only [P, isCold] at hPb
  rw [hiff] at hPb
  exact hPb

/-- In `Order.produce p s`, every hot block appears in the leading `.text.hot`
prefix and every cold block appears in the single trailing `.text.cold` suffix. -/
theorem produce_hot_before_cold (p : Program) (s : Shape) :
    let o := Order.produce p s
    let hotFlat := (o.take s.groups.length).flatten
    let coldFlat := (o.drop s.groups.length).flatten
    o.flatten = hotFlat ++ coldFlat ∧
    (∀ b ∈ coldFlat, isColdInShape s b = true) ∧
    (∀ g bs, (g, bs) ∈ s.groups.zip (o.take s.groups.length) →
      ∀ b ∈ bs, (g.cold.contains b && g.entry != some b) = false) := by
  dsimp only
  refine ⟨by rw [← List.flatten_append, List.take_append_drop], ?_, ?_⟩
  · intro b hb
    unfold Order.produce at hb
    dsimp only at hb
    have hlen : (List.map (fun x => x.1)
        (List.map (groupHotCold (blockMap p) (reachable p s.roots)) s.groups)).length = s.groups.length := by
      simp
    split at hb
    · rw [← hlen, List.drop_length] at hb
      simp at hb
    · rw [List.drop_append, ← hlen, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append] at hb
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hb
      simp only [List.mem_flatten, List.mem_map] at hb
      obtain ⟨cs, ⟨hc, ⟨g, hg, rfl⟩, rfl⟩, hb⟩ := hb
      obtain ⟨hcont, hcold, hne⟩ := groupHotCold_cold_valid (blockMap p) (reachable p s.roots) g hb
      simp only [isColdInShape, List.any_eq_true, Bool.and_eq_true]
      exact ⟨g, hg, ⟨hcont, hcold⟩, hne⟩
  · intro g bs hmem b hb
    have htake : (Order.produce p s).take s.groups.length =
        (s.groups.map (groupHotCold (blockMap p) (reachable p s.roots))).map (·.1) := by
      unfold Order.produce
      dsimp only
      have hlen : (List.map (fun x => x.1)
          (List.map (groupHotCold (blockMap p) (reachable p s.roots)) s.groups)).length = s.groups.length := by
        simp
      split
      · rw [← hlen, List.take_length]
      · rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]
    rw [htake, List.map_map] at hmem
    have hzip : ∀ (gs : List Group) (f : Group → List Nat) (x : Group × List Nat),
        x ∈ gs.zip (gs.map f) → x.2 = f x.1 := by
      intro gs f
      induction gs with
      | nil => intro x hx; cases hx
      | cons g' gs' ih =>
          intro x hx
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · rfl
          · exact ih x hx
    have hbs : bs = (groupHotCold (blockMap p) (reachable p s.roots) g).1 :=
      hzip s.groups (fun g => (groupHotCold (blockMap p) (reachable p s.roots) g).1) (g, bs) hmem
    rw [hbs] at hb
    exact groupHotCold_hot_not_cold (blockMap p) (reachable p s.roots) g hb

end IxCC.X86.Layout.Proof
