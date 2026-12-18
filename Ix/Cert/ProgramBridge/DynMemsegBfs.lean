import Ix.Cert.ProgramBridge.DynMemsegBase

set_option autoImplicit false

/-! # `bfsAncestors` and `varsDisjoint` Specifications for Dynamic-Channel `MEMSEG` Certificates

Propositional facts about two unmodified `AdmissionSpec.BoolAnalysis` routines:

1. **`bfsAncestors`.** The result is strictly sorted (`bfsAncestors_sorted`), and with fuel
   `N + 1` it contains every vertex `le`-reachable from `start` once all edge targets are `< N`
   (`bfsAncestors_complete`). The proof carries a `(visited, queue, head)` loop invariant: the
   queue is duplicate-free, bounded by `N` (hence of length `≤ N`), mirrors `visited`, and every
   already-dequeued vertex has all its successors visited.
2. **`varsDisjoint`.** Each of its three `true` exits is reachable from the corresponding witness:
   a common element of the two `varPosSums` entries (`varsDisjoint_of_posSums`), a common element
   of the `varPosSums` entries of two distinct upper bounds (`varsDisjoint_of_ups`), or a
   `disjAdj` edge between the two ancestor lists (`varsDisjoint_of_anc`).

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark.AdmissionSpec BoolAnalysis

/-! ## Section 1: `bfsAncestors` -/

theorem ite_true_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem ite_false_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

theorem dite_true_of {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := by
  simp [h]

theorem dite_false_of {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := by
  simp [h]

/-- One `le`-edge `u → v`. -/
def LeEdge (le : Std.HashMap.Raw Nat (Array Nat)) (u v : Nat) : Prop :=
  ∃ arr, le[u]? = some arr ∧ v ∈ arr.toList

/-- Reflexive-transitive closure of `LeEdge`. -/
inductive LeReach (le : Std.HashMap.Raw Nat (Array Nat)) : Nat → Nat → Prop
  | refl (a : Nat) : LeReach le a a
  | step {a b c : Nat} : LeReach le a b → LeEdge le b c → LeReach le a c

theorem nodup_length_le_of_subset : ∀ (l S : List Nat), l.Nodup → (∀ x ∈ l, x ∈ S) →
    l.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, S, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hxS : x ∈ S := hsub x (List.mem_cons_self ..)
    have ih := nodup_length_le_of_subset xs (S.erase x) hnd.2 (fun y hy => by
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy)))
    rw [List.length_erase_of_mem hxS] at ih
    have hpos : 0 < S.length := List.length_pos_of_mem hxS
    simp only [List.length_cons]
    omega

theorem nodup_length_le_of_lt {l : List Nat} {N : Nat} (hnd : l.Nodup)
    (hb : ∀ x ∈ l, x < N) : l.length ≤ N := by
  have h := nodup_length_le_of_subset l (List.range N) hnd (fun x hx => List.mem_range.mpr (hb x hx))
  simpa using h

/-- Queue/visited agreement: `vis` is well-formed and holds exactly the queue entries, which are
pairwise distinct and `< N`. -/
def QInv (N : Nat) (vis : Std.HashSet.Raw Nat) (q : Array Nat) : Prop :=
  vis.WF ∧ (∀ x, vis.contains x = true ↔ x ∈ q.toList) ∧ q.toList.Nodup ∧ ∀ x ∈ q.toList, x < N

theorem bfs_foldl_spec (N : Nat)
    (f : Std.HashSet.Raw Nat × Array Nat → Nat → Std.HashSet.Raw Nat × Array Nat)
    (hf : ∀ vis q x, f (vis, q) x =
      if vis.contains x = true then (vis, q) else (vis.insert x, q.push x)) :
    ∀ (L : List Nat) (vis : Std.HashSet.Raw Nat) (q : Array Nat), QInv N vis q →
      (∀ x ∈ L, x < N) →
      QInv N (L.foldl f (vis, q)).1 (L.foldl f (vis, q)).2 ∧
      (∀ x ∈ L, (L.foldl f (vis, q)).1.contains x = true) ∧
      ∃ ext, (L.foldl f (vis, q)).2.toList = q.toList ++ ext
  | [], _, q, hq, _ => by
    refine ⟨hq, fun _ h => by simp at h, [], ?_⟩
    rw [List.append_nil]
    rfl
  | x :: xs, vis, q, hq, hb => by
    rw [List.foldl_cons, hf]
    have hbx : x < N := hb x (List.mem_cons_self ..)
    have hbs : ∀ y ∈ xs, y < N := fun y hy => hb y (List.mem_cons_of_mem x hy)
    by_cases hc : vis.contains x = true
    · rw [ite_true_of hc]
      obtain ⟨h1, h2, ext, h3⟩ := bfs_foldl_spec N f hf xs vis q hq hbs
      refine ⟨h1, fun y hy => ?_, ext, h3⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · apply (h1.2.1 y).mpr
        rw [h3]
        exact List.mem_append_left _ ((hq.2.1 y).mp hc)
      · exact h2 y hy
    · rw [ite_false_of hc]
      have hxq : x ∉ q.toList := fun hm => hc ((hq.2.1 x).mpr hm)
      have hq' : QInv N (vis.insert x) (q.push x) := by
        refine ⟨hq.1.insert, fun y => ?_, ?_, ?_⟩
        · rw [Std.HashSet.Raw.contains_insert hq.1, Array.toList_push, List.mem_append,
            List.mem_singleton, Bool.or_eq_true, beq_iff_eq, hq.2.1 y]
          constructor
          · rintro (rfl | h)
            · exact Or.inr rfl
            · exact Or.inl h
          · rintro (h | rfl)
            · exact Or.inr h
            · exact Or.inl rfl
        · rw [Array.toList_push, List.nodup_append]
          refine ⟨hq.2.2.1, by simp, ?_⟩
          intro a ha b hb'
          rw [List.mem_singleton] at hb'
          subst hb'
          intro hab
          subst hab
          exact hxq ha
        · intro y hy
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hq.2.2.2 y hy
          · exact hbx
      obtain ⟨h1, h2, ext, h3⟩ := bfs_foldl_spec N f hf xs _ _ hq' hbs
      refine ⟨h1, fun y hy => ?_, [x] ++ ext, by rw [h3, Array.toList_push, List.append_assoc]⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · apply (h1.2.1 y).mpr
        rw [h3, Array.toList_push]
        simp
      · exact h2 y hy

theorem bfs_foldl_spec' (N : Nat)
    (f : Std.HashSet.Raw Nat × Array Nat → Nat → Std.HashSet.Raw Nat × Array Nat)
    (hf : ∀ vis q x, f (vis, q) x =
      if vis.contains x = true then (vis, q) else (vis.insert x, q.push x))
    (arr : Array Nat) (vis : Std.HashSet.Raw Nat) (q : Array Nat)
    (hq : QInv N vis q) (hb : ∀ x ∈ arr.toList, x < N) :
    QInv N (arr.foldl f (vis, q)).1 (arr.foldl f (vis, q)).2 ∧
      (∀ x ∈ arr.toList, (arr.foldl f (vis, q)).1.contains x = true) ∧
      ∃ ext, (arr.foldl f (vis, q)).2.toList = q.toList ++ ext := by
  have h := bfs_foldl_spec N f hf arr.toList vis q hq hb
  rw [Array.foldl_toList] at h
  exact h

/-- Loop invariant of `bfsAncestorsGo`. -/
structure BfsInv (le : Std.HashMap.Raw Nat (Array Nat)) (N start : Nat)
    (vis : Std.HashSet.Raw Nat) (q : Array Nat) (head : Nat) : Prop where
  qinv : QInv N vis q
  head_le : head ≤ q.size
  start_mem : start ∈ q.toList
  done : ∀ u ∈ q.toList.take head, ∀ (arr : Array Nat), le[u]? = some arr → ∀ v ∈ arr.toList,
    vis.contains v = true

/-- `vis` is well-formed, contains `start`, and is closed under `le`-edges. -/
def BfsClosed (le : Std.HashMap.Raw Nat (Array Nat)) (start : Nat) (vis : Std.HashSet.Raw Nat) :
    Prop :=
  vis.WF ∧ vis.contains start = true ∧
    ∀ u, vis.contains u = true → ∀ (arr : Array Nat), le[u]? = some arr → ∀ v ∈ arr.toList,
      vis.contains v = true

theorem bfsInv_step {le : Std.HashMap.Raw Nat (Array Nat)} {N start : Nat}
    {vis vis' : Std.HashSet.Raw Nat} {q q' : Array Nat} {head : Nat}
    (hi : BfsInv le N start vis q head) (h : head < q.size) (hq' : QInv N vis' q')
    (hcov : ∀ (arr : Array Nat), le[q[head]]? = some arr → ∀ v ∈ arr.toList, vis'.contains v = true)
    (hext : ∃ ext, q'.toList = q.toList ++ ext) : BfsInv le N start vis' q' (head + 1) := by
  obtain ⟨ext, hext⟩ := hext
  have hlen : q'.size = q.size + ext.length := by
    have := congrArg List.length hext
    simpa using this
  have hsub : ∀ x, vis.contains x = true → vis'.contains x = true := fun x hx =>
    (hq'.2.1 x).mpr (by rw [hext]; exact List.mem_append_left _ ((hi.qinv.2.1 x).mp hx))
  refine ⟨hq', by omega, by rw [hext]; exact List.mem_append_left _ hi.start_mem, ?_⟩
  intro u hu arr harr v hv
  have htk : q'.toList.take (head + 1) = q.toList.take head ++ [q[head]] := by
    rw [hext, List.take_append_of_le_length (by simp; omega), List.take_add_one,
      List.getElem?_eq_getElem (by simp; omega)]
    simp
  rw [htk, List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact hsub v (hi.done u hu arr harr v hv)
  · exact hcov arr harr v hv

theorem bfsGo_closed (le : Std.HashMap.Raw Nat (Array Nat)) (N : Nat)
    (hbd : ∀ (u : Nat) (arr : Array Nat), le[u]? = some arr → ∀ v ∈ arr.toList, v < N) (start : Nat) :
    ∀ (fuel : Nat) (vis : Std.HashSet.Raw Nat) (q : Array Nat) (head : Nat),
      BfsInv le N start vis q head → N + 1 ≤ fuel + head →
      BfsClosed le start (bfsAncestorsGo le fuel vis q head)
  | 0, vis, q, head, hi, hf => by
    exfalso
    have h1 := nodup_length_le_of_lt hi.qinv.2.2.1 hi.qinv.2.2.2
    have h2 := hi.head_le
    simp only [Array.length_toList] at h1
    omega
  | fuel + 1, vis, q, head, hi, hf => by
    unfold bfsAncestorsGo
    by_cases h : head < q.size
    · rw [dite_true_of h]
      extract_lets cur
      have hcur : cur = q[head] := rfl
      clear_value cur
      subst hcur
      cases hle : le[q[head]]? with
      | none =>
        dsimp only
        refine bfsGo_closed le N hbd start fuel vis q (head + 1) ?_ (by omega)
        exact bfsInv_step hi h hi.qinv (fun arr harr => by rw [hle] at harr; cases harr) ⟨[], by simp⟩
      | some nexts =>
        dsimp only
        have hb : ∀ x ∈ nexts.toList, x < N := fun x hx => hbd _ nexts hle x hx
        refine bfsGo_closed le N hbd start fuel _ _ (head + 1) ?_ (by omega)
        refine bfsInv_step hi h ?_ ?_ ?_
        · exact (bfs_foldl_spec' N _ (by intros; rfl) nexts vis q hi.qinv hb).1
        · intro arr harr
          rw [hle] at harr
          cases harr
          exact (bfs_foldl_spec' N _ (by intros; rfl) nexts vis q hi.qinv hb).2.1
        · exact (bfs_foldl_spec' N _ (by intros; rfl) nexts vis q hi.qinv hb).2.2
    · rw [dite_false_of h]
      have hhd : head = q.size := by have := hi.head_le; omega
      refine ⟨hi.qinv.1, (hi.qinv.2.1 start).mpr hi.start_mem, fun u hu arr harr v hv => ?_⟩
      have hu' := (hi.qinv.2.1 u).mp hu
      have htake : q.toList.take head = q.toList := List.take_of_length_le (by simp; omega)
      exact hi.done u (by rw [htake]; exact hu') arr harr v hv

theorem leReach_closed {le : Std.HashMap.Raw Nat (Array Nat)} {start : Nat}
    {vis : Std.HashSet.Raw Nat} (hc : BfsClosed le start vis) {v : Nat}
    (hr : LeReach le start v) : vis.contains v = true := by
  induction hr with
  | refl => exact hc.2.1
  | step _ he ih =>
    obtain ⟨arr, harr, hv⟩ := he
    exact hc.2.2 _ ih arr harr _ hv

theorem bfsAncestors_sorted (le : Std.HashMap.Raw Nat (Array Nat)) (fuel start : Nat) :
    (bfsAncestors le fuel start).toList.Pairwise (· < ·) := by
  unfold bfsAncestors
  exact (sortedDedup_spec _).1

theorem bfsAncestors_complete (le : Std.HashMap.Raw Nat (Array Nat)) (N : Nat)
    (hbd : ∀ (u : Nat) (arr : Array Nat), le[u]? = some arr → ∀ v ∈ arr.toList, v < N) (start : Nat) (hs : start < N)
    (v : Nat) (hr : LeReach le start v) : v ∈ (bfsAncestors le (N + 1) start).toList := by
  have hinit : BfsInv le N start ((rawSetEmpty : Std.HashSet.Raw Nat).insert start) #[start] 0 := by
    refine ⟨⟨rawSetEmpty_wf.insert, fun x => ?_, by simp, by simpa using hs⟩, by simp, by simp,
      by simp⟩
    rw [Std.HashSet.Raw.contains_insert rawSetEmpty_wf, rawSetEmpty_contains, Bool.or_false,
      beq_iff_eq]
    show start = x ↔ x ∈ [start]
    rw [List.mem_singleton]
    exact ⟨Eq.symm, Eq.symm⟩
  have hc := bfsGo_closed le N hbd start (N + 1) _ _ 0 hinit (by omega)
  show v ∈ (sortedDedup (bfsAncestorsGo le (N + 1)
    ((rawSetEmpty : Std.HashSet.Raw Nat).insert start) #[start] 0).toArray).toList
  generalize bfsAncestorsGo le (N + 1) ((rawSetEmpty : Std.HashSet.Raw Nat).insert start)
    #[start] 0 = vis at hc ⊢
  have hmem := leReach_closed hc hr
  rw [(sortedDedup_spec _).2, Array.mem_toList_iff, Std.HashSet.Raw.mem_toArray hc.1,
    Std.HashSet.Raw.mem_iff_contains]
  exact hmem

/-! ## Section 2: `varsDisjoint` -/

/-- The two step shapes of every `varsDisjoint` loop body: continue, or return `true`. -/
def StepGood (r : ForInStep (Option Bool × Unit)) : Prop :=
  r = .yield (none, ()) ∨ r = .done (some true, ())

theorem forIn_list_hit {α σ : Type} (P Q : σ → Prop) :
    ∀ (L : List α) (init : σ) (f : α → σ → Id (ForInStep σ)) (x0 : α),
      (∀ x ∈ L, ∀ s, P s →
        (∃ s', (f x s).run = .done s' ∧ Q s') ∨ ∃ s', (f x s).run = .yield s' ∧ P s') →
      (∀ s, P s → ∃ s', (f x0 s).run = .done s' ∧ Q s') →
      P init → x0 ∈ L →
      Q (forIn (m := Id) L init f).run
  | [], _, _, _, _, _, _, hx => by cases hx
  | x :: xs, init, f, x0, hstep, hw, hp, hx0 => by
    rw [List.forIn_cons, Id.run_bind]
    by_cases hxe : x = x0
    · subst hxe
      obtain ⟨s', hs', hq⟩ := hw init hp
      rw [hs']
      exact hq
    · rcases hstep x (List.mem_cons_self ..) init hp with ⟨s', hs', hq⟩ | ⟨s', hs', hp'⟩
      · rw [hs']
        exact hq
      · rw [hs']
        refine forIn_list_hit P Q xs s' f x0 (fun y hy => hstep y (List.mem_cons_of_mem x hy)) hw
          hp' ?_
        rcases List.mem_cons.mp hx0 with h | h
        · exact absurd h.symm hxe
        · exact h

theorem loop_ret {α : Type} (L : Array α) (init : Option Bool × Unit)
    (f : α → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
    (hinit : init.1 = none ∨ init.1 = some true)
    (hg : ∀ x ∈ L.toList, ∀ s, StepGood (f x s).run) :
    (forIn (m := Id) L init f).run.1 = none ∨ (forIn (m := Id) L init f).run.1 = some true :=
  forIn_array_inv (fun s : Option Bool × Unit => s.1 = none ∨ s.1 = some true) L init f hinit
    (fun x hx s _ => by
      rcases hg x hx s with h | h
      · rw [h]; exact Or.inl rfl
      · rw [h]; exact Or.inr rfl)

theorem loop_hit {α : Type} (L : Array α) (init : Option Bool × Unit)
    (f : α → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
    (hg : ∀ x ∈ L.toList, ∀ s, StepGood (f x s).run) (x0 : α) (hx0 : x0 ∈ L.toList)
    (hw : ∀ s, (f x0 s).run = .done (some true, ())) :
    (forIn (m := Id) L init f).run.1 = some true := by
  rw [← Array.forIn_toList]
  exact forIn_list_hit (fun _ => True) (fun s : Option Bool × Unit => s.1 = some true) L.toList
    init f x0
    (fun x hx s _ => by
      rcases hg x hx s with h | h
      · exact Or.inr ⟨_, h, trivial⟩
      · exact Or.inl ⟨_, h, rfl⟩)
    (fun s _ => ⟨_, hw s, rfl⟩) trivial hx0

theorem mem_ups_of {ba : BoolAnalysis} {u a : Nat} (hwu : (ba.varLe.getD u rawSetEmpty).WF)
    (ha : a = u ∨ (ba.varLe.getD u rawSetEmpty).contains a = true) :
    a ∈ (#[u] ++ (ba.varLe.getD u rawSetEmpty).toArray).toList := by
  rw [Array.toList_append, List.mem_append]
  rcases ha with rfl | ha
  · exact Or.inl (by simp)
  · exact Or.inr (Array.mem_toList_iff.mpr ((Std.HashSet.Raw.mem_toArray hwu).mpr
      (Std.HashSet.Raw.mem_iff_contains.mpr ha)))

theorem varsDisjoint_of_posSums (ba : BoolAnalysis) {u v : Nat} (huv : u ≠ v) {su sv : Array Nat}
    (hu : ba.varPosSums[u]? = some su) (hv : ba.varPosSums[v]? = some sv)
    (hsu : su.toList.Pairwise (· < ·)) (hsv : sv.toList.Pairwise (· < ·)) {x : Nat}
    (hxu : x ∈ su.toList) (hxv : x ∈ sv.toList) : ba.varsDisjoint u v = true := by
  unfold BoolAnalysis.varsDisjoint
  extract_lets uUps vUps jp
  rw [ite_false_of (by simpa using huv)]
  simp only [hu, hv]
  rw [ite_true_of (sortedHasCommon_eq_true_of_common hsu hsv hxu hxv)]
  rfl

theorem varsDisjoint_of_ups (ba : BoolAnalysis) {u v a b : Nat} (huv : u ≠ v)
    (hwu : (ba.varLe.getD u rawSetEmpty).WF) (hwv : (ba.varLe.getD v rawSetEmpty).WF)
    (ha : a = u ∨ (ba.varLe.getD u rawSetEmpty).contains a = true)
    (hb : b = v ∨ (ba.varLe.getD v rawSetEmpty).contains b = true) (hab : a ≠ b)
    {sa sb : Array Nat} (hsa : ba.varPosSums[a]? = some sa) (hsb : ba.varPosSums[b]? = some sb)
    (hsa' : sa.toList.Pairwise (· < ·)) (hsb' : sb.toList.Pairwise (· < ·)) {x : Nat}
    (hxa : x ∈ sa.toList) (hxb : x ∈ sb.toList) : ba.varsDisjoint u v = true := by
  unfold BoolAnalysis.varsDisjoint
  extract_lets uUps vUps jp
  have hjp : (jp ()).run = true := by
    simp only [jp]
    refine id_run_bind_of (Q := fun r : Bool => r = true)
      (R := fun r : Option Bool × Unit => r.1 = some true) ?_ ?_
    · refine loop_hit uUps _ _ ?_ a (mem_ups_of hwu ha) ?_
      · intro y _ st
        try dsimp only
        split
        · refine id_run_bind_of (Q := StepGood)
            (R := fun r : Option Bool × Unit => r.1 = none ∨ r.1 = some true) ?_ ?_
          · refine loop_ret vUps _ _ (Or.inl rfl) ?_
            intro z _ st'
            try dsimp only
            repeat' split
            all_goals first | exact Or.inl rfl | exact Or.inr rfl
          · intro r hr
            try dsimp only
            split
            · rename_i r' hr'
              rcases hr with h | h
              · rw [h] at hr'
                cases hr'
              · rw [h] at hr'
                cases hr'
                exact Or.inr rfl
            · exact Or.inl rfl
        · exact Or.inl rfl
      · intro st
        try dsimp only
        rw [hsa]
        try dsimp only
        refine id_run_bind_of (Q := fun r => r = ForInStep.done (some true, ()))
          (R := fun r : Option Bool × Unit => r.1 = some true) ?_ ?_
        · refine loop_hit vUps _ _ ?_ b (mem_ups_of hwv hb) ?_
          · intro z _ st'
            try dsimp only
            repeat' split
            all_goals first | exact Or.inl rfl | exact Or.inr rfl
          · intro st'
            try dsimp only
            rw [ite_true_of (by simpa using hab), hsb]
            try dsimp only
            rw [ite_true_of (sortedHasCommon_eq_true_of_common hsa' hsb' hxa hxb)]
            rfl
        · intro r hr
          try dsimp only
          rw [hr]
          rfl
    · intro r hr
      try dsimp only
      rw [hr]
      rfl
  clear_value jp
  rw [ite_false_of (by simpa using huv)]
  split
  · split
    · rfl
    · exact hjp
  · exact hjp

theorem varsDisjoint_of_anc (ba : BoolAnalysis) {u v : Nat} (huv : u ≠ v) {au av : Array Nat}
    (hau : ba.varAnc[u]? = some au) (hav : ba.varAnc[v]? = some av) {s t : Nat}
    (hs : s ∈ au.toList) (ht : t ∈ av.toList) (hsorted : ba.disjAdj[s]!.toList.Pairwise (· < ·))
    (hadj : t ∈ ba.disjAdj[s]!.toList) : ba.varsDisjoint u v = true := by
  unfold BoolAnalysis.varsDisjoint
  extract_lets uUps vUps jp
  have hne : ¬ (ba.disjAdj[s]!.isEmpty = true) := by
    intro h
    have hpos := List.length_pos_of_mem hadj
    have hsz : ba.disjAdj[s]!.size = 0 := by simpa [Array.isEmpty] using h
    simp only [Array.length_toList] at hpos
    omega
  have hjp : (jp ()).run = true := by
    simp only [jp]
    refine id_run_bind_of (Q := fun r : Bool => r = true)
      (R := fun r : Option Bool × Unit => r.1 = none ∨ r.1 = some true) ?_ ?_
    · refine loop_ret uUps _ _ (Or.inl rfl) ?_
      intro y _ st
      try dsimp only
      split
      · refine id_run_bind_of (Q := StepGood)
          (R := fun r : Option Bool × Unit => r.1 = none ∨ r.1 = some true) ?_ ?_
        · refine loop_ret vUps _ _ (Or.inl rfl) ?_
          intro z _ st'
          try dsimp only
          repeat' split
          all_goals first | exact Or.inl rfl | exact Or.inr rfl
        · intro r hr
          try dsimp only
          split
          · rename_i r' hr'
            rcases hr with h | h
            · rw [h] at hr'
              cases hr'
            · rw [h] at hr'
              cases hr'
              exact Or.inr rfl
          · exact Or.inl rfl
      · exact Or.inl rfl
    · intro r hr
      try dsimp only
      rcases hr with h | h
      · rw [h]
        try dsimp only
        rw [hau]
        try dsimp only
        rw [hav]
        try dsimp only
        refine id_run_bind_of (Q := fun r : Bool => r = true)
          (R := fun r : Option Bool × Unit => r.1 = some true) ?_ ?_
        · refine loop_hit au _ _ ?_ s hs ?_
          · intro y _ st
            try dsimp only
            split
            · exact Or.inl rfl
            · refine id_run_bind_of (Q := StepGood)
                (R := fun r : Option Bool × Unit => r.1 = none ∨ r.1 = some true) ?_ ?_
              · refine loop_ret av _ _ (Or.inl rfl) ?_
                intro z _ st'
                try dsimp only
                repeat' split
                all_goals first | exact Or.inl rfl | exact Or.inr rfl
              · intro r hr
                try dsimp only
                split
                · rename_i r' hr'
                  rcases hr with h | h
                  · rw [h] at hr'
                    cases hr'
                  · rw [h] at hr'
                    cases hr'
                    exact Or.inr rfl
                · exact Or.inl rfl
          · intro st
            try dsimp only
            rw [ite_false_of hne]
            refine id_run_bind_of (Q := fun r => r = ForInStep.done (some true, ()))
              (R := fun r : Option Bool × Unit => r.1 = some true) ?_ ?_
            · refine loop_hit av _ _ ?_ t ht ?_
              · intro z _ st'
                try dsimp only
                repeat' split
                all_goals first | exact Or.inl rfl | exact Or.inr rfl
              · intro st'
                try dsimp only
                rw [ite_true_of (sortedContains_eq_true_of_mem hsorted hadj)]
                rfl
            · intro r hr
              try dsimp only
              rw [hr]
              rfl
        · intro r hr
          try dsimp only
          rw [hr]
          rfl
      · rw [h]
        rfl
  clear_value jp
  rw [ite_false_of (by simpa using huv)]
  split
  · split
    · rfl
    · exact hjp
  · exact hjp

/-! ## Section 3: Axiom Fences -/

section BfsAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.bfsAncestors_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bfsAncestors_sorted

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.bfsAncestors_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bfsAncestors_complete

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.varsDisjoint_of_posSums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms varsDisjoint_of_posSums

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.varsDisjoint_of_ups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms varsDisjoint_of_ups

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.varsDisjoint_of_anc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms varsDisjoint_of_anc

end BfsAxiomFences

end Ix.Cert.ProgramBridge.DynamicMemsegCert
