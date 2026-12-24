/-
  Fast pinned table order (phase-1 finish and phase 2).

  `pinnedOrder` places one term at a time: among the remaining terms whose
  nearest stored descendants are all placed, the one with the larger in-degree,
  then the smaller ID. The specification scans every remaining term at every
  step (quadratic in the stored terms). `pinnedOrderFast` keeps the ready terms
  in a `Std.TreeSet` of priority keys (`pinnedKey`, in-degree descending then
  ID ascending) and, after each placement, adds the users of the placed term
  that became ready. Each wake rechecks all of a user's nearest stored
  descendants, so the placement is O((k + Σ_u |deps u|²) log k). The nearest
  stored descendants are still computed by `pinnedDeps`.

  `pinnedOrder_eq_fast : @pinnedOrder = @pinnedOrderFast` (`@[csimp]`) holds
  for every input: the fast placement runs when the stored terms are strictly
  increasing (the case of every caller), and the specification otherwise.
-/
module

public import Ix.Sharing.Exact.Uniform
public import Ix.Sharing.Exact.PinnedDeps
import all Ix.Sharing.Exact.Uniform
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas
import Std.Data.TreeSet.Lemmas

public section

namespace Ix.Sharing.Exact

/-! ## The placement -/

/-- Priority key of a term in the pinned order (smaller first): the larger
in-degree first, then the smaller ID, for terms below `B` with in-degree at
most `D`. -/
@[inline] def pinnedKey (deg : Array Nat) (D B t : Nat) : Nat := (D - deg[t]!) * B + t

/-- Whether every nearest stored descendant of `t` is placed. -/
@[inline] def pinnedReady (deps : Std.HashMap Nat (Array Nat)) (placed : Std.HashSet Nat)
    (t : Nat) : Bool :=
  (deps.getD t #[]).all placed.contains

/-- The users of every term: `u` (once per occurrence) for each stored `u`
with `d` among its nearest stored descendants, at `d`. -/
def pinnedUsers (deps : Std.HashMap Nat (Array Nat)) (stored : Array Nat) :
    Std.HashMap Nat (Array Nat) :=
  stored.foldl (fun us u => (deps.getD u #[]).foldl
    (fun us d => us.alter d fun o => some ((o.getD #[]).push u)) us) {}

/-- Add the keys of the unplaced terms of `us` that are ready. -/
def pinnedWake (deg : Array Nat) (deps : Std.HashMap Nat (Array Nat)) (D B : Nat)
    (placed : Std.HashSet Nat) (us : Array Nat) (ready : Std.TreeSet Nat) : Std.TreeSet Nat :=
  us.foldl (fun r u =>
    if !placed.contains u && pinnedReady deps placed u then r.insert (pinnedKey deg D B u)
    else r) ready

/-- `pinnedPlace` with the ready terms kept as keys in `ready`; the unplaced
terms are the stored terms not in `placed`. -/
def pinnedPlaceFast (deg : Array Nat) (deps users : Std.HashMap Nat (Array Nat)) (D B : Nat)
    (stored : Array Nat) :
    Nat → Array Nat → Std.HashSet Nat → Std.TreeSet Nat → Array Nat
  | 0, order, placed, _ => order ++ stored.filter (!placed.contains ·)
  | fuel + 1, order, placed, ready =>
    match ready.min? with
    | none => order ++ stored.filter (!placed.contains ·)
    | some key =>
      let pick := key % B
      let placed := placed.insert pick
      pinnedPlaceFast deg deps users D B stored fuel (order.push pick) placed
        (pinnedWake deg deps D B placed (users.getD pick #[]) (ready.erase key))

/-- Strictly increasing. -/
def incList : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a < b) && incList (b :: l)

/-- Build flat `users` (for `d < B`) and initial `pending` dep counts (for `u ∈ stored`)
in one pass with RC=1 in-place array updates. -/
private def pinnedInitCount (deps : Std.HashMap Nat (Array Nat)) (B : Nat) (stored : Array Nat) :
    Array (Array Nat) × Array Nat :=
  stored.foldl (fun (st : Array (Array Nat) × Array Nat) u =>
    match st with
    | (us, pend) =>
      let ds := deps.getD u #[]
      let pend := pend.set! u ds.size
      let us := ds.foldl (fun us d => if d < B then us.modify d (·.push u) else us) us
      (us, pend)) (Array.replicate B #[], Array.replicate B 0)

/-- Initial ready priority set from `pending` counts (`pend[u]! == 0`). -/
private def pinnedReadyInit (deg : Array Nat) (D B : Nat) (pend : Array Nat) (stored : Array Nat) :
    Std.TreeSet Nat :=
  stored.foldl (fun r u => if pend[u]! == 0 then r.insert (pinnedKey deg D B u) else r) {}

/-- Decrement `pending` for each user occurrence of the newly placed term and enqueue any that hit 0. -/
private def pinnedWakeCount (deg : Array Nat) (D B : Nat) (placed : Array Bool)
    (us : Array Nat) (pend : Array Nat) (ready : Std.TreeSet Nat) : Array Nat × Std.TreeSet Nat :=
  us.foldl (fun (st : Array Nat × Std.TreeSet Nat) u =>
    match st with
    | (pend, ready) =>
      let p := pend[u]! - 1
      let pend := pend.set! u p
      let ready := if p == 0 && !placed[u]! then ready.insert (pinnedKey deg D B u) else ready
      (pend, ready)) (pend, ready)

/-- O((k + Σ|deps|) log k) placement loop using flat `placed`, `pending`, and `users` arrays. -/
private def pinnedPlaceCount (deg : Array Nat) (users : Array (Array Nat)) (D B : Nat)
    (stored : Array Nat) :
    Nat → Array Nat → Array Bool → Array Nat → Std.TreeSet Nat → Array Nat
  | 0, order, placed, _, _ => order ++ stored.filter (!placed[·]!)
  | fuel + 1, order, placed, pend, ready =>
    match ready.min? with
    | none => order ++ stored.filter (!placed[·]!)
    | some key =>
      let pick := key % B
      let placed := placed.set! pick true
      let (pend, ready) := pinnedWakeCount deg D B placed users[pick]! pend (ready.erase key)
      pinnedPlaceCount deg users D B stored fuel (order.push pick) placed pend ready

/-- `pinnedOrder` with a priority set of ready terms (module doc). -/
def pinnedOrderFast (dag : Dag) (deg : Array Nat) (stored : Array Nat) : Array Nat :=
  if incList stored.toList then
    let deps := pinnedDeps dag stored
    let D := stored.foldl (fun m t => max m deg[t]!) 0
    let B := stored.foldl (fun m t => max m (t + 1)) 0
    if stored.size < 16 then
      let ready := pinnedWake deg deps D B {} stored {}
      pinnedPlaceFast deg deps (pinnedUsers deps stored) D B stored stored.size #[] {} ready
    else
      let (users, pend) := pinnedInitCount deps B stored
      let ready := pinnedReadyInit deg D B pend stored
      pinnedPlaceCount deg users D B stored stored.size #[] (Array.replicate B false) pend ready
  else pinnedOrder dag deg stored

/-! ## Keys -/

theorem lex_lt {x y t a B : Nat} (ht : t < B) (ha : a < B) :
    x * B + t < y * B + a ↔ x < y ∨ (x = y ∧ t < a) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
    · exact Or.inl hxy
    · subst hxy; exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have h1 : (y + 1) * B ≤ x * B := Nat.mul_le_mul_right B hxy
      rw [Nat.succ_mul] at h1
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have h1 : (x + 1) * B ≤ y * B := Nat.mul_le_mul_right B h
      rw [Nat.succ_mul] at h1
      omega
    · omega

/-- The terms the keys are taken over: below `B`, in-degree at most `D`. -/
def KeyOK (deg : Array Nat) (D B t : Nat) : Prop := t < B ∧ deg[t]! ≤ D

theorem pinnedKey_mod {deg : Array Nat} {D B t : Nat} (h : KeyOK deg D B t) :
    pinnedKey deg D B t % B = t := by
  unfold pinnedKey
  rw [Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt h.1

theorem pinnedKey_inj {deg : Array Nat} {D B t a : Nat} (ht : KeyOK deg D B t)
    (ha : KeyOK deg D B a) (h : pinnedKey deg D B t = pinnedKey deg D B a) : t = a := by
  have := congrArg (· % B) h
  simp only [pinnedKey_mod ht, pinnedKey_mod ha] at this
  exact this

/-- The tie order of `pinnedPick` is the key order. -/
theorem better_iff_key {deg : Array Nat} {D B t a : Nat} (ht : KeyOK deg D B t)
    (ha : KeyOK deg D B a) :
    (deg[t]! > deg[a]! || (deg[t]! == deg[a]! && t < a)) = true ↔
      pinnedKey deg D B t < pinnedKey deg D B a := by
  unfold pinnedKey
  rw [lex_lt ht.1 ha.1]
  have h1 := ht.2
  have h2 := ha.2
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

/-! ## The pick -/

/-- The fold of `pinnedPick` (any step function `f` with its two equations):
the least key of the list, or `none`. -/
theorem pinnedPick_fold {deg : Array Nat} {D B : Nat} (f : Option Nat → Nat → Option Nat)
    (hf1 : ∀ t, f none t = some t)
    (hf2 : ∀ a t, f (some a) t =
      if (deg[t]! > deg[a]! || (deg[t]! == deg[a]! && t < a)) = true then some t else some a) :
    ∀ (L : List Nat) (acc : Option Nat),
      (∀ t ∈ L, KeyOK deg D B t) → (∀ a, acc = some a → KeyOK deg D B a) →
      (L.foldl f acc = none ↔ acc = none ∧ L = []) ∧
        ∀ m, L.foldl f acc = some m → (m ∈ L ∨ acc = some m) ∧ KeyOK deg D B m ∧
          (∀ x ∈ L, pinnedKey deg D B m ≤ pinnedKey deg D B x) ∧
          (∀ a, acc = some a → pinnedKey deg D B m ≤ pinnedKey deg D B a) := by
  intro L
  induction L with
  | nil =>
    intro acc _ hacc
    simp only [List.foldl_nil]
    refine ⟨by simp, fun m hm => ⟨Or.inr hm, hacc m hm, fun x hx => by simp at hx, fun a ha => ?_⟩⟩
    rw [hm] at ha; cases ha; exact Nat.le_refl _
  | cons t ts ih =>
    intro acc hL hacc
    simp only [List.foldl_cons]
    have ht := hL t (List.mem_cons_self)
    have hts : ∀ x ∈ ts, KeyOK deg D B x := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    cases acc with
    | none =>
      rw [hf1]
      obtain ⟨hnone, hsome⟩ := ih (some t) hts (fun a ha => by cases ha; exact ht)
      refine ⟨⟨fun h => absurd (hnone.mp h).1 (by simp), fun h => by simp at h⟩, fun m hm => ?_⟩
      obtain ⟨hmem, hok, hle, hlea⟩ := hsome m hm
      refine ⟨?_, hok, fun x hx => ?_, fun a ha => by cases ha⟩
      · rcases hmem with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · cases h; exact Or.inl List.mem_cons_self
      · rcases List.mem_cons.mp hx with h | h
        · subst h; exact hlea x rfl
        · exact hle x h
    | some a =>
      rw [hf2]
      have ha := hacc a rfl
      by_cases hb : (deg[t]! > deg[a]! || (deg[t]! == deg[a]! && t < a)) = true
      · simp only [hb, ite_true]
        have hlt := (better_iff_key ht ha).mp hb
        obtain ⟨hnone, hsome⟩ := ih (some t) hts (fun a ha => by cases ha; exact ht)
        refine ⟨⟨fun h => absurd (hnone.mp h).1 (by simp), fun h => by simp at h⟩, fun m hm => ?_⟩
        obtain ⟨hmem, hok, hle, hlea⟩ := hsome m hm
        have hmt := hlea t rfl
        refine ⟨?_, hok, fun x hx => ?_, fun a' ha' => ?_⟩
        · rcases hmem with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · cases h; exact Or.inl List.mem_cons_self
        · rcases List.mem_cons.mp hx with h | h
          · subst h; exact hmt
          · exact hle x h
        · cases ha'; omega
      · simp only [hb, Bool.false_eq_true, ite_false]
        have hge : pinnedKey deg D B a ≤ pinnedKey deg D B t := by
          have := mt (better_iff_key ht ha).mpr hb
          omega
        obtain ⟨hnone, hsome⟩ := ih (some a) hts (fun a' ha' => by cases ha'; exact ha)
        refine ⟨⟨fun h => absurd (hnone.mp h).1 (by simp), fun h => by simp at h⟩, fun m hm => ?_⟩
        obtain ⟨hmem, hok, hle, hlea⟩ := hsome m hm
        have hma := hlea a rfl
        refine ⟨?_, hok, fun x hx => ?_, hlea⟩
        · rcases hmem with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
        · rcases List.mem_cons.mp hx with h | h
          · subst h; omega
          · exact hle x h

/-- `pinnedPick_spec` for a generic step function. -/
theorem pinnedPick_spec_aux {deg : Array Nat} {D B : Nat} {deps : Std.HashMap Nat (Array Nat)}
    {placed : Std.HashSet Nat} {remaining : Array Nat}
    (hok : ∀ t ∈ remaining.toList, KeyOK deg D B t) (f : Option Nat → Nat → Option Nat)
    (hf1 : ∀ t, f none t = some t)
    (hf2 : ∀ a t, f (some a) t =
      if (deg[t]! > deg[a]! || (deg[t]! == deg[a]! && t < a)) = true then some t else some a) :
    ((remaining.toList.filter fun t => (deps.getD t #[]).all placed.contains).foldl f none = none ↔
        ∀ t ∈ remaining.toList, pinnedReady deps placed t = false) ∧
      ∀ m, (remaining.toList.filter fun t => (deps.getD t #[]).all placed.contains).foldl f none
          = some m →
        m ∈ remaining.toList ∧ pinnedReady deps placed m = true ∧
          ∀ x ∈ remaining.toList, pinnedReady deps placed x = true →
            pinnedKey deg D B m ≤ pinnedKey deg D B x := by
  have hL : ∀ t ∈ remaining.toList.filter (fun t => (deps.getD t #[]).all placed.contains),
      KeyOK deg D B t := fun t ht => hok t (List.mem_filter.mp ht).1
  obtain ⟨hnone, hsome⟩ := pinnedPick_fold (deg := deg) (D := D) (B := B) f hf1 hf2 _ none hL
    (fun a ha => by cases ha)
  refine ⟨?_, fun m hm => ?_⟩
  · rw [hnone]
    simp only [true_and, List.filter_eq_nil_iff, pinnedReady]
    constructor
    · intro h t ht; simpa using h t ht
    · intro h t ht; simpa using h t ht
  · obtain ⟨hmem, _, hle, _⟩ := hsome m hm
    rcases hmem with hmem | hmem
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
      exact ⟨h1, h2, fun x hx hr => hle x (List.mem_filter.mpr ⟨hx, hr⟩)⟩
    · cases hmem

/-- The pick of the specification is the term of least key among the ready
remaining terms. -/
theorem pinnedPick_spec {deg : Array Nat} {D B : Nat} {deps : Std.HashMap Nat (Array Nat)}
    {placed : Std.HashSet Nat} {remaining : Array Nat}
    (hok : ∀ t ∈ remaining.toList, KeyOK deg D B t) :
    (pinnedPick deg deps placed remaining = none ↔
        ∀ t ∈ remaining.toList, pinnedReady deps placed t = false) ∧
      ∀ m, pinnedPick deg deps placed remaining = some m →
        m ∈ remaining.toList ∧ pinnedReady deps placed m = true ∧
          ∀ x ∈ remaining.toList, pinnedReady deps placed x = true →
            pinnedKey deg D B m ≤ pinnedKey deg D B x := by
  unfold pinnedPick
  rw [← Array.foldl_toList, Array.toList_filter]
  refine pinnedPick_spec_aux hok _ ?_ ?_
  · intro t; rfl
  · intro a t; rfl

/-! ## Users, wake-ups, bounds -/

theorem users_inner (u : Nat) :
    ∀ (ds : List Nat) (us : Std.HashMap Nat (Array Nat)) (x d : Nat),
      x ∈ ((ds.foldl (fun us d => us.alter d fun o => some ((o.getD #[]).push u)) us).getD
          d #[]).toList ↔
        x ∈ (us.getD d #[]).toList ∨ (x = u ∧ d ∈ ds) := by
  intro ds
  induction ds with
  | nil => intro us x d; simp
  | cons d0 ds ih =>
    intro us x d
    simp only [List.foldl_cons]
    rw [ih]
    rw [Std.HashMap.getD_alter]
    by_cases hd : d0 = d
    · subst hd
      have hp : ∀ a : Array Nat, x ∈ (a.push u).toList ↔ x ∈ a.toList ∨ x = u := by
        intro a; simp only [Array.toList_push, List.mem_append, List.mem_singleton]
      simp only [beq_self_eq_true, ite_true, Option.getD_some, hp,
        ← Std.HashMap.getD_eq_getD_getElem?, List.mem_cons_self, and_true]
      constructor
      · rintro ((h | h) | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
    · have h1 : (d0 == d) = false := by simpa using hd
      simp only [h1, Bool.false_eq_true, ite_false, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inr h2⟩
      · rintro (h | ⟨h1, h2 | h2⟩)
        · exact Or.inl h
        · exact absurd h2.symm hd
        · exact Or.inr ⟨h1, h2⟩

theorem users_outer (deps : Std.HashMap Nat (Array Nat)) :
    ∀ (l : List Nat) (us : Std.HashMap Nat (Array Nat)) (x d : Nat),
      x ∈ ((l.foldl (fun us u => (deps.getD u #[]).foldl
          (fun us d => us.alter d fun o => some ((o.getD #[]).push u)) us) us).getD d #[]).toList ↔
        x ∈ (us.getD d #[]).toList ∨ (x ∈ l ∧ d ∈ (deps.getD x #[]).toList) := by
  intro l
  induction l with
  | nil => intro us x d; simp
  | cons u l ih =>
    intro us x d
    simp only [List.foldl_cons]
    rw [ih, ← Array.foldl_toList, users_inner]
    constructor
    · rintro ((h | ⟨rfl, h⟩) | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨List.mem_cons_self, h⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp h1 with rfl | h1
        · exact Or.inl (Or.inr ⟨rfl, h2⟩)
        · exact Or.inr ⟨h1, h2⟩

theorem pinnedUsers_mem (deps : Std.HashMap Nat (Array Nat)) (stored : Array Nat) (x d : Nat) :
    x ∈ ((pinnedUsers deps stored).getD d #[]).toList ↔
      x ∈ stored.toList ∧ d ∈ (deps.getD x #[]).toList := by
  unfold pinnedUsers
  rw [← Array.foldl_toList, users_outer]
  simp

theorem wake_mem (deg : Array Nat) (deps : Std.HashMap Nat (Array Nat)) (D B : Nat)
    (placed : Std.HashSet Nat) :
    ∀ (us : List Nat) (ready : Std.TreeSet Nat) (key : Nat),
      key ∈ us.foldl (fun r u =>
          if (!placed.contains u && pinnedReady deps placed u) = true then
            r.insert (pinnedKey deg D B u)
          else r) ready ↔
        key ∈ ready ∨ ∃ u ∈ us, placed.contains u = false ∧ pinnedReady deps placed u = true ∧
          key = pinnedKey deg D B u := by
  intro us
  induction us with
  | nil => intro ready key; simp
  | cons u us ih =>
    intro ready key
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      rw [Std.TreeSet.mem_insert, Nat.compare_eq_eq]
      constructor
      · rintro ((h | h) | ⟨v, hv, h⟩)
        · exact Or.inr ⟨u, List.mem_cons_self, hc.1, hc.2, h.symm⟩
        · exact Or.inl h
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, h⟩
      · rintro (h | ⟨v, hv, h⟩)
        · exact Or.inl (Or.inr h)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inl (Or.inl h.2.2.symm)
          · exact Or.inr ⟨v, hv, h⟩
    · rename_i hc
      constructor
      · rintro (h | ⟨v, hv, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, h⟩
      · rintro (h | ⟨v, hv, h⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact absurd (by simp [h.1, h.2.1]) hc
          · exact Or.inr ⟨v, hv, h⟩

theorem pinnedWake_mem (deg : Array Nat) (deps : Std.HashMap Nat (Array Nat)) (D B : Nat)
    (placed : Std.HashSet Nat) (us : Array Nat) (ready : Std.TreeSet Nat) (key : Nat) :
    key ∈ pinnedWake deg deps D B placed us ready ↔
      key ∈ ready ∨ ∃ u ∈ us.toList, placed.contains u = false ∧
        pinnedReady deps placed u = true ∧ key = pinnedKey deg D B u := by
  unfold pinnedWake
  rw [← Array.foldl_toList]
  exact wake_mem deg deps D B placed us.toList ready key

theorem foldl_max_ge (f : Nat → Nat) :
    ∀ (l : List Nat) (init : Nat),
      init ≤ l.foldl (fun m t => max m (f t)) init ∧
        ∀ t ∈ l, f t ≤ l.foldl (fun m t => max m (f t)) init
  | [], init => ⟨Nat.le_refl _, fun t ht => by simp at ht⟩
  | a :: l, init => by
    obtain ⟨h1, h2⟩ := foldl_max_ge f l (max init (f a))
    simp only [List.foldl_cons]
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 t ht

theorem incList_lt : ∀ (a : Nat) (l : List Nat), incList (a :: l) = true → ∀ x ∈ l, a < x
  | a, [], _, x, hx => by simp at hx
  | a, b :: l, h, x, hx => by
    simp only [incList, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (incList_lt b l h.2 x hx)

theorem incList_nodup : ∀ (l : List Nat), incList l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | a :: b :: l, h => by
    have hlt := incList_lt a (b :: l) h
    have h2 : incList (b :: l) = true := by
      simp only [incList, Bool.and_eq_true] at h
      exact h.2
    exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (hlt a hm), incList_nodup (b :: l) h2⟩

theorem toList_erase' (xs : Array Nat) (a : Nat) : (xs.erase a).toList = xs.toList.erase a := by
  rcases xs with ⟨xs⟩
  simp

/-! ## The simulation -/

/-- The fast state represents the specification's: the remaining terms are the
unplaced stored terms (in order), and the ready set holds the keys of the
ready remaining terms. -/
def SimInv (deg : Array Nat) (deps : Std.HashMap Nat (Array Nat)) (D B : Nat)
    (stored remaining : Array Nat) (placed : Std.HashSet Nat) (ready : Std.TreeSet Nat) : Prop :=
  remaining.toList = stored.toList.filter (fun t => !placed.contains t) ∧
    ∀ key, key ∈ ready ↔ ∃ t ∈ remaining.toList, pinnedReady deps placed t = true ∧
      key = pinnedKey deg D B t

theorem pinnedReady_insert {deps : Std.HashMap Nat (Array Nat)} {placed : Std.HashSet Nat}
    {t m : Nat} (h : pinnedReady deps placed t = true) :
    pinnedReady deps (placed.insert m) t = true := by
  unfold pinnedReady at *
  rw [Array.all_eq_true] at *
  intro i hi
  rw [Std.HashSet.contains_insert, h i hi, Bool.or_true]

theorem pinnedPlace_eq_fast (deg : Array Nat) (deps : Std.HashMap Nat (Array Nat)) (D B : Nat)
    (stored : Array Nat) (hnd : stored.toList.Nodup)
    (hok : ∀ t ∈ stored.toList, KeyOK deg D B t) :
    ∀ (fuel : Nat) (order remaining : Array Nat) (placed : Std.HashSet Nat)
      (ready : Std.TreeSet Nat),
      SimInv deg deps D B stored remaining placed ready →
      pinnedPlace deg deps fuel order remaining placed =
        pinnedPlaceFast deg deps (pinnedUsers deps stored) D B stored fuel order placed ready := by
  intro fuel
  induction fuel with
  | zero =>
    intro order remaining placed ready ⟨hrem, _⟩
    simp only [pinnedPlace, pinnedPlaceFast]
    congr 1
    apply Array.toList_inj.mp
    rw [hrem, Array.toList_filter]
  | succ fuel ih =>
    intro order remaining placed ready ⟨hrem, hready⟩
    have hokr : ∀ t ∈ remaining.toList, KeyOK deg D B t := by
      intro t ht
      rw [hrem] at ht
      exact hok t (List.mem_filter.mp ht).1
    obtain ⟨hpnone, hpsome⟩ := pinnedPick_spec (deps := deps) (placed := placed) hokr
    simp only [pinnedPlace, pinnedPlaceFast]
    cases hpick : pinnedPick deg deps placed remaining with
    | none =>
      have hmin : ready.min? = none := by
        rw [Std.TreeSet.min?_eq_none_iff, Std.TreeSet.isEmpty_iff_forall_not_mem]
        intro key hkey
        obtain ⟨t, ht, hr, _⟩ := (hready key).mp hkey
        rw [(hpnone.mp hpick) t ht] at hr
        cases hr
      rw [hmin]
      simp only
      congr 1
      apply Array.toList_inj.mp
      rw [hrem, Array.toList_filter]
    | some m =>
      obtain ⟨hmrem, hmready, hmle⟩ := hpsome m hpick
      have hmok := hokr m hmrem
      have hmin : ready.min? = some (pinnedKey deg D B m) := by
        rw [Std.TreeSet.min?_eq_some_iff_mem_and_forall]
        refine ⟨(hready _).mpr ⟨m, hmrem, hmready, rfl⟩, fun k hk => ?_⟩
        obtain ⟨t, ht, hr, rfl⟩ := (hready k).mp hk
        rw [Nat.isLE_compare]
        exact hmle t ht hr
      rw [hmin]
      simp only [pinnedKey_mod hmok]
      apply ih
      -- the invariant after placing `m`
      have hndr : remaining.toList.Nodup := by
        rw [hrem]; exact hnd.sublist List.filter_sublist
      refine ⟨?_, fun key => ?_⟩
      · rw [toList_erase', hndr.erase_eq_filter, hrem, List.filter_filter]
        apply List.filter_congr
        intro t _
        rw [Std.HashSet.contains_insert]
        by_cases htm : t = m
        · subst htm; simp
        · have h1 : (m == t) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => htm h.symm
          have h2 : (t != m) = true := by simpa using htm
          simp [h1, h2]
      · rw [pinnedWake_mem, Std.TreeSet.mem_erase, ne_eq, Nat.compare_eq_eq, hready, toList_erase']
        simp only [hndr.mem_erase_iff]
        constructor
        · rintro (⟨hne, t, ht, hr, rfl⟩ | ⟨u, hu, hpl, hur, rfl⟩)
          · have htm : t ≠ m := fun h => hne (by rw [h])
            exact ⟨t, ⟨htm, ht⟩, pinnedReady_insert hr, rfl⟩
          · obtain ⟨hus, _⟩ := (pinnedUsers_mem deps stored u m).mp hu
            rw [Std.HashSet.contains_insert] at hpl
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hpl
            refine ⟨u, ⟨fun h => hpl.1 h.symm, ?_⟩, hur, rfl⟩
            rw [hrem]
            exact List.mem_filter.mpr ⟨hus, by simp [hpl.2]⟩
        · rintro ⟨t, ⟨htm, ht⟩, hr, rfl⟩
          by_cases hr0 : pinnedReady deps placed t = true
          · refine Or.inl ⟨fun h => htm (pinnedKey_inj (hokr t ht) hmok h.symm), t, ht, hr0, rfl⟩
          · refine Or.inr ⟨t, ?_, ?_, hr, rfl⟩
            · -- `t` waited for `m`
              rw [pinnedUsers_mem]
              have htst : t ∈ stored.toList := by
                rw [hrem] at ht; exact (List.mem_filter.mp ht).1
              refine ⟨htst, ?_⟩
              unfold pinnedReady at hr hr0
              rw [Array.all_eq_true] at hr
              have hr0f : (deps.getD t #[]).all placed.contains = false := by simpa using hr0
              rw [Array.all_eq_false] at hr0f
              obtain ⟨i, hi, hni⟩ := hr0f
              have := hr i hi
              rw [Std.HashSet.contains_insert] at this
              simp only [Bool.or_eq_true, beq_iff_eq] at this
              rcases this with h | h
              · rw [h]; exact Array.getElem_mem_toList hi
              · exact absurd h hni
            · rw [Std.HashSet.contains_insert]
              have hnp : placed.contains t = false := by
                rw [hrem] at ht
                simpa using (List.mem_filter.mp ht).2
              have h1 : (m == t) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => htm h.symm
              rw [h1, hnp, Bool.or_false]

/-! ## O((k + Σ|deps|) log k) counter-based placement proof -/

private theorem getElem!_setBang_pinned {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α) :
    (a.set! i v)[j]! = if j = i then (if i < a.size then v else a[j]!) else a[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hji : j = i
  · subst hji
    by_cases hi : j < a.size
    · rw [getElem!_pos _ j (by simp [hi])]
      simp [hi]
    · have hnoop : a.setIfInBounds j v = a := by
        apply Array.ext
        · simp
        · intro k hk1 hk2
          have hne : j ≠ k := by omega
          simp [hk2, hne]
      rw [hnoop]; simp [hi]
  · simp only [hji, ↓reduceIte]
    by_cases hj : j < a.size
    · rw [getElem!_pos _ j (by simp [hj]), getElem!_pos a j hj]
      simp [hj, Ne.symm hji]
    · rw [getElem!_neg _ j (by simp [hj]), getElem!_neg a j hj]

private theorem count_filter_eq (l : List Nat) (x : Nat) :
    l.count x = (l.filter (· == x)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.count_cons, List.filter_cons]
    by_cases h : a = x
    · subst h; simp [ih]
    · have h1 : (a == x) = false := beq_false_of_ne h
      simp [h1, ih]

private theorem users_push_inner (B u : Nat) :
    ∀ (ds : List Nat) (us : Array (Array Nat)),
      us.size = B →
      let us' := ds.foldl (fun us d => if d < B then us.modify d (·.push u) else us) us
      us'.size = B ∧
        ∀ d, d < B → ∀ x,
          us'[d]!.toList.count x = us[d]!.toList.count x + if x = u then ds.count d else 0
  | [], us, hsz => ⟨hsz, fun d _ x => by simp⟩
  | d0 :: ds, us, hsz => by
    simp only [List.foldl_cons]
    have hsz1 : (if d0 < B then us.modify d0 (·.push u) else us).size = B := by
      split <;> simp [hsz]
    obtain ⟨hsz', hcnt'⟩ := users_push_inner B u ds _ hsz1
    refine ⟨hsz', fun d hd x => ?_⟩
    rw [hcnt' d hd x]
    by_cases hdd : d0 = d
    · subst d0
      have hget : (if d < B then us.modify d (·.push u) else us)[d]! = us[d]!.push u := by
        simp only [hd, ↓reduceIte]
        rw [getElem!_pos _ d (by simp [hsz, hd]), getElem!_pos us d (by omega), Array.getElem_modify]
        simp
      rw [hget, Array.toList_push, List.count_append, List.count_singleton, List.count_cons_self]
      by_cases hxu : x = u
      · subst hxu; simp; omega
      · have hne : (u == x) = false := beq_false_of_ne (Ne.symm hxu)
        simp [hxu, hne]
    · have hget : (if d0 < B then us.modify d0 (·.push u) else us)[d]! = us[d]! := by
        split
        · rw [getElem!_pos _ d (by simp [hsz, hd]), getElem!_pos us d (by omega), Array.getElem_modify]
          simp [hdd]
        · rfl
      rw [hget, List.count_cons_of_ne hdd]

private theorem pinnedInitCount_spec (deps : Std.HashMap Nat (Array Nat)) (B : Nat) :
    ∀ (l : List Nat) (us : Array (Array Nat)) (pend : Array Nat),
      l.Nodup → (∀ u ∈ l, u < B) → us.size = B → pend.size = B →
      (∀ d, d < B → ∀ x, x ∈ us[d]!.toList → x ∉ l) →
      let res := l.foldl (fun (st : Array (Array Nat) × Array Nat) u =>
        match st with
        | (us, pend) =>
          let ds := deps.getD u #[]
          let pend := pend.set! u ds.size
          let us := ds.foldl (fun us d => if d < B then us.modify d (·.push u) else us) us
          (us, pend)) (us, pend)
      res.1.size = B ∧ res.2.size = B ∧
        (∀ u ∈ l, res.2[u]! = (deps.getD u #[]).size) ∧
        (∀ u, u ∉ l → res.2[u]! = pend[u]!) ∧
        (∀ d, d < B → ∀ x, res.1[d]!.toList.count x =
          us[d]!.toList.count x + if x ∈ l then (deps.getD x #[]).toList.count d else 0)
  | [], us, pend, _, _, hus, hps, _ =>
    ⟨hus, hps, fun _ hu => by simp at hu, fun _ _ => rfl, fun _ _ _ => by simp⟩
  | u0 :: l, us, pend, hnd, hlt, hus, hps, hdisj => by
    simp only [List.foldl_cons]
    have ⟨hu0_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hu0_lt : u0 < B := hlt u0 List.mem_cons_self
    have hlt' : ∀ u ∈ l, u < B := fun u hu => hlt u (List.mem_cons_of_mem _ hu)
    let ds0 := deps.getD u0 #[]
    have hinner := users_push_inner B u0 ds0.toList us hus
    rw [Array.foldl_toList] at hinner
    have hus1 : (ds0.foldl (fun us d => if d < B then us.modify d (·.push u0) else us) us).size = B := hinner.1
    have hps1 : (pend.set! u0 ds0.size).size = B := by simp [hps]
    have hdisj' : ∀ d, d < B → ∀ x,
        x ∈ (ds0.foldl (fun us d => if d < B then us.modify d (·.push u0) else us) us)[d]!.toList → x ∉ l := by
      intro d hd x hx hxl
      have hc := hinner.2 d hd x
      have hpos : 0 < (ds0.foldl (fun us d => if d < B then us.modify d (·.push u0) else us) us)[d]!.toList.count x :=
        List.count_pos_iff.mpr hx
      by_cases hxu : x = u0
      · subst hxu; exact hu0_not hxl
      · simp only [hxu, ↓reduceIte, Nat.add_zero] at hc
        rw [hc] at hpos
        exact hdisj d hd x (List.count_pos_iff.mp hpos) (List.mem_cons_of_mem _ hxl)
    obtain ⟨h1, h2, h3, h4, h5⟩ := pinnedInitCount_spec deps B l _ _ hnd' hlt' hus1 hps1 hdisj'
    refine ⟨h1, h2, fun u hu => ?_, fun u hu => ?_, fun d hd x => ?_⟩
    · rcases List.mem_cons.mp hu with hEq | hu
      · subst u
        rw [h4 u0 hu0_not, getElem!_setBang_pinned]; simp [hps, hu0_lt, ds0]
      · exact h3 u hu
    · have hne : u ≠ u0 := fun h => hu (h ▸ List.mem_cons_self)
      have hnl : u ∉ l := fun h => hu (List.mem_cons_of_mem _ h)
      rw [h4 u hnl, getElem!_setBang_pinned]; simp [hne]
    · rw [h5 d hd x, hinner.2 d hd x]
      by_cases hxu : x = u0
      · subst x
        simp only [List.mem_cons_self, hu0_not, ↓reduceIte, Nat.add_zero]
        rfl
      · simp only [hxu, List.mem_cons, false_or, ↓reduceIte, Nat.add_zero]

private theorem pinnedWakeCount_spec (deg : Array Nat) (D B : Nat) (placed : Array Bool)
    (stored : Array Nat) (hB : ∀ u ∈ stored.toList, u < B) :
    ∀ (us : List Nat) (pend : Array Nat) (ready : Std.TreeSet Nat),
      pend.size = B →
      (∀ u ∈ us, u ∈ stored.toList) →
      (∀ u ∈ stored.toList, us.count u ≤ pend[u]!) →
      let res := us.foldl (fun (st : Array Nat × Std.TreeSet Nat) u =>
        match st with
        | (pend, ready) =>
          let p := pend[u]! - 1
          let pend := pend.set! u p
          let ready := if p == 0 && !placed[u]! then ready.insert (pinnedKey deg D B u) else ready
          (pend, ready)) (pend, ready)
      res.1.size = B ∧
        (∀ u ∈ stored.toList, res.1[u]! = pend[u]! - us.count u) ∧
        (∀ key, key ∈ res.2 ↔
          key ∈ ready ∨ ∃ u ∈ us, placed[u]! = false ∧ pend[u]! - us.count u = 0 ∧
            key = pinnedKey deg D B u)
  | [], pend, ready, hps, _, _ => ⟨hps, fun _ _ => by simp, fun _ => by simp⟩
  | u0 :: us, pend, ready, hps, hmem, hle => by
    simp only [List.foldl_cons]
    have hu0_mem : u0 ∈ stored.toList := hmem u0 List.mem_cons_self
    have hu0_lt : u0 < B := hB u0 hu0_mem
    have hps1 : (pend.set! u0 (pend[u0]! - 1)).size = B := by simp [hps]
    have hle1 : ∀ u ∈ stored.toList, us.count u ≤ (pend.set! u0 (pend[u0]! - 1))[u]! := by
      intro u hu
      have h := hle u hu
      rw [getElem!_setBang_pinned]
      by_cases hEq : u = u0
      · subst hEq
        rw [List.count_cons_self] at h
        simp only [↓reduceIte, hps, hu0_lt]; omega
      · rw [List.count_cons_of_ne (Ne.symm hEq)] at h
        simp only [hEq, ↓reduceIte]; exact h
    obtain ⟨h1, h2, h3⟩ := pinnedWakeCount_spec deg D B placed stored hB us
      (pend.set! u0 (pend[u0]! - 1))
      (if (pend[u0]! - 1 == 0 && !placed[u0]!) = true then ready.insert (pinnedKey deg D B u0) else ready)
      hps1 (fun u hu => hmem u (List.mem_cons_of_mem _ hu)) hle1
    refine ⟨h1, fun u hu => ?_, fun key => ?_⟩
    · rw [h2 u hu, getElem!_setBang_pinned]
      by_cases hEq : u = u0
      · subst hEq
        simp only [↓reduceIte, hps, hu0_lt, List.count_cons_self]; omega
      · simp only [hEq, ↓reduceIte, List.count_cons_of_ne (Ne.symm hEq)]
    · rw [h3 key]
      have hle0 : us.count u0 + 1 ≤ pend[u0]! := by
        have := hle u0 hu0_mem; rwa [List.count_cons_self] at this
      have hcnt_u : ∀ u ∈ us,
          (pend.set! u0 (pend[u0]! - 1))[u]! - us.count u = pend[u]! - (u0 :: us).count u := by
        intro u _
        rw [getElem!_setBang_pinned]
        by_cases hEq : u = u0
        · subst hEq; simp only [↓reduceIte, hps, hu0_lt, List.count_cons_self]; omega
        · simp only [hEq, ↓reduceIte, List.count_cons_of_ne (Ne.symm hEq)]
      constructor
      · intro h
        rcases h with h | ⟨u, hu, hpl, hp0, rfl⟩
        · by_cases hc : (pend[u0]! - 1 == 0 && !placed[u0]!) = true
          · simp only [hc, ↓reduceIte, Std.TreeSet.mem_insert, Nat.compare_eq_eq] at h
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
            rcases h with rfl | h
            · refine Or.inr ⟨u0, List.mem_cons_self, hc.2, ?_, rfl⟩
              rw [List.count_cons_self]; omega
            · exact Or.inl h
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            exact Or.inl h
        · rw [hcnt_u u hu] at hp0
          exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hpl, hp0, rfl⟩
      · intro h
        rcases h with h | ⟨u, hu, hpl, hp0, rfl⟩
        · left
          split
          · rw [Std.TreeSet.mem_insert]; exact Or.inr h
          · exact h
        · rcases List.mem_cons.mp hu with hEq | hu
          · subst u
            rw [List.count_cons_self] at hp0
            by_cases hus0 : u0 ∈ us
            · refine Or.inr ⟨u0, hus0, hpl, ?_, rfl⟩
              rw [hcnt_u u0 hus0, List.count_cons_self]; exact hp0
            · have hc0 : us.count u0 = 0 := List.count_eq_zero.mpr hus0
              have hp1 : pend[u0]! - 1 = 0 := by omega
              left
              have hc : (pend[u0]! - 1 == 0 && !placed[u0]!) = true := by simp [hp1, hpl]
              simp only [hc, ↓reduceIte, Std.TreeSet.mem_insert, Nat.compare_eq_eq]
              exact Or.inl trivial
          · refine Or.inr ⟨u, hu, hpl, ?_, rfl⟩
            rw [hcnt_u u hu]; exact hp0

private def CountInv (deg : Array Nat) (deps : Std.HashMap Nat (Array Nat))
    (users : Array (Array Nat)) (D B : Nat) (stored remaining : Array Nat)
    (placedSet : Std.HashSet Nat) (placed : Array Bool) (pend : Array Nat) (ready : Std.TreeSet Nat) : Prop :=
  SimInv deg deps D B stored remaining placedSet ready ∧
    placed.size = B ∧ pend.size = B ∧ users.size = B ∧
    (∀ t, placedSet.contains t = true → t ∈ stored.toList) ∧
    (∀ t, t < B → placed[t]! = placedSet.contains t) ∧
    (∀ u ∈ stored.toList,
      pend[u]! = ((deps.getD u #[]).toList.filter (fun d => !placedSet.contains d)).length) ∧
    (∀ d, d < B → ∀ x, users[d]!.toList.count x =
      if x ∈ stored.toList then (deps.getD x #[]).toList.count d else 0)

private theorem filter_insert_length (l : List Nat) (placedSet : Std.HashSet Nat) (m : Nat)
    (hnm : placedSet.contains m = false) :
    (l.filter (fun d => !(placedSet.insert m).contains d)).length =
      (l.filter (fun d => !placedSet.contains d)).length - l.count m ∧
    l.count m ≤ (l.filter (fun d => !placedSet.contains d)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [Std.HashSet.contains_insert] at ih1 ih2
    simp only [List.filter_cons, List.count_cons, Std.HashSet.contains_insert]
    by_cases ham : a = m
    · subst ham
      simp only [beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, hnm,
        Bool.not_false, ↓reduceIte, List.length_cons]
      omega
    · have h1 : (m == a) = false := beq_false_of_ne (Ne.symm ham)
      have h2 : (a == m) = false := beq_false_of_ne ham
      simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases placedSet.contains a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] <;> omega

private theorem pinnedReady_iff_filter_zero (deps : Std.HashMap Nat (Array Nat))
    (placedSet : Std.HashSet Nat) (u : Nat) :
    pinnedReady deps placedSet u = true ↔
      ((deps.getD u #[]).toList.filter (fun d => !placedSet.contains d)).length = 0 := by
  unfold pinnedReady
  rw [← Array.all_toList, List.all_eq_true, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h d hd; simpa using h d hd
  · intro h d hd; simpa using h d hd

private theorem pinnedPlace_eq_count (deg : Array Nat) (deps : Std.HashMap Nat (Array Nat))
    (users : Array (Array Nat)) (D B : Nat) (stored : Array Nat)
    (hnd : stored.toList.Nodup) (hok : ∀ t ∈ stored.toList, KeyOK deg D B t) :
    ∀ (fuel : Nat) (order remaining : Array Nat) (placedSet : Std.HashSet Nat)
      (placed : Array Bool) (pend : Array Nat) (ready : Std.TreeSet Nat),
      CountInv deg deps users D B stored remaining placedSet placed pend ready →
      pinnedPlace deg deps fuel order remaining placedSet =
        pinnedPlaceCount deg users D B stored fuel order placed pend ready := by
  intro fuel
  induction fuel with
  | zero =>
    intro order remaining placedSet placed pend ready ⟨⟨hrem, _⟩, _, _, _, _, hpl, _, _⟩
    simp only [pinnedPlace, pinnedPlaceCount]
    congr 1
    apply Array.toList_inj.mp
    rw [hrem, Array.toList_filter]
    apply List.filter_congr
    intro t ht
    rw [hpl t (hok t ht).1]
  | succ fuel ih =>
    intro order remaining placedSet placed pend ready inv
    obtain ⟨⟨hrem, hready⟩, hpsz, hpendsz, husz, hsub, hpl, hpend, husers⟩ := inv
    have hokr : ∀ t ∈ remaining.toList, KeyOK deg D B t := by
      intro t ht; rw [hrem] at ht; exact hok t (List.mem_filter.mp ht).1
    obtain ⟨hpnone, hpsome⟩ := pinnedPick_spec (deps := deps) (placed := placedSet) hokr
    simp only [pinnedPlace, pinnedPlaceCount]
    cases hpick : pinnedPick deg deps placedSet remaining with
    | none =>
      have hmin : ready.min? = none := by
        rw [Std.TreeSet.min?_eq_none_iff, Std.TreeSet.isEmpty_iff_forall_not_mem]
        intro key hkey
        obtain ⟨t, ht, hr, _⟩ := (hready key).mp hkey
        rw [(hpnone.mp hpick) t ht] at hr; cases hr
      rw [hmin]
      simp only
      congr 1
      apply Array.toList_inj.mp
      rw [hrem, Array.toList_filter]
      apply List.filter_congr
      intro t ht
      rw [hpl t (hok t ht).1]
    | some m =>
      obtain ⟨hmrem, hmready, hmle⟩ := hpsome m hpick
      have hmok := hokr m hmrem
      have hmin : ready.min? = some (pinnedKey deg D B m) := by
        rw [Std.TreeSet.min?_eq_some_iff_mem_and_forall]
        refine ⟨(hready _).mpr ⟨m, hmrem, hmready, rfl⟩, fun k hk => ?_⟩
        obtain ⟨t, ht, hr, rfl⟩ := (hready k).mp hk
        rw [Nat.isLE_compare]; exact hmle t ht hr
      rw [hmin]
      simp only [pinnedKey_mod hmok]
      have hmnpl : placedSet.contains m = false := by
        rw [hrem] at hmrem; simpa using (List.mem_filter.mp hmrem).2
      have hmst : m ∈ stored.toList := by
        rw [hrem] at hmrem; exact (List.mem_filter.mp hmrem).1
      have hpl' : ∀ t, t < B → (placed.set! m true)[t]! = (placedSet.insert m).contains t := by
        intro t ht
        rw [getElem!_setBang_pinned, Std.HashSet.contains_insert]
        by_cases htm : t = m
        · subst htm; simp [hpsz, hmok.1]
        · have h1 : (m == t) = false := beq_false_of_ne (Ne.symm htm)
          simp [htm, h1, hpl t ht]
      have hus_mem : ∀ u ∈ users[m]!.toList, u ∈ stored.toList := by
        intro u hu
        have hpos : 0 < users[m]!.toList.count u := List.count_pos_iff.mpr hu
        rw [husers m hmok.1 u] at hpos
        by_cases h : u ∈ stored.toList
        · exact h
        · simp [h] at hpos
      have hus_le : ∀ u ∈ stored.toList, users[m]!.toList.count u ≤ pend[u]! := by
        intro u hu
        rw [husers m hmok.1 u, hpend u hu]
        simp only [hu, ↓reduceIte]
        exact (filter_insert_length _ placedSet m hmnpl).2
      have hwake := pinnedWakeCount_spec deg D B (placed.set! m true) stored
        (fun u hu => (hok u hu).1) users[m]!.toList pend (ready.erase (pinnedKey deg D B m))
        hpendsz hus_mem hus_le
      unfold pinnedWakeCount
      rw [← Array.foldl_toList]
      cases hw : users[m]!.toList.foldl (fun (st : Array Nat × Std.TreeSet Nat) u =>
          match st with
          | (pend, ready) =>
            let p := pend[u]! - 1
            let pend := pend.set! u p
            let ready := if p == 0 && !(placed.set! m true)[u]! then ready.insert (pinnedKey deg D B u) else ready
            (pend, ready)) (pend, ready.erase (pinnedKey deg D B m)) with
      | mk pend' ready' =>
        rw [hw] at hwake
        obtain ⟨hpendsz', hpend', hready'⟩ := hwake
        dsimp only at hpendsz' hpend' hready' ⊢
        apply ih
        have hndr : remaining.toList.Nodup := by
          rw [hrem]; exact hnd.sublist List.filter_sublist
        refine ⟨⟨?_, fun key => ?_⟩, by simp [hpsz], hpendsz', husz, ?_, hpl', ?_, husers⟩
        · rw [toList_erase', hndr.erase_eq_filter, hrem, List.filter_filter]
          apply List.filter_congr
          intro t _
          rw [Std.HashSet.contains_insert]
          by_cases htm : t = m
          · subst htm; simp
          · have h1 : (m == t) = false := beq_false_of_ne (Ne.symm htm)
            have h2 : (t != m) = true := by simpa using htm
            simp [h1, h2]
        · rw [hready' key, Std.TreeSet.mem_erase, ne_eq, Nat.compare_eq_eq, hready, toList_erase']
          simp only [hndr.mem_erase_iff]
          constructor
          · rintro (⟨hne, t, ht, hr, rfl⟩ | ⟨u, hu, hplu, hp0, rfl⟩)
            · have htm : t ≠ m := fun h => hne (by rw [h])
              exact ⟨t, ⟨htm, ht⟩, pinnedReady_insert hr, rfl⟩
            · have hust := hus_mem u hu
              rw [hpl' u (hok u hust).1] at hplu
              rw [hpend u hust, husers m hmok.1 u, ite_eq_left hust,
                ← (filter_insert_length _ placedSet m hmnpl).1] at hp0
              have hur : pinnedReady deps (placedSet.insert m) u = true :=
                (pinnedReady_iff_filter_zero deps (placedSet.insert m) u).mpr hp0
              rw [Std.HashSet.contains_insert] at hplu
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hplu
              refine ⟨u, ⟨fun h => hplu.1 h.symm, ?_⟩, hur, rfl⟩
              rw [hrem]; exact List.mem_filter.mpr ⟨hust, by simp [hplu.2]⟩
          · rintro ⟨t, ⟨htm, ht⟩, hr, rfl⟩
            by_cases hr0 : pinnedReady deps placedSet t = true
            · refine Or.inl ⟨fun h => htm (pinnedKey_inj (hokr t ht) hmok h.symm), t, ht, hr0, rfl⟩
            · have htst : t ∈ stored.toList := by rw [hrem] at ht; exact (List.mem_filter.mp ht).1
              have hfilter0 := (pinnedReady_iff_filter_zero deps (placedSet.insert m) t).mp hr
              have hfilterPos : 0 < ((deps.getD t #[]).toList.filter (fun d => !placedSet.contains d)).length := by
                have hne : ((deps.getD t #[]).toList.filter (fun d => !placedSet.contains d)).length ≠ 0 :=
                  fun h => hr0 ((pinnedReady_iff_filter_zero deps placedSet t).mpr h)
                omega
              have hcnt_pos : 0 < (deps.getD t #[]).toList.count m := by
                have := (filter_insert_length (deps.getD t #[]).toList placedSet m hmnpl).1
                omega
              have htm_us : t ∈ users[m]!.toList := by
                apply List.count_pos_iff.mp
                rw [husers m hmok.1 t, ite_eq_left htst]; exact hcnt_pos
              refine Or.inr ⟨t, htm_us, ?_, ?_, rfl⟩
              · rw [hpl' t (hok t htst).1, Std.HashSet.contains_insert]
                have hnp : placedSet.contains t = false := by
                  rw [hrem] at ht; simpa using (List.mem_filter.mp ht).2
                have h1 : (m == t) = false := beq_false_of_ne (Ne.symm htm)
                simp [h1, hnp]
              · rw [hpend t htst, husers m hmok.1 t, ite_eq_left htst,
                  ← (filter_insert_length _ placedSet m hmnpl).1]
                exact hfilter0
        · intro t ht
          rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht with rfl | ht
          · exact hmst
          · exact hsub t ht
        · intro u hu
          rw [hpend' u hu, hpend u hu, husers m hmok.1 u, ite_eq_left hu]
          exact (filter_insert_length _ placedSet m hmnpl).1.symm

theorem pinnedOrder_eq_fast_apply (dag : Dag) (deg : Array Nat) (stored : Array Nat) :
    pinnedOrder dag deg stored = pinnedOrderFast dag deg stored := by
  unfold pinnedOrderFast
  split
  · rename_i hinc
    unfold pinnedOrder
    have hnd := incList_nodup _ hinc
    let deps := pinnedDeps dag stored
    let D := stored.foldl (fun m t => max m deg[t]!) 0
    let B := stored.foldl (fun m t => max m (t + 1)) 0
    have hok : ∀ t ∈ stored.toList, KeyOK deg D B t := by
      intro t ht
      dsimp only [D, B]
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      exact ⟨(foldl_max_ge (· + 1) _ 0).2 t ht, (foldl_max_ge (fun t => deg[t]!) _ 0).2 t ht⟩
    split
    · apply pinnedPlace_eq_fast deg deps D B stored hnd hok
      refine ⟨(List.filter_eq_self.mpr fun _ _ => by simp).symm, fun key => ?_⟩
      rw [pinnedWake_mem]
      simp only [Std.TreeSet.not_mem_emptyc, false_or, Std.HashSet.contains_empty, true_and]
      rfl
    · have hinit := pinnedInitCount_spec deps B stored.toList (Array.replicate B #[])
        (Array.replicate B 0) hnd (fun u hu => (hok u hu).1) (by simp) (by simp)
        (fun d hd x hx => by
          rw [getElem!_pos _ d (by simpa using hd), Array.getElem_replicate] at hx
          simp at hx)
      have hpin_eq : pinnedInitCount deps B stored =
          stored.toList.foldl (fun (st : Array (Array Nat) × Array Nat) u =>
            match st with
            | (us, pend) =>
              let ds := deps.getD u #[]
              let pend := pend.set! u ds.size
              let us := ds.foldl (fun us d => if d < B then us.modify d (·.push u) else us) us
              (us, pend)) (Array.replicate B #[], Array.replicate B 0) := by
        unfold pinnedInitCount; rw [← Array.foldl_toList]
      dsimp only
      change pinnedPlace deg deps stored.size #[] stored {} =
        let (users, pend) := pinnedInitCount deps B stored
        let ready := pinnedReadyInit deg D B pend stored
        pinnedPlaceCount deg users D B stored stored.size #[] (Array.replicate B false) pend ready
      rw [hpin_eq]
      cases hi : stored.toList.foldl (fun (st : Array (Array Nat) × Array Nat) u =>
          match st with
          | (us, pend) =>
            let ds := deps.getD u #[]
            let pend := pend.set! u ds.size
            let us := ds.foldl (fun us d => if d < B then us.modify d (·.push u) else us) us
            (us, pend)) (Array.replicate B #[], Array.replicate B 0) with
      | mk users pend =>
        rw [hi] at hinit
        obtain ⟨husz, hpendsz, hpend_mem, _, husers_cnt⟩ := hinit
        dsimp only at husz hpendsz hpend_mem husers_cnt ⊢
        apply pinnedPlace_eq_count deg deps users D B stored hnd hok
        have hreadyInit : ∀ (l : List Nat) (r : Std.TreeSet Nat) (key : Nat),
            (∀ u ∈ l, u ∈ stored.toList) →
            (key ∈ l.foldl (fun r u => if pend[u]! == 0 then r.insert (pinnedKey deg D B u) else r) r ↔
              key ∈ r ∨ ∃ u ∈ l, pinnedReady deps {} u = true ∧ key = pinnedKey deg D B u) := by
          intro l
          induction l with
          | nil => intro r key _; simp
          | cons u l ihl =>
            intro r key hl
            simp only [List.foldl_cons]
            rw [ihl _ key (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
            have hpu : (pend[u]! == 0) = pinnedReady deps {} u := by
              rw [hpend_mem u (hl u List.mem_cons_self)]
              apply Bool.eq_iff_iff.mpr
              rw [beq_iff_eq, pinnedReady_iff_filter_zero]
              simp only [Std.HashSet.contains_empty, Bool.not_false, List.filter_eq_self.mpr (fun _ _ => rfl), Array.length_toList]
            rw [hpu]
            by_cases hr : pinnedReady deps {} u = true
            · simp only [hr, ↓reduceIte, Std.TreeSet.mem_insert, Nat.compare_eq_eq]
              constructor
              · rintro ((rfl | h) | ⟨v, hv, hrv, rfl⟩)
                · exact Or.inr ⟨u, List.mem_cons_self, hr, rfl⟩
                · exact Or.inl h
                · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hrv, rfl⟩
              · rintro (h | ⟨v, hv, hrv, rfl⟩)
                · exact Or.inl (Or.inr h)
                · rcases List.mem_cons.mp hv with rfl | hv
                  · exact Or.inl (Or.inl rfl)
                  · exact Or.inr ⟨v, hv, hrv, rfl⟩
            · simp only [hr, Bool.false_eq_true, ↓reduceIte]
              constructor
              · rintro (h | ⟨v, hv, hrv, rfl⟩)
                · exact Or.inl h
                · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hrv, rfl⟩
              · rintro (h | ⟨v, hv, hrv, rfl⟩)
                · exact Or.inl h
                · rcases List.mem_cons.mp hv with rfl | hv
                  · exact absurd hrv hr
                  · exact Or.inr ⟨v, hv, hrv, rfl⟩
        refine ⟨⟨(List.filter_eq_self.mpr fun _ _ => by simp).symm, fun key => ?_⟩,
          by simp, hpendsz, husz, fun _ h => by simp at h, fun t ht => ?_, fun u hu => ?_, fun d hd x => ?_⟩
        · unfold pinnedReadyInit
          rw [← Array.foldl_toList, hreadyInit stored.toList {} key (fun _ h => h)]
          simp
        · rw [getElem!_pos _ t (by simpa using ht)]; simp
        · rw [hpend_mem u hu]; simp [List.filter_eq_self.mpr (fun _ _ => rfl)]
        · rw [husers_cnt d hd x, getElem!_pos _ d (by simpa using hd), Array.getElem_replicate]
          simp
  · rfl

@[csimp] theorem pinnedOrder_eq_fast : @pinnedOrder = @pinnedOrderFast := by
  funext dag deg stored
  exact pinnedOrder_eq_fast_apply dag deg stored

end Ix.Sharing.Exact

end
