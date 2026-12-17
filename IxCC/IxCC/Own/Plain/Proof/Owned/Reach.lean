import IxCC.Own.Rc.Reuse
import IxCC.Own.Rc.Proof.Transfer
import IxCC.Own.Plain.Proof.Environment

/-! # Reachability from external roots (caller-backed borrows)

A caller-backed borrowed parameter (`pbrw`) is backed by the caller's external ownership count
(`external : Nat → Nat`): either it is an immediate value, an external root itself
(`0 < external l`), or reachable by field projections from an external root (`ReachableFrom`).

`ReachablePreserved before after external` says the heap does not shrink and every live cell
reachable from `external` keeps its exact body and mode (`live rc' m b`) in `after`.
Unlike plain `ExternalPreserved` (which only talks about root readback), `ReachablePreserved`
preserves both `ReachableFrom` and `Proof.Den` of *every* projected descendant across `inc`,
`alloc`, `dec` (`dropAll`), in-place `reuseCell`, and non-tail calls, while also implying
`ExternalPreserved`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc

/-- `v` is backed by `external` in heap `H`: immediate, an external root, or reachable by
projecting fields from an external root. -/
inductive ReachableFrom (H : Heap nc) (external : Nat → Nat) : RVal → Prop where
  | imm {v : RVal} (h : ImmVal v) : ReachableFrom H external v
  | root {l : Nat} (h : 0 < external l) : ReachableFrom H external (.loc l)
  | field {l rc : Nat} {m : OMode} {b : Body} {u : RVal}
      (hr : ReachableFrom H external (.loc l))
      (hc : H.cell? l = some (.live rc m b))
      (hm : u ∈ b.fields) : ReachableFrom H external u

/-- Every live cell reachable from `external` in `before` stays live with the same mode and body
in `after`, and the heap does not shrink. -/
def ReachablePreserved (before after : Heap nc) (external : Nat → Nat) : Prop :=
  before.size ≤ after.size ∧
  ∀ l rc m b, ReachableFrom before external (.loc l) →
    before.cell? l = some (.live rc m b) →
    ∃ rc', after.cell? l = some (.live rc' m b)

namespace ReachableFrom

theorem of_externalRoot {H : Heap nc} {external : Nat → Nat} {v : RVal}
    (h : ExternalRoot external v) : ReachableFrom H external v := by
  cases v with
  | loc l => exact .root h
  | lit _ => exact .imm (fun _ h => by cases h)
  | ctor0 _ => exact .imm (fun _ h => by cases h)
  | erased => exact .imm (fun _ h => by cases h)

theorem mono_ext {H : Heap nc} {ext₁ ext₂ : Nat → Nat} (hle : ∀ l, ext₁ l ≤ ext₂ l)
    {v : RVal} (hr : ReachableFrom H ext₁ v) : ReachableFrom H ext₂ v := by
  induction hr with
  | imm h => exact .imm h
  | root h => exact .root (Nat.lt_of_lt_of_le h (hle _))
  | field _ hc hm ih => exact .field ih hc hm

theorem canDup {H : Heap nc} {external : Nat → Nat} {owned : List RVal}
    (hb : Balance H external owned) {v : RVal} (hr : ReachableFrom H external v) : CanDup H v := by
  cases hr with
  | imm himm =>
    cases v with
    | loc l => exact absurd rfl (himm l)
    | lit _ | ctor0 _ | erased => trivial
  | @root l hpos =>
    have h := hb l
    change 0 < dynCount H l
    omega
  | field _ hc hm =>
    cases v with
    | loc k =>
      have h := hb k
      have he := refsIn_fields_le hc k
      have hp := refsIn_pos hm
      change 0 < dynCount H k
      omega
    | lit _ | ctor0 _ | erased => trivial

theorem transport {H₀ H₁ : Heap nc} {external : Nat → Nat}
    (hp : ReachablePreserved H₀ H₁ external) {v : RVal}
    (hr : ReachableFrom H₀ external v) : ReachableFrom H₁ external v := by
  induction hr with
  | imm h => exact .imm h
  | root h => exact .root h
  | field hpar hc hm ih =>
    obtain ⟨rc', hc'⟩ := hp.2 _ _ _ _ hpar hc
    exact .field ih hc' hm

theorem not_of_zero {H : Heap nc} {external : Nat → Nat} {l : Nat}
    (hext : external l = 0) (hedge : edgeCount H l = 0) :
    ¬ ReachableFrom H external (.loc l) := by
  intro hr
  cases hr with
  | imm himm => exact himm l rfl
  | root hpos => omega
  | field _ hc hm => exact fields_avoid hedge hc hm

theorem asCtor_field {H : Heap nc} {external : Nat → Nat} {K : Lam.Known}
    {parent v : RVal} {key : Key.CtorKey} {fields : List RVal}
    (hr : ReachableFrom H external parent) (hc : parent.asCtor K H = some (key, fields))
    (hm : v ∈ fields) : ReachableFrom H external v := by
  cases parent with
  | loc l =>
    obtain ⟨rc, m, b, hl, ⟨n, _, hc'⟩ | ⟨_, _, he⟩⟩ := Proof.asCtor_loc_inv hc
    · obtain ⟨k, rfl⟩ := Proof.asCtor_lit_fields hc' v hm
      exact .imm (fun _ h => by cases h)
    · rw [← he] at hm
      exact .field hr hl hm
  | lit lit =>
    cases lit with
    | str _ => simp [RVal.asCtor] at hc
    | nat n =>
      cases n with
      | zero =>
        cases hk : K.natZero <;> simp [RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc
        simp at hm
      | succ n =>
        cases hk : K.natSucc <;> simp [RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have he : v = .lit (.nat n) := by simpa using hm
        subst he
        exact .imm (fun _ h => by cases h)
  | ctor0 c =>
    have he : c.key = key ∧ [] = fields := by simpa [RVal.asCtor] using hc
    rw [← he.2] at hm
    simp at hm
  | erased => simp [RVal.asCtor] at hc

end ReachableFrom

namespace ReachablePreserved

theorem refl (H : Heap nc) (external : Nat → Nat) : ReachablePreserved H H external :=
  ⟨Nat.le_refl _, fun _ rc _ _ _ hc => ⟨rc, hc⟩⟩

theorem trans {H₀ H₁ H₂ : Heap nc} {external : Nat → Nat}
    (h₁ : ReachablePreserved H₀ H₁ external) (h₂ : ReachablePreserved H₁ H₂ external) :
    ReachablePreserved H₀ H₂ external :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun l rc m b hr hc => by
    obtain ⟨rc₁, hc₁⟩ := h₁.2 l rc m b hr hc
    exact h₂.2 l rc₁ m b (hr.transport h₁) hc₁⟩

theorem mono_ext {H₀ H₁ : Heap nc} {ext₁ ext₂ : Nat → Nat} (hle : ∀ l, ext₁ l ≤ ext₂ l)
    (hp : ReachablePreserved H₀ H₁ ext₂) : ReachablePreserved H₀ H₁ ext₁ :=
  ⟨hp.1, fun l rc m b hr hc => hp.2 l rc m b (hr.mono_ext hle) hc⟩

private theorem toFir_preserved {H₀ H₁ : Heap nc} {external : Nat → Nat}
    (hp : ReachablePreserved H₀ H₁ external) :
    ∀ fuel fuel', fuel ≤ fuel' → ∀ v w,
      ReachableFrom H₀ external v → toFir H₀ fuel v = some w → toFir H₁ fuel' v = some w
  | 0, fuel', _, v, w, _, hw => by
    cases v with
    | loc _ => simp [toFir] at hw
    | lit l => cases fuel' <;> simpa [toFir] using hw
    | ctor0 c => cases fuel' <;> simpa [toFir] using hw
    | erased => cases fuel' <;> simpa [toFir] using hw
  | fuel + 1, fuel', hle, v, w, hr, hw => by
    obtain ⟨k', rfl⟩ : ∃ k', fuel' = k' + 1 := ⟨fuel' - 1, by omega⟩
    have hle' : fuel ≤ k' := by omega
    have hlist : ∀ vs ws, (∀ u, u ∈ vs → ReachableFrom H₀ external u) →
        toFirList H₀ fuel vs = some ws → toFirList H₁ k' vs = some ws := by
      intro vs
      induction vs with
      | nil => intro ws _ h; simpa [toFirList] using h
      | cons u us ih =>
        intro ws hmem h
        cases hu : toFir H₀ fuel u with
        | none => simp [toFirList, hu] at h
        | some wu =>
          cases hus : toFirList H₀ fuel us with
          | none => simp [toFirList, hu, hus] at h
          | some wus =>
            have hws : wu :: wus = ws := by simpa [toFirList, hu, hus] using h
            subst hws
            have hu' := toFir_preserved hp fuel k' hle' u wu (hmem u List.mem_cons_self) hu
            have hus' := ih wus (fun z hz => hmem z (List.mem_cons_of_mem _ hz)) hus
            simp [toFirList, hu', hus']
    cases v with
    | lit l => simpa [toFir] using hw
    | ctor0 c => simpa [toFir] using hw
    | erased => simpa [toFir] using hw
    | loc l =>
      rw [toFir_succ_loc] at hw
      rw [toFir_succ_loc]
      cases hc : H₀.cell? l with
      | none => simp [hc] at hw
      | some cell =>
        cases cell with
        | dead => simp [hc] at hw
        | live rc m b =>
          obtain ⟨rc', hc'⟩ := hp.2 l rc m b hr hc
          simp only [hc] at hw
          rw [hc']
          cases hn : natCellAt nc m b with
          | some n => simpa [hn] using hw
          | none =>
            simp only [hn] at hw ⊢
            cases hfs : toFirList H₀ fuel b.fields with
            | none => simp [hfs] at hw
            | some ws =>
              have hw' : Fir.Val.ctor b.ctor ws = w := by simpa [hfs] using hw
              subst hw'
              have hfs' := hlist b.fields ws (fun u hu => .field hr hc hu) hfs
              simp [hfs']

/-- Any reachable value keeps its full FIR denotation. -/
theorem den {H₀ H₁ : Heap nc} {external : Nat → Nat} (hp : ReachablePreserved H₀ H₁ external)
    {v : RVal} {w : Fir.Val} (hr : ReachableFrom H₀ external v) (hd : Proof.Den H₀ v w) :
    Proof.Den H₁ v w :=
  toFir_preserved hp (H₀.size + 1) (H₁.size + 1) (Nat.add_le_add_right hp.1 1) v w hr hd

theorem inc {H H' : Heap nc} {external : Nat → Nat} {u : RVal} (hi : Rc.inc H u 1 = some H') :
    ReachablePreserved H H' external := by
  cases u with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.inc, changeCount, Option.some.injEq] at hi
    subst hi; exact refl H external
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [Rc.inc, changeCount, hc] at hi
    | some cell =>
      cases cell with
      | dead => simp [Rc.inc, changeCount, hc] at hi
      | live rc m b =>
        cases m with
        | static =>
          simp only [Rc.inc, changeCount, hc, Option.some.injEq] at hi
          subst hi; exact refl H external
        | dyn =>
          by_cases hz : rc = 0
          · simp [Rc.inc, changeCount, hc, hz] at hi
          · rw [inc_dyn hc (by omega) 1] at hi
            cases hi
            have hl : l < H.size := Proof.cell?_some hc
            refine ⟨by simp [setCell_size], fun k rk mk bk _ hck => ?_⟩
            rw [setCell_cell H l _ hl k]
            by_cases he : l = k
            · subst he
              rw [hc] at hck
              obtain ⟨-, rfl, rfl⟩ := Cell.live.inj (Option.some.inj hck)
              exact ⟨rc + 1, by simp⟩
            · rw [ite_eq_right he]
              exact ⟨rk, hck⟩

theorem alloc (H : Heap nc) (external : Nat → Nat) (b : Body) :
    ReachablePreserved H (H.alloc .rc b).2 external := by
  refine ⟨by simp [Heap.alloc, Heap.size], fun l rc m b' _ hc => ?_⟩
  have hl : l < H.size := Proof.cell?_some hc
  have hne : l ≠ H.cells.size := Nat.ne_of_lt hl
  refine ⟨rc, ?_⟩
  simp only [Heap.alloc, Heap.cell?, Array.getElem?_push, hne, ↓reduceIte]
  exact hc

theorem releaseOne {H H' : Heap nc} {external : Nat → Nat} {v : RVal} {pending pending' : List RVal}
    (hb : Balance H external (v :: pending)) (hop : Rc.releaseOne H v pending = some (H', pending')) :
    ReachablePreserved H H' external := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop; exact refl H external
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [Rc.releaseOne, hc] at hop
    | some cell =>
      cases cell with
      | dead => simp [Rc.releaseOne, hc] at hop
      | live rc m b =>
        cases m with
        | static =>
          simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop; exact refl H external
        | dyn =>
          cases rc with
          | zero => simp [Rc.releaseOne, hc] at hop
          | succ rc =>
            cases rc with
            | zero =>
              simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              have hl : l < H.size := Proof.cell?_some hc
              have hbal := hb l
              simp [dynCount, hc, refsIn] at hbal
              refine ⟨by simp [setCell_size], fun k rk mk bk hr hck => ?_⟩
              have hne : l ≠ k := by
                intro he; subst he
                exact ReachableFrom.not_of_zero (by omega) (by omega) hr
              rw [setCell_cell H l .dead hl k, ite_eq_right hne]
              exact ⟨rk, hck⟩
            | succ rc =>
              simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              have hl : l < H.size := Proof.cell?_some hc
              refine ⟨by simp [setCell_size], fun k rk mk bk _ hck => ?_⟩
              rw [setCell_cell H l _ hl k]
              by_cases he : l = k
              · subst he
                rw [hc] at hck
                obtain ⟨-, rfl, rfl⟩ := Cell.live.inj (Option.some.inj hck)
                exact ⟨rc + 1, by simp⟩
              · rw [ite_eq_right he]
                exact ⟨rk, hck⟩

theorem dropAll (H : Heap nc) (pending : List RVal) {external : Nat → Nat} {H' : Heap nc}
    (hb : Balance H external pending) (hd : Rc.dropAll H pending = some H') :
    ReachablePreserved H H' external := by
  match pending with
  | [] =>
    simp only [Rc.dropAll, Option.some.injEq] at hd
    subst hd; exact refl H external
  | v :: ps =>
    obtain ⟨H₁, ps₁, hstep, hb₁⟩ := releaseOne_balance hb
    rw [Rc.dropAll, hstep] at hd
    exact (releaseOne hb hstep).trans (dropAll H₁ ps₁ hb₁ hd)
termination_by (mass H, pending.length)
decreasing_by
  have hdec := Prod.lex_def.mp (releaseOne_decreases hstep)
  apply Prod.lex_def.mpr
  rcases hdec with hdec | ⟨he, hdec⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨he, by omega⟩

theorem reuseCell {H H' : Heap nc} {external : Nat → Nat} {l : Nat} {b b' : Body}
    {rest : List RVal} {r : RVal}
    (hc : H.cell? l = some (.live 1 .dyn b)) (hb : Balance H external (.loc l :: rest))
    (hr : Rc.reuseCell H l b' = some (r, H')) : ReachablePreserved H H' external := by
  obtain ⟨_, rfl⟩ := reuseCell_of_some hc hr
  obtain ⟨hext, _, hedge, _, _, _, _⟩ := reuse_exclusive hc hb
  have hl : l < H.size := Proof.cell?_some hc
  refine ⟨by rw [reusedHeap_size]; omega, fun k rk mk bk hreach hck => ?_⟩
  have hk : k < H.size := Proof.cell?_some hck
  have hne : l ≠ k := by
    intro he; subst he; exact ReachableFrom.not_of_zero hext hedge hreach
  rw [reusedHeap_cell hl b' k, ite_eq_right (Nat.ne_of_lt hk), ite_eq_right hne]
  exact ⟨rk, hck⟩

theorem of_holdRoots {H₀ H₁ : Heap nc} {external : Nat → Nat} {held : List RVal}
    (hp : ReachablePreserved H₀ H₁ (holdRoots external held)) :
    ReachablePreserved H₀ H₁ external :=
  hp.mono_ext (fun l => by simp [holdRoots])

/-- `reuseCell` preserves all live cells reachable from external owners, old fields, and kept tokens,
with no `HeapOk` assumption. -/
theorem reuseCell_hold {H H' : Heap nc} {external : Nat → Nat} {l : Nat} {b b' : Body}
    {rest : List RVal} {r : RVal}
    (hc : H.cell? l = some (.live 1 .dyn b)) (hb : Balance H external (.loc l :: rest))
    (hr : Rc.reuseCell H l b' = some (r, H')) :
    ReachablePreserved H H' (holdRoots external (b.fields ++ rest)) := by
  obtain ⟨_, rfl⟩ := reuseCell_of_some hc hr
  obtain ⟨hext, hrest, hedge, hbf, _, _, _⟩ := reuse_exclusive hc hb
  have hl : l < H.size := Proof.cell?_some hc
  refine ⟨by rw [reusedHeap_size]; omega, fun k rk mk bk hreach hck => ?_⟩
  have hk : k < H.size := Proof.cell?_some hck
  have hzero : holdRoots external (b.fields ++ rest) l = 0 := by
    simp only [holdRoots, refsIn_append]; omega
  have hne : l ≠ k := by
    intro he; subst he; exact ReachableFrom.not_of_zero hzero hedge hreach
  rw [reusedHeap_cell hl b' k, ite_eq_right (Nat.ne_of_lt hk), ite_eq_right hne]
  exact ⟨rk, hck⟩

/-- The fresh cell written by `reuseCell` denotes `.ctor b'.ctor ws` without requiring `HeapOk H`, in
either mode, for a new body the mode does not read as a natural's leaf cell. -/
theorem reuseCell_denN {H H' : Heap nc} {external : Nat → Nat} {l : Nat} {b b' : Body}
    {rest : List RVal} {r : RVal} {ws : List Fir.Val}
    (hc : H.cell? l = some (.live 1 .dyn b)) (hb : Balance H external (.loc l :: rest))
    (hr : Rc.reuseCell H l b' = some (r, H'))
    (hds : Sem.Forall2 (Proof.Den H) b'.fields ws)
    (hreach : ∀ u, u ∈ b'.fields → ReachableFrom H (holdRoots external (b.fields ++ rest)) u)
    (hn : natCellAt nc .dyn b' = none) :
    Proof.Den H' r (.ctor b'.ctor ws) := by
  obtain ⟨rfl, rfl⟩ := reuseCell_of_some hc hr
  have hp := reuseCell_hold hc hb hr
  have hsz : (reusedHeap H l b').size = H.size + 1 := reusedHeap_size H l b'
  have hnew : (reusedHeap H l b').cell? H.size = some (.live 1 .dyn b') := reusedHeap_new H l b'
  have hlist : ∀ (us : List RVal) (ws' : List Fir.Val),
      Sem.Forall2 (Proof.Den H) us ws' →
      (∀ u, u ∈ us → ReachableFrom H (holdRoots external (b.fields ++ rest)) u) →
      toFirList (reusedHeap H l b') (H.size + 1) us = some ws' := by
    intro us
    induction us with
    | nil =>
      intro ws' h _; cases h; simp [toFirList]
    | cons u us ih =>
      intro ws' h hru
      cases h with
      | cons hu hus =>
        have hu' := toFir_preserved hp (H.size + 1) (H.size + 1) (Nat.le_refl _) u _
          (hru u List.mem_cons_self) hu
        have hus' := ih _ hus (fun z hz => hru z (List.mem_cons_of_mem _ hz))
        simp [toFirList, hu', hus']
  show toFir (reusedHeap H l b') ((reusedHeap H l b').size + 1) (.loc H.size) = some (.ctor b'.ctor ws)
  rw [hsz, toFir_succ_loc, hnew]
  simp only [hn, hlist b'.fields ws hds hreach, Option.map_some]

/-- The fresh cell written by `reuseCell` denotes `.ctor b'.ctor ws` without requiring `HeapOk H`. -/
theorem reuseCell_den {H H' : Heap} {external : Nat → Nat} {l : Nat} {b b' : Body}
    {rest : List RVal} {r : RVal} {ws : List Fir.Val}
    (hc : H.cell? l = some (.live 1 .dyn b)) (hb : Balance H external (.loc l :: rest))
    (hr : Rc.reuseCell H l b' = some (r, H'))
    (hds : Sem.Forall2 (Proof.Den H) b'.fields ws)
    (hreach : ∀ u, u ∈ b'.fields → ReachableFrom H (holdRoots external (b.fields ++ rest)) u) :
    Proof.Den H' r (.ctor b'.ctor ws) :=
  reuseCell_denN hc hb hr hds hreach rfl

/-- `asCtor` of a reachable value is preserved verbatim. -/
theorem asCtor {H₀ H₁ : Heap nc} {external : Nat → Nat} {K : Lam.Known}
    (hp : ReachablePreserved H₀ H₁ external) {v : RVal} {key : Key.CtorKey} {fields : List RVal}
    (hr : ReachableFrom H₀ external v) (hc : v.asCtor K H₀ = some (key, fields)) :
    v.asCtor K H₁ = some (key, fields) := by
  cases v with
  | lit lit =>
    cases lit with
    | str _ => simp [RVal.asCtor] at hc
    | nat n => cases n <;> simpa [RVal.asCtor] using hc
  | ctor0 _ => simpa [RVal.asCtor] using hc
  | erased => simp [RVal.asCtor] at hc
  | loc l =>
    rw [RVal.asCtor_loc] at hc ⊢
    cases hl : H₀.cell? l with
    | none => simp [hl] at hc
    | some cell =>
      cases cell with
      | dead => simp [hl] at hc
      | live rc m b =>
        obtain ⟨rc', hl'⟩ := hp.2 l rc m b hr hl
        rw [hl']
        simpa [hl] using hc

end ReachablePreserved

/-! ## Edge counts under RC operations -/

theorem inc_edgeCount {H H' : Heap nc} {u : RVal} (hi : Rc.inc H u 1 = some H') (k : Nat) :
    edgeCount H' k = edgeCount H k := by
  cases u with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.inc, changeCount, Option.some.injEq] at hi
    subst hi; rfl
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [Rc.inc, changeCount, hc] at hi
    | some cell =>
      cases cell with
      | dead => simp [Rc.inc, changeCount, hc] at hi
      | live rc m b =>
        cases m with
        | static =>
          simp only [Rc.inc, changeCount, hc, Option.some.injEq] at hi
          subst hi; rfl
        | dyn =>
          by_cases hz : rc = 0
          · simp [Rc.inc, changeCount, hc, hz] at hi
          · rw [inc_dyn hc (by omega) 1] at hi
            cases hi
            exact edgeCount_set_count (rc' := rc + 1) hc k

theorem releaseOne_edgeCount_le {H H' : Heap nc} {v : RVal} {pending pending' : List RVal}
    (hop : Rc.releaseOne H v pending = some (H', pending')) (k : Nat) :
    edgeCount H' k ≤ edgeCount H k := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop; exact Nat.le_refl _
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [Rc.releaseOne, hc] at hop
    | some cell =>
      cases cell with
      | dead => simp [Rc.releaseOne, hc] at hop
      | live rc m b =>
        cases m with
        | static =>
          simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop; exact Nat.le_refl _
        | dyn =>
          cases rc with
          | zero => simp [Rc.releaseOne, hc] at hop
          | succ rc =>
            cases rc with
            | zero =>
              simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              have he := edgeCount_free hc k
              omega
            | succ rc =>
              simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              rw [edgeCount_set_count (rc' := rc + 1) hc k]
              exact Nat.le_refl _

theorem dropAll_edgeCount_le (H : Heap nc) (pending : List RVal) {H' : Heap nc}
    (hd : Rc.dropAll H pending = some H') (k : Nat) :
    edgeCount H' k ≤ edgeCount H k := by
  match pending with
  | [] =>
    simp only [Rc.dropAll, Option.some.injEq] at hd
    subst hd; exact Nat.le_refl _
  | v :: ps =>
    cases hstep : Rc.releaseOne H v ps with
    | none => rw [Rc.dropAll, hstep] at hd; cases hd
    | some pair =>
      obtain ⟨H₁, ps₁⟩ := pair
      rw [Rc.dropAll, hstep] at hd
      exact Nat.le_trans (dropAll_edgeCount_le H₁ ps₁ hd k) (releaseOne_edgeCount_le hstep k)
termination_by (mass H, pending.length)
decreasing_by
  have hdec := Prod.lex_def.mp (releaseOne_decreases hstep)
  apply Prod.lex_def.mpr
  rcases hdec with hdec | ⟨he, hdec⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨he, by omega⟩

/-! ## Epoch-borrowed, statically unique, and private-frame predicates -/

/-- An epoch-borrowed projection's value: either immediate or backed by at least one live cell edge. -/
def BorrowVal (H : Heap nc) (v : RVal) : Prop :=
  match v with
  | .loc k => 0 < edgeCount H k
  | _ => True

namespace BorrowVal

theorem canDup {H : Heap nc} {external : Nat → Nat} {owned : List RVal}
    (hb : Balance H external owned) {v : RVal} (h : BorrowVal H v) : CanDup H v := by
  cases v with
  | loc k =>
    have hk := hb k
    change 0 < edgeCount H k at h
    change 0 < dynCount H k
    omega
  | lit _ | ctor0 _ | erased => trivial

theorem asCtor_field {H : Heap nc} {K : Lam.Known} {parent v : RVal} {key : Key.CtorKey}
    {fields : List RVal} (hc : parent.asCtor K H = some (key, fields)) (hm : v ∈ fields) :
    BorrowVal H v := by
  cases parent with
  | loc l =>
    obtain ⟨rc, m, b, hl, ⟨n, _, hc'⟩ | ⟨_, _, he⟩⟩ := Proof.asCtor_loc_inv hc
    · obtain ⟨k, rfl⟩ := Proof.asCtor_lit_fields hc' v hm
      trivial
    · rw [← he] at hm
      cases v with
      | loc k =>
        have hle := refsIn_fields_le hl k
        have hpos := refsIn_pos hm
        change 0 < edgeCount H k
        omega
      | lit _ | ctor0 _ | erased => trivial
  | lit lit =>
    cases lit with
    | str _ => simp [RVal.asCtor] at hc
    | nat n =>
      cases n with
      | zero =>
        cases hk : K.natZero <;> simp [RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc; simp at hm
      | succ n =>
        cases hk : K.natSucc <;> simp [RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have he : v = .lit (.nat n) := by simpa using hm
        subst he; trivial
  | ctor0 c =>
    have he : c.key = key ∧ [] = fields := by simpa [RVal.asCtor] using hc
    rw [← he.2] at hm; simp at hm
  | erased => simp [RVal.asCtor] at hc

theorem inc {H H' : Heap nc} {u v : RVal} (hv : BorrowVal H v) (hi : Rc.inc H u 1 = some H') :
    BorrowVal H' v := by
  cases v with
  | loc k =>
    change 0 < edgeCount H' k
    rw [inc_edgeCount hi k]
    exact hv
  | lit _ | ctor0 _ | erased => trivial

theorem alloc {H : Heap nc} {v : RVal} (hv : BorrowVal H v) (b : Body) :
    BorrowVal (H.alloc .rc b).2 v := by
  cases v with
  | loc k =>
    change 0 < edgeCount (H.alloc .rc b).2 k
    rw [edgeCount_alloc]
    change 0 < edgeCount H k at hv
    omega
  | lit _ | ctor0 _ | erased => trivial

theorem reuseShell {H H' : Heap nc} {l : Nat} {b b' : Body} {r v : RVal}
    (hc : H.cell? l = some (.live 1 .dyn b)) (hzero : ∀ k, refsIn k b.fields = 0)
    (hr : Rc.reuseCell H l b' = some (r, H')) (hv : BorrowVal H v) : BorrowVal H' v := by
  obtain ⟨_, rfl⟩ := reuseCell_of_some hc hr
  cases v with
  | loc k =>
    change 0 < edgeCount (reusedHeap H l b') k
    rw [reusedHeap, edgeCount_alloc]
    have hfree := edgeCount_free hc k
    have hz := hzero k
    change 0 < edgeCount H k at hv
    omega
  | lit _ | ctor0 _ | erased => trivial

end BorrowVal

/-- A table-valid immediate value: safe to pass to `@[unique]` parameters and return from `@[unique]`
functions without colliding with any positive-arity constructor key (when `strictCtor0 = true`). -/
def ImmUniq (ctors : List Lam.CtorInfo) (v : RVal) (strictCtor0 : Bool := true) : Prop :=
  ImmVal v ∧
    match v with
    | .ctor0 c => strictCtor0 = true → ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0
    | _ => True

/-- A statically unique value: either a dynamic cell with `rc = 1`, zero external owners, zero
incoming heap edges, and exactly one reference among `owned`, or an immediate (table-valid when
`strictCtor0 = true`, unconditional when `strictCtor0 = false`, i.e., `ensureUnique` programs). -/
def UniqVal (ctors : List Lam.CtorInfo) (H : Heap nc) (external : Nat → Nat)
    (owned : List RVal) (v : RVal) (strictCtor0 : Bool := true) : Prop :=
  match v with
  | .loc l =>
    ∃ b, H.cell? l = some (.live 1 .dyn b) ∧
      external l = 0 ∧ edgeCount H l = 0 ∧ refsIn l owned = 1
  | .ctor0 c =>
    strictCtor0 = true → ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0
  | .lit _ | .erased => True

theorem ImmUniq.weakenStrict {ctors : List Lam.CtorInfo} {v : RVal} {b : Bool}
    (h : ImmUniq ctors v true) : ImmUniq ctors v b := by
  refine ⟨h.1, ?_⟩
  cases v with
  | loc _ | lit _ | erased => trivial
  | ctor0 _ => exact fun _ => h.2 rfl

theorem ImmUniq.toUniqVal {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned : List RVal} {v : RVal} {strictCtor0 : Bool} (h : ImmUniq ctors v strictCtor0) :
    UniqVal ctors H external owned v strictCtor0 := by
  cases v with
  | loc l => exact absurd rfl (h.1 l)
  | ctor0 c => exact h.2
  | lit _ | erased => trivial

theorem UniqVal.sameRefs {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {a b : List RVal} {v : RVal} {strictCtor0 : Bool} (hs : ∀ k, refsIn k a = refsIn k b)
    (h : UniqVal ctors H external a v strictCtor0) :
    UniqVal ctors H external b v strictCtor0 := by
  cases v with
  | loc l =>
    obtain ⟨body, hc, he, hed, hr⟩ := h
    exact ⟨body, hc, he, hed, by rw [← hs l]; exact hr⟩
  | ctor0 _ | lit _ | erased => exact h

/-! ## Reachability from a value and `DeepUniqVal` -/

/-! ## Section 1: Reachability from a value and `DeepUniqVal` -/

/-- Location `k` is reachable from runtime value `v` by zero or more live-cell field edges in `H`.
`v` is a parameter so induction on `ReachFromVal H v k` works directly on concrete values `.loc l`. -/
inductive ReachFromVal (H : Heap nc) (v : RVal) : Nat → Prop where
  | root {l : Nat} (hv : v = .loc l) : ReachFromVal H v l
  | step {l rc : Nat} {m : OMode} {b : Body} {k : Nat}
      (hr : ReachFromVal H v l)
      (hc : H.cell? l = some (.live rc m b))
      (hm : .loc k ∈ b.fields) : ReachFromVal H v k

namespace ReachFromVal

theorem of_loc (H : Heap nc) (l : Nat) : ReachFromVal H (.loc l) l :=
  .root rfl

theorem imm_false {H : Heap nc} {v : RVal} {k : Nat} (hv : ImmVal v)
    (hr : ReachFromVal H v k) : False := by
  induction hr with
  | root heq => exact hv _ heq
  | step _ _ _ ih => exact ih

theorem step_field {H : Heap nc} {l rc : Nat} {m : OMode} {b : Body} {u : RVal} {k : Nat}
    (hc : H.cell? l = some (.live rc m b)) (hm : u ∈ b.fields)
    (hr : ReachFromVal H u k) : ReachFromVal H (.loc l) k := by
  induction hr with
  | root hu =>
    subst hu
    exact .step (.root rfl) hc hm
  | step _ hcell hmem ih => exact .step ih hcell hmem

theorem of_loc_inv {H : Heap nc} {l k : Nat} (hr : ReachFromVal H (.loc l) k) :
    k = l ∨ ∃ rc m b k', H.cell? l = some (.live rc m b) ∧ .loc k' ∈ b.fields ∧
      ReachFromVal H (.loc k') k := by
  induction hr with
  | root heq =>
    cases heq
    exact Or.inl rfl
  | @step l' rc' m' b' k'' _ hc' hm' ih =>
    rcases ih with rfl | ⟨rc, m, b, k0, hc0, hm0, hr0⟩
    · exact Or.inr ⟨rc', m', b', k'', hc', hm', .root rfl⟩
    · exact Or.inr ⟨rc, m, b, k0, hc0, hm0, .step hr0 hc' hm'⟩

theorem trans {H : Heap nc} {v : RVal} {l k : Nat}
    (h1 : ReachFromVal H v l) (h2 : ReachFromVal H (.loc l) k) : ReachFromVal H v k := by
  induction h2 with
  | root heq =>
    cases heq
    exact h1
  | step _ hc hm ih => exact .step ih hc hm

theorem map_heap {H₁ H₂ : Heap nc} {v : RVal} {k : Nat}
    (hr : ReachFromVal H₁ v k)
    (hagree : ∀ m, ReachFromVal H₁ v m → H₂.cell? m = H₁.cell? m) :
    ReachFromVal H₂ v k := by
  induction hr with
  | root hv => exact .root hv
  | step hr0 hc hm ih =>
    have hc2 : H₂.cell? _ = some (.live _ _ _) := (hagree _ hr0).trans hc
    exact .step ih hc2 hm

/-- Path splitting across freeing cell `l`: any path from `u` to `k` in `H` either ends at `l`,
stays valid in `setCell H l .dead`, or has a suffix in `setCell H l .dead` starting from some
field of `l`. -/
theorem split_free {H : Heap nc} {l rc : Nat} {m : OMode} {b : Body}
    (hc : H.cell? l = some (.live rc m b)) {u : RVal} {k : Nat}
    (hr : ReachFromVal H u k) :
    k = l ∨ ReachFromVal (setCell H l .dead) u k ∨
      ∃ f, f ∈ b.fields ∧ ReachFromVal (setCell H l .dead) f k := by
  have hl : l < H.size := Proof.cell?_some hc
  induction hr with
  | root hv => exact Or.inr (Or.inl (.root hv))
  | @step p rc0 m0 b0 q _ hcp hmq ih =>
    by_cases hpl : p = l
    · subst hpl
      rw [hc] at hcp
      obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hcp)
      exact Or.inr (Or.inr ⟨.loc q, hmq, .root rfl⟩)
    · have hcp1 : (setCell H l .dead).cell? p = some (.live rc0 m0 b0) := by
        rw [setCell_cell H l .dead hl p, ite_eq_right (Ne.symm hpl)]
        exact hcp
      rcases ih with rfl | h1 | ⟨f, hf, h2⟩
      · exact absurd rfl hpl
      · exact Or.inr (Or.inl (.step h1 hcp1 hmq))
      · exact Or.inr (Or.inr ⟨f, hf, .step h2 hcp1 hmq⟩)

end ReachFromVal

/-- **Deep uniqueness (`OwnTreeUnique`)**: `v` is statically unique (`UniqVal`) AND every cell
reachable from `v` in `H` is `.live 1 .dyn` with zero external owners and valid zero-arity leaves.
Combined with `Balance H external owned`, this forces `v`'s reachable subgraph to be a uniquely
owned tree disjoint from `external`, from all other owned roots, and from all other heap cells. -/
def DeepUniqVal (ctors : List Lam.CtorInfo) (H : Heap nc) (external : Nat → Nat)
    (owned : List RVal) (v : RVal) (strictCtor0 : Bool := true) : Prop :=
  UniqVal ctors H external owned v strictCtor0 ∧
  ∀ k, ReachFromVal H v k →
    ∃ b, H.cell? k = some (.live 1 .dyn b) ∧
      external k = 0 ∧
      (∀ c, .ctor0 c ∈ b.fields →
        strictCtor0 = true → ∀ info, Fir.CtorInfo.ofKey ctors c.key = some info → info.arity = 0)

theorem DeepUniqVal.toUniqVal {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned : List RVal} {v : RVal} {strictCtor0 : Bool}
    (h : DeepUniqVal ctors H external owned v strictCtor0) :
    UniqVal ctors H external owned v strictCtor0 := h.1

theorem ImmUniq.toDeepUniqVal {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned : List RVal} {v : RVal} {strictCtor0 : Bool}
    (h : ImmUniq ctors v strictCtor0) :
    DeepUniqVal ctors H external owned v strictCtor0 :=
  ⟨h.toUniqVal, fun _ hr => False.elim (ReachFromVal.imm_false h.1 hr)⟩

theorem DeepUniqVal.sameRefs {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {a b : List RVal} {v : RVal} {strictCtor0 : Bool}
    (hs : ∀ k, refsIn k a = refsIn k b)
    (h : DeepUniqVal ctors H external a v strictCtor0) :
    DeepUniqVal ctors H external b v strictCtor0 :=
  ⟨h.1.sameRefs hs, h.2⟩

/-! ## Closed location sets and their preservation -/

/-- A location predicate `iso` is isolated in heap `H` when every location in `iso` is in bounds
and no live cell outside `iso` holds a reference into `iso`. -/
def IsoClosed (H : Heap nc) (iso : Nat → Prop) : Prop :=
  (∀ k, iso k → k < H.size) ∧
  (∀ l rc m b, ¬ iso l → H.cell? l = some (.live rc m b) → ∀ k, iso k → refsIn k b.fields = 0)

namespace IsoClosed

theorem empty (H : Heap nc) : IsoClosed H (fun _ => False) :=
  ⟨fun _ h => False.elim h, fun _ _ _ _ _ _ _ h => False.elim h⟩

theorem union {H : Heap nc} {p q : Nat → Prop}
    (hp : IsoClosed H p) (hq : IsoClosed H q) : IsoClosed H (fun k => p k ∨ q k) := by
  refine ⟨fun k hk => hk.elim (hp.1 k) (hq.1 k), fun l rc m b hnl hc k hk => ?_⟩
  rcases hk with hpk | hqk
  · exact hp.2 l rc m b (fun h => hnl (Or.inl h)) hc k hpk
  · exact hq.2 l rc m b (fun h => hnl (Or.inr h)) hc k hqk

theorem iUnion {ι : Type} {H : Heap nc} {P : ι → Nat → Prop}
    (h : ∀ i, IsoClosed H (P i)) : IsoClosed H (fun k => ∃ i, P i k) := by
  refine ⟨fun k ⟨i, hi⟩ => (h i).1 k hi, fun l rc m b hnl hc k ⟨i, hi⟩ => ?_⟩
  exact (h i).2 l rc m b (fun hl => hnl ⟨i, hl⟩) hc k hi

theorem of_noEdge {H : Heap nc} {p : Nat → Prop}
    (hbound : ∀ k, p k → k < H.size) (hedge : ∀ k, p k → edgeCount H k = 0) :
    IsoClosed H p := by
  refine ⟨hbound, fun l rc m b _ hc k hk => ?_⟩
  have hle := refsIn_fields_le hc k
  have h0 := hedge k hk
  omega

/-- Starting from a value outside `iso`, no location in `iso` is reachable. -/
theorem not_reach {H : Heap nc} {iso : Nat → Prop} (hiso : IsoClosed H iso)
    {u : RVal} (hu : ∀ k, iso k → u ≠ .loc k) :
    ∀ k, iso k → ¬ ReachFromVal H u k := by
  intro k hk hr
  induction hr with
  | root hv => exact hu _ hk hv
  | @step p rc m b q _ hcp hmq ih =>
    by_cases hp : iso p
    · exact ih hp
    · have h0 := hiso.2 p rc m b hp hcp q hk
      have hpos := refsIn_pos hmq
      omega

theorem field_avoid {H : Heap nc} {iso : Nat → Prop} (hiso : IsoClosed H iso)
    {l rc : Nat} {m : OMode} {b : Body} (hnl : ¬ iso l)
    (hc : H.cell? l = some (.live rc m b)) {u : RVal} (hu : u ∈ b.fields) :
    ∀ k, iso k → u ≠ .loc k := by
  intro k hk hEq
  subst hEq
  have h0 := hiso.2 l rc m b hnl hc k hk
  have hpos := refsIn_pos hu
  omega

theorem asArr_avoid {H : Heap nc} {iso : Nat → Prop} (hiso : IsoClosed H iso)
    {a : RVal} {fs : List RVal} (ha : ∀ k, iso k → a ≠ .loc k)
    (h : a.asArr H = some fs) {u : RVal} (hu : u ∈ fs) :
    ∀ k, iso k → u ≠ .loc k := by
  cases a with
  | loc l =>
    rw [RVal.asArr_loc] at h
    split at h
    · next rc m b hc =>
      split at h
      · simp only [Option.some.injEq] at h; subst h
        exact hiso.field_avoid (fun hl => ha l hl rfl) hc hu
      · cases h
    · cases h
  | ctor0 c =>
    simp only [RVal.asArr] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; cases hu
    · cases h
  | lit _ | erased => simp [RVal.asArr] at h

theorem asListAux_avoid {H : Heap nc} {iso : Nat → Prop} (hiso : IsoClosed H iso)
    {nilC consC : Fir.CtorInfo} :
    ∀ (fuel : Nat) {v : RVal} {fs : List RVal},
      (∀ k, iso k → v ≠ .loc k) →
      RVal.asListAux nilC consC H fuel v = some fs →
      ∀ u, u ∈ fs → ∀ k, iso k → u ≠ .loc k
  | _, .ctor0 _, _, _, h, _, hu => by
    simp only [RVal.asListAux] at h
    split at h
    · cases h; cases hu
    · cases h
  | _, .lit _, _, _, h, _, _ => by simp [RVal.asListAux] at h
  | _, .erased, _, _, h, _, _ => by simp [RVal.asListAux] at h
  | 0, .loc _, _, _, h, _, _ => by simp [RVal.asListAux] at h
  | fuel + 1, .loc l, fs, hv, h, u, hu => by
    simp only [RVal.asListAux] at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live rc m b =>
        simp only [hc] at h
        split at h
        · cases h; cases hu
        · split at h
          · cases hbf : b.fields with
            | nil => simp [hbf] at h
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hbf] at h
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hbf] at h
                | nil =>
                  simp only [hbf, Option.map_eq_some_iff] at h
                  obtain ⟨fs', hfs', rfl⟩ := h
                  have hnl : ¬ iso l := fun hl => hv l hl rfl
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact hiso.field_avoid hnl hc (by rw [hbf]; exact List.mem_cons_self)
                  · exact hiso.asListAux_avoid fuel
                      (hiso.field_avoid hnl hc (by rw [hbf]; exact List.mem_cons_of_mem _ List.mem_cons_self))
                      hfs' u hu'
          · cases h

theorem asList_avoid {H : Heap nc} {iso : Nat → Prop} (hiso : IsoClosed H iso)
    {nilC consC : Fir.CtorInfo} {v : RVal} {fs : List RVal}
    (hv : ∀ k, iso k → v ≠ .loc k) (h : v.asList nilC consC H = some fs) :
    ∀ u, u ∈ fs → ∀ k, iso k → u ≠ .loc k :=
  hiso.asListAux_avoid (H.size + 1) hv h

private theorem fieldRefs_two_le_total (q : Nat) :
    ∀ (cs : List Cell) (i j : Nat) (ci cj : Cell),
      i ≠ j → cs[i]? = some ci → cs[j]? = some cj →
      fieldRefs q ci + fieldRefs q cj ≤ total (fieldRefs q) cs
  | [], _, _, _, _, _, hi, _ => by simp at hi
  | c :: cs, 0, 0, _, _, hij, _, _ => absurd rfl hij
  | c :: cs, 0, j' + 1, ci, cj, hij, hi, hj => by
    simp at hi; subst ci
    have hj' : cs[j']? = some cj := by simpa using hj
    have hle : fieldRefs q cj ≤ total (fieldRefs q) cs := by
      clear hij hj c
      induction cs generalizing j' with
      | nil => simp at hj'
      | cons d ds ihd =>
        cases j' with
        | zero => simp at hj'; subst cj; simp [total]
        | succ k' =>
          have hj'' : ds[k']? = some cj := hj'
          have hle' := ihd k' hj''
          simp only [total]; omega
    simp only [total]; omega
  | c :: cs, i' + 1, 0, ci, cj, hij, hi, hj => by
    simp at hj; subst cj
    have hi' : cs[i']? = some ci := by simpa using hi
    have hle : fieldRefs q ci ≤ total (fieldRefs q) cs := by
      clear hij hi c
      induction cs generalizing i' with
      | nil => simp at hi'
      | cons d ds ihd =>
        cases i' with
        | zero => simp at hi'; subst ci; simp [total]
        | succ k' =>
          have hi'' : ds[k']? = some ci := hi'
          have hle' := ihd k' hi''
          simp only [total]; omega
    simp only [total]; omega
  | c :: cs, i' + 1, j' + 1, ci, cj, hij, hi, hj => by
    have := fieldRefs_two_le_total q cs i' j' ci cj (by omega) (by simpa using hi) (by simpa using hj)
    simp [total]; omega

/-- Every `DeepUniqVal` value induces an `IsoClosed` subtree `ReachFromVal H v`. -/
theorem of_deepUniqVal {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned : List RVal} {v : RVal} {strictCtor0 : Bool}
    (hb : Balance H external owned)
    (hd : DeepUniqVal ctors H external owned v strictCtor0) :
    IsoClosed H (ReachFromVal H v) := by
  refine ⟨fun k hr => ?_, fun l rc m b hnl hc k hr => ?_⟩
  · obtain ⟨bk, hck, _, _⟩ := hd.2 k hr
    exact Proof.cell?_some hck
  · cases hr with
    | root hv =>
      subst hv
      obtain ⟨_, _, _, hedge, _⟩ := hd.1
      have hle := refsIn_fields_le hc k
      omega
    | @step p rc' m' b' _ hrp hcp hmk =>
      have hne : l ≠ p := fun heq => hnl (heq ▸ hrp)
      obtain ⟨bk, hck, _, _⟩ := hd.2 k (.step hrp hcp hmk)
      have hdynK : dynCount H k = 1 := by simp [dynCount, hck]
      have hbalK := hb k
      have hedge2 := fieldRefs_two_le_total k H.cells.toList l p (.live rc m b) (.live rc' m' b')
        hne (by simpa [Heap.cell?] using hc) (by simpa [Heap.cell?] using hcp)
      change refsIn k b.fields + refsIn k b'.fields ≤ edgeCount H k at hedge2
      have hpos := refsIn_pos hmk
      omega

end IsoClosed

theorem refsIn_zero_of_avoid {l : Nat} : ∀ {xs : List RVal}, (∀ v, v ∈ xs → v ≠ .loc l) →
    refsIn l xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    simp only [refsIn, hx, ↓reduceIte, Nat.zero_add]
    exact refsIn_zero_of_avoid (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem avoid_of_refsIn_zero {priv : Nat → Prop} {vs : List RVal}
    (h : ∀ l, priv l → refsIn l vs = 0) : ∀ u, u ∈ vs → ∀ k, priv k → u ≠ .loc k := by
  intro u hu k hk hEq
  subst hEq
  have := refsIn_pos hu
  have := h k hk
  omega

/-- Every location in `priv` keeps its exact cell (including exact `rc` and mode) and incoming
edge count across a heap step `before → after`. -/
def PrivPreserved (before after : Heap nc) (priv : Nat → Prop) : Prop :=
  ∀ k, priv k → after.cell? k = before.cell? k ∧ edgeCount after k = edgeCount before k

namespace PrivPreserved

theorem refl {H : Heap nc} {iso : Nat → Prop} : PrivPreserved H H iso :=
  fun _ _ => ⟨rfl, rfl⟩

theorem trans {H₀ H₁ H₂ : Heap nc} {iso : Nat → Prop}
    (h₁ : PrivPreserved H₀ H₁ iso) (h₂ : PrivPreserved H₁ H₂ iso) : PrivPreserved H₀ H₂ iso :=
  fun k hk => ⟨(h₂ k hk).1.trans (h₁ k hk).1, (h₂ k hk).2.trans (h₁ k hk).2⟩

theorem mono {H₀ H₁ : Heap nc} {p q : Nat → Prop} (hsub : ∀ k, p k → q k)
    (hp : PrivPreserved H₀ H₁ q) : PrivPreserved H₀ H₁ p :=
  fun k hk => hp k (hsub k hk)

theorem inc_closed {H H' : Heap nc} {iso : Nat → Prop} {u : RVal}
    (hiso : IsoClosed H iso) (hu : ∀ k, iso k → u ≠ .loc k)
    (hi : Rc.inc H u 1 = some H') :
    PrivPreserved H H' iso ∧ IsoClosed H' iso := by
  cases u with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.inc, changeCount, Option.some.injEq] at hi
    subst hi; exact ⟨refl, hiso⟩
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [Rc.inc, changeCount, hc] at hi
    | some cell =>
      cases cell with
      | dead => simp [Rc.inc, changeCount, hc] at hi
      | live rc m b =>
        cases m with
        | static =>
          simp only [Rc.inc, changeCount, hc, Option.some.injEq] at hi
          subst hi; exact ⟨refl, hiso⟩
        | dyn =>
          by_cases hz : rc = 0
          · simp [Rc.inc, changeCount, hc, hz] at hi
          · rw [inc_dyn hc (by omega) 1] at hi
            cases hi
            have hl : l < H.size := Proof.cell?_some hc
            have hnl : ¬ iso l := fun h => hu l h rfl
            have hsz : (setCell H l (.live (rc + 1) .dyn b)).size = H.size := setCell_size H l _
            have hpres : PrivPreserved H (setCell H l (.live (rc + 1) .dyn b)) iso := by
              intro k hk
              have hne : l ≠ k := fun heq => hnl (heq ▸ hk)
              refine ⟨by rw [setCell_cell H l _ hl k, ite_eq_right hne], ?_⟩
              exact inc_edgeCount (inc_dyn hc (by omega) 1) k
            refine ⟨hpres, fun k hk => by rw [hsz]; exact hiso.1 k hk, ?_⟩
            intro p rc' m' b' hnp hcp k hk
            rw [setCell_cell H l _ hl p] at hcp
            by_cases hlp : l = p
            · subst hlp
              simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcp
              obtain ⟨_, _, rfl⟩ := hcp
              exact hiso.2 l rc .dyn b hnl hc k hk
            · rw [ite_eq_right hlp] at hcp
              exact hiso.2 p rc' m' b' hnp hcp k hk

theorem incList_closed {H H' : Heap nc} {iso : Nat → Prop} :
    ∀ {vs : List RVal},
      IsoClosed H iso →
      (∀ u, u ∈ vs → ∀ k, iso k → u ≠ .loc k) →
      Own.Plain.incList H vs = some H' →
      PrivPreserved H H' iso ∧ IsoClosed H' iso
  | [], hiso, _, h => by
    simp only [Own.Plain.incList, Option.some.injEq] at h
    subst h; exact ⟨refl, hiso⟩
  | u :: us, hiso, hav, h => by
    simp only [Own.Plain.incList] at h
    cases hi : Rc.inc H u 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      obtain ⟨hp₁, hc₁⟩ := inc_closed hiso (hav u List.mem_cons_self) hi
      obtain ⟨hp₂, hc₂⟩ := incList_closed hc₁ (fun z hz => hav z (List.mem_cons_of_mem _ hz)) h
      exact ⟨hp₁.trans hp₂, hc₂⟩

theorem alloc_closed {H : Heap nc} {iso : Nat → Prop} {b : Body}
    (hiso : IsoClosed H iso) (hbf : ∀ k, iso k → refsIn k b.fields = 0) :
    PrivPreserved H (H.alloc .rc b).2 iso ∧ IsoClosed (H.alloc .rc b).2 iso := by
  have hsz : (H.alloc .rc b).2.size = H.size + 1 := by simp [Heap.alloc, Heap.size]
  refine ⟨fun k hk => ?_, fun k hk => by rw [hsz]; have := hiso.1 k hk; omega, ?_⟩
  · have hne : k ≠ H.cells.size := Nat.ne_of_lt (hiso.1 k hk)
    refine ⟨by simp [Heap.alloc, Heap.cell?, Array.getElem?_push, hne], ?_⟩
    rw [edgeCount_alloc, hbf k hk]; omega
  · intro p rc' m' b' hnp hcp k hk
    simp only [Heap.alloc, Heap.cell?, Array.getElem?_push] at hcp
    split at hcp
    · simp only [Option.some.injEq, Cell.live.injEq] at hcp
      obtain ⟨_, _, rfl⟩ := hcp
      exact hbf k hk
    · exact hiso.2 p rc' m' b' hnp hcp k hk

theorem releaseOne_closed {H H' : Heap nc} {iso : Nat → Prop} {v : RVal} {ps ps' : List RVal}
    (hiso : IsoClosed H iso)
    (hv : ∀ k, iso k → v ≠ .loc k)
    (hps : ∀ u, u ∈ ps → ∀ k, iso k → u ≠ .loc k)
    (hop : Rc.releaseOne H v ps = some (H', ps')) :
    PrivPreserved H H' iso ∧ IsoClosed H' iso ∧ (∀ u, u ∈ ps' → ∀ k, iso k → u ≠ .loc k) := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨refl, hiso, hps⟩
  | loc l =>
    have hnl : ¬ iso l := fun h => hv l h rfl
    cases hc : H.cell? l with
    | none => simp [Rc.releaseOne, hc] at hop
    | some cell =>
      cases cell with
      | dead => simp [Rc.releaseOne, hc] at hop
      | live rc m b =>
        cases m with
        | static =>
          simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop
          exact ⟨refl, hiso, hps⟩
        | dyn =>
          cases rc with
          | zero => simp [Rc.releaseOne, hc] at hop
          | succ rc =>
            have hl : l < H.size := Proof.cell?_some hc
            cases rc with
            | zero =>
              simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              have hsz : (setCell H l .dead).size = H.size := setCell_size H l .dead
              refine ⟨fun k hk => ?_, ⟨fun k hk => by rw [hsz]; exact hiso.1 k hk, ?_⟩, ?_⟩
              · have hne : l ≠ k := fun heq => hnl (heq ▸ hk)
                refine ⟨by rw [setCell_cell H l .dead hl k, ite_eq_right hne], ?_⟩
                have hfree := edgeCount_free hc k
                have hbf0 := hiso.2 l 1 .dyn b hnl hc k hk
                omega
              · intro p rc' m' b' hnp hcp k hk
                rw [setCell_cell H l .dead hl p] at hcp
                by_cases hlp : l = p
                · subst hlp; simp at hcp
                · rw [ite_eq_right hlp] at hcp
                  exact hiso.2 p rc' m' b' hnp hcp k hk
              · intro u hu k hk
                rcases List.mem_append.mp hu with hbf | hmem
                · exact hiso.field_avoid hnl hc hbf k hk
                · exact hps u hmem k hk
            | succ rc' =>
              simp only [Rc.releaseOne, hc, Option.some.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              have hsz : (setCell H l (.live (rc' + 1) .dyn b)).size = H.size := setCell_size H l _
              have hedgeEq : ∀ k, edgeCount (setCell H l (.live (rc' + 1) .dyn b)) k = edgeCount H k :=
                edgeCount_set_count hc
              refine ⟨fun k hk => ?_, ⟨fun k hk => by rw [hsz]; exact hiso.1 k hk, ?_⟩, hps⟩
              · have hne : l ≠ k := fun heq => hnl (heq ▸ hk)
                exact ⟨by rw [setCell_cell H l _ hl k, ite_eq_right hne], hedgeEq k⟩
              · intro p rc'' m'' b'' hnp hcp k hk
                rw [setCell_cell H l _ hl p] at hcp
                by_cases hlp : l = p
                · subst hlp
                  simp only [↓reduceIte, Option.some.injEq, Cell.live.injEq] at hcp
                  obtain ⟨_, _, rfl⟩ := hcp
                  exact hiso.2 l (rc' + 2) .dyn b hnl hc k hk
                · rw [ite_eq_right hlp] at hcp
                  exact hiso.2 p rc'' m'' b'' hnp hcp k hk

theorem dropAll_closed (H : Heap nc) (pending : List RVal) {H' : Heap nc} {iso : Nat → Prop}
    (hiso : IsoClosed H iso)
    (hp : ∀ u, u ∈ pending → ∀ k, iso k → u ≠ .loc k)
    (hd : Rc.dropAll H pending = some H') :
    PrivPreserved H H' iso ∧ IsoClosed H' iso := by
  match pending with
  | [] =>
    simp only [Rc.dropAll, Option.some.injEq] at hd
    subst hd; exact ⟨refl, hiso⟩
  | v :: ps =>
    rw [Rc.dropAll] at hd
    cases hstep : Rc.releaseOne H v ps with
    | none => rw [hstep] at hd; cases hd
    | some p =>
      obtain ⟨H₁, ps₁⟩ := p
      rw [hstep] at hd
      obtain ⟨hpr₁, hcl₁, hps₁⟩ := releaseOne_closed hiso (hp v List.mem_cons_self)
        (fun u hu => hp u (List.mem_cons_of_mem _ hu)) hstep
      have hdec := releaseOne_decreases hstep
      obtain ⟨hpr₂, hcl₂⟩ := dropAll_closed H₁ ps₁ hcl₁ hps₁ hd
      exact ⟨hpr₁.trans hpr₂, hcl₂⟩
termination_by (mass H, pending.length)
decreasing_by
  exact hdec

theorem reuseCell_closed {H H' : Heap nc} {iso : Nat → Prop} {s : Nat} {b : Body}
    (hiso : IsoClosed H iso) (hns : ¬ iso s)
    (hbf : ∀ k, iso k → refsIn k b.fields = 0)
    (hreuse : Rc.reuseCell H s b = some (.loc H.size, H')) :
    PrivPreserved H H' iso ∧ IsoClosed H' iso := by
  unfold Rc.reuseCell at hreuse
  cases hc : H.cell? s with
  | none => simp [hc] at hreuse
  | some cell =>
    cases cell with
    | dead => simp [hc] at hreuse
    | live rc m shell =>
      cases m with
      | static => simp [hc] at hreuse
      | dyn =>
        cases rc with
        | zero => simp [hc] at hreuse
        | succ rc =>
          cases rc with
          | succ _ => simp [hc] at hreuse
          | zero =>
            simp only [hc, Option.some.injEq] at hreuse
            have hEq := (Prod.mk.inj hreuse).2
            rw [← hEq]
            have hsLt : s < H.size := Proof.cell?_some hc
            have hfreeIso : PrivPreserved H (setCell H s .dead) iso ∧ IsoClosed (setCell H s .dead) iso := by
              have hsz : (setCell H s .dead).size = H.size := setCell_size H s .dead
              refine ⟨fun k hk => ?_, fun k hk => by rw [hsz]; exact hiso.1 k hk, ?_⟩
              · have hne : s ≠ k := fun heq => hns (heq ▸ hk)
                refine ⟨by rw [setCell_cell H s .dead hsLt k, ite_eq_right hne], ?_⟩
                have hf := edgeCount_free hc k
                have hb0 := hiso.2 s 1 .dyn shell hns hc k hk
                omega
              · intro p rc' m' b' hnp hcp k hk
                rw [setCell_cell H s .dead hsLt p] at hcp
                by_cases hsp : s = p
                · subst hsp; simp at hcp
                · rw [ite_eq_right hsp] at hcp
                  exact hiso.2 p rc' m' b' hnp hcp k hk
            obtain ⟨halP, halC⟩ := alloc_closed hfreeIso.2 hbf
            exact ⟨hfreeIso.1.trans halP, halC⟩

theorem inc {H H' : Heap nc} {priv : Nat → Prop} {u : RVal}
    (hiso : IsoClosed H priv) (hne : ∀ l, priv l → u ≠ .loc l)
    (hi : Rc.inc H u 1 = some H') : PrivPreserved H H' priv :=
  (inc_closed hiso hne hi).1

theorem alloc {H : Heap nc} {priv : Nat → Prop} {b : Body}
    (hiso : IsoClosed H priv) (hbf : ∀ l, priv l → refsIn l b.fields = 0) :
    PrivPreserved H (H.alloc .rc b).2 priv :=
  (alloc_closed hiso hbf).1

theorem dropAll (H : Heap nc) (pending : List RVal) {priv : Nat → Prop} {H' : Heap nc}
    (hiso : IsoClosed H priv) (hp : ∀ l, priv l → refsIn l pending = 0)
    (hd : Rc.dropAll H pending = some H') : PrivPreserved H H' priv :=
  (dropAll_closed H pending hiso (avoid_of_refsIn_zero hp) hd).1

theorem reuseCell {H H' : Heap nc} {priv : Nat → Prop} {l0 : Nat} {b b' : Body} {r : RVal}
    (hc : H.cell? l0 = some (.live 1 .dyn b)) (hr : Rc.reuseCell H l0 b' = some (r, H'))
    (hiso : IsoClosed H priv) (hne : ∀ l, priv l → l0 ≠ l)
    (hbf : ∀ l, priv l → refsIn l b'.fields = 0) :
    PrivPreserved H H' priv := by
  obtain ⟨hrEq, -⟩ := reuseCell_of_some hc hr
  subst hrEq
  exact (reuseCell_closed hiso (fun h => hne l0 h rfl) hbf hr).1

/-- Dropping values that do not reference a cell with no incoming edges keeps that cell and
leaves it without incoming edges. -/
theorem dropAll_noEdge {H H' : Heap nc} {pending : List RVal} {l : Nat}
    (hlt : l < H.size) (he : edgeCount H l = 0) (hp : refsIn l pending = 0)
    (hd : Rc.dropAll H pending = some H') :
    H'.cell? l = H.cell? l ∧ edgeCount H' l = 0 := by
  have h := dropAll H pending (priv := (· = l))
    (IsoClosed.of_noEdge (fun k hk => hk ▸ hlt) (fun k hk => hk ▸ he)) (fun k hk => hk ▸ hp) hd l rfl
  exact ⟨h.1, h.2.trans he⟩

theorem edge_zero {H H' : Heap nc} {priv : Nat → Prop} (hp : PrivPreserved H H' priv)
    (he : ∀ l, priv l → edgeCount H l = 0) : ∀ l, priv l → edgeCount H' l = 0 :=
  fun l hl => (hp l hl).2.trans (he l hl)

end PrivPreserved

private theorem total_le_of_agree (k : Nat) (q : Nat → Prop) [DecidablePred q] :
    ∀ (cs cs' : List Cell),
      (∀ j, q j → cs'[j]? = cs[j]?) →
      (∀ j c, ¬ q j → cs[j]? = some c → fieldRefs k c = 0) →
      total (fieldRefs k) cs ≤ total (fieldRefs k) cs'
  | [], _, _, _ => Nat.zero_le _
  | c :: cs, cs', hagree, hzero => by
    have ih := total_le_of_agree k (fun j => q (j + 1)) cs cs'.tail
      (fun j hj => by
        have := hagree (j + 1) hj
        cases cs' with
        | nil => simpa using this
        | cons _ _ => simpa using this)
      (fun j c' hj hc => hzero (j + 1) c' hj (by simpa using hc))
    cases cs' with
    | nil =>
      by_cases hq : q 0
      · have := hagree 0 hq
        simp at this
      · have h0 := hzero 0 c hq rfl
        have ih' : total (fieldRefs k) cs ≤ 0 := ih
        show fieldRefs k c + total (fieldRefs k) cs ≤ 0
        omega
    | cons c' cs'' =>
      have hhead : fieldRefs k c ≤ fieldRefs k c' := by
        by_cases hq : q 0
        · have := hagree 0 hq
          simp at this
          rw [this]
          exact Nat.le_refl _
        · rw [hzero 0 c hq rfl]
          exact Nat.zero_le _
      have ih' : total (fieldRefs k) cs ≤ total (fieldRefs k) cs'' := ih
      show fieldRefs k c + total (fieldRefs k) cs ≤ fieldRefs k c' + total (fieldRefs k) cs''
      omega

private theorem total_add_le_of_agree (k : Nat) (q : Nat → Prop) [DecidablePred q] :
    ∀ (cs cs' : List Cell) (j : Nat) (c' : Cell),
      (∀ j, q j → cs'[j]? = cs[j]?) →
      (∀ j c, ¬ q j → cs[j]? = some c → fieldRefs k c = 0) →
      ¬ q j → cs'[j]? = some c' →
      total (fieldRefs k) cs + fieldRefs k c' ≤ total (fieldRefs k) cs'
  | _, [], _, _, _, _, _, h => by simp at h
  | cs, d :: cs', j, c', hagree, hzero, hj, hc' => by
    have hshift : ∀ j, q (j + 1) → cs'[j]? = cs.tail[j]? := fun j hq => by
      have := hagree (j + 1) hq
      cases cs with
      | nil => simpa using this
      | cons _ _ => simpa using this
    have hzero' : ∀ j c, ¬ q (j + 1) → cs.tail[j]? = some c → fieldRefs k c = 0 :=
      fun j c hq hc => hzero (j + 1) c hq (by
        cases cs with
        | nil => simp at hc
        | cons _ _ => simpa using hc)
    have hhead : ∀ c cs₀, cs = c :: cs₀ → fieldRefs k c ≤ fieldRefs k d := by
      intro c cs₀ hcs
      subst hcs
      by_cases hq : q 0
      · have := hagree 0 hq
        simp at this
        rw [this]
        exact Nat.le_refl _
      · rw [hzero 0 c hq rfl]
        exact Nat.zero_le _
    have htot : total (fieldRefs k) (d :: cs') = fieldRefs k d + total (fieldRefs k) cs' := rfl
    cases j with
    | zero =>
      have hd : d = c' := by simpa using hc'
      subst hd
      have hle := total_le_of_agree k (fun j => q (j + 1)) cs.tail cs' hshift hzero'
      cases cs with
      | nil =>
        have h0 : total (fieldRefs k) ([] : List Cell) = 0 := rfl
        omega
      | cons c cs₀ =>
        have hc0 := hzero 0 c hj rfl
        have hle' : total (fieldRefs k) cs₀ ≤ total (fieldRefs k) cs' := hle
        show fieldRefs k c + total (fieldRefs k) cs₀ + fieldRefs k d ≤ _
        omega
    | succ j =>
      have ih := total_add_le_of_agree k (fun j => q (j + 1)) cs.tail cs' j c' hshift hzero' hj
        (by simpa using hc')
      cases cs with
      | nil =>
        have ih' : total (fieldRefs k) ([] : List Cell) + fieldRefs k c' ≤ total (fieldRefs k) cs' := ih
        have h0 : total (fieldRefs k) ([] : List Cell) = 0 := rfl
        omega
      | cons c cs₀ =>
        have hh := hhead c cs₀ rfl
        have ih' : total (fieldRefs k) cs₀ + fieldRefs k c' ≤ total (fieldRefs k) cs' := ih
        show fieldRefs k c + total (fieldRefs k) cs₀ + fieldRefs k c' ≤ _
        omega

/-- A closed set stays closed across any step that preserves it: its cells are unchanged, and
since its incoming edge counts are unchanged too, no cell outside it gained a reference into it. -/
theorem IsoClosed.of_privPreserved {H H' : Heap nc} {p : Nat → Prop} (hc : IsoClosed H p)
    (hp : PrivPreserved H H' p) : IsoClosed H' p := by
  have hagree : ∀ j, p j → H'.cells.toList[j]? = H.cells.toList[j]? := fun j hj => by
    simpa [Heap.cell?] using (hp j hj).1
  have hzero : ∀ j c, ¬ p j → H.cells.toList[j]? = some c → ∀ k, p k → fieldRefs k c = 0 :=
    fun j c hj hcj k hk => by
      cases c with
      | dead => rfl
      | live rc m b => exact hc.2 j rc m b hj (by simpa [Heap.cell?] using hcj) k hk
  refine ⟨fun k hk => ?_, fun l rc m b hnl hcl k hk => ?_⟩
  · have hlt := hc.1 k hk
    have hk' : H'.cell? k = H.cell? k := (hp k hk).1
    have hget : H.cell? k = some (H.cells[k]'hlt) := Array.getElem?_eq_getElem hlt
    rw [hget] at hk'
    exact Proof.cell?_some hk'
  · have hle := total_add_le_of_agree k
      (fun j => j ≠ l ∧ H'.cells.toList[j]? = H.cells.toList[j]?) H.cells.toList H'.cells.toList l
      (.live rc m b) (fun _ hj => hj.2)
      (fun j c hj hcj => hzero j c (fun hpj => hj ⟨fun he => hnl (he ▸ hpj), hagree j hpj⟩) hcj k hk)
      (fun hl => hl.1 rfl) (by simpa [Heap.cell?] using hcl)
    have heq := (hp k hk).2
    simp only [edgeCount] at heq
    simp only [fieldRefs] at hle
    omega

end IxCC.Own.Plain
