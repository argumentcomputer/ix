import IxCC.Own.Plain.Proof.Owned.DeepUniq

/-! # End-to-End Soundness of `checkDeepOwned` & `checkDeepOwnedHonoured` (O2)

Proves full operational simulation and heap reclamation for programs accepted by the
deep-uniqueness ownership checker (`checkDeepOwned` and `checkDeepOwnedHonoured`):

1. **`IsoClosed` / `IsoPreserved`**: closed-subtree isolation invariant generalizing single-cell
   `PrivPreserved` to arbitrary subtrees without external incoming edges (covering both live
   reset slots and surviving `dun` roots across function calls, allocations, increments, drops,
   resets, reuses, and array operations).
2. **`DeepOwnedState` / `DeepOwnedStack` / `ResultRelDeep`**: extends `OwnedState` with
   `dun ⊆ uniq`, `DeepUniqVal` on every `dun` variable, and `IsoClosed` isolation, projecting
   to flat `OwnedState` (`toFlatOwned`) to reuse every existing `Owned/*` step theorem without
   duplication.
3. **End-to-end theorems**:
   - `checkDeepOwned_export_refines`
   - `checkDeepOwned_export_reclaims`
   - `checkDeepOwnedHonoured_export_refines`
   - `checkDeepOwnedHonoured_export_reclaims` -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)
open IxCC.Fir (Var Arg)

/-! ## Section 1: Closed-subtree isolation (`IsoClosed`, `IsoPreserved`) -/

/-- A location predicate `iso` is isolated in heap `H` when every location in `iso` is in bounds
and no live cell outside `iso` holds a reference into `iso`. -/
def IsoClosed (H : Heap nc) (iso : Nat → Prop) : Prop :=
  (∀ k, iso k → k < H.size) ∧
  (∀ l rc m b, ¬ iso l → H.cell? l = some (.live rc m b) → ∀ k, iso k → refsIn k b.fields = 0)

/-- Every location in `iso` keeps its exact cell (including exact `rc` and mode) and incoming
edge count across a heap step `before → after`. -/
def IsoPreserved (before after : Heap nc) (iso : Nat → Prop) : Prop :=
  ∀ k, iso k → after.cell? k = before.cell? k ∧ edgeCount after k = edgeCount before k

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

/-- Disjointness of a `DeepUniqVal` subtree from any distinct taken value in `Balance`. -/
theorem deepUniq_avoid_taken {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned taken rest : List RVal} {v : RVal} {strictCtor0 : Bool}
    (hb : Balance H external owned)
    (hs : SameRefs owned (taken ++ rest))
    (hd : DeepUniqVal ctors H external owned v strictCtor0)
    (hvRest : ∀ l, v = .loc l → 0 < refsIn l rest) :
    ∀ u, u ∈ taken → ∀ k, ReachFromVal H v k → u ≠ .loc k := by
  intro u hu k hr hEq
  subst hEq
  cases hr with
  | root hv =>
    have hposT : 0 < refsIn k taken := refsIn_pos hu
    have hposR : 0 < refsIn k rest := hvRest k hv
    have hsK := hs k; rw [refsIn_append] at hsK
    subst hv
    obtain ⟨_, _, _, _, hrefs⟩ := hd.1
    omega
  | @step p rc m b _ _ hcp hmk =>
    obtain ⟨bk, hck, _, _⟩ := hd.2 k (.step ‹_› hcp hmk)
    have hdynK : dynCount H k = 1 := by simp [dynCount, hck]
    have hbalK := hb k
    have hsK := hs k; rw [refsIn_append] at hsK
    have hposT : 0 < refsIn k taken := refsIn_pos hu
    have hle := refsIn_fields_le hcp k
    have hposE := refsIn_pos hmk
    omega

end IsoClosed

namespace IsoPreserved

theorem refl (H : Heap nc) (iso : Nat → Prop) : IsoPreserved H H iso :=
  fun _ _ => ⟨rfl, rfl⟩

theorem trans {H₀ H₁ H₂ : Heap nc} {iso : Nat → Prop}
    (h₁ : IsoPreserved H₀ H₁ iso) (h₂ : IsoPreserved H₁ H₂ iso) : IsoPreserved H₀ H₂ iso :=
  fun k hk => ⟨(h₂ k hk).1.trans (h₁ k hk).1, (h₂ k hk).2.trans (h₁ k hk).2⟩

theorem mono {H₀ H₁ : Heap nc} {p q : Nat → Prop} (hsub : ∀ k, p k → q k)
    (hp : IsoPreserved H₀ H₁ q) : IsoPreserved H₀ H₁ p :=
  fun k hk => hp k (hsub k hk)

theorem inc {H H' : Heap nc} {iso : Nat → Prop} {u : RVal}
    (hiso : IsoClosed H iso) (hu : ∀ k, iso k → u ≠ .loc k)
    (hi : Rc.inc H u 1 = some H') :
    IsoPreserved H H' iso ∧ IsoClosed H' iso := by
  cases u with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.inc, changeCount, Option.some.injEq] at hi
    subst hi; exact ⟨refl H iso, hiso⟩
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
          subst hi; exact ⟨refl H iso, hiso⟩
        | dyn =>
          by_cases hz : rc = 0
          · simp [Rc.inc, changeCount, hc, hz] at hi
          · rw [inc_dyn hc (by omega) 1] at hi
            cases hi
            have hl : l < H.size := Proof.cell?_some hc
            have hnl : ¬ iso l := fun h => hu l h rfl
            have hsz : (setCell H l (.live (rc + 1) .dyn b)).size = H.size := setCell_size H l _
            have hpres : IsoPreserved H (setCell H l (.live (rc + 1) .dyn b)) iso := by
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

theorem incList {H H' : Heap nc} {iso : Nat → Prop} :
    ∀ {vs : List RVal},
      IsoClosed H iso →
      (∀ u, u ∈ vs → ∀ k, iso k → u ≠ .loc k) →
      Own.Plain.incList H vs = some H' →
      IsoPreserved H H' iso ∧ IsoClosed H' iso
  | [], hiso, _, h => by
    simp only [Own.Plain.incList, Option.some.injEq] at h
    subst h; exact ⟨refl H iso, hiso⟩
  | u :: us, hiso, hav, h => by
    simp only [Own.Plain.incList] at h
    cases hi : Rc.inc H u 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      obtain ⟨hp₁, hc₁⟩ := inc hiso (hav u List.mem_cons_self) hi
      obtain ⟨hp₂, hc₂⟩ := incList hc₁ (fun z hz => hav z (List.mem_cons_of_mem _ hz)) h
      exact ⟨hp₁.trans hp₂, hc₂⟩

theorem alloc {H : Heap nc} {iso : Nat → Prop} {b : Body}
    (hiso : IsoClosed H iso) (hbf : ∀ k, iso k → refsIn k b.fields = 0) :
    IsoPreserved H (H.alloc .rc b).2 iso ∧ IsoClosed (H.alloc .rc b).2 iso := by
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

theorem releaseOne {H H' : Heap nc} {iso : Nat → Prop} {v : RVal} {ps ps' : List RVal}
    (hiso : IsoClosed H iso)
    (hv : ∀ k, iso k → v ≠ .loc k)
    (hps : ∀ u, u ∈ ps → ∀ k, iso k → u ≠ .loc k)
    (hop : Rc.releaseOne H v ps = some (H', ps')) :
    IsoPreserved H H' iso ∧ IsoClosed H' iso ∧ (∀ u, u ∈ ps' → ∀ k, iso k → u ≠ .loc k) := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨refl H iso, hiso, hps⟩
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
          exact ⟨refl H iso, hiso, hps⟩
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

theorem dropAll (H : Heap nc) (pending : List RVal) {H' : Heap nc} {iso : Nat → Prop}
    (hiso : IsoClosed H iso)
    (hp : ∀ u, u ∈ pending → ∀ k, iso k → u ≠ .loc k)
    (hd : Rc.dropAll H pending = some H') :
    IsoPreserved H H' iso ∧ IsoClosed H' iso := by
  match pending with
  | [] =>
    simp only [Rc.dropAll, Option.some.injEq] at hd
    subst hd; exact ⟨refl H iso, hiso⟩
  | v :: ps =>
    rw [Rc.dropAll] at hd
    cases hstep : Rc.releaseOne H v ps with
    | none => rw [hstep] at hd; cases hd
    | some p =>
      obtain ⟨H₁, ps₁⟩ := p
      rw [hstep] at hd
      obtain ⟨hpr₁, hcl₁, hps₁⟩ := releaseOne hiso (hp v List.mem_cons_self)
        (fun u hu => hp u (List.mem_cons_of_mem _ hu)) hstep
      have hdec := releaseOne_decreases hstep
      obtain ⟨hpr₂, hcl₂⟩ := dropAll H₁ ps₁ hcl₁ hps₁ hd
      exact ⟨hpr₁.trans hpr₂, hcl₂⟩
termination_by (mass H, pending.length)
decreasing_by
  exact hdec

theorem reuseCell {H H' : Heap nc} {iso : Nat → Prop} {s : Nat} {b : Body}
    (hiso : IsoClosed H iso) (hns : ¬ iso s)
    (hbf : ∀ k, iso k → refsIn k b.fields = 0)
    (hreuse : Rc.reuseCell H s b = some (.loc H.size, H')) :
    IsoPreserved H H' iso ∧ IsoClosed H' iso := by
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
            have hfreeIso : IsoPreserved H (setCell H s .dead) iso ∧ IsoClosed (setCell H s .dead) iso := by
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
            obtain ⟨halP, halC⟩ := alloc hfreeIso.2 hbf
            exact ⟨hfreeIso.1.trans halP, halC⟩

end IsoPreserved

/-- Transport `DeepUniqVal` across any step preserving its closed subtree `ReachFromVal H v`. -/
theorem DeepUniqVal.of_isoPreserved {ctors : List Lam.CtorInfo} {H H' : Heap nc}
    {external external' : Nat → Nat} {owned owned' : List RVal} {v : RVal} {strictCtor0 : Bool}
    (hd : DeepUniqVal ctors H external owned v strictCtor0)
    (hpres : IsoPreserved H H' (ReachFromVal H v))
    (hext' : ∀ k, ReachFromVal H v k → external' k = 0)
    (hrootRef : ∀ l, v = .loc l → refsIn l owned' = 1) :
    DeepUniqVal ctors H' external' owned' v strictCtor0 := by
  have hReachBack : ∀ k, ReachFromVal H' v k → ReachFromVal H v k := by
    intro k hr
    induction hr with
    | root hv => exact .root hv
    | @step p rc m b q _ hcp hmq ih =>
      rw [(hpres p ih).1] at hcp
      exact .step ih hcp hmq
  refine ⟨?_, ?_⟩
  · cases v with
    | lit _ | erased => trivial
    | ctor0 c => exact hd.1
    | loc l =>
      obtain ⟨b, hc, _, hedge, _⟩ := hd.1
      have hrl : ReachFromVal H (.loc l) l := .root rfl
      exact ⟨b, (hpres l hrl).1.trans hc, hext' l hrl, (hpres l hrl).2.trans hedge, hrootRef l rfl⟩
  · intro k hrk
    have hrOld := hReachBack k hrk
    obtain ⟨bk, hck, _, hleaf⟩ := hd.2 k hrOld
    exact ⟨bk, (hpres k hrOld).1.trans hck, hext' k hrOld, hleaf⟩

/-! ## Section 2: `DeepCtx` → `Ctx` projection lemmas -/

theorem natSet_contains_erase {m : Src.NatSet} {x y : Nat} :
    (m.erase x).contains y = true ↔ y ≠ x ∧ m.contains y = true := by
  simp only [Src.NatMap.contains, Src.NatMap.get?_erase]
  by_cases h : y = x
  · simp [h]
  · simp [h]

theorem deep_contains_insert {m : Src.NatSet} {x y : Nat} :
    (Src.NatSet.insert m x).contains y = true ↔ y = x ∨ m.contains y = true := by
  simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
  by_cases h : y = x
  · simp [h]
  · simp [h]

theorem isImm_clearBorrowedUniq : ∀ (Γ : Ctx) (bs : List Bool) (args : List Arg) (y : Var),
    (Γ.clearBorrowedUniq bs args).isImm y = Γ.isImm y
  | _, bs, [], _ => by cases bs <;> rfl
  | _, [], a :: _, _ => by cases a <;> rfl
  | Γ, false :: bs, a :: as, y => by
    cases a <;> exact isImm_clearBorrowedUniq Γ bs as y
  | Γ, true :: bs, .lit _ :: as, y => isImm_clearBorrowedUniq Γ bs as y
  | Γ, true :: bs, .erased :: as, y => isImm_clearBorrowedUniq Γ bs as y
  | Γ, true :: bs, .var x :: as, y => by
    unfold Ctx.clearBorrowedUniq
    cases Γ.isImm x <;> exact isImm_clearBorrowedUniq _ bs as y

theorem markImm_preserves_isImm : ∀ (Γ : Ctx) (us : List ArgUse) (args : List Arg) (y : Var),
    Γ.isImm y = true → (markImm Γ us args).isImm y = true
  | _, [], _, _, h => h
  | _, u :: _, [], _, h => by cases u <;> exact h
  | Γ, .read :: us, _ :: as, y, h => markImm_preserves_isImm Γ us as y h
  | Γ, .consume :: us, _ :: as, y, h => markImm_preserves_isImm Γ us as y h
  | Γ, .imm :: us, .lit _ :: as, y, h => markImm_preserves_isImm Γ us as y h
  | Γ, .imm :: us, .erased :: as, y, h => markImm_preserves_isImm Γ us as y h
  | Γ, .imm :: us, .var x :: as, y, h => by
    apply markImm_preserves_isImm _ us as y
    simp only [Ctx.setImmUniq, Ctx.isImm]
    exact deep_contains_insert.mpr (Or.inr h)

namespace DeepCtx

theorem take_ctx {Γ Γ' : DeepCtx} {x : Var} (h : Γ.take x = .ok Γ') :
    Γ.ctx.take x = .ok Γ'.ctx ∧
    (Γ.ctx.isImm x = true → Γ'.dun = Γ.dun) ∧
    (Γ.ctx.isImm x = false → Γ'.dun = Γ.dun.erase x) := by
  unfold take at h
  cases ht : Γ.ctx.take x with
  | error e => simp [ht, bind, Except.bind] at h
  | ok c' =>
    simp only [ht, bind, Except.bind] at h
    cases hi : Γ.ctx.isImm x with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨rfl, fun _ => rfl, (fun hf => by cases hf)⟩
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨rfl, (fun ht' => by cases ht'), fun _ => rfl⟩

theorem takeArg_ctx {Γ Γ' : DeepCtx} {a : Arg} (h : Γ.takeArg a = .ok Γ') :
    Γ.ctx.takeArg a = .ok Γ'.ctx ∧
    (∀ y, Γ'.isDun y = true → Γ.isDun y = true) := by
  cases a with
  | var x =>
    obtain ⟨ht, hi, hni⟩ := take_ctx h
    refine ⟨ht, fun y hy => ?_⟩
    cases hix : Γ.ctx.isImm x with
    | true => rw [isDun, hi hix] at hy; exact hy
    | false =>
      rw [isDun, hni hix] at hy
      exact (natSet_contains_erase.mp hy).2
  | lit _ | erased =>
    simp only [takeArg, Except.ok.injEq] at h; subst h
    exact ⟨rfl, fun _ hy => hy⟩

theorem takeVars_ctx : ∀ {Γ Γ' : DeepCtx} {xs : List Var},
    Γ.takeVars xs = .ok Γ' →
    Γ.ctx.takeVars xs = .ok Γ'.ctx ∧
    (∀ y, Γ'.isDun y = true → Γ.isDun y = true)
  | Γ, Γ', [], h => by
    simp only [takeVars, Except.ok.injEq] at h; subst h
    exact ⟨rfl, fun _ hy => hy⟩
  | Γ, Γ', x :: xs, h => by
    simp only [takeVars] at h
    cases ht : Γ.take x with
    | error _ => simp [ht, bind, Except.bind] at h
    | ok Γ₁ =>
      simp only [ht, bind, Except.bind] at h
      obtain ⟨htc, hi, hni⟩ := take_ctx ht
      obtain ⟨hrest, hsub⟩ := takeVars_ctx h
      refine ⟨by simp [Ctx.takeVars, htc, bind, Except.bind, hrest], fun y hy => ?_⟩
      have hy₁ := hsub y hy
      cases hix : Γ.ctx.isImm x with
      | true => rw [isDun, hi hix] at hy₁; exact hy₁
      | false =>
        rw [isDun, hni hix] at hy₁
        exact (natSet_contains_erase.mp hy₁).2

theorem takeArgsCheckDun_ctx : ∀ {Γ Γ' : DeepCtx} {args : List Arg} {allDun : Bool},
    Γ.takeArgsCheckDun args = .ok (Γ', allDun) →
    Γ.ctx.takeArgs args = .ok Γ'.ctx ∧
    (∀ y, Γ'.isDun y = true → Γ.isDun y = true)
  | Γ, Γ', [], allDun, h => by
    simp only [takeArgsCheckDun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hy => hy⟩
  | Γ, Γ', .var x :: as, allDun, h => by
    simp only [takeArgsCheckDun] at h
    cases ht : Γ.take x with
    | error _ => simp [ht, bind, Except.bind] at h
    | ok Γ₁ =>
      simp only [ht, bind, Except.bind] at h
      cases hr : Γ₁.takeArgsCheckDun as with
      | error _ => simp [hr] at h
      | ok p =>
        obtain ⟨Γ₂, restD⟩ := p
        simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨htc, hi, hni⟩ := take_ctx ht
        obtain ⟨hrc, hsub⟩ := takeArgsCheckDun_ctx hr
        refine ⟨by simp [Ctx.takeArgs, Ctx.takeArg, htc, bind, Except.bind, hrc], fun y hy => ?_⟩
        have hy₁ := hsub y hy
        cases hix : Γ.ctx.isImm x with
        | true => rw [isDun, hi hix] at hy₁; exact hy₁
        | false =>
          rw [isDun, hni hix] at hy₁
          exact (natSet_contains_erase.mp hy₁).2
  | Γ, Γ', .lit _ :: as, allDun, h => by
    simp only [takeArgsCheckDun] at h
    obtain ⟨hrc, hsub⟩ := takeArgsCheckDun_ctx h
    exact ⟨by simp [Ctx.takeArgs, Ctx.takeArg, bind, Except.bind, hrc], hsub⟩
  | Γ, Γ', .erased :: as, allDun, h => by
    simp only [takeArgsCheckDun] at h
    obtain ⟨hrc, hsub⟩ := takeArgsCheckDun_ctx h
    exact ⟨by simp [Ctx.takeArgs, Ctx.takeArg, bind, Except.bind, hrc], hsub⟩

theorem takeOwnedUniqDunArgs_ctx : ∀ {Γ Γ' : DeepCtx} {bs us ds : List Bool} {args : List Arg},
    Γ.takeOwnedUniqDunArgs bs us ds args = .ok Γ' →
    Γ.ctx.takeOwnedUniqueArgs bs us args = .ok Γ'.ctx ∧
    (∀ y, Γ'.isDun y = true → Γ.isDun y = true)
  | Γ, Γ', bs, _, _, [], h => by
    simp only [takeOwnedUniqDunArgs, Except.ok.injEq] at h; subst h
    exact ⟨by cases bs <;> rfl, fun _ hy => hy⟩
  | Γ, Γ', true :: bs, us, ds, a :: as, h => by
    simp only [takeOwnedUniqDunArgs] at h
    obtain ⟨hrc, hsub⟩ := takeOwnedUniqDunArgs_ctx h
    exact ⟨by cases us <;> exact hrc, hsub⟩
  | Γ, Γ', false :: bs, us, ds, a :: as, h => by
    cases a with
    | var x =>
      simp only [takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · rename_i hnu
        split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases ht : Γ.take x with
          | error _ => simp [ht, bind, Except.bind] at h
          | ok Γ₁ =>
            simp only [ht, bind, Except.bind] at h
            obtain ⟨htc, hi, hni⟩ := take_ctx ht
            obtain ⟨hrc, hsub⟩ := takeOwnedUniqDunArgs_ctx h
            refine ⟨?_, fun y hy => ?_⟩
            · cases us with
              | nil =>
                simp only [List.tail_cons, List.tail_nil] at hrc
                simp [Ctx.takeOwnedUniqueArgs, Ctx.takeArg, htc, bind, Except.bind, hrc]
              | cons u us' =>
                simp only [List.tail_cons] at hrc
                cases u with
                | false =>
                  simp [Ctx.takeOwnedUniqueArgs, Ctx.takeArg, htc, bind, Except.bind, hrc]
                | true =>
                  have huq : Γ.ctx.isUniq x = true := by
                    cases hq : Γ.ctx.isUniq x with
                    | true => rfl
                    | false => exact absurd (by simp [List.headD, hq]) hnu
                  simp [Ctx.takeOwnedUniqueArgs, huq, htc, bind, Except.bind, hrc]
            · have hy₁ := hsub y hy
              cases hix : Γ.ctx.isImm x with
              | true => rw [isDun, hi hix] at hy₁; exact hy₁
              | false =>
                rw [isDun, hni hix] at hy₁
                exact (natSet_contains_erase.mp hy₁).2
    | lit _ | erased =>
      simp only [takeOwnedUniqDunArgs] at h
      obtain ⟨hrc, hsub⟩ := takeOwnedUniqDunArgs_ctx h
      refine ⟨?_, hsub⟩
      cases us with
      | nil =>
        simp only [List.tail_cons, List.tail_nil] at hrc
        simp [Ctx.takeOwnedUniqueArgs, Ctx.takeArg, bind, Except.bind, hrc]
      | cons u us' =>
        simp only [List.tail_cons] at hrc
        cases u <;> simp [Ctx.takeOwnedUniqueArgs, Ctx.takeArg, bind, Except.bind, hrc]
  | Γ, Γ', [], us, ds, a :: as, h => by
    cases a with
    | var x =>
      simp only [takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · rename_i hnu
        split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases ht : Γ.take x with
          | error _ => simp [ht, bind, Except.bind] at h
          | ok Γ₁ =>
            simp only [ht, bind, Except.bind] at h
            obtain ⟨htc, hi, hni⟩ := take_ctx ht
            obtain ⟨hrc, hsub⟩ := takeOwnedUniqDunArgs_ctx h
            refine ⟨?_, fun y hy => ?_⟩
            · cases us with
              | nil =>
                simp only [List.tail_nil] at hrc
                simp [Ctx.takeOwnedUniqueArgs, Ctx.takeArg, htc, bind, Except.bind, hrc]
              | cons u us' =>
                simp only [List.tail_cons, List.tail_nil] at hrc
                cases u with
                | false =>
                  simp [Ctx.takeOwnedUniqueArgs, Ctx.takeArg, htc, bind, Except.bind, hrc]
                | true =>
                  have huq : Γ.ctx.isUniq x = true := by
                    cases hq : Γ.ctx.isUniq x with
                    | true => rfl
                    | false => exact absurd (by simp [List.headD, hq]) hnu
                  simp [Ctx.takeOwnedUniqueArgs, huq, htc, bind, Except.bind, hrc]
            · have hy₁ := hsub y hy
              cases hix : Γ.ctx.isImm x with
              | true => rw [isDun, hi hix] at hy₁; exact hy₁
              | false =>
                rw [isDun, hni hix] at hy₁
                exact (natSet_contains_erase.mp hy₁).2
    | lit _ | erased =>
      simp only [takeOwnedUniqDunArgs] at h
      obtain ⟨hrc, hsub⟩ := takeOwnedUniqDunArgs_ctx h
      refine ⟨?_, hsub⟩
      cases us with
      | nil =>
        simp only [List.tail_nil] at hrc
        simp [Ctx.takeOwnedUniqueArgs, Ctx.takeArg, bind, Except.bind, hrc]
      | cons u us' =>
        simp only [List.tail_cons, List.tail_nil] at hrc
        cases u <;> simp [Ctx.takeOwnedUniqueArgs, Ctx.takeArg, bind, Except.bind, hrc]

theorem clearNonImmDun_ctx (Γ : DeepCtx) :
    Γ.clearNonImmDun.ctx = Γ.ctx ∧
    (∀ y, Γ.clearNonImmDun.isDun y = true ↔ Γ.ctx.isImm y = true ∧ Γ.isDun y = true) := by
  refine ⟨rfl, fun y => ?_⟩
  simp only [clearNonImmDun, isDun, Ctx.isImm, contains_interSet, Bool.and_eq_true]

theorem clearBorrowedUniqDun_ctx : ∀ (Γ : DeepCtx) (bs : List Bool) (args : List Arg),
    (Γ.clearBorrowedUniqDun bs args).ctx = Γ.ctx.clearBorrowedUniq bs args ∧
    (∀ y, (Γ.clearBorrowedUniqDun bs args).isDun y = true → Γ.isDun y = true) ∧
    ((∃ y, (Γ.clearBorrowedUniqDun bs args).isDun y = true ∧
        (Γ.clearBorrowedUniqDun bs args).ctx.isImm y = false) →
      ∀ (i : Nat) (a : Arg), bs[i]? = some true → args[i]? = some a →
        match a with | .var z => Γ.ctx.isImm z = true | _ => True)
  | Γ, bs, [] => ⟨by cases bs <;> rfl, fun _ h => by cases bs <;> exact h, fun _ _ _ _ ha => by cases ha⟩
  | Γ, [], a :: as => ⟨by cases a <;> rfl, fun _ h => by cases a <;> exact h, fun _ _ _ hb _ => by cases hb⟩
  | Γ, false :: bs, a :: as => by
    have h1 : (Γ.clearBorrowedUniqDun (false :: bs) (a :: as)) = Γ.clearBorrowedUniqDun bs as := by
      cases a <;> rfl
    have h2 : Γ.ctx.clearBorrowedUniq (false :: bs) (a :: as) = Γ.ctx.clearBorrowedUniq bs as := by
      cases a <;> rfl
    rw [h1, h2]
    obtain ⟨hctx, hsub, hbrw⟩ := clearBorrowedUniqDun_ctx Γ bs as
    refine ⟨hctx, hsub, fun hex i a' hb ha => ?_⟩
    cases i with
    | zero => simp at hb
    | succ i' => exact hbrw hex i' a' (by simpa using hb) (by simpa using ha)
  | Γ, true :: bs, a :: as => by
    cases a with
    | lit _ | erased =>
      obtain ⟨hctx, hsub, hbrw⟩ := clearBorrowedUniqDun_ctx Γ bs as
      refine ⟨hctx, hsub, fun hex i a' hb ha => ?_⟩
      cases i with
      | zero => simp at ha; subst ha; trivial
      | succ i' => exact hbrw hex i' a' (by simpa using hb) (by simpa using ha)
    | var x =>
      cases hix : Γ.ctx.isImm x with
      | true =>
        simp only [clearBorrowedUniqDun, Ctx.clearBorrowedUniq, hix, ↓reduceIte]
        obtain ⟨hctx, hsub, hbrw⟩ := clearBorrowedUniqDun_ctx Γ bs as
        refine ⟨hctx, hsub, fun hex i a' hb ha => ?_⟩
        cases i with
        | zero => simp at ha; subst ha; exact hix
        | succ i' => exact hbrw hex i' a' (by simpa using hb) (by simpa using ha)
      | false =>
        simp only [clearBorrowedUniqDun, Ctx.clearBorrowedUniq, hix, Bool.false_eq_true, ↓reduceIte]
        let Γ₁ := (Γ.clearUniqDun x).clearNonImmDun
        have hΓ₁imm : ∀ y, Γ₁.ctx.isImm y = Γ.ctx.isImm y := fun _ => rfl
        have hΓ₁dun : ∀ y, Γ₁.isDun y = true → Γ.ctx.isImm y = true ∧ Γ.isDun y = true := by
          intro y hy
          have h1 := (clearNonImmDun_ctx (Γ.clearUniqDun x)).2 y |>.mp hy
          exact ⟨h1.1, (natSet_contains_erase.mp h1.2).2⟩
        obtain ⟨hctx, hsub, _⟩ := clearBorrowedUniqDun_ctx Γ₁ bs as
        refine ⟨hctx, fun y hy => (hΓ₁dun y (hsub y hy)).2, fun ⟨y, hyd, hyni⟩ => ?_⟩
        have himm_eq : (Γ₁.clearBorrowedUniqDun bs as).ctx.isImm y = Γ₁.ctx.isImm y := by
          rw [hctx]; exact isImm_clearBorrowedUniq Γ₁.ctx bs as y
        rw [himm_eq, hΓ₁imm] at hyni
        have := (hΓ₁dun y (hsub y hyd)).1
        rw [this] at hyni; cases hyni

theorem inc_ctx {Γ Γ' : DeepCtx} {x : Var} {n : Nat} (h : Γ.inc x n = .ok Γ') :
    Γ.ctx.inc x n = .ok Γ'.ctx ∧
    (Γ.ctx.isImm x = true → Γ'.dun = Γ.dun) ∧
    (Γ.ctx.isImm x = false → ∀ y, Γ'.isDun y = true ↔ Γ.ctx.isImm y = true ∧ Γ.isDun y = true) := by
  unfold inc at h
  cases hi : Γ.ctx.inc x n with
  | error _ => simp [hi, bind, Except.bind] at h
  | ok c' =>
    simp only [hi, bind, Except.bind] at h
    cases him : Γ.ctx.isImm x with
    | true =>
      simp only [him, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨rfl, fun _ => rfl, (fun hf => by cases hf)⟩
    | false =>
      simp only [him, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨rfl, (fun ht => by cases ht), fun _ y => ?_⟩
      simp only [isDun, Ctx.isImm, contains_interSet, Bool.and_eq_true]

theorem dec_ctx {Γ Γ' : DeepCtx} {x : Var} (h : Γ.dec x = .ok Γ') :
    Γ.ctx.dec x = .ok Γ'.ctx ∧
    (Γ.ctx.isImm x = true → Γ'.dun = Γ.dun) ∧
    (Γ.ctx.isImm x = false → Γ'.dun = Γ.dun.erase x) := by
  unfold dec at h
  cases ht : Γ.take x with
  | error _ => simp [ht, bind, Except.bind] at h
  | ok Γ₁ =>
    simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨htc, hi, hni⟩ := take_ctx ht
    exact ⟨by simp [Ctx.dec, htc, release], hi, hni⟩

theorem dropSlot_ctx {Γ Γ' : DeepCtx} {s : Nat} (h : Γ.dropSlot s = .ok Γ') :
    Γ.ctx.dropSlot s = .ok Γ'.ctx ∧ Γ'.dun = Γ.dun := by
  unfold dropSlot at h
  cases hd : Γ.ctx.dropSlot s with
  | error _ => simp [hd, bind, Except.bind] at h
  | ok c' =>
    simp only [hd, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩

theorem ensureUnique_ctx {Γ Γ' : DeepCtx} {dst src : Var}
    (hsub : ∀ y, Γ.isDun y = true → Γ.ctx.isUniq y = true)
    (h : Γ.ensureUnique dst src = .ok Γ') :
    Γ.ctx.ensureUnique dst src = .ok Γ'.ctx ∧
    (Γ.ctx.isImm src = true →
      (Γ.isDun src = true → Γ'.dun = Γ.dun.insert dst) ∧
      (Γ.isDun src = false → Γ'.dun = Γ.dun.erase dst)) ∧
    (Γ.ctx.isImm src = false → Γ'.dun = Γ.dun.erase src) := by
  unfold ensureUnique at h
  cases hk : Γ.ctx.known dst with
  | true => simp [hk, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : Γ.ctx.isImm src with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      cases hd : Γ.isDun src with
      | true =>
        simp only [hd, ↓reduceIte] at h; subst h
        have hu : Γ.ctx.isUniq src = true := hsub src hd
        exact ⟨by simp [Ctx.ensureUnique, hk, hi, hu, setImmDun, pure, Except.pure],
          fun _ => ⟨fun _ => rfl, (fun hf => by cases hf)⟩, (fun hf => by cases hf)⟩
      | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        cases hu : Γ.ctx.isUniq src with
        | true =>
          simp only [hu, ↓reduceIte] at h; subst h
          exact ⟨by simp [Ctx.ensureUnique, hk, hi, hu, pure, Except.pure],
            fun _ => ⟨(fun ht => by cases ht), fun _ => rfl⟩, (fun hf => by cases hf)⟩
        | false =>
          simp only [hu, Bool.false_eq_true, ↓reduceIte] at h; subst h
          exact ⟨by simp [Ctx.ensureUnique, hk, hi, hu, setImm, pure, Except.pure],
            fun _ => ⟨(fun ht => by cases ht), fun _ => rfl⟩, (fun hf => by cases hf)⟩
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨htc, _, hni⟩ := take_ctx ht
        refine ⟨by simp [Ctx.ensureUnique, hk, hi, htc, release, addUniqOwn, bind, Except.bind, pure, Except.pure],
          (fun ht' => by cases ht'), fun _ => hni hi⟩

theorem reuse_ctx {Γ Γ' : DeepCtx} {ctors : List Lam.CtorInfo} {x : Var} {s : Nat}
    {ctor : Fir.CtorInfo} {args : List Arg} {uniq : Bool} {known : Lam.Known}
    (h : Γ.reuse ctors x s ctor args uniq known = .ok Γ') :
    Γ.ctx.reuse ctors x s ctor args uniq known = .ok Γ'.ctx ∧
    ∃ cls slotUniq Γ₂ allDun,
      Γ.ctx.rset.get? s = some (cls, slotUniq) ∧
      ({ Γ with ctx := { Γ.ctx with rset := Γ.ctx.rset.erase s } } : DeepCtx).takeArgsCheckDun args =
        .ok (Γ₂, allDun) ∧
      Γ' = (if slotUniq && allDun then Γ₂.addDunOwn x else Γ₂.addUniqOwn x) := by
  unfold reuse at h
  cases hk : Γ.ctx.known x with
  | true => simp [hk, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hct : (Fir.CtorInfo.ofKey ctors ctor.key == some ctor) with
    | false => simp [hct, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | true =>
      simp only [hct, ↓reduceIte] at h
      cases hnat : (known.natZero == some ctor.key || known.natSucc == some ctor.key) with
      | true => simp [hnat, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | false =>
        simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
        cases hvc : Ctx.validReuseCtor ctor with
        | none => simp [hvc, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
        | some cls =>
          simp only [hvc] at h
          cases halen : (args.length == ctor.arity) with
          | false => simp [halen, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          | true =>
            simp only [halen, ↓reduceIte] at h
            cases hrs : Γ.ctx.rset.get? s with
            | none => simp [hrs, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
            | some p =>
              obtain ⟨slotCls, slotUniq⟩ := p
              simp only [hrs] at h
              cases hcm : (slotCls == cls) with
              | false => simp [hcm, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              | true =>
                simp only [hcm, ↓reduceIte] at h
                cases huq : (uniq && !slotUniq) with
                | true => simp [huq, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                | false =>
                  simp only [huq, Bool.false_eq_true, ↓reduceIte] at h
                  cases ht : ({ Γ with ctx := { Γ.ctx with rset := Γ.ctx.rset.erase s } } : DeepCtx).takeArgsCheckDun args with
                  | error _ => simp [ht, bind, Except.bind] at h
                  | ok q =>
                    obtain ⟨Γ₂, allDun⟩ := q
                    simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
                    subst h
                    obtain ⟨htc, _⟩ := takeArgsCheckDun_ctx ht
                    have hctxEq : (if slotUniq && allDun then Γ₂.addDunOwn x else Γ₂.addUniqOwn x).ctx =
                        Γ₂.ctx.addUniqOwn x := by
                      cases (slotUniq && allDun) <;> rfl
                    have hclEq : slotCls = cls := eq_of_beq hcm
                    subst hclEq
                    refine ⟨?_, slotCls, slotUniq, Γ₂, allDun, rfl, rfl, rfl⟩
                    rw [hctxEq]
                    unfold Ctx.reuse
                    simp only [hk, Bool.false_eq_true, ↓reduceIte, hct,
                      hnat, hvc, halen, hrs, hcm, huq, bind, Except.bind]
                    change (({ Γ.ctx with rset := Γ.ctx.rset.erase s } : Ctx).takeArgs args >>= fun Γ₂ => Except.ok (Γ₂.addUniqOwn x)) = _
                    rw [htc]; rfl

theorem promoteResetFieldsDun_false_ctx :
    ∀ (Γ0 : DeepCtx) (x : Var) (key : Key.CtorKey) (j : Nat) (fields : List (Option Var))
      (Γc Γ₂ : DeepCtx),
      promoteResetFieldsDun Γ0 x key false j fields Γc = .ok Γ₂ →
      Ctx.promoteResetFields Γ0.ctx x key j fields Γc.ctx = .ok Γ₂.ctx ∧
      (∀ y, Γ₂.isDun y = true → Γc.isDun y = true ∧
        (Γc.ctx.isImm y = false → Γ₂.ctx.tokens y = Γc.ctx.tokens y))
  | _, _, _, _, [], Γc, Γ₂, h => by
    simp only [promoteResetFieldsDun, Except.ok.injEq] at h; subst h
    exact ⟨rfl, fun _ hy => ⟨hy, fun _ => rfl⟩⟩
  | Γ0, x, key, j, none :: rest, Γc, Γ₂, h =>
    promoteResetFieldsDun_false_ctx Γ0 x key (j + 1) rest Γc Γ₂ h
  | Γ0, x, key, j, some v :: rest, Γc, Γ₂, h => by
    simp only [promoteResetFieldsDun] at h
    cases hvx : (v == x) with
    | true => simp [hvx, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hvx, Bool.false_eq_true, ↓reduceIte] at h
      cases hp : (Γ0.ctx.projOf.get? v == some (x, key, j)) with
      | false => simp [hp, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hp, ↓reduceIte] at h
        cases hav : Γ0.ctx.avail v with
        | false => simp [hav, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | true =>
          simp only [hav, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h
          let Γ1 : DeepCtx :=
            if Γc.ctx.isImm v then Γc
            else
              { ctx := ({ Γc.ctx with brw := Γc.ctx.brw.erase v, uniq := Γc.ctx.uniq.erase v }.addOwn v 1)
                dun := Γc.dun.erase v }
          obtain ⟨hrest, hsub⟩ := promoteResetFieldsDun_false_ctx Γ0 x key (j + 1) rest Γ1 Γ₂ h
          have hc1 : Γ1.ctx =
              (if Γc.ctx.isImm v then Γc.ctx
               else ({ Γc.ctx with brw := Γc.ctx.brw.erase v, uniq := Γc.ctx.uniq.erase v }.addOwn v 1)) := by
            cases hv : Γc.ctx.isImm v <;> simp [Γ1, hv]
          refine ⟨by
            simp only [Ctx.promoteResetFields, hvx, Bool.false_eq_true, ↓reduceIte, hp, hav]
            rw [← hc1]; exact hrest, fun y hy => ?_⟩
          obtain ⟨hy1, htok1⟩ := hsub y hy
          cases hiv : Γc.ctx.isImm v with
          | true =>
            simp only [Γ1, hiv, ↓reduceIte] at hy1 htok1
            exact ⟨hy1, htok1⟩
          | false =>
            simp only [Γ1, hiv, Bool.false_eq_true, ↓reduceIte, isDun] at hy1 htok1
            obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp hy1
            refine ⟨hyd, fun hni => ?_⟩
            have hni1 : ({ Γc.ctx with brw := Γc.ctx.brw.erase v, uniq := Γc.ctx.uniq.erase v }.addOwn v 1).isImm y = false := hni
            have htok_eq : ({ Γc.ctx with brw := Γc.ctx.brw.erase v, uniq := Γc.ctx.uniq.erase v }.addOwn v 1).tokens y =
                Γc.ctx.tokens y := by
              simp [Ctx.tokens_eq, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyne]
            exact (htok1 hni1).trans htok_eq

theorem reset_not_dun_ctx {Γ Γ' : DeepCtx} {ctors : List Lam.CtorInfo} {s : Nat} {x : Var}
    {ctor : Fir.CtorInfo} {fields : List (Option Var)} {uniq : Bool} {known : Lam.Known}
    (hnd : Γ.isDun x = false)
    (h : Γ.reset ctors s x ctor fields uniq known = .ok Γ') :
    Γ.ctx.reset ctors s x ctor fields uniq known = .ok Γ'.ctx ∧
    (∀ y, Γ'.isDun y = true → Γ.isDun y = true ∧ y ≠ x ∧
      (Γ.ctx.isImm y = false → Γ'.ctx.tokens y = Γ.ctx.tokens y)) := by
  unfold reset at h
  cases hct : (Fir.CtorInfo.ofKey ctors ctor.key == some ctor) with
  | false => simp [hct, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hct, ↓reduceIte] at h
    cases hnat : (known.natZero == some ctor.key || known.natSucc == some ctor.key) with
    | true => simp [hnat, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | false =>
      simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
      cases hvc : Ctx.validReuseCtor ctor with
      | none => simp [hvc, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      | some cls =>
        simp only [hvc] at h
        cases hs : Γ.ctx.rset.contains s with
        | true => simp [hs, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
          cases hco : (Γ.ctx.ctorOf.get? x == some ctor.key) with
          | false => simp [hco, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          | true =>
            simp only [hco, ↓reduceIte] at h
            cases hfl : (fields.length == ctor.arity) with
            | false => simp [hfl, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            | true =>
              simp only [hfl, ↓reduceIte] at h
              cases him : Γ.ctx.isImm x with
              | true => simp [him, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              | false =>
                simp only [him, Bool.false_eq_true, ↓reduceIte] at h
                cases huq : (uniq && !Γ.ctx.isUniq x) with
                | true => simp [huq, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                | false =>
                  simp only [huq, Bool.false_eq_true, ↓reduceIte, hnd] at h
                  cases ht : Γ.take x with
                  | error _ => simp [ht, bind, Except.bind] at h
                  | ok Γ₁ =>
                    simp only [ht, bind, Except.bind] at h
                    cases hp : promoteResetFieldsDun Γ x ctor.key false 0 fields Γ₁ with
                    | error _ => simp [hp] at h
                    | ok Γ₂ =>
                      simp only [hp, pure, Except.pure, Except.ok.injEq] at h
                      subst h
                      obtain ⟨htc, _, hni⟩ := take_ctx ht
                      obtain ⟨hpc, hsub⟩ := promoteResetFieldsDun_false_ctx Γ x ctor.key 0 fields Γ₁ Γ₂ hp
                      have hwk := Ctx.take_weaker htc
                      refine ⟨by simp [Ctx.reset, hct, hnat, hvc, hs, hco, hfl, him, huq, htc, hpc,
                        bind, Except.bind, pure, Except.pure, release], fun y hy => ?_⟩
                      obtain ⟨hy1, htok2⟩ := hsub y hy
                      rw [isDun, hni him] at hy1
                      obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp hy1
                      refine ⟨hyd, hyne, fun hniy => ?_⟩
                      have hniy1 : Γ₁.ctx.isImm y = false := by rw [hwk.isImm y]; exact hniy
                      have htok1 : Γ₁.ctx.tokens y = Γ.ctx.tokens y := by
                        rcases Ctx.take_ok htc with ⟨hi', _⟩ | ⟨_, n, _, hupd⟩
                        · rw [hi'] at him; cases him
                        · rw [hupd]; simp [Ctx.tokens_eq, Src.NatMap.get?_insert_ne _ _ hyne]
                      exact (htok2 hniy1).trans htok1

theorem markImmDun_ctx : ∀ (Γ : DeepCtx) (us : List ArgUse) (args : List Arg),
    (markImmDun Γ us args).ctx = markImm Γ.ctx us args ∧
    (∀ y, (markImmDun Γ us args).isDun y = true →
      Γ.isDun y = true ∨ (markImmDun Γ us args).ctx.isImm y = true)
  | Γ, .imm :: us, .var x :: as => by
    obtain ⟨hctx, hsub⟩ := markImmDun_ctx (Γ.setImmDun x) us as
    refine ⟨hctx, fun y hy => ?_⟩
    rcases hsub y hy with h1 | him
    · by_cases hyx : y = x
      · subst hyx
        right
        simp only [markImmDun]
        rw [hctx]
        have him0 : (Γ.setImmDun y).ctx.isImm y = true := by
          simp only [setImmDun, Ctx.setImmUniq, Ctx.isImm]
          exact deep_contains_insert.mpr (Or.inl rfl)
        exact markImm_preserves_isImm _ us as y him0
      · left
        simp only [setImmDun, isDun] at h1
        rcases deep_contains_insert.mp h1 with heq | h1'
        · exact absurd heq hyx
        · exact h1'
    · exact Or.inr him
  | Γ, .imm :: us, .lit _ :: as => markImmDun_ctx Γ us as
  | Γ, .imm :: us, .erased :: as => markImmDun_ctx Γ us as
  | Γ, .read :: us, _ :: as => markImmDun_ctx Γ us as
  | Γ, .consume :: us, _ :: as => markImmDun_ctx Γ us as
  | Γ, [], _ => ⟨rfl, fun _ h => Or.inl h⟩
  | Γ, u :: _, [] => by cases u <;> exact ⟨rfl, fun _ h => Or.inl h⟩

theorem takeConsumedDun_ctx : ∀ (Γ : DeepCtx) (us : List ArgUse) (args : List Arg)
    (Γ' : DeepCtx) (allD : Bool),
    takeConsumedDun Γ us args = .ok (Γ', allD) →
    takeConsumed Γ.ctx us args = .ok Γ'.ctx ∧
    (∀ y, Γ'.isDun y = true → Γ.isDun y = true)
  | Γ, .consume :: us, .var x :: as, Γ', allD, h => by
    simp only [takeConsumedDun] at h
    cases ht : Γ.take x with
    | error _ => simp [ht, bind, Except.bind] at h
    | ok Γ₁ =>
      simp only [ht, bind, Except.bind] at h
      cases hr : takeConsumedDun Γ₁ us as with
      | error _ => simp [hr] at h
      | ok p =>
        obtain ⟨Γ₂, rd⟩ := p
        simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨htc, hi, hni⟩ := take_ctx ht
        obtain ⟨hrc, hsub⟩ := takeConsumedDun_ctx Γ₁ us as Γ₂ rd hr
        refine ⟨by simp [takeConsumed, htc, bind, Except.bind, hrc], fun y hy => ?_⟩
        have hy₁ := hsub y hy
        cases hix : Γ.ctx.isImm x with
        | true => rw [isDun, hi hix] at hy₁; exact hy₁
        | false =>
          rw [isDun, hni hix] at hy₁
          exact (natSet_contains_erase.mp hy₁).2
  | Γ, .consume :: us, .lit _ :: as, Γ', allD, h => takeConsumedDun_ctx Γ us as Γ' allD h
  | Γ, .consume :: us, .erased :: as, Γ', allD, h => takeConsumedDun_ctx Γ us as Γ' allD h
  | Γ, .read :: us, _ :: as, Γ', allD, h => takeConsumedDun_ctx Γ us as Γ' allD h
  | Γ, .imm :: us, _ :: as, Γ', allD, h => takeConsumedDun_ctx Γ us as Γ' allD h
  | Γ, [], _, Γ', allD, h => by
    simp only [takeConsumedDun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hy => hy⟩
  | Γ, u :: _, [], Γ', allD, h => by
    cases u <;> simp only [takeConsumedDun, Except.ok.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> exact ⟨rfl, fun _ hy => hy⟩

theorem primStepDeep_ctx {Γ Γ' : DeepCtx} {op : Lam.Prim} {sig : PrimSig} {x : Var}
    {args : List Arg} (h : primStepDeep Γ op sig x args = .ok Γ') :
    primStep Γ.ctx sig x args = .ok Γ'.ctx ∧
    ∃ Γ₁ allCD,
      Γ.ctx.needArgs args = .ok () ∧
      takeConsumedDun Γ sig.args args = .ok (Γ₁, allCD) ∧
      checkRead Γ₁.ctx sig.args args = .ok () ∧
      let Γ₂ := markImmDun Γ₁ sig.args args
      let Γ₃a := if sig.release then Γ₂.release else Γ₂
      let Γ₃ := match op with
        | .arr aop => if arrOpMayShareRead aop then Γ₃a.clearNonImmDun else Γ₃a
        | _ => Γ₃a
      Γ' = match sig.result with
        | .imm => Γ₃.setImmDun x
        | .fresh true =>
          let isD := match op with
            | .arr aop => arrResultIsDun Γ aop args allCD
            | _ => false
          if isD then Γ₃.addDunOwn x else Γ₃.addUniqOwn x
        | .fresh false => Γ₃.addOwn x 1
        | .borrowed _ => Γ₃.setBorrow x := by
  unfold primStepDeep at h
  cases hn : Γ.ctx.needArgs args with
  | error _ => simp [hn, bind, Except.bind] at h
  | ok u =>
    cases u
    simp only [hn, bind, Except.bind] at h
    cases ht : takeConsumedDun Γ sig.args args with
    | error _ => simp [ht] at h
    | ok p =>
      obtain ⟨Γ₁, allCD⟩ := p
      simp only [ht] at h
      cases hcr : checkRead Γ₁.ctx sig.args args with
      | error _ => simp [hcr] at h
      | ok u2 =>
        cases u2
        simp only [hcr] at h
        have hEq : Γ' = match sig.result with
            | .imm =>
              (match op with
                | .arr aop =>
                  if arrOpMayShareRead aop then
                    (if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args).clearNonImmDun
                  else if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args
                | _ => if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args).setImmDun x
            | .fresh true =>
              let Γ₃ := match op with
                | .arr aop =>
                  if arrOpMayShareRead aop then
                    (if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args).clearNonImmDun
                  else if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args
                | _ => if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args
              let isD := match op with
                | .arr aop => arrResultIsDun Γ aop args allCD
                | _ => false
              if isD then Γ₃.addDunOwn x else Γ₃.addUniqOwn x
            | .fresh false =>
              (match op with
                | .arr aop =>
                  if arrOpMayShareRead aop then
                    (if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args).clearNonImmDun
                  else if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args
                | _ => if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args).addOwn x 1
            | .borrowed _ =>
              (match op with
                | .arr aop =>
                  if arrOpMayShareRead aop then
                    (if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args).clearNonImmDun
                  else if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args
                | _ => if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args).setBorrow x := by
          cases hres : sig.result with
          | imm => simp only [hres, pure, Except.pure, Except.ok.injEq] at h; exact h.symm
          | fresh u =>
            cases u <;> (simp only [hres, pure, Except.pure, Except.ok.injEq] at h; exact h.symm)
          | borrowed _ => simp only [hres, pure, Except.pure, Except.ok.injEq] at h; exact h.symm
        obtain ⟨htc, _⟩ := takeConsumedDun_ctx Γ sig.args args Γ₁ allCD ht
        obtain ⟨hmc, _⟩ := markImmDun_ctx Γ₁ sig.args args
        have h3ctx : (match op with
            | .arr aop =>
              if arrOpMayShareRead aop then
                (if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args).clearNonImmDun
              else if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args
            | _ => if sig.release then (markImmDun Γ₁ sig.args args).release else markImmDun Γ₁ sig.args args).ctx =
            (if sig.release then (markImm Γ₁.ctx sig.args args).release else markImm Γ₁.ctx sig.args args) := by
          cases op with
          | arr aop =>
            cases ha : arrOpMayShareRead aop <;> cases sig.release <;> simp [ha, clearNonImmDun, release, hmc]
          | _ =>
            cases sig.release <;> simp [release, hmc]
        refine ⟨?_, Γ₁, allCD, rfl, rfl, hcr, hEq⟩
        rw [hEq]
        unfold primStep
        simp only [hn, htc, hcr, bind, Except.bind, pure, Except.pure]
        cases sig.result with
        | imm => simp [setImmDun, h3ctx]
        | fresh u =>
          cases u with
          | false => simp [addOwn, h3ctx]
          | true =>
            cases op with
            | arr aop =>
              cases hd : Γ.arrResultIsDun aop args allCD <;> simp [hd, addDunOwn, addUniqOwn, h3ctx]
            | _ => simp [addUniqOwn, h3ctx]
        | borrowed _ => simp [setBorrow, h3ctx]

theorem bindStepDeep_ctx {Γ Γ' : DeepCtx} {x : Var} {r : Fir.Rhs}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {ctors : List Lam.CtorInfo} {natCells : Bool}
    (hsub : ∀ y, Γ.isDun y = true → Γ.ctx.isUniq y = true)
    (h : bindStepDeep Γ x r borrows uniqs duns ctors natCells = .ok Γ') :
    bindStep Γ.ctx x r borrows uniqs ctors natCells = .ok Γ'.ctx := by
  cases r with
  | prim op args =>
    exact (primStepDeep_ctx h).1
  | arg a =>
    cases a with
    | var y =>
      simp only [bindStepDeep] at h
      cases hi : Γ.ctx.isImm y with
      | true =>
        simp only [hi, ↓reduceIte, Except.ok.injEq] at h
        rw [← h]
        cases hd : Γ.isDun y with
        | true =>
          have hu := hsub y hd
          simp [bindStep, bindCtx, hi, hu, setImmDun]
        | false =>
          cases hu : Γ.ctx.isUniq y <;> simp [bindStep, bindCtx, hi, hu, setImm]
      | false =>
        simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
        cases hpb : (Γ.ctx.tokens y == 0 && Γ.ctx.isPbrw y) with
        | true =>
          simp only [hpb, ↓reduceIte, Except.ok.injEq] at h; rw [← h]
          simp [bindStep, bindCtx, hi, hpb, setPbrw]
        | false =>
          simp only [hpb, Bool.false_eq_true, ↓reduceIte] at h
          cases ht : Γ.take y with
          | error _ => simp [ht, bind, Except.bind] at h
          | ok Γ₁ =>
            simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
            rw [← h]
            obtain ⟨htc, _, _⟩ := take_ctx ht
            simp only [bindStep, bindCtx, hi, Bool.false_eq_true, ↓reduceIte, hpb, htc,
              bind, Except.bind, pure, Except.pure, Except.ok.injEq]
            cases hd : (Γ.isDun y && (Γ.ctx.tokens y == 1)) with
            | true =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hd
              have hu : (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1)) = true := by
                simp [hsub y hd.1, hd.2]
              simp only [↓reduceIte, hu, addDunOwn]
            | false =>
              cases hu : (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1)) with
              | true => simp only [Bool.false_eq_true, ↓reduceIte, addUniqOwn]
              | false => simp only [Bool.false_eq_true, ↓reduceIte, addOwn]
    | lit _ | erased =>
      simp only [bindStepDeep, Except.ok.injEq] at h; rw [← h]
      simp [bindStep, bindCtx, setImmDun]
  | ctor c args =>
    simp only [bindStepDeep] at h
    cases ha : (c.arity == 0) with
    | true =>
      simp only [ha, ↓reduceIte, Except.ok.injEq] at h; rw [← h]
      simp only [bindStep, bindCtx, ha, ↓reduceIte, Except.ok.injEq]
      cases ctor0Valid ctors c <;> simp [setImmDun, setImm]
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.takeArgsCheckDun args with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok p =>
        obtain ⟨Γ₁, allD⟩ := p
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        obtain ⟨htc, _⟩ := takeArgsCheckDun_ctx ht
        simp only [bindStep, bindCtx, ha, Bool.false_eq_true, ↓reduceIte, htc,
          bind, Except.bind, pure, Except.pure, Except.ok.injEq]
        cases allD <;> simp [addDunOwn, addUniqOwn]
  | call f args =>
    simp only [bindStepDeep] at h
    cases ht : Γ.takeOwnedUniqDunArgs (borrows.getD f []) (uniqs.getD f ([], false)).1
        (duns.getD f ([], false)).1 args with
    | error _ => simp [ht, bind, Except.bind] at h
    | ok Γ₁ =>
      simp only [ht, bind, Except.bind] at h
      cases hcb : Γ₁.ctx.checkCallBorrowed (borrows.getD f []) args with
      | error _ => simp [hcb] at h
      | ok u =>
        cases u
        simp only [hcb, pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        obtain ⟨htc, _⟩ := takeOwnedUniqDunArgs_ctx ht
        obtain ⟨hbc, _, _⟩ := clearBorrowedUniqDun_ctx Γ₁ (borrows.getD f []) args
        simp only [bindStep, bindCtx, htc, hcb, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
        cases (uniqs.getD f ([], false)).2 <;> cases (duns.getD f ([], false)).2 <;>
          simp [addDunOwn, addUniqOwn, addOwn, release, hbc]
  | proj y key idx =>
    simp only [bindStepDeep] at h
    cases hn : Γ.ctx.need y "projected" with
    | error _ => simp [hn, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      rw [← h]
      simp only [bindStep, bindCtx, hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
      cases Γ.ctx.isImm y <;> cases Γ.ctx.isPbrw y <;> simp [setImmDun, setPbrw, setBorrow, setProj]

end DeepCtx

/-! ## Section 3: `ResultRelDeep`, `DeepOwnedEntry`, `DeepOwnedStack`, and `DeepOwnedState` -/

/-- Deep-uniqueness strengthened result relation: extends `ResultRelFull` with closed-subtree
isolation (`IsoClosed`/`IsoPreserved`) and `DeepUniqVal` return guarantees. -/
inductive ResultRelDeep (before : Heap nc) (external : Nat → Nat) (iso : Nat → Prop)
    (ctors : List Lam.CtorInfo) (retUniq retDun : Bool) (strictCtor0 : Bool := true) :
    Result Fir.Val → Result (RVal × Heap nc) → Prop
  | ok {w : Fir.Val} {v : RVal} {after : Heap nc}
      (den : Proof.Den after v w)
      (balance : Balance after external [v])
      (preserve : ExternalPreserved before after external)
      (reach : ReachablePreserved before after external)
      (isoPres : IsoPreserved before after iso)
      (isoClosed : IsoClosed after iso)
      (retNoIso : ∀ k, iso k → v ≠ .loc k)
      (retU : retUniq = true → UniqVal ctors after external [v] v strictCtor0)
      (retD : retDun = true → DeepUniqVal ctors after external [v] v strictCtor0) :
      ResultRelDeep before external iso ctors retUniq retDun strictCtor0 (.ok w) (.ok (v, after))
  | timeout : ResultRelDeep before external iso ctors retUniq retDun strictCtor0 .timeout .timeout
  | trap : ResultRelDeep before external iso ctors retUniq retDun strictCtor0 .trap .trap
  | resource (r : Sem.Resource) :
      ResultRelDeep before external iso ctors retUniq retDun strictCtor0 (.resource r) (.resource r)
  | stuck {target : Result (RVal × Heap nc)} :
      ResultRelDeep before external iso ctors retUniq retDun strictCtor0 .stuck target

namespace ResultRelDeep

theorem toResultRel {before : Heap nc} {external : Nat → Nat} {iso : Nat → Prop}
    {ctors : List Lam.CtorInfo} {retUniq retDun strictCtor0 : Bool}
    {source : Result Fir.Val} {target : Result (RVal × Heap nc)}
    (h : ResultRelDeep before external iso ctors retUniq retDun strictCtor0 source target) :
    ResultRel before external source target := by
  cases h with
  | ok hd hb hp hr _ _ _ _ _ => exact .ok hd hb hp hr
  | timeout => exact .timeout
  | trap => exact .trap
  | resource r => exact .resource r
  | stuck => exact .stuck

theorem preheap {H₀ H₁ : Heap nc} {external : Nat → Nat} {iso : Nat → Prop}
    {ctors : List Lam.CtorInfo} {retUniq retDun strictCtor0 : Bool}
    {source : Result Fir.Val} {target : Result (RVal × Heap nc)}
    (h : ResultRelDeep H₁ external iso ctors retUniq retDun strictCtor0 source target)
    (hr : ReachablePreserved H₀ H₁ external) (hi : IsoPreserved H₀ H₁ iso) :
    ResultRelDeep H₀ external iso ctors retUniq retDun strictCtor0 source target := by
  cases h with
  | ok hd hb hp hreach hisoP hisoC hret hru hrd =>
    exact .ok hd hb (fun root w he hd' => hp root w he (hr.externalPreserved root w he hd'))
      (hr.trans hreach) (hi.trans hisoP) hisoC hret hru hrd
  | timeout => exact .timeout
  | trap => exact .trap
  | resource r => exact .resource r
  | stuck => exact .stuck

theorem later {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop}
    {ctors : List Lam.CtorInfo} {retUniq retDun strictCtor0 : Bool}
    {k : Nat} {f : Nat → Result Fir.Val} {g : Nat → Result (RVal × Heap nc)}
    (h : ∀ j, j < k → ResultRelDeep H external iso ctors retUniq retDun strictCtor0 (f j) (g j)) :
    ResultRelDeep H external iso ctors retUniq retDun strictCtor0
      (match k with | 0 => .timeout | j + 1 => f j)
      (match k with | 0 => .timeout | j + 1 => g j) := by
  cases k with
  | zero => exact .timeout
  | succ j => exact h j (Nat.lt_succ_self j)

theorem weakenRet {H : Heap nc} {external : Nat → Nat} {iso : Nat → Prop}
    {ctors : List Lam.CtorInfo} {ru₁ ru₂ rd₁ rd₂ strictCtor0 : Bool}
    {s : Result Fir.Val} {t : Result (RVal × Heap nc)}
    (h : ResultRelDeep H external iso ctors ru₁ rd₁ strictCtor0 s t)
    (hu : ru₂ = true → ru₁ = true) (hd : rd₂ = true → rd₁ = true) :
    ResultRelDeep H external iso ctors ru₂ rd₂ strictCtor0 s t := by
  cases h with
  | ok hd' hb hp hr hiP hiC hret hru hrd =>
    exact .ok hd' hb hp hr hiP hiC hret (fun h' => hru (hu h')) (fun h' => hrd (hd h'))
  | timeout => exact .timeout
  | trap => exact .trap
  | resource r => exact .resource r
  | stuck => exact .stuck

theorem bind_frame {H : Heap nc} {external : Nat → Nat} {held : List RVal}
    {iso isoC : Nat → Prop} {ctors : List Lam.CtorInfo}
    {ru₁ rd₁ ru₂ rd₂ strictCtor0 : Bool}
    {sf : Result Fir.Val} {so : Result (RVal × Heap nc)}
    {kf : Fir.Val → Result Fir.Val} {ko : RVal × Heap nc → Result (RVal × Heap nc)}
    (hsub : ∀ k, iso k → isoC k)
    (h1 : ResultRelDeep H (holdRoots external held) isoC ctors ru₁ rd₁ strictCtor0 sf so)
    (h2 : ∀ w v H', Proof.Den H' v w → Balance H' (holdRoots external held) [v] →
      ExternalPreserved H H' (holdRoots external held) →
      ReachablePreserved H H' (holdRoots external held) →
      IsoPreserved H H' isoC → IsoClosed H' isoC →
      (∀ k, isoC k → v ≠ .loc k) →
      (ru₁ = true → UniqVal ctors H' (holdRoots external held) [v] v strictCtor0) →
      (rd₁ = true → DeepUniqVal ctors H' (holdRoots external held) [v] v strictCtor0) →
      ResultRelDeep H' external iso ctors ru₂ rd₂ strictCtor0 (kf w) (ko (v, H'))) :
    ResultRelDeep H external iso ctors ru₂ rd₂ strictCtor0 (sf.bind kf) (so.bind ko) := by
  cases h1 with
  | ok hd hb hp hr hiP hiC hret hru hrd =>
    exact (h2 _ _ _ hd hb hp hr hiP hiC hret hru hrd).preheap hr.of_holdRoots (hiP.mono hsub)
  | timeout => exact .timeout
  | trap => exact .trap
  | resource r => exact .resource r
  | stuck => exact .stuck

end ResultRelDeep

/-- Saved join entry checked under `checkDeepCode`. -/
structure DeepOwnedEntry (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (retUniq retDun : Bool) (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (Δ Δd : JCtx) (pbrw : Src.NatSet) (Γd : DeepCtx)
    (lexd captured : List Var) (older : List Fir.JEntry) (ef : Fir.JEntry) (eo : JEntry)
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) (strictCtor0 : Bool := true) : Prop where
  id : eo.id = ef.id
  charged : eo.charged = ef.charged
  params : eo.params = ef.params
  isRec : eo.isRec = ef.isRec
  erases : eraseCode eo.body = ef.body
  typed : checkDeepCode (if ef.isRec then Δd.insert ef.id captured else Δd)
    (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body
    borrows uniqs duns retUniq retDun ctors known jUniqs jDuns strictCtor0 nc = .ok ()
  imm : ∀ x, Γd.ctx.isImm x = true → ∃ v w, eo.env.get? x = some v ∧ ef.env.get? x = some w ∧
    ImmVal v ∧ (Γd.ctx.isUniq x = true → ImmUniq ctors v strictCtor0) ∧
    (Γd.isDun x = true → Γd.ctx.isUniq x = true ∧ ImmUniq ctors v strictCtor0) ∧
    ∀ H : Heap nc, Proof.Den H v w
  immIn : ∀ x, Γd.ctx.isImm x = true → x ∈ lexd
  pbrwIn : ∀ x, Γd.ctx.isPbrw x = true → x ∈ lexd
  pbrwSub : ∀ x, Γd.ctx.isPbrw x = true → pbrw.contains x = true
  sub : ∀ c, c ∈ captured → c ∈ lexd
  nodup : captured.Nodup
  here : Δ.get? ef.id = some captured
  agree : ∀ e, e ∈ older → Δd.get? e.id = Δ.get? e.id
  fresh : ∀ e, e ∈ older → e.id ≠ ef.id

/-- Join stack for `DeepOwnedState`. -/
inductive DeepOwnedStack (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (retUniq retDun : Bool) (ctors : List Lam.CtorInfo) (known : Lam.Known) (Δ : JCtx)
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) (strictCtor0 : Bool := true) :
    Src.NatSet → Fir.Env → Own.Env → List Var → Joins → List Fir.JEntry → List JEntry → Prop
  | nil (pbrw : Src.NatSet) (ρf : Fir.Env) (ρo : Own.Env) (live : List Var) :
      DeepOwnedStack borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
        pbrw ρf ρo live [] [] []
  | cons {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live lexd captured : List Var}
      {older : Joins} {Δd : JCtx} {Γd : DeepCtx} {ef : Fir.JEntry} {eo : JEntry}
      {jf : List Fir.JEntry} {jo : List JEntry}
      (entry : DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors known
        Δ Δd pbrw Γd lexd captured jf ef eo jUniqs jDuns strictCtor0)
      (oview : CaptureView eo.env ρo lexd live)
      (fview : ∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x)
      (tail : DeepOwnedStack borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
        Γd.ctx.pbrw ef.env eo.env lexd older jf jo) :
      DeepOwnedStack borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
        pbrw ρf ρo live ((ef.id, lexd) :: older) (ef :: jf) (eo :: jo)

namespace DeepOwnedStack

theorem bind {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {pbrw : Src.NatSet}
    {ρf : Fir.Env} {ρo : Own.Env} {live : List Var} {lex : Joins}
    {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo)
    (x : Var) (v : RVal) (w : Fir.Val) (hx : x ∉ live) :
    DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw (ρf.insert x w) (ρo.insert x v) (live ++ [x]) lex Jf Jo := by
  cases h with
  | nil => exact .nil _ _ _ _
  | cons entry oview fview tail =>
    refine .cons entry (oview.bind x v hx) (fun y hy => ?_) tail
    have hne : y ≠ x := fun he => hx (he ▸ oview.order.subset hy)
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact fview y hy

theorem mono_pbrw {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {pbrw pbrw' : Src.NatSet}
    {ρf : Fir.Env} {ρo : Own.Env} {live : List Var} {lex : Joins}
    {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo)
    (hsub : ∀ x, pbrw.contains x = true → pbrw'.contains x = true) :
    DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw' ρf ρo live lex Jf Jo := by
  cases h with
  | nil => exact .nil _ _ _ _
  | cons entry oview fview tail =>
    exact .cons { entry with pbrwSub := fun x hx => hsub x (entry.pbrwSub x hx) } oview fview tail

theorem transfer {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ Δ' : JCtx}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {pbrw : Src.NatSet}
    {ρf : Fir.Env} {ρo : Own.Env} {live : List Var} {lex : Joins}
    {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo)
    (ha : ∀ e, e ∈ Jf → Δ'.get? e.id = Δ.get? e.id) :
    DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ' jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo := by
  induction h with
  | nil => exact .nil _ _ _ _
  | @cons pbrw ρf ρo live lexd captured older Δd Γd ef eo jf jo entry oview fview tail ih =>
    refine .cons (Δd := Δd) (Γd := Γd) (captured := captured) ?_ oview fview
      (ih (fun e he => ha e (List.mem_cons_of_mem _ he)))
    exact { entry with
      here := (ha ef List.mem_cons_self).trans entry.here
      agree := fun e he => (entry.agree e he).trans (ha e (List.mem_cons_of_mem _ he)).symm }

theorem lookup {functions : Signatures} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {pbrw : Src.NatSet}
    {ρf : Fir.Env} {ρo : Own.Env} {live : List Var} {lex : Joins}
    {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo)
    (hs : StackScope functions live lex Jf)
    {j : Fir.JoinId} {ef : Fir.JEntry} {restf : List Fir.JEntry}
    (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (lexd captured : List Var) (older : Joins) (Δd : JCtx) (Γd : DeepCtx) (eo : JEntry)
      (resto : List JEntry),
      lookupJ j Jo = some (eo, resto) ∧
      DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ Δd pbrw Γd lexd captured restf ef eo jUniqs jDuns strictCtor0 ∧
      CaptureView eo.env ρo lexd live ∧ (∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x) ∧
      DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
        Γd.ctx.pbrw ef.env eo.env lexd older restf resto ∧
      EntryScope functions lexd restf ef ∧ StackScope functions lexd older restf := by
  revert hs hl
  induction h with
  | nil => intro _ hl; simp [Fir.lookupJ] at hl
  | @cons pbrw ρf ρo live lexd captured older Δd Γd ef₀ eo₀ jf jo entry oview fview tail ih =>
    intro hs hl
    obtain ⟨_, _, escope, tscope⟩ := StackScope.cons_inv hs
    by_cases hid : ef₀.id = j
    · have hh : ef₀ = ef ∧ jf = restf := by simpa [Fir.lookupJ, hid] using hl
      obtain ⟨rfl, rfl⟩ := hh
      refine ⟨lexd, captured, older, Δd, Γd, eo₀, jo, ?_, entry, oview, fview, tail, escope, tscope⟩
      simp [lookupJ, entry.id, hid]
    · have hl' : Fir.lookupJ j jf = some (ef, restf) := by simpa [Fir.lookupJ, hid] using hl
      obtain ⟨lexd', captured', older', Δd', Γd', eo, resto, hlo, entry', oview', fview', tail',
        escope', tscope'⟩ := ih tscope hl'
      refine ⟨lexd', captured', older', Δd', Γd', eo, resto, ?_,
        { entry' with pbrwSub := fun x hx => entry.pbrwSub x (entry'.pbrwSub x hx) },
        oview'.trans oview,
        fun x hx => (fview' x hx).trans (fview x (oview'.order.subset hx)), tail', escope', tscope'⟩
      have hid' : eo₀.id ≠ j := by rw [entry.id]; exact hid
      simp [lookupJ, hid', hlo]

end DeepOwnedStack

/-- **The deep-uniqueness simulation invariant** over `DeepCtx`: extends flat `OwnedState`
(projected cleanly without duplicating step lemmas) with `IsoClosed` closed-subtree isolation,
`dun ⊆ uniq`, `DeepUniqVal` on every `dun` variable, and `DeepOwnedStack`. -/
structure DeepOwnedState (functions : Signatures) (H : Heap nc) (external : Nat → Nat)
    (live : List Var) (Γ : DeepCtx) (ρf : Fir.Env) (ρo : Own.Env) (owned : List RVal)
    (lex : Joins) (Δ : JCtx) (Jf : List Fir.JEntry) (Jo : List JEntry)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (retUniq retDun : Bool := false) (ctors : List Lam.CtorInfo := []) (K : Lam.Known := {})
    (iso : Nat → Prop := fun _ => False)
    (slots : Src.NatMap RVal := .leaf) (slotVals : List RVal := [])
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) (strictCtor0 : Bool := true) : Prop where
  flat : OwnedState functions H external live Γ.ctx ρf ρo owned [] .leaf [] []
    borrows uniqs retUniq ctors K (fun _ => False) slots slotVals jUniqs strictCtor0
  isoClosed : IsoClosed H iso
  isoNoVar : ∀ k, iso k → ∀ x, Γ.ctx.avail x = true → ρo.get? x ≠ some (.loc k)
  isoNoSlot : ∀ k, iso k → ∀ s, Γ.ctx.rset.contains s = true → slots.get? s ≠ some (.loc k)
  dunSubUniq : ∀ x, Γ.isDun x = true → Γ.ctx.isUniq x = true
  dunOk : ∀ x, Γ.isDun x = true →
    ∃ v, ρo.get? x = some v ∧ DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0
  stack : DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors K Δ jUniqs jDuns strictCtor0
    Γ.ctx.pbrw ρf ρo live lex Jf Jo
  scope : StackScope functions live lex Jf

namespace DeepOwnedState

/-- Extract `TakeInv` directly from `st.flat` to reuse every lemma in `Owned/Takes.lean`. -/
theorem takeInv {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0) :
    TakeInv H Γ.ctx ρf ρo owned := st.flat.takeInv

/-- Combined isolation set covering `iso`, all live reset slots, and all surviving non-immediate
`dun` subtrees in `keepDun` (with `keepDun ⊆ Γ.dun`). -/
def localIso {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (_st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    (keepDun : Var → Prop) (k : Nat) : Prop :=
  iso k ∨
  (∃ s cls u, Γ.ctx.rset.get? s = some (cls, u) ∧ slots.get? s = some (.loc k)) ∨
  (∃ y vy, keepDun y ∧ Γ.isDun y = true ∧ Γ.ctx.isImm y = false ∧ ρo.get? y = some vy ∧
    ReachFromVal H vy k)

theorem localIso_closed {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    (keepDun : Var → Prop) : IsoClosed H (st.localIso keepDun) := by
  apply IsoClosed.union st.isoClosed
  apply IsoClosed.union
  · refine IsoClosed.of_noEdge ?_ ?_
    · intro k ⟨s, cls, u, hrs, hsl⟩
      obtain ⟨sv, hsv, hcase⟩ := st.flat.rsetOk s cls u hrs
      have : sv = .loc k := Option.some.inj (hsv.symm.trans hsl); subst this
      rcases hcase with ⟨h, _⟩ | ⟨l', b, hEq, hc, _⟩
      · cases h
      · cases hEq; exact Proof.cell?_some hc
    · intro k ⟨s, cls, u, hrs, hsl⟩
      obtain ⟨sv, hsv, hcase⟩ := st.flat.rsetOk s cls u hrs
      have : sv = .loc k := Option.some.inj (hsv.symm.trans hsl); subst this
      rcases hcase with ⟨h, _⟩ | ⟨l', b, hEq, _, _, _, _, hedge, _⟩
      · cases h
      · cases hEq; exact hedge
  · refine ⟨fun k ⟨y, vy, _, hyd, _, hvy, hrk⟩ => ?_, fun l rc m b hnl hc k ⟨y, vy, hky, hyd, hni, hvy, hrk⟩ => ?_⟩
    · obtain ⟨vy', hvy', hd⟩ := st.dunOk y hyd
      have : vy' = vy := Option.some.inj (hvy'.symm.trans hvy); subst vy'
      exact (IsoClosed.of_deepUniqVal st.flat.counts hd).1 k hrk
    · obtain ⟨vy', hvy', hd⟩ := st.dunOk y hyd
      have : vy' = vy := Option.some.inj (hvy'.symm.trans hvy); subst vy'
      exact (IsoClosed.of_deepUniqVal st.flat.counts hd).2 l rc m b
        (fun hr => hnl ⟨y, vy, hky, hyd, hni, hvy, hr⟩) hc k hrk

/-- Universal `DeepUniqVal` transport for all surviving `dun` variables (both immediates and
heap subtrees) using `flat'`'s `immOk` + `uniqOk` + `IsoPreserved`. -/
theorem transportDun {functions : Signatures} {H H' : Heap nc} {external : Nat → Nat}
    {live live' : List Var} {Γ Γ' : DeepCtx} {ρf ρf' : Fir.Env} {ρo ρo' : Own.Env}
    {owned owned' : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots slots' : Src.NatMap RVal} {slotVals slotVals' : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    (keepDun : Var → Prop)
    (flat' : OwnedState functions H' external live' Γ'.ctx ρf' ρo' owned' [] .leaf [] []
      borrows uniqs retUniq ctors K (fun _ => False) slots' slotVals' jUniqs strictCtor0)
    (hpres : IsoPreserved H H' (st.localIso keepDun))
    (hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true)
    (hkeep : ∀ y, Γ'.isDun y = true → Γ'.ctx.isImm y = false →
      (keepDun y ∧ Γ.isDun y = true ∧ Γ.ctx.isImm y = false ∧ ρo'.get? y = ρo.get? y) ∨
      (∃ v, ρo'.get? y = some v ∧ DeepUniqVal ctors H' external (owned' ++ slotVals') v strictCtor0)) :
    ∀ y, Γ'.isDun y = true →
      ∃ v, ρo'.get? y = some v ∧ DeepUniqVal ctors H' external (owned' ++ slotVals') v strictCtor0 := by
  intro y hyd
  cases him : Γ'.ctx.isImm y with
  | true =>
    obtain ⟨v, hv, himm⟩ := flat'.immOk y him
    obtain ⟨_, v', hv', hvu⟩ := flat'.uniqOk y (hsub' y hyd)
    have : v' = v := Option.some.inj (hv'.symm.trans hv); subst v'
    refine ⟨v, hv, ?_⟩
    cases v with
    | loc l => exact absurd rfl (himm l)
    | lit _ | erased => exact ⟨trivial, fun k hr => False.elim (ReachFromVal.imm_false himm hr)⟩
    | ctor0 c => exact ⟨hvu, fun k hr => False.elim (ReachFromVal.imm_false himm hr)⟩
  | false =>
    rcases hkeep y hyd him with ⟨hky, hyd0, hni0, hgetEq⟩ | hnew
    · obtain ⟨v, hv, hd0⟩ := st.dunOk y hyd0
      have hv' : ρo'.get? y = some v := hgetEq.trans hv
      obtain ⟨_, v', hv'', hvu'⟩ := flat'.uniqOk y (hsub' y hyd)
      have : v' = v := Option.some.inj (hv''.symm.trans hv'); subst v'
      refine ⟨v, hv', hd0.of_isoPreserved ?_ ?_ ?_⟩
      · exact hpres.mono (fun k hrk => Or.inr (Or.inr ⟨y, v, hky, hyd0, hni0, hv, hrk⟩))
      · intro k hrk
        obtain ⟨_, _, hextk, _⟩ := hd0.2 k hrk
        exact hextk
      · intro l hvl
        subst hvl
        obtain ⟨_, _, _, _, hrefs⟩ := hvu'
        exact hrefs
    · exact hnew

/-- Check whether `k` is a live slot location in `st` — never aliased by any available variable. -/
theorem avail_avoid_slot {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {s cls : Nat} {u : Bool} {k : Nat}
    (hrs : Γ.ctx.rset.get? s = some (cls, u)) (hsl : slots.get? s = some (.loc k)) :
    ∀ x, Γ.ctx.avail x = true → ρo.get? x ≠ some (.loc k) := by
  obtain ⟨sv, hsv, hcase⟩ := st.flat.rsetOk s cls u hrs
  have : sv = .loc k := Option.some.inj (hsv.symm.trans hsl); subst this
  rcases hcase with ⟨h, _⟩ | ⟨l', b, hEq, _, _, _, hext, hedge, hrefs⟩
  · cases h
  · cases hEq
    obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
    have hsmem : s ∈ skeys := (hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs])
    obtain ⟨_, _, hsr⟩ := EnvRoots.erase hsl hsroots hsmem
    have hslotPos : 0 < refsIn k slotVals := by have := hsr k; simp only [refsIn, ↓reduceIte] at this; omega
    rw [refsIn_append] at hrefs
    have hown0 : refsIn k owned = 0 := by omega
    intro x hax hEqx
    simp only [Ctx.avail_eq, Bool.or_eq_true, decide_eq_true_eq] at hax
    rcases hax with ((hi | htok) | hbrw) | hpb
    · obtain ⟨v, hv, himm⟩ := st.flat.immOk x hi
      have : v = .loc k := Option.some.inj (hv.symm.trans hEqx); subst this
      exact himm k rfl
    · obtain ⟨toks, htoks, hroots⟩ := st.flat.roots
      obtain ⟨_, _, htr⟩ := EnvRoots.erase hEqx hroots (htoks.mem htok)
      have hpos : 0 < refsIn k owned := by have := htr k; simp only [refsIn, ↓reduceIte] at this; omega
      omega
    · obtain ⟨v, hv, hbv⟩ := st.flat.borrowed x hbrw
      have : v = .loc k := Option.some.inj (hv.symm.trans hEqx); subst this
      have : 0 < edgeCount H k := hbv
      omega
    · obtain ⟨v, hv, hrv⟩ := st.flat.pbrwOk x hpb
      have : v = .loc k := Option.some.inj (hv.symm.trans hEqx); subst this
      exact ReachableFrom.not_of_zero hext hedge hrv

end DeepOwnedState

/-! ## Section 4: `DeepUniqVal` extraction from `takeArgsCheckDun`, `takeConsumedDun`, `takeOwnedUniqDunArgs` -/

theorem takeArgsCheckDun_deepUniq {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned slotVals : List RVal} {ρo : Own.Env} {strictCtor0 : Bool}
    : ∀ {Γ Γ' : DeepCtx} {args : List Arg} {vs : List RVal} {allDun : Bool},
      (∀ y, Γ.isDun y = true →
        ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0) →
      Own.evalArgs ρo args = some vs →
      Γ.takeArgsCheckDun args = .ok (Γ', allDun) →
      allDun = true →
      ∀ u, u ∈ vs → DeepUniqVal ctors H external (owned ++ slotVals) u strictCtor0
  | _, _, [], vs, _, _, hev, _, _, u, hu => by
    simp [Own.evalArgs] at hev; subst hev; cases hu
  | Γ, Γ', .lit l :: as, vs, allDun, hdun, hev, ht, hall, u, hu => by
    cases has : Own.evalArgs ρo as with
    | none => simp [Own.evalArgs, Own.evalArg, has] at hev
    | some vs' =>
      have : RVal.lit l :: vs' = vs := by simpa [Own.evalArgs, Own.evalArg, has] using hev
      subst this
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
      · exact takeArgsCheckDun_deepUniq hdun has ht hall u hu'
  | Γ, Γ', .erased :: as, vs, allDun, hdun, hev, ht, hall, u, hu => by
    cases has : Own.evalArgs ρo as with
    | none => simp [Own.evalArgs, Own.evalArg, has] at hev
    | some vs' =>
      have : RVal.erased :: vs' = vs := by simpa [Own.evalArgs, Own.evalArg, has] using hev
      subst this
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
      · exact takeArgsCheckDun_deepUniq hdun has ht hall u hu'
  | Γ, Γ', .var x :: as, vs, allDun, hdun, hev, ht, hall, u, hu => by
    simp only [DeepCtx.takeArgsCheckDun] at ht
    cases htx : Γ.take x with
    | error _ => simp [htx, bind, Except.bind] at ht
    | ok Γ₁ =>
      simp only [htx, bind, Except.bind] at ht
      cases htr : Γ₁.takeArgsCheckDun as with
      | error _ => simp [htr] at ht
      | ok p =>
        obtain ⟨Γ₂, restD⟩ := p
        simp only [htr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        simp only [Bool.and_eq_true] at hall
        cases hx : ρo.get? x with
        | none => simp [Own.evalArgs, Own.evalArg, hx] at hev
        | some vx =>
          cases has : Own.evalArgs ρo as with
          | none => simp [Own.evalArgs, Own.evalArg, hx, has] at hev
          | some vs' =>
            have : vx :: vs' = vs := by simpa [Own.evalArgs, Own.evalArg, hx, has] using hev
            subst this
            rcases List.mem_cons.mp hu with rfl | hu'
            · obtain ⟨v', hv', hd⟩ := hdun x hall.1
              have : v' = u := Option.some.inj (hv'.symm.trans hx); subst v'
              exact hd
            · obtain ⟨_, hi, hni⟩ := DeepCtx.take_ctx htx
              have hdun₁ : ∀ y, Γ₁.isDun y = true →
                  ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0 := by
                intro y hy
                cases hix : Γ.ctx.isImm x with
                | true => rw [DeepCtx.isDun, hi hix] at hy; exact hdun y hy
                | false =>
                  rw [DeepCtx.isDun, hni hix] at hy
                  exact hdun y (natSet_contains_erase.mp hy).2
              exact takeArgsCheckDun_deepUniq hdun₁ has htr hall.2 u hu'

theorem takeConsumedDun_deepUniq {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned slotVals : List RVal} {ρo : Own.Env} {strictCtor0 : Bool}
    : ∀ {Γ Γ' : DeepCtx} {us : List ArgUse} {args : List Arg} {vs : List RVal} {allDun : Bool},
      (∀ y, Γ.isDun y = true →
        ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0) →
      Own.evalArgs ρo args = some vs →
      DeepCtx.takeConsumedDun Γ us args = .ok (Γ', allDun) →
      allDun = true →
      ∀ u, u ∈ consumedVals us vs → DeepUniqVal ctors H external (owned ++ slotVals) u strictCtor0
  | _, _, [], _, _, _, _, _, _, _, _, hu => by cases hu
  | _, _, u :: _, [], vs, _, _, hev, _, _, _, hu => by
    have : vs = [] := by simpa [Own.evalArgs] using hev.symm
    subst this; cases u <;> cases hu
  | Γ, Γ', .read :: us, a :: as, vs, allDun, hdun, hev, ht, hall, u, hu => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some va =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : va :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        exact takeConsumedDun_deepUniq hdun has ht hall u hu
  | Γ, Γ', .imm :: us, a :: as, vs, allDun, hdun, hev, ht, hall, u, hu => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some va =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : va :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        exact takeConsumedDun_deepUniq hdun has ht hall u hu
  | Γ, Γ', .consume :: us, a :: as, vs, allDun, hdun, hev, ht, hall, u, hu => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some va =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : va :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases a with
        | lit l =>
          simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
          · exact takeConsumedDun_deepUniq hdun has ht hall u hu'
        | erased =>
          simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
          · exact takeConsumedDun_deepUniq hdun has ht hall u hu'
        | var x =>
          simp only [DeepCtx.takeConsumedDun] at ht
          cases htx : Γ.take x with
          | error _ => simp [htx, bind, Except.bind] at ht
          | ok Γ₁ =>
            simp only [htx, bind, Except.bind] at ht
            cases htr : DeepCtx.takeConsumedDun Γ₁ us as with
            | error _ => simp [htr] at ht
            | ok p =>
              obtain ⟨Γ₂, restD⟩ := p
              simp only [htr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              simp only [Bool.and_eq_true] at hall
              rcases List.mem_cons.mp hu with rfl | hu'
              · obtain ⟨v', hv', hd⟩ := hdun x hall.1
                have : v' = u := Option.some.inj (hv'.symm.trans ha); subst v'
                exact hd
              · obtain ⟨_, hi, hni⟩ := DeepCtx.take_ctx htx
                have hdun₁ : ∀ y, Γ₁.isDun y = true →
                    ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0 := by
                  intro y hy
                  cases hix : Γ.ctx.isImm x with
                  | true => rw [DeepCtx.isDun, hi hix] at hy; exact hdun y hy
                  | false =>
                    rw [DeepCtx.isDun, hni hix] at hy
                    exact hdun y (natSet_contains_erase.mp hy).2
                exact takeConsumedDun_deepUniq hdun₁ has htr hall.2 u hu'

theorem takeOwnedUniqDunArgs_deepUniq {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned slotVals : List RVal} {ρo : Own.Env} {strictCtor0 : Bool}
    : ∀ {Γ Γ' : DeepCtx} {bs us ds : List Bool} {args : List Arg} {vs : List RVal},
      (∀ y, Γ.isDun y = true →
        ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0) →
      Own.evalArgs ρo args = some vs →
      Γ.takeOwnedUniqDunArgs bs us ds args = .ok Γ' →
      ∀ v, v ∈ selectUniqueVals bs ds vs →
        DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0
  | _, _, bs, _, ds, [], vs, _, hev, _, _, hv => by
    have : vs = [] := by simpa [Own.evalArgs] using hev.symm
    subst this; cases bs <;> cases ds <;> cases hv
  | Γ, Γ', true :: bs, us, ds, a :: as, vs, hdun, hev, ht, v, hv => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some va =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : va :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases ds with
        | nil => exact takeOwnedUniqDunArgs_deepUniq hdun has ht v (by simpa [selectUniqueVals] using hv)
        | cons _ ds' => exact takeOwnedUniqDunArgs_deepUniq hdun has ht v (by simpa [selectUniqueVals] using hv)
  | Γ, Γ', false :: bs, us, ds, a :: as, vs, hdun, hev, ht, v, hv => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some va =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : va :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases a with
        | lit l =>
          simp only [DeepCtx.takeOwnedUniqDunArgs] at ht
          simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
          cases ds with
          | nil => simp [selectUniqueVals_all_false _ [] _ rfl] at hv
          | cons d ds' =>
            cases d with
            | false => exact takeOwnedUniqDunArgs_deepUniq hdun has ht v (by simpa [selectUniqueVals] using hv)
            | true =>
              rcases List.mem_cons.mp (by simpa [selectUniqueVals] using hv) with rfl | hv'
              · exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
              · exact takeOwnedUniqDunArgs_deepUniq hdun has ht v hv'
        | erased =>
          simp only [DeepCtx.takeOwnedUniqDunArgs] at ht
          simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
          cases ds with
          | nil => simp [selectUniqueVals_all_false _ [] _ rfl] at hv
          | cons d ds' =>
            cases d with
            | false => exact takeOwnedUniqDunArgs_deepUniq hdun has ht v (by simpa [selectUniqueVals] using hv)
            | true =>
              rcases List.mem_cons.mp (by simpa [selectUniqueVals] using hv) with rfl | hv'
              · exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
              · exact takeOwnedUniqDunArgs_deepUniq hdun has ht v hv'
        | var x =>
          simp only [DeepCtx.takeOwnedUniqDunArgs] at ht
          split at ht
          · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ht
          · split at ht
            · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ht
            · rename_i _ hdx
              cases htx : Γ.take x with
              | error _ => simp [htx, bind, Except.bind] at ht
              | ok Γ₁ =>
                simp only [htx, bind, Except.bind] at ht
                obtain ⟨_, hi, hni⟩ := DeepCtx.take_ctx htx
                have hdun₁ : ∀ y, Γ₁.isDun y = true →
                    ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0 := by
                  intro y hy
                  cases hix : Γ.ctx.isImm x with
                  | true => rw [DeepCtx.isDun, hi hix] at hy; exact hdun y hy
                  | false =>
                    rw [DeepCtx.isDun, hni hix] at hy
                    exact hdun y (natSet_contains_erase.mp hy).2
                cases ds with
                | nil => simp [selectUniqueVals_all_false _ [] _ rfl] at hv
                | cons d ds' =>
                  cases d with
                  | false => exact takeOwnedUniqDunArgs_deepUniq hdun₁ has ht v (by simpa [selectUniqueVals] using hv)
                  | true =>
                    rcases List.mem_cons.mp (by simpa [selectUniqueVals] using hv) with rfl | hv'
                    · have hgx : Γ.isDun x = true := by
                        cases h : Γ.isDun x with
                        | true => rfl
                        | false => exact absurd (by simp [List.headD, h]) hdx
                      obtain ⟨v', hv', hd⟩ := hdun x hgx
                      have : v' = v := Option.some.inj (hv'.symm.trans ha); subst v'
                      exact hd
                    · exact takeOwnedUniqDunArgs_deepUniq hdun₁ has ht v hv'
  | Γ, Γ', [], us, ds, a :: as, vs, hdun, hev, ht, v, hv => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some va =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : va :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases a with
        | lit l =>
          simp only [DeepCtx.takeOwnedUniqDunArgs] at ht
          simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
          cases ds with
          | nil => simp [selectUniqueVals_all_false _ [] _ rfl] at hv
          | cons d ds' =>
            cases d with
            | false => exact takeOwnedUniqDunArgs_deepUniq hdun has ht v (by simpa [selectUniqueVals] using hv)
            | true =>
              rcases List.mem_cons.mp (by simpa [selectUniqueVals] using hv) with rfl | hv'
              · exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
              · exact takeOwnedUniqDunArgs_deepUniq hdun has ht v hv'
        | erased =>
          simp only [DeepCtx.takeOwnedUniqDunArgs] at ht
          simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
          cases ds with
          | nil => simp [selectUniqueVals_all_false _ [] _ rfl] at hv
          | cons d ds' =>
            cases d with
            | false => exact takeOwnedUniqDunArgs_deepUniq hdun has ht v (by simpa [selectUniqueVals] using hv)
            | true =>
              rcases List.mem_cons.mp (by simpa [selectUniqueVals] using hv) with rfl | hv'
              · exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
              · exact takeOwnedUniqDunArgs_deepUniq hdun has ht v hv'
        | var x =>
          simp only [DeepCtx.takeOwnedUniqDunArgs] at ht
          split at ht
          · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ht
          · split at ht
            · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ht
            · rename_i _ hdx
              cases htx : Γ.take x with
              | error _ => simp [htx, bind, Except.bind] at ht
              | ok Γ₁ =>
                simp only [htx, bind, Except.bind] at ht
                obtain ⟨_, hi, hni⟩ := DeepCtx.take_ctx htx
                have hdun₁ : ∀ y, Γ₁.isDun y = true →
                    ∃ v, ρo.get? y = some v ∧ DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0 := by
                  intro y hy
                  cases hix : Γ.ctx.isImm x with
                  | true => rw [DeepCtx.isDun, hi hix] at hy; exact hdun y hy
                  | false =>
                    rw [DeepCtx.isDun, hni hix] at hy
                    exact hdun y (natSet_contains_erase.mp hy).2
                cases ds with
                | nil => simp [selectUniqueVals_all_false _ [] _ rfl] at hv
                | cons d ds' =>
                  cases d with
                  | false => exact takeOwnedUniqDunArgs_deepUniq hdun₁ has ht v (by simpa [selectUniqueVals] using hv)
                  | true =>
                    rcases List.mem_cons.mp (by simpa [selectUniqueVals] using hv) with rfl | hv'
                    · have hgx : Γ.isDun x = true := by
                        cases h : Γ.isDun x with
                        | true => rfl
                        | false => exact absurd (by simp [List.headD, h]) hdx
                      obtain ⟨v', hv', hd⟩ := hdun x hgx
                      have : v' = v := Option.some.inj (hv'.symm.trans ha); subst v'
                      exact hd
                    · exact takeOwnedUniqDunArgs_deepUniq hdun₁ has ht v hv'

end IxCC.Own.Plain

