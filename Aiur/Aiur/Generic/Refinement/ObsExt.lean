import Aiur.Generic.Refinement.Obs

set_option autoImplicit false

/-! # Inversion lemmas for or-patterns of constants and flat tuple patterns

The lemmas the extended path-lemma deriver (`Aiur.Generic.Derive.ObsExt`) uses besides those of
`Aiur.Generic.Refinement.Obs`:

* an or-pattern of constants (`1 | 2 | 3`) matches exactly the values of a list
  (`MatchesOneOf`), with no bindings;
* a tuple pattern of binders and wildcards matched against any value: the value is a tuple of
  as many components, each bound by its pattern (`matchPattern_tuple_flat_inv`). -/

namespace Aiur.Generic.SourceSemantics

variable {F : Type} [Field F] [DecidableEq F] {world : World F} {types : Types}

/-- Membership in a list of values, decided by their equality. -/
@[instance_reducible]
def memDecidable (v : SourceValue F) (us : List (SourceValue F)) : Decidable (v ∈ us) :=
  decidable_of_iff (∃ u ∈ us, v = u) ⟨fun ⟨_, hu, e⟩ => e ▸ hu, fun h => ⟨v, h, rfl⟩⟩

attribute [local instance] memDecidable

/-- **A pattern that matches exactly the values of a list**, binding nothing: an or-pattern
of constants. -/
def MatchesOneOf (world : World F) (types : Types) (p : Pattern F) (us : List (SourceValue F)) :
    Prop :=
  ∀ (heap : Heap F) (v : SourceValue F),
    world.matchPattern types heap p v = .ok (if v ∈ us then some [] else none)

omit [Field F] in
theorem MatchesOneOf.const {p : Pattern F} {u : SourceValue F} (hp : MatchesConst world types p u) :
    MatchesOneOf world types p [u] := by
  intro heap v
  rw [hp heap v]
  simp

omit [Field F] in
/-- An or-pattern that binds no names matches the values either side matches. -/
theorem MatchesOneOf.orElse {l r : Pattern F} {layout : OrBindings} {us ws : List (SourceValue F)}
    (hl : MatchesOneOf world types l us) (hr : MatchesOneOf world types r ws)
    (hn : layout.names = []) (ho : layout.rightOrder = []) :
    MatchesOneOf world types (.orElse l r layout) (us ++ ws) := by
  intro heap v
  have hl' := hl heap v
  have hr' := hr heap v
  simp only [World.matchPattern] at hl' hr' ⊢
  rw [matchPatternWith]
  by_cases ha : v ∈ us <;> by_cases hb : v ∈ ws <;>
    simp [ha, hb, hl', hr', hn, ho, bind, Except.bind, pure, Except.pure, Except.map,
      reorderBindings]

omit [Field F] in
theorem MatchesOneOf.some_inv {p : Pattern F} {us : List (SourceValue F)} {v : SourceValue F}
    {heap : Heap F} {bs : Environment F Nat} (hp : MatchesOneOf world types p us)
    (h : world.matchPattern types heap p v = .ok (some bs)) : v ∈ us ∧ bs = [] := by
  rw [hp heap v] at h
  by_cases hv : v ∈ us
  · simp only [hv, ite_true, Except.ok.injEq, Option.some.injEq] at h
    exact ⟨hv, h.symm⟩
  · simp [hv] at h

omit [Field F] in
theorem MatchesOneOf.none_inv {p : Pattern F} {us : List (SourceValue F)} {v : SourceValue F}
    {heap : Heap F} (hp : MatchesOneOf world types p us)
    (h : world.matchPattern types heap p v = .ok none) : v ∉ us := by
  intro hv
  rw [hp heap v] at h
  simp [hv] at h

/-- The bindings of a list of binder and wildcard patterns against as many values. -/
def flatBindings : List (Pattern F) → List (SourceValue F) → Environment F Nat
  | .bind n :: ps, u :: us => (n, u) :: flatBindings ps us
  | _ :: ps, _ :: us => flatBindings ps us
  | _, _ => []

omit [Field F] in
theorem matchListWith_flat {ps : List (Pattern F)} {us : List (SourceValue F)} {heap : Heap F}
    {bs : Environment F Nat} (hflat : IsFlatPatternList ps)
    (h : matchListWith (world.matchPattern types heap) ps us = .ok (some bs)) :
    bs = flatBindings ps us := by
  induction ps generalizing us bs with
  | nil =>
    obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv h
    rfl
  | cons p ps ih =>
    obtain ⟨u, us', b1, b2, rfl, h1, h2, rfl⟩ := matchListWith_cons_inv h
    have hrest := ih hflat.2 h2
    subst hrest
    have hp := hflat.1
    cases p with
    | bind n =>
      obtain rfl := matchPattern_bind_inv h1
      rfl
    | wildcard =>
      obtain rfl := matchPattern_wildcard_inv h1
      rfl
    | _ => exact hp.elim

omit [Field F] in
/-- **A flat tuple pattern that matched**: the value is a tuple of as many components, and the
bindings are those of the binders, in order. -/
theorem matchPattern_tuple_flat_inv {ps : List (Pattern F)} {v : SourceValue F} {heap : Heap F}
    {bs : Environment F Nat} (hflat : IsFlatPatternList ps)
    (h : world.matchPattern types heap (.tuple ps) v = .ok (some bs)) :
    ∃ us, v = .tuple us ∧ us.length = ps.length ∧ bs = flatBindings ps us := by
  obtain ⟨us, rfl, hlen, hm⟩ := matchPattern_tuple_inv h
  exact ⟨us, rfl, hlen.symm, matchListWith_flat hflat hm⟩

end Aiur.Generic.SourceSemantics
