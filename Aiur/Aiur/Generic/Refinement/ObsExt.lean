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

/-! ## Constants of compound values -/

/-- **The value of a constant pattern**: a literal, a tuple, array or repetition of constant
patterns, or a constant of the world, `fuel` levels deep. A constant is looked up at its type
with no type parameters, as a monomorphic body reads it. -/
def constValue (world : World F) : Nat → Pattern F → Option (SourceValue F)
  | _, .literal x => some (.field x)
  | fuel + 1, .tuple ps => (ps.mapM (constValue world fuel)).map .tuple
  | fuel + 1, .array ps => (ps.mapM (constValue world fuel)).map .tuple
  | fuel + 1, .repeat p n => (constValue world fuel p).map fun u => .tuple (List.replicate n u)
  | fuel + 1, .global name (some t) =>
    match world.constant name (t.subst []) with
    | .ok p => constValue world fuel p
    | .error _ => none
  | _, _ => none

omit [Field F] [DecidableEq F] in
private theorem mapM_toExpr_cons {p : Pattern F} {ps : List (Pattern F)} {es : List (Expr F)}
    (h : (p :: ps).mapM Consts.toExpr = .ok es) :
    ∃ e es', Consts.toExpr p = .ok e ∧ ps.mapM Consts.toExpr = .ok es' ∧ es = e :: es' := by
  simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
  cases h1 : Consts.toExpr p with
  | error _ => rw [h1] at h; cases h
  | ok e =>
    rw [h1] at h
    cases h2 : ps.mapM Consts.toExpr with
    | error _ => rw [h2] at h; cases h
    | ok es' =>
      rw [h2] at h
      cases h
      exact ⟨e, es', rfl, rfl, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem mapM_constValue_cons {g : Pattern F → Option (SourceValue F)} {p : Pattern F}
    {ps : List (Pattern F)} {us : List (SourceValue F)} (h : (p :: ps).mapM g = some us) :
    ∃ u us', g p = some u ∧ ps.mapM g = some us' ∧ us = u :: us' := by
  simp only [List.mapM_cons] at h
  cases h1 : g p with
  | none => simp [h1] at h
  | some u =>
    cases h2 : ps.mapM g with
    | none => simp [h1, h2] at h
    | some us' =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at h
      exact ⟨u, us', rfl, rfl, h.symm⟩

/-- **A constant pattern's expression evaluates to its value**, leaving the heap and calling
nothing. -/
theorem constValue_sound (world : World F) :
    ∀ (fuel : Nat) (p : Pattern F) (u : SourceValue F), constValue world fuel p = some u →
    ∀ (e : Expr F), Consts.toExpr p = .ok e →
    ∀ {locals : Environment F Nat} {before after : Heap F} {result : SourceValue F}
      {calls : List (Call F)}, ObsExpr world [] locals e before result after calls →
    result = u ∧ after = before ∧ calls = [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro p u hp e he locals before after result calls h
    cases p <;> simp only [constValue, reduceCtorEq] at hp
    cases hp
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at he
    subst he
    exact h.literal_inv
  | succ fuel ih =>
    -- the components of a tuple or array: argument lists evaluate componentwise
    have args : ∀ (ps : List (Pattern F)) (us : List (SourceValue F)),
        ps.mapM (constValue world fuel) = some us →
        ∀ (es : List (Expr F)), ps.mapM Consts.toExpr = .ok es →
        ∀ {locals : Environment F Nat} {before after : Heap F} {values : List (SourceValue F)}
          {calls : List (Call F)}, ObsArgs world [] locals es before values after calls →
        values = us ∧ after = before ∧ calls = [] := by
      intro ps
      induction ps with
      | nil =>
        intro us hu es he locals before after values calls h
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hu
        simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at he
        subst hu he
        exact h.nil_inv
      | cons p ps ihl =>
        intro us hu es he locals before after values calls h
        obtain ⟨u, us', hu1, hu2, rfl⟩ := mapM_constValue_cons hu
        obtain ⟨e, es', he1, he2, rfl⟩ := mapM_toExpr_cons he
        obtain ⟨v, vs, middle, c1, c2, rfl, hv, hvs, rfl⟩ := h.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := ih p u hu1 e he1 hv
        obtain ⟨rfl, rfl, rfl⟩ := ihl us' hu2 es' he2 hvs
        exact ⟨rfl, rfl, rfl⟩
    intro p u hp e he locals before after result calls h
    cases p with
    | literal x =>
      simp only [constValue, Option.some.injEq] at hp
      subst hp
      simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at he
      subst he
      exact h.literal_inv
    | tuple ps =>
      simp only [constValue, Option.map_eq_some_iff] at hp
      obtain ⟨us, hus, rfl⟩ := hp
      rw [Consts.toExpr] at he
      cases hes : ps.mapM Consts.toExpr with
      | error _ => simp [hes, bind, Except.bind] at he
      | ok es =>
        simp only [hes, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
        subst he
        obtain ⟨values, items, rfl⟩ := h.tuple_inv
        obtain ⟨rfl, rfl, rfl⟩ := args ps us hus es hes items
        exact ⟨rfl, rfl, rfl⟩
    | array ps =>
      simp only [constValue, Option.map_eq_some_iff] at hp
      obtain ⟨us, hus, rfl⟩ := hp
      rw [Consts.toExpr] at he
      cases hes : ps.mapM Consts.toExpr with
      | error _ => simp [hes, bind, Except.bind] at he
      | ok es =>
        simp only [hes, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
        subst he
        obtain ⟨values, items, rfl⟩ := h.array_inv
        obtain ⟨rfl, rfl, rfl⟩ := args ps us hus es hes items
        exact ⟨rfl, rfl, rfl⟩
    | «repeat» q n =>
      simp only [constValue, Option.map_eq_some_iff] at hp
      obtain ⟨w, hw, rfl⟩ := hp
      rw [Consts.toExpr] at he
      cases hq : Consts.toExpr q with
      | error _ => simp [hq, bind, Except.bind] at he
      | ok eq =>
        simp only [hq, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
        subst he
        obtain ⟨input, hin, rfl⟩ := h.repeat_inv
        obtain ⟨rfl, rfl, rfl⟩ := ih q w hw eq hq hin
        exact ⟨rfl, rfl, rfl⟩
    | global name ann =>
      cases ann with
      | none => simp [constValue] at hp
      | some t =>
        simp only [constValue] at hp
        split at hp
        · rename_i q hc
          simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at he
          subst he
          cases h with
          | global lookup interpreted value =>
            rw [hc] at lookup
            cases lookup
            exact ih q u hp _ interpreted value
        · cases hp
    | _ => simp [constValue] at hp

/-- **A constant of a compound value**, read by a monomorphic body: its value, unchanged heap,
no calls. -/
theorem ObsExpr.global_value_inv {name : String} {t : Ty} {fuel : Nat} {u : SourceValue F}
    {locals : Environment F Nat} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)}
    (hc : constValue world fuel (.global name (some t)) = some u)
    (h : ObsExpr world [] locals (.global name (some t)) before result after calls) :
    result = u ∧ after = before ∧ calls = [] :=
  constValue_sound world fuel _ u hc _ (by simp [Consts.toExpr, pure, Except.pure]) h

end Aiur.Generic.SourceSemantics
