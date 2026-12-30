import IxCC.Src.Relevance.Proof.Terms
import IxCC.Src.Proof.NatMap
import IxCC.Src.Proof.Mono
import IxCC.Src.Readback
import IxCC.Sem.Simulation

/-! # The relevance checker is sound: `check_sound`

`Relevance.check p ann = .ok c` gives the tier-S facts as a Prop, `WellAnnotated p ann c`, per
profile: the records are well shaped (S1), every reached instance `(constant, profile)` has its
record, its runtime terms annotated and their relevant positions satisfying S1 and
S2 at that profile (`TermS`), and S4 at a subsingleton eliminator; the
reached instances contain the roots and are closed under the references a
relevant position makes at the reaching profile (`Program.instRefs`), so
they are the instances SrcEval can reach. -/

set_option autoImplicit false

namespace IxCC.Src.Relevance.Proof

open Check

/-- A constant's level count. -/
abbrev lvlsOf (p : Program) (c : CId) : Nat := ((p.decl? c).map Decl.lvls).getD 0

/-- S1 on the records: parameter classes within the telescope and the
levels, field classes as many as the fields and within the levels. -/
structure RecordsS (p : Program) (ann : Ann) : Prop where
  consts : ∀ c, c < p.size → ∀ rel, ann.constRel? c = some rel →
    rel.params.length ≤ ((p.decl? c).map fun d => d.type.piCount).getD 0 ∧
      ∀ r ∈ rel.result :: rel.params, relOk (lvlsOf p c) r = true
  ctors : ∀ c, c < p.size → ∀ rel, ann.ctorRel? c = some rel →
    ∃ sf lv ind cidx np nf ty, p.decl? c = some (.ctor sf lv ind cidx np nf ty) ∧
      rel.fields.length = nf ∧ ∀ cls ∈ rel.fields, pwOk (lvlsOf p c) cls.dropWhen = true

/-- S4 at a recursor instance: at a profile where it is a subsingleton
eliminator, its constructor keeps only fields read from an index. -/
def SubS (p : Program) (ann : Ann) (r : CId) (q : Profile) : Prop :=
  ∀ sf k lv np nmot nmin ni ind rules ty w srcs rule rel,
    p.decl? r = some (.recr sf k lv np nmot nmin ni ind rules ty) →
    (p.table.recKindOf r).map (fun k => RecKind.atProfile q k) = some (.subsingleton w srcs) →
    rules.head? = some rule → ann.ctorRel? rule.ctor = some rel →
    ∀ (j : Nat) (cls : FieldClass), rel.fields[j]? = some cls →
      cls.dropP (ctorProfile p r q) = false →
      ∃ i, srcs[j]? = some (FieldSrc.index i)

/-- The tier-S facts at one reached instance. -/
structure InstS (p : Program) (ann : Ann) (c : CId) (prof : Profile) : Prop where
  record : (ann.constRel? c).isSome = true
  annotated : ∀ key ∈ p.runtimeKeys c, ∃ tags, (key, tags) ∈ ann.nodes
  terms : ∀ key ∈ p.runtimeKeys c, ∀ t, p.termOf key = some t →
    TermS p ann (lvlsOf p c) prof [] t
  sub : SubS p ann c prof

/-- An instance reference that the closure has handled: out of the
program, or reached at its normalised profile. -/
def Handled (p : Program) (order : List Inst) (r : Inst) : Prop :=
  r.1 ≥ p.size ∨ (r.1, r.2.normalize (lvlsOf p r.1)) ∈ order

/-- What `check` establishes (tier S), per profile. -/
structure WellAnnotated (p : Program) (ann : Ann) (c : Checked) : Prop where
  consts : c.consts = ann.consts
  ctors : c.ctors = ann.ctors
  records : RecordsS p ann
  insts : ∀ inst ∈ c.instances, InstS p ann inst.1 inst.2
  roots : ∀ r ∈ p.roots, Handled p c.instances (p.instOf r.2 [])
  closed : ∀ inst ∈ c.instances, ∀ r ∈ p.instRefs inst.1 inst.2, Handled p c.instances r

/-! ## Folds that only add errors -/

theorem foldl_nil {α : Type} {f : List RelError → α → List RelError} {P : α → Prop}
    (hf : ∀ errs x, f errs x = [] → errs = [] ∧ P x) :
    ∀ (xs : List α) (errs : List RelError), xs.foldl f errs = [] → errs = [] ∧ ∀ x ∈ xs, P x
  | [], errs, e => ⟨e, fun _ h => by cases h⟩
  | x :: xs, errs, e => by
    rw [List.foldl_cons] at e
    obtain ⟨h₁, h₂⟩ := foldl_nil hf xs _ e
    obtain ⟨h₃, h₄⟩ := hf errs x h₁
    exact ⟨h₃, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ h₄) (h₂ y)⟩

theorem foldl_zipIdx_nil {α : Type} {f : List RelError → α × Nat → List RelError}
    {P : Nat → α → Prop} (hf : ∀ errs x j, f errs (x, j) = [] → errs = [] ∧ P j x) :
    ∀ (xs : List α) (n : Nat) (errs : List RelError), (xs.zipIdx n).foldl f errs = [] →
      errs = [] ∧ ∀ j x, xs[j]? = some x → P (n + j) x
  | [], _, errs, e => ⟨e, fun _ _ h => by simp at h⟩
  | x :: xs, n, errs, e => by
    rw [List.zipIdx_cons, List.foldl_cons] at e
    obtain ⟨h₁, h₂⟩ := foldl_zipIdx_nil hf xs (n + 1) _ e
    obtain ⟨h₃, h₄⟩ := hf errs x n h₁
    refine ⟨h₃, fun j y hy => ?_⟩
    cases j with
    | zero => simp at hy; subst hy; simpa using h₄
    | succ j =>
      simp only [List.getElem?_cons_succ] at hy
      have := h₂ j y hy
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

theorem TermKey.eq_of_beq {a b : TermKey} (h : (a == b) = true) : a = b := by
  cases a with
  | value c =>
    cases b with
    | value d => exact congrArg _ (beq_iff_eq.1 (show (c == d) = true from h))
    | _ => cases h
  | eqn c =>
    cases b with
    | eqn d => exact congrArg _ (beq_iff_eq.1 (show (c == d) = true from h))
    | _ => cases h
  | rule c i =>
    cases b with
    | rule d j =>
      have h' : (c == d && i == j) = true := h
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h'
      rw [beq_iff_eq.1 h₁, beq_iff_eq.1 h₂]
    | _ => cases h

/-! ## S4 -/

theorem subsingletonFields_nil (p : Program) (ann : Ann) (r : CId) (q : Profile)
    (errs : List RelError) (e : subsingletonFields p ann r q errs = []) :
    errs = [] ∧ SubS p ann r q := by
  unfold subsingletonFields at e
  split at e
  · next sf k lv np nmot nmin ni ind rules ty w srcs hd hk =>
    split at e
    · next rule hr =>
      split at e
      · next rel hrel =>
        dsimp only at e
        obtain ⟨h₁, h₂⟩ := foldl_zipIdx_nil (P := fun j cls =>
          cls.dropP (ctorProfile p r q) = false → ∃ i, srcs[j]? = some (FieldSrc.index i))
          (fun errs cls j he => by
            dsimp only at he
            split at he
            · next hdrop => exact ⟨he, fun h => by rw [hdrop] at h; cases h⟩
            · split at he
              · next i hi => exact ⟨he, fun _ => ⟨i, hi⟩⟩
              · cases he) rel.fields 0 errs e
        refine ⟨h₁, fun sf' k' lv' np' nmot' nmin' ni' ind' rules' ty' w' srcs' rule' rel' hd' hk' hr'
          hrel' j cls hj hdrop => ?_⟩
        rw [hd] at hd'
        cases hd'
        rw [hk] at hk'
        cases hk'
        rw [hr] at hr'
        cases hr'
        rw [hrel] at hrel'
        cases hrel'
        simpa using h₂ j cls hj hdrop
      · next hrel =>
        exact ⟨e, fun _ _ _ _ _ _ _ _ _ _ _ _ rule' rel' hd' hk' hr' hrel' => by
          rw [hd] at hd'; cases hd'; rw [hr] at hr'; cases hr'; rw [hrel] at hrel'; cases hrel'⟩
    · next hr =>
      exact ⟨e, fun _ _ _ _ _ _ _ _ _ _ _ _ rule' _ hd' _ hr' => by
        rw [hd] at hd'; cases hd'; rw [hr] at hr'; cases hr'⟩
  · next hne =>
    exact ⟨e, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd' hk' =>
      (hne _ _ _ _ _ _ _ _ _ _ _ _ hd' hk').elim⟩

/-! ## One instance -/

theorem contains_mem {α : Type} [BEq α] {a : α} :
    ∀ {l : List α}, l.contains a = true → ∃ b ∈ l, (a == b) = true
  | [], h => by simp at h
  | b :: l, h => by
    simp only [List.contains, List.elem] at h
    split at h
    · next hb => exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨b', hb', e⟩ := contains_mem (l := l) h
      exact ⟨b', List.mem_cons_of_mem _ hb', e⟩

/-- A fold over the runtime keys that keeps the closure's bookkeeping and
only adds errors. -/
theorem foldl_st {f : St → TermKey → St} {P : TermKey → Prop}
    (hseen : ∀ s k, (f s k).seen = s.seen) (hord : ∀ s k, (f s k).order = s.order)
    (hf : ∀ s k, (f s k).errs = [] → s.errs = [] ∧ P k) :
    ∀ (xs : List TermKey) (s : St), (xs.foldl f s).seen = s.seen ∧
      (xs.foldl f s).order = s.order ∧
      ((xs.foldl f s).errs = [] → s.errs = [] ∧ ∀ k ∈ xs, P k)
  | [], s => ⟨rfl, rfl, fun h => ⟨h, fun _ h => by cases h⟩⟩
  | x :: xs, s => by
    rw [List.foldl_cons]
    obtain ⟨h₁, h₂, h₃⟩ := foldl_st hseen hord hf xs (f s x)
    refine ⟨h₁.trans (hseen s x), h₂.trans (hord s x), fun e => ?_⟩
    obtain ⟨h₄, h₅⟩ := h₃ e
    obtain ⟨h₆, h₇⟩ := hf s x h₄
    exact ⟨h₆, fun k hk => (List.mem_cons.1 hk).elim (fun e => e ▸ h₇) (h₅ k)⟩

/-- One visit, for any fact `Q` that an empty error list after a term's walk gives (`term_nil`'s
tier-S facts; `term_nilC`'s tier-C facts in `Proof.Canonical`). -/
theorem visit_specQ (p : Program) (ann : Ann) (annotated : NatMap (List TermKey)) (c : CId)
    (prof : Profile) (lvls : Nat) (first : Bool) (s : St) (Q : Term → Prop)
    (hQ : ∀ key errs t, term { p, ann, key, lvls, prof } [] errs t = [] → errs = [] ∧ Q t) :
    (visit p ann annotated c prof lvls first s).1.seen = s.seen ∧
      (visit p ann annotated c prof lvls first s).1.order = s.order ∧
      (visit p ann annotated c prof lvls first s).2 = p.instRefs c prof ∧
      ((visit p ann annotated c prof lvls first s).1.errs = [] → s.errs = [] ∧
        (first = true → (ann.constRel? c).isSome = true ∧
          ∀ key ∈ p.runtimeKeys c, ((annotated.get? c).getD []).contains key = true) ∧
        (∀ key ∈ p.runtimeKeys c, ((annotated.get? c).getD []).contains key = true →
          ∀ t, p.termOf key = some t → Q t) ∧
        SubS p ann c prof) := by
  unfold visit
  dsimp only
  generalize hs₁ : (if (first && (ann.constRel? c).isNone) = true then
      { s with errs := RelError.of "S1" "reached constant without a record" (some c) :: s.errs }
    else s) = s₁
  have hs₁seen : s₁.seen = s.seen := by rw [← hs₁]; split <;> rfl
  have hs₁ord : s₁.order = s.order := by rw [← hs₁]; split <;> rfl
  have hs₁errs : s₁.errs = [] → s.errs = [] ∧ (first = true → (ann.constRel? c).isSome = true) :=
    fun e => by
      rw [← hs₁] at e
      split at e
      · cases e
      · next h =>
        refine ⟨e, fun hf => ?_⟩
        simp only [hf, Bool.true_and, Option.isNone_iff_eq_none] at h
        cases hc : ann.constRel? c with
        | none => exact absurd hc h
        | some _ => rfl
  obtain ⟨h₁, h₂, h₃⟩ := foldl_st (f := visitKey p ann ((annotated.get? c).getD []) prof lvls first)
    (P := fun key =>
      (first = true → ((annotated.get? c).getD []).contains key = true) ∧
      (((annotated.get? c).getD []).contains key = true →
        ∀ t, p.termOf key = some t → Q t))
    (fun s k => by
      unfold visitKey
      split
      · split <;> rfl
      · cases p.termOf k <;> cases first <;> rfl)
    (fun s k => by
      unfold visitKey
      split
      · split <;> rfl
      · cases p.termOf k <;> cases first <;> rfl)
    (fun s k e => by
      unfold visitKey at e
      by_cases hm : ((annotated.get? c).getD []).contains k = true
      · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
        refine ⟨?_, fun _ => hm, fun _ t ht => ?_⟩
        · cases ht' : p.termOf k with
          | none => rw [ht'] at e; cases first <;> exact e
          | some t' =>
            rw [ht'] at e
            dsimp only at e
            cases first <;> exact (hQ _ _ _ e).1
        · rw [ht] at e
          dsimp only at e
          cases first <;> exact (hQ _ _ _ e).2
      · have hm' : ((annotated.get? c).getD []).contains k = false := by simpa using hm
        simp only [hm', Bool.not_false, ↓reduceIte] at e
        cases first with
        | true => cases e
        | false => exact ⟨e, fun h => Bool.noConfusion h, fun h => absurd h hm⟩) (p.runtimeKeys c) s₁
  refine ⟨h₁.trans hs₁seen, h₂.trans hs₁ord, rfl, fun e => ?_⟩
  obtain ⟨h₄, h₅⟩ := subsingletonFields_nil p ann c prof _ e
  obtain ⟨h₆, h₇⟩ := h₃ h₄
  obtain ⟨h₈, h₉⟩ := hs₁errs h₆
  exact ⟨h₈, fun hf => ⟨h₉ hf, fun k hk => (h₇ k hk).1 hf⟩, fun k hk hm => (h₇ k hk).2 hm, h₅⟩

theorem visit_spec (p : Program) (ann : Ann) (annotated : NatMap (List TermKey)) (c : CId)
    (prof : Profile) (lvls : Nat) (first : Bool) (s : St) :
    (visit p ann annotated c prof lvls first s).1.seen = s.seen ∧
      (visit p ann annotated c prof lvls first s).1.order = s.order ∧
      (visit p ann annotated c prof lvls first s).2 = p.instRefs c prof ∧
      ((visit p ann annotated c prof lvls first s).1.errs = [] → s.errs = [] ∧
        (first = true → (ann.constRel? c).isSome = true ∧
          ∀ key ∈ p.runtimeKeys c, ((annotated.get? c).getD []).contains key = true) ∧
        (∀ key ∈ p.runtimeKeys c, ((annotated.get? c).getD []).contains key = true →
          ∀ t, p.termOf key = some t → TermS p ann lvls prof [] t) ∧
        SubS p ann c prof) :=
  visit_specQ p ann annotated c prof lvls first s (TermS p ann lvls prof [])
    (fun key errs t e => term_nil { p, ann, key, lvls, prof } [] errs t e)

/-! ## The records -/

theorem records_nil {p : Program} {ann : Ann} (e : records p ann = []) : RecordsS p ann := by
  unfold records at e
  obtain ⟨-, h⟩ := foldl_nil (P := fun c =>
      (∀ rel, ann.constRel? c = some rel →
        rel.params.length ≤ ((p.decl? c).map fun d => d.type.piCount).getD 0 ∧
          ∀ r ∈ rel.result :: rel.params, relOk (lvlsOf p c) r = true) ∧
      (∀ rel, ann.ctorRel? c = some rel →
        ∃ sf lv ind cidx np nf ty, p.decl? c = some (.ctor sf lv ind cidx np nf ty) ∧
          rel.fields.length = nf ∧ ∀ cls ∈ rel.fields, pwOk (lvlsOf p c) cls.dropWhen = true))
    (fun errs c e => by
      dsimp only at e
      have hconst : ∀ (M : List RelError), M = [] →
          (M = (match ann.constRel? c with
            | some rel =>
              if (rel.result :: rel.params).all (relOk (lvlsOf p c)) = true then
                (if rel.params.length ≤ ((p.decl? c).map fun d => d.type.piCount).getD 0 then errs
                  else RelError.of "S1" "more parameter classes than binders" (some c) :: errs)
              else RelError.of "S1" "a parameter class names a level beyond the constant's" (some c) ::
                (if rel.params.length ≤ ((p.decl? c).map fun d => d.type.piCount).getD 0 then errs
                  else RelError.of "S1" "more parameter classes than binders" (some c) :: errs)
            | none => errs)) →
          errs = [] ∧ ∀ rel, ann.constRel? c = some rel →
            rel.params.length ≤ ((p.decl? c).map fun d => d.type.piCount).getD 0 ∧
              ∀ r ∈ rel.result :: rel.params, relOk (lvlsOf p c) r = true := by
        intro M hM e'
        subst hM
        cases hco : ann.constRel? c with
        | none =>
          rw [hco] at e'
          exact ⟨e'.symm, fun _ h => by cases h⟩
        | some rel =>
          rw [hco] at e'
          dsimp only at e'
          split at e'
          · next hQ =>
            split at e'
            · next hP =>
              refine ⟨e'.symm, fun rel' h => ?_⟩
              cases h
              exact ⟨hP, fun r hr => List.all_eq_true.1 hQ r hr⟩
            · cases e'
          · cases e'
      cases hct : ann.ctorRel? c with
      | none =>
        rw [hct] at e
        dsimp only at e
        obtain ⟨h₁, h₂⟩ := hconst _ e rfl
        exact ⟨h₁, h₂, fun _ h => by cases h⟩
      | some rel =>
        rw [hct] at e
        dsimp only at e
        split at e
        · next sf lv ind cidx np nf ty hd =>
          split at e
          · next hA =>
            split at e
            · next hB =>
              obtain ⟨h₁, h₂⟩ := hconst _ e rfl
              refine ⟨h₁, h₂, fun rel' h => ?_⟩
              cases h
              exact ⟨sf, lv, ind, cidx, np, nf, ty, hd, beq_iff_eq.1 hB,
                fun cls hc => List.all_eq_true.1 hA cls hc⟩
            · cases e
          · cases e
        · cases e) _ _ e
  exact ⟨fun c hc => (h c (List.mem_range.2 hc)).1, fun c hc => (h c (List.mem_range.2 hc)).2⟩

/-! ## The annotation lookup -/

theorem annotated_inv {nodes : List (TermKey × List Tag)}
    {f : NatMap (List TermKey) → TermKey × List Tag → NatMap (List TermKey)}
    (hf : ∀ m x c k, k ∈ ((f m x).get? c).getD [] → k = x.1 ∨ k ∈ (m.get? c).getD []) :
    ∀ (l : List (TermKey × List Tag)) (m : NatMap (List TermKey)),
      (∀ c k, k ∈ (m.get? c).getD [] → ∃ tags, (k, tags) ∈ nodes) → (∀ x ∈ l, x ∈ nodes) →
      ∀ c k, k ∈ ((l.foldl f m).get? c).getD [] → ∃ tags, (k, tags) ∈ nodes
  | [], _, hm, _ => hm
  | x :: l, m, hm, hl => by
    rw [List.foldl_cons]
    refine annotated_inv hf l (f m x) (fun c k hk => ?_) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rcases hf m x c k hk with h | h
    · subst h
      exact ⟨x.2, hl x List.mem_cons_self⟩
    · exact hm c k h

theorem mem_insert_cons {m : NatMap (List TermKey)} {c₀ c : Nat} {key k : TermKey}
    (hk : k ∈ ((m.insert c₀ (key :: (m.get? c₀).getD [])).get? c).getD []) :
    k = key ∨ k ∈ (m.get? c).getD [] := by
  rw [NatMap.get?_insert] at hk
  split at hk
  · next hc =>
    subst hc
    simpa only [Option.getD_some, List.mem_cons] using hk
  · exact Or.inr hk

/-! ## The closure loop -/

theorem Handled.mono {p : Program} {o o' : List Inst} {r : Inst} (h : Handled p o r)
    (ho : ∀ x ∈ o, x ∈ o') : Handled p o' r :=
  h.imp id (ho _)

/-- A reference handled, or still queued. -/
def Pending (p : Program) (order front back : List Inst) (r : Inst) : Prop :=
  Handled p order r ∨ r ∈ front ∨ r ∈ back

/-- What one visit establishes, with the check's annotation lookup. -/
structure Visited (p : Program) (ann : Ann) (annotated : NatMap (List TermKey)) (c : CId)
    (prof : Profile) : Prop where
  record : (ann.constRel? c).isSome = true
  marked : ∀ key ∈ p.runtimeKeys c, ((annotated.get? c).getD []).contains key = true
  terms : ∀ key ∈ p.runtimeKeys c, ∀ t, p.termOf key = some t →
    TermS p ann (lvlsOf p c) prof [] t
  sub : SubS p ann c prof

/-- The closure loop's invariant. -/
structure LoopInv (p : Program) (ann : Ann) (annotated : NatMap (List TermKey))
    (roots : List Inst) (s : St) (front back : List Inst) : Prop where
  seen : ∀ c prof, prof ∈ (s.seen.get? c).getD [] ↔ (c, prof) ∈ s.order
  closed : ∀ inst ∈ s.order, ∀ r ∈ p.instRefs inst.1 inst.2, Pending p s.order front back r
  roots : ∀ r ∈ roots, Pending p s.order front back r
  facts : s.errs = [] → ∀ inst ∈ s.order, Visited p ann annotated inst.1 inst.2

/-- `Visited`, for any fact `Q c prof` of the instance's runtime terms. -/
structure VisitedQ (Q : CId → Profile → Term → Prop) (p : Program) (ann : Ann)
    (annotated : NatMap (List TermKey)) (c : CId) (prof : Profile) : Prop where
  record : (ann.constRel? c).isSome = true
  marked : ∀ key ∈ p.runtimeKeys c, ((annotated.get? c).getD []).contains key = true
  terms : ∀ key ∈ p.runtimeKeys c, ∀ t, p.termOf key = some t → Q c prof t
  sub : SubS p ann c prof

/-- `LoopInv`, for any fact `Q`. -/
structure LoopInvQ (Q : CId → Profile → Term → Prop) (p : Program) (ann : Ann)
    (annotated : NatMap (List TermKey)) (roots : List Inst) (s : St) (front back : List Inst) :
    Prop where
  seen : ∀ c prof, prof ∈ (s.seen.get? c).getD [] ↔ (c, prof) ∈ s.order
  closed : ∀ inst ∈ s.order, ∀ r ∈ p.instRefs inst.1 inst.2, Pending p s.order front back r
  roots : ∀ r ∈ roots, Pending p s.order front back r
  facts : s.errs = [] → ∀ inst ∈ s.order, VisitedQ Q p ann annotated inst.1 inst.2

/-- `Q` is a fact an empty error list after a runtime term's walk gives, at every instance. -/
def WalkGives (p : Program) (ann : Ann) (Q : CId → Profile → Term → Prop) : Prop :=
  ∀ c prof key errs t, term { p, ann, key, lvls := lvlsOf p c, prof } [] errs t = [] →
    errs = [] ∧ Q c prof t

private theorem walkGives_termS (p : Program) (ann : Ann) :
    WalkGives p ann fun c prof t => TermS p ann (lvlsOf p c) prof [] t :=
  fun c prof key errs t e => term_nil { p, ann, key, lvls := lvlsOf p c, prof } [] errs t e

private theorem LoopInv.toQ {p : Program} {ann : Ann} {annotated : NatMap (List TermKey)}
    {roots : List Inst} {s : St} {front back : List Inst}
    (h : LoopInv p ann annotated roots s front back) :
    LoopInvQ (fun c prof t => TermS p ann (lvlsOf p c) prof [] t) p ann annotated roots s front
      back :=
  ⟨h.seen, h.closed, h.roots, fun e i hi =>
    have v := h.facts e i hi
    ⟨v.record, v.marked, v.terms, v.sub⟩⟩

private theorem LoopInvQ.toS {p : Program} {ann : Ann} {annotated : NatMap (List TermKey)}
    {roots : List Inst} {s : St} {front back : List Inst}
    (h : LoopInvQ (fun c prof t => TermS p ann (lvlsOf p c) prof [] t) p ann annotated roots s
      front back) :
    LoopInv p ann annotated roots s front back :=
  ⟨h.seen, h.closed, h.roots, fun e i hi =>
    have v := h.facts e i hi
    ⟨v.record, v.marked, v.terms, v.sub⟩⟩

section Loop

variable (p : Program) (ann : Ann) (annotated : NatMap (List TermKey)) (roots : List Inst)

theorem LoopInv.transfer {s : St} {front back front' back' : List Inst}
    (h : LoopInv p ann annotated roots s front back)
    (hq : ∀ r, Pending p s.order front back r → Pending p s.order front' back' r) :
    LoopInv p ann annotated roots s front' back' :=
  ⟨h.seen, fun i hi r hr => hq r (h.closed i hi r hr), fun r hr => hq r (h.roots r hr), h.facts⟩

theorem LoopInvQ.transfer {Q : CId → Profile → Term → Prop} {s : St}
    {front back front' back' : List Inst}
    (h : LoopInvQ Q p ann annotated roots s front back)
    (hq : ∀ r, Pending p s.order front back r → Pending p s.order front' back' r) :
    LoopInvQ Q p ann annotated roots s front' back' :=
  ⟨h.seen, fun i hi r hr => hq r (h.closed i hi r hr), fun r hr => hq r (h.roots r hr), h.facts⟩

theorem loop_visitQ (Q : CId → Profile → Term → Prop) (hQ : WalkGives p ann Q) (s : St) (c : CId)
    (prof0 : Profile) (front back : List Inst)
    (hc : c < p.size) (hn : ((s.seen.get? c).getD []).contains (prof0.normalize (lvlsOf p c)) = false)
    (h : LoopInvQ Q p ann annotated roots s ((c, prof0) :: front) back) :
    LoopInvQ Q p ann annotated roots
      (visit p ann annotated c (prof0.normalize (lvlsOf p c)) (lvlsOf p c)
        ((s.seen.get? c).getD []).isEmpty
        { s with seen := s.seen.insert c (prof0.normalize (lvlsOf p c) :: (s.seen.get? c).getD []),
                 order := (c, prof0.normalize (lvlsOf p c)) :: s.order }).1
      front
      ((visit p ann annotated c (prof0.normalize (lvlsOf p c)) (lvlsOf p c)
        ((s.seen.get? c).getD []).isEmpty
        { s with seen := s.seen.insert c (prof0.normalize (lvlsOf p c) :: (s.seen.get? c).getD []),
                 order := (c, prof0.normalize (lvlsOf p c)) :: s.order }).2.reverse ++ back) := by
  obtain ⟨hv₁, hv₂, hv₃, hv₄⟩ := visit_specQ p ann annotated c (prof0.normalize (lvlsOf p c))
    (lvlsOf p c) ((s.seen.get? c).getD []).isEmpty
    { s with seen := s.seen.insert c (prof0.normalize (lvlsOf p c) :: (s.seen.get? c).getD []),
             order := (c, prof0.normalize (lvlsOf p c)) :: s.order }
    (Q c (prof0.normalize (lvlsOf p c))) (fun key errs t e => hQ c _ key errs t e)
  rw [hv₃]
  generalize visit p ann annotated c (prof0.normalize (lvlsOf p c)) (lvlsOf p c)
    ((s.seen.get? c).getD []).isEmpty
    { s with seen := s.seen.insert c (prof0.normalize (lvlsOf p c) :: (s.seen.get? c).getD []),
             order := (c, prof0.normalize (lvlsOf p c)) :: s.order } = v at hv₁ hv₂ hv₄
  dsimp only at hv₁ hv₂ hv₄
  have hord : ∀ x ∈ s.order, x ∈ v.1.order := fun x hx => by
    rw [hv₂]; exact List.mem_cons_of_mem _ hx
  have hq : ∀ r, Pending p s.order ((c, prof0) :: front) back r →
      Pending p v.1.order front ((p.instRefs c (prof0.normalize (lvlsOf p c))).reverse ++ back) r := by
    intro r hr
    rcases hr with hr | hr | hr
    · exact Or.inl (hr.mono hord)
    · rcases List.mem_cons.1 hr with hr | hr
      · subst hr
        refine Or.inl (Or.inr ?_)
        rw [hv₂]
        exact List.mem_cons_self
      · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (List.mem_append_right _ hr))
  refine ⟨fun c' prof' => ?_, fun i hi r hr => ?_, fun r hr => hq r (h.roots r hr), fun e i hi => ?_⟩
  · rw [hv₁, hv₂, NatMap.get?_insert]
    by_cases hc' : c' = c
    · subst hc'
      simp only [↓reduceIte, Option.getD_some, List.mem_cons, h.seen, Prod.mk.injEq, true_and]
    · simp only [hc', ↓reduceIte, h.seen, List.mem_cons, Prod.mk.injEq, false_and, false_or]
  · rw [hv₂] at hi
    rcases List.mem_cons.1 hi with hi | hi
    · subst hi
      exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_reverse.2 hr)))
    · exact hq r (h.closed i hi r hr)
  · obtain ⟨e₁, hfirst, hterms, hsub⟩ := hv₄ e
    have e₀ : s.errs = [] := e₁
    rw [hv₂] at hi
    rcases List.mem_cons.1 hi with hi | hi
    · subst hi
      have hrm : (ann.constRel? c).isSome = true ∧
          ∀ key ∈ p.runtimeKeys c, ((annotated.get? c).getD []).contains key = true := by
        cases hs : ((s.seen.get? c).getD []) with
        | nil => exact hfirst (by rw [hs]; rfl)
        | cons q qs =>
          have hq' : (c, q) ∈ s.order := (h.seen c q).1 (by rw [hs]; exact List.mem_cons_self)
          have hvq := h.facts e₀ (c, q) hq'
          exact ⟨hvq.record, hvq.marked⟩
      exact ⟨hrm.1, hrm.2, fun key hk t ht => hterms key hk (hrm.2 key hk) t ht, hsub⟩
    · exact h.facts e₀ i hi

theorem loop_specQ (Q : CId → Profile → Term → Prop) (hQ : WalkGives p ann Q) :
    ∀ (n : Nat) (s : St) (front back : List Inst),
    LoopInvQ Q p ann annotated roots s front back → (loop p ann annotated n s front back).errs = [] →
    LoopInvQ Q p ann annotated roots (loop p ann annotated n s front back) [] []
  | 0, s, front, back, _, e => by
    simp only [loop] at e
    cases e
  | n + 1, s, [], [], h, _ => by
    simp only [loop]
    exact h
  | n + 1, s, [], b :: bs, h, e => by
    simp only [loop] at e ⊢
    refine loop_specQ Q hQ n s _ [] (h.transfer p ann annotated roots fun r hr => ?_) e
    rcases hr with hr | hr | hr
    · exact Or.inl hr
    · cases hr
    · exact Or.inr (Or.inl (List.mem_reverse.2 hr))
  | n + 1, s, (c, prof0) :: front, back, h, e => by
    simp only [loop] at e ⊢
    split
    · next hskip =>
      simp only [hskip, ↓reduceIte] at e
      refine loop_specQ Q hQ n s front back (h.transfer p ann annotated roots fun r hr => ?_) e
      have hh : Handled p s.order (c, prof0) := by
        rcases Bool.or_eq_true_iff.1 hskip with hs | hs
        · exact Or.inl (of_decide_eq_true hs)
        · exact Or.inr ((h.seen c _).1 (List.contains_iff_mem.1 hs))
      rcases hr with hr | hr | hr
      · exact Or.inl hr
      · rcases List.mem_cons.1 hr with hr | hr
        · subst hr; exact Or.inl hh
        · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr hr)
    · next hskip =>
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at e
      have hs' := hskip
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hs'
      exact loop_specQ Q hQ n _ front _ (loop_visitQ p ann annotated roots Q hQ s c prof0 front back
        hs'.1 (by simpa using hs'.2) h) e

theorem loop_visit (s : St) (c : CId) (prof0 : Profile) (front back : List Inst)
    (hc : c < p.size) (hn : ((s.seen.get? c).getD []).contains (prof0.normalize (lvlsOf p c)) = false)
    (h : LoopInv p ann annotated roots s ((c, prof0) :: front) back) :
    LoopInv p ann annotated roots
      (visit p ann annotated c (prof0.normalize (lvlsOf p c)) (lvlsOf p c)
        ((s.seen.get? c).getD []).isEmpty
        { s with seen := s.seen.insert c (prof0.normalize (lvlsOf p c) :: (s.seen.get? c).getD []),
                 order := (c, prof0.normalize (lvlsOf p c)) :: s.order }).1
      front
      ((visit p ann annotated c (prof0.normalize (lvlsOf p c)) (lvlsOf p c)
        ((s.seen.get? c).getD []).isEmpty
        { s with seen := s.seen.insert c (prof0.normalize (lvlsOf p c) :: (s.seen.get? c).getD []),
                 order := (c, prof0.normalize (lvlsOf p c)) :: s.order }).2.reverse ++ back) :=
  (loop_visitQ p ann annotated roots _ (walkGives_termS p ann) s c prof0 front back hc hn
    h.toQ).toS

theorem loop_spec : ∀ (n : Nat) (s : St) (front back : List Inst),
    LoopInv p ann annotated roots s front back → (loop p ann annotated n s front back).errs = [] →
    LoopInv p ann annotated roots (loop p ann annotated n s front back) [] [] :=
  fun n s front back h e =>
    (loop_specQ p ann annotated roots _ (walkGives_termS p ann) n s front back h.toQ e).toS

end Loop

/-! ## Soundness -/

theorem wellAnnotated_of_loop {p : Program} {ann : Ann} {annotated : NatMap (List TermKey)}
    {roots : List Inst} (keys : List TermKey) (reached : List CId)
    (hann : ∀ c k, k ∈ (annotated.get? c).getD [] → ∃ tags, (k, tags) ∈ ann.nodes)
    (hroots : ∀ r ∈ p.roots, p.instOf r.2 [] ∈ roots)
    (e : (loop p ann annotated fuel {} roots []).errs = []) (hrec : records p ann = []) :
    WellAnnotated p ann
      { keys := keys, reached := reached,
        instances := (loop p ann annotated fuel {} roots []).order.reverse,
        consts := ann.consts, ctors := ann.ctors } := by
  have h0 : LoopInv p ann annotated roots {} roots [] :=
    ⟨fun c prof => (by simp [NatMap.get?]), fun _ h => (nomatch h),
      fun r hr => Or.inr (Or.inl hr), fun _ _ h => (nomatch h)⟩
  have hL := loop_spec p ann annotated roots fuel {} roots [] h0 e
  have hH : ∀ r, Pending p (loop p ann annotated fuel {} roots []).order [] [] r →
      Handled p (loop p ann annotated fuel {} roots []).order.reverse r := by
    intro r hr
    rcases hr with hr | hr | hr
    · exact hr.mono fun x hx => List.mem_reverse.2 hx
    · cases hr
    · cases hr
  refine ⟨rfl, rfl, records_nil hrec, fun i hi => ?_, fun r hr => hH _ (hL.roots _ (hroots r hr)),
    fun i hi r hr => hH _ (hL.closed i (List.mem_reverse.1 hi) r hr)⟩
  have hv := hL.facts e i (List.mem_reverse.1 hi)
  refine ⟨hv.record, fun key hk => ?_, hv.terms, hv.sub⟩
  obtain ⟨b, hb, hkb⟩ := contains_mem (hv.marked key hk)
  rw [TermKey.eq_of_beq hkb]
  exact hann _ _ hb

theorem errs_nil {xs ys : List RelError} (h : ¬(!(xs.reverse ++ ys.reverse).isEmpty) = true) :
    xs = [] ∧ ys = [] := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons y ys => simp at h
  | cons x xs => simp at h

/-- **`check_sound`**: an accepted annotation is well annotated (tier S). -/
theorem check_sound {p : Program} {ann : Ann} {c : Checked} (h : check p ann = .ok c) :
    WellAnnotated p ann c := by
  unfold check at h
  dsimp only at h
  split at h
  · cases h
  · next he =>
    injection h with h
    subst h
    obtain ⟨e₁, e₂⟩ := errs_nil he
    refine wellAnnotated_of_loop _ _ ?_ ?_ e₁ e₂
    · refine annotated_inv (fun m x c k hk => ?_) ann.nodes NatMap.leaf
        (fun c k hk => by simp [NatMap.get?] at hk) (fun x hx => hx)
      exact mem_insert_cons hk
    · intro r hr
      obtain ⟨a, b⟩ := r
      exact List.mem_map.2 ⟨(a, b), hr, rfl⟩

/-! ## Any fact the walk gives, at every reached instance -/

theorem instsQ_of_loop {p : Program} {ann : Ann} {annotated : NatMap (List TermKey)}
    {roots : List Inst} (Q : CId → Profile → Term → Prop) (hQ : WalkGives p ann Q)
    (e : (loop p ann annotated fuel {} roots []).errs = []) :
    ∀ inst ∈ (loop p ann annotated fuel {} roots []).order,
      VisitedQ Q p ann annotated inst.1 inst.2 := by
  have h0 : LoopInvQ Q p ann annotated roots {} roots [] :=
    ⟨fun c prof => (by simp [NatMap.get?]), fun _ h => (nomatch h),
      fun r hr => Or.inr (Or.inl hr), fun _ _ h => (nomatch h)⟩
  exact (loop_specQ p ann annotated roots Q hQ fuel {} roots [] h0 e).facts e

/-- An accepted annotation has, at every runtime term of every reached instance, any fact `Q` an
empty error list after the term's walk gives (tier C: `Canonical.check_soundC`). -/
theorem check_instsQ {p : Program} {ann : Ann} {c : Checked} (Q : CId → Profile → Term → Prop)
    (hQ : WalkGives p ann Q) (h : check p ann = .ok c) :
    ∀ inst ∈ c.instances, ∀ key ∈ p.runtimeKeys inst.1, ∀ t, p.termOf key = some t →
      Q inst.1 inst.2 t := by
  unfold check at h
  dsimp only at h
  split at h
  · cases h
  · next he =>
    injection h with h
    subst h
    obtain ⟨e₁, -⟩ := errs_nil he
    exact fun i hi => (instsQ_of_loop Q hQ e₁ i (List.mem_reverse.1 hi)).terms

end IxCC.Src.Relevance.Proof

/-! ## Semantic preservation of `Relevance.install` (`S2-1`)

`Relevance.install p ann` rewrites only relevance tags (`Binder.rel`, `Binder.propWhen` on `.lam`,
and `Rel` on `.app` and `.letE`) inside runtime terms (`Program.RelEq`). On any unannotated
program (`Program.AllRel`, where every `.app` and `.letE` starts at `Rel.rel`, as produced by
`Src.Ingress` and `Src.Table.ofCert`), every installed tag is at least as irrelevant as the
original (`Rel.MoreIrr`, `Program.RelRefines`).

We prove forward semantic simulation up to `.irr` replacement and post-install stuckness
(`ValIrrSim`, `eval_relRefines_forward`, `install_preserves_eval`, `install_preserves_run`),
readback pullback (`ValIrrSim.readback_pullback`, `install_backward_of_terminates`), and exact
`Sem.Sim` / `Sem.Behaviour.Refines` refinement (`relevance_install_sim`,
`relevance_install_refines`). -/

namespace IxCC.Src

open IxCC.Ixon

/-- `Rel.MoreIrr r r'`: `r'` is at least as irrelevant as `r` at every concrete level assignment.
Holds trivially whenever `r = .rel`. -/
def Rel.MoreIrr (r r' : Rel) : Prop :=
  ∀ ls : Levels, r.irrAt ls = true → r'.irrAt ls = true

theorem Rel.MoreIrr.refl (r : Rel) : Rel.MoreIrr r r := fun _ h => h

theorem Rel.MoreIrr.trans {r₁ r₂ r₃ : Rel} (h₁ : Rel.MoreIrr r₁ r₂)
    (h₂ : Rel.MoreIrr r₂ r₃) : Rel.MoreIrr r₁ r₃ := fun ls h => h₂ ls (h₁ ls h)

theorem Rel.MoreIrr.of_rel (r' : Rel) : Rel.MoreIrr .rel r' := by
  intro ls h
  simp [Rel.irrAt, Rel.irrWhen, PropWhen.holds] at h

namespace Term

/-- `AllRel t`: every application and `let` node inside `t` carries the default `.rel` tag
(as produced by `Src.Ingress`). -/
def AllRel : Term → Prop
  | .var _ | .sort _ | .const .. | .natLit _ | .strLit _ => True
  | .app f a _ r => r = .rel ∧ AllRel f ∧ AllRel a
  | .lam _ d t | .pi _ d t => AllRel d ∧ AllRel t
  | .letE _ _ r ty v b => r = .rel ∧ AllRel ty ∧ AllRel v ∧ AllRel b
  | .proj _ _ e => AllRel e

/-- `RelEq t u`: `t` and `u` are identical except possibly for relevance annotations
(`Binder.rel`, `Binder.propWhen` on `.lam`, and `Rel` on `.app`/`.letE`). -/
inductive RelEq : Term → Term → Prop
  | var (i : Nat) : RelEq (.var i) (.var i)
  | sort (u : Univ) : RelEq (.sort u) (.sort u)
  | const (c : CId) (us : List Univ) : RelEq (.const c us) (.const c us)
  | app {f g a b : Term} (m : Mode) (r r' : Rel) :
      RelEq f g → RelEq a b → RelEq (.app f a m r) (.app g b m r')
  | lam (bd bd' : Binder) {d d' t t' : Term} :
      bd.mode = bd'.mode → RelEq d d' → RelEq t t' → RelEq (.lam bd d t) (.lam bd' d' t')
  | pi (bd : Binder) {d d' t t' : Term} :
      RelEq d d' → RelEq t t' → RelEq (.pi bd d t) (.pi bd d' t')
  | letE (nonDep : Bool) (m : V3.LetMode) (r r' : Rel) {ty ty' v v' b b' : Term} :
      RelEq ty ty' → RelEq v v' → RelEq b b' →
      RelEq (.letE nonDep m r ty v b) (.letE nonDep m r' ty' v' b')
  | proj (s : CId) (i : Nat) {e e' : Term} :
      RelEq e e' → RelEq (.proj s i e) (.proj s i e')
  | natLit (n : Nat) : RelEq (.natLit n) (.natLit n)
  | strLit (s : String) : RelEq (.strLit s) (.strLit s)

theorem RelEq.refl : ∀ t : Term, RelEq t t
  | .var i => .var i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a m r => .app m r r (RelEq.refl f) (RelEq.refl a)
  | .lam b d t => .lam b b rfl (RelEq.refl d) (RelEq.refl t)
  | .pi b d t => .pi b (RelEq.refl d) (RelEq.refl t)
  | .letE nonDep m r ty v b => .letE nonDep m r r (RelEq.refl ty) (RelEq.refl v) (RelEq.refl b)
  | .proj s i e => .proj s i (RelEq.refl e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

theorem RelEq.trans {t u v : Term} (h₁ : RelEq t u) (h₂ : RelEq u v) : RelEq t v := by
  induction h₁ generalizing v with
  | var => exact h₂
  | sort => exact h₂
  | const => exact h₂
  | app m r _ _ _ ihf iha =>
    cases h₂ with
    | app _ _ r'' hf ha => exact .app m r r'' (ihf hf) (iha ha)
  | lam bd _ hm _ _ ihd iht =>
    cases h₂ with
    | lam _ bd'' hm' hd ht => exact .lam bd bd'' (hm.trans hm') (ihd hd) (iht ht)
  | pi bd _ _ ihd iht =>
    cases h₂ with
    | pi _ hd ht => exact .pi bd (ihd hd) (iht ht)
  | letE nonDep m r _ _ _ _ ihty ihv ihb =>
    cases h₂ with
    | letE _ _ _ r'' hty hv hb => exact .letE nonDep m r r'' (ihty hty) (ihv hv) (ihb hb)
  | proj s i _ ihe =>
    cases h₂ with
    | proj _ _ he => exact .proj s i (ihe he)
  | natLit => exact h₂
  | strLit => exact h₂

/-- `RelRefines t u`: monotone strengthening of `RelEq` requiring `Rel.MoreIrr r r'` on every
`.app` and `.letE` node. -/
inductive RelRefines : Term → Term → Prop
  | var (i : Nat) : RelRefines (.var i) (.var i)
  | sort (u : Univ) : RelRefines (.sort u) (.sort u)
  | const (c : CId) (us : List Univ) : RelRefines (.const c us) (.const c us)
  | app {f g a b : Term} (m : Mode) {r r' : Rel} :
      Rel.MoreIrr r r' → RelRefines f g → RelRefines a b →
      RelRefines (.app f a m r) (.app g b m r')
  | lam (bd bd' : Binder) {d d' t t' : Term} :
      bd.mode = bd'.mode → RelRefines d d' → RelRefines t t' →
      RelRefines (.lam bd d t) (.lam bd' d' t')
  | pi (bd : Binder) {d d' t t' : Term} :
      RelRefines d d' → RelRefines t t' → RelRefines (.pi bd d t) (.pi bd d' t')
  | letE (nonDep : Bool) (m : V3.LetMode) {r r' : Rel} {ty ty' v v' b b' : Term} :
      Rel.MoreIrr r r' → RelRefines ty ty' → RelRefines v v' → RelRefines b b' →
      RelRefines (.letE nonDep m r ty v b) (.letE nonDep m r' ty' v' b')
  | proj (s : CId) (i : Nat) {e e' : Term} :
      RelRefines e e' → RelRefines (.proj s i e) (.proj s i e')
  | natLit (n : Nat) : RelRefines (.natLit n) (.natLit n)
  | strLit (s : String) : RelRefines (.strLit s) (.strLit s)

theorem RelRefines.refl : ∀ t : Term, RelRefines t t
  | .var i => .var i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a m r => .app m (Rel.MoreIrr.refl r) (RelRefines.refl f) (RelRefines.refl a)
  | .lam b d t => .lam b b rfl (RelRefines.refl d) (RelRefines.refl t)
  | .pi b d t => .pi b (RelRefines.refl d) (RelRefines.refl t)
  | .letE nonDep m r ty v b =>
      .letE nonDep m (Rel.MoreIrr.refl r) (RelRefines.refl ty) (RelRefines.refl v) (RelRefines.refl b)
  | .proj s i e => .proj s i (RelRefines.refl e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

theorem RelRefines.trans {t u v : Term} (h₁ : RelRefines t u) (h₂ : RelRefines u v) :
    RelRefines t v := by
  induction h₁ generalizing v with
  | var => exact h₂
  | sort => exact h₂
  | const => exact h₂
  | app m hr _ _ ihf iha =>
    cases h₂ with
    | app _ hr' hf ha => exact .app m (hr.trans hr') (ihf hf) (iha ha)
  | lam bd _ hm _ _ ihd iht =>
    cases h₂ with
    | lam _ bd'' hm' hd ht => exact .lam bd bd'' (hm.trans hm') (ihd hd) (iht ht)
  | pi bd _ _ ihd iht =>
    cases h₂ with
    | pi _ hd ht => exact .pi bd (ihd hd) (iht ht)
  | letE nonDep m hr _ _ _ ihty ihv ihb =>
    cases h₂ with
    | letE _ _ hr' hty hv hb => exact .letE nonDep m (hr.trans hr') (ihty hty) (ihv hv) (ihb hb)
  | proj s i _ ihe =>
    cases h₂ with
    | proj _ _ he => exact .proj s i (ihe he)
  | natLit => exact h₂
  | strLit => exact h₂

theorem AllRel.relRefines_of_relEq {t t' : Term} (hall : AllRel t) (heq : RelEq t t') :
    RelRefines t t' := by
  induction heq with
  | var i => exact .var i
  | sort u => exact .sort u
  | const c us => exact .const c us
  | app m r r' _ _ ihf iha =>
    obtain ⟨hr, hf, ha⟩ := hall
    subst hr
    exact .app m (Rel.MoreIrr.of_rel r') (ihf hf) (iha ha)
  | lam bd bd' hm _ _ ihd iht =>
    exact .lam bd bd' hm (ihd hall.1) (iht hall.2)
  | pi bd _ _ ihd iht =>
    exact .pi bd (ihd hall.1) (iht hall.2)
  | letE nonDep m r r' _ _ _ ihty ihv ihb =>
    obtain ⟨hr, hty, hv, hb⟩ := hall
    subst hr
    exact .letE nonDep m (Rel.MoreIrr.of_rel r') (ihty hty) (ihv hv) (ihb hb)
  | proj s i _ ihe =>
    exact .proj s i (ihe hall)
  | natLit n => exact .natLit n
  | strLit s => exact .strLit s

theorem peelLams_relRefines :
    ∀ (n : Nat) {t t' body : Term}, RelRefines t t' → peelLams n t = some body →
      ∃ body', peelLams n t' = some body' ∧ RelRefines body body'
  | 0, _, t', body, ht, h => by
    simp only [peelLams, Option.some.injEq] at h ⊢
    subst h
    exact ⟨t', rfl, ht⟩
  | n + 1, _, _, body, ht, h => by
    cases ht with
    | lam _ _ _ _ hbody =>
      simp only [peelLams] at h ⊢
      exact peelLams_relRefines n hbody h
    | var | sort | const | app | pi | letE | proj | natLit | strLit =>
      simp [peelLams] at h

end Term

/-- Two recursor rule lists differing at most by `Term.RelEq` on RHSs. -/
def RulesRelEq (rs rs' : List Rule) : Prop :=
  rs.length = rs'.length ∧
    ∀ (j : Nat) (r r' : Rule), rs[j]? = some r → rs'[j]? = some r' →
      r.ctor = r'.ctor ∧ r.fields = r'.fields ∧ Term.RelEq r.rhs r'.rhs

/-- Two declarations differing at most by `Term.RelEq` on runtime terms. -/
inductive Decl.RelEq : Decl → Decl → Prop
  | refl (d : Decl) : Decl.RelEq d d
  | defn (kind : DefKind) (safety : DefinitionSafety) (lvls : Nat) (type : Term) {v v' : Term} :
      Term.RelEq v v' → Decl.RelEq (.defn kind safety lvls type v) (.defn kind safety lvls type v')
  | recr (safe k : Bool) (lvls np nmot nmin ni : Nat) (ind : CId) (type : Term)
      {rules rules' : List Rule} : RulesRelEq rules rules' →
      Decl.RelEq (.recr safe k lvls np nmot nmin ni ind rules type)
        (.recr safe k lvls np nmot nmin ni ind rules' type)

def EntryRelEq : Option ConstEntry → Option ConstEntry → Prop
  | some e, some e' => e.ref = e'.ref ∧ e.addr = e'.addr ∧ Decl.RelEq e.decl e'.decl
  | none, none => True
  | _, _ => False

inductive ResolveRelEq : Option Resolve → Option Resolve → Prop
  | refl (r : Option Resolve) : ResolveRelEq r r
  | eqn (thm : CId) {b b' : Term} :
      Term.RelEq b b' → ResolveRelEq (some (.eqn thm b)) (some (.eqn thm b'))

/-- `Program.RelEq p q`: `p` and `q` differ at most by relevance annotations inside definition
values, recursor rule RHSs, and `eqn` bodies. -/
structure Program.RelEq (p q : Program) : Prop where
  size : p.size = q.size
  roots : p.roots = q.roots
  known : p.known = q.known
  recKind : p.table.recKind = q.table.recKind
  lazy : p.table.lazy = q.table.lazy
  inline : p.table.inline = q.table.inline
  opaqueByValue : p.table.opaqueByValue = q.table.opaqueByValue
  guess : p.table.guess = q.table.guess
  resolve : ∀ c, ResolveRelEq (p.table.resolveOf c) (q.table.resolveOf c)
  entry : ∀ c, EntryRelEq (p.entry? c) (q.entry? c)

/-- Two recursor rule lists differing at most by `Term.RelRefines` on RHSs. -/
def RulesRelRefines (rs rs' : List Rule) : Prop :=
  rs.length = rs'.length ∧
    ∀ (j : Nat) (r r' : Rule), rs[j]? = some r → rs'[j]? = some r' →
      r.ctor = r'.ctor ∧ r.fields = r'.fields ∧ Term.RelRefines r.rhs r'.rhs

/-- Two declarations differing at most by `Term.RelRefines` on runtime terms. -/
inductive Decl.RelRefines : Decl → Decl → Prop
  | refl (d : Decl) : Decl.RelRefines d d
  | defn (kind : DefKind) (safety : DefinitionSafety) (lvls : Nat) (type : Term) {v v' : Term} :
      Term.RelRefines v v' →
      Decl.RelRefines (.defn kind safety lvls type v) (.defn kind safety lvls type v')
  | recr (safe k : Bool) (lvls np nmot nmin ni : Nat) (ind : CId) (type : Term)
      {rules rules' : List Rule} : RulesRelRefines rules rules' →
      Decl.RelRefines (.recr safe k lvls np nmot nmin ni ind rules type)
        (.recr safe k lvls np nmot nmin ni ind rules' type)

def EntryRelRefines : Option ConstEntry → Option ConstEntry → Prop
  | some e, some e' => e.ref = e'.ref ∧ e.addr = e'.addr ∧ Decl.RelRefines e.decl e'.decl
  | none, none => True
  | _, _ => False

inductive ResolveRelRefines : Option Resolve → Option Resolve → Prop
  | refl (r : Option Resolve) : ResolveRelRefines r r
  | eqn (thm : CId) {b b' : Term} :
      Term.RelRefines b b' → ResolveRelRefines (some (.eqn thm b)) (some (.eqn thm b'))

/-- `Program.RelRefines p q`: monotone relevance-annotation refinement from `p` to `q`. -/
structure Program.RelRefines (p q : Program) : Prop where
  size : p.size = q.size
  roots : p.roots = q.roots
  known : p.known = q.known
  recKind : p.table.recKind = q.table.recKind
  lazy : p.table.lazy = q.table.lazy
  inline : p.table.inline = q.table.inline
  opaqueByValue : p.table.opaqueByValue = q.table.opaqueByValue
  guess : p.table.guess = q.table.guess
  resolve : ∀ c, ResolveRelRefines (p.table.resolveOf c) (q.table.resolveOf c)
  entry : ∀ c, EntryRelRefines (p.entry? c) (q.entry? c)

/-- Every runtime term of `p` (definition values, recursor rule RHSs, and `eqn` bodies)
has `r = .rel` at every `.app` and `.letE` node. -/
structure Program.AllRel (p : Program) : Prop where
  defns : ∀ c kind safety lvls ty v,
    p.decl? c = some (.defn kind safety lvls ty v) → Term.AllRel v
  rules : ∀ r safe k lvls np nmot nmin ni ind rules ty,
    p.decl? r = some (.recr safe k lvls np nmot nmin ni ind rules ty) →
    ∀ rule ∈ rules, Term.AllRel rule.rhs
  eqns : ∀ c thm b, p.table.resolveOf c = some (.eqn thm b) → Term.AllRel b

theorem RulesRelEq.refl (rs : List Rule) : RulesRelEq rs rs :=
  ⟨rfl, fun _ _ _ h h' => by rw [h] at h'; cases h'; exact ⟨rfl, rfl, Term.RelEq.refl _⟩⟩

theorem RulesRelEq.trans {rs rs' rs'' : List Rule} (h₁ : RulesRelEq rs rs')
    (h₂ : RulesRelEq rs' rs'') : RulesRelEq rs rs'' := by
  refine ⟨h₁.1.trans h₂.1, fun j r r'' hr hr'' => ?_⟩
  have hlen := h₁.1
  have hj : j < rs'.length := by
    have := (List.getElem?_eq_some_iff.1 hr).1
    omega
  obtain ⟨c₁, f₁, m₁⟩ := h₁.2 j r rs'[j] hr (List.getElem?_eq_getElem hj)
  obtain ⟨c₂, f₂, m₂⟩ := h₂.2 j rs'[j] r'' (List.getElem?_eq_getElem hj) hr''
  exact ⟨c₁.trans c₂, f₁.trans f₂, m₁.trans m₂⟩

theorem Decl.RelEq.trans {d d' d'' : Decl} (h₁ : Decl.RelEq d d') (h₂ : Decl.RelEq d' d'') :
    Decl.RelEq d d'' := by
  cases h₁ with
  | refl => exact h₂
  | defn kind safety lvls type hv =>
    cases h₂ with
    | refl => exact .defn kind safety lvls type hv
    | defn _ _ _ _ hv' => exact .defn kind safety lvls type (hv.trans hv')
  | recr safe k lvls np nmot nmin ni ind type hr =>
    cases h₂ with
    | refl => exact .recr safe k lvls np nmot nmin ni ind type hr
    | recr _ _ _ _ _ _ _ _ _ hr' => exact .recr safe k lvls np nmot nmin ni ind type (hr.trans hr')

theorem EntryRelEq.refl : ∀ e : Option ConstEntry, EntryRelEq e e
  | some _ => ⟨rfl, rfl, .refl _⟩
  | none => trivial

theorem EntryRelEq.trans : ∀ {e e' e'' : Option ConstEntry},
    EntryRelEq e e' → EntryRelEq e' e'' → EntryRelEq e e''
  | some _, some _, some _, ⟨r₁, a₁, d₁⟩, ⟨r₂, a₂, d₂⟩ => ⟨r₁.trans r₂, a₁.trans a₂, d₁.trans d₂⟩
  | none, none, none, _, _ => trivial
  | some _, none, _, h, _ => h.elim
  | none, some _, _, h, _ => h.elim
  | some _, some _, none, _, h => h.elim
  | none, none, some _, _, h => h.elim

theorem ResolveRelEq.trans {r r' r'' : Option Resolve} (h₁ : ResolveRelEq r r')
    (h₂ : ResolveRelEq r' r'') : ResolveRelEq r r'' := by
  cases h₁ with
  | refl => exact h₂
  | eqn thm hb =>
    cases h₂ with
    | refl => exact .eqn thm hb
    | eqn _ hb' => exact .eqn thm (hb.trans hb')

theorem Program.RelEq.refl (p : Program) : Program.RelEq p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .refl _, fun _ => EntryRelEq.refl _⟩

theorem Program.RelEq.trans {p q r : Program} (h₁ : Program.RelEq p q)
    (h₂ : Program.RelEq q r) : Program.RelEq p r :=
  ⟨h₁.size.trans h₂.size, h₁.roots.trans h₂.roots, h₁.known.trans h₂.known,
    h₁.recKind.trans h₂.recKind, h₁.lazy.trans h₂.lazy, h₁.inline.trans h₂.inline,
    h₁.opaqueByValue.trans h₂.opaqueByValue, h₁.guess.trans h₂.guess,
    fun c => (h₁.resolve c).trans (h₂.resolve c), fun c => (h₁.entry c).trans (h₂.entry c)⟩

theorem Program.AllRel.relRefines_of_relEq {p q : Program} (hall : Program.AllRel p)
    (heq : Program.RelEq p q) : Program.RelRefines p q where
  size := heq.size
  roots := heq.roots
  known := heq.known
  recKind := heq.recKind
  lazy := heq.lazy
  inline := heq.inline
  opaqueByValue := heq.opaqueByValue
  guess := heq.guess
  resolve c := by
    have hr := heq.resolve c
    generalize hpr : p.table.resolveOf c = rp at hr
    generalize hqr : q.table.resolveOf c = rq at hr
    cases hr with
    | refl => exact .refl rp
    | eqn thm hb => exact .eqn thm ((hall.eqns c thm _ hpr).relRefines_of_relEq hb)
  entry c := by
    have he := heq.entry c
    cases hp : p.entry? c with
    | none =>
      cases hq : q.entry? c with
      | none => trivial
      | some _ => simp only [hp, hq, EntryRelEq] at he
    | some e =>
      cases hq : q.entry? c with
      | none => simp only [hp, hq, EntryRelEq] at he
      | some e' =>
        simp only [hp, hq, EntryRelEq, EntryRelRefines] at he ⊢
        obtain ⟨hr, ha, hd⟩ := he
        refine ⟨hr, ha, ?_⟩
        have hdecl : p.decl? c = some e.decl := by simp [Program.decl?, hp]
        generalize e.decl = d at hd hdecl ⊢
        generalize e'.decl = d' at hd ⊢
        cases hd with
        | refl => exact .refl d
        | defn k s l ty hv =>
          exact .defn k s l ty ((hall.defns c k s l ty _ hdecl).relRefines_of_relEq hv)
        | recr sf kk l np nm nmi ni ind ty hrs =>
          refine .recr sf kk l np nm nmi ni ind ty ⟨hrs.1, fun j r r' hr1 hr2 => ?_⟩
          obtain ⟨hc, hf, hm⟩ := hrs.2 j r r' hr1 hr2
          have hmem : r ∈ _ := List.mem_of_getElem? hr1
          exact ⟨hc, hf, (hall.rules c sf kk l np nm nmi ni ind _ ty hdecl r hmem).relRefines_of_relEq hm⟩

theorem RulesRelRefines.refl (rs : List Rule) : RulesRelRefines rs rs :=
  ⟨rfl, fun _ _ _ h h' => by rw [h] at h'; cases h'; exact ⟨rfl, rfl, Term.RelRefines.refl _⟩⟩

theorem Program.RelRefines.decl? {p q : Program} (h : Program.RelRefines p q) (c : CId) :
    match p.decl? c, q.decl? c with
    | some d, some d' => Decl.RelRefines d d'
    | none, none => True
    | _, _ => False := by
  have he := h.entry c
  simp only [Program.decl?]
  cases hp : p.entry? c with
  | none =>
    cases hq : q.entry? c with
    | none => simp
    | some _ => simp only [hp, hq, EntryRelRefines] at he
  | some e =>
    cases hq : q.entry? c with
    | none => simp only [hp, hq, EntryRelRefines] at he
    | some e' =>
      simp only [hp, hq, EntryRelRefines] at he
      exact he.2.2

theorem Program.RelRefines.headArity {p q : Program} (h : Program.RelRefines p q) (hd : Head) :
    p.headArity hd = q.headArity hd := by
  cases hd with
  | ctor c =>
    have hd := h.decl? c
    simp only [Program.headArity]
    cases hp : p.decl? c with
    | none =>
      cases hq : q.decl? c with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? c with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> rfl
  | quotMk _ | quotLift _ | prim _ | word _ _ | array _ | limb _ => rfl
  | recr r =>
    have hd := h.decl? r
    simp only [Program.headArity]
    cases hp : p.decl? r with
    | none =>
      cases hq : q.decl? r with
      | none => rfl
      | some _ => simp only [hp, hq] at hd
    | some d =>
      cases hq : q.decl? r with
      | none => simp only [hp, hq] at hd
      | some d' => simp only [hp, hq] at hd; cases hd <;> rfl
  | cases c =>
    have hr := h.resolve c
    simp only [Program.headArity]
    generalize p.table.resolveOf c = rp at hr ⊢
    generalize q.table.resolveOf c = rq at hr ⊢
    cases hr with
    | eqn _ _ => rfl
    | refl =>
      cases rp with
      | none => rfl
      | some res =>
        cases res with
        | case rc =>
          have hd := h.decl? rc
          cases hpr : p.decl? rc with
          | none =>
            cases hqr : q.decl? rc with
            | none => simp only [hpr, hqr]
            | some _ => simp only [hpr, hqr] at hd
          | some d =>
            cases hqr : q.decl? rc with
            | none => simp only [hpr, hqr] at hd
            | some d' => simp only [hpr, hqr] at hd ⊢; cases hd <;> rfl
        | _ => rfl

theorem Program.RelRefines.isQuotCtor {p q : Program} (h : Program.RelRefines p q) (c : CId) :
    p.isQuotCtor c = q.isQuotCtor c := by
  have hd := h.decl? c
  simp only [Program.isQuotCtor]
  cases hp : p.decl? c with
  | none =>
    cases hq : q.decl? c with
    | none => rfl
    | some _ => simp only [hp, hq] at hd
  | some d =>
    cases hq : q.decl? c with
    | none => simp only [hp, hq] at hd
    | some d' => simp only [hp, hq] at hd; cases hd <;> rfl

theorem Program.RelRefines.recKindOf {p q : Program} (h : Program.RelRefines p q) (r : CId) :
    p.table.recKindOf r = q.table.recKindOf r := by
  simp only [Table.recKindOf, h.recKind]

theorem Program.RelRefines.isOpaqueByValue {p q : Program} (h : Program.RelRefines p q) (c : CId) :
    p.table.isOpaqueByValue c = q.table.isOpaqueByValue c := by
  simp only [Table.isOpaqueByValue, h.opaqueByValue]

private theorem rulesSet_relEq {rules : List Rule} {j : Nat} {rule : Rule}
    (hj : rules[j]? = some rule) {t : Term} (hm : Term.RelEq rule.rhs t) :
    RulesRelEq rules (rules.set j { rule with rhs := t }) := by
  refine ⟨(List.length_set ..).symm, fun i r r' hr hr' => ?_⟩
  by_cases hij : j = i
  · subst hij
    rw [hj, Option.some.injEq] at hr
    subst hr
    have hlt : j < rules.length := (List.getElem?_eq_some_iff.1 hj).1
    rw [List.getElem?_set_self hlt, Option.some.injEq] at hr'
    subst hr'
    exact ⟨rfl, rfl, hm⟩
  · rw [List.getElem?_set_ne hij, hr, Option.some.injEq] at hr'
    subst hr'
    exact ⟨rfl, rfl, Term.RelEq.refl _⟩

theorem setTerm_relEq (p : Program) (key : TermKey) (t : Term)
    (h : ∀ t₀, p.termOf key = some t₀ → Term.RelEq t₀ t) :
    Program.RelEq p (p.setTerm key t) := by
  cases key with
  | value c =>
    simp only [Program.setTerm]
    split
    · next e he =>
      split
      · next kind safety lvls type v hd =>
        have hv : Term.RelEq v t := h v (by simp [Program.termOf, Program.decl?, he, hd])
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .refl _, fun c' => ?_⟩
        show EntryRelEq (p.consts.get? c') ((p.consts.insert c _).get? c')
        rw [NatMap.get?_insert]
        split
        · next hcc =>
          subst hcc
          have he' : p.consts.get? c' = some e := he
          rw [he']
          refine ⟨rfl, rfl, ?_⟩
          show Decl.RelEq e.decl _
          rw [hd]
          exact .defn kind safety lvls type hv
        · exact EntryRelEq.refl _
      · exact .refl p
    · exact .refl p
  | eqn c =>
    simp only [Program.setTerm]
    split
    · next thm b hr =>
      have hb : Term.RelEq b t := h b (by simp [Program.termOf, hr])
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c' => ?_, fun _ => EntryRelEq.refl _⟩
      show ResolveRelEq (p.table.resolve.get? c') ((p.table.resolve.insert c (.eqn thm t)).get? c')
      rw [NatMap.get?_insert]
      split
      · next hcc =>
        subst hcc
        have hr' : p.table.resolve.get? c' = some (.eqn thm b) := hr
        rw [hr']
        exact .eqn thm hb
      · exact .refl _
    · exact .refl p
  | rule r j =>
    simp only [Program.setTerm]
    split
    · next e he =>
      split
      · next safe k lvls np nmot nmin ni ind rules type hd =>
        split
        · next rule hj =>
          have hm : Term.RelEq rule.rhs t :=
            h rule.rhs (by simp [Program.termOf, Program.decl?, he, hd, hj])
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .refl _, fun c' => ?_⟩
          show EntryRelEq (p.consts.get? c') ((p.consts.insert r _).get? c')
          rw [NatMap.get?_insert]
          split
          · next hcc =>
            subst hcc
            have he' : p.consts.get? c' = some e := he
            rw [he']
            refine ⟨rfl, rfl, ?_⟩
            show Decl.RelEq e.decl _
            rw [hd]
            exact .recr safe k lvls np nmot nmin ni ind type (rulesSet_relEq hj hm)
          · exact EntryRelEq.refl _
        · exact .refl p
      · exact .refl p
    · exact .refl p

/-! ### Value simulation under relevance installation (`ValIrrSim`) -/

mutual

/-- Value simulation between pre-install `p` and post-install `q`: `q` may replace any value with
`.irr` (from newly marked irrelevant positions), and otherwise preserves constructors, literals,
strings, closures (up to `Term.RelRefines`), and partial applications. -/
inductive ValIrrSim (p q : Program) : Value → Value → Prop
  | irr_right (v : Value) (t' : Option Term) (ρ' : Env) (ls' : Levels) :
      ValIrrSim p q v (.irr t' ρ' ls')
  | lit (n : Nat) : ValIrrSim p q (.lit n) (.lit n)
  | str (s : String) : ValIrrSim p q (.str s) (.str s)
  | con (c : CId) (ls : Levels) {ps ps' : List Slot} {fs fs' : List Value} :
      SlotsIrrSim p q ps ps' → ValsIrrSim p q fs fs' →
      ValIrrSim p q (.con c ls ps fs) (.con c ls ps' fs')
  | clo (b b' : Binder) {d d' body body' : Term} {ρ ρ' : Env} (ls : Levels) :
      Term.RelRefines d d' → Term.RelRefines body body' → SlotsIrrSim p q ρ ρ' →
      ValIrrSim p q (.clo b d body ρ ls) (.clo b' d' body' ρ' ls)
  | pap (h : Head) (ls : Levels) {args args' : List Slot} :
      SlotsIrrSim p q args args' →
      ValIrrSim p q (.pap h ls args) (.pap h ls args')

inductive SlotIrrSim (p q : Program) : Slot → Slot → Prop
  | irr_right (s : Slot) (t' : Option Term) (ρ' : Env) (ls' : Levels) :
      SlotIrrSim p q s (.val (.irr t' ρ' ls'))
  | val {v v' : Value} : ValIrrSim p q v v' → SlotIrrSim p q (.val v) (.val v')
  | name {t t' : Term} {ρ ρ' : Env} (ls : Levels) :
      Term.RelRefines t t' → SlotsIrrSim p q ρ ρ' →
      SlotIrrSim p q (.name t ρ ls) (.name t' ρ' ls)

inductive SlotsIrrSim (p q : Program) : List Slot → List Slot → Prop
  | nil : SlotsIrrSim p q [] []
  | cons {s s' : Slot} {ss ss' : List Slot} :
      SlotIrrSim p q s s' → SlotsIrrSim p q ss ss' →
      SlotsIrrSim p q (s :: ss) (s' :: ss')

inductive ValsIrrSim (p q : Program) : List Value → List Value → Prop
  | nil : ValsIrrSim p q [] []
  | cons {v v' : Value} {vs vs' : List Value} :
      ValIrrSim p q v v' → ValsIrrSim p q vs vs' →
      ValsIrrSim p q (v :: vs) (v' :: vs')

end

mutual

theorem ValIrrSim.refl (p q : Program) : ∀ v : Value, ValIrrSim p q v v
  | .lit n => .lit n
  | .str s => .str s
  | .con c ls ps fs => .con c ls (SlotsIrrSim.refl p q ps) (ValsIrrSim.refl p q fs)
  | .clo b d body ρ ls =>
      .clo b b ls (Term.RelRefines.refl d) (Term.RelRefines.refl body) (SlotsIrrSim.refl p q ρ)
  | .pap h ls args => .pap h ls (SlotsIrrSim.refl p q args)
  | .irr t ρ ls => .irr_right (.irr t ρ ls) t ρ ls

theorem SlotIrrSim.refl (p q : Program) : ∀ s : Slot, SlotIrrSim p q s s
  | .val v => .val (ValIrrSim.refl p q v)
  | .name t ρ ls => .name ls (Term.RelRefines.refl t) (SlotsIrrSim.refl p q ρ)

theorem SlotsIrrSim.refl (p q : Program) : ∀ ss : List Slot, SlotsIrrSim p q ss ss
  | [] => .nil
  | s :: ss => .cons (SlotIrrSim.refl p q s) (SlotsIrrSim.refl p q ss)

theorem ValsIrrSim.refl (p q : Program) : ∀ vs : List Value, ValsIrrSim p q vs vs
  | [] => .nil
  | v :: vs => .cons (ValIrrSim.refl p q v) (ValsIrrSim.refl p q vs)

end

section RelSimHelpers

variable {p q : Program}

theorem SlotsIrrSim.length : ∀ {ss ss' : List Slot}, SlotsIrrSim p q ss ss' → ss.length = ss'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem ValsIrrSim.length : ∀ {vs vs' : List Value}, ValsIrrSim p q vs vs' → vs.length = vs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem SlotsIrrSim.append : ∀ {as as' bs bs' : List Slot},
    SlotsIrrSim p q as as' → SlotsIrrSim p q bs bs' → SlotsIrrSim p q (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons h ha, hb => .cons h (ha.append hb)

theorem ValsIrrSim.append : ∀ {as as' bs bs' : List Value},
    ValsIrrSim p q as as' → ValsIrrSim p q bs bs' → ValsIrrSim p q (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons h ha, hb => .cons h (ha.append hb)

theorem SlotsIrrSim.take : ∀ (n : Nat) {ss ss' : List Slot},
    SlotsIrrSim p q ss ss' → SlotsIrrSim p q (ss.take n) (ss'.take n)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons h hs => .cons h (hs.take n)

theorem SlotsIrrSim.drop : ∀ (n : Nat) {ss ss' : List Slot},
    SlotsIrrSim p q ss ss' → SlotsIrrSim p q (ss.drop n) (ss'.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ hs => hs.drop n

theorem SlotsIrrSim.reverse : ∀ {ss ss' : List Slot},
    SlotsIrrSim p q ss ss' → SlotsIrrSim p q ss.reverse ss'.reverse
  | _, _, .nil => .nil
  | _, _, .cons h hs => by
    simp only [List.reverse_cons]
    exact hs.reverse.append (.cons h .nil)

theorem SlotsIrrSim.getElem?_some : ∀ {ss ss' : List Slot} {i : Nat} {s : Slot},
    SlotsIrrSim p q ss ss' → ss[i]? = some s →
    ∃ s', ss'[i]? = some s' ∧ SlotIrrSim p q s s'
  | _, _, _, _, .nil, h => by simp at h
  | _, _, 0, _, .cons hs _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hs⟩
  | _, _, i + 1, _, .cons _ hrest, h => hrest.getElem?_some h

theorem ValsIrrSim.getElem?_some : ∀ {vs vs' : List Value} {i : Nat} {v : Value},
    ValsIrrSim p q vs vs' → vs[i]? = some v →
    ∃ v', vs'[i]? = some v' ∧ ValIrrSim p q v v'
  | _, _, _, _, .nil, h => by simp at h
  | _, _, 0, _, .cons hv _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hv⟩
  | _, _, i + 1, _, .cons _ hrest, h => hrest.getElem?_some h

theorem ValsIrrSim.getElem?_some_right : ∀ {vs vs' : List Value} {i : Nat} {v' : Value},
    ValsIrrSim p q vs vs' → vs'[i]? = some v' →
    ∃ v, vs[i]? = some v ∧ ValIrrSim p q v v'
  | _, _, _, _, .nil, h => by simp at h
  | _, _, 0, _, .cons hv _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hv⟩
  | _, _, i + 1, _, .cons _ hrest, h => hrest.getElem?_some_right h

theorem SlotsIrrSim.getD : ∀ {ss ss' : List Slot} (i : Nat) {d d' : Slot},
    SlotsIrrSim p q ss ss' → SlotIrrSim p q d d' →
    SlotIrrSim p q (ss.getD i d) (ss'.getD i d')
  | _, _, _, _, _, .nil, hd => by simpa [List.getD] using hd
  | _, _, 0, _, _, .cons hs _, _ => by simpa [List.getD] using hs
  | _, _, i + 1, _, _, .cons _ hrest, hd => by simpa [List.getD] using hrest.getD i hd

theorem ValsIrrSim.getD : ∀ {vs vs' : List Value} (i : Nat) {d d' : Value},
    ValsIrrSim p q vs vs' → ValIrrSim p q d d' →
    ValIrrSim p q (vs.getD i d) (vs'.getD i d')
  | _, _, _, _, _, .nil, hd => by simpa [List.getD] using hd
  | _, _, 0, _, _, .cons hv _, _ => by simpa [List.getD] using hv
  | _, _, i + 1, _, _, .cons _ hrest, hd => by simpa [List.getD] using hrest.getD i hd

theorem ValsIrrSim.dropLast : ∀ {vs vs' : List Value},
    ValsIrrSim p q vs vs' → ValsIrrSim p q vs.dropLast vs'.dropLast
  | _, _, .nil => .nil
  | _, _, .cons _ .nil => .nil
  | _, _, .cons h1 (.cons h2 hrest) => .cons h1 (ValsIrrSim.dropLast (.cons h2 hrest))

theorem ValsIrrSim.set : ∀ {vs vs' : List Value} (i : Nat) {v v' : Value},
    ValsIrrSim p q vs vs' → ValIrrSim p q v v' →
    ValsIrrSim p q (vs.set i v) (vs'.set i v')
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, 0, _, _, .cons _ hrest, hv => .cons hv hrest
  | _, _, i + 1, _, _, .cons h1 hrest, hv => .cons h1 (hrest.set i hv)

theorem ValsIrrSim.map_val : ∀ {vs vs' : List Value},
    ValsIrrSim p q vs vs' → SlotsIrrSim p q (vs.map .val) (vs'.map .val)
  | _, _, .nil => .nil
  | _, _, .cons hv hrest => .cons (.val hv) hrest.map_val

theorem ValIrrSim.lit_right_eq {v : Value} {n : Nat} (h : ValIrrSim p q v (.lit n)) :
    v = .lit n := by
  cases h; rfl

theorem ValIrrSim.str_right_eq {v : Value} {s : String} (h : ValIrrSim p q v (.str s)) :
    v = .str s := by
  cases h; rfl

theorem ValIrrSim.nullary_con_right_eq {v : Value} {c : CId} {ls : Levels}
    (h : ValIrrSim p q v (.con c ls [] [])) : v = .con c ls [] [] := by
  cases h with
  | con _ _ hps hfs => cases hps; cases hfs; rfl

mutual

/-- **Readback pullback under `ValIrrSim`**: any defined `readback` observation on the post-install
value `v'` (which cannot contain `.irr` in any retained field) pulls back verbatim to `v`. -/
theorem ValIrrSim.readback_pullback (hPQ : Program.RelRefines p q)
    (keep : CId → Levels → Nat → Bool) :
    ∀ {v v' : Value} {o : IxCC.Sem.Obs},
      ValIrrSim p q v v' → readback q keep v' = some o → readback p keep v = some o
  | _, _, _, .irr_right .., h => by simp [readback] at h
  | _, _, _, .lit n, h => h
  | _, _, _, .str s, h => h
  | _, _, _, .clo .., h => by simp [readback] at h
  | _, _, _, .pap .., h => by simp [readback] at h
  | _, _, o, .con c ls _ hfs, h => by
    have htag : (match p.decl? c with | some (.ctor _ _ _ cidx _ _ _) => cidx | _ => 0) =
        (match q.decl? c with | some (.ctor _ _ _ cidx _ _ _) => cidx | _ => 0) := by
      have hd := hPQ.decl? c
      cases hp : p.decl? c with
      | none =>
        cases hq : q.decl? c with
        | none => rfl
        | some _ => simp only [hp, hq] at hd
      | some d =>
        cases hq : q.decl? c with
        | none => simp only [hp, hq] at hd
        | some d' => simp only [hp, hq] at hd; cases hd <;> rfl
    simp only [readback, bind, Option.bind] at h ⊢
    cases hrf : readbackFields q keep c ls 0 _ with
    | none => rw [hrf] at h; cases h
    | some os =>
      rw [hrf] at h
      rw [ValsIrrSim.readbackFields_pullback hPQ keep c ls 0 hfs hrf]
      exact (congrArg (fun tag => some (IxCC.Sem.Obs.ctor tag os)) htag).trans h

theorem ValsIrrSim.readbackFields_pullback (hPQ : Program.RelRefines p q)
    (keep : CId → Levels → Nat → Bool) (c : CId) (ls : Levels) :
    ∀ (i : Nat) {fs fs' : List Value} {os : List IxCC.Sem.Obs},
      ValsIrrSim p q fs fs' → readbackFields q keep c ls i fs' = some os →
      readbackFields p keep c ls i fs = some os
  | _, _, _, _, .nil, h => h
  | i, _, _, os, .cons hv hrest, h => by
    simp only [readbackFields, bind, Option.bind] at h ⊢
    cases hrf : readbackFields q keep c ls (i + 1) _ with
    | none => rw [hrf] at h; cases h
    | some rest =>
      rw [hrf] at h
      rw [ValsIrrSim.readbackFields_pullback hPQ keep c ls (i + 1) hrest hrf]
      by_cases hk : keep c ls i = true
      · simp only [hk, ↓reduceIte] at h ⊢
        cases hrv : readback q keep _ with
        | none => rw [hrv] at h; cases h
        | some o0 =>
          rw [hrv] at h
          rw [ValIrrSim.readback_pullback hPQ keep hv hrv]
          exact h
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact h

end

theorem ValIrrSim.readbackAll_pullback (hPQ : Program.RelRefines p q)
    {v v' : Value} {o : IxCC.Sem.Obs}
    (h : ValIrrSim p q v v') (hrb : readbackAll q v' = some o) :
    readbackAll p v = some o :=
  h.readback_pullback hPQ (fun _ _ _ => true) hrb

private theorem ite_pos_rel {α : Sort _} {P : Prop} [Decidable P] (h : P) (x y : α) :
    (if P then x else y) = x := by simp [h]

private theorem ite_neg_rel {α : Sort _} {P : Prop} [Decidable P] (h : ¬ P) (x y : α) :
    (if P then x else y) = y := by simp [h]

/-- Related values have related constructor forms (E9): a string literal's is the same on both
sides, as the pins are. -/
private theorem valIrrSim_ctorForm (hPQ : Program.RelRefines p q) {v v' : Value}
    (hv : ValIrrSim p q v v') : ValIrrSim p q (p.ctorForm v) (q.ctorForm v') := by
  by_cases hs : ∃ t, v = .str t
  · obtain ⟨t, rfl⟩ := hs
    cases hv with
    | irr_right => exact .irr_right _ _ _ _
    | str t =>
      simp only [Program.ctorForm, Program.strExpand?_congr hPQ.known]
      exact ValIrrSim.refl p q _
  · have h1 : p.ctorForm v = v := by
      cases v <;> first | rfl | exact absurd ⟨_, rfl⟩ hs
    have h2 : q.ctorForm v' = v' := by
      cases hv <;> first | rfl | exact absurd ⟨_, rfl⟩ hs
    rw [h1, h2]
    exact hv

private theorem projectField_relRefines (hPQ : Program.RelRefines p q) {s i : Nat}
    {v v' w : Value} (hv : ValIrrSim p q v v') (hp : p.projectField s i v = .ok w) :
    (∃ w', q.projectField s i v' = .ok w' ∧ ValIrrSim p q w w') ∨
    q.projectField s i v' = .stuck := by
  rw [← Program.projectField_ctorForm] at hp
  rw [← Program.projectField_ctorForm]
  have hv2 := valIrrSim_ctorForm hPQ hv
  generalize hw : p.ctorForm v = u at hp hv2
  generalize q.ctorForm v' = u' at hv2 ⊢
  cases hv2 with
  | irr_right _ _ _ _ => exact .inr rfl
  | @con c ls _ _ fs fs' _ hfs =>
    have hd := hPQ.decl? s
    simp only [Program.projectField] at hp ⊢
    cases hps : p.decl? s with
    | none => simp only [hps] at hp; cases hp
    | some d =>
      cases hqs : q.decl? s with
      | none => simp only [hps, hqs] at hd
      | some d' =>
        simp only [hps, hqs] at hd hp ⊢
        cases hd with
        | refl =>
          cases d with
          | induct _ _ _ _ _ ctors =>
            by_cases hc : (ctors.length == 1 && ctors.head? == some c) = true
            · simp only [ite_pos_rel hc] at hp ⊢
              cases hget : fs[i]? with
              | none => rw [hget] at hp; cases hp
              | some x =>
                rw [hget] at hp
                simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hp
                subst hp
                obtain ⟨x', hx', hxx'⟩ := hfs.getElem?_some hget
                exact .inl ⟨x', by simp [hx', IxCC.Sem.Result.ofOption], hxx'⟩
            · simp only [ite_neg_rel hc] at hp; cases hp
          | _ => cases hp
        | defn _ _ _ _ _ => cases hp
        | recr _ _ _ _ _ _ _ _ _ _ => cases hp
  | str t => simp [Program.projectField, Program.ctorForm_str hw] at hp
  | _ => simp [Program.projectField] at hp

private theorem selectRule_relRefines (hPQ : Program.RelRefines p q) {ind np : CId}
    {v v' : Value} {j : Nat} {fs : List Slot}
    (hv : ValIrrSim p q v v') (hs : p.selectRule ind np v = some (j, fs)) :
    (∃ fs', q.selectRule ind np v' = some (j, fs') ∧ SlotsIrrSim p q fs fs') ∨
    q.selectRule ind np v' = none := by
  rw [← Program.selectRule_ctorForm] at hs
  rw [← Program.selectRule_ctorForm]
  have hv2 := valIrrSim_ctorForm hPQ hv
  generalize hw : p.ctorForm v = u at hs hv2
  generalize q.ctorForm v' = u' at hv2 ⊢
  cases hv2 with
  | irr_right _ _ _ _ => exact .inr rfl
  | lit n =>
    simp only [Program.selectRule, hPQ.known] at hs ⊢
    exact .inl ⟨fs, hs, SlotsIrrSim.refl p q fs⟩
  | @con c ls ps ps' fs0 fs0' hps hfs =>
    have hd := hPQ.decl? c
    simp only [Program.selectRule] at hs ⊢
    cases hpc : p.decl? c with
    | none => simp only [hpc] at hs; cases hs
    | some d =>
      cases hqc : q.decl? c with
      | none => simp only [hpc, hqc] at hd
      | some d' =>
        simp only [hpc, hqc] at hd hs ⊢
        cases hd with
        | refl =>
          cases d with
          | ctor _ _ ind' cidx _ _ _ =>
            rw [hps.length] at hs
            by_cases hc : (ind' == ind && ps'.length == np) = true
            · simp only [ite_pos_rel hc, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              exact .inl ⟨_, by simp only [ite_pos_rel hc], hfs.map_val⟩
            · simp only [ite_neg_rel hc] at hs; cases hs
          | _ => cases hs
        | defn _ _ _ _ _ => cases hs
        | recr _ _ _ _ _ _ _ _ _ _ => cases hs
  | str t => simp [Program.selectRule, Program.ctorForm_str hw] at hs
  | _ => simp [Program.selectRule] at hs

private theorem litArgs_relRefines : ∀ {vs vs' : List Value} {ns : List Nat},
    ValsIrrSim p q vs vs' → litArgs vs = some ns → litArgs vs' = some ns ∨ litArgs vs' = none
  | _, _, _, .nil, h => .inl h
  | _, _, _, .cons hv hrest, h => by
    cases hv with
    | irr_right _ _ _ _ => exact .inr rfl
    | lit n =>
      simp only [litArgs, Option.map_eq_some_iff] at h
      obtain ⟨ns', hns', rfl⟩ := h
      rcases litArgs_relRefines hrest hns' with h' | h'
      · exact .inl (by simp [litArgs, h'])
      · exact .inr (by simp [litArgs, h'])
    | _ => simp [litArgs] at h

private theorem asWord?_relRefines (hPQ : Program.RelRefines p q) {w : Width}
    {v v' : Value} {n : Nat} (hv : ValIrrSim p q v v') (hw : p.asWord? w v = some n) :
    q.asWord? w v' = some n ∨ q.asWord? w v' = none := by
  cases hv with
  | irr_right _ _ _ _ => exact .inr rfl
  | con c ls hps hfs =>
    cases hps with
    | cons _ _ => simp [Program.asWord?] at hw
    | nil =>
      cases hfs with
      | nil => simp [Program.asWord?] at hw
      | cons h1 hnil1 =>
        cases hnil1 with
        | cons _ _ => simp [Program.asWord?] at hw
        | nil =>
          cases h1 with
          | irr_right _ _ _ _ => exact .inr rfl
          | con c' ls' hps' hfs' =>
            cases hps' with
            | nil => simp [Program.asWord?] at hw
            | cons _ hps'nil =>
              cases hps'nil with
              | cons _ _ => simp [Program.asWord?] at hw
              | nil =>
                cases hfs' with
                | nil => simp [Program.asWord?] at hw
                | cons h2 hnil2 =>
                  cases hnil2 with
                  | cons _ _ => simp [Program.asWord?] at hw
                  | nil =>
                    cases h2 with
                    | irr_right _ _ _ _ => exact .inr rfl
                    | con c'' ls'' hps'' hfs'' =>
                      cases hps'' with
                      | nil => simp [Program.asWord?] at hw
                      | cons _ hps''nil =>
                        cases hps''nil with
                        | cons _ _ => simp [Program.asWord?] at hw
                        | nil =>
                          cases hfs'' with
                          | nil => simp [Program.asWord?] at hw
                          | cons hlit hrest =>
                            cases hrest with
                            | nil => simp [Program.asWord?] at hw
                            | cons _ hnil3 =>
                              cases hnil3 with
                              | cons _ _ => simp [Program.asWord?] at hw
                              | nil =>
                                cases hlit with
                                | irr_right _ _ _ _ => exact .inr rfl
                                | lit m =>
                                  simp only [Program.asWord?, Program.wordCtor?, hPQ.known] at hw ⊢
                                  exact .inl hw
                                | _ => simp [Program.asWord?] at hw
                    | _ => simp [Program.asWord?] at hw
          | _ => simp [Program.asWord?] at hw
  | _ => simp [Program.asWord?] at hw

private theorem asBool?_relRefines (hPQ : Program.RelRefines p q) {v v' : Value} {b : Bool}
    (hv : ValIrrSim p q v v') (hb : p.asBool? v = some b) :
    q.asBool? v' = some b ∨ q.asBool? v' = none := by
  cases hv with
  | irr_right _ _ _ _ => exact .inr rfl
  | con c ls hps hfs =>
    cases ls with
    | cons _ _ => simp [Program.asBool?] at hb
    | nil =>
      cases hps with
      | cons _ _ => simp [Program.asBool?] at hb
      | nil =>
        cases hfs with
        | cons _ _ => simp [Program.asBool?] at hb
        | nil =>
          simp only [Program.asBool?, hPQ.known] at hb ⊢
          exact .inl hb
  | _ => simp [Program.asBool?] at hb

private theorem asList?_relRefines (hPQ : Program.RelRefines p q) :
    ∀ {v v' : Value} {xs : List Value},
      ValIrrSim p q v v' → p.asList? v = some xs →
      (∃ xs', q.asList? v' = some xs' ∧ ValsIrrSim p q xs xs') ∨ q.asList? v' = none
  | _, _, _, .irr_right .., _ => .inr rfl
  | _, _, xs, .con c ls hps hfs, h => by
    cases hps with
    | nil => simp [Program.asList?] at h
    | cons _ hpsNil =>
      cases hpsNil with
      | cons _ _ => simp [Program.asList?] at h
      | nil =>
        cases hfs with
        | nil =>
          simp only [Program.asList?, hPQ.known] at h ⊢
          by_cases hc : (some c == q.known.listNil && ls == [0]) = true
          · simp only [ite_pos_rel hc, Option.some.injEq] at h ⊢
            subst h
            exact .inl ⟨[], rfl, .nil⟩
          · simp only [ite_neg_rel hc] at h; cases h
        | cons hx hrest =>
          cases hrest with
          | nil => simp [Program.asList?] at h
          | cons htl hnil =>
            cases hnil with
            | cons _ _ => simp [Program.asList?] at h
            | nil =>
              simp only [Program.asList?, hPQ.known] at h ⊢
              by_cases hc : (some c == q.known.listCons && ls == [0]) = true
              · simp only [ite_pos_rel hc, Option.map_eq_some_iff] at h ⊢
                obtain ⟨tl, htl', rfl⟩ := h
                rcases asList?_relRefines hPQ htl htl' with ⟨tl', htl'', htlSim⟩ | htlNone
                · exact .inl ⟨_ :: tl', ⟨tl', htl'', rfl⟩, .cons hx htlSim⟩
                · exact .inr (by simp [htlNone])
              · simp only [ite_neg_rel hc] at h; cases h
  | _, _, _, .lit _, h | _, _, _, .str _, h | _, _, _, .clo .., h | _, _, _, .pap .., h => by
    simp [Program.asList?] at h

private theorem asArray?_relRefines (hPQ : Program.RelRefines p q) {v v' : Value}
    {xs : List Value} (hv : ValIrrSim p q v v') (ha : p.asArray? v = some xs) :
    (∃ xs', q.asArray? v' = some xs' ∧ ValsIrrSim p q xs xs') ∨ q.asArray? v' = none := by
  cases hv with
  | irr_right _ _ _ _ => exact .inr rfl
  | con c ls hps hfs =>
    cases hps with
    | nil => simp [Program.asArray?] at ha
    | cons _ hpsNil =>
      cases hpsNil with
      | cons _ _ => simp [Program.asArray?] at ha
      | nil =>
        cases hfs with
        | nil => simp [Program.asArray?] at ha
        | cons hl hnil =>
          cases hnil with
          | cons _ _ => simp [Program.asArray?] at ha
          | nil =>
            simp only [Program.asArray?, hPQ.known] at ha ⊢
            by_cases hc : (some c == q.known.arrayMk && ls == [0]) = true
            · simp only [ite_pos_rel hc] at ha ⊢
              exact asList?_relRefines hPQ hl ha
            · simp only [ite_neg_rel hc] at ha; cases ha
  | _ => simp [Program.asArray?] at ha

private theorem mkList?_relRefines (hPQ : Program.RelRefines p q) {sα sα' : Slot}
    (hsα : SlotIrrSim p q sα sα') :
    ∀ {xs xs' : List Value} {v : Value},
      ValsIrrSim p q xs xs' → p.mkList? sα xs = some v →
      ∃ v', q.mkList? sα' xs' = some v' ∧ ValIrrSim p q v v'
  | _, _, v, .nil, h => by
    simp only [Program.mkList?, hPQ.known, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at h ⊢
    obtain ⟨cNil, hc, rfl⟩ := h
    exact ⟨_, ⟨cNil, hc, rfl⟩, .con cNil [0] (.cons hsα .nil) .nil⟩
  | _, _, v, .cons hx hrest, h => by
    simp only [Program.mkList?, hPQ.known, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at h ⊢
    obtain ⟨cCons, hc, tl, htl, rfl⟩ := h
    obtain ⟨tl', htl', htlSim⟩ := mkList?_relRefines hPQ hsα hrest htl
    exact ⟨_, ⟨cCons, hc, tl', htl', rfl⟩, .con cCons [0] (.cons hsα .nil) (.cons hx (.cons htlSim .nil))⟩

private theorem mkArray?_relRefines (hPQ : Program.RelRefines p q) {sα sα' : Slot}
    (hsα : SlotIrrSim p q sα sα') {xs xs' : List Value} {v : Value}
    (hxs : ValsIrrSim p q xs xs') (h : p.mkArray? sα xs = some v) :
    ∃ v', q.mkArray? sα' xs' = some v' ∧ ValIrrSim p q v v' := by
  simp only [Program.mkArray?, hPQ.known, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq] at h ⊢
  obtain ⟨cMk, hc, l, hl, rfl⟩ := h
  obtain ⟨l', hl', hlSim⟩ := mkList?_relRefines hPQ hsα hxs hl
  exact ⟨_, ⟨cMk, hc, l', hl', rfl⟩, .con cMk [0] (.cons hsα .nil) (.cons hlSim .nil)⟩

private theorem wordValue_relRefines (hPQ : Program.RelRefines p q) {w : Width} {op : WordOp}
    {vs vs' : List Value} {v : Value} (hvs : ValsIrrSim p q vs vs')
    (hw : p.wordValue w op vs = .ok v) :
    q.wordValue w op vs' = .ok v ∨ q.wordValue w op vs' = .stuck := by
  have hwr : p.wordResult = q.wordResult := by
    funext r; cases r <;> simp [Program.wordResult, Program.mkWord?, Program.wordCtor?, hPQ.known]
  cases hvs with
  | nil => simp [Program.wordValue] at hw
  | @cons v1 v1' _ _ h1 hrest =>
    cases hrest with
    | nil =>
      simp only [Program.wordValue] at hw ⊢
      by_cases har : (op.arity != 1) = true
      · simp only [ite_pos_rel har] at hw; cases hw
      · simp only [ite_neg_rel har] at hw ⊢
        cases op with
        | ofNat =>
          cases h1 with
          | irr_right _ _ _ _ => exact .inr rfl
          | lit n => rw [← hwr]; exact .inl hw
          | _ => simp at hw
        | _ =>
          dsimp only at hw ⊢
          cases haw : p.asWord? w v1 with
          | none => simp [haw] at hw
          | some x =>
            simp only [haw] at hw
            rcases asWord?_relRefines hPQ h1 haw with haw' | haw'
            · simp only [haw', ← hwr]; exact .inl hw
            · simp [haw']
    | @cons v2 v2' _ _ h2 hrest2 =>
      cases hrest2 with
      | nil =>
        simp only [Program.wordValue] at hw ⊢
        by_cases har : (op.arity != 2) = true
        · simp only [ite_pos_rel har] at hw; cases hw
        · simp only [ite_neg_rel har] at hw ⊢
          cases haw1 : p.asWord? w v1 with
          | none => simp [haw1] at hw
          | some x =>
            simp only [haw1] at hw
            cases haw2 : p.asWord? w v2 with
            | none => simp [haw2] at hw
            | some y =>
              simp only [haw2] at hw
              rcases asWord?_relRefines hPQ h1 haw1 with haw1' | haw1'
              · rcases asWord?_relRefines hPQ h2 haw2 with haw2' | haw2'
                · simp only [haw1', haw2', ← hwr]; exact .inl hw
                · simp [haw1', haw2']
              · simp [haw1']
      | @cons v3 v3' _ _ h3 hrest3 =>
        cases hrest3 with
        | nil =>
          simp only [Program.wordValue] at hw ⊢
          by_cases har : (op.arity != 3) = true
          · simp only [ite_pos_rel har] at hw; cases hw
          · simp only [ite_neg_rel har] at hw ⊢
            cases haw1 : p.asWord? w v1 with
            | none => simp [haw1] at hw
            | some x =>
              simp only [haw1] at hw
              cases haw2 : p.asWord? w v2 with
              | none => simp [haw2] at hw
              | some y =>
                simp only [haw2] at hw
                cases haw3 : p.asWord? w v3 with
                | none => simp [haw3] at hw
                | some z =>
                  simp only [haw3] at hw
                  rcases asWord?_relRefines hPQ h1 haw1 with haw1' | haw1'
                  · rcases asWord?_relRefines hPQ h2 haw2 with haw2' | haw2'
                    · rcases asWord?_relRefines hPQ h3 haw3 with haw3' | haw3'
                      · simp only [haw1', haw2', haw3']
                        cases hev : op.eval3 w x y z with
                        | none => simp [hev] at hw
                        | some r => simp only [hev, ← hwr] at hw ⊢; exact .inl hw
                      · simp [haw1', haw2', haw3']
                    · simp [haw1', haw2']
                  · simp [haw1']
        | cons _ _ => simp [Program.wordValue] at hw

private theorem arrayForceSlots_relRefines {op : ArrayOp} {args args' : List Slot}
    {sα : Slot} {toForce : List Slot} (hargs : SlotsIrrSim p q args args')
    (h : Program.arrayForceSlots op args = some (sα, toForce)) :
    ∃ sα' toForce', Program.arrayForceSlots op args' = some (sα', toForce') ∧
      SlotIrrSim p q sα sα' ∧ SlotsIrrSim p q toForce toForce' := by
  cases hargs with
  | nil => simp [Program.arrayForceSlots] at h
  | cons h1 hrest =>
    cases op with
    | set =>
      cases hrest with
      | cons ha h2 =>
        cases h2 with
        | cons hi h3 =>
          cases h3 with
          | cons hv h4 =>
            cases h4 with
            | cons _ h5 =>
              cases h5 with
              | nil =>
                simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨_, _, rfl, h1, .cons ha (.cons hi (.cons hv .nil))⟩
              | cons _ _ => simp [Program.arrayForceSlots] at h
            | nil => simp [Program.arrayForceSlots] at h
          | nil => simp [Program.arrayForceSlots] at h
        | nil => simp [Program.arrayForceSlots] at h
      | nil => simp [Program.arrayForceSlots] at h
    | getInternal =>
      cases hrest with
      | cons ha h2 =>
        cases h2 with
        | cons hi h3 =>
          cases h3 with
          | cons _ h4 =>
            cases h4 with
            | nil =>
              simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨_, _, rfl, h1, .cons ha (.cons hi .nil)⟩
            | cons _ _ => simp [Program.arrayForceSlots] at h
          | nil => simp [Program.arrayForceSlots] at h
        | nil => simp [Program.arrayForceSlots] at h
      | nil => simp [Program.arrayForceSlots] at h
    | toLimbs | ofLimbs =>
      cases hrest with
      | nil =>
        simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, _, rfl, SlotIrrSim.refl p q _, .cons h1 .nil⟩
      | cons _ _ => simp [Program.arrayForceSlots] at h
    | _ =>
      simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, h1, hrest⟩

private theorem mapM_asWord?_relRefines (hPQ : Program.RelRefines p q) {w : Width} :
    ∀ {xs xs' : List Value} {ns : List Nat}, ValsIrrSim p q xs xs' →
      xs.mapM (p.asWord? w) = some ns →
      xs'.mapM (q.asWord? w) = some ns ∨ xs'.mapM (q.asWord? w) = none
  | [], [], ns, .nil, h => by simp at h; subst h; simp
  | x :: xs, x' :: xs', ns, .cons hx hxs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h
    obtain ⟨n, hn, ns₁, hns, rfl⟩ := h
    rcases asWord?_relRefines hPQ hx hn with h1 | h1
    · rcases mapM_asWord?_relRefines hPQ hxs hns with h2 | h2
      · exact .inl (by simp [List.mapM_cons, h1, h2])
      · exact .inr (by simp [List.mapM_cons, h1, h2])
    · exact .inr (by simp [List.mapM_cons, h1])

private theorem natRepValue_relRefines (hPQ : Program.RelRefines p q) {op : ArrayOp}
    {ls : Levels} {vs vs' : List Value} {v : Value} (hvs : ValsIrrSim p q vs vs')
    (ha : p.natRepValue op ls vs = .ok v) :
    (∃ v', q.natRepValue op ls vs' = .ok v' ∧ ValIrrSim p q v v') ∨
    q.natRepValue op ls vs' = .stuck := by
  have hmkW : p.mkWord? = q.mkWord? := by
    funext w n; simp [Program.mkWord?, Program.wordCtor?, hPQ.known]
  unfold Program.natRepValue at ha ⊢
  rw [← hPQ.known, ← hmkW]
  split at ha
  · cases ha
  · rename_i hls
    simp only [hls, Bool.false_eq_true, ↓reduceIte]
    split at ha
    · -- toLimbs
      rename_i n cU64 hu
      cases hvs with
      | cons h1 hnil =>
        cases hnil
        cases h1 with
        | irr_right => exact .inr (by simp)
        | lit =>
          simp only [hu]
          split at ha
          · rename_i ws hws
            try simp only [hws]
            cases hmk : p.mkArray? (.val (.irr (some (.const cU64 [])) [] [])) ws with
            | none => simp [hmk, IxCC.Sem.Result.ofOption] at ha
            | some w =>
              simp only [hmk, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at ha
              subst ha
              obtain ⟨w', hw', hww'⟩ := mkArray?_relRefines hPQ
                (SlotIrrSim.refl p q _) (ValsIrrSim.refl p q ws) hmk
              exact .inl ⟨w', by simp [hw', IxCC.Sem.Result.ofOption], hww'⟩
          · cases ha
    · -- ofLimbs
      rename_i a _
      cases hvs with
      | cons h1 hnil =>
        cases hnil
        split at ha
        · rename_i xs has
          rcases asArray?_relRefines hPQ h1 has with ⟨xs', hxs', hxsSim⟩ | hnone
          · simp only [hxs']
            split at ha
            · rename_i ns hns
              cases ha
              rcases mapM_asWord?_relRefines hPQ hxsSim hns with h2 | h2
              · exact .inl ⟨_, by simp [h2], .lit _⟩
              · exact .inr (by simp [h2])
            · cases ha
          · exact .inr (by simp [hnone])
        · cases ha
    · cases ha

private theorem arrayValue_relRefines (hPQ : Program.RelRefines p q) {op : ArrayOp} {ls : Levels}
    {sα sα' : Slot} {vs vs' : List Value} {v : Value}
    (hsα : SlotIrrSim p q sα sα') (hvs : ValsIrrSim p q vs vs')
    (ha : p.arrayValue op ls sα vs = .ok v) :
    (∃ v', q.arrayValue op ls sα' vs' = .ok v' ∧ ValIrrSim p q v v') ∨
    q.arrayValue op ls sα' vs' = .stuck := by
  simp only [Program.arrayValue] at ha ⊢
  by_cases hnr : op.isNatRep = true
  · simp only [hnr, ↓reduceIte] at ha ⊢
    exact natRepValue_relRefines hPQ hvs ha
  simp only [hnr, Bool.false_eq_true, ↓reduceIte] at ha ⊢
  by_cases hls : (ls != [0]) = true
  · simp only [ite_pos_rel hls] at ha; cases ha
  · simp only [ite_neg_rel hls] at ha ⊢
    cases op with
    | toLimbs | ofLimbs => simp at hnr
    | mk =>
      cases hvs with
      | @cons v1 v1' _ _ h1 hnil =>
        cases hnil with
        | nil =>
          cases hl : p.asList? v1 with
          | none => simp [hl] at ha
          | some xs =>
            simp only [hl] at ha
            cases hmk : p.mkArray? sα xs with
            | none => simp [hmk, IxCC.Sem.Result.ofOption] at ha
            | some w =>
              simp only [hmk, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at ha
              subst ha
              rcases asList?_relRefines hPQ h1 hl with ⟨xs', hxs', hxsSim⟩ | hxsNone
              · obtain ⟨w', hw', hww'⟩ := mkArray?_relRefines hPQ hsα hxsSim hmk
                exact .inl ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
              · exact .inr (by simp [hxsNone])
        | cons _ _ => simp at ha
      | nil => simp at ha
    | emptyWithCapacity =>
      cases hvs with
      | cons h1 hnil =>
        cases hnil with
        | nil =>
          cases h1 with
          | irr_right _ _ _ _ => exact .inr rfl
          | lit n =>
            cases hmk : p.mkArray? sα [] with
            | none => simp [hmk, IxCC.Sem.Result.ofOption] at ha
            | some w =>
              simp only [hmk, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at ha
              subst ha
              obtain ⟨w', hw', hww'⟩ := mkArray?_relRefines hPQ hsα .nil hmk
              exact .inl ⟨w', by simp [hw', IxCC.Sem.Result.ofOption], hww'⟩
          | _ => simp at ha
        | cons _ _ => simp at ha
      | nil => simp at ha
    | size =>
      cases hvs with
      | @cons v1 v1' _ _ h1 hnil =>
        cases hnil with
        | nil =>
          cases has : p.asArray? v1 with
          | none => simp [has] at ha
          | some xs =>
            simp only [has, IxCC.Sem.Result.ok.injEq] at ha
            subst ha
            rcases asArray?_relRefines hPQ h1 has with ⟨xs', hxs', hxsSim⟩ | hxsNone
            · exact .inl ⟨.lit xs'.length, by simp [hxs'], by rw [hxsSim.length]; exact .lit _⟩
            · exact .inr (by simp [hxsNone])
        | cons _ _ => simp at ha
      | nil => simp at ha
    | push =>
      cases hvs with
      | @cons v1 v1' _ _ h1 hrest =>
        cases hrest with
        | @cons v2 v2' _ _ h2 hnil =>
          cases hnil with
          | nil =>
            cases has : p.asArray? v1 with
            | none => simp [has] at ha
            | some xs =>
              simp only [has] at ha
              cases hmk : p.mkArray? sα (xs ++ [v2]) with
              | none => simp [hmk, IxCC.Sem.Result.ofOption] at ha
              | some w =>
                simp only [hmk, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at ha
                subst ha
                rcases asArray?_relRefines hPQ h1 has with ⟨xs', hxs', hxsSim⟩ | hxsNone
                · obtain ⟨w', hw', hww'⟩ :=
                    mkArray?_relRefines hPQ hsα (hxsSim.append (.cons h2 .nil)) hmk
                  exact .inl ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
                · exact .inr (by simp [hxsNone])
          | cons _ _ => simp at ha
        | nil => simp at ha
      | nil => simp at ha
    | pop =>
      cases hvs with
      | @cons v1 v1' _ _ h1 hnil =>
        cases hnil with
        | nil =>
          cases has : p.asArray? v1 with
          | none => simp [has] at ha
          | some xs =>
            simp only [has] at ha
            cases hmk : p.mkArray? sα xs.dropLast with
            | none => simp [hmk, IxCC.Sem.Result.ofOption] at ha
            | some w =>
              simp only [hmk, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at ha
              subst ha
              rcases asArray?_relRefines hPQ h1 has with ⟨xs', hxs', hxsSim⟩ | hxsNone
              · obtain ⟨w', hw', hww'⟩ := mkArray?_relRefines hPQ hsα hxsSim.dropLast hmk
                exact .inl ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
              · exact .inr (by simp [hxsNone])
        | cons _ _ => simp at ha
      | nil => simp at ha
    | setIfInBounds =>
      cases hvs with
      | @cons v1 v1' _ _ h1 h2 =>
        cases h2 with
        | cons hidx h3 =>
          cases h3 with
          | @cons v3 v3' _ _ hval hnil =>
            cases hnil with
            | nil =>
              cases hidx with
              | irr_right _ _ _ _ => exact .inr rfl
              | lit i =>
                cases has : p.asArray? v1 with
                | none => simp [has] at ha
                | some xs =>
                  simp only [has] at ha
                  cases hmk : p.mkArray? sα (xs.set i v3) with
                  | none => simp [hmk, IxCC.Sem.Result.ofOption] at ha
                  | some w =>
                    simp only [hmk, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at ha
                    subst ha
                    rcases asArray?_relRefines hPQ h1 has with ⟨xs', hxs', hxsSim⟩ | hxsNone
                    · obtain ⟨w', hw', hww'⟩ :=
                        mkArray?_relRefines hPQ hsα (hxsSim.set i hval) hmk
                      exact .inl ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
                    · exact .inr (by simp [hxsNone])
              | _ => simp at ha
            | cons _ _ => simp at ha
          | nil => simp at ha
        | nil => simp at ha
      | nil => simp at ha
    | getD =>
      cases hvs with
      | @cons v1 v1' _ _ h1 h2 =>
        cases h2 with
        | cons hidx h3 =>
          cases h3 with
          | @cons vd vd' _ _ hd hnil =>
            cases hnil with
            | nil =>
              cases hidx with
              | irr_right _ _ _ _ => exact .inr rfl
              | lit i =>
                cases has : p.asArray? v1 with
                | none => simp [has] at ha
                | some xs =>
                  simp only [has, IxCC.Sem.Result.ok.injEq] at ha
                  subst ha
                  rcases asArray?_relRefines hPQ h1 has with ⟨xs', hxs', hxsSim⟩ | hxsNone
                  · exact .inl ⟨xs'.getD i vd', by simp [hxs'], hxsSim.getD i hd⟩
                  · exact .inr (by simp [hxsNone])
              | _ => simp at ha
            | cons _ _ => simp at ha
          | nil => simp at ha
        | nil => simp at ha
      | nil => simp at ha
    | set =>
      cases hvs with
      | @cons v1 v1' _ _ h1 h2 =>
        cases h2 with
        | cons hidx h3 =>
          cases h3 with
          | @cons v3 v3' _ _ hval hnil =>
            cases hnil with
            | nil =>
              cases hidx with
              | irr_right _ _ _ _ => exact .inr rfl
              | lit i =>
                cases has : p.asArray? v1 with
                | none => simp [has] at ha
                | some xs =>
                  simp only [has] at ha
                  cases hmk : p.mkArray? sα (xs.set i v3) with
                  | none => simp [hmk, IxCC.Sem.Result.ofOption] at ha
                  | some w =>
                    simp only [hmk, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at ha
                    subst ha
                    rcases asArray?_relRefines hPQ h1 has with ⟨xs', hxs', hxsSim⟩ | hxsNone
                    · obtain ⟨w', hw', hww'⟩ :=
                        mkArray?_relRefines hPQ hsα (hxsSim.set i hval) hmk
                      exact .inl ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
                    · exact .inr (by simp [hxsNone])
              | _ => simp at ha
            | cons _ _ => simp at ha
          | nil => simp at ha
        | nil => simp at ha
      | nil => simp at ha
    | getInternal =>
      cases hvs with
      | @cons v1 v1' _ _ h1 h2 =>
        cases h2 with
        | cons hidx hnil =>
          cases hnil with
          | nil =>
            cases hidx with
            | irr_right _ _ _ _ => exact .inr rfl
            | lit i =>
              cases has : p.asArray? v1 with
              | none => simp [has] at ha
              | some xs =>
                simp only [has] at ha
                cases hx : xs[i]? with
                | none => simp [hx] at ha
                | some x =>
                  simp only [hx, IxCC.Sem.Result.ok.injEq] at ha
                  subst ha
                  rcases asArray?_relRefines hPQ h1 has with ⟨xs', hxs', hxsSim⟩ | hxsNone
                  · obtain ⟨x', hx', hxx'⟩ := hxsSim.getElem?_some hx
                    exact .inl ⟨x', by simp [hxs', hx'], hxx'⟩
                  · exact .inr (by simp [hxsNone])
            | _ => simp at ha
          | cons _ _ => simp at ha
        | nil => simp at ha
      | nil => simp at ha
    | extract | copySlice | swap => simp at ha

private theorem wordForceSlots_relRefines {w : Width} {op : WordOp} {args args' : List Slot}
    {toForce : List Slot} (hargs : SlotsIrrSim p q args args')
    (h : Program.wordForceSlots w op args = some toForce) :
    ∃ toForce', Program.wordForceSlots w op args' = some toForce' ∧
      SlotsIrrSim p q toForce toForce' := by
  unfold Program.wordForceSlots at h ⊢
  by_cases hdw : (w == .w64 && op.isDivWide) = true
  · simp only [hdw, ↓reduceIte] at h ⊢
    cases hargs with
    | cons h1 h2 =>
      cases h2 with
      | cons h3 h4 =>
        cases h4 with
        | cons h5 h6 =>
          cases h6 with
          | cons _ h7 =>
            cases h7 with
            | nil =>
              simp only [Option.some.injEq] at h
              subst h
              exact ⟨_, rfl, .cons h1 (.cons h3 (.cons h5 .nil))⟩
            | cons _ _ => simp at h
          | nil => simp at h
        | nil => simp at h
      | nil => simp at h
    | nil => simp at h
  · simp only [hdw, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
    subst h
    exact ⟨args', rfl, hargs⟩

private theorem limbForceSlots_relRefines {op : LimbOp} {args args' : List Slot}
    {toForce : List Slot} (hargs : SlotsIrrSim p q args args')
    (h : Program.limbForceSlots op args = some toForce) :
    ∃ toForce', Program.limbForceSlots op args' = some toForce' ∧
      SlotsIrrSim p q toForce toForce' := by
  cases op with
  | divWide64 =>
    cases hargs with
    | cons h1 h2 =>
      cases h2 with
      | cons h3 h4 =>
        cases h4 with
        | cons h5 h6 =>
          cases h6 with
          | cons _ h7 =>
            cases h7 with
            | nil =>
              simp only [Program.limbForceSlots, Option.some.injEq] at h
              subst h
              exact ⟨_, rfl, .cons h1 (.cons h3 (.cons h5 .nil))⟩
            | cons _ _ => simp [Program.limbForceSlots] at h
          | nil => simp [Program.limbForceSlots] at h
        | nil => simp [Program.limbForceSlots] at h
      | nil => simp [Program.limbForceSlots] at h
    | nil => simp [Program.limbForceSlots] at h
  | _ =>
    simp only [Program.limbForceSlots, Option.some.injEq] at h
    subst h
    exact ⟨args', rfl, hargs⟩

private theorem limbValue_relRefines (hPQ : Program.RelRefines p q) {op : LimbOp}
    {vs vs' : List Value} {v : Value} (hvs : ValsIrrSim p q vs vs')
    (hl : p.limbValue op vs = .ok v) :
    q.limbValue op vs' = .ok v ∨ q.limbValue op vs' = .stuck := by
  have hmkW : p.mkWord? = q.mkWord? := by
    funext w n; simp [Program.mkWord?, Program.wordCtor?, hPQ.known]
  have hmkP : p.mkProd? = q.mkProd? := by
    funext a b va vb; simp [Program.mkProd?, hPQ.known]
  have hbool : p.boolValue = q.boolValue := by
    funext b; simp [Program.boolValue, hPQ.known]
  cases hvs with
  | nil => simp [Program.limbValue] at hl
  | cons h1 hrest =>
    cases hrest with
    | nil =>
      simp only [Program.limbValue] at hl ⊢
      by_cases hop : (op != .clz64) = true
      · simp only [ite_pos_rel hop] at hl; cases hl
      · simp only [ite_neg_rel hop] at hl ⊢
        cases hw1 : p.asWord? .w64 _ with
        | none => rw [hw1] at hl; cases hl
        | some x =>
          rw [hw1] at hl
          rcases asWord?_relRefines hPQ h1 hw1 with hw1' | hw1'
          · rw [hw1', ← hmkW]; exact .inl hl
          · rw [hw1']; exact .inr rfl
    | cons h2 hrest2 =>
      cases hrest2 with
      | nil =>
        simp only [Program.limbValue] at hl ⊢
        by_cases hop : (op != .mulWide64) = true
        · simp only [ite_pos_rel hop] at hl; cases hl
        · simp only [ite_neg_rel hop] at hl ⊢
          cases hw1 : p.asWord? .w64 _ with
          | none => rw [hw1] at hl; cases hl
          | some x =>
            rw [hw1] at hl
            cases hw2 : p.asWord? .w64 _ with
            | none => rw [hw2] at hl; cases hl
            | some y =>
              rw [hw2] at hl
              rcases asWord?_relRefines hPQ h1 hw1 with hw1' | hw1'
              · rcases asWord?_relRefines hPQ h2 hw2 with hw2' | hw2'
                · rw [hw1', hw2', ← hPQ.known, ← hmkW, ← hmkP]; exact .inl hl
                · rw [hw1', hw2']; exact .inr rfl
              · rw [hw1']; exact .inr rfl
      | cons h3 hrest3 =>
        cases hrest3 with
        | nil =>
          simp only [Program.limbValue] at hl ⊢
          cases op with
          | divWide64 =>
            cases hw1 : p.asWord? .w64 _ with
            | none => rw [hw1] at hl; cases hl
            | some hi =>
              rw [hw1] at hl
              cases hw2 : p.asWord? .w64 _ with
              | none => rw [hw2] at hl; cases hl
              | some lo =>
                rw [hw2] at hl
                cases hw3 : p.asWord? .w64 _ with
                | none => rw [hw3] at hl; cases hl
                | some d =>
                  rw [hw3] at hl
                  rcases asWord?_relRefines hPQ h1 hw1 with hw1' | hw1'
                  · rcases asWord?_relRefines hPQ h2 hw2 with hw2' | hw2'
                    · rcases asWord?_relRefines hPQ h3 hw3 with hw3' | hw3'
                      · rw [hw1', hw2', hw3', ← hPQ.known, ← hmkW, ← hmkP]; exact .inl hl
                      · rw [hw1', hw2', hw3']; exact .inr rfl
                    · rw [hw1', hw2']; exact .inr rfl
                  · rw [hw1']; exact .inr rfl
          | addCarry64 =>
            cases hw1 : p.asWord? .w64 _ with
            | none => rw [hw1] at hl; cases hl
            | some x =>
              rw [hw1] at hl
              cases hw2 : p.asWord? .w64 _ with
              | none => rw [hw2] at hl; cases hl
              | some y =>
                rw [hw2] at hl
                cases hb3 : p.asBool? _ with
                | none => rw [hb3] at hl; cases hl
                | some c =>
                  rw [hb3] at hl
                  rcases asWord?_relRefines hPQ h1 hw1 with hw1' | hw1'
                  · rcases asWord?_relRefines hPQ h2 hw2 with hw2' | hw2'
                    · rcases asBool?_relRefines hPQ h3 hb3 with hb3' | hb3'
                      · rw [hw1', hw2', hb3', ← hPQ.known, ← hmkW, ← hbool, ← hmkP]; exact .inl hl
                      · rw [hw1', hw2', hb3']; exact .inr rfl
                    · rw [hw1', hw2']; exact .inr rfl
                  · rw [hw1']; exact .inr rfl
          | subBorrow64 =>
            cases hw1 : p.asWord? .w64 _ with
            | none => rw [hw1] at hl; cases hl
            | some x =>
              rw [hw1] at hl
              cases hw2 : p.asWord? .w64 _ with
              | none => rw [hw2] at hl; cases hl
              | some y =>
                rw [hw2] at hl
                cases hb3 : p.asBool? _ with
                | none => rw [hb3] at hl; cases hl
                | some b =>
                  rw [hb3] at hl
                  rcases asWord?_relRefines hPQ h1 hw1 with hw1' | hw1'
                  · rcases asWord?_relRefines hPQ h2 hw2 with hw2' | hw2'
                    · rcases asBool?_relRefines hPQ h3 hb3 with hb3' | hb3'
                      · rw [hw1', hw2', hb3', ← hPQ.known, ← hmkW, ← hbool, ← hmkP]; exact .inl hl
                      · rw [hw1', hw2', hb3']; exact .inr rfl
                    · rw [hw1', hw2']; exact .inr rfl
                  · rw [hw1']; exact .inr rfl
          | clz64 | mulWide64 => simp at hl
        | cons _ _ => simp [Program.limbValue] at hl

end RelSimHelpers

/-! ### Clocked simulation proof for `Program.RelRefines` -/

section RelForward

open IxCC.Sem (Result Behaviour ClockMono Sim later behaviour)

private structure RelSimAt (p q : Program) (k : Nat) : Prop where
  eval : ∀ ls ρ ρ' t t' v, SlotsIrrSim p q ρ ρ' → Term.RelRefines t t' →
    eval p k ls ρ t = .ok v →
    (∃ k' v', eval q k' ls ρ' t' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', eval q k' ls ρ' t' = .stuck)
  apply : ∀ f f' s s' v, ValIrrSim p q f f' → SlotIrrSim p q s s' →
    apply p k f s = .ok v →
    (∃ k' v', apply q k' f' s' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', apply q k' f' s' = .stuck)
  applyAll : ∀ f f' ss ss' v, ValIrrSim p q f f' → SlotsIrrSim p q ss ss' →
    applyAll p k f ss = .ok v →
    (∃ k' v', applyAll q k' f' ss' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', applyAll q k' f' ss' = .stuck)
  fire : ∀ h ls args args' v, SlotsIrrSim p q args args' →
    fire p k h ls args = .ok v →
    (∃ k' v', fire q k' h ls args' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', fire q k' h ls args' = .stuck)
  force : ∀ s s' v, SlotIrrSim p q s s' →
    force p k s = .ok v →
    (∃ k' v', force q k' s' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', force q k' s' = .stuck)
  forceAll : ∀ ss ss' vs, SlotsIrrSim p q ss ss' →
    forceAll p k ss = .ok vs →
    (∃ k' vs', forceAll q k' ss' = .ok vs' ∧ ValsIrrSim p q vs vs') ∨
    (∃ k', forceAll q k' ss' = .stuck)
  evalConst : ∀ ls c v,
    evalConst p k ls c = .ok v →
    (∃ k' v', evalConst q k' ls c = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', evalConst q k' ls c = .stuck)

private theorem rel_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a).bind f = f a := rfl

private theorem rel_bind_stuck {α β : Type} (f : α → Result β) :
    (Result.stuck : Result α).bind f = .stuck := rfl

private theorem rel_bind_eq_ok {α β : Type} {r : Result α} {f : α → Result β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | timeout | resource _ | trap | stuck => cases h

private theorem rel_later_eq_ok {α : Type} {k : Nat} {f : Nat → Result α} {a : α}
    (h : later k f = .ok a) : ∃ j, k = j + 1 ∧ f j = .ok a := by
  cases k with
  | zero => cases h
  | succ j => exact ⟨j, rfl, h⟩

private theorem rel_eval_mono {q : Program} {ls : Levels} {ρ : Env} {t : Term}
    {k₁ k₂ : Nat} {r : Result Value} (hle : k₁ ≤ k₂) (hne : r ≠ .timeout)
    (h : eval q k₁ ls ρ t = r) : eval q k₂ ls ρ t = r := by
  have hag := (monoAt q k₁).eval k₂ hle ls ρ t
  rw [hag (by rw [h]; exact hne), h]

private theorem rel_apply_mono {q : Program} {f : Value} {s : Slot}
    {k₁ k₂ : Nat} {r : Result Value} (hle : k₁ ≤ k₂) (hne : r ≠ .timeout)
    (h : apply q k₁ f s = r) : apply q k₂ f s = r := by
  have hag := (monoAt q k₁).apply k₂ hle f s
  rw [hag (by rw [h]; exact hne), h]

private theorem rel_applyAll_mono {q : Program} {f : Value} {ss : List Slot}
    {k₁ k₂ : Nat} {r : Result Value} (hle : k₁ ≤ k₂) (hne : r ≠ .timeout)
    (h : applyAll q k₁ f ss = r) : applyAll q k₂ f ss = r := by
  have hag := (monoAt q k₁).applyAll k₂ hle f ss
  rw [hag (by rw [h]; exact hne), h]

private theorem rel_force_mono {q : Program} {s : Slot}
    {k₁ k₂ : Nat} {r : Result Value} (hle : k₁ ≤ k₂) (hne : r ≠ .timeout)
    (h : force q k₁ s = r) : force q k₂ s = r := by
  have hag := (monoAt q k₁).force k₂ hle s
  rw [hag (by rw [h]; exact hne), h]

private theorem rel_forceAll_mono {q : Program} {ss : List Slot}
    {k₁ k₂ : Nat} {r : Result (List Value)} (hle : k₁ ≤ k₂) (hne : r ≠ .timeout)
    (h : forceAll q k₁ ss = r) : forceAll q k₂ ss = r := by
  have hag := (monoAt q k₁).forceAll k₂ hle ss
  rw [hag (by rw [h]; exact hne), h]

private theorem rel_evalConst_mono {q : Program} {ls : Levels} {c : CId}
    {k₁ k₂ : Nat} {r : Result Value} (hle : k₁ ≤ k₂) (hne : r ≠ .timeout)
    (h : evalConst q k₁ ls c = r) : evalConst q k₂ ls c = r := by
  have hag := (monoAt q k₁).evalConst k₂ hle ls c
  rw [hag (by rw [h]; exact hne), h]

private theorem rel_recChosen_mono {q : Program} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {ls : Levels}
    {kind : RecKind} {ind np : CId} {majorIdx : Nat} {indices args : List Slot}
    {r : Result (Nat × List Slot)} (hne : r ≠ .timeout)
    (h : recChosen q k₁ ls kind ind np majorIdx indices args = r) :
    recChosen q k₂ ls kind ind np majorIdx indices args = r := by
  have hag := recChosen_agrees q (fun s => (monoAt q k₁).force k₂ hle s)
    ls kind ind np majorIdx indices args
  rw [hag (by rw [h]; exact hne), h]

private theorem force_rel_of {p q : Program} {k : Nat}
    (ih : ∀ j < k, RelSimAt p q j) {s s' : Slot} {v : Value}
    (hs : SlotIrrSim p q s s') (hf : force p k s = .ok v) :
    (∃ k' v', force q k' s' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', force q k' s' = .stuck) := by
  cases hs with
  | irr_right _ t' ρ' ls' =>
    exact .inl ⟨0, .irr t' ρ' ls', force_val q 0 _, .irr_right v t' ρ' ls'⟩
  | val hv =>
    rw [force_val, Result.ok.injEq] at hf
    subst hf
    exact .inl ⟨0, _, force_val q 0 _, hv⟩
  | name ls ht hρ =>
    rw [force_name] at hf
    obtain ⟨j, rfl, hev⟩ := rel_later_eq_ok hf
    rcases (ih j (by omega)).eval ls _ _ _ _ v hρ ht hev with ⟨k', v', hev', hvv⟩ | ⟨k', hst⟩
    · exact .inl ⟨k' + 1, v', by rw [force_name]; exact hev', hvv⟩
    · exact .inr ⟨k' + 1, by rw [force_name]; exact hst⟩

private theorem forceAll_rel_of {p q : Program} {k : Nat}
    (ih : ∀ j < k, RelSimAt p q j) :
    ∀ {ss ss' : List Slot} {vs : List Value},
      SlotsIrrSim p q ss ss' → forceAll p k ss = .ok vs →
      (∃ k' vs', forceAll q k' ss' = .ok vs' ∧ ValsIrrSim p q vs vs') ∨
      (∃ k', forceAll q k' ss' = .stuck)
  | _, _, vs, .nil, h => by
    rw [forceAll_nil, Result.ok.injEq] at h
    subst h
    exact .inl ⟨0, [], forceAll_nil q 0, .nil⟩
  | _ :: _, _ :: _, vs, .cons hs hrest, h => by
    rw [forceAll_cons] at h
    obtain ⟨v, hv, h2⟩ := rel_bind_eq_ok h
    obtain ⟨vs0, hvs0, h3⟩ := rel_bind_eq_ok h2
    simp only [Result.ok.injEq] at h3
    subst h3
    rcases force_rel_of ih hs hv with ⟨k₁, v', hv', hvv'⟩ | ⟨k₁, hst⟩
    · rcases forceAll_rel_of ih hrest hvs0 with ⟨k₂, vs', hvs', hvsSim⟩ | ⟨k₂, hst₂⟩
      · refine .inl ⟨max k₁ k₂, v' :: vs', ?_, .cons hvv' hvsSim⟩
        rw [forceAll_cons, rel_force_mono (Nat.le_max_left ..) (by simp) hv', rel_bind_ok,
          rel_forceAll_mono (Nat.le_max_right ..) (by simp) hvs', rel_bind_ok]
      · refine .inr ⟨max k₁ k₂, ?_⟩
        rw [forceAll_cons, rel_force_mono (Nat.le_max_left ..) (by simp) hv', rel_bind_ok,
          rel_forceAll_mono (Nat.le_max_right ..) (by simp) hst₂, rel_bind_stuck]
    · exact .inr ⟨k₁, by rw [forceAll_cons, hst, rel_bind_stuck]⟩

section RelStep

variable {p q : Program} (hPQ : Program.RelRefines p q) {k : Nat}
  (ih : ∀ j < k, RelSimAt p q j)
include hPQ ih

private theorem recChosen_rel_of {j : Nat} (hj : j < k) {ls : Levels} {kind : RecKind}
    {ind np : CId} {majorIdx : Nat} {indices indices' args args' : List Slot}
    {ridx : Nat} {fields : List Slot}
    (hind : SlotsIrrSim p q indices indices') (hargs : SlotsIrrSim p q args args')
    (h : recChosen p j ls kind ind np majorIdx indices args = .ok (ridx, fields)) :
    (∃ k' fields', recChosen q k' ls kind ind np majorIdx indices' args' = .ok (ridx, fields') ∧
      SlotsIrrSim p q fields fields') ∨
    (∃ k', recChosen q k' ls kind ind np majorIdx indices' args' = .stuck) := by
  cases kind with
  | empty => simp [recChosen] at h
  | ordinary =>
    simp only [recChosen] at h
    obtain ⟨major, hfm, hsel⟩ := rel_bind_eq_ok h
    cases hsr : p.selectRule ind np major with
    | none => rw [hsr] at hsel; cases hsel
    | some pr =>
      rw [hsr] at hsel
      simp only [Result.ofOption, Result.ok.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsel
      rcases (ih j hj).force _ _ major (hargs.getD majorIdx (SlotIrrSim.refl p q default)) hfm with
        ⟨k', major', hfm', hmajSim⟩ | ⟨k', hst⟩
      · rcases selectRule_relRefines hPQ hmajSim hsr with ⟨fields', hsr', hfsSim⟩ | hsrNone
        · exact .inl ⟨k', fields',
            by simp only [recChosen, hfm', rel_bind_ok, hsr', Result.ofOption], hfsSim⟩
        · exact .inr ⟨k', by simp only [recChosen, hfm', rel_bind_ok, hsrNone, Result.ofOption]⟩
      · exact .inr ⟨k', by simp only [recChosen, hst, rel_bind_stuck]⟩
  | subsingleton w srcs =>
    simp only [recChosen, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine .inl ⟨0, _, rfl, ?_⟩
    induction srcs with
    | nil => exact .nil
    | cons src rest ihs =>
      simp only [List.map_cons]
      refine .cons ?_ ihs
      cases src with
      | index i => exact hind.getD i (SlotIrrSim.refl p q (Slot.irrNone ls))
      | proof => exact SlotIrrSim.refl p q (Slot.irrNone ls)

private theorem fire_rel_of {h : Head} {ls : Levels} {args args' : List Slot} {v : Value}
    (hargs : SlotsIrrSim p q args args') (hf : fire p k h ls args = .ok v) :
    (∃ k' v', fire q k' h ls args' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', fire q k' h ls args' = .stuck) := by
  cases h with
  | ctor c =>
    rw [fire_ctor] at hf
    have hd := hPQ.decl? c
    cases hpc : p.decl? c with
    | none => simp only [hpc] at hf; cases hf
    | some d =>
      cases hqc : q.decl? c with
      | none => simp only [hpc, hqc] at hd
      | some d' =>
        simp only [hpc, hqc] at hd hf
        cases hd with
        | refl =>
          cases d with
          | ctor _ _ _ _ np _ _ =>
            obtain ⟨fields, hfa, hres⟩ := rel_bind_eq_ok hf
            rcases forceAll_rel_of ih (hargs.drop np) hfa with ⟨k', fields', hfa', hfsSim⟩ | ⟨k', hst⟩
            · simp only [ctorResult] at hres
              by_cases h0 : (some c == p.known.natZero) = true
              · simp only [ite_pos_rel h0, Result.ok.injEq] at hres
                subst hres
                refine .inl ⟨k', .lit 0, ?_, .lit 0⟩
                simp only [fire_ctor, hqc, hfa', rel_bind_ok, ctorResult, ← hPQ.known,
                  ite_pos_rel h0]
              · simp only [ite_neg_rel h0] at hres
                by_cases h1 : (some c == p.known.natSucc) = true
                · simp only [ite_pos_rel h1] at hres
                  cases hfsSim with
                  | cons hn hnil =>
                    cases hnil with
                    | nil =>
                      cases hn with
                      | irr_right _ _ _ _ =>
                        refine .inr ⟨k', ?_⟩
                        simp only [fire_ctor, hqc, hfa', rel_bind_ok, ctorResult, ← hPQ.known,
                          ite_neg_rel h0, ite_pos_rel h1]
                      | lit n =>
                        simp only [Result.ok.injEq] at hres
                        subst hres
                        refine .inl ⟨k', .lit (n + 1), ?_, .lit (n + 1)⟩
                        simp only [fire_ctor, hqc, hfa', rel_bind_ok, ctorResult, ← hPQ.known,
                          ite_neg_rel h0, ite_pos_rel h1]
                      | _ => simp at hres
                    | cons _ _ => simp at hres
                  | nil => simp at hres
                · simp only [ite_neg_rel h1, Result.ok.injEq] at hres
                  subst hres
                  refine .inl ⟨k', .con c ls (args'.take np) fields', ?_,
                    .con c ls (hargs.take np) hfsSim⟩
                  simp only [fire_ctor, hqc, hfa', rel_bind_ok, ctorResult, ← hPQ.known,
                    ite_neg_rel h0, ite_neg_rel h1]
            · exact .inr ⟨k', by simp only [fire_ctor, hqc, hst, rel_bind_stuck]⟩
          | _ => cases hf
        | defn _ _ _ _ _ => cases hf
        | recr _ _ _ _ _ _ _ _ _ _ => cases hf
  | quotMk c =>
    rw [fire_quotMk] at hf
    cases hargs with
    | cons hα h1 =>
      cases h1 with
      | cons hr h2 =>
        cases h2 with
        | cons ha h3 =>
          cases h3 with
          | nil =>
            obtain ⟨x, hfa, hok⟩ := rel_bind_eq_ok hf
            simp only [Result.ok.injEq] at hok
            subst hok
            rcases force_rel_of ih ha hfa with ⟨k', x', hfa', hxx'⟩ | ⟨k', hst⟩
            · refine .inl ⟨k', .con c ls [_, _] [x'], ?_,
                .con c ls (.cons hα (.cons hr .nil)) (.cons hxx' .nil)⟩
              simp only [fire_quotMk, hfa', rel_bind_ok]
            · exact .inr ⟨k', by simp only [fire_quotMk, hst, rel_bind_stuck]⟩
          | cons _ _ => cases hf
        | nil => cases hf
      | nil => cases hf
    | nil => cases hf
  | quotLift c =>
    rw [fire_quotLift] at hf
    obtain ⟨j, rfl, hf1⟩ := rel_later_eq_ok hf
    cases hargs with
    | cons _ h1 =>
      cases h1 with
      | cons _ h2 =>
        cases h2 with
        | cons _ h3 =>
          cases h3 with
          | cons hfSlot h4 =>
            cases h4 with
            | cons _ h5 =>
              cases h5 with
              | cons hqSlot h6 =>
                cases h6 with
                | nil =>
                  obtain ⟨qv, hfq, hrest⟩ := rel_bind_eq_ok hf1
                  cases qv with
                  | con c' ls' ps' fs' =>
                    cases fs' with
                    | cons a fsNil =>
                      cases fsNil with
                      | nil =>
                        by_cases hisQ : p.isQuotCtor c' = true
                        · simp only [ite_pos_rel hisQ] at hrest
                          obtain ⟨fv, hff, happ⟩ := rel_bind_eq_ok hrest
                          rcases (ih j (by omega)).force _ _ _ hqSlot hfq with
                            ⟨k₁, qv', hfq', hqvSim⟩ | ⟨k₁, hst⟩
                          · cases hqvSim with
                            | irr_right _ _ _ _ =>
                              exact .inr ⟨k₁ + 1, by
                                simp only [fire_quotLift, IxCC.Sem.later_succ, hfq', rel_bind_ok]⟩
                            | con _ _ _ hfsSim =>
                              cases hfsSim with
                              | cons haSim hnilSim =>
                                cases hnilSim with
                                | nil =>
                                  rcases (ih j (by omega)).force _ _ fv hfSlot hff with
                                    ⟨k₂, fv', hff', hfvSim⟩ | ⟨k₂, hst₂⟩
                                  · rcases (ih j (by omega)).apply fv fv' (.val a) (.val _) v
                                      hfvSim (.val haSim) happ with ⟨k₃, res', happ', hresSim⟩ | ⟨k₃, hst₃⟩
                                    · refine .inl ⟨max k₁ (max k₂ k₃) + 1, res', ?_, hresSim⟩
                                      simp only [fire_quotLift, IxCC.Sem.later_succ,
                                        rel_force_mono (Nat.le_max_left k₁ (max k₂ k₃)) (by simp) hfq',
                                        rel_bind_ok, ← hPQ.isQuotCtor c', ite_pos_rel hisQ,
                                        rel_force_mono (Nat.le_trans (Nat.le_max_left k₂ k₃)
                                          (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) hff',
                                        rel_apply_mono (Nat.le_trans (Nat.le_max_right k₂ k₃)
                                          (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) happ']
                                    · refine .inr ⟨max k₁ (max k₂ k₃) + 1, ?_⟩
                                      simp only [fire_quotLift, IxCC.Sem.later_succ,
                                        rel_force_mono (Nat.le_max_left k₁ (max k₂ k₃)) (by simp) hfq',
                                        rel_bind_ok, ← hPQ.isQuotCtor c', ite_pos_rel hisQ,
                                        rel_force_mono (Nat.le_trans (Nat.le_max_left k₂ k₃)
                                          (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) hff',
                                        rel_apply_mono (Nat.le_trans (Nat.le_max_right k₂ k₃)
                                          (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) hst₃]
                                  · refine .inr ⟨max k₁ k₂ + 1, ?_⟩
                                    simp only [fire_quotLift, IxCC.Sem.later_succ,
                                      rel_force_mono (Nat.le_max_left k₁ k₂) (by simp) hfq',
                                      rel_bind_ok, ← hPQ.isQuotCtor c', ite_pos_rel hisQ,
                                      rel_force_mono (Nat.le_max_right k₁ k₂) (by simp) hst₂,
                                      rel_bind_stuck]
                          · exact .inr ⟨k₁ + 1, by
                              simp only [fire_quotLift, IxCC.Sem.later_succ, hst, rel_bind_stuck]⟩
                        · simp only [ite_neg_rel hisQ] at hrest; cases hrest
                      | cons _ _ => cases hrest
                    | nil => cases hrest
                  | _ => cases hrest
                | cons _ _ => cases hf1
              | nil => cases hf1
            | nil => cases hf1
          | nil => cases hf1
        | nil => cases hf1
      | nil => cases hf1
    | nil => cases hf1
  | recr r =>
    rw [fire_recr] at hf
    obtain ⟨j, rfl, hf1⟩ := rel_later_eq_ok hf
    have hd := hPQ.decl? r
    cases hpr : p.decl? r with
    | none => simp only [hpr] at hf1; cases hf1
    | some d =>
      cases hqr : q.decl? r with
      | none => simp only [hpr, hqr] at hd
      | some d' =>
        simp only [hpr, hqr] at hd hf1
        cases hkd : (p.table.recKindOf r).map (·.atLevels ls) with
        | none => cases hd <;> simp only [hkd] at hf1 <;> cases hf1
        | some kind =>
          simp only [hkd] at hf1
          have hrecBody : ∀ (safe kk : Bool) (lvls np nmot nmin ni : Nat) (ind : CId)
              (rules rules' : List Rule) (ty : Term),
              q.decl? r = some (.recr safe kk lvls np nmot nmin ni ind rules' ty) →
              RulesRelRefines rules rules' →
              ((recChosen p j ls kind ind np (np + nmot + nmin + ni)
                  ((args.drop (np + nmot + nmin)).take ni) args).bind fun (rj, fields) =>
                match rules[rj]? with
                | some rule =>
                  match peelLams (args.take (np + nmot + nmin) ++ fields).length rule.rhs with
                  | some body => eval p j ls (args.take (np + nmot + nmin) ++ fields).reverse body
                  | none => .stuck
                | none => .stuck) = .ok v →
              (∃ k' v', fire q k' (.recr r) ls args' = .ok v' ∧ ValIrrSim p q v v') ∨
              (∃ k', fire q k' (.recr r) ls args' = .stuck) := by
            intro safe kk lvls np nmot nmin ni ind rules rules' ty hqr' hrs hstep
            obtain ⟨⟨rj, fields⟩, hch, hrule⟩ := rel_bind_eq_ok hstep
            dsimp only at hrule
            cases hrj : rules[rj]? with
            | none => simp only [hrj] at hrule; cases hrule
            | some rule =>
              simp only [hrj] at hrule
              cases hpeel : peelLams (args.take (np + nmot + nmin) ++ fields).length rule.rhs with
              | none => simp only [hpeel] at hrule; cases hrule
              | some body =>
                simp only [hpeel] at hrule
                rcases recChosen_rel_of hPQ ih (by omega)
                    ((hargs.drop (np + nmot + nmin)).take ni) hargs hch with
                  ⟨k₁, fields', hch', hfsSim⟩ | ⟨k₁, hst₁⟩
                · have hlt : rj < rules'.length := by
                    have := (List.getElem?_eq_some_iff.1 hrj).1
                    have := hrs.1
                    omega
                  have hrj' : rules'[rj]? = some rules'[rj] := List.getElem?_eq_getElem hlt
                  obtain ⟨_, _, hrhsSim⟩ := hrs.2 rj rule rules'[rj] hrj hrj'
                  have hslotsSim : SlotsIrrSim p q (args.take (np + nmot + nmin) ++ fields)
                      (args'.take (np + nmot + nmin) ++ fields') :=
                    (hargs.take (np + nmot + nmin)).append hfsSim
                  obtain ⟨body', hpeel', hbodySim⟩ := Term.peelLams_relRefines _ hrhsSim hpeel
                  rcases (ih j (by omega)).eval ls _ _ body body' v hslotsSim.reverse hbodySim hrule with
                    ⟨k₂, v', hev', hvv'⟩ | ⟨k₂, hst₂⟩
                  · refine .inl ⟨max k₁ k₂ + 1, v', ?_, hvv'⟩
                    simp only [fire_recr, IxCC.Sem.later_succ, hqr', ← hPQ.recKindOf r, hkd,
                      rel_recChosen_mono (Nat.le_max_left k₁ k₂) (by simp) hch', rel_bind_ok, hrj',
                      ← hslotsSim.length, hpeel',
                      rel_eval_mono (Nat.le_max_right k₁ k₂) (by simp) hev']
                  · refine .inr ⟨max k₁ k₂ + 1, ?_⟩
                    simp only [fire_recr, IxCC.Sem.later_succ, hqr', ← hPQ.recKindOf r, hkd,
                      rel_recChosen_mono (Nat.le_max_left k₁ k₂) (by simp) hch', rel_bind_ok, hrj',
                      ← hslotsSim.length, hpeel',
                      rel_eval_mono (Nat.le_max_right k₁ k₂) (by simp) hst₂]
                · refine .inr ⟨k₁ + 1, ?_⟩
                  simp only [fire_recr, IxCC.Sem.later_succ, hqr', ← hPQ.recKindOf r, hkd, hst₁,
                    rel_bind_stuck]
          cases hd with
          | refl =>
            cases d with
            | recr safe kk lvls np nmot nmin ni ind rules ty =>
              exact hrecBody safe kk lvls np nmot nmin ni ind rules rules ty hqr
                (RulesRelRefines.refl rules) hf1
            | _ => cases hf1
          | defn _ _ _ _ _ => cases hf1
          | recr safe kk lvls np nmot nmin ni ind ty hrs =>
            exact hrecBody safe kk lvls np nmot nmin ni ind _ _ ty hqr hrs hf1
  | cases c =>
    rw [fire_cases] at hf
    obtain ⟨j, rfl, hf1⟩ := rel_later_eq_ok hf
    have hres := hPQ.resolve c
    generalize hpres : p.table.resolveOf c = rp at hres hf1
    generalize hqres : q.table.resolveOf c = rq at hres
    cases hres with
    | eqn _ _ => cases hf1
    | refl =>
      cases rp with
      | none => cases hf1
      | some res =>
        cases res with
        | case r =>
          have hd := hPQ.decl? r
          cases hpr : p.decl? r with
          | none => simp only [hpr] at hf1; cases hf1
          | some d =>
            cases hqr : q.decl? r with
            | none => simp only [hpr, hqr] at hd
            | some d' =>
              simp only [hpr, hqr] at hd hf1
              cases hkd : (p.table.recKindOf r).map (·.atLevels ls) with
              | none => cases hd <;> simp only [hkd] at hf1 <;> cases hf1
              | some kind =>
                simp only [hkd] at hf1
                have hcaseBody : ∀ (safe kk : Bool) (lvls np nmot nmin ni : Nat) (ind : CId)
                    (rules' : List Rule) (ty : Term),
                    q.decl? r = some (.recr safe kk lvls np nmot nmin ni ind rules' ty) →
                    ((recChosen p j ls kind ind np (np + 1 + ni) (args.drop (np + 1)) args).bind
                      fun (cj, fields) =>
                        (force p j (args.getD (np + 1 + ni + 1 + cj) default)).bind fun minor =>
                          applyAll p j minor fields) = .ok v →
                    (∃ k' v', fire q k' (.cases c) ls args' = .ok v' ∧ ValIrrSim p q v v') ∨
                    (∃ k', fire q k' (.cases c) ls args' = .stuck) := by
                  intro safe kk lvls np nmot nmin ni ind rules' ty hqr' hstep
                  obtain ⟨⟨cj, fields⟩, hch, hrest⟩ := rel_bind_eq_ok hstep
                  dsimp only at hrest
                  obtain ⟨minor, hfm, happ⟩ := rel_bind_eq_ok hrest
                  rcases recChosen_rel_of hPQ ih (by omega) (hargs.drop (np + 1)) hargs hch with
                    ⟨k₁, fields', hch', hfsSim⟩ | ⟨k₁, hst₁⟩
                  · rcases (ih j (by omega)).force _ _ minor
                        (hargs.getD (np + 1 + ni + 1 + cj) (SlotIrrSim.refl p q default)) hfm with
                      ⟨k₂, minor', hfm', hminSim⟩ | ⟨k₂, hst₂⟩
                    · rcases (ih j (by omega)).applyAll minor minor' fields fields' v
                        hminSim hfsSim happ with ⟨k₃, v', happ', hvv'⟩ | ⟨k₃, hst₃⟩
                      · refine .inl ⟨max k₁ (max k₂ k₃) + 1, v', ?_, hvv'⟩
                        simp only [fire_cases, IxCC.Sem.later_succ, hqres, hqr', ← hPQ.recKindOf r, hkd,
                          rel_recChosen_mono (Nat.le_max_left k₁ (max k₂ k₃)) (by simp) hch',
                          rel_bind_ok,
                          rel_force_mono (Nat.le_trans (Nat.le_max_left k₂ k₃)
                            (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) hfm',
                          rel_applyAll_mono (Nat.le_trans (Nat.le_max_right k₂ k₃)
                            (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) happ']
                      · refine .inr ⟨max k₁ (max k₂ k₃) + 1, ?_⟩
                        simp only [fire_cases, IxCC.Sem.later_succ, hqres, hqr', ← hPQ.recKindOf r, hkd,
                          rel_recChosen_mono (Nat.le_max_left k₁ (max k₂ k₃)) (by simp) hch',
                          rel_bind_ok,
                          rel_force_mono (Nat.le_trans (Nat.le_max_left k₂ k₃)
                            (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) hfm',
                          rel_applyAll_mono (Nat.le_trans (Nat.le_max_right k₂ k₃)
                            (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) hst₃]
                    · refine .inr ⟨max k₁ k₂ + 1, ?_⟩
                      simp only [fire_cases, IxCC.Sem.later_succ, hqres, hqr', ← hPQ.recKindOf r, hkd,
                        rel_recChosen_mono (Nat.le_max_left k₁ k₂) (by simp) hch', rel_bind_ok,
                        rel_force_mono (Nat.le_max_right k₁ k₂) (by simp) hst₂, rel_bind_stuck]
                  · refine .inr ⟨k₁ + 1, ?_⟩
                    simp only [fire_cases, IxCC.Sem.later_succ, hqres, hqr', ← hPQ.recKindOf r, hkd,
                      hst₁, rel_bind_stuck]
                cases hd with
                | refl =>
                  cases d with
                  | recr safe kk lvls np nmot nmin ni ind rules ty =>
                    exact hcaseBody safe kk lvls np nmot nmin ni ind rules ty hqr hf1
                  | _ => cases hf1
                | defn _ _ _ _ _ => cases hf1
                | recr safe kk lvls np nmot nmin ni ind ty _ =>
                  exact hcaseBody safe kk lvls np nmot nmin ni ind _ ty hqr hf1
        | _ => cases hf1
  | prim op =>
    rw [fire_prim] at hf
    obtain ⟨vs, hfa, hpv⟩ := rel_bind_eq_ok hf
    rcases forceAll_rel_of ih hargs hfa with ⟨k', vs', hfa', hvsSim⟩ | ⟨k', hst⟩
    · simp only [primValue] at hpv
      cases hla : litArgs vs with
      | none => simp only [hla] at hpv; cases hpv
      | some ns =>
        simp only [hla] at hpv
        rcases litArgs_relRefines hvsSim hla with hla' | hla'
        · have hpv' : primValue q op vs' = .ok v := by
            simp only [primValue, hla']
            cases hev : op.evalLits ns with
            | none => simp only [hev] at hpv; cases hpv
            | some r =>
              simp only [hev] at hpv ⊢
              cases r with
              | nat n => exact hpv
              | bool b => simpa [Program.boolValue, hPQ.known] using hpv
          exact .inl ⟨k', v, by rw [fire_prim, hfa', rel_bind_ok, hpv'], ValIrrSim.refl p q v⟩
        · exact .inr ⟨k', by simp only [fire_prim, hfa', rel_bind_ok, primValue, hla']⟩
    · exact .inr ⟨k', by rw [fire_prim, hst, rel_bind_stuck]⟩
  | word w op =>
    rw [fire_word] at hf
    cases hfs : Program.wordForceSlots w op args with
    | none => rw [hfs] at hf; cases hf
    | some toForce =>
      rw [hfs] at hf
      obtain ⟨vs, hfa, hwv⟩ := rel_bind_eq_ok hf
      obtain ⟨toForce', hfs', htfSim⟩ := wordForceSlots_relRefines hargs hfs
      rcases forceAll_rel_of ih htfSim hfa with ⟨k', vs', hfa', hvsSim⟩ | ⟨k', hst⟩
      · rcases wordValue_relRefines hPQ hvsSim hwv with hwv' | hwv'
        · exact .inl ⟨k', v, by simp only [fire_word, hfs', hfa', rel_bind_ok, hwv'], ValIrrSim.refl p q v⟩
        · exact .inr ⟨k', by simp only [fire_word, hfs', hfa', rel_bind_ok, hwv']⟩
      · exact .inr ⟨k', by simp only [fire_word, hfs', hst, rel_bind_stuck]⟩
  | array op =>
    rw [fire_array] at hf
    cases hfs : Program.arrayForceSlots op args with
    | none => rw [hfs] at hf; cases hf
    | some pair =>
      rw [hfs] at hf
      obtain ⟨sα, toForce⟩ := pair
      obtain ⟨vs, hfa, hav⟩ := rel_bind_eq_ok hf
      obtain ⟨sα', toForce', hfs', hsαSim, htfSim⟩ := arrayForceSlots_relRefines hargs hfs
      rcases forceAll_rel_of ih htfSim hfa with ⟨k', vs', hfa', hvsSim⟩ | ⟨k', hst⟩
      · rcases arrayValue_relRefines hPQ hsαSim hvsSim hav with ⟨v', hav', hvv'⟩ | hav'
        · exact .inl ⟨k', v', by simp only [fire_array, hfs', hfa', rel_bind_ok, hav'], hvv'⟩
        · exact .inr ⟨k', by simp only [fire_array, hfs', hfa', rel_bind_ok, hav']⟩
      · exact .inr ⟨k', by simp only [fire_array, hfs', hst, rel_bind_stuck]⟩
  | limb op =>
    rw [fire_limb] at hf
    cases hfs : Program.limbForceSlots op args with
    | none => rw [hfs] at hf; cases hf
    | some toForce =>
      rw [hfs] at hf
      obtain ⟨vs, hfa, hlv⟩ := rel_bind_eq_ok hf
      obtain ⟨toForce', hfs', htfSim⟩ := limbForceSlots_relRefines hargs hfs
      rcases forceAll_rel_of ih htfSim hfa with ⟨k', vs', hfa', hvsSim⟩ | ⟨k', hst⟩
      · rcases limbValue_relRefines hPQ hvsSim hlv with hlv' | hlv'
        · exact .inl ⟨k', v, by simp only [fire_limb, hfs', hfa', rel_bind_ok, hlv'], ValIrrSim.refl p q v⟩
        · exact .inr ⟨k', by simp only [fire_limb, hfs', hfa', rel_bind_ok, hlv']⟩
      · exact .inr ⟨k', by simp only [fire_limb, hfs', hst, rel_bind_stuck]⟩

private theorem apply_rel_of {f f' : Value} {s s' : Slot} {v : Value}
    (hf : ValIrrSim p q f f') (hs : SlotIrrSim p q s s') (ha : apply p k f s = .ok v) :
    (∃ k' v', apply q k' f' s' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', apply q k' f' s' = .stuck) := by
  cases hf with
  | irr_right _ _ _ _ =>
    exact .inr ⟨0, apply_other q 0 _ s' (by intros; nofun) (by intros; nofun)⟩
  | clo b b' ls hd hbody hρ =>
    rw [apply_clo] at ha
    by_cases hallow : b.propWhen.allowsBeta ls = true
    · simp only [ite_pos_rel hallow] at ha
      obtain ⟨j, rfl, hev⟩ := rel_later_eq_ok ha
      by_cases hallow' : b'.propWhen.allowsBeta ls = true
      · rcases (ih j (by omega)).eval ls _ _ _ _ v (.cons hs hρ) hbody hev with
          ⟨k', v', hev', hvv'⟩ | ⟨k', hst⟩
        · exact .inl ⟨k' + 1, v',
            by simp only [apply_clo, ite_pos_rel hallow', IxCC.Sem.later_succ, hev'], hvv'⟩
        · exact .inr ⟨k' + 1,
            by simp only [apply_clo, ite_pos_rel hallow', IxCC.Sem.later_succ, hst]⟩
      · exact .inr ⟨0, by simp only [apply_clo, ite_neg_rel hallow']⟩
    · simp only [ite_neg_rel hallow] at ha; cases ha
  | @pap h ls args0 args0' hargs =>
    rw [apply_pap] at ha
    have hargs' : SlotsIrrSim p q (args0 ++ [s]) (args0' ++ [s']) := hargs.append (.cons hs .nil)
    have hlen : (args0 ++ [s]).length = (args0' ++ [s']).length := hargs'.length
    have har : p.headArity h = q.headArity h := hPQ.headArity h
    by_cases heq : ((args0 ++ [s]).length == p.headArity h) = true
    · simp only [ite_pos_rel heq] at ha
      rcases fire_rel_of hPQ ih hargs' ha with ⟨k', v', hfire', hvv'⟩ | ⟨k', hst⟩
      · exact .inl ⟨k', v', by simp only [apply_pap, ← hlen, ← har, ite_pos_rel heq, hfire'], hvv'⟩
      · exact .inr ⟨k', by simp only [apply_pap, ← hlen, ← har, ite_pos_rel heq, hst]⟩
    · simp only [ite_neg_rel heq] at ha
      by_cases hlt : (args0 ++ [s]).length < p.headArity h
      · simp only [ite_pos_rel hlt, Result.ok.injEq] at ha
        subst ha
        exact .inl ⟨0, .pap h ls (args0' ++ [s']),
          by simp only [apply_pap, ← hlen, ← har, ite_neg_rel heq, ite_pos_rel hlt], .pap h ls hargs'⟩
      · simp only [ite_neg_rel hlt] at ha; cases ha
  | _ =>
    rw [apply_other p k _ s (by intros; nofun) (by intros; nofun)] at ha
    cases ha

private theorem applyAll_rel_of :
    ∀ {f f' : Value} {ss ss' : List Slot} {v : Value},
      ValIrrSim p q f f' → SlotsIrrSim p q ss ss' → applyAll p k f ss = .ok v →
      (∃ k' v', applyAll q k' f' ss' = .ok v' ∧ ValIrrSim p q v v') ∨
      (∃ k', applyAll q k' f' ss' = .stuck)
  | _, _, _, _, _, hf, .nil, h => by
    rw [applyAll_nil, Result.ok.injEq] at h
    subst h
    exact .inl ⟨0, _, applyAll_nil q 0 _, hf⟩
  | f, f', s :: ss, s' :: ss', v, hf, .cons hs hrest, h => by
    rw [applyAll_cons] at h
    obtain ⟨w, hw, h2⟩ := rel_bind_eq_ok h
    rcases apply_rel_of hPQ ih hf hs hw with ⟨k₁, w', hw', hww'⟩ | ⟨k₁, hst₁⟩
    · rcases applyAll_rel_of hww' hrest h2 with ⟨k₂, v', hv', hvv'⟩ | ⟨k₂, hst₂⟩
      · refine .inl ⟨max k₁ k₂, v', ?_, hvv'⟩
        rw [applyAll_cons, rel_apply_mono (Nat.le_max_left ..) (by simp) hw', rel_bind_ok,
          rel_applyAll_mono (Nat.le_max_right ..) (by simp) hv']
      · refine .inr ⟨max k₁ k₂, ?_⟩
        rw [applyAll_cons, rel_apply_mono (Nat.le_max_left ..) (by simp) hw', rel_bind_ok,
          rel_applyAll_mono (Nat.le_max_right ..) (by simp) hst₂]
    · exact .inr ⟨k₁, by rw [applyAll_cons, hst₁, rel_bind_stuck]⟩

private theorem headValue_rel_of {ls : Levels} {h : Head} {v : Value}
    (hv : headValue p k ls h = .ok v) :
    (∃ k' v', headValue q k' ls h = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', headValue q k' ls h = .stuck) := by
  rw [headValue_eq] at hv
  have har : p.headArity h = q.headArity h := hPQ.headArity h
  by_cases h0 : (p.headArity h == 0) = true
  · simp only [ite_pos_rel h0] at hv
    rcases fire_rel_of hPQ ih .nil hv with ⟨k', v', hf', hvv'⟩ | ⟨k', hst⟩
    · exact .inl ⟨k', v', by simp only [headValue_eq, ← har, ite_pos_rel h0, hf'], hvv'⟩
    · exact .inr ⟨k', by simp only [headValue_eq, ← har, ite_pos_rel h0, hst]⟩
  · simp only [ite_neg_rel h0, Result.ok.injEq] at hv
    subst hv
    exact .inl ⟨0, .pap h ls [], by simp only [headValue_eq, ← har, ite_neg_rel h0], .pap h ls .nil⟩

private theorem evalConst_rel_of {ls : Levels} {c : CId} {v : Value}
    (hc : evalConst p k ls c = .ok v) :
    (∃ k' v', evalConst q k' ls c = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', evalConst q k' ls c = .stuck) := by
  rw [evalConst_eq] at hc
  have hres := hPQ.resolve c
  generalize hpres : p.table.resolveOf c = rp at hres hc
  generalize hqres : q.table.resolveOf c = rq at hres
  cases hres with
  | eqn thm hb =>
    obtain ⟨j, rfl, hev⟩ := rel_later_eq_ok hc
    rcases (ih j (by omega)).eval ls [] [] _ _ v .nil hb hev with ⟨k', v', hev', hvv'⟩ | ⟨k', hst⟩
    · exact .inl ⟨k' + 1, v', by simp only [evalConst_eq, hqres, IxCC.Sem.later_succ, hev'], hvv'⟩
    · exact .inr ⟨k' + 1, by simp only [evalConst_eq, hqres, IxCC.Sem.later_succ, hst]⟩
  | refl =>
    cases rp with
    | some res =>
      cases res with
      | prim _ | word _ _ _ | array _ _ | limb _ _ | case _ =>
        rcases headValue_rel_of hPQ ih hc with ⟨k', v', hv', hvv'⟩ | ⟨k', hst⟩
        · exact .inl ⟨k', v', by simp only [evalConst_eq, hqres, hv'], hvv'⟩
        · exact .inr ⟨k', by simp only [evalConst_eq, hqres, hst]⟩
      | csimp g vs _ =>
        obtain ⟨j, rfl, hev⟩ := rel_later_eq_ok hc
        rcases (ih j (by omega)).eval ls [] [] (.const g vs) (.const g vs) v .nil
            (Term.RelRefines.refl _) hev with ⟨k', v', hev', hvv'⟩ | ⟨k', hst⟩
        · exact .inl ⟨k' + 1, v', by simp only [evalConst_eq, hqres, IxCC.Sem.later_succ, hev'], hvv'⟩
        · exact .inr ⟨k' + 1, by simp only [evalConst_eq, hqres, IxCC.Sem.later_succ, hst]⟩
      | eqn _ body =>
        obtain ⟨j, rfl, hev⟩ := rel_later_eq_ok hc
        rcases (ih j (by omega)).eval ls [] [] body body v .nil
            (Term.RelRefines.refl _) hev with ⟨k', v', hev', hvv'⟩ | ⟨k', hst⟩
        · exact .inl ⟨k' + 1, v', by simp only [evalConst_eq, hqres, IxCC.Sem.later_succ, hev'], hvv'⟩
        · exact .inr ⟨k' + 1, by simp only [evalConst_eq, hqres, IxCC.Sem.later_succ, hst]⟩
    | none =>
      have hd := hPQ.decl? c
      cases hpc : p.decl? c with
      | none => simp only [hpc] at hc; cases hc
      | some d =>
        cases hqc : q.decl? c with
        | none => simp only [hpc, hqc] at hd
        | some d' =>
          simp only [hpc, hqc] at hd hc
          cases hd with
          | refl =>
            cases d with
            | ctor _ _ _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _ =>
              rcases headValue_rel_of hPQ ih hc with ⟨k', v', hv', hvv'⟩ | ⟨k', hst⟩
              · exact .inl ⟨k', v', by simp only [evalConst_eq, hqres, hqc, hv'], hvv'⟩
              · exact .inr ⟨k', by simp only [evalConst_eq, hqres, hqc, hst]⟩
            | quot kind _ _ =>
              cases kind with
              | ctor | lift =>
                rcases headValue_rel_of hPQ ih hc with ⟨k', v', hv', hvv'⟩ | ⟨k', hst⟩
                · exact .inl ⟨k', v', by simp only [evalConst_eq, hqres, hqc, hv'], hvv'⟩
                · exact .inr ⟨k', by simp only [evalConst_eq, hqres, hqc, hst]⟩
              | _ => cases hc
            | defn kind safety _ _ body =>
              cases kind <;> cases safety <;> try cases hc
              · obtain ⟨j, rfl, hev⟩ := rel_later_eq_ok hc
                rcases (ih j (by omega)).eval ls [] [] body body v .nil
                    (Term.RelRefines.refl _) hev with ⟨k', v', hev', hvv'⟩ | ⟨k', hst⟩
                · exact .inl ⟨k' + 1, v',
                    by simp only [evalConst_eq, hqres, hqc, IxCC.Sem.later_succ, hev'], hvv'⟩
                · exact .inr ⟨k' + 1,
                    by simp only [evalConst_eq, hqres, hqc, IxCC.Sem.later_succ, hst]⟩
              · by_cases hop : p.table.isOpaqueByValue c = true
                · simp only [ite_pos_rel hop] at hc
                  obtain ⟨j, rfl, hev⟩ := rel_later_eq_ok hc
                  rcases (ih j (by omega)).eval ls [] [] body body v .nil
                      (Term.RelRefines.refl _) hev with ⟨k', v', hev', hvv'⟩ | ⟨k', hst⟩
                  · exact .inl ⟨k' + 1, v',
                      by simp only [evalConst_eq, hqres, hqc, ← hPQ.isOpaqueByValue c,
                        ite_pos_rel hop, IxCC.Sem.later_succ, hev'], hvv'⟩
                  · exact .inr ⟨k' + 1,
                      by simp only [evalConst_eq, hqres, hqc, ← hPQ.isOpaqueByValue c,
                        ite_pos_rel hop, IxCC.Sem.later_succ, hst]⟩
                · simp only [ite_neg_rel hop] at hc; cases hc
            | _ => cases hc
          | defn kind safety _ _ hbody =>
            cases kind <;> cases safety <;> try cases hc
            · obtain ⟨j, rfl, hev⟩ := rel_later_eq_ok hc
              rcases (ih j (by omega)).eval ls [] [] _ _ v .nil hbody hev with
                ⟨k', v', hev', hvv'⟩ | ⟨k', hst⟩
              · exact .inl ⟨k' + 1, v',
                  by simp only [evalConst_eq, hqres, hqc, IxCC.Sem.later_succ, hev'], hvv'⟩
              · exact .inr ⟨k' + 1,
                  by simp only [evalConst_eq, hqres, hqc, IxCC.Sem.later_succ, hst]⟩
            · by_cases hop : p.table.isOpaqueByValue c = true
              · simp only [ite_pos_rel hop] at hc
                obtain ⟨j, rfl, hev⟩ := rel_later_eq_ok hc
                rcases (ih j (by omega)).eval ls [] [] _ _ v .nil hbody hev with
                  ⟨k', v', hev', hvv'⟩ | ⟨k', hst⟩
                · exact .inl ⟨k' + 1, v',
                    by simp only [evalConst_eq, hqres, hqc, ← hPQ.isOpaqueByValue c,
                      ite_pos_rel hop, IxCC.Sem.later_succ, hev'], hvv'⟩
                · exact .inr ⟨k' + 1,
                    by simp only [evalConst_eq, hqres, hqc, ← hPQ.isOpaqueByValue c,
                      ite_pos_rel hop, IxCC.Sem.later_succ, hst]⟩
              · simp only [ite_neg_rel hop] at hc; cases hc
          | recr _ _ _ _ _ _ _ _ _ _ =>
            rcases headValue_rel_of hPQ ih hc with ⟨k', v', hv', hvv'⟩ | ⟨k', hst⟩
            · exact .inl ⟨k', v', by simp only [evalConst_eq, hqres, hqc, hv'], hvv'⟩
            · exact .inr ⟨k', by simp only [evalConst_eq, hqres, hqc, hst]⟩

private theorem eval_rel_of {ls : Levels} {ρ ρ' : Env} {t t' : Term} {v : Value}
    (hρ : SlotsIrrSim p q ρ ρ') (ht : Term.RelRefines t t') (he : eval p k ls ρ t = .ok v) :
    (∃ k' v', eval q k' ls ρ' t' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', eval q k' ls ρ' t' = .stuck) := by
  induction ht generalizing ρ ρ' v with
  | var i =>
    rw [eval_var] at he
    cases hget : ρ[i]? with
    | none => rw [hget] at he; cases he
    | some s =>
      rw [hget] at he
      obtain ⟨s', hget', hsSim⟩ := hρ.getElem?_some hget
      rcases force_rel_of ih hsSim he with ⟨k', v', hf', hvv'⟩ | ⟨k', hst⟩
      · exact .inl ⟨k', v', by rw [eval_var, hget']; exact hf', hvv'⟩
      · exact .inr ⟨k', by rw [eval_var, hget']; exact hst⟩
  | sort u =>
    rw [eval_sort, Result.ok.injEq] at he
    subst he
    exact .inl ⟨0, _, eval_sort q 0 ls ρ' u, .irr_right ..⟩
  | const c us =>
    rw [eval_const] at he
    rcases evalConst_rel_of hPQ ih he with ⟨k', v', hc', hvv'⟩ | ⟨k', hst⟩
    · exact .inl ⟨k', v', by rw [eval_const]; exact hc', hvv'⟩
    · exact .inr ⟨k', by rw [eval_const]; exact hst⟩
  | natLit n =>
    rw [eval_natLit, Result.ok.injEq] at he
    subst he
    exact .inl ⟨0, .lit n, eval_natLit q 0 ls ρ' n, .lit n⟩
  | strLit s =>
    rw [eval_strLit, Result.ok.injEq] at he
    subst he
    exact .inl ⟨0, .str s, eval_strLit q 0 ls ρ' s, .str s⟩
  | lam bd bd' _ hd hbody _ _ =>
    rw [eval_lam, Result.ok.injEq] at he
    subst he
    exact .inl ⟨0, _, eval_lam q 0 ls ρ' bd' _ _, .clo bd bd' ls hd hbody hρ⟩
  | pi bd _ _ _ _ =>
    rw [eval_pi, Result.ok.injEq] at he
    subst he
    exact .inl ⟨0, _, eval_pi q 0 ls ρ' bd _ _, .irr_right ..⟩
  | proj s i _ ihe =>
    rw [eval_proj] at he
    obtain ⟨w, hw, hproj⟩ := rel_bind_eq_ok he
    rcases ihe hρ hw with ⟨k', w', hw', hww'⟩ | ⟨k', hst⟩
    · rcases projectField_relRefines hPQ hww' hproj with ⟨v', hproj', hvv'⟩ | hprojSt
      · exact .inl ⟨k', v', by rw [eval_proj, hw', rel_bind_ok, hproj'], hvv'⟩
      · exact .inr ⟨k', by rw [eval_proj, hw', rel_bind_ok, hprojSt]⟩
    · exact .inr ⟨k', by rw [eval_proj, hst, rel_bind_stuck]⟩
  | @letE nonDep m r r' ty ty' val val' body body' hr _ _ _ _ ihv ihb =>
    rw [eval_letE] at he
    by_cases hirr' : r'.irrAt ls = true
    · by_cases hirr : r.irrAt ls = true
      · simp only [ite_pos_rel hirr] at he
        rcases ihb (.cons (.irr_right (.val (.irr (some val) ρ ls)) (some val') ρ' ls) hρ) he with
          ⟨k', v', hb', hvv'⟩ | ⟨k', hst⟩
        · exact .inl ⟨k', v', by simp only [eval_letE, ite_pos_rel hirr']; exact hb', hvv'⟩
        · exact .inr ⟨k', by simp only [eval_letE, ite_pos_rel hirr']; exact hst⟩
      · simp only [ite_neg_rel hirr] at he
        obtain ⟨x, _, hb⟩ := rel_bind_eq_ok he
        rcases ihb (.cons (.irr_right (.val x) (some val') ρ' ls) hρ) hb with
          ⟨k', v', hb', hvv'⟩ | ⟨k', hst⟩
        · exact .inl ⟨k', v', by simp only [eval_letE, ite_pos_rel hirr']; exact hb', hvv'⟩
        · exact .inr ⟨k', by simp only [eval_letE, ite_pos_rel hirr']; exact hst⟩
    · have hirr : r.irrAt ls ≠ true := fun h => hirr' (hr ls h)
      simp only [ite_neg_rel hirr] at he
      obtain ⟨x, hx, hb⟩ := rel_bind_eq_ok he
      rcases ihv hρ hx with ⟨k₁, x', hx', hxx'⟩ | ⟨k₁, hst₁⟩
      · rcases ihb (.cons (.val hxx') hρ) hb with ⟨k₂, v', hb', hvv'⟩ | ⟨k₂, hst₂⟩
        · refine .inl ⟨max k₁ k₂, v', ?_, hvv'⟩
          simp only [eval_letE, ite_neg_rel hirr',
            rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hx', rel_bind_ok,
            rel_eval_mono (Nat.le_max_right k₁ k₂) (by simp) hb']
        · refine .inr ⟨max k₁ k₂, ?_⟩
          simp only [eval_letE, ite_neg_rel hirr',
            rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hx', rel_bind_ok,
            rel_eval_mono (Nat.le_max_right k₁ k₂) (by simp) hst₂]
      · exact .inr ⟨k₁, by simp only [eval_letE, ite_neg_rel hirr', hst₁, rel_bind_stuck]⟩
  | @app f g a b m r r' hr _ ha ihf iha =>
    rw [eval_app] at he
    obtain ⟨fv, hfv, hrest⟩ := rel_bind_eq_ok he
    rcases ihf hρ hfv with ⟨k₁, fv', hfv', hfvSim⟩ | ⟨k₁, hst₁⟩
    · by_cases hirr' : r'.irrAt ls = true
      · by_cases hirr : r.irrAt ls = true
        · simp only [ite_pos_rel hirr] at hrest
          rcases apply_rel_of hPQ ih hfvSim
              (.irr_right (.val (.irr (some a) ρ ls)) (some b) ρ' ls) hrest with
            ⟨k₂, v', happ', hvv'⟩ | ⟨k₂, hst₂⟩
          · refine .inl ⟨max k₁ k₂, v', ?_, hvv'⟩
            simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hfv',
              rel_bind_ok, ite_pos_rel hirr',
              rel_apply_mono (Nat.le_max_right k₁ k₂) (by simp) happ']
          · refine .inr ⟨max k₁ k₂, ?_⟩
            simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hfv',
              rel_bind_ok, ite_pos_rel hirr',
              rel_apply_mono (Nat.le_max_right k₁ k₂) (by simp) hst₂]
        · simp only [ite_neg_rel hirr] at hrest
          cases m with
          | strict =>
            obtain ⟨x, _, happ⟩ := rel_bind_eq_ok hrest
            rcases apply_rel_of hPQ ih hfvSim (.irr_right (.val x) (some b) ρ' ls) happ with
              ⟨k₂, v', happ', hvv'⟩ | ⟨k₂, hst₂⟩
            · refine .inl ⟨max k₁ k₂, v', ?_, hvv'⟩
              simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hfv',
                rel_bind_ok, ite_pos_rel hirr',
                rel_apply_mono (Nat.le_max_right k₁ k₂) (by simp) happ']
            · refine .inr ⟨max k₁ k₂, ?_⟩
              simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hfv',
                rel_bind_ok, ite_pos_rel hirr',
                rel_apply_mono (Nat.le_max_right k₁ k₂) (by simp) hst₂]
          | byName =>
            rcases apply_rel_of hPQ ih hfvSim (.irr_right (.name a ρ ls) (some b) ρ' ls) hrest with
              ⟨k₂, v', happ', hvv'⟩ | ⟨k₂, hst₂⟩
            · refine .inl ⟨max k₁ k₂, v', ?_, hvv'⟩
              simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hfv',
                rel_bind_ok, ite_pos_rel hirr',
                rel_apply_mono (Nat.le_max_right k₁ k₂) (by simp) happ']
            · refine .inr ⟨max k₁ k₂, ?_⟩
              simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hfv',
                rel_bind_ok, ite_pos_rel hirr',
                rel_apply_mono (Nat.le_max_right k₁ k₂) (by simp) hst₂]
      · have hirr : r.irrAt ls ≠ true := fun h => hirr' (hr ls h)
        simp only [ite_neg_rel hirr] at hrest
        cases m with
        | strict =>
          obtain ⟨x, hx, happ⟩ := rel_bind_eq_ok hrest
          rcases iha hρ hx with ⟨k₂, x', hx', hxx'⟩ | ⟨k₂, hst₂⟩
          · rcases apply_rel_of hPQ ih hfvSim (.val hxx') happ with
              ⟨k₃, v', happ', hvv'⟩ | ⟨k₃, hst₃⟩
            · refine .inl ⟨max k₁ (max k₂ k₃), v', ?_, hvv'⟩
              simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ (max k₂ k₃)) (by simp) hfv',
                rel_bind_ok, ite_neg_rel hirr',
                rel_eval_mono (Nat.le_trans (Nat.le_max_left k₂ k₃)
                  (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) hx',
                rel_apply_mono (Nat.le_trans (Nat.le_max_right k₂ k₃)
                  (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) happ']
            · refine .inr ⟨max k₁ (max k₂ k₃), ?_⟩
              simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ (max k₂ k₃)) (by simp) hfv',
                rel_bind_ok, ite_neg_rel hirr',
                rel_eval_mono (Nat.le_trans (Nat.le_max_left k₂ k₃)
                  (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) hx',
                rel_apply_mono (Nat.le_trans (Nat.le_max_right k₂ k₃)
                  (Nat.le_max_right k₁ (max k₂ k₃))) (by simp) hst₃]
          · refine .inr ⟨max k₁ k₂, ?_⟩
            simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hfv',
              rel_bind_ok, ite_neg_rel hirr',
              rel_eval_mono (Nat.le_max_right k₁ k₂) (by simp) hst₂, rel_bind_stuck]
        | byName =>
          rcases apply_rel_of hPQ ih hfvSim (.name ls ha hρ) hrest with
            ⟨k₂, v', happ', hvv'⟩ | ⟨k₂, hst₂⟩
          · refine .inl ⟨max k₁ k₂, v', ?_, hvv'⟩
            simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hfv',
              rel_bind_ok, ite_neg_rel hirr',
              rel_apply_mono (Nat.le_max_right k₁ k₂) (by simp) happ']
          · refine .inr ⟨max k₁ k₂, ?_⟩
            simp only [eval_app, rel_eval_mono (Nat.le_max_left k₁ k₂) (by simp) hfv',
              rel_bind_ok, ite_neg_rel hirr',
              rel_apply_mono (Nat.le_max_right k₁ k₂) (by simp) hst₂]
    · exact .inr ⟨k₁, by rw [eval_app, hst₁, rel_bind_stuck]⟩

end RelStep

private theorem relSimAt {p q : Program} (hPQ : Program.RelRefines p q) :
    ∀ k, RelSimAt p q k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    exact
      { eval := fun _ _ _ _ _ _ hρ ht he => eval_rel_of hPQ ih hρ ht he
        apply := fun _ _ _ _ _ hf hs ha => apply_rel_of hPQ ih hf hs ha
        applyAll := fun _ _ _ _ _ hf hss ha => applyAll_rel_of hPQ ih hf hss ha
        fire := fun _ _ _ _ _ hargs hf => fire_rel_of hPQ ih hargs hf
        force := fun _ _ _ hs hf => force_rel_of ih hs hf
        forceAll := fun _ _ _ hss hf => forceAll_rel_of ih hss hf
        evalConst := fun _ _ _ hc => evalConst_rel_of hPQ ih hc }

/-- **Forward simulation for monotone relevance annotation (`eval_relRefines_forward`)**:
any terminating evaluation of `p` is simulated by `q` up to `ValIrrSim` or post-install
stuckness (e.g. if an installed tag marked a live value `.irr` or forbade a β-step). -/
theorem eval_relRefines_forward {p q : Program} (hPQ : Program.RelRefines p q)
    {k : Nat} {ls : Levels} {ρ ρ' : Env} {t t' : Term} {v : Value}
    (hρ : SlotsIrrSim p q ρ ρ') (ht : Term.RelRefines t t')
    (he : eval p k ls ρ t = .ok v) :
    (∃ k' v', eval q k' ls ρ' t' = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', eval q k' ls ρ' t' = .stuck) :=
  (relSimAt hPQ k).eval ls ρ ρ' t t' v hρ ht he

/-- **Program-level forward simulation for `Program.RelRefines`**. -/
theorem run_relRefines_forward {p q : Program} (hPQ : Program.RelRefines p q)
    {k : Nat} {root : CId} {xs : List Value} {v : Value}
    (hrun : run p k root xs = .ok v) :
    (∃ k' v', run q k' root xs = .ok v' ∧ ValIrrSim p q v v') ∨
    (∃ k', run q k' root xs = .stuck) := by
  rw [run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := rel_bind_eq_ok hrun
  rcases (relSimAt hPQ k).evalConst [] root f hf with ⟨k₁, f', hf', hff'⟩ | ⟨k₁, hst₁⟩
  · rcases (relSimAt hPQ k).applyAll f f' (xs.map .val) (xs.map .val) v hff'
        (SlotsIrrSim.refl p q (xs.map .val)) happ with ⟨k₂, v', happ', hvv'⟩ | ⟨k₂, hst₂⟩
    · refine .inl ⟨max k₁ k₂, v', ?_, hvv'⟩
      rw [run_eq, rel_evalConst_mono (Nat.le_max_left ..) (by simp) hf', rel_bind_ok,
        rel_applyAll_mono (Nat.le_max_right ..) (by simp) happ']
    · refine .inr ⟨max k₁ k₂, ?_⟩
      rw [run_eq, rel_evalConst_mono (Nat.le_max_left ..) (by simp) hf', rel_bind_ok,
        rel_applyAll_mono (Nat.le_max_right ..) (by simp) hst₂]
  · exact .inr ⟨k₁, by rw [run_eq, hst₁, rel_bind_stuck]⟩

end RelForward

namespace Relevance.Proof

open IxCC.Sem (Result Behaviour ClockMono Sim behaviour)

/-- `installTerm` changes only relevance tags (`Term.RelEq`). -/
theorem installTerm_relEq :
    ∀ (t : Term) (tags : List Tag) (i : Nat) {t' : Term} {rest : List Tag} {i' : Nat},
      installTerm t tags i = .ok (t', rest, i') → Term.RelEq t t'
  | .lam b d body, tags, i, t', rest, i', h => by
    unfold installTerm at h
    cases tags with
    | nil => cases h
    | cons tag tags =>
      cases tag with
      | lam r pw =>
        simp only [bind, Except.bind, pure, Except.pure] at h
        cases hi : installTerm body tags (i + 1) with
        | error _ => rw [hi] at h; cases h
        | ok res =>
          rcases res with ⟨body', rest', i''⟩
          rw [hi] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .lam b { b with rel := r, propWhen := pw } rfl
            (Term.RelEq.refl d) (installTerm_relEq body tags (i + 1) hi)
      | arg _ | letE _ => cases h
  | .app f a m r₀, tags, i, t', rest, i', h => by
    unfold installTerm at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hf : installTerm f tags i with
    | error _ => rw [hf] at h; cases h
    | ok rf =>
      rcases rf with ⟨f', tags1, i1⟩
      rw [hf] at h
      cases tags1 with
      | nil => cases h
      | cons tag tags2 =>
        cases tag with
        | arg r =>
          dsimp only at h
          split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .app m r₀ r (installTerm_relEq f tags i hf) (Term.RelEq.refl a)
          · cases ha : installTerm a tags2 (i1 + 1) with
            | error _ => rw [ha] at h; cases h
            | ok ra =>
              rcases ra with ⟨a', tags3, i3⟩
              rw [ha] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .app m r₀ r (installTerm_relEq f tags i hf)
                (installTerm_relEq a tags2 (i1 + 1) ha)
        | lam _ _ | letE _ => cases h
  | .letE nonDep lm r₀ ty v body, tags, i, t', rest, i', h => by
    unfold installTerm at h
    cases tags with
    | nil => cases h
    | cons tag tags =>
      cases tag with
      | letE r =>
        simp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · cases hb : installTerm body tags (i + 1) with
          | error _ => rw [hb] at h; cases h
          | ok rb =>
            rcases rb with ⟨body', rest', i''⟩
            rw [hb] at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact .letE nonDep lm r₀ r (Term.RelEq.refl ty) (Term.RelEq.refl v)
              (installTerm_relEq body tags (i + 1) hb)
        · cases hv : installTerm v tags (i + 1) with
          | error _ => rw [hv] at h; cases h
          | ok rv =>
            rcases rv with ⟨v', tags1, i1⟩
            rw [hv] at h
            dsimp only at h
            cases hb : installTerm body tags1 i1 with
            | error _ => rw [hb] at h; cases h
            | ok rb =>
              rcases rb with ⟨body', rest', i''⟩
              rw [hb] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact .letE nonDep lm r₀ r (Term.RelEq.refl ty)
                (installTerm_relEq v tags (i + 1) hv) (installTerm_relEq body tags1 i1 hb)
      | lam _ _ | arg _ => cases h
  | .proj s k e, tags, i, t', rest, i', h => by
    unfold installTerm at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases he : installTerm e tags i with
    | error _ => rw [he] at h; cases h
    | ok re =>
      rcases re with ⟨e', rest', i''⟩
      rw [he] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .proj s k (installTerm_relEq e tags i he)
  | .var _, _, _, _, _, _, h => by
    unfold installTerm at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .refl _
  | .sort _, _, _, _, _, _, h => by
    unfold installTerm at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .refl _
  | .const _ _, _, _, _, _, _, h => by
    unfold installTerm at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .refl _
  | .pi _ _ _, _, _, _, _, _, h => by
    unfold installTerm at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .refl _
  | .natLit _, _, _, _, _, _, h => by
    unfold installTerm at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .refl _
  | .strLit _, _, _, _, _, _, h => by
    unfold installTerm at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .refl _

/-- `installNodes` changes only relevance tags (`Program.RelEq`). -/
theorem installNodes_relEq :
    ∀ (p : Program) (nodes : List (TermKey × List Tag)) {p' : Program},
      installNodes p nodes = .ok p' → Program.RelEq p p'
  | p, [], p', h => by
    simp only [installNodes, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .refl p
  | p, (key, tags) :: rest, p', h => by
    unfold installNodes at h
    cases ht : p.termOf key with
    | none => simp [ht, throw, MonadExcept.throw] at h
    | some t =>
      simp only [ht, bind, Except.bind] at h
      cases hi : installTerm t tags 0 with
      | error _ => rw [hi] at h; cases h
      | ok res =>
        rcases res with ⟨t', left, _⟩
        rw [hi] at h
        by_cases hempty : left.isEmpty = true
        · simp only [hempty, ↓reduceIte] at h
          have hstep : Program.RelEq p (p.setTerm key t') :=
            setTerm_relEq p key t' fun t₀ ht₀ => by
              rw [ht, Option.some.injEq] at ht₀
              subst ht₀
              exact installTerm_relEq t tags 0 hi
          exact hstep.trans (installNodes_relEq (p.setTerm key t') rest h)
        · simp [hempty, throw, MonadExcept.throw] at h

/-- **`Relevance.install` changes only relevance annotations (`Program.RelEq`)**. -/
theorem install_relEq {p p' : Program} {ann : Ann} (h : install p ann = .ok p') :
    Program.RelEq p p' :=
  installNodes_relEq p ann.nodes h

/-- On any unannotated program (`Program.AllRel p`), `Relevance.install` produces a monotone
relevance refinement (`Program.RelRefines p p'`). -/
theorem install_relRefines {p p' : Program} {ann : Ann}
    (hall : Program.AllRel p) (h : install p ann = .ok p') :
    Program.RelRefines p p' :=
  hall.relRefines_of_relEq (install_relEq h)

/-- **Term-level semantic preservation of `Relevance.install` (`install_preserves_eval`)**:
when `p` is unannotated (`Program.AllRel p`), `Relevance.install p ann = .ok p'`, and `p'` does
not get stuck on `(ls, ρ', t')`, every `.ok` evaluation of `p` is matched by an `.ok` evaluation
of `p'` with a `ValIrrSim`-related result. -/
theorem install_preserves_eval {p p' : Program} {ann : Ann}
    (hall : Program.AllRel p) (hinst : install p ann = .ok p')
    {k : Nat} {ls : Levels} {ρ ρ' : Env} {t t' : Term} {v : Value}
    (hρ : SlotsIrrSim p p' ρ ρ') (ht : Term.RelRefines t t')
    (he : eval p k ls ρ t = .ok v)
    (hns : ∀ k', eval p' k' ls ρ' t' ≠ .stuck) :
    ∃ k' v', eval p' k' ls ρ' t' = .ok v' ∧ ValIrrSim p p' v v' := by
  rcases eval_relRefines_forward (install_relRefines hall hinst) hρ ht he with
    ⟨k', v', he', hsim⟩ | ⟨k', hst⟩
  · exact ⟨k', v', he', hsim⟩
  · exact absurd hst (hns k')

/-- **Program-level dichotomy for `Relevance.install`**: every `.ok` run of an unannotated
program `p` either produces a `ValIrrSim`-related `.ok` run of `p'` or gets stuck in `p'`. -/
theorem install_preserves_run_or_stuck {p p' : Program} {ann : Ann}
    (hall : Program.AllRel p) (hinst : install p ann = .ok p')
    {k : Nat} {root : CId} {xs : List Value} {v : Value}
    (hrun : Src.run p k root xs = .ok v) :
    (∃ k' v', Src.run p' k' root xs = .ok v' ∧ ValIrrSim p p' v v') ∨
    (∃ k', Src.run p' k' root xs = .stuck) :=
  run_relRefines_forward (install_relRefines hall hinst) hrun

/-- **Program-level semantic preservation of `Relevance.install` (`install_preserves_run`)**:
when `p` is unannotated (`Program.AllRel p`), `Relevance.install p ann = .ok p'`, and `p'` does
not get stuck on `(root, xs)`, every terminating `Src.run p` is preserved as a terminating
`Src.run p'` with a `ValIrrSim`-related value. -/
theorem install_preserves_run {p p' : Program} {ann : Ann}
    (hall : Program.AllRel p) (hinst : install p ann = .ok p')
    {k : Nat} {root : CId} {xs : List Value} {v : Value}
    (hrun : Src.run p k root xs = .ok v)
    (hns : ∀ k', Src.run p' k' root xs ≠ .stuck) :
    ∃ k' v', Src.run p' k' root xs = .ok v' ∧ ValIrrSim p p' v v' := by
  rcases install_preserves_run_or_stuck hall hinst hrun with ⟨k', v', hrun', hsim⟩ | ⟨k', hst⟩
  · exact ⟨k', v', hrun', hsim⟩
  · exact absurd hst (hns k')

/-- **Backward agreement of `Relevance.install` on terminating runs**: when both `p` and
`p'` terminate on `(root, xs)`, their results satisfy `ValIrrSim p p' v v'`, so every
defined `readback` observation on `v'` (in particular `readbackAll`) holds identically on `v`. -/
theorem install_backward_of_terminates {p p' : Program} {ann : Ann}
    (hall : Program.AllRel p) (hinst : install p ann = .ok p')
    {k k' : Nat} {root : CId} {xs : List Value} {v v' : Value}
    (hrun : Src.run p k root xs = .ok v) (hrun' : Src.run p' k' root xs = .ok v') :
    ValIrrSim p p' v v' ∧
      ∀ keep o, readback p' keep v' = some o → readback p keep v = some o := by
  have hns : ∀ j, Src.run p' j root xs ≠ .stuck := by
    intro j hst
    have heq := (Src.run_mono p' root xs).eq_of_ne_timeout (k := k') (k' := j)
      (by rw [hrun']; simp) (by rw [hst]; simp)
    rw [hrun', hst] at heq
    cases heq
  obtain ⟨k'', v'', hrun'', hsim⟩ := install_preserves_run hall hinst hrun hns
  have hvEq : v'' = v' := by
    have heq := (Src.run_mono p' root xs).eq_of_ne_timeout (k := k'') (k' := k')
      (by rw [hrun'']; simp) (by rw [hrun']; simp)
    rw [hrun'', hrun'] at heq
    exact Result.ok.inj heq
  subst hvEq
  exact ⟨hsim, fun keep _ hrb => hsim.readback_pullback (install_relRefines hall hinst) keep hrb⟩

/-- **Clocked simulation (`Sem.Sim`) for `Relevance.install`** on every input where either
`p` terminates and `p'` does not get stuck, or `p` gets stuck. -/
theorem relevance_install_sim {p p' : Program} {ann : Ann}
    (hall : Program.AllRel p) (hinst : install p ann = .ok p')
    {root : CId} {xs : List Value}
    (htos : ((∃ k v, Src.run p k root xs = .ok v) ∧ ∀ k', Src.run p' k' root xs ≠ .stuck) ∨
            (∃ k, Src.run p k root xs = .stuck)) :
    ∃ f : Nat → Nat,
      Sim (ValIrrSim p p') f (fun k => Src.run p k root xs) (fun k => Src.run p' k root xs) := by
  rcases htos with ⟨⟨k₀, v₀, hok⟩, hns⟩ | ⟨k₀, hst⟩
  · refine ⟨fun _ => k₀, ?_, ?_⟩
    · intro k hk
      have heq : Src.run p k root xs = .ok v₀ := by
        have h := (Src.run_mono p root xs).eq_of_ne_timeout (k := k) (k' := k₀) hk
          (by rw [hok]; simp)
        exact h.trans hok
      rw [heq]
      obtain ⟨k', v', hrun', hsim⟩ := install_preserves_run hall hinst hok hns
      exact ⟨k', by rw [hrun']; exact .ok hsim⟩
    · intro _ ht
      rw [hok] at ht
      cases ht
  · refine ⟨fun _ => k₀, ?_, ?_⟩
    · intro k hk
      have heq : Src.run p k root xs = .stuck := by
        have h := (Src.run_mono p root xs).eq_of_ne_timeout (k := k) (k' := k₀) hk
          (by rw [hst]; simp)
        exact h.trans hst
      rw [heq]
      exact ⟨0, .stuck⟩
    · intro _ ht
      rw [hst] at ht
      cases ht

/-- **Behaviour refinement (`Sem.Behaviour.Refines`) for `Relevance.install`** (`S2-1`). -/
theorem relevance_install_refines {p p' : Program} {ann : Ann}
    (hall : Program.AllRel p) (hinst : install p ann = .ok p')
    {root : CId} {xs : List Value}
    (htos : ((∃ k v, Src.run p k root xs = .ok v) ∧ ∀ k', Src.run p' k' root xs ≠ .stuck) ∨
            (∃ k, Src.run p k root xs = .stuck)) :
    Behaviour.Refines (ValIrrSim p p')
      (behaviour fun k => Src.run p k root xs)
      (behaviour fun k => Src.run p' k root xs) := by
  obtain ⟨_, hsim⟩ := relevance_install_sim hall hinst htos
  exact hsim.refines (Src.run_mono p root xs) (Src.run_mono p' root xs)

end Relevance.Proof

end IxCC.Src
