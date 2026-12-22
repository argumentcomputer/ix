import IxCC.Src.Lazify
import IxCC.Src.Proof.NatMap
import IxCC.Src.Proof.Mono
import IxCC.Src.Readback
import IxCC.Sem.Simulation

/-! # What `Src.Lazify` changes: only application modes

`Lazify.run` rewrites the runtime terms it is given: a definition's value or
an `eqn` body through `Lazify.term`, and a recursor rule's right-hand side
through `Lazify.ihs` and then `Lazify.term`. This module proves that it
changes nothing but the `Mode` of application nodes:

- `Term.ModeEq t u`: `t` and `u` are the same term except, possibly, for the
  `Mode` of their application nodes;
- `Program.ModeEq p q`: `p` and `q` have the same size, roots, pins, resource
  bindings, `recKind`, `lazy`, `inline` and opaque tables, the same constants
  (identity, address and declaration), except that a definition's value, a
  recursor rule's right-hand side and an `eqn` body may differ by
  `Term.ModeEq`;
- `Lazify.run_modeEq`: `Program.ModeEq p (Lazify.run p keys)` for every `p`
  and every key list, through `term_modeEq`, `spine_modeEq`, `ihs_modeEq` and
  `step_modeEq`; `Lazify.run_termOf` restates it per runtime term;
- `Term.ModeLazifies` / `Program.ModeLazifies` / `Lazify.run_modeLazifies`:
  the monotone refinement recording that `Lazify.run` only changes `.strict`
  applications to `.byName` (never strictifying `.byName` to `.strict`);
- `eval_modeEq_forward` / `run_modeEq_forward` / `Lazify.run_lazify_forward`:
  **forward semantic preservation under SrcEval** — every `.ok` evaluation of
  `p` is simulated by an `.ok` evaluation of any lazified program `q`
  (including `Lazify.run p keys`), preserving `readback` / `readbackAll`
  exactly and yielding exact value equality on literals, strings, and nullary
  constructors. -/

set_option autoImplicit false

namespace IxCC.Src

open IxCC.Ixon

namespace Term

/-- `ModeEq t u`: `t` and `u` are the same term except, possibly, for the
evaluation `Mode` of their application nodes. Everything else must be equal:
variables, sorts, constants with their universe arguments, binders (written
contract, relevance tag and `propWhen`), Π result contracts, `let` contracts
and relevance tags, the relevance tag of every argument, projections and
literals. Unlike `Term.eqv` (the table checks' equality), it compares tags,
binders and contracts. -/
inductive ModeEq : Term → Term → Prop
  | var (i : Nat) : ModeEq (.var i) (.var i)
  | sort (u : Univ) : ModeEq (.sort u) (.sort u)
  | const (c : CId) (us : List Univ) : ModeEq (.const c us) (.const c us)
  | app {f g a b : Term} (m m' : Mode) (r : Rel) :
      ModeEq f g → ModeEq a b → ModeEq (.app f a m r) (.app g b m' r)
  | lam (bd : Binder) {d d' t t' : Term} :
      ModeEq d d' → ModeEq t t' → ModeEq (.lam bd d t) (.lam bd d' t')
  | pi (bd : Binder) {d d' t t' : Term} :
      ModeEq d d' → ModeEq t t' → ModeEq (.pi bd d t) (.pi bd d' t')
  | letE (nonDep : Bool) (m : V3.LetMode) (r : Rel) {ty ty' v v' b b' : Term} :
      ModeEq ty ty' → ModeEq v v' → ModeEq b b' →
      ModeEq (.letE nonDep m r ty v b) (.letE nonDep m r ty' v' b')
  | proj (s : CId) (i : Nat) {e e' : Term} : ModeEq e e' → ModeEq (.proj s i e) (.proj s i e')
  | natLit (n : Nat) : ModeEq (.natLit n) (.natLit n)
  | strLit (s : String) : ModeEq (.strLit s) (.strLit s)

theorem ModeEq.refl : ∀ t : Term, ModeEq t t
  | .var i => .var i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a m r => .app m m r (ModeEq.refl f) (ModeEq.refl a)
  | .lam b d t => .lam b (ModeEq.refl d) (ModeEq.refl t)
  | .pi b d t => .pi b (ModeEq.refl d) (ModeEq.refl t)
  | .letE nonDep m r t v b => .letE nonDep m r (ModeEq.refl t) (ModeEq.refl v) (ModeEq.refl b)
  | .proj s i e => .proj s i (ModeEq.refl e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

theorem ModeEq.trans {t u v : Term} (h₁ : ModeEq t u) (h₂ : ModeEq u v) : ModeEq t v := by
  induction h₁ generalizing v with
  | var => exact h₂
  | sort => exact h₂
  | const => exact h₂
  | app m m' r _ _ ihf iha =>
    cases h₂ with
    | app _ m'' _ hf ha => exact .app m m'' r (ihf hf) (iha ha)
  | lam bd _ _ ihd iht =>
    cases h₂ with
    | lam _ hd ht => exact .lam bd (ihd hd) (iht ht)
  | pi bd _ _ ihd iht =>
    cases h₂ with
    | pi _ hd ht => exact .pi bd (ihd hd) (iht ht)
  | letE nonDep m r _ _ _ ihty ihv ihb =>
    cases h₂ with
    | letE _ _ _ hty hv hb => exact .letE nonDep m r (ihty hty) (ihv hv) (ihb hb)
  | proj s i _ ihe =>
    cases h₂ with
    | proj _ _ he => exact .proj s i (ihe he)
  | natLit => exact h₂
  | strLit => exact h₂

/-- `mkApps` of `ModeEq` heads over argument lists with the same terms and
relevance tags (modes may differ). -/
theorem mkApps_modeEq :
    ∀ (args args' : List Arg) {h h' : Term}, ModeEq h h' →
      args.map (fun x => (x.1, x.2.2)) = args'.map (fun x => (x.1, x.2.2)) →
      ModeEq (mkApps h args) (mkApps h' args')
  | [], [], _, _, hh, _ => hh
  | [], _ :: _, _, _, _, he => by simp at he
  | _ :: _, [], _, _, _, he => by simp at he
  | (a, m, r) :: as, (a', m', r') :: as', h, h', hh, he => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, hrest⟩ := he
    exact mkApps_modeEq as as' (.app m m' r hh (ModeEq.refl a)) hrest

/-- Re-wrapping a λ-telescope over `ModeEq` bodies. -/
theorem foldrLam_modeEq :
    ∀ (bs : List (Binder × Term)) {b b' : Term}, ModeEq b b' →
      ModeEq (bs.foldr (fun (bd, d) acc => .lam bd d acc) b)
        (bs.foldr (fun (bd, d) acc => .lam bd d acc) b')
  | [], _, _, h => h
  | (bd, d) :: bs, _, _, h => .lam bd (ModeEq.refl d) (foldrLam_modeEq bs h)

theorem lams_foldr : ∀ t : Term, t.lams.1.foldr (fun (bd, d) acc => .lam bd d acc) t.lams.2 = t
  | .lam b d t => by simp only [lams, List.foldr_cons]; rw [lams_foldr t]
  | .var _ | .sort _ | .const .. | .app .. | .pi .. | .letE .. | .proj .. | .natLit _
  | .strLit _ => rfl

theorem spine_go_mkApps : ∀ (t : Term) (acc : List Arg),
    mkApps (spine.go t acc).1 (spine.go t acc).2 = mkApps t acc
  | .app f a m r, acc => by
    simp only [spine.go]
    rw [spine_go_mkApps f _]
    rfl
  | .var _, _ | .sort _, _ | .const .., _ | .lam .., _ | .pi .., _ | .letE .., _ | .proj .., _
  | .natLit _, _ | .strLit _, _ => rfl

theorem spine_mkApps (t : Term) : mkApps t.spine.1 t.spine.2 = t :=
  spine_go_mkApps t []

end Term

/-! ## Declarations and programs up to modes -/

/-- Two recursor rule lists that differ at most in the modes of their
right-hand sides. -/
def RulesModeEq (rs rs' : List Rule) : Prop :=
  rs.length = rs'.length ∧
    ∀ (j : Nat) (r r' : Rule), rs[j]? = some r → rs'[j]? = some r' →
      r.ctor = r'.ctor ∧ r.fields = r'.fields ∧ Term.ModeEq r.rhs r'.rhs

/-- Two declarations that differ at most in the modes of their runtime terms
(a definition's value, a recursor's rule right-hand sides). -/
inductive Decl.ModeEq : Decl → Decl → Prop
  | refl (d : Decl) : Decl.ModeEq d d
  | defn (kind : DefKind) (safety : DefinitionSafety) (lvls : Nat) (type : Term) {v v' : Term} :
      Term.ModeEq v v' → Decl.ModeEq (.defn kind safety lvls type v) (.defn kind safety lvls type v')
  | recr (safe k : Bool) (lvls np nmot nmin ni : Nat) (ind : CId) (type : Term)
      {rules rules' : List Rule} : RulesModeEq rules rules' →
      Decl.ModeEq (.recr safe k lvls np nmot nmin ni ind rules type)
        (.recr safe k lvls np nmot nmin ni ind rules' type)

/-- Two optional constant entries with the same identity and address whose
declarations differ at most in modes. -/
def EntryModeEq : Option ConstEntry → Option ConstEntry → Prop
  | some e, some e' => e.ref = e'.ref ∧ e.addr = e'.addr ∧ Decl.ModeEq e.decl e'.decl
  | none, none => True
  | _, _ => False

/-- Two optional table resolutions that are equal, or are `eqn` entries of
the same theorem whose bodies differ at most in modes. -/
inductive ResolveModeEq : Option Resolve → Option Resolve → Prop
  | refl (r : Option Resolve) : ResolveModeEq r r
  | eqn (thm : CId) {b b' : Term} :
      Term.ModeEq b b' → ResolveModeEq (some (.eqn thm b)) (some (.eqn thm b'))

/-- `p` and `q` are the same program except, possibly, for the modes of
application nodes inside definition values, recursor rule right-hand sides
and `eqn` bodies. -/
structure Program.ModeEq (p q : Program) : Prop where
  size : p.size = q.size
  roots : p.roots = q.roots
  known : p.known = q.known
  recKind : p.table.recKind = q.table.recKind
  lazy : p.table.lazy = q.table.lazy
  inline : p.table.inline = q.table.inline
  opaqueByValue : p.table.opaqueByValue = q.table.opaqueByValue
  resolve : ∀ c, ResolveModeEq (p.table.resolveOf c) (q.table.resolveOf c)
  entry : ∀ c, EntryModeEq (p.entry? c) (q.entry? c)

theorem RulesModeEq.refl (rs : List Rule) : RulesModeEq rs rs :=
  ⟨rfl, fun _ r r' h h' => by
    rw [h] at h'
    cases h'
    exact ⟨rfl, rfl, Term.ModeEq.refl _⟩⟩

theorem RulesModeEq.trans {rs rs' rs'' : List Rule} (h₁ : RulesModeEq rs rs')
    (h₂ : RulesModeEq rs' rs'') : RulesModeEq rs rs'' := by
  refine ⟨h₁.1.trans h₂.1, fun j r r'' hr hr'' => ?_⟩
  have hlen := h₁.1
  have hj : j < rs'.length := by
    have := (List.getElem?_eq_some_iff.1 hr).1
    omega
  obtain ⟨c₁, f₁, m₁⟩ := h₁.2 j r rs'[j] hr (List.getElem?_eq_getElem hj)
  obtain ⟨c₂, f₂, m₂⟩ := h₂.2 j rs'[j] r'' (List.getElem?_eq_getElem hj) hr''
  exact ⟨c₁.trans c₂, f₁.trans f₂, m₁.trans m₂⟩

theorem Decl.ModeEq.trans {d d' d'' : Decl} (h₁ : Decl.ModeEq d d') (h₂ : Decl.ModeEq d' d'') :
    Decl.ModeEq d d'' := by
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

theorem EntryModeEq.refl : ∀ e : Option ConstEntry, EntryModeEq e e
  | some _ => ⟨rfl, rfl, .refl _⟩
  | none => trivial

theorem EntryModeEq.trans : ∀ {e e' e'' : Option ConstEntry},
    EntryModeEq e e' → EntryModeEq e' e'' → EntryModeEq e e''
  | some _, some _, some _, ⟨r₁, a₁, d₁⟩, ⟨r₂, a₂, d₂⟩ => ⟨r₁.trans r₂, a₁.trans a₂, d₁.trans d₂⟩
  | none, none, none, _, _ => trivial
  | some _, none, _, h, _ => h.elim
  | none, some _, _, h, _ => h.elim
  | some _, some _, none, _, h => h.elim
  | none, none, some _, _, h => h.elim

theorem ResolveModeEq.trans {r r' r'' : Option Resolve} (h₁ : ResolveModeEq r r')
    (h₂ : ResolveModeEq r' r'') : ResolveModeEq r r'' := by
  cases h₁ with
  | refl => exact h₂
  | eqn thm hb =>
    cases h₂ with
    | refl => exact .eqn thm hb
    | eqn _ hb' => exact .eqn thm (hb.trans hb')

theorem Program.ModeEq.refl (p : Program) : Program.ModeEq p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .refl _, fun _ => EntryModeEq.refl _⟩

theorem Program.ModeEq.trans {p q r : Program} (h₁ : Program.ModeEq p q)
    (h₂ : Program.ModeEq q r) : Program.ModeEq p r :=
  ⟨h₁.size.trans h₂.size, h₁.roots.trans h₂.roots, h₁.known.trans h₂.known,
    h₁.recKind.trans h₂.recKind, h₁.lazy.trans h₂.lazy,
    h₁.inline.trans h₂.inline, h₁.opaqueByValue.trans h₂.opaqueByValue,
    fun c => (h₁.resolve c).trans (h₂.resolve c), fun c => (h₁.entry c).trans (h₂.entry c)⟩

/-- Every runtime term of `p` has a counterpart in `q` that differs at most in
modes. -/
theorem Program.ModeEq.termOf {p q : Program} (h : Program.ModeEq p q) {key : TermKey} {t : Term}
    (ht : p.termOf key = some t) : ∃ t', q.termOf key = some t' ∧ Term.ModeEq t t' := by
  cases key with
  | value c =>
    have he := h.entry c
    simp only [Program.termOf, Program.decl?] at ht ⊢
    cases hp : p.entry? c with
    | none => rw [hp] at ht; cases ht
    | some e =>
      rw [hp] at he ht
      cases hq : q.entry? c with
      | none => rw [hq] at he; exact he.elim
      | some e' =>
        rw [hq] at he
        obtain ⟨_, _, hd⟩ := he
        simp only [Option.map_some] at ht ⊢
        generalize e.decl = d at hd ht
        generalize e'.decl = d' at hd ⊢
        cases hd with
        | refl => exact ⟨t, ht, Term.ModeEq.refl t⟩
        | defn kind safety lvls type hv =>
          rename_i v v'
          simp only [Option.some.injEq] at ht
          subst ht
          exact ⟨v', rfl, hv⟩
        | recr => simp at ht
  | eqn c =>
    have hr := h.resolve c
    simp only [Program.termOf] at ht ⊢
    generalize p.table.resolveOf c = rp at hr ht
    generalize q.table.resolveOf c = rq at hr ⊢
    cases hr with
    | refl r => exact ⟨t, ht, Term.ModeEq.refl t⟩
    | eqn thm hb =>
      rename_i b b'
      simp only [Option.some.injEq] at ht
      subst ht
      exact ⟨b', rfl, hb⟩
  | rule r j =>
    have he := h.entry r
    simp only [Program.termOf, Program.decl?] at ht ⊢
    cases hp : p.entry? r with
    | none => rw [hp] at ht; cases ht
    | some e =>
      rw [hp] at he ht
      cases hq : q.entry? r with
      | none => rw [hq] at he; exact he.elim
      | some e' =>
        rw [hq] at he
        obtain ⟨_, _, hd⟩ := he
        simp only [Option.map_some] at ht ⊢
        generalize e.decl = d at hd ht
        generalize e'.decl = d' at hd ⊢
        cases hd with
        | refl => exact ⟨t, ht, Term.ModeEq.refl t⟩
        | defn => simp at ht
        | recr safe k lvls np nmot nmin ni ind type hrs =>
          rename_i rules rules'
          simp only at ht ⊢
          cases hj : rules[j]? with
          | none => rw [hj] at ht; cases ht
          | some rule =>
            rw [hj, Option.map_some, Option.some.injEq] at ht
            subst ht
            have hlt : j < rules'.length := by
              have := (List.getElem?_eq_some_iff.1 hj).1
              have := hrs.1
              omega
            obtain ⟨_, _, hm⟩ := hrs.2 j rule rules'[j] hj (List.getElem?_eq_getElem hlt)
            exact ⟨rules'[j].rhs, by rw [List.getElem?_eq_getElem hlt]; rfl, hm⟩

theorem rulesSet_modeEq {rules : List Rule} {j : Nat} {rule : Rule} (hj : rules[j]? = some rule)
    {t : Term} (hm : Term.ModeEq rule.rhs t) :
    RulesModeEq rules (rules.set j { rule with rhs := t }) := by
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
    exact ⟨rfl, rfl, Term.ModeEq.refl _⟩

namespace Lazify

mutual

theorem term_modeEq (p : Program) : ∀ t : Term, Term.ModeEq t (term p t)
  | .app f a m r => by
    unfold term
    dsimp only
    refine .app _ _ r (spine_modeEq p _ f _) ?_
    split
    · exact Term.ModeEq.refl a
    · exact term_modeEq p a
  | .lam b d t => by
    unfold term
    exact .lam b (Term.ModeEq.refl d) (term_modeEq p t)
  | .letE nonDep m r ty v b => by
    unfold term
    refine .letE nonDep m r (Term.ModeEq.refl ty) ?_ (term_modeEq p b)
    split
    · exact Term.ModeEq.refl v
    · exact term_modeEq p v
  | .proj s i e => by
    unfold term
    exact .proj s i (term_modeEq p e)
  | .var i => Term.ModeEq.refl (.var i)
  | .sort u => Term.ModeEq.refl (.sort u)
  | .const c us => Term.ModeEq.refl (.const c us)
  | .pi b d t => Term.ModeEq.refl (.pi b d t)
  | .natLit n => Term.ModeEq.refl (.natLit n)
  | .strLit s => Term.ModeEq.refl (.strLit s)
termination_by structural t => t

theorem spine_modeEq (p : Program) (ranges : List (Nat × Nat)) :
    ∀ (t : Term) (i : Nat), Term.ModeEq t (spine p ranges i t)
  | .app f a m r, i => by
    unfold spine
    refine .app _ _ r (spine_modeEq p ranges f (i - 1)) ?_
    split
    · exact Term.ModeEq.refl a
    · exact term_modeEq p a
  | .lam b d t, _ => by
    unfold spine
    exact .lam b (Term.ModeEq.refl d) (term_modeEq p t)
  | .letE nonDep m r ty v b, _ => by
    unfold spine
    refine .letE nonDep m r (Term.ModeEq.refl ty) ?_ (term_modeEq p b)
    split
    · exact Term.ModeEq.refl v
    · exact term_modeEq p v
  | .proj s j e, _ => by
    unfold spine
    exact .proj s j (term_modeEq p e)
  | .var j, _ => Term.ModeEq.refl (.var j)
  | .sort u, _ => Term.ModeEq.refl (.sort u)
  | .const c us, _ => Term.ModeEq.refl (.const c us)
  | .pi b d t, _ => Term.ModeEq.refl (.pi b d t)
  | .natLit n, _ => Term.ModeEq.refl (.natLit n)
  | .strLit s, _ => Term.ModeEq.refl (.strLit s)
termination_by structural t => t

end

theorem map_mapIdx_proj {args : List Term.Arg} {g : Nat → Term.Arg → Term.Arg}
    (hg₁ : ∀ i x, (g i x).1 = x.1) (hg₂ : ∀ i x, (g i x).2.2 = x.2.2) :
    (args.mapIdx g).map (fun x => (x.1, x.2.2)) = args.map (fun x => (x.1, x.2.2)) := by
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    simp [List.getElem_mapIdx, hg₁, hg₂]

/-- `ihs` keeps a rule's constructor and field count and changes only modes
in its right-hand side. -/
theorem ihs_modeEq (np nmot nmin : Nat) (rule : Rule) :
    (ihs np nmot nmin rule).ctor = rule.ctor ∧ (ihs np nmot nmin rule).fields = rule.fields ∧
      Term.ModeEq rule.rhs (ihs np nmot nmin rule).rhs := by
  unfold ihs
  have hl := Term.lams_foldr rule.rhs
  generalize rule.rhs.lams = pr at hl ⊢
  obtain ⟨binders, body⟩ := pr
  dsimp only at hl ⊢
  split
  · exact ⟨rfl, rfl, Term.ModeEq.refl _⟩
  · have hs := Term.spine_mkApps body
    generalize body.spine = q at hs ⊢
    obtain ⟨head, args⟩ := q
    dsimp only at hs ⊢
    refine ⟨rfl, rfl, ?_⟩
    rw [← hl, ← hs]
    apply Term.foldrLam_modeEq
    apply Term.mkApps_modeEq _ _ (Term.ModeEq.refl head)
    exact (map_mapIdx_proj (fun _ ⟨_, _, _⟩ => rfl) (fun _ ⟨_, _, _⟩ => rfl)).symm

/-- Replacing a runtime term by one that differs at most in modes. -/
theorem setTerm_modeEq (p : Program) (key : TermKey) (t : Term)
    (h : ∀ t₀, p.termOf key = some t₀ → Term.ModeEq t₀ t) :
    Program.ModeEq p (p.setTerm key t) := by
  cases key with
  | value c =>
    simp only [Program.setTerm]
    split
    · next e he =>
      split
      · next kind safety lvls type v hd =>
        have hv : Term.ModeEq v t :=
          h v (by simp [Program.termOf, Program.decl?, he, hd])
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .refl _, fun c' => ?_⟩
        show EntryModeEq (p.consts.get? c') ((p.consts.insert c _).get? c')
        rw [NatMap.get?_insert]
        split
        · next hcc =>
          subst hcc
          have he' : p.consts.get? c' = some e := he
          rw [he']
          refine ⟨rfl, rfl, ?_⟩
          show Decl.ModeEq e.decl _
          rw [hd]
          exact .defn kind safety lvls type hv
        · exact EntryModeEq.refl _
      · exact .refl p
    · exact .refl p
  | eqn c =>
    simp only [Program.setTerm]
    split
    · next thm b hr =>
      have hb : Term.ModeEq b t := h b (by simp [Program.termOf, hr])
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c' => ?_, fun _ => EntryModeEq.refl _⟩
      show ResolveModeEq (p.table.resolve.get? c') ((p.table.resolve.insert c (.eqn thm t)).get? c')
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
          have hm : Term.ModeEq rule.rhs t :=
            h rule.rhs (by simp [Program.termOf, Program.decl?, he, hd, hj])
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .refl _, fun c' => ?_⟩
          show EntryModeEq (p.consts.get? c') ((p.consts.insert r _).get? c')
          rw [NatMap.get?_insert]
          split
          · next hcc =>
            subst hcc
            have he' : p.consts.get? c' = some e := he
            rw [he']
            refine ⟨rfl, rfl, ?_⟩
            show Decl.ModeEq e.decl _
            rw [hd]
            exact .recr safe k lvls np nmot nmin ni ind type (rulesSet_modeEq hj hm)
          · exact EntryModeEq.refl _
        · exact .refl p
      · exact .refl p
    · exact .refl p

/-- One `Lazify.step` changes only modes. -/
theorem step_modeEq (p : Program) (key : TermKey) : Program.ModeEq p (step p key) := by
  unfold step
  split
  · next r j =>
    split
    · next safe k lvls np nmot nmin ni ind rules type hd =>
      split
      · next rule hj =>
        apply setTerm_modeEq
        intro t₀ ht₀
        simp only [Program.termOf, hd, hj, Option.map_some, Option.some.injEq] at ht₀
        subst ht₀
        exact (ihs_modeEq np nmot nmin rule).2.2.trans (term_modeEq p _)
      · exact .refl p
    · exact .refl p
  · split
    · next t ht =>
      apply setTerm_modeEq
      intro t₀ ht₀
      rw [ht, Option.some.injEq] at ht₀
      subst ht₀
      exact term_modeEq p t
    · exact .refl p

/-- **`Lazify.run` changes only application modes.** For every program `p` and
key list, `Lazify.run p keys` is `p` up to the modes of application nodes in
definition values, recursor rule right-hand sides and `eqn` bodies
(`Program.ModeEq`). A syntactic fact: SrcEval preservation is not proved
(open item S6 in `IxCC/docs/certification-design.md`). -/
theorem run_modeEq (p : Program) : ∀ keys : List TermKey, Program.ModeEq p (run p keys)
  | [] => .refl p
  | key :: keys => (step_modeEq p key).trans (run_modeEq (step p key) keys)

/-- Per runtime term: every runtime term of `p` has a counterpart in
`Lazify.run p keys` that differs from it at most in application modes. -/
theorem run_termOf (p : Program) (keys : List TermKey) {key : TermKey} {t : Term}
    (ht : p.termOf key = some t) :
    ∃ t', (run p keys).termOf key = some t' ∧ Term.ModeEq t t' :=
  (run_modeEq p keys).termOf ht

end Lazify

/-! ## Monotone lazification (`ModeLazifies`) and forward SrcEval preservation -/

/-- `Mode.Lazifies m m'`: `m'` is at least as lazy as `m` (may turn `.strict` into `.byName`,
never turns `.byName` into `.strict`). -/
def Mode.Lazifies (m m' : Mode) : Prop :=
  m = .byName → m' = .byName

theorem Mode.Lazifies.refl (m : Mode) : Mode.Lazifies m m := id

theorem Mode.Lazifies.trans {m₁ m₂ m₃ : Mode} (h₁ : Mode.Lazifies m₁ m₂)
    (h₂ : Mode.Lazifies m₂ m₃) : Mode.Lazifies m₁ m₃ :=
  fun h => h₂ (h₁ h)

theorem Mode.Lazifies.toByName (m : Mode) : Mode.Lazifies m .byName :=
  fun _ => rfl

namespace Term

/-- `ModeLazifies t u`: `t` and `u` are identical except that `u` may change `.strict`
application modes to `.byName` (monotone strengthening of `ModeEq`). -/
inductive ModeLazifies : Term → Term → Prop
  | var (i : Nat) : ModeLazifies (.var i) (.var i)
  | sort (u : Univ) : ModeLazifies (.sort u) (.sort u)
  | const (c : CId) (us : List Univ) : ModeLazifies (.const c us) (.const c us)
  | app {f g a b : Term} {m m' : Mode} (r : Rel) :
      Mode.Lazifies m m' → ModeLazifies f g → ModeLazifies a b →
      ModeLazifies (.app f a m r) (.app g b m' r)
  | lam (bd : Binder) {d d' t t' : Term} :
      ModeLazifies d d' → ModeLazifies t t' → ModeLazifies (.lam bd d t) (.lam bd d' t')
  | pi (bd : Binder) {d d' t t' : Term} :
      ModeLazifies d d' → ModeLazifies t t' → ModeLazifies (.pi bd d t) (.pi bd d' t')
  | letE (nonDep : Bool) (m : V3.LetMode) (r : Rel) {ty ty' v v' b b' : Term} :
      ModeLazifies ty ty' → ModeLazifies v v' → ModeLazifies b b' →
      ModeLazifies (.letE nonDep m r ty v b) (.letE nonDep m r ty' v' b')
  | proj (s : CId) (i : Nat) {e e' : Term} :
      ModeLazifies e e' → ModeLazifies (.proj s i e) (.proj s i e')
  | natLit (n : Nat) : ModeLazifies (.natLit n) (.natLit n)
  | strLit (s : String) : ModeLazifies (.strLit s) (.strLit s)

theorem ModeLazifies.refl : ∀ t : Term, ModeLazifies t t
  | .var i => .var i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a m r => .app r (Mode.Lazifies.refl m) (ModeLazifies.refl f) (ModeLazifies.refl a)
  | .lam b d t => .lam b (ModeLazifies.refl d) (ModeLazifies.refl t)
  | .pi b d t => .pi b (ModeLazifies.refl d) (ModeLazifies.refl t)
  | .letE nonDep m r t v b =>
      .letE nonDep m r (ModeLazifies.refl t) (ModeLazifies.refl v) (ModeLazifies.refl b)
  | .proj s i e => .proj s i (ModeLazifies.refl e)
  | .natLit n => .natLit n
  | .strLit s => .strLit s

theorem ModeLazifies.trans {t u v : Term} (h₁ : ModeLazifies t u) (h₂ : ModeLazifies u v) :
    ModeLazifies t v := by
  induction h₁ generalizing v with
  | var => exact h₂
  | sort => exact h₂
  | const => exact h₂
  | app r hm _ _ ihf iha =>
    cases h₂ with
    | app _ hm' hf ha => exact .app r (hm.trans hm') (ihf hf) (iha ha)
  | lam bd _ _ ihd iht =>
    cases h₂ with
    | lam _ hd ht => exact .lam bd (ihd hd) (iht ht)
  | pi bd _ _ ihd iht =>
    cases h₂ with
    | pi _ hd ht => exact .pi bd (ihd hd) (iht ht)
  | letE nonDep m r _ _ _ ihty ihv ihb =>
    cases h₂ with
    | letE _ _ _ hty hv hb => exact .letE nonDep m r (ihty hty) (ihv hv) (ihb hb)
  | proj s i _ ihe =>
    cases h₂ with
    | proj _ _ he => exact .proj s i (ihe he)
  | natLit => exact h₂
  | strLit => exact h₂

theorem ModeLazifies.toModeEq {t u : Term} (h : ModeLazifies t u) : ModeEq t u := by
  induction h with
  | var i => exact .var i
  | sort u => exact .sort u
  | const c us => exact .const c us
  | app r _ _ _ ihf iha => exact .app _ _ r ihf iha
  | lam bd _ _ ihd iht => exact .lam bd ihd iht
  | pi bd _ _ ihd iht => exact .pi bd ihd iht
  | letE nonDep m r _ _ _ ihty ihv ihb => exact .letE nonDep m r ihty ihv ihb
  | proj s i _ ihe => exact .proj s i ihe
  | natLit n => exact .natLit n
  | strLit s => exact .strLit s

/-- Pairwise monotone lazification on argument lists (same terms and relevance tags,
monotone modes). -/
inductive ArgsModeLazifies : List Arg → List Arg → Prop
  | nil : ArgsModeLazifies [] []
  | cons {a : Term} {m m' : Mode} {r : Rel} {as as' : List Arg} :
      Mode.Lazifies m m' → ArgsModeLazifies as as' →
      ArgsModeLazifies ((a, m, r) :: as) ((a, m', r) :: as')

theorem mkApps_modeLazifies {args args' : List Arg} :
    ∀ {h h' : Term}, ModeLazifies h h' →
      ArgsModeLazifies args args' →
      ModeLazifies (mkApps h args) (mkApps h' args') := by
  intro h h' hh hargs
  induction hargs generalizing h h' with
  | nil => exact hh
  | cons hm _ ih => exact ih (.app _ hm hh (ModeLazifies.refl _))

theorem foldrLam_modeLazifies :
    ∀ (bs : List (Binder × Term)) {b b' : Term}, ModeLazifies b b' →
      ModeLazifies (bs.foldr (fun (bd, d) acc => .lam bd d acc) b)
        (bs.foldr (fun (bd, d) acc => .lam bd d acc) b')
  | [], _, _, h => h
  | (bd, d) :: bs, _, _, h => .lam bd (ModeLazifies.refl d) (foldrLam_modeLazifies bs h)

theorem peelLams_modeLazifies :
    ∀ (n : Nat) {t t' body : Term}, ModeLazifies t t' → peelLams n t = some body →
      ∃ body', peelLams n t' = some body' ∧ ModeLazifies body body'
  | 0, _, t', body, ht, h => by
    simp only [peelLams, Option.some.injEq] at h ⊢
    subst h
    exact ⟨t', rfl, ht⟩
  | n + 1, t, t', body, ht, h => by
    cases ht with
    | lam bd _ hbody =>
      simp only [peelLams] at h ⊢
      exact peelLams_modeLazifies n hbody h
    | var | sort | const | app | pi | letE | proj | natLit | strLit =>
      simp [peelLams] at h

end Term

/-- Two recursor rule lists where each RHS is monotonely lazified. -/
def RulesModeLazifies (rs rs' : List Rule) : Prop :=
  rs.length = rs'.length ∧
    ∀ (j : Nat) (r r' : Rule), rs[j]? = some r → rs'[j]? = some r' →
      r.ctor = r'.ctor ∧ r.fields = r'.fields ∧ Term.ModeLazifies r.rhs r'.rhs

/-- Two declarations where runtime terms are monotonely lazified. -/
inductive Decl.ModeLazifies : Decl → Decl → Prop
  | refl (d : Decl) : Decl.ModeLazifies d d
  | defn (kind : DefKind) (safety : DefinitionSafety) (lvls : Nat) (type : Term) {v v' : Term} :
      Term.ModeLazifies v v' →
      Decl.ModeLazifies (.defn kind safety lvls type v) (.defn kind safety lvls type v')
  | recr (safe k : Bool) (lvls np nmot nmin ni : Nat) (ind : CId) (type : Term)
      {rules rules' : List Rule} : RulesModeLazifies rules rules' →
      Decl.ModeLazifies (.recr safe k lvls np nmot nmin ni ind rules type)
        (.recr safe k lvls np nmot nmin ni ind rules' type)

/-- Two optional constant entries differing at most by monotone lazification. -/
def EntryModeLazifies : Option ConstEntry → Option ConstEntry → Prop
  | some e, some e' => e.ref = e'.ref ∧ e.addr = e'.addr ∧ Decl.ModeLazifies e.decl e'.decl
  | none, none => True
  | _, _ => False

/-- Two optional table resolutions differing at most by monotone lazification on `eqn` bodies. -/
inductive ResolveModeLazifies : Option Resolve → Option Resolve → Prop
  | refl (r : Option Resolve) : ResolveModeLazifies r r
  | eqn (thm : CId) {b b' : Term} :
      Term.ModeLazifies b b' → ResolveModeLazifies (some (.eqn thm b)) (some (.eqn thm b'))

/-- `Program.ModeLazifies p q`: `q` is obtained from `p` by changing at most `.strict` application
modes to `.byName` inside definition values, recursor rule right-hand sides, and `eqn` bodies. -/
structure Program.ModeLazifies (p q : Program) : Prop where
  size : p.size = q.size
  roots : p.roots = q.roots
  known : p.known = q.known
  recKind : p.table.recKind = q.table.recKind
  lazy : p.table.lazy = q.table.lazy
  inline : p.table.inline = q.table.inline
  opaqueByValue : p.table.opaqueByValue = q.table.opaqueByValue
  resolve : ∀ c, ResolveModeLazifies (p.table.resolveOf c) (q.table.resolveOf c)
  entry : ∀ c, EntryModeLazifies (p.entry? c) (q.entry? c)

theorem RulesModeLazifies.refl (rs : List Rule) : RulesModeLazifies rs rs :=
  ⟨rfl, fun _ r r' h h' => by
    rw [h] at h'; cases h'; exact ⟨rfl, rfl, Term.ModeLazifies.refl _⟩⟩

theorem RulesModeLazifies.trans {rs rs' rs'' : List Rule} (h₁ : RulesModeLazifies rs rs')
    (h₂ : RulesModeLazifies rs' rs'') : RulesModeLazifies rs rs'' := by
  refine ⟨h₁.1.trans h₂.1, fun j r r'' hr hr'' => ?_⟩
  have hlen := h₁.1
  have hj : j < rs'.length := by
    have := (List.getElem?_eq_some_iff.1 hr).1
    omega
  obtain ⟨c₁, f₁, m₁⟩ := h₁.2 j r rs'[j] hr (List.getElem?_eq_getElem hj)
  obtain ⟨c₂, f₂, m₂⟩ := h₂.2 j rs'[j] r'' (List.getElem?_eq_getElem hj) hr''
  exact ⟨c₁.trans c₂, f₁.trans f₂, m₁.trans m₂⟩

theorem Decl.ModeLazifies.trans {d d' d'' : Decl} (h₁ : Decl.ModeLazifies d d')
    (h₂ : Decl.ModeLazifies d' d'') : Decl.ModeLazifies d d'' := by
  cases h₁ with
  | refl => exact h₂
  | defn kind safety lvls type hv =>
    cases h₂ with
    | refl => exact .defn kind safety lvls type hv
    | defn _ _ _ _ hv' => exact .defn kind safety lvls type (hv.trans hv')
  | recr safe k lvls np nmot nmin ni ind type hr =>
    cases h₂ with
    | refl => exact .recr safe k lvls np nmot nmin ni ind type hr
    | recr _ _ _ _ _ _ _ _ _ hr' =>
        exact .recr safe k lvls np nmot nmin ni ind type (hr.trans hr')

theorem EntryModeLazifies.refl : ∀ e : Option ConstEntry, EntryModeLazifies e e
  | some _ => ⟨rfl, rfl, .refl _⟩
  | none => trivial

theorem EntryModeLazifies.trans : ∀ {e e' e'' : Option ConstEntry},
    EntryModeLazifies e e' → EntryModeLazifies e' e'' → EntryModeLazifies e e''
  | some _, some _, some _, ⟨r₁, a₁, d₁⟩, ⟨r₂, a₂, d₂⟩ => ⟨r₁.trans r₂, a₁.trans a₂, d₁.trans d₂⟩
  | none, none, none, _, _ => trivial
  | some _, none, _, h, _ => h.elim
  | none, some _, _, h, _ => h.elim
  | some _, some _, none, _, h => h.elim
  | none, none, some _, _, h => h.elim

theorem ResolveModeLazifies.trans {r r' r'' : Option Resolve} (h₁ : ResolveModeLazifies r r')
    (h₂ : ResolveModeLazifies r' r'') : ResolveModeLazifies r r'' := by
  cases h₁ with
  | refl => exact h₂
  | eqn thm hb =>
    cases h₂ with
    | refl => exact .eqn thm hb
    | eqn _ hb' => exact .eqn thm (hb.trans hb')

theorem Program.ModeLazifies.refl (p : Program) : Program.ModeLazifies p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .refl _, fun _ => EntryModeLazifies.refl _⟩

theorem Program.ModeLazifies.trans {p q r : Program} (h₁ : Program.ModeLazifies p q)
    (h₂ : Program.ModeLazifies q r) : Program.ModeLazifies p r :=
  ⟨h₁.size.trans h₂.size, h₁.roots.trans h₂.roots, h₁.known.trans h₂.known,
    h₁.recKind.trans h₂.recKind, h₁.lazy.trans h₂.lazy,
    h₁.inline.trans h₂.inline, h₁.opaqueByValue.trans h₂.opaqueByValue,
    fun c => (h₁.resolve c).trans (h₂.resolve c), fun c => (h₁.entry c).trans (h₂.entry c)⟩

theorem Program.ModeLazifies.toModeEq {p q : Program} (h : Program.ModeLazifies p q) :
    Program.ModeEq p q where
  size := h.size
  roots := h.roots
  known := h.known
  recKind := h.recKind
  lazy := h.lazy
  inline := h.inline
  opaqueByValue := h.opaqueByValue
  resolve c := by
    have hr := h.resolve c
    generalize p.table.resolveOf c = rp at hr ⊢
    generalize q.table.resolveOf c = rq at hr ⊢
    cases hr with
    | refl => exact .refl rp
    | eqn thm hb => exact .eqn thm hb.toModeEq
  entry c := by
    have he := h.entry c
    cases hp : p.entry? c with
    | none =>
      cases hq : q.entry? c with
      | none => trivial
      | some _ => simp only [hp, hq, EntryModeLazifies] at he
    | some e =>
      cases hq : q.entry? c with
      | none => simp only [hp, hq, EntryModeLazifies] at he
      | some e' =>
        simp only [hp, hq, EntryModeLazifies, EntryModeEq] at he ⊢
        obtain ⟨hr, ha, hd⟩ := he
        refine ⟨hr, ha, ?_⟩
        generalize e.decl = d at hd ⊢
        generalize e'.decl = d' at hd ⊢
        cases hd with
        | refl => exact .refl d
        | defn k s l ty hv => exact .defn k s l ty hv.toModeEq
        | recr sf kk l np nm nmi ni ind ty hrs =>
          exact .recr sf kk l np nm nmi ni ind ty
            ⟨hrs.1, fun j r r' hr1 hr2 =>
              let ⟨hc, hf, hm⟩ := hrs.2 j r r' hr1 hr2
              ⟨hc, hf, hm.toModeEq⟩⟩

theorem Program.ModeLazifies.decl? {p q : Program} (h : Program.ModeLazifies p q) (c : CId) :
    match p.decl? c, q.decl? c with
    | some d, some d' => Decl.ModeLazifies d d'
    | none, none => True
    | _, _ => False := by
  have he := h.entry c
  simp only [Program.decl?]
  cases hp : p.entry? c with
  | none =>
    cases hq : q.entry? c with
    | none => simp
    | some _ => simp only [hp, hq, EntryModeLazifies] at he
  | some e =>
    cases hq : q.entry? c with
    | none => simp only [hp, hq, EntryModeLazifies] at he
    | some e' =>
      simp only [hp, hq, EntryModeLazifies] at he
      exact he.2.2

theorem Program.ModeLazifies.headArity {p q : Program} (h : Program.ModeLazifies p q) (hd : Head) :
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
      | some d' =>
        simp only [hp, hq] at hd
        cases hd <;> rfl
  | quotMk _ => rfl
  | quotLift _ => rfl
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
      | some d' =>
        simp only [hp, hq] at hd
        cases hd <;> rfl
  | cases c =>
    have hr := h.resolve c
    simp only [Program.headArity]
    generalize p.table.resolveOf c = rp at hr ⊢
    generalize q.table.resolveOf c = rq at hr ⊢
    cases hr with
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
            | some d' =>
              simp only [hpr, hqr] at hd ⊢
              cases hd <;> rfl
        | _ => rfl
    | eqn _ _ => rfl
  | prim _ => rfl
  | word _ _ => rfl
  | array _ => rfl
  | limb _ => rfl

theorem Program.ModeLazifies.isQuotCtor {p q : Program} (h : Program.ModeLazifies p q) (c : CId) :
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
    | some d' =>
      simp only [hp, hq] at hd
      cases hd <;> rfl

theorem Program.ModeLazifies.recKindOf {p q : Program} (h : Program.ModeLazifies p q) (r : CId) :
    p.table.recKindOf r = q.table.recKindOf r := by
  simp only [Table.recKindOf, h.recKind]

theorem Program.ModeLazifies.isOpaqueByValue {p q : Program} (h : Program.ModeLazifies p q)
    (c : CId) : p.table.isOpaqueByValue c = q.table.isOpaqueByValue c := by
  simp only [Table.isOpaqueByValue, h.opaqueByValue]

theorem rulesSet_modeLazifies {rules : List Rule} {j : Nat} {rule : Rule}
    (hj : rules[j]? = some rule) {t : Term} (hm : Term.ModeLazifies rule.rhs t) :
    RulesModeLazifies rules (rules.set j { rule with rhs := t }) := by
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
    exact ⟨rfl, rfl, Term.ModeLazifies.refl _⟩

namespace Lazify

theorem newMode_lazifies (ranges : List (Nat × Nat)) (i : Nat) (m : Mode) (r : Rel) :
    Mode.Lazifies m (newMode ranges i m r) := by
  unfold newMode
  split
  · exact Mode.Lazifies.toByName m
  · exact Mode.Lazifies.refl m

mutual

theorem term_modeLazifies (p : Program) : ∀ t : Term, Term.ModeLazifies t (term p t)
  | .app f a m r => by
    unfold term
    dsimp only
    refine .app r (newMode_lazifies _ _ m r) (spine_modeLazifies p _ f _) ?_
    split
    · exact Term.ModeLazifies.refl a
    · exact term_modeLazifies p a
  | .lam b d t => by
    unfold term
    exact .lam b (Term.ModeLazifies.refl d) (term_modeLazifies p t)
  | .letE nonDep m r ty v b => by
    unfold term
    refine .letE nonDep m r (Term.ModeLazifies.refl ty) ?_ (term_modeLazifies p b)
    split
    · exact Term.ModeLazifies.refl v
    · exact term_modeLazifies p v
  | .proj s i e => by
    unfold term
    exact .proj s i (term_modeLazifies p e)
  | .var i => Term.ModeLazifies.refl (.var i)
  | .sort u => Term.ModeLazifies.refl (.sort u)
  | .const c us => Term.ModeLazifies.refl (.const c us)
  | .pi b d t => Term.ModeLazifies.refl (.pi b d t)
  | .natLit n => Term.ModeLazifies.refl (.natLit n)
  | .strLit s => Term.ModeLazifies.refl (.strLit s)
termination_by structural t => t

theorem spine_modeLazifies (p : Program) (ranges : List (Nat × Nat)) :
    ∀ (t : Term) (i : Nat), Term.ModeLazifies t (spine p ranges i t)
  | .app f a m r, i => by
    unfold spine
    refine .app r (newMode_lazifies ranges i m r) (spine_modeLazifies p ranges f (i - 1)) ?_
    split
    · exact Term.ModeLazifies.refl a
    · exact term_modeLazifies p a
  | .lam b d t, _ => by
    unfold spine
    exact .lam b (Term.ModeLazifies.refl d) (term_modeLazifies p t)
  | .letE nonDep m r ty v b, _ => by
    unfold spine
    refine .letE nonDep m r (Term.ModeLazifies.refl ty) ?_ (term_modeLazifies p b)
    split
    · exact Term.ModeLazifies.refl v
    · exact term_modeLazifies p v
  | .proj s j e, _ => by
    unfold spine
    exact .proj s j (term_modeLazifies p e)
  | .var j, _ => Term.ModeLazifies.refl (.var j)
  | .sort u, _ => Term.ModeLazifies.refl (.sort u)
  | .const c us, _ => Term.ModeLazifies.refl (.const c us)
  | .pi b d t, _ => Term.ModeLazifies.refl (.pi b d t)
  | .natLit n, _ => Term.ModeLazifies.refl (.natLit n)
  | .strLit s, _ => Term.ModeLazifies.refl (.strLit s)
termination_by structural t => t

end

private theorem argsModeLazifies_mapIdx (args : List Term.Arg)
    (g : Nat → Term.Arg → Term.Arg)
    (hg : ∀ i a m r, ∃ m', g i (a, m, r) = (a, m', r) ∧ Mode.Lazifies m m') :
    Term.ArgsModeLazifies args (args.mapIdx g) := by
  induction args generalizing g with
  | nil => exact .nil
  | cons x as ih =>
    obtain ⟨a, m, r⟩ := x
    simp only [List.mapIdx_cons]
    obtain ⟨m', heq, hm⟩ := hg 0 a m r
    rw [heq]
    exact .cons hm (ih (fun i x => g (i + 1) x) (fun i a m r => hg (i + 1) a m r))

theorem ihs_modeLazifies (np nmot nmin : Nat) (rule : Rule) :
    (ihs np nmot nmin rule).ctor = rule.ctor ∧ (ihs np nmot nmin rule).fields = rule.fields ∧
      Term.ModeLazifies rule.rhs (ihs np nmot nmin rule).rhs := by
  unfold ihs
  have hl := Term.lams_foldr rule.rhs
  generalize rule.rhs.lams = pr at hl ⊢
  obtain ⟨binders, body⟩ := pr
  dsimp only at hl ⊢
  split
  · exact ⟨rfl, rfl, Term.ModeLazifies.refl _⟩
  · have hs := Term.spine_mkApps body
    generalize body.spine = q at hs ⊢
    obtain ⟨head, args⟩ := q
    dsimp only at hs ⊢
    refine ⟨rfl, rfl, ?_⟩
    rw [← hl, ← hs]
    apply Term.foldrLam_modeLazifies
    apply Term.mkApps_modeLazifies (Term.ModeLazifies.refl head)
    apply argsModeLazifies_mapIdx
    intro i a m r
    refine ⟨_, rfl, ?_⟩
    split
    · exact Mode.Lazifies.toByName m
    · exact Mode.Lazifies.refl m

theorem setTerm_modeLazifies (p : Program) (key : TermKey) (t : Term)
    (h : ∀ t₀, p.termOf key = some t₀ → Term.ModeLazifies t₀ t) :
    Program.ModeLazifies p (p.setTerm key t) := by
  cases key with
  | value c =>
    simp only [Program.setTerm]
    split
    · next e he =>
      split
      · next kind safety lvls type v hd =>
        have hv : Term.ModeLazifies v t :=
          h v (by simp [Program.termOf, Program.decl?, he, hd])
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .refl _, fun c' => ?_⟩
        show EntryModeLazifies (p.consts.get? c') ((p.consts.insert c _).get? c')
        rw [NatMap.get?_insert]
        split
        · next hcc =>
          subst hcc
          have he' : p.consts.get? c' = some e := he
          rw [he']
          refine ⟨rfl, rfl, ?_⟩
          show Decl.ModeLazifies e.decl _
          rw [hd]
          exact .defn kind safety lvls type hv
        · exact EntryModeLazifies.refl _
      · exact .refl p
    · exact .refl p
  | eqn c =>
    simp only [Program.setTerm]
    split
    · next thm b hr =>
      have hb : Term.ModeLazifies b t := h b (by simp [Program.termOf, hr])
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c' => ?_,
        fun _ => EntryModeLazifies.refl _⟩
      show ResolveModeLazifies (p.table.resolve.get? c')
        ((p.table.resolve.insert c (.eqn thm t)).get? c')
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
          have hm : Term.ModeLazifies rule.rhs t :=
            h rule.rhs (by simp [Program.termOf, Program.decl?, he, hd, hj])
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => .refl _, fun c' => ?_⟩
          show EntryModeLazifies (p.consts.get? c') ((p.consts.insert r _).get? c')
          rw [NatMap.get?_insert]
          split
          · next hcc =>
            subst hcc
            have he' : p.consts.get? c' = some e := he
            rw [he']
            refine ⟨rfl, rfl, ?_⟩
            show Decl.ModeLazifies e.decl _
            rw [hd]
            exact .recr safe k lvls np nmot nmin ni ind type (rulesSet_modeLazifies hj hm)
          · exact EntryModeLazifies.refl _
        · exact .refl p
      · exact .refl p
    · exact .refl p

theorem step_modeLazifies (p : Program) (key : TermKey) : Program.ModeLazifies p (step p key) := by
  unfold step
  split
  · next r j =>
    split
    · next safe k lvls np nmot nmin ni ind rules type hd =>
      split
      · next rule hj =>
        apply setTerm_modeLazifies
        intro t₀ ht₀
        simp only [Program.termOf, hd, hj, Option.map_some, Option.some.injEq] at ht₀
        subst ht₀
        exact (ihs_modeLazifies np nmot nmin rule).2.2.trans (term_modeLazifies p _)
      · exact .refl p
    · exact .refl p
  · split
    · next t ht =>
      apply setTerm_modeLazifies
      intro t₀ ht₀
      rw [ht, Option.some.injEq] at ht₀
      subst ht₀
      exact term_modeLazifies p t
    · exact .refl p

/-- **`Lazify.run` only lazifies modes**: every `.strict` application may become `.byName`,
never vice versa. -/
theorem run_modeLazifies (p : Program) : ∀ keys : List TermKey, Program.ModeLazifies p (run p keys)
  | [] => .refl p
  | key :: keys => (step_modeLazifies p key).trans (run_modeLazifies (step p key) keys)

end Lazify

/-! ## Forward simulation relation on `SrcEval` values and slots (`ValModeEq`, `SlotModeEq`) -/

mutual

/-- Forward simulation relation between a value `v` of `p` and a value `v'` of a lazified
program `q`: literals and strings are identical, constructors and partial applications have the
same head/levels and related parameter/field slots, closures have `ModeLazifies` bodies in related
environments, and `irr` values match any `irr` value. -/
inductive ValModeEq (p q : Program) : Value → Value → Prop
  | lit (n : Nat) : ValModeEq p q (.lit n) (.lit n)
  | str (s : String) : ValModeEq p q (.str s) (.str s)
  | con (c : CId) (ls : Levels) {ps ps' : List Slot} {fs fs' : List Value} :
      SlotsModeEq p q ps ps' → ValsModeEq p q fs fs' →
      ValModeEq p q (.con c ls ps fs) (.con c ls ps' fs')
  | clo (b : Binder) {d d' body body' : Term} {ρ ρ' : Env} (ls : Levels) :
      Term.ModeLazifies d d' → Term.ModeLazifies body body' → SlotsModeEq p q ρ ρ' →
      ValModeEq p q (.clo b d body ρ ls) (.clo b d' body' ρ' ls)
  | pap (h : Head) (ls : Levels) {args args' : List Slot} :
      SlotsModeEq p q args args' →
      ValModeEq p q (.pap h ls args) (.pap h ls args')
  | irr (t t' : Option Term) (ρ ρ' : Env) (ls ls' : Levels) :
      ValModeEq p q (.irr t ρ ls) (.irr t' ρ' ls')

/-- Forward simulation relation on environment/argument slots: a strict `.val v` simulates either a
related `.val v'` or a by-name thunk `.name t' ρ' ls'` that evaluates in `q` to a related `v'`;
a `.name` thunk simulates a `ModeLazifies`-related `.name` thunk. -/
inductive SlotModeEq (p q : Program) : Slot → Slot → Prop
  | val {v v' : Value} : ValModeEq p q v v' → SlotModeEq p q (.val v) (.val v')
  | val_name {v v' : Value} {t' : Term} {ρ' : Env} {ls' : Levels} (k' : Nat) :
      eval q k' ls' ρ' t' = .ok v' → ValModeEq p q v v' →
      SlotModeEq p q (.val v) (.name t' ρ' ls')
  | name {t t' : Term} {ρ ρ' : Env} (ls : Levels) :
      Term.ModeLazifies t t' → SlotsModeEq p q ρ ρ' →
      SlotModeEq p q (.name t ρ ls) (.name t' ρ' ls)

inductive SlotsModeEq (p q : Program) : List Slot → List Slot → Prop
  | nil : SlotsModeEq p q [] []
  | cons {s s' : Slot} {ss ss' : List Slot} :
      SlotModeEq p q s s' → SlotsModeEq p q ss ss' →
      SlotsModeEq p q (s :: ss) (s' :: ss')

inductive ValsModeEq (p q : Program) : List Value → List Value → Prop
  | nil : ValsModeEq p q [] []
  | cons {v v' : Value} {vs vs' : List Value} :
      ValModeEq p q v v' → ValsModeEq p q vs vs' →
      ValsModeEq p q (v :: vs) (v' :: vs')

end

mutual

theorem ValModeEq.refl (p q : Program) : ∀ v : Value, ValModeEq p q v v
  | .lit n => .lit n
  | .str s => .str s
  | .con c ls ps fs => .con c ls (SlotsModeEq.refl p q ps) (ValsModeEq.refl p q fs)
  | .clo b d body ρ ls =>
      .clo b ls (Term.ModeLazifies.refl d) (Term.ModeLazifies.refl body) (SlotsModeEq.refl p q ρ)
  | .pap h ls args => .pap h ls (SlotsModeEq.refl p q args)
  | .irr t ρ ls => .irr t t ρ ρ ls ls

theorem SlotModeEq.refl (p q : Program) : ∀ s : Slot, SlotModeEq p q s s
  | .val v => .val (ValModeEq.refl p q v)
  | .name t ρ ls => .name ls (Term.ModeLazifies.refl t) (SlotsModeEq.refl p q ρ)

theorem SlotsModeEq.refl (p q : Program) : ∀ ss : List Slot, SlotsModeEq p q ss ss
  | [] => .nil
  | s :: ss => .cons (SlotModeEq.refl p q s) (SlotsModeEq.refl p q ss)

theorem ValsModeEq.refl (p q : Program) : ∀ vs : List Value, ValsModeEq p q vs vs
  | [] => .nil
  | v :: vs => .cons (ValModeEq.refl p q v) (ValsModeEq.refl p q vs)

end

section SimHelpers

variable {p q : Program}

theorem SlotsModeEq.length : ∀ {ss ss' : List Slot}, SlotsModeEq p q ss ss' → ss.length = ss'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem ValsModeEq.length : ∀ {vs vs' : List Value}, ValsModeEq p q vs vs' → vs.length = vs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem SlotsModeEq.append : ∀ {as as' bs bs' : List Slot},
    SlotsModeEq p q as as' → SlotsModeEq p q bs bs' → SlotsModeEq p q (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons h ha, hb => .cons h (ha.append hb)

theorem ValsModeEq.append : ∀ {as as' bs bs' : List Value},
    ValsModeEq p q as as' → ValsModeEq p q bs bs' → ValsModeEq p q (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, hb => hb
  | _, _, _, _, .cons h ha, hb => .cons h (ha.append hb)

theorem SlotsModeEq.take : ∀ (n : Nat) {ss ss' : List Slot},
    SlotsModeEq p q ss ss' → SlotsModeEq p q (ss.take n) (ss'.take n)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons h hs => .cons h (hs.take n)

theorem SlotsModeEq.drop : ∀ (n : Nat) {ss ss' : List Slot},
    SlotsModeEq p q ss ss' → SlotsModeEq p q (ss.drop n) (ss'.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ hs => hs.drop n

theorem SlotsModeEq.reverse : ∀ {ss ss' : List Slot},
    SlotsModeEq p q ss ss' → SlotsModeEq p q ss.reverse ss'.reverse
  | _, _, .nil => .nil
  | _, _, .cons h hs => by
    simp only [List.reverse_cons]
    exact hs.reverse.append (.cons h .nil)

theorem SlotsModeEq.getElem?_some : ∀ {ss ss' : List Slot} {i : Nat} {s : Slot},
    SlotsModeEq p q ss ss' → ss[i]? = some s →
    ∃ s', ss'[i]? = some s' ∧ SlotModeEq p q s s'
  | _, _, _, _, .nil, h => by simp at h
  | _, _, 0, _, .cons hs _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hs⟩
  | _, _, i + 1, _, .cons _ hrest, h => hrest.getElem?_some h

theorem ValsModeEq.getElem?_some : ∀ {vs vs' : List Value} {i : Nat} {v : Value},
    ValsModeEq p q vs vs' → vs[i]? = some v →
    ∃ v', vs'[i]? = some v' ∧ ValModeEq p q v v'
  | _, _, _, _, .nil, h => by simp at h
  | _, _, 0, _, .cons hv _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hv⟩
  | _, _, i + 1, _, .cons _ hrest, h => hrest.getElem?_some h

theorem SlotsModeEq.getD : ∀ {ss ss' : List Slot} (i : Nat) {d d' : Slot},
    SlotsModeEq p q ss ss' → SlotModeEq p q d d' →
    SlotModeEq p q (ss.getD i d) (ss'.getD i d')
  | _, _, _, _, _, .nil, hd => by simpa [List.getD] using hd
  | _, _, 0, _, _, .cons hs _, _ => by simpa [List.getD] using hs
  | _, _, i + 1, _, _, .cons _ hrest, hd => by
    simpa [List.getD] using hrest.getD i hd

theorem ValsModeEq.getD : ∀ {vs vs' : List Value} (i : Nat) {d d' : Value},
    ValsModeEq p q vs vs' → ValModeEq p q d d' →
    ValModeEq p q (vs.getD i d) (vs'.getD i d')
  | _, _, _, _, _, .nil, hd => by simpa [List.getD] using hd
  | _, _, 0, _, _, .cons hv _, _ => by simpa [List.getD] using hv
  | _, _, i + 1, _, _, .cons _ hrest, hd => by
    simpa [List.getD] using hrest.getD i hd

theorem ValsModeEq.dropLast : ∀ {vs vs' : List Value},
    ValsModeEq p q vs vs' → ValsModeEq p q vs.dropLast vs'.dropLast
  | _, _, .nil => .nil
  | _, _, .cons _ .nil => .nil
  | _, _, .cons h1 (.cons h2 hrest) =>
      .cons h1 (ValsModeEq.dropLast (.cons h2 hrest))

theorem ValsModeEq.set : ∀ {vs vs' : List Value} (i : Nat) {v v' : Value},
    ValsModeEq p q vs vs' → ValModeEq p q v v' →
    ValsModeEq p q (vs.set i v) (vs'.set i v')
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, 0, _, _, .cons _ hrest, hv => .cons hv hrest
  | _, _, i + 1, _, _, .cons h1 hrest, hv => .cons h1 (hrest.set i hv)

theorem ValsModeEq.map_val : ∀ {vs vs' : List Value},
    ValsModeEq p q vs vs' → SlotsModeEq p q (vs.map .val) (vs'.map .val)
  | _, _, .nil => .nil
  | _, _, .cons hv hrest => .cons (.val hv) hrest.map_val

theorem ValModeEq.lit_eq {n : Nat} {v' : Value} (h : ValModeEq p q (.lit n) v') :
    v' = .lit n := by
  cases h; rfl

theorem ValModeEq.str_eq {s : String} {v' : Value} (h : ValModeEq p q (.str s) v') :
    v' = .str s := by
  cases h; rfl

theorem ValModeEq.nullary_con_eq {c : CId} {ls : Levels} {v' : Value}
    (h : ValModeEq p q (.con c ls [] []) v') : v' = .con c ls [] [] := by
  cases h with
  | con _ _ hps hfs => cases hps; cases hfs; rfl

private theorem ite_pos_eq {α : Sort _} {P : Prop} [Decidable P] (h : P) (x y : α) :
    (if P then x else y) = x := by simp [h]

private theorem ite_neg_eq {α : Sort _} {P : Prop} [Decidable P] (h : ¬ P) (x y : α) :
    (if P then x else y) = y := by simp [h]

mutual

theorem ValModeEq.readback_eq (hPQ : Program.ModeLazifies p q) (keep : CId → Levels → Nat → Bool) :
    ∀ {v v' : Value}, ValModeEq p q v v' → readback p keep v = readback q keep v'
  | _, _, .lit n => rfl
  | _, _, .str s => rfl
  | _, _, .clo .. => rfl
  | _, _, .pap .. => rfl
  | _, _, .irr .. => rfl
  | _, _, .con c ls _ hfs => by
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
        | some d' =>
          simp only [hp, hq] at hd
          cases hd <;> rfl
    simp only [readback, ValsModeEq.readbackFields_eq hPQ keep c ls 0 hfs]
    cases readbackFields q keep c ls 0 _ with
    | none => rfl
    | some _ => exact congrArg (some <| IxCC.Sem.Obs.ctor · _) htag

theorem ValsModeEq.readbackFields_eq (hPQ : Program.ModeLazifies p q)
    (keep : CId → Levels → Nat → Bool) (c : CId) (ls : Levels) :
    ∀ (i : Nat) {fs fs' : List Value}, ValsModeEq p q fs fs' →
      readbackFields p keep c ls i fs = readbackFields q keep c ls i fs'
  | _, _, _, .nil => rfl
  | i, _, _, .cons hv hrest => by
    simp only [readbackFields, ValModeEq.readback_eq hPQ keep hv,
      ValsModeEq.readbackFields_eq hPQ keep c ls (i + 1) hrest]

end

theorem ValModeEq.readbackAll_eq (hPQ : Program.ModeLazifies p q) {v v' : Value}
    (h : ValModeEq p q v v') : readbackAll p v = readbackAll q v' :=
  h.readback_eq hPQ (fun _ _ _ => true)

/-- Related values have related constructor forms (E9): a string literal's is the same on both
sides, as the pins are. -/
theorem valModeEq_ctorForm (hPQ : Program.ModeLazifies p q) {v v' : Value}
    (hv : ValModeEq p q v v') : ValModeEq p q (p.ctorForm v) (q.ctorForm v') := by
  by_cases hs : ∃ t, v = .str t
  · obtain ⟨t, rfl⟩ := hs
    cases hv
    simp only [Program.ctorForm, Program.strExpand?_congr hPQ.known]
    exact ValModeEq.refl p q _
  · have h1 : p.ctorForm v = v := by
      cases v <;> first | rfl | exact absurd ⟨_, rfl⟩ hs
    have h2 : q.ctorForm v' = v' := by
      cases hv <;> first | rfl | exact absurd ⟨_, rfl⟩ hs
    rw [h1, h2]
    exact hv

theorem projectField_modeLazifies (hPQ : Program.ModeLazifies p q) {s i : Nat}
    {v v' w : Value} (hv : ValModeEq p q v v') (hp : p.projectField s i v = .ok w) :
    ∃ w', q.projectField s i v' = .ok w' ∧ ValModeEq p q w w' := by
  rw [← Program.projectField_ctorForm] at hp
  rw [← Program.projectField_ctorForm]
  have hv2 := valModeEq_ctorForm hPQ hv
  generalize hw : p.ctorForm v = u at hp hv2
  generalize q.ctorForm v' = u' at hv2 ⊢
  cases hv2 with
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
            · simp only [ite_pos_eq hc] at hp ⊢
              cases hget : fs[i]? with
              | none => rw [hget] at hp; cases hp
              | some x =>
                rw [hget] at hp
                simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hp
                subst hp
                obtain ⟨x', hx', hxx'⟩ := hfs.getElem?_some hget
                exact ⟨x', by simp [hx', IxCC.Sem.Result.ofOption], hxx'⟩
            · simp only [ite_neg_eq hc] at hp; cases hp
          | _ => cases hp
        | defn _ _ _ _ _ => cases hp
        | recr _ _ _ _ _ _ _ _ _ _ => cases hp
  | str t => simp [Program.projectField, Program.ctorForm_str hw] at hp
  | _ => simp [Program.projectField] at hp

theorem selectRule_modeLazifies (hPQ : Program.ModeLazifies p q) {ind np : CId}
    {v v' : Value} {j : Nat} {fs : List Slot}
    (hv : ValModeEq p q v v') (hs : p.selectRule ind np v = some (j, fs)) :
    ∃ fs', q.selectRule ind np v' = some (j, fs') ∧ SlotsModeEq p q fs fs' := by
  rw [← Program.selectRule_ctorForm] at hs
  rw [← Program.selectRule_ctorForm]
  have hv2 := valModeEq_ctorForm hPQ hv
  generalize hw : p.ctorForm v = u at hs hv2
  generalize q.ctorForm v' = u' at hv2 ⊢
  cases hv2 with
  | lit n =>
    simp only [Program.selectRule, hPQ.known] at hs ⊢
    exact ⟨fs, hs, SlotsModeEq.refl p q fs⟩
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
            · simp only [ite_pos_eq hc, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              exact ⟨_, by simp only [ite_pos_eq hc], hfs.map_val⟩
            · simp only [ite_neg_eq hc] at hs; cases hs
          | _ => cases hs
        | defn _ _ _ _ _ => cases hs
        | recr _ _ _ _ _ _ _ _ _ _ => cases hs
  | str t => simp [Program.selectRule, Program.ctorForm_str hw] at hs
  | _ => simp [Program.selectRule] at hs

theorem litArgs_modeLazifies : ∀ {vs vs' : List Value} {ns : List Nat},
    ValsModeEq p q vs vs' → litArgs vs = some ns → litArgs vs' = some ns
  | _, _, _, .nil, h => h
  | _, _, _, .cons hv hrest, h => by
    cases hv with
    | lit n =>
      simp only [litArgs, Option.map_eq_some_iff] at h ⊢
      obtain ⟨ns', hns', rfl⟩ := h
      exact ⟨ns', litArgs_modeLazifies hrest hns', rfl⟩
    | _ => simp [litArgs] at h

theorem asWord?_modeLazifies (hPQ : Program.ModeLazifies p q) {w : Width}
    {v v' : Value} {n : Nat} (hv : ValModeEq p q v v') (hw : p.asWord? w v = some n) :
    q.asWord? w v' = some n := by
  cases hv with
  | con c ls hps hfs =>
    cases hps with
    | nil =>
      cases hfs with
      | cons h1 hnil1 =>
        cases hnil1 with
        | nil =>
          cases h1 with
          | con c' ls' hps' hfs' =>
            cases hps' with
            | cons _ hps'nil =>
              cases hps'nil with
              | nil =>
                cases hfs' with
                | cons h2 hnil2 =>
                  cases hnil2 with
                  | nil =>
                    cases h2 with
                    | con c'' ls'' hps'' hfs'' =>
                      cases hps'' with
                      | cons _ hps''nil =>
                        cases hps''nil with
                        | nil =>
                          cases hfs'' with
                          | cons hlit hrest =>
                            cases hrest with
                            | cons _ hnil3 =>
                              cases hnil3 with
                              | nil =>
                                cases hlit with
                                | lit m =>
                                  simp only [Program.asWord?, Program.wordCtor?, hPQ.known] at hw ⊢
                                  exact hw
                                | _ => simp [Program.asWord?] at hw
                              | cons _ _ => simp [Program.asWord?] at hw
                            | nil => simp [Program.asWord?] at hw
                          | nil => simp [Program.asWord?] at hw
                        | cons _ _ => simp [Program.asWord?] at hw
                      | nil => simp [Program.asWord?] at hw
                    | _ => simp [Program.asWord?] at hw
                  | cons _ _ => simp [Program.asWord?] at hw
                | nil => simp [Program.asWord?] at hw
              | cons _ _ => simp [Program.asWord?] at hw
            | nil => simp [Program.asWord?] at hw
          | _ => simp [Program.asWord?] at hw
        | cons _ _ => simp [Program.asWord?] at hw
      | nil => simp [Program.asWord?] at hw
    | cons _ _ => simp [Program.asWord?] at hw
  | _ => simp [Program.asWord?] at hw

theorem asBool?_modeLazifies (hPQ : Program.ModeLazifies p q) {v v' : Value} {b : Bool}
    (hv : ValModeEq p q v v') (hb : p.asBool? v = some b) : q.asBool? v' = some b := by
  cases hv with
  | con c ls hps hfs =>
    cases ls with
    | nil =>
      cases hps with
      | nil =>
        cases hfs with
        | nil =>
          simp only [Program.asBool?, hPQ.known] at hb ⊢
          exact hb
        | cons _ _ => simp [Program.asBool?] at hb
      | cons _ _ => simp [Program.asBool?] at hb
    | cons _ _ => simp [Program.asBool?] at hb
  | _ => simp [Program.asBool?] at hb

theorem asList?_modeLazifies (hPQ : Program.ModeLazifies p q) :
    ∀ {v v' : Value} {xs : List Value},
      ValModeEq p q v v' → p.asList? v = some xs →
      ∃ xs', q.asList? v' = some xs' ∧ ValsModeEq p q xs xs'
  | _, _, xs, .con c ls hps hfs, h => by
    cases hps with
    | cons _ hpsNil =>
      cases hpsNil with
      | nil =>
        cases hfs with
        | nil =>
          simp only [Program.asList?, hPQ.known] at h ⊢
          by_cases hc : (some c == q.known.listNil && ls == [0]) = true
          · simp only [ite_pos_eq hc, Option.some.injEq] at h ⊢
            subst h
            exact ⟨[], rfl, .nil⟩
          · simp only [ite_neg_eq hc] at h; cases h
        | cons hx hrest =>
          cases hrest with
          | cons htl hnil =>
            cases hnil with
            | nil =>
              simp only [Program.asList?, hPQ.known] at h ⊢
              by_cases hc : (some c == q.known.listCons && ls == [0]) = true
              · simp only [ite_pos_eq hc, Option.map_eq_some_iff] at h ⊢
                obtain ⟨tl, htl', rfl⟩ := h
                obtain ⟨tl', htl'', htlSim⟩ := asList?_modeLazifies hPQ htl htl'
                exact ⟨_ :: tl', ⟨tl', htl'', rfl⟩, .cons hx htlSim⟩
              · simp only [ite_neg_eq hc] at h; cases h
            | cons _ _ => simp [Program.asList?] at h
          | nil => simp [Program.asList?] at h
      | cons _ _ => simp [Program.asList?] at h
    | nil => simp [Program.asList?] at h
  | _, _, _, .lit _, h | _, _, _, .str _, h | _, _, _, .clo .., h | _, _, _, .pap .., h
  | _, _, _, .irr .., h => by simp [Program.asList?] at h

theorem asArray?_modeLazifies (hPQ : Program.ModeLazifies p q) {v v' : Value} {xs : List Value}
    (hv : ValModeEq p q v v') (ha : p.asArray? v = some xs) :
    ∃ xs', q.asArray? v' = some xs' ∧ ValsModeEq p q xs xs' := by
  cases hv with
  | con c ls hps hfs =>
    cases hps with
    | cons _ hpsNil =>
      cases hpsNil with
      | nil =>
        cases hfs with
        | cons hl hnil =>
          cases hnil with
          | nil =>
            simp only [Program.asArray?, hPQ.known] at ha ⊢
            by_cases hc : (some c == q.known.arrayMk && ls == [0]) = true
            · simp only [ite_pos_eq hc] at ha ⊢
              exact asList?_modeLazifies hPQ hl ha
            · simp only [ite_neg_eq hc] at ha; cases ha
          | cons _ _ => simp [Program.asArray?] at ha
        | nil => simp [Program.asArray?] at ha
      | cons _ _ => simp [Program.asArray?] at ha
    | nil => simp [Program.asArray?] at ha
  | _ => simp [Program.asArray?] at ha

theorem mkList?_modeLazifies (hPQ : Program.ModeLazifies p q) {sα sα' : Slot}
    (hsα : SlotModeEq p q sα sα') :
    ∀ {xs xs' : List Value} {v : Value},
      ValsModeEq p q xs xs' → p.mkList? sα xs = some v →
      ∃ v', q.mkList? sα' xs' = some v' ∧ ValModeEq p q v v'
  | _, _, v, .nil, h => by
    simp only [Program.mkList?, hPQ.known, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at h ⊢
    obtain ⟨cNil, hc, rfl⟩ := h
    exact ⟨_, ⟨cNil, hc, rfl⟩, .con cNil [0] (.cons hsα .nil) .nil⟩
  | _, _, v, .cons hx hrest, h => by
    simp only [Program.mkList?, hPQ.known, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at h ⊢
    obtain ⟨cCons, hc, tl, htl, rfl⟩ := h
    obtain ⟨tl', htl', htlSim⟩ := mkList?_modeLazifies hPQ hsα hrest htl
    exact ⟨_, ⟨cCons, hc, tl', htl', rfl⟩, .con cCons [0] (.cons hsα .nil) (.cons hx (.cons htlSim .nil))⟩

theorem mkArray?_modeLazifies (hPQ : Program.ModeLazifies p q) {sα sα' : Slot}
    (hsα : SlotModeEq p q sα sα') {xs xs' : List Value} {v : Value}
    (hxs : ValsModeEq p q xs xs') (h : p.mkArray? sα xs = some v) :
    ∃ v', q.mkArray? sα' xs' = some v' ∧ ValModeEq p q v v' := by
  simp only [Program.mkArray?, hPQ.known, Option.bind_eq_bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq] at h ⊢
  obtain ⟨cMk, hc, l, hl, rfl⟩ := h
  obtain ⟨l', hl', hlSim⟩ := mkList?_modeLazifies hPQ hsα hxs hl
  exact ⟨_, ⟨cMk, hc, l', hl', rfl⟩, .con cMk [0] (.cons hsα .nil) (.cons hlSim .nil)⟩

theorem wordValue_modeLazifies (hPQ : Program.ModeLazifies p q) {w : Width} {op : WordOp}
    {vs vs' : List Value} {v : Value} (hvs : ValsModeEq p q vs vs')
    (hw : p.wordValue w op vs = .ok v) :
    q.wordValue w op vs' = .ok v := by
  have hwr : p.wordResult = q.wordResult := by
    funext r; cases r <;> simp [Program.wordResult, Program.mkWord?, Program.wordCtor?, hPQ.known]
  cases hvs with
  | nil => simp [Program.wordValue] at hw
  | @cons v1 v1' _ _ h1 hrest =>
    cases hrest with
    | nil =>
      simp only [Program.wordValue] at hw ⊢
      by_cases har : (op.arity != 1) = true
      · simp only [ite_pos_eq har] at hw; cases hw
      · simp only [ite_neg_eq har] at hw ⊢
        cases op with
        | ofNat =>
          cases h1 with
          | lit n => rw [← hwr]; exact hw
          | _ => simp at hw
        | _ =>
          dsimp only at hw ⊢
          cases haw : p.asWord? w v1 with
          | none => simp [haw] at hw
          | some x =>
            simp only [haw] at hw
            simp only [asWord?_modeLazifies hPQ h1 haw, ← hwr]
            exact hw
    | @cons v2 v2' _ _ h2 hrest2 =>
      cases hrest2 with
      | nil =>
        simp only [Program.wordValue] at hw ⊢
        by_cases har : (op.arity != 2) = true
        · simp only [ite_pos_eq har] at hw; cases hw
        · simp only [ite_neg_eq har] at hw ⊢
          cases haw1 : p.asWord? w v1 with
          | none => simp [haw1] at hw
          | some x =>
            simp only [haw1] at hw
            cases haw2 : p.asWord? w v2 with
            | none => simp [haw2] at hw
            | some y =>
              simp only [haw2] at hw
              simp only [asWord?_modeLazifies hPQ h1 haw1, asWord?_modeLazifies hPQ h2 haw2,
                ← hwr]
              exact hw
      | @cons v3 v3' _ _ h3 hrest3 =>
        cases hrest3 with
        | nil =>
          simp only [Program.wordValue] at hw ⊢
          by_cases har : (op.arity != 3) = true
          · simp only [ite_pos_eq har] at hw; cases hw
          · simp only [ite_neg_eq har] at hw ⊢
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
                  simp only [asWord?_modeLazifies hPQ h1 haw1, asWord?_modeLazifies hPQ h2 haw2,
                    asWord?_modeLazifies hPQ h3 haw3]
                  cases hev : op.eval3 w x y z with
                  | none => simp [hev] at hw
                  | some r => simp only [hev, ← hwr] at hw ⊢; exact hw
        | cons _ _ => simp [Program.wordValue] at hw

theorem arrayForceSlots_modeLazifies {op : ArrayOp} {args args' : List Slot}
    {sα : Slot} {toForce : List Slot}
    (hargs : SlotsModeEq p q args args')
    (h : Program.arrayForceSlots op args = some (sα, toForce)) :
    ∃ sα' toForce', Program.arrayForceSlots op args' = some (sα', toForce') ∧
      SlotModeEq p q sα sα' ∧ SlotsModeEq p q toForce toForce' := by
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
        exact ⟨_, _, rfl, .val (.irr _ _ _ _ _ _), .cons h1 .nil⟩
      | cons _ _ => simp [Program.arrayForceSlots] at h
    | _ =>
      simp only [Program.arrayForceSlots, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, h1, hrest⟩

theorem mapM_asWord?_modeLazifies (hPQ : Program.ModeLazifies p q) {w : Width} :
    ∀ {xs xs' : List Value} {ns : List Nat}, ValsModeEq p q xs xs' →
      xs.mapM (p.asWord? w) = some ns → xs'.mapM (q.asWord? w) = some ns
  | [], [], ns, .nil, h => by simpa using h
  | x :: xs, x' :: xs', ns, .cons hx hxs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at h ⊢
    obtain ⟨n, hn, ns₁, hns, rfl⟩ := h
    exact ⟨n, asWord?_modeLazifies hPQ hx hn, ns₁, mapM_asWord?_modeLazifies hPQ hxs hns, rfl⟩

theorem natRepValue_modeLazifies (hPQ : Program.ModeLazifies p q) {op : ArrayOp} {ls : Levels}
    {vs vs' : List Value} {v : Value} (hvs : ValsModeEq p q vs vs')
    (ha : p.natRepValue op ls vs = .ok v) :
    ∃ v', q.natRepValue op ls vs' = .ok v' ∧ ValModeEq p q v v' := by
  have hmkW : p.mkWord? = q.mkWord? := by
    funext w n; simp [Program.mkWord?, Program.wordCtor?, hPQ.known]
  simp only [Program.natRepValue] at ha ⊢
  by_cases hls : (ls != []) = true
  · simp only [ite_pos_eq hls] at ha; cases ha
  · simp only [ite_neg_eq hls] at ha ⊢
    rw [← hPQ.known]
    cases op <;> try (cases hvs <;> simp at ha)
    · -- toLimbs
      cases hvs with
      | nil => simp at ha
      | @cons v1 v1' _ _ h1 hnil =>
        cases hnil with
        | cons _ _ => simp at ha
        | nil =>
          cases h1 <;> try simp at ha
          cases hu : p.known.uint64 with
          | none => simp [hu] at ha
          | some cU64 =>
            simp only [hu] at ha ⊢
            rw [← hmkW]
            cases hws : (NatRep.limbsOf _).mapM (p.mkWord? .w64) with
            | none => simp [hws] at ha
            | some ws =>
              simp only [hws, IxCC.Sem.Result.ofOption] at ha ⊢
              cases hmk : p.mkArray? (.val (.irr (some (.const cU64 [])) [] [])) ws with
              | none => simp [hmk] at ha
              | some w =>
                simp only [hmk, IxCC.Sem.Result.ok.injEq] at ha
                subst ha
                obtain ⟨w', hw', hww'⟩ := mkArray?_modeLazifies hPQ
                  (.val (.irr (some (.const cU64 [])) (some (.const cU64 [])) [] [] [] []))
                  (ValsModeEq.refl p q ws) hmk
                exact ⟨w', by rw [hw']; try rfl, hww'⟩
    · -- ofLimbs
      cases hvs with
      | nil => simp at ha
      | @cons v1 v1' _ _ h1 hnil =>
        cases hnil with
        | cons _ _ => simp at ha
        | nil =>
          cases has : p.asArray? v1 with
          | none => simp [has] at ha
          | some xs =>
            obtain ⟨xs', hxs', hxsSim⟩ := asArray?_modeLazifies hPQ h1 has
            simp only [has] at ha
            cases hns : xs.mapM (p.asWord? .w64) with
            | none => simp [hns] at ha
            | some ns =>
              simp only [hns, IxCC.Sem.Result.ok.injEq] at ha
              subst ha
              exact ⟨_, by simp [hxs', mapM_asWord?_modeLazifies hPQ hxsSim hns], .lit _⟩

theorem arrayValue_modeLazifies (hPQ : Program.ModeLazifies p q) {op : ArrayOp} {ls : Levels}
    {sα sα' : Slot} {vs vs' : List Value} {v : Value}
    (hsα : SlotModeEq p q sα sα') (hvs : ValsModeEq p q vs vs')
    (ha : p.arrayValue op ls sα vs = .ok v) :
    ∃ v', q.arrayValue op ls sα' vs' = .ok v' ∧ ValModeEq p q v v' := by
  by_cases hnrT : op.isNatRep = true
  · have ha' : p.natRepValue op ls vs = .ok v := by
      unfold Program.arrayValue at ha; rwa [ite_pos_eq hnrT] at ha
    obtain ⟨v', h1, h2⟩ := natRepValue_modeLazifies hPQ hvs ha'
    exact ⟨v', by unfold Program.arrayValue; rwa [ite_pos_eq hnrT], h2⟩
  have hnr : op.isNatRep = false := by simpa using hnrT
  simp only [Program.arrayValue, hnr, Bool.false_eq_true, ↓reduceIte] at ha ⊢
  by_cases hls : (ls != [0]) = true
  · simp only [ite_pos_eq hls] at ha; cases ha
  · simp only [ite_neg_eq hls] at ha ⊢
    cases op with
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
              obtain ⟨xs', hxs', hxsSim⟩ := asList?_modeLazifies hPQ h1 hl
              obtain ⟨w', hw', hww'⟩ := mkArray?_modeLazifies hPQ hsα hxsSim hmk
              exact ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
        | cons _ _ => simp at ha
      | nil => simp at ha
    | emptyWithCapacity =>
      cases hvs with
      | cons h1 hnil =>
        cases hnil with
        | nil =>
          cases h1 with
          | lit n =>
            cases hmk : p.mkArray? sα [] with
            | none => simp [hmk, IxCC.Sem.Result.ofOption] at ha
            | some w =>
              simp only [hmk, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at ha
              subst ha
              obtain ⟨w', hw', hww'⟩ := mkArray?_modeLazifies hPQ hsα .nil hmk
              exact ⟨w', by simp [hw', IxCC.Sem.Result.ofOption], hww'⟩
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
            obtain ⟨xs', hxs', hxsSim⟩ := asArray?_modeLazifies hPQ h1 has
            exact ⟨.lit xs'.length, by simp [hxs'], by rw [hxsSim.length]; exact .lit _⟩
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
                obtain ⟨xs', hxs', hxsSim⟩ := asArray?_modeLazifies hPQ h1 has
                obtain ⟨w', hw', hww'⟩ :=
                  mkArray?_modeLazifies hPQ hsα (hxsSim.append (.cons h2 .nil)) hmk
                exact ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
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
              obtain ⟨xs', hxs', hxsSim⟩ := asArray?_modeLazifies hPQ h1 has
              obtain ⟨w', hw', hww'⟩ := mkArray?_modeLazifies hPQ hsα hxsSim.dropLast hmk
              exact ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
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
                    obtain ⟨xs', hxs', hxsSim⟩ := asArray?_modeLazifies hPQ h1 has
                    obtain ⟨w', hw', hww'⟩ :=
                      mkArray?_modeLazifies hPQ hsα (hxsSim.set i hval) hmk
                    exact ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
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
              | lit i =>
                cases has : p.asArray? v1 with
                | none => simp [has] at ha
                | some xs =>
                  simp only [has, IxCC.Sem.Result.ok.injEq] at ha
                  subst ha
                  obtain ⟨xs', hxs', hxsSim⟩ := asArray?_modeLazifies hPQ h1 has
                  exact ⟨xs'.getD i vd', by simp [hxs'], hxsSim.getD i hd⟩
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
                    obtain ⟨xs', hxs', hxsSim⟩ := asArray?_modeLazifies hPQ h1 has
                    obtain ⟨w', hw', hww'⟩ :=
                      mkArray?_modeLazifies hPQ hsα (hxsSim.set i hval) hmk
                    exact ⟨w', by simp [hxs', hw', IxCC.Sem.Result.ofOption], hww'⟩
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
                  obtain ⟨xs', hxs', hxsSim⟩ := asArray?_modeLazifies hPQ h1 has
                  obtain ⟨x', hx', hxx'⟩ := hxsSim.getElem?_some hx
                  exact ⟨x', by simp [hxs', hx'], hxx'⟩
            | _ => simp at ha
          | cons _ _ => simp at ha
        | nil => simp at ha
      | nil => simp at ha
    | extract | copySlice | swap =>
      simp at ha
    | toLimbs | ofLimbs => simp at hnr

theorem wordForceSlots_modeLazifies {w : Width} {op : WordOp} {args args' : List Slot}
    {toForce : List Slot} (hargs : SlotsModeEq p q args args')
    (h : Program.wordForceSlots w op args = some toForce) :
    ∃ toForce', Program.wordForceSlots w op args' = some toForce' ∧
      SlotsModeEq p q toForce toForce' := by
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

theorem limbForceSlots_modeLazifies {op : LimbOp} {args args' : List Slot}
    {toForce : List Slot} (hargs : SlotsModeEq p q args args')
    (h : Program.limbForceSlots op args = some toForce) :
    ∃ toForce', Program.limbForceSlots op args' = some toForce' ∧
      SlotsModeEq p q toForce toForce' := by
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

theorem limbValue_modeLazifies (hPQ : Program.ModeLazifies p q) {op : LimbOp}
    {vs vs' : List Value} {v : Value} (hvs : ValsModeEq p q vs vs')
    (hl : p.limbValue op vs = .ok v) : q.limbValue op vs' = .ok v := by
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
      · simp only [ite_pos_eq hop] at hl; cases hl
      · simp only [ite_neg_eq hop] at hl ⊢
        cases hw1 : p.asWord? .w64 _ with
        | none => rw [hw1] at hl; cases hl
        | some x =>
          rw [hw1] at hl
          rw [asWord?_modeLazifies hPQ h1 hw1, ← hmkW]
          exact hl
    | cons h2 hrest2 =>
      cases hrest2 with
      | nil =>
        simp only [Program.limbValue] at hl ⊢
        by_cases hop : (op != .mulWide64) = true
        · simp only [ite_pos_eq hop] at hl; cases hl
        · simp only [ite_neg_eq hop] at hl ⊢
          cases hw1 : p.asWord? .w64 _ with
          | none => rw [hw1] at hl; cases hl
          | some x =>
            rw [hw1] at hl
            cases hw2 : p.asWord? .w64 _ with
            | none => rw [hw2] at hl; cases hl
            | some y =>
              rw [hw2] at hl
              rw [asWord?_modeLazifies hPQ h1 hw1, asWord?_modeLazifies hPQ h2 hw2,
                ← hPQ.known, ← hmkW, ← hmkP]
              exact hl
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
                  rw [asWord?_modeLazifies hPQ h1 hw1, asWord?_modeLazifies hPQ h2 hw2,
                    asWord?_modeLazifies hPQ h3 hw3, ← hPQ.known, ← hmkW, ← hmkP]
                  exact hl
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
                  rw [asWord?_modeLazifies hPQ h1 hw1, asWord?_modeLazifies hPQ h2 hw2,
                    asBool?_modeLazifies hPQ h3 hb3, ← hPQ.known, ← hmkW, ← hbool, ← hmkP]
                  exact hl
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
                  rw [asWord?_modeLazifies hPQ h1 hw1, asWord?_modeLazifies hPQ h2 hw2,
                    asBool?_modeLazifies hPQ h3 hb3, ← hPQ.known, ← hmkW, ← hbool, ← hmkP]
                  exact hl
          | clz64 | mulWide64 => simp at hl
        | cons _ _ => simp [Program.limbValue] at hl

end SimHelpers

/-! ## Clocked forward simulation proof (`eval_modeEq_forward`, `Lazify.run_lazify_forward`) -/

section Forward

open IxCC.Sem (Result later)

/-- Forward simulation invariant at clock `k`. -/
structure ForwardAt (p q : Program) (k : Nat) : Prop where
  eval : ∀ ls ρ ρ' t t' v, SlotsModeEq p q ρ ρ' → Term.ModeLazifies t t' →
    eval p k ls ρ t = .ok v → ∃ k' v', eval q k' ls ρ' t' = .ok v' ∧ ValModeEq p q v v'
  apply : ∀ f f' s s' v, ValModeEq p q f f' → SlotModeEq p q s s' →
    apply p k f s = .ok v → ∃ k' v', apply q k' f' s' = .ok v' ∧ ValModeEq p q v v'
  applyAll : ∀ f f' ss ss' v, ValModeEq p q f f' → SlotsModeEq p q ss ss' →
    applyAll p k f ss = .ok v → ∃ k' v', applyAll q k' f' ss' = .ok v' ∧ ValModeEq p q v v'
  fire : ∀ h ls args args' v, SlotsModeEq p q args args' →
    fire p k h ls args = .ok v → ∃ k' v', fire q k' h ls args' = .ok v' ∧ ValModeEq p q v v'
  force : ∀ s s' v, SlotModeEq p q s s' →
    force p k s = .ok v → ∃ k' v', force q k' s' = .ok v' ∧ ValModeEq p q v v'
  forceAll : ∀ ss ss' vs, SlotsModeEq p q ss ss' →
    forceAll p k ss = .ok vs → ∃ k' vs', forceAll q k' ss' = .ok vs' ∧ ValsModeEq p q vs vs'
  evalConst : ∀ ls c v,
    evalConst p k ls c = .ok v → ∃ k' v', evalConst q k' ls c = .ok v' ∧ ValModeEq p q v v'

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a).bind f = f a := rfl

private theorem result_bind_eq_ok {α β : Type} {r : Result α} {f : α → Result β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | timeout | resource _ | trap | stuck => cases h

private theorem later_eq_ok {α : Type} {k : Nat} {f : Nat → Result α} {a : α}
    (h : later k f = .ok a) : ∃ j, k = j + 1 ∧ f j = .ok a := by
  cases k with
  | zero => cases h
  | succ j => exact ⟨j, rfl, h⟩

private theorem eval_mono_ok {q : Program} {ls : Levels} {ρ : Env} {t : Term}
    {k₁ k₂ : Nat} {v : Value} (hle : k₁ ≤ k₂) (h : eval q k₁ ls ρ t = .ok v) :
    eval q k₂ ls ρ t = .ok v := by
  have hag := (monoAt q k₁).eval k₂ hle ls ρ t
  rw [hag (by rw [h]; simp), h]

private theorem apply_mono_ok {q : Program} {f : Value} {s : Slot}
    {k₁ k₂ : Nat} {v : Value} (hle : k₁ ≤ k₂) (h : apply q k₁ f s = .ok v) :
    apply q k₂ f s = .ok v := by
  have hag := (monoAt q k₁).apply k₂ hle f s
  rw [hag (by rw [h]; simp), h]

private theorem applyAll_mono_ok {q : Program} {f : Value} {ss : List Slot}
    {k₁ k₂ : Nat} {v : Value} (hle : k₁ ≤ k₂) (h : applyAll q k₁ f ss = .ok v) :
    applyAll q k₂ f ss = .ok v := by
  have hag := (monoAt q k₁).applyAll k₂ hle f ss
  rw [hag (by rw [h]; simp), h]

private theorem force_mono_ok {q : Program} {s : Slot}
    {k₁ k₂ : Nat} {v : Value} (hle : k₁ ≤ k₂) (h : force q k₁ s = .ok v) :
    force q k₂ s = .ok v := by
  have hag := (monoAt q k₁).force k₂ hle s
  rw [hag (by rw [h]; simp), h]

private theorem forceAll_mono_ok {q : Program} {ss : List Slot}
    {k₁ k₂ : Nat} {vs : List Value} (hle : k₁ ≤ k₂) (h : forceAll q k₁ ss = .ok vs) :
    forceAll q k₂ ss = .ok vs := by
  have hag := (monoAt q k₁).forceAll k₂ hle ss
  rw [hag (by rw [h]; simp), h]

private theorem evalConst_mono_ok {q : Program} {ls : Levels} {c : CId}
    {k₁ k₂ : Nat} {v : Value} (hle : k₁ ≤ k₂) (h : evalConst q k₁ ls c = .ok v) :
    evalConst q k₂ ls c = .ok v := by
  have hag := (monoAt q k₁).evalConst k₂ hle ls c
  rw [hag (by rw [h]; simp), h]

private theorem recChosen_mono_ok {q : Program} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {ls : Levels}
    {kind : RecKind} {ind np : CId} {majorIdx : Nat} {indices args : List Slot}
    {r : Nat × List Slot} (h : recChosen q k₁ ls kind ind np majorIdx indices args = .ok r) :
    recChosen q k₂ ls kind ind np majorIdx indices args = .ok r := by
  have hag := recChosen_agrees q (fun s => (monoAt q k₁).force k₂ hle s)
    ls kind ind np majorIdx indices args
  rw [hag (by rw [h]; simp), h]

private theorem force_forward_of {p q : Program} {k : Nat}
    (ih : ∀ j < k, ForwardAt p q j) {s s' : Slot} {v : Value}
    (hs : SlotModeEq p q s s') (hf : force p k s = .ok v) :
    ∃ k' v', force q k' s' = .ok v' ∧ ValModeEq p q v v' := by
  cases hs with
  | val hv =>
    rw [force_val, Result.ok.injEq] at hf
    subst hf
    exact ⟨0, _, force_val q 0 _, hv⟩
  | val_name k' hev hvv =>
    rw [force_val, Result.ok.injEq] at hf
    subst hf
    exact ⟨k' + 1, _, by rw [force_name]; exact hev, hvv⟩
  | name ls ht hρ =>
    rw [force_name] at hf
    obtain ⟨j, rfl, hev⟩ := later_eq_ok hf
    obtain ⟨k', v', hev', hvv⟩ := (ih j (by omega)).eval ls _ _ _ _ v hρ ht hev
    exact ⟨k' + 1, v', by rw [force_name]; exact hev', hvv⟩

private theorem forceAll_forward_of {p q : Program} {k : Nat}
    (ih : ∀ j < k, ForwardAt p q j) :
    ∀ {ss ss' : List Slot} {vs : List Value},
      SlotsModeEq p q ss ss' → forceAll p k ss = .ok vs →
      ∃ k' vs', forceAll q k' ss' = .ok vs' ∧ ValsModeEq p q vs vs'
  | _, _, vs, .nil, h => by
    rw [forceAll_nil, Result.ok.injEq] at h
    subst h
    exact ⟨0, [], forceAll_nil q 0, .nil⟩
  | _ :: _, _ :: _, vs, .cons hs hrest, h => by
    rw [forceAll_cons] at h
    obtain ⟨v, hv, h2⟩ := result_bind_eq_ok h
    obtain ⟨vs0, hvs0, h3⟩ := result_bind_eq_ok h2
    simp only [Result.ok.injEq] at h3
    subst h3
    obtain ⟨k₁, v', hv', hvv'⟩ := force_forward_of ih hs hv
    obtain ⟨k₂, vs', hvs', hvsSim⟩ := forceAll_forward_of ih hrest hvs0
    refine ⟨max k₁ k₂, v' :: vs', ?_, .cons hvv' hvsSim⟩
    rw [forceAll_cons, force_mono_ok (Nat.le_max_left ..) hv', result_bind_ok,
      forceAll_mono_ok (Nat.le_max_right ..) hvs', result_bind_ok]

section Step

variable {p q : Program} (hPQ : Program.ModeLazifies p q) {k : Nat}
  (ih : ∀ j < k, ForwardAt p q j)
include hPQ ih

private theorem recChosen_forward_of {j : Nat} (hj : j < k) {ls : Levels} {kind : RecKind}
    {ind np : CId} {majorIdx : Nat} {indices indices' args args' : List Slot}
    {ridx : Nat} {fields : List Slot}
    (hind : SlotsModeEq p q indices indices') (hargs : SlotsModeEq p q args args')
    (h : recChosen p j ls kind ind np majorIdx indices args = .ok (ridx, fields)) :
    ∃ k' fields', recChosen q k' ls kind ind np majorIdx indices' args' = .ok (ridx, fields') ∧
      SlotsModeEq p q fields fields' := by
  cases kind with
  | empty => simp [recChosen] at h
  | ordinary =>
    simp only [recChosen] at h
    obtain ⟨major, hfm, hsel⟩ := result_bind_eq_ok h
    cases hsr : p.selectRule ind np major with
    | none => rw [hsr] at hsel; cases hsel
    | some pr =>
      rw [hsr] at hsel
      simp only [Result.ofOption, Result.ok.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsel
      obtain ⟨k', major', hfm', hmajSim⟩ :=
        (ih j hj).force _ _ major (hargs.getD majorIdx (SlotModeEq.refl p q default)) hfm
      obtain ⟨fields', hsr', hfsSim⟩ := selectRule_modeLazifies hPQ hmajSim hsr
      exact ⟨k', fields', by simp only [recChosen, hfm', result_bind_ok, hsr', Result.ofOption],
        hfsSim⟩
  | subsingleton w srcs =>
    simp only [recChosen, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨0, _, rfl, ?_⟩
    induction srcs with
    | nil => exact .nil
    | cons src rest ihs =>
      simp only [List.map_cons]
      refine .cons ?_ ihs
      cases src with
      | index i => exact hind.getD i (SlotModeEq.refl p q (Slot.irrNone ls))
      | proof => exact SlotModeEq.refl p q (Slot.irrNone ls)

private theorem fire_forward_of {h : Head} {ls : Levels} {args args' : List Slot} {v : Value}
    (hargs : SlotsModeEq p q args args') (hf : fire p k h ls args = .ok v) :
    ∃ k' v', fire q k' h ls args' = .ok v' ∧ ValModeEq p q v v' := by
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
            obtain ⟨fields, hfa, hres⟩ := result_bind_eq_ok hf
            obtain ⟨k', fields', hfa', hfsSim⟩ := forceAll_forward_of ih (hargs.drop np) hfa
            simp only [ctorResult] at hres
            by_cases h0 : (some c == p.known.natZero) = true
            · simp only [ite_pos_eq h0, Result.ok.injEq] at hres
              subst hres
              refine ⟨k', .lit 0, ?_, .lit 0⟩
              simp only [fire_ctor, hqc, hfa', result_bind_ok, ctorResult, ← hPQ.known,
                ite_pos_eq h0]
            · simp only [ite_neg_eq h0] at hres
              by_cases h1 : (some c == p.known.natSucc) = true
              · simp only [ite_pos_eq h1] at hres
                cases hfsSim with
                | cons hn hnil =>
                  cases hnil with
                  | nil =>
                    cases hn with
                    | lit n =>
                      simp only [Result.ok.injEq] at hres
                      subst hres
                      refine ⟨k', .lit (n + 1), ?_, .lit (n + 1)⟩
                      simp only [fire_ctor, hqc, hfa', result_bind_ok, ctorResult, ← hPQ.known,
                        ite_neg_eq h0, ite_pos_eq h1]
                    | _ => simp at hres
                  | cons _ _ => simp at hres
                | nil => simp at hres
              · simp only [ite_neg_eq h1, Result.ok.injEq] at hres
                subst hres
                refine ⟨k', .con c ls (args'.take np) fields', ?_,
                  .con c ls (hargs.take np) hfsSim⟩
                simp only [fire_ctor, hqc, hfa', result_bind_ok, ctorResult, ← hPQ.known,
                  ite_neg_eq h0, ite_neg_eq h1]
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
            obtain ⟨x, hfa, hok⟩ := result_bind_eq_ok hf
            simp only [Result.ok.injEq] at hok
            subst hok
            obtain ⟨k', x', hfa', hxx'⟩ := force_forward_of ih ha hfa
            refine ⟨k', .con c ls [_, _] [x'], ?_,
              .con c ls (.cons hα (.cons hr .nil)) (.cons hxx' .nil)⟩
            simp only [fire_quotMk, hfa', result_bind_ok]
          | cons _ _ => cases hf
        | nil => cases hf
      | nil => cases hf
    | nil => cases hf
  | quotLift c =>
    rw [fire_quotLift] at hf
    obtain ⟨j, rfl, hf1⟩ := later_eq_ok hf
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
                  obtain ⟨qv, hfq, hrest⟩ := result_bind_eq_ok hf1
                  cases qv with
                  | con c' ls' ps' fs' =>
                    cases fs' with
                    | cons a fsNil =>
                      cases fsNil with
                      | nil =>
                        by_cases hisQ : p.isQuotCtor c' = true
                        · simp only [ite_pos_eq hisQ] at hrest
                          obtain ⟨fv, hff, happ⟩ := result_bind_eq_ok hrest
                          obtain ⟨k₁, qv', hfq', hqvSim⟩ :=
                            (ih j (by omega)).force _ _ _ hqSlot hfq
                          cases hqvSim with
                          | con _ _ _ hfsSim =>
                            cases hfsSim with
                            | cons haSim hnilSim =>
                              cases hnilSim with
                              | nil =>
                                obtain ⟨k₂, fv', hff', hfvSim⟩ :=
                                  (ih j (by omega)).force _ _ fv hfSlot hff
                                obtain ⟨k₃, res', happ', hresSim⟩ :=
                                  (ih j (by omega)).apply fv fv' (.val a) (.val _) v
                                    hfvSim (.val haSim) happ
                                refine ⟨max k₁ (max k₂ k₃) + 1, res', ?_, hresSim⟩
                                simp only [fire_quotLift, IxCC.Sem.later_succ,
                                  force_mono_ok (Nat.le_max_left k₁ (max k₂ k₃)) hfq',
                                  result_bind_ok, ← hPQ.isQuotCtor c', ite_pos_eq hisQ,
                                  force_mono_ok (Nat.le_trans (Nat.le_max_left k₂ k₃)
                                    (Nat.le_max_right k₁ (max k₂ k₃))) hff',
                                  apply_mono_ok (Nat.le_trans (Nat.le_max_right k₂ k₃)
                                    (Nat.le_max_right k₁ (max k₂ k₃))) happ']
                        · simp only [ite_neg_eq hisQ] at hrest; cases hrest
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
    obtain ⟨j, rfl, hf1⟩ := later_eq_ok hf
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
              RulesModeLazifies rules rules' →
              ((recChosen p j ls kind ind np (np + nmot + nmin + ni)
                  ((args.drop (np + nmot + nmin)).take ni) args).bind fun (rj, fields) =>
                match rules[rj]? with
                | some rule =>
                  match peelLams (args.take (np + nmot + nmin) ++ fields).length rule.rhs with
                  | some body => eval p j ls (args.take (np + nmot + nmin) ++ fields).reverse body
                  | none => .stuck
                | none => .stuck) = .ok v →
              ∃ k' v', fire q k' (.recr r) ls args' = .ok v' ∧ ValModeEq p q v v' := by
            intro safe kk lvls np nmot nmin ni ind rules rules' ty hqr' hrs hstep
            obtain ⟨⟨rj, fields⟩, hch, hrule⟩ := result_bind_eq_ok hstep
            dsimp only at hrule
            cases hrj : rules[rj]? with
            | none => simp only [hrj] at hrule; cases hrule
            | some rule =>
              simp only [hrj] at hrule
              cases hpeel : peelLams (args.take (np + nmot + nmin) ++ fields).length rule.rhs with
              | none => simp only [hpeel] at hrule; cases hrule
              | some body =>
                simp only [hpeel] at hrule
                obtain ⟨k₁, fields', hch', hfsSim⟩ := recChosen_forward_of hPQ ih (by omega)
                  ((hargs.drop (np + nmot + nmin)).take ni) hargs hch
                have hlt : rj < rules'.length := by
                  have := (List.getElem?_eq_some_iff.1 hrj).1
                  have := hrs.1
                  omega
                have hrj' : rules'[rj]? = some rules'[rj] := List.getElem?_eq_getElem hlt
                obtain ⟨_, _, hrhsSim⟩ := hrs.2 rj rule rules'[rj] hrj hrj'
                have hslotsSim : SlotsModeEq p q (args.take (np + nmot + nmin) ++ fields)
                    (args'.take (np + nmot + nmin) ++ fields') :=
                  (hargs.take (np + nmot + nmin)).append hfsSim
                obtain ⟨body', hpeel', hbodySim⟩ := Term.peelLams_modeLazifies _ hrhsSim hpeel
                obtain ⟨k₂, v', hev', hvv'⟩ :=
                  (ih j (by omega)).eval ls _ _ body body' v hslotsSim.reverse hbodySim hrule
                refine ⟨max k₁ k₂ + 1, v', ?_, hvv'⟩
                simp only [fire_recr, IxCC.Sem.later_succ, hqr', ← hPQ.recKindOf r, hkd,
                  recChosen_mono_ok (Nat.le_max_left k₁ k₂) hch', result_bind_ok, hrj',
                  ← hslotsSim.length, hpeel',
                  eval_mono_ok (Nat.le_max_right k₁ k₂) hev']
          cases hd with
          | refl =>
            cases d with
            | recr safe kk lvls np nmot nmin ni ind rules ty =>
              exact hrecBody safe kk lvls np nmot nmin ni ind rules rules ty hqr
                (RulesModeLazifies.refl rules) hf1
            | _ => cases hf1
          | defn _ _ _ _ _ => cases hf1
          | recr safe kk lvls np nmot nmin ni ind ty hrs =>
            exact hrecBody safe kk lvls np nmot nmin ni ind _ _ ty hqr hrs hf1
  | cases c =>
    rw [fire_cases] at hf
    obtain ⟨j, rfl, hf1⟩ := later_eq_ok hf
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
                    ∃ k' v', fire q k' (.cases c) ls args' = .ok v' ∧ ValModeEq p q v v' := by
                  intro safe kk lvls np nmot nmin ni ind rules' ty hqr' hstep
                  obtain ⟨⟨cj, fields⟩, hch, hrest⟩ := result_bind_eq_ok hstep
                  dsimp only at hrest
                  obtain ⟨minor, hfm, happ⟩ := result_bind_eq_ok hrest
                  obtain ⟨k₁, fields', hch', hfsSim⟩ := recChosen_forward_of hPQ ih (by omega)
                    (hargs.drop (np + 1)) hargs hch
                  obtain ⟨k₂, minor', hfm', hminSim⟩ :=
                    (ih j (by omega)).force _ _ minor
                      (hargs.getD (np + 1 + ni + 1 + cj) (SlotModeEq.refl p q default)) hfm
                  obtain ⟨k₃, v', happ', hvv'⟩ :=
                    (ih j (by omega)).applyAll minor minor' fields fields' v hminSim hfsSim happ
                  refine ⟨max k₁ (max k₂ k₃) + 1, v', ?_, hvv'⟩
                  simp only [fire_cases, IxCC.Sem.later_succ, hqres, hqr', ← hPQ.recKindOf r, hkd,
                    recChosen_mono_ok (Nat.le_max_left k₁ (max k₂ k₃)) hch', result_bind_ok,
                    force_mono_ok (Nat.le_trans (Nat.le_max_left k₂ k₃)
                      (Nat.le_max_right k₁ (max k₂ k₃))) hfm',
                    applyAll_mono_ok (Nat.le_trans (Nat.le_max_right k₂ k₃)
                      (Nat.le_max_right k₁ (max k₂ k₃))) happ']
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
    obtain ⟨vs, hfa, hpv⟩ := result_bind_eq_ok hf
    obtain ⟨k', vs', hfa', hvsSim⟩ := forceAll_forward_of ih hargs hfa
    have hpv' : primValue q op vs' = .ok v := by
      simp only [primValue] at hpv ⊢
      cases hla : litArgs vs with
      | none => simp only [hla] at hpv; cases hpv
      | some ns =>
        simp only [hla] at hpv
        simp only [litArgs_modeLazifies hvsSim hla]
        cases hev : op.evalLits ns with
        | none => simp only [hev] at hpv; cases hpv
        | some r =>
          simp only [hev] at hpv ⊢
          cases r with
          | nat n => exact hpv
          | bool b => simpa [Program.boolValue, hPQ.known] using hpv
    exact ⟨k', v, by rw [fire_prim, hfa', result_bind_ok, hpv'], ValModeEq.refl p q v⟩
  | word w op =>
    rw [fire_word] at hf
    cases hfs : Program.wordForceSlots w op args with
    | none => rw [hfs] at hf; cases hf
    | some toForce =>
      rw [hfs] at hf
      obtain ⟨vs, hfa, hwv⟩ := result_bind_eq_ok hf
      obtain ⟨toForce', hfs', htfSim⟩ := wordForceSlots_modeLazifies hargs hfs
      obtain ⟨k', vs', hfa', hvsSim⟩ := forceAll_forward_of ih htfSim hfa
      have hwv' := wordValue_modeLazifies hPQ hvsSim hwv
      exact ⟨k', v, by simp only [fire_word, hfs', hfa', result_bind_ok, hwv'], ValModeEq.refl p q v⟩
  | array op =>
    rw [fire_array] at hf
    cases hfs : Program.arrayForceSlots op args with
    | none => rw [hfs] at hf; cases hf
    | some pair =>
      rw [hfs] at hf
      obtain ⟨sα, toForce⟩ := pair
      obtain ⟨vs, hfa, hav⟩ := result_bind_eq_ok hf
      obtain ⟨sα', toForce', hfs', hsαSim, htfSim⟩ := arrayForceSlots_modeLazifies hargs hfs
      obtain ⟨k', vs', hfa', hvsSim⟩ := forceAll_forward_of ih htfSim hfa
      obtain ⟨v', hav', hvv'⟩ := arrayValue_modeLazifies hPQ hsαSim hvsSim hav
      exact ⟨k', v', by simp only [fire_array, hfs', hfa', result_bind_ok, hav'], hvv'⟩
  | limb op =>
    rw [fire_limb] at hf
    cases hfs : Program.limbForceSlots op args with
    | none => rw [hfs] at hf; cases hf
    | some toForce =>
      rw [hfs] at hf
      obtain ⟨vs, hfa, hlv⟩ := result_bind_eq_ok hf
      obtain ⟨toForce', hfs', htfSim⟩ := limbForceSlots_modeLazifies hargs hfs
      obtain ⟨k', vs', hfa', hvsSim⟩ := forceAll_forward_of ih htfSim hfa
      have hlv' := limbValue_modeLazifies hPQ hvsSim hlv
      exact ⟨k', v, by simp only [fire_limb, hfs', hfa', result_bind_ok, hlv'], ValModeEq.refl p q v⟩

private theorem apply_forward_of {f f' : Value} {s s' : Slot} {v : Value}
    (hf : ValModeEq p q f f') (hs : SlotModeEq p q s s') (ha : apply p k f s = .ok v) :
    ∃ k' v', apply q k' f' s' = .ok v' ∧ ValModeEq p q v v' := by
  cases hf with
  | clo b ls hd hbody hρ =>
    rw [apply_clo] at ha
    by_cases hallow : b.propWhen.allowsBeta ls = true
    · simp only [ite_pos_eq hallow] at ha
      obtain ⟨j, rfl, hev⟩ := later_eq_ok ha
      obtain ⟨k', v', hev', hvv'⟩ :=
        (ih j (by omega)).eval ls _ _ _ _ v (.cons hs hρ) hbody hev
      exact ⟨k' + 1, v',
        by simp only [apply_clo, ite_pos_eq hallow, IxCC.Sem.later_succ, hev'], hvv'⟩
    · simp only [ite_neg_eq hallow] at ha; cases ha
  | @pap h ls args0 args0' hargs =>
    rw [apply_pap] at ha
    have hargs' : SlotsModeEq p q (args0 ++ [s]) (args0' ++ [s']) := hargs.append (.cons hs .nil)
    have hlen : (args0 ++ [s]).length = (args0' ++ [s']).length := hargs'.length
    have har : p.headArity h = q.headArity h := hPQ.headArity h
    by_cases heq : ((args0 ++ [s]).length == p.headArity h) = true
    · simp only [ite_pos_eq heq] at ha
      obtain ⟨k', v', hfire', hvv'⟩ := fire_forward_of hPQ ih hargs' ha
      exact ⟨k', v', by simp only [apply_pap, ← hlen, ← har, ite_pos_eq heq, hfire'], hvv'⟩
    · simp only [ite_neg_eq heq] at ha
      by_cases hlt : (args0 ++ [s]).length < p.headArity h
      · simp only [ite_pos_eq hlt, Result.ok.injEq] at ha
        subst ha
        exact ⟨0, .pap h ls (args0' ++ [s']),
          by simp only [apply_pap, ← hlen, ← har, ite_neg_eq heq, ite_pos_eq hlt], .pap h ls hargs'⟩
      · simp only [ite_neg_eq hlt] at ha; cases ha
  | _ =>
    rw [apply_other p k _ s (by intros; nofun) (by intros; nofun)] at ha
    cases ha

private theorem applyAll_forward_of :
    ∀ {f f' : Value} {ss ss' : List Slot} {v : Value},
      ValModeEq p q f f' → SlotsModeEq p q ss ss' → applyAll p k f ss = .ok v →
      ∃ k' v', applyAll q k' f' ss' = .ok v' ∧ ValModeEq p q v v'
  | _, _, _, _, _, hf, .nil, h => by
    rw [applyAll_nil, Result.ok.injEq] at h
    subst h
    exact ⟨0, _, applyAll_nil q 0 _, hf⟩
  | f, f', s :: ss, s' :: ss', v, hf, .cons hs hrest, h => by
    rw [applyAll_cons] at h
    obtain ⟨w, hw, h2⟩ := result_bind_eq_ok h
    obtain ⟨k₁, w', hw', hww'⟩ := apply_forward_of hPQ ih hf hs hw
    obtain ⟨k₂, v', hv', hvv'⟩ := applyAll_forward_of hww' hrest h2
    refine ⟨max k₁ k₂, v', ?_, hvv'⟩
    rw [applyAll_cons, apply_mono_ok (Nat.le_max_left ..) hw', result_bind_ok,
      applyAll_mono_ok (Nat.le_max_right ..) hv']

private theorem headValue_forward_of {ls : Levels} {h : Head} {v : Value}
    (hv : headValue p k ls h = .ok v) :
    ∃ k' v', headValue q k' ls h = .ok v' ∧ ValModeEq p q v v' := by
  rw [headValue_eq] at hv
  have har : p.headArity h = q.headArity h := hPQ.headArity h
  by_cases h0 : (p.headArity h == 0) = true
  · simp only [ite_pos_eq h0] at hv
    obtain ⟨k', v', hf', hvv'⟩ := fire_forward_of hPQ ih .nil hv
    exact ⟨k', v', by simp only [headValue_eq, ← har, ite_pos_eq h0, hf'], hvv'⟩
  · simp only [ite_neg_eq h0, Result.ok.injEq] at hv
    subst hv
    exact ⟨0, .pap h ls [], by simp only [headValue_eq, ← har, ite_neg_eq h0], .pap h ls .nil⟩

private theorem evalConst_forward_of {ls : Levels} {c : CId} {v : Value}
    (hc : evalConst p k ls c = .ok v) :
    ∃ k' v', evalConst q k' ls c = .ok v' ∧ ValModeEq p q v v' := by
  rw [evalConst_eq] at hc
  have hres := hPQ.resolve c
  generalize hpres : p.table.resolveOf c = rp at hres hc
  generalize hqres : q.table.resolveOf c = rq at hres
  cases hres with
  | eqn thm hb =>
    obtain ⟨j, rfl, hev⟩ := later_eq_ok hc
    obtain ⟨k', v', hev', hvv'⟩ :=
      (ih j (by omega)).eval ls [] [] _ _ v .nil hb hev
    exact ⟨k' + 1, v', by simp only [evalConst_eq, hqres, IxCC.Sem.later_succ, hev'], hvv'⟩
  | refl =>
    cases rp with
    | some res =>
      cases res with
      | prim op =>
        obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
        exact ⟨k', v', by simp only [evalConst_eq, hqres, hv'], hvv'⟩
      | word w op _ =>
        obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
        exact ⟨k', v', by simp only [evalConst_eq, hqres, hv'], hvv'⟩
      | array op _ =>
        obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
        exact ⟨k', v', by simp only [evalConst_eq, hqres, hv'], hvv'⟩
      | limb op _ =>
        obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
        exact ⟨k', v', by simp only [evalConst_eq, hqres, hv'], hvv'⟩
      | case _ =>
        obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
        exact ⟨k', v', by simp only [evalConst_eq, hqres, hv'], hvv'⟩
      | csimp g vs _ =>
        obtain ⟨j, rfl, hev⟩ := later_eq_ok hc
        obtain ⟨k', v', hev', hvv'⟩ :=
          (ih j (by omega)).eval ls [] [] (.const g vs) (.const g vs) v .nil
            (Term.ModeLazifies.refl _) hev
        exact ⟨k' + 1, v', by simp only [evalConst_eq, hqres, IxCC.Sem.later_succ, hev'], hvv'⟩
      | eqn _ body =>
        obtain ⟨j, rfl, hev⟩ := later_eq_ok hc
        obtain ⟨k', v', hev', hvv'⟩ :=
          (ih j (by omega)).eval ls [] [] body body v .nil (Term.ModeLazifies.refl _) hev
        exact ⟨k' + 1, v', by simp only [evalConst_eq, hqres, IxCC.Sem.later_succ, hev'], hvv'⟩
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
            | ctor _ _ _ _ _ _ _ =>
              obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
              exact ⟨k', v', by simp only [evalConst_eq, hqres, hqc, hv'], hvv'⟩
            | recr _ _ _ _ _ _ _ _ _ _ =>
              obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
              exact ⟨k', v', by simp only [evalConst_eq, hqres, hqc, hv'], hvv'⟩
            | quot kind _ _ =>
              cases kind with
              | ctor =>
                obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
                exact ⟨k', v', by simp only [evalConst_eq, hqres, hqc, hv'], hvv'⟩
              | lift =>
                obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
                exact ⟨k', v', by simp only [evalConst_eq, hqres, hqc, hv'], hvv'⟩
              | _ => cases hc
            | defn kind safety _ _ body =>
              cases kind <;> cases safety <;> try cases hc
              · obtain ⟨j, rfl, hev⟩ := later_eq_ok hc
                obtain ⟨k', v', hev', hvv'⟩ :=
                  (ih j (by omega)).eval ls [] [] body body v .nil (Term.ModeLazifies.refl _) hev
                exact ⟨k' + 1, v',
                  by simp only [evalConst_eq, hqres, hqc, IxCC.Sem.later_succ, hev'], hvv'⟩
              · by_cases hop : p.table.isOpaqueByValue c = true
                · simp only [ite_pos_eq hop] at hc
                  obtain ⟨j, rfl, hev⟩ := later_eq_ok hc
                  obtain ⟨k', v', hev', hvv'⟩ :=
                    (ih j (by omega)).eval ls [] [] body body v .nil (Term.ModeLazifies.refl _) hev
                  exact ⟨k' + 1, v',
                    by simp only [evalConst_eq, hqres, hqc, ← hPQ.isOpaqueByValue c,
                      ite_pos_eq hop, IxCC.Sem.later_succ, hev'], hvv'⟩
                · simp only [ite_neg_eq hop] at hc; cases hc
            | _ => cases hc
          | defn kind safety _ _ hbody =>
            cases kind <;> cases safety <;> try cases hc
            · obtain ⟨j, rfl, hev⟩ := later_eq_ok hc
              obtain ⟨k', v', hev', hvv'⟩ :=
                (ih j (by omega)).eval ls [] [] _ _ v .nil hbody hev
              exact ⟨k' + 1, v',
                by simp only [evalConst_eq, hqres, hqc, IxCC.Sem.later_succ, hev'], hvv'⟩
            · by_cases hop : p.table.isOpaqueByValue c = true
              · simp only [ite_pos_eq hop] at hc
                obtain ⟨j, rfl, hev⟩ := later_eq_ok hc
                obtain ⟨k', v', hev', hvv'⟩ :=
                  (ih j (by omega)).eval ls [] [] _ _ v .nil hbody hev
                exact ⟨k' + 1, v',
                  by simp only [evalConst_eq, hqres, hqc, ← hPQ.isOpaqueByValue c,
                    ite_pos_eq hop, IxCC.Sem.later_succ, hev'], hvv'⟩
              · simp only [ite_neg_eq hop] at hc; cases hc
          | recr _ _ _ _ _ _ _ _ _ _ =>
            obtain ⟨k', v', hv', hvv'⟩ := headValue_forward_of hPQ ih hc
            exact ⟨k', v', by simp only [evalConst_eq, hqres, hqc, hv'], hvv'⟩

private theorem eval_forward_of {ls : Levels} {ρ ρ' : Env} {t t' : Term} {v : Value}
    (hρ : SlotsModeEq p q ρ ρ') (ht : Term.ModeLazifies t t') (he : eval p k ls ρ t = .ok v) :
    ∃ k' v', eval q k' ls ρ' t' = .ok v' ∧ ValModeEq p q v v' := by
  induction ht generalizing ρ ρ' v with
  | var i =>
    rw [eval_var] at he
    cases hget : ρ[i]? with
    | none => rw [hget] at he; cases he
    | some s =>
      rw [hget] at he
      obtain ⟨s', hget', hsSim⟩ := hρ.getElem?_some hget
      obtain ⟨k', v', hf', hvv'⟩ := force_forward_of ih hsSim he
      exact ⟨k', v', by rw [eval_var, hget']; exact hf', hvv'⟩
  | sort u =>
    rw [eval_sort, Result.ok.injEq] at he
    subst he
    exact ⟨0, _, eval_sort q 0 ls ρ' u, .irr ..⟩
  | const c us =>
    rw [eval_const] at he
    obtain ⟨k', v', hc', hvv'⟩ := evalConst_forward_of hPQ ih he
    exact ⟨k', v', by rw [eval_const]; exact hc', hvv'⟩
  | natLit n =>
    rw [eval_natLit, Result.ok.injEq] at he
    subst he
    exact ⟨0, .lit n, eval_natLit q 0 ls ρ' n, .lit n⟩
  | strLit s =>
    rw [eval_strLit, Result.ok.injEq] at he
    subst he
    exact ⟨0, .str s, eval_strLit q 0 ls ρ' s, .str s⟩
  | lam bd hd hbody _ _ =>
    rw [eval_lam, Result.ok.injEq] at he
    subst he
    exact ⟨0, _, eval_lam q 0 ls ρ' bd _ _, .clo bd ls hd hbody hρ⟩
  | pi bd _ _ _ _ =>
    rw [eval_pi, Result.ok.injEq] at he
    subst he
    exact ⟨0, _, eval_pi q 0 ls ρ' bd _ _, .irr ..⟩
  | proj s i _ ihe =>
    rw [eval_proj] at he
    obtain ⟨w, hw, hproj⟩ := result_bind_eq_ok he
    obtain ⟨k', w', hw', hww'⟩ := ihe hρ hw
    obtain ⟨v', hproj', hvv'⟩ := projectField_modeLazifies hPQ hww' hproj
    exact ⟨k', v', by rw [eval_proj, hw', result_bind_ok, hproj'], hvv'⟩
  | letE nonDep m r _ _ _ _ ihv ihb =>
    rw [eval_letE] at he
    by_cases hirr : r.irrAt ls = true
    · simp only [ite_pos_eq hirr] at he
      obtain ⟨k', v', hb', hvv'⟩ := ihb (.cons (.val (.irr ..)) hρ) he
      exact ⟨k', v', by simp only [eval_letE, ite_pos_eq hirr]; exact hb', hvv'⟩
    · simp only [ite_neg_eq hirr] at he
      obtain ⟨x, hx, hb⟩ := result_bind_eq_ok he
      obtain ⟨k₁, x', hx', hxx'⟩ := ihv hρ hx
      obtain ⟨k₂, v', hb', hvv'⟩ := ihb (.cons (.val hxx') hρ) hb
      refine ⟨max k₁ k₂, v', ?_, hvv'⟩
      simp only [eval_letE, ite_neg_eq hirr,
        eval_mono_ok (Nat.le_max_left k₁ k₂) hx', result_bind_ok,
        eval_mono_ok (Nat.le_max_right k₁ k₂) hb']
  | @app f g a b m m' r hm hf ha ihf iha =>
    rw [eval_app] at he
    obtain ⟨fv, hfv, hrest⟩ := result_bind_eq_ok he
    obtain ⟨k₁, fv', hfv', hfvSim⟩ := ihf hρ hfv
    by_cases hirr : r.irrAt ls = true
    · simp only [ite_pos_eq hirr] at hrest
      obtain ⟨k₂, v', happ', hvv'⟩ :=
        apply_forward_of hPQ ih hfvSim (.val (.irr (some a) (some b) ρ ρ' ls ls)) hrest
      refine ⟨max k₁ k₂, v', ?_, hvv'⟩
      simp only [eval_app, eval_mono_ok (Nat.le_max_left k₁ k₂) hfv', result_bind_ok,
        ite_pos_eq hirr, apply_mono_ok (Nat.le_max_right k₁ k₂) happ']
    · simp only [ite_neg_eq hirr] at hrest
      cases m with
      | strict =>
        obtain ⟨x, hx, happ⟩ := result_bind_eq_ok hrest
        obtain ⟨k₂, x', hx', hxx'⟩ := iha hρ hx
        cases m' with
        | strict =>
          obtain ⟨k₃, v', happ', hvv'⟩ := apply_forward_of hPQ ih hfvSim (.val hxx') happ
          refine ⟨max k₁ (max k₂ k₃), v', ?_, hvv'⟩
          simp only [eval_app, eval_mono_ok (Nat.le_max_left k₁ (max k₂ k₃)) hfv', result_bind_ok,
            ite_neg_eq hirr,
            eval_mono_ok (Nat.le_trans (Nat.le_max_left k₂ k₃) (Nat.le_max_right k₁ (max k₂ k₃)))
              hx',
            apply_mono_ok (Nat.le_trans (Nat.le_max_right k₂ k₃) (Nat.le_max_right k₁ (max k₂ k₃)))
              happ']
        | byName =>
          obtain ⟨k₃, v', happ', hvv'⟩ :=
            apply_forward_of hPQ ih hfvSim (.val_name k₂ hx' hxx') happ
          refine ⟨max k₁ k₃, v', ?_, hvv'⟩
          simp only [eval_app, eval_mono_ok (Nat.le_max_left k₁ k₃) hfv', result_bind_ok,
            ite_neg_eq hirr, apply_mono_ok (Nat.le_max_right k₁ k₃) happ']
      | byName =>
        have hm' : m' = .byName := hm rfl
        subst hm'
        obtain ⟨k₂, v', happ', hvv'⟩ := apply_forward_of hPQ ih hfvSim (.name ls ha hρ) hrest
        refine ⟨max k₁ k₂, v', ?_, hvv'⟩
        simp only [eval_app, eval_mono_ok (Nat.le_max_left k₁ k₂) hfv', result_bind_ok,
          ite_neg_eq hirr, apply_mono_ok (Nat.le_max_right k₁ k₂) happ']

end Step

private theorem forwardAt {p q : Program} (hPQ : Program.ModeLazifies p q) :
    ∀ k, ForwardAt p q k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    exact
      { eval := fun _ _ _ _ _ _ hρ ht he => eval_forward_of hPQ ih hρ ht he
        apply := fun _ _ _ _ _ hf hs ha => apply_forward_of hPQ ih hf hs ha
        applyAll := fun _ _ _ _ _ hf hss ha => applyAll_forward_of hPQ ih hf hss ha
        fire := fun _ _ _ _ _ hargs hf => fire_forward_of hPQ ih hargs hf
        force := fun _ _ _ hs hf => force_forward_of ih hs hf
        forceAll := fun _ _ _ hss hf => forceAll_forward_of ih hss hf
        evalConst := fun _ _ _ hc => evalConst_forward_of hPQ ih hc }

/-- **Forward semantic preservation for mode lazification (`eval_modeEq_forward`)**:
changing `.strict` application modes to `.byName` preserves every `.ok` evaluation of `Src.eval`. -/
theorem eval_modeEq_forward {p q : Program} (hPQ : Program.ModeLazifies p q)
    {k : Nat} {ls : Levels} {ρ ρ' : Env} {t t' : Term} {v : Value}
    (hρ : SlotsModeEq p q ρ ρ') (ht : Term.ModeLazifies t t')
    (he : eval p k ls ρ t = .ok v) :
    ∃ k' v', eval q k' ls ρ' t' = .ok v' ∧ ValModeEq p q v v' :=
  (forwardAt hPQ k).eval ls ρ ρ' t t' v hρ ht he

/-- **Forward semantic preservation for `Src.run`** under monotone mode lazification. -/
theorem run_modeEq_forward {p q : Program} (hPQ : Program.ModeLazifies p q)
    {k : Nat} {root : CId} {xs : List Value} {v : Value}
    (hrun : run p k root xs = .ok v) :
    ∃ k' v', run q k' root xs = .ok v' ∧ ValModeEq p q v v' := by
  rw [run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := result_bind_eq_ok hrun
  obtain ⟨k₁, f', hf', hff'⟩ := (forwardAt hPQ k).evalConst [] root f hf
  obtain ⟨k₂, v', happ', hvv'⟩ :=
    (forwardAt hPQ k).applyAll f f' (xs.map .val) (xs.map .val) v hff'
      (SlotsModeEq.refl p q (xs.map .val)) happ
  refine ⟨max k₁ k₂, v', ?_, hvv'⟩
  rw [run_eq, evalConst_mono_ok (Nat.le_max_left ..) hf', result_bind_ok,
    applyAll_mono_ok (Nat.le_max_right ..) happ']

namespace Lazify

/-- **Forward semantic preservation of `Lazify.run`** (`run_lazify_forward`): every `.ok` run of
`p` is preserved by `Lazify.run p keys`, producing a `ValModeEq`-related value. -/
theorem run_lazify_forward (p : Program) (keys : List TermKey)
    {k : Nat} {root : CId} {xs : List Value} {v : Value}
    (hrun : Src.run p k root xs = .ok v) :
    ∃ k' v', Src.run (Lazify.run p keys) k' root xs = .ok v' ∧
      ValModeEq p (Lazify.run p keys) v v' :=
  run_modeEq_forward (run_modeLazifies p keys) hrun

/-- `Lazify.run` preserves every `readbackAll` observation verbatim. -/
theorem run_lazify_forward_readbackAll (p : Program) (keys : List TermKey)
    {k : Nat} {root : CId} {xs : List Value} {v : Value} {o : IxCC.Sem.Obs}
    (hrun : Src.run p k root xs = .ok v) (hrb : readbackAll p v = some o) :
    ∃ k' v', Src.run (Lazify.run p keys) k' root xs = .ok v' ∧
      readbackAll (Lazify.run p keys) v' = some o := by
  obtain ⟨k', v', hrun', hsim⟩ := run_lazify_forward p keys hrun
  exact ⟨k', v', hrun', (hsim.readbackAll_eq (run_modeLazifies p keys)).symm.trans hrb⟩

/-- Exact value preservation on `Nat` literal outcomes. -/
theorem run_lazify_forward_lit (p : Program) (keys : List TermKey)
    {k : Nat} {root : CId} {xs : List Value} {n : Nat}
    (hrun : Src.run p k root xs = .ok (.lit n)) :
    ∃ k', Src.run (Lazify.run p keys) k' root xs = .ok (.lit n) := by
  obtain ⟨k', v', hrun', hsim⟩ := run_lazify_forward p keys hrun
  rw [hsim.lit_eq] at hrun'
  exact ⟨k', hrun'⟩

/-- Exact value preservation on `String` literal outcomes. -/
theorem run_lazify_forward_str (p : Program) (keys : List TermKey)
    {k : Nat} {root : CId} {xs : List Value} {s : String}
    (hrun : Src.run p k root xs = .ok (.str s)) :
    ∃ k', Src.run (Lazify.run p keys) k' root xs = .ok (.str s) := by
  obtain ⟨k', v', hrun', hsim⟩ := run_lazify_forward p keys hrun
  rw [hsim.str_eq] at hrun'
  exact ⟨k', hrun'⟩

/-- Exact value preservation on nullary parameter-less constructor outcomes (e.g. `Bool`/enums). -/
theorem run_lazify_forward_nullary (p : Program) (keys : List TermKey)
    {k : Nat} {root : CId} {xs : List Value} {c : CId} {ls : Levels}
    (hrun : Src.run p k root xs = .ok (.con c ls [] [])) :
    ∃ k', Src.run (Lazify.run p keys) k' root xs = .ok (.con c ls [] []) := by
  obtain ⟨k', v', hrun', hsim⟩ := run_lazify_forward p keys hrun
  rw [hsim.nullary_con_eq] at hrun'
  exact ⟨k', hrun'⟩

end Lazify

end Forward

/-! ## Backward simulation and refinement for mode lazification (`S2-1`) -/

section Backward

open IxCC.Sem (Result Behaviour ClockMono Sim Resource later behaviour)

private theorem result_ofOption_ne_resource {α : Type} (o : Option α) (fl : Resource) :
    Result.ofOption o ≠ .resource fl := by
  cases o <;> simp [Result.ofOption]

private theorem result_bind_ne_resource {α β : Type} {r : Result α} {f : α → Result β}
    {fl : Resource} (hr : r ≠ .resource fl) (hf : ∀ a, f a ≠ .resource fl) :
    r.bind f ≠ .resource fl := by
  cases r with
  | ok a => exact hf a
  | timeout | trap | stuck => simp [Result.bind]
  | resource fl' =>
    intro h
    simp only [Result.bind, Result.resource.injEq] at h
    exact hr (congrArg Result.resource h)

private theorem later_ne_resource {α : Type} {k : Nat} {f : Nat → Result α} {fl : Resource}
    (hf : ∀ j < k, f j ≠ .resource fl) : later k f ≠ .resource fl := by
  cases k with
  | zero => simp [later]
  | succ j => exact hf j (Nat.lt_succ_self j)

private theorem boolValue_ne_resource (p : Program) (b : Bool) (fl : Resource) :
    p.boolValue b ≠ .resource fl := by
  unfold Program.boolValue
  cases (if b then p.known.boolTrue else p.known.boolFalse) <;> simp

private theorem projectField_ne_resource (p : Program) (s i : Nat) (v : Value) (fl : Resource) :
    p.projectField s i v ≠ .resource fl := by
  unfold Program.projectField
  repeat' split
  all_goals first | exact result_ofOption_ne_resource _ fl | simp

private theorem ctorResult_ne_resource (p : Program) (c : CId) (ls : Levels) (ps : List Slot)
    (fs : List Value) (fl : Resource) : ctorResult p c ls ps fs ≠ .resource fl := by
  unfold ctorResult
  split
  · simp
  · split
    · split <;> simp
    · simp

private theorem primValue_ne_resource (p : Program) (op : PrimOp) (vs : List Value)
    (fl : Resource) : primValue p op vs ≠ .resource fl := by
  unfold primValue
  split
  · split
    · simp
    · exact boolValue_ne_resource p _ fl
    · simp
  · simp

private theorem wordResult_ne_resource (p : Program) (r : WordResult) (fl : Resource) :
    p.wordResult r ≠ .resource fl := by
  cases r with
  | word _ _ => exact result_ofOption_ne_resource _ fl
  | nat _ => simp [Program.wordResult]
  | dec _ => simp [Program.wordResult]

private theorem wordValue_ne_resource (p : Program) (w : Width) (op : WordOp) (vs : List Value)
    (fl : Resource) : p.wordValue w op vs ≠ .resource fl := by
  unfold Program.wordValue
  split
  · split
    · simp
    · dsimp only
      split
      · exact wordResult_ne_resource p _ fl
      · simp
  · split
    · simp
    · split
      · exact wordResult_ne_resource p _ fl
      · simp
  · split
    · simp
    · split
      · split
        · exact wordResult_ne_resource p _ fl
        · simp
      · simp
  · simp

private theorem natRepValue_ne_resource (p : Program) (op : ArrayOp) (ls : Levels)
    (vs : List Value) (fl : Resource) : p.natRepValue op ls vs ≠ .resource fl := by
  unfold Program.natRepValue
  repeat' (first | exact result_ofOption_ne_resource _ fl | (intro h; cases h) | split)

private theorem arrayValue_ne_resource (p : Program) (op : ArrayOp) (ls : Levels) (sα : Slot)
    (vs : List Value) (fl : Resource) : p.arrayValue op ls sα vs ≠ .resource fl := by
  unfold Program.arrayValue
  split
  · exact natRepValue_ne_resource p op ls vs fl
  · split
    · simp
    · split <;> first
        | exact result_ofOption_ne_resource _ fl
        | (split <;> first | exact result_ofOption_ne_resource _ fl | (split <;> simp) | simp)
        | simp

private theorem limbValue_ne_resource (p : Program) (op : LimbOp) (vs : List Value)
    (fl : Resource) : p.limbValue op vs ≠ .resource fl := by
  unfold Program.limbValue
  split
  · split
    · simp
    · split
      · exact result_ofOption_ne_resource _ fl
      · simp
  · split
    · simp
    · split
      · exact result_ofOption_ne_resource _ fl
      · simp
  · dsimp only
    split
    · split
      · split
        · exact result_ofOption_ne_resource _ fl
        · simp
      · simp
    · split
      · split
        · exact result_ofOption_ne_resource _ fl
        · simp
      · simp
    · split
      · split
        · exact result_ofOption_ne_resource _ fl
        · simp
      · simp
    · simp
  · simp

private structure NoResourceAt (p : Program) (k : Nat) : Prop where
  eval : ∀ ls ρ t fl, eval p k ls ρ t ≠ .resource fl
  apply : ∀ f s fl, apply p k f s ≠ .resource fl
  applyAll : ∀ f ss fl, applyAll p k f ss ≠ .resource fl
  fire : ∀ h ls args fl, fire p k h ls args ≠ .resource fl
  force : ∀ s fl, force p k s ≠ .resource fl
  forceAll : ∀ ss fl, forceAll p k ss ≠ .resource fl
  evalConst : ∀ ls c fl, evalConst p k ls c ≠ .resource fl

private theorem noResourceAt (p : Program) : ∀ k, NoResourceAt p k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    have hforce : ∀ s fl, force p k s ≠ .resource fl := fun s fl => by
      cases s with
      | val v => rw [force_val]; simp
      | name t ρ ls =>
        rw [force_name]
        exact later_ne_resource fun j hj => (ih j hj).eval ls ρ t fl
    have hforceAll : ∀ ss fl, forceAll p k ss ≠ .resource fl := by
      intro ss
      induction ss with
      | nil => intro fl; rw [forceAll_nil]; simp
      | cons s rest ihs =>
        intro fl
        rw [forceAll_cons]
        exact result_bind_ne_resource (hforce s fl) fun _ =>
          result_bind_ne_resource (ihs fl) fun _ => by simp
    have hrecChosen : ∀ j (hj : j < k) ls kind ind np maj idx args fl,
        recChosen p j ls kind ind np maj idx args ≠ .resource fl := by
      intro j hj ls kind ind np maj idx args fl
      cases kind with
      | empty => simp [recChosen]
      | ordinary =>
        simp only [recChosen]
        exact result_bind_ne_resource ((ih j hj).force _ fl) fun _ =>
          result_ofOption_ne_resource _ fl
      | subsingleton _ _ => simp [recChosen]
    have hfire : ∀ h ls args fl, fire p k h ls args ≠ .resource fl := fun h ls args fl => by
      cases h with
      | ctor c =>
        rw [fire_ctor]
        cases p.decl? c with
        | none => simp
        | some d =>
          cases d with
          | ctor _ _ _ _ np _ _ =>
            exact result_bind_ne_resource (hforceAll _ fl) fun fs =>
              ctorResult_ne_resource p c ls _ fs fl
          | _ => simp
      | quotMk c =>
        rw [fire_quotMk]
        match args with
        | [_, _, a] => exact result_bind_ne_resource (hforce a fl) fun _ => by simp
        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp
      | quotLift c =>
        rw [fire_quotLift]
        refine later_ne_resource fun j hj => ?_
        match args with
        | [_, _, _, f, _, q] =>
          refine result_bind_ne_resource ((ih j hj).force q fl) fun qv => ?_
          match qv with
          | .con c' _ _ [a] =>
            dsimp only
            split
            · exact result_bind_ne_resource ((ih j hj).force f fl) fun fv =>
                (ih j hj).apply fv (.val a) fl
            · simp
          | .con _ _ _ [] | .con _ _ _ (_ :: _ :: _) | .lit _ | .str _ | .clo .. | .pap ..
          | .irr .. => simp
        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
        | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp
      | recr r =>
        rw [fire_recr]
        refine later_ne_resource fun j hj => ?_
        cases p.decl? r with
        | none => simp
        | some d =>
          cases d with
          | recr _ _ _ np nmot nmin ni ind rules _ =>
            cases (p.table.recKindOf r).map (·.atLevels ls) with
            | none => simp
            | some kind =>
              refine result_bind_ne_resource (hrecChosen j hj ls kind ind np _ _ args fl) fun pr => ?_
              dsimp only
              cases rules[pr.1]? with
              | none => simp
              | some rule =>
                dsimp only
                cases peelLams _ rule.rhs with
                | none => simp
                | some body => exact (ih j hj).eval ls _ body fl
          | _ => cases (p.table.recKindOf r).map (·.atLevels ls) <;> simp
      | cases c =>
        rw [fire_cases]
        refine later_ne_resource fun j hj => ?_
        cases p.table.resolveOf c with
        | none => simp
        | some res =>
          cases res with
          | case r =>
            dsimp only
            cases p.decl? r with
            | none => simp
            | some d =>
              cases d with
              | recr _ _ _ np _ _ ni ind _ _ =>
                cases (p.table.recKindOf r).map (·.atLevels ls) with
                | none => simp
                | some kind =>
                  refine result_bind_ne_resource (hrecChosen j hj ls kind ind np _ _ args fl)
                    fun pr => ?_
                  exact result_bind_ne_resource ((ih j hj).force _ fl) fun minor =>
                    (ih j hj).applyAll minor pr.2 fl
              | _ => cases (p.table.recKindOf r).map (·.atLevels ls) <;> simp
          | _ => simp
      | prim op =>
        rw [fire_prim]
        exact result_bind_ne_resource (hforceAll args fl) fun vs =>
          primValue_ne_resource p op vs fl
      | word w op =>
        rw [fire_word]
        cases Program.wordForceSlots w op args with
        | none => simp
        | some toForce =>
          exact result_bind_ne_resource (hforceAll toForce fl) fun vs =>
            wordValue_ne_resource p w op vs fl
      | array op =>
        rw [fire_array]
        cases Program.arrayForceSlots op args with
        | none => simp
        | some pr =>
          exact result_bind_ne_resource (hforceAll pr.2 fl) fun vs =>
            arrayValue_ne_resource p op ls pr.1 vs fl
      | limb op =>
        rw [fire_limb]
        cases Program.limbForceSlots op args with
        | none => simp
        | some toForce =>
          exact result_bind_ne_resource (hforceAll toForce fl) fun vs =>
            limbValue_ne_resource p op vs fl
    have hhead : ∀ ls h fl, headValue p k ls h ≠ .resource fl := fun ls h fl => by
      rw [headValue_eq]
      split
      · exact hfire h ls [] fl
      · simp
    have happly : ∀ f s fl, apply p k f s ≠ .resource fl := fun f s fl => by
      cases f with
      | clo b d body ρ ls =>
        rw [apply_clo]
        split
        · exact later_ne_resource fun j hj => (ih j hj).eval ls (s :: ρ) body fl
        · simp
      | pap h ls args =>
        rw [apply_pap]
        split
        · exact hfire h ls _ fl
        · split <;> simp
      | _ =>
        rw [apply_other p k _ s (by intros; nofun) (by intros; nofun)]
        simp
    have happlyAll : ∀ f ss fl, applyAll p k f ss ≠ .resource fl := by
      intro f ss
      induction ss generalizing f with
      | nil => intro fl; rw [applyAll_nil]; simp
      | cons s rest ihs =>
        intro fl
        rw [applyAll_cons]
        exact result_bind_ne_resource (happly f s fl) fun v => ihs v fl
    have hevalConst : ∀ ls c fl, evalConst p k ls c ≠ .resource fl := fun ls c fl => by
      rw [evalConst_eq]
      cases p.table.resolveOf c with
      | some res =>
        cases res with
        | prim op => exact hhead ls _ fl
        | word w op _ => exact hhead ls _ fl
        | array op _ => exact hhead ls _ fl
        | limb op _ => exact hhead ls _ fl
        | case _ => exact hhead ls _ fl
        | csimp g vs _ => exact later_ne_resource fun j hj => (ih j hj).eval ls [] (.const g vs) fl
        | eqn _ body => exact later_ne_resource fun j hj => (ih j hj).eval ls [] body fl
      | none =>
        dsimp only
        cases p.decl? c with
        | none => simp
        | some d =>
          cases d with
          | ctor _ _ _ _ _ _ _ => exact hhead ls _ fl
          | recr _ _ _ _ _ _ _ _ _ _ => exact hhead ls _ fl
          | quot kind _ _ =>
            cases kind with
            | ctor => exact hhead ls _ fl
            | lift => exact hhead ls _ fl
            | _ => simp
          | defn kind safety _ _ v =>
            cases kind <;> cases safety <;> try simp
            · exact later_ne_resource fun j hj => (ih j hj).eval ls [] v fl
            · split
              · exact later_ne_resource fun j hj => (ih j hj).eval ls [] v fl
              · simp
          | _ => simp
    have heval : ∀ ls ρ t fl, eval p k ls ρ t ≠ .resource fl := by
      intro ls ρ t
      induction t generalizing ρ with
      | var i =>
        intro fl; rw [eval_var]
        cases ρ[i]? with
        | none => simp
        | some s => exact hforce s fl
      | sort _ => intro fl; rw [eval_sort]; simp
      | pi _ _ _ _ _ => intro fl; rw [eval_pi]; simp
      | natLit _ => intro fl; rw [eval_natLit]; simp
      | strLit _ => intro fl; rw [eval_strLit]; simp
      | lam _ _ _ _ _ => intro fl; rw [eval_lam]; simp
      | const c us => intro fl; rw [eval_const]; exact hevalConst _ c fl
      | proj s i e ihe =>
        intro fl; rw [eval_proj]
        exact result_bind_ne_resource (ihe ρ fl) fun v => projectField_ne_resource p s i v fl
      | letE _ _ _ _ v body _ ihv ihb =>
        intro fl; rw [eval_letE]
        split
        · exact ihb _ fl
        · exact result_bind_ne_resource (ihv ρ fl) fun x => ihb (.val x :: ρ) fl
      | app f a m r ihf iha =>
        intro fl; rw [eval_app]
        refine result_bind_ne_resource (ihf ρ fl) fun fv => ?_
        split
        · exact happly fv _ fl
        · cases m with
          | strict => exact result_bind_ne_resource (iha ρ fl) fun x => happly fv (.val x) fl
          | byName => exact happly fv _ fl
    exact ⟨heval, happly, happlyAll, hfire, hforce, hforceAll, hevalConst⟩

/-- `Src.eval` never produces a `.resource` failure. -/
theorem eval_ne_resource (p : Program) (k : Nat) (ls : Levels) (ρ : Env) (t : Term)
    (fl : Resource) : eval p k ls ρ t ≠ .resource fl :=
  (noResourceAt p k).eval ls ρ t fl

/-- `Src.run` never produces a `.resource` failure. -/
theorem run_ne_resource (p : Program) (k : Nat) (root : CId) (xs : List Value)
    (fl : Resource) : run p k root xs ≠ .resource fl := by
  rw [run_eq]
  exact result_bind_ne_resource ((noResourceAt p k).evalConst [] root fl) fun f =>
    (noResourceAt p k).applyAll f (xs.map .val) fl

private theorem eval_ok_unique {q : Program} {k₁ k₂ : Nat} {ls : Levels} {ρ : Env} {t : Term}
    {v₁ v₂ : Value} (h₁ : eval q k₁ ls ρ t = .ok v₁) (h₂ : eval q k₂ ls ρ t = .ok v₂) :
    v₁ = v₂ := by
  have heq := (eval_mono q ls ρ t).eq_of_ne_timeout (k := k₁) (k' := k₂)
    (by rw [h₁]; simp) (by rw [h₂]; simp)
  rw [h₁, h₂] at heq
  exact Result.ok.inj heq

private theorem run_ok_unique {q : Program} {k₁ k₂ : Nat} {root : CId} {xs : List Value}
    {v₁ v₂ : Value} (h₁ : run q k₁ root xs = .ok v₁) (h₂ : run q k₂ root xs = .ok v₂) :
    v₁ = v₂ := by
  have heq := (run_mono q root xs).eq_of_ne_timeout (k := k₁) (k' := k₂)
    (by rw [h₁]; simp) (by rw [h₂]; simp)
  rw [h₁, h₂] at heq
  exact Result.ok.inj heq

/-- **Term-level backward agreement on terminating inputs (`eval_modeEq_backward_of_terminates`)**:
when both the pre-lazify term `t` and its lazified counterpart `t'` terminate, their values are
`ValModeEq`-related and agree on every `readback` (including `readbackAll`). -/
theorem eval_modeEq_backward_of_terminates {p q : Program} (hPQ : Program.ModeLazifies p q)
    {k k' : Nat} {ls : Levels} {ρ ρ' : Env} {t t' : Term} {v v' : Value}
    (hρ : SlotsModeEq p q ρ ρ') (ht : Term.ModeLazifies t t')
    (he : eval p k ls ρ t = .ok v) (he' : eval q k' ls ρ' t' = .ok v') :
    ValModeEq p q v v' ∧ ∀ keep, readback p keep v = readback q keep v' := by
  obtain ⟨k'', v'', he'', hsim⟩ := eval_modeEq_forward hPQ hρ ht he
  have hvEq : v'' = v' := eval_ok_unique he'' he'
  subst hvEq
  exact ⟨hsim, fun keep => hsim.readback_eq hPQ keep⟩

/-- **Term-level backward simulation (`eval_modeEq_backward`)**:
if the lazified term `t'` evaluates to `.ok v'`, then the pre-lazify term `t` either evaluates to a
`ValModeEq`-related value `v` (with identical `readback` for every `keep`), or gets stuck, traps,
or diverges (e.g. on an unused strict argument that lazification suspended). -/
theorem eval_modeEq_backward {p q : Program} (hPQ : Program.ModeLazifies p q)
    {k' : Nat} {ls : Levels} {ρ ρ' : Env} {t t' : Term} {v' : Value}
    (hρ : SlotsModeEq p q ρ ρ') (ht : Term.ModeLazifies t t')
    (he' : eval q k' ls ρ' t' = .ok v') :
    (∃ k v, eval p k ls ρ t = .ok v ∧ ValModeEq p q v v' ∧
      ∀ keep, readback p keep v = readback q keep v') ∨
    (∃ k, eval p k ls ρ t = .stuck) ∨
    (∃ k, eval p k ls ρ t = .trap) ∨
    (∀ k, eval p k ls ρ t = .timeout) := by
  by_cases hex : ∃ k, eval p k ls ρ t ≠ .timeout
  · obtain ⟨k, hk⟩ := hex
    cases he : eval p k ls ρ t with
    | ok v =>
      obtain ⟨hsim, hrb⟩ := eval_modeEq_backward_of_terminates hPQ hρ ht he he'
      exact .inl ⟨k, v, he, hsim, hrb⟩
    | stuck => exact .inr (.inl ⟨k, he⟩)
    | trap => exact .inr (.inr (.inl ⟨k, he⟩))
    | timeout => exact absurd he hk
    | resource fl => exact absurd he (eval_ne_resource p k ls ρ t fl)
  · exact .inr (.inr (.inr fun k => Classical.byContradiction fun hk => hex ⟨k, hk⟩))

/-- **Program-level backward agreement on terminating inputs (`run_modeEq_backward_of_terminates`)**:
when both `p` and its lazified counterpart `q` terminate on `(root, xs)`, their results are
`ValModeEq`-related and agree on `readbackAll` (and every `readback`). -/
theorem run_modeEq_backward_of_terminates {p q : Program} (hPQ : Program.ModeLazifies p q)
    {k k' : Nat} {root : CId} {xs : List Value} {v v' : Value}
    (hrun : run p k root xs = .ok v) (hrun' : run q k' root xs = .ok v') :
    ValModeEq p q v v' ∧ readbackAll p v = readbackAll q v' ∧
      ∀ keep, readback p keep v = readback q keep v' := by
  obtain ⟨k'', v'', hrun'', hsim⟩ := run_modeEq_forward hPQ hrun
  have hvEq : v'' = v' := run_ok_unique hrun'' hrun'
  subst hvEq
  exact ⟨hsim, hsim.readbackAll_eq hPQ, fun keep => hsim.readback_eq hPQ keep⟩

/-- **Program-level backward simulation (`run_modeEq_backward`)**:
if `run q k' root xs = .ok v'` in a lazified program `q`, then `run p` either terminates with a
`ValModeEq`-related value (same `readbackAll`), or gets stuck, traps, or diverges (e.g. on an
unused strict argument). -/
theorem run_modeEq_backward {p q : Program} (hPQ : Program.ModeLazifies p q)
    {k' : Nat} {root : CId} {xs : List Value} {v' : Value}
    (hrun' : run q k' root xs = .ok v') :
    (∃ k v, run p k root xs = .ok v ∧ ValModeEq p q v v' ∧
      readbackAll p v = readbackAll q v') ∨
    (∃ k, run p k root xs = .stuck) ∨
    (∃ k, run p k root xs = .trap) ∨
    (∀ k, run p k root xs = .timeout) := by
  by_cases hex : ∃ k, run p k root xs ≠ .timeout
  · obtain ⟨k, hk⟩ := hex
    cases hr : run p k root xs with
    | ok v =>
      obtain ⟨hsim, hrb, _⟩ := run_modeEq_backward_of_terminates hPQ hr hrun'
      exact .inl ⟨k, v, hr, hsim, hrb⟩
    | stuck => exact .inr (.inl ⟨k, hr⟩)
    | trap => exact .inr (.inr (.inl ⟨k, hr⟩))
    | timeout => exact absurd hr hk
    | resource fl => exact absurd hr (run_ne_resource p k root xs fl)
  · exact .inr (.inr (.inr fun k => Classical.byContradiction fun hk => hex ⟨k, hk⟩))

/-- Input predicate for exact `Sem.Sim` / `Behaviour.Refines` under strict-to-byName lazification:
the pre-lazify program `p` either terminates or gets stuck on `(root, xs)` (ruling out unused
strict arguments that diverge or trap in `p` while being skipped by `.byName` in `q`). -/
def TerminatesOrStuck (p : Program) (root : CId) (xs : List Value) : Prop :=
  (∃ k v, run p k root xs = .ok v) ∨ (∃ k, run p k root xs = .stuck)

/-- **Clocked simulation (`Sem.Sim`) for monotone mode lazification** on every input where `p`
terminates or gets stuck. -/
theorem run_modeEq_sim {p q : Program} (hPQ : Program.ModeLazifies p q)
    {root : CId} {xs : List Value} (htos : TerminatesOrStuck p root xs) :
    ∃ f : Nat → Nat,
      Sim (ValModeEq p q) f (fun k => run p k root xs) (fun k => run q k root xs) := by
  rcases htos with ⟨k₀, v₀, hok⟩ | ⟨k₀, hst⟩
  · refine ⟨fun _ => k₀, ?_, ?_⟩
    · intro k hk
      have heq : run p k root xs = .ok v₀ := by
        have h := (run_mono p root xs).eq_of_ne_timeout (k := k) (k' := k₀) hk (by rw [hok]; simp)
        exact h.trans hok
      rw [heq]
      obtain ⟨k', v', hrun', hsim⟩ := run_modeEq_forward hPQ hok
      exact ⟨k', by rw [hrun']; exact .ok hsim⟩
    · intro _ ht
      rw [hok] at ht
      cases ht
  · refine ⟨fun _ => k₀, ?_, ?_⟩
    · intro k hk
      have heq : run p k root xs = .stuck := by
        have h := (run_mono p root xs).eq_of_ne_timeout (k := k) (k' := k₀) hk (by rw [hst]; simp)
        exact h.trans hst
      rw [heq]
      exact ⟨0, .stuck⟩
    · intro _ ht
      rw [hst] at ht
      cases ht

/-- **Behaviour refinement (`Sem.Behaviour.Refines`) for monotone mode lazification** on every
input where `p` terminates or gets stuck. -/
theorem run_modeEq_refines {p q : Program} (hPQ : Program.ModeLazifies p q)
    {root : CId} {xs : List Value} (htos : TerminatesOrStuck p root xs) :
    Behaviour.Refines (ValModeEq p q)
      (behaviour fun k => run p k root xs)
      (behaviour fun k => run q k root xs) := by
  obtain ⟨_, hsim⟩ := run_modeEq_sim hPQ htos
  exact hsim.refines (run_mono p root xs) (run_mono q root xs)

/-- **Observable behaviour refinement (`Sem.Behaviour.Refines Eq`)** for any observation functions
`obs₁, obs₂` agreeing on `ValModeEq` values. -/
theorem run_modeEq_refines_obs {p q : Program} (hPQ : Program.ModeLazifies p q)
    {root : CId} {xs : List Value} {α : Type} {obs₁ obs₂ : Value → α}
    (hobs : ∀ v v', ValModeEq p q v v' → obs₁ v = obs₂ v')
    (htos : TerminatesOrStuck p root xs) :
    Behaviour.Refines Eq
      (behaviour fun k => (run p k root xs).map obs₁)
      (behaviour fun k => (run q k root xs).map obs₂) := by
  obtain ⟨f, hsim⟩ := run_modeEq_sim hPQ htos
  have hsimObs : Sim Eq f (fun k => (run p k root xs).map obs₁)
      (fun k => (run q k root xs).map obs₂) :=
    { forward := fun k hk => by
        have hk' : run p k root xs ≠ .timeout := fun h =>
          hk (by simp [h, Result.map, Result.bind])
        obtain ⟨k', hr⟩ := hsim.forward k hk'
        refine ⟨k', ?_⟩
        generalize run p k root xs = r₁ at hr hk'
        generalize run q k' root xs = r₂ at hr
        cases hr with
        | ok hv => exact .ok (hobs _ _ hv)
        | timeout => exact absurd rfl hk'
        | trap => exact .trap
        | stuck => exact .stuck
        | resource fl => exact .resource fl
      timeout := fun k ht => by
        have ht' : run p (f k) root xs = .timeout := by
          cases h : run p (f k) root xs <;> simp_all [Result.map, Result.bind]
        rcases hsim.timeout k ht' with h | ⟨fl, h⟩
        · exact .inl (by simp [h, Result.map, Result.bind])
        · exact .inr ⟨fl, by simp [h, Result.map, Result.bind]⟩ }
  have hmapMono : ∀ {τ υ : Type} (c : Nat → Result τ) (_ : ClockMono c) (g : τ → υ),
      ClockMono (fun k => (c k).map g) := fun c hm g k k' hle hne => by
    have hne' : c k ≠ .timeout := fun h => hne (by simp [h, Result.map, Result.bind])
    dsimp only
    rw [hm hle hne']
  exact hsimObs.refines
    (hmapMono _ (run_mono p root xs) obs₁)
    (hmapMono _ (run_mono q root xs) obs₂)

namespace Lazify

/-- **Backward agreement of `Lazify.run` on terminating inputs**: if both `p` and
`Lazify.run p keys` terminate on `(root, xs)`, their results are `ValModeEq`-related and agree
on `readbackAll` (and every `readback`). -/
theorem run_lazify_backward_of_terminates (p : Program) (keys : List TermKey)
    {k k' : Nat} {root : CId} {xs : List Value} {v v' : Value}
    (hrun : Src.run p k root xs = .ok v)
    (hrun' : Src.run (Lazify.run p keys) k' root xs = .ok v') :
    ValModeEq p (Lazify.run p keys) v v' ∧
      readbackAll p v = readbackAll (Lazify.run p keys) v' ∧
      ∀ keep, readback p keep v = readback (Lazify.run p keys) keep v' :=
  run_modeEq_backward_of_terminates (run_modeLazifies p keys) hrun hrun'

/-- **Backward simulation of `Lazify.run`**: if `Lazify.run p keys` returns `.ok v'`, then `p`
either returns a `ValModeEq`-related value with equal `readbackAll`, or gets stuck, traps, or
diverges (e.g. on an unused strict argument). -/
theorem run_lazify_backward (p : Program) (keys : List TermKey)
    {k' : Nat} {root : CId} {xs : List Value} {v' : Value}
    (hrun' : Src.run (Lazify.run p keys) k' root xs = .ok v') :
    (∃ k v, Src.run p k root xs = .ok v ∧
      ValModeEq p (Lazify.run p keys) v v' ∧
      readbackAll p v = readbackAll (Lazify.run p keys) v') ∨
    (∃ k, Src.run p k root xs = .stuck) ∨
    (∃ k, Src.run p k root xs = .trap) ∨
    (∀ k, Src.run p k root xs = .timeout) :=
  run_modeEq_backward (run_modeLazifies p keys) hrun'

/-- **Clocked simulation (`Sem.Sim`) of `Lazify.run`** on inputs where `p` terminates or gets
stuck. -/
theorem run_lazify_sim (p : Program) (keys : List TermKey)
    {root : CId} {xs : List Value} (htos : TerminatesOrStuck p root xs) :
    ∃ f : Nat → Nat,
      Sim (ValModeEq p (Lazify.run p keys)) f
        (fun k => Src.run p k root xs)
        (fun k => Src.run (Lazify.run p keys) k root xs) :=
  run_modeEq_sim (run_modeLazifies p keys) htos

/-- **Behaviour refinement (`Sem.Behaviour.Refines`) of `Lazify.run`** on inputs where `p`
terminates or gets stuck. -/
theorem run_lazify_refines (p : Program) (keys : List TermKey)
    {root : CId} {xs : List Value} (htos : TerminatesOrStuck p root xs) :
    Behaviour.Refines (ValModeEq p (Lazify.run p keys))
      (behaviour fun k => Src.run p k root xs)
      (behaviour fun k => Src.run (Lazify.run p keys) k root xs) :=
  run_modeEq_refines (run_modeLazifies p keys) htos

/-- Alias for `run_lazify_refines` (`S2-1`). -/
abbrev run_refines := @run_lazify_refines

/-- **Observable behaviour refinement (`Sem.Behaviour.Refines Eq`) of `Lazify.run`** for any
`readback` field-retention predicate `keep` (in particular `readbackAll`). -/
theorem run_lazify_refines_obs (p : Program) (keys : List TermKey)
    (keep : CId → Levels → Nat → Bool) {root : CId} {xs : List Value}
    (htos : TerminatesOrStuck p root xs) :
    Behaviour.Refines Eq
      (behaviour fun k => (Src.run p k root xs).map (readback p keep))
      (behaviour fun k => (Src.run (Lazify.run p keys) k root xs).map (readback (Lazify.run p keys) keep)) :=
  run_modeEq_refines_obs (run_modeLazifies p keys)
    (fun _ _ h => h.readback_eq (run_modeLazifies p keys) keep) htos

/-- **Observable behaviour refinement (`Sem.Behaviour.Refines Eq`) of `Lazify.run`** under
`readbackAll`. -/
theorem run_lazify_refines_readbackAll (p : Program) (keys : List TermKey)
    {root : CId} {xs : List Value} (htos : TerminatesOrStuck p root xs) :
    Behaviour.Refines Eq
      (behaviour fun k => (Src.run p k root xs).map (readbackAll p))
      (behaviour fun k => (Src.run (Lazify.run p keys) k root xs).map (readbackAll (Lazify.run p keys))) :=
  run_lazify_refines_obs p keys (fun _ _ _ => true) htos

end Lazify

end Backward

end IxCC.Src
