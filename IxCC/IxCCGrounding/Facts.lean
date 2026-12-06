import IxCCGrounding.Direct.Check
import IxCCGrounding.RecSelfFacts

/-!
# The checked facts the theorems consume (`IxCCGrounding.Facts`)

The recursor clause `RecFacts` and the two structures that carry it, `Faith` (the faithfulness
clauses over `RecFacts`) and `GroundFacts` (every decidable fact the root theorem consumes), with
the lemmas that the facts as earlier parts landed them imply today's. Everything they are built
from (`RecClass`, `recClassB`, `RecStored`, the bases, `FaithWith`, `GroundFactsWith`, `NatBasis`,
`CaseFacts`) is in `IxCCGrounding.Syntax`; this module comes after the decided direct route
(`IxCCGrounding.Direct.Check`), so a recursor fact may read it. Denotes-free, like both. Also the
decided facts of the canonicity-free family: `NoCanon` (`noCanonB`), and `LitDefs` (`litDefsB`), the
premise under which #678's `lit_ops` gives the `Nat` accelerations (`IxCCGrounding.Adapt678`).
-/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Value Slot Term CId Program Levels)

/-- The profiles of the level parameters `lps` at which the datum `pw` does not hold (G3, part E:
where a recursor's major premise's binder is in the graph regime). -/
def recProfiles (lps : List Nat) (pw : PropWhen) : List IxCC.Src.Profile :=
  (profiles lps.length).filter fun prof => pwAt lps prof pw == some false

/-- **The rule bodies' sites, typed by the direct route** (G3, part E): the recursor's major
premise's binder datum names only its level parameters, and at every profile where that datum does
not hold the direct route refuses no application site of any rule, walked over the whole
right-hand side from the empty context (`termRefused`, at the fuel every run term gets). Why only
there: every binder datum of a recursor whose motive lands in `Sort u`, the major premise's and the
minor premises' field binders' included, says "a proposition where `u = 0`" (the datum says when
the *function* is a proof), so at `u = 0` a rule body's site `mⱼ f` is in regime `0`; `fire` is
reached through a graph-regime site at the major premise (`LastSiteOk`), which excludes those
profiles (`last_regime`). The walk is fuel-bounded; a fuel exhaustion refuses a site, it never
accepts one. -/
def RecSites (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat) (r : CId) :
    Prop :=
  ∃ (sf kk : Bool) (lvls np nmot nmin ni : Nat) (ind : CId) (rules : List IxCC.Src.Rule)
    (ty : Term) (cvr : ConstantVal .anon) (mI rP : Nat) (krules : List (RecRule .anon))
    (dom body : KExpr) (m : BinderMeta),
    p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) ∧
    env.find? (κ r) = some (.recInfo cvr mI rP krules) ∧ piBody mI cvr.type = .forallE dom body m ∧
    m.pw.paramsDefined (lpsOf r) = true ∧
    ∀ (j : Nat) (rl : IxCC.Src.Rule) (krl : RecRule .anon), rules[j]? = some rl →
      krules[j]? = some krl →
      termRefused (KTab.of env) (lpsOf r) directFuel (recProfiles (lpsOf r) m.pw) [] rl.rhs krl.rhs
        [] = []

/-- **The recursors of `S`, checked** (replacing `NoRecr`): each is in an admitted class, has the
checked shape, and where it is `Eq.rec` the bases of `Eq.refl`, `Eq` and `Eq.rec` hold. Vacuous
when `S` has no recursor (`recFacts_of_noRecr`). -/
structure RecFacts (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) : Prop where
  cls : ∀ r, S r → ∀ sf kk lvls np nmot nmin ni ind rules ty,
    p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) →
    ∃ k, recClassB p env κ r = some k ∧ k ∈ admittedClasses
  stored : ∀ r, S r → ∀ sf kk lvls np nmot nmin ni ind rules ty,
    p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) → RecStored p env κ lpsOf r
  eqRefl : ∀ r, S r → recClassB p env κ r = some .eqRec → EqReflBasis env
  /-- where it is `Eq.rec`, `Eq` and `Eq.rec` are stored as F3 there reads them (G3, part C) -/
  eqRec : ∀ r, S r → recClassB p env κ r = some .eqRec → EqBasis env ∧ EqRecBasis env
  /-- where it is flat, its rules' telescopes, the program side and its rules' constructors as ι
  reads them (G3, part D) -/
  flat : ∀ r, S r → recClassB p env κ r = some .flat →
    RecTele env (κ r) ∧ RecProg p κ S r ∧ RecCtorsRaw p env κ r
  /-- where it is of class `noParams`, the flat facts, its rules' fields, its rule bodies, and its rule
  bodies' sites typed by the direct route (G3, part E) -/
  noParams : ∀ r, S r → recClassB p env κ r = some .noParams →
    RecTele env (κ r) ∧ RecProg p κ S r ∧ RecCtorsRaw p env κ r ∧ RecFields env (κ r) ∧
      RecBodies p env κ lpsOf r ∧ RecSites p env κ lpsOf r
  /-- where it is of class `ordinary` (W-c), the flat facts, its rules as ι with parameters reads
  them (`RecOrdRules`), its rule bodies with self-calls (`RecBodiesSelf`), and its rule bodies'
  sites typed by the direct route -/
  ordinary : ∀ r, S r → recClassB p env κ r = some .ordinary →
    RecTele env (κ r) ∧ RecProg p κ S r ∧ RecCtorsRaw p env κ r ∧ RecOrdRules env (κ r) ∧
      RecBodiesSelf p env κ lpsOf r ∧ RecSites p env κ lpsOf r
  /-- where it is of class `noParamsRec` (IxMP lane R, class 1), `ordinary`'s facts and its rules'
  constructors stored without level parameters (`RecCtorsNoLevels`) -/
  noParamsRec : ∀ r, S r → recClassB p env κ r = some .noParamsRec →
    RecTele env (κ r) ∧ RecProg p κ S r ∧ RecCtorsRaw p env κ r ∧ RecOrdRules env (κ r) ∧
      RecBodiesSelf p env κ lpsOf r ∧ RecSites p env κ lpsOf r ∧ RecCtorsNoLevels env (κ r)

/-- **The landed clause implies the new one**: with no recursor in `S`, `RecFacts` holds. -/
theorem recFacts_of_noRecr {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} (h : NoRecr p S) : RecFacts p env κ lpsOf S where
  cls r hr sf kk lvls np nmot nmin ni ind rules ty hd :=
    absurd hd (h r hr sf kk lvls np nmot nmin ni ind rules ty)
  stored r hr sf kk lvls np nmot nmin ni ind rules ty hd :=
    absurd hd (h r hr sf kk lvls np nmot nmin ni ind rules ty)
  eqRefl r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    exact absurd hd (h r hr sf kk lvls np nmot nmin ni ind rules ty)
  eqRec r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    exact absurd hd (h r hr sf kk lvls np nmot nmin ni ind rules ty)
  flat r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    exact absurd hd (h r hr sf kk lvls np nmot nmin ni ind rules ty)
  noParams r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    exact absurd hd (h r hr sf kk lvls np nmot nmin ni ind rules ty)
  ordinary r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    exact absurd hd (h r hr sf kk lvls np nmot nmin ni ind rules ty)
  noParamsRec r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    exact absurd hd (h r hr sf kk lvls np nmot nmin ni ind rules ty)

/-- **The recursor facts as parts A and B landed them imply today's** (G3, part C): there every
recursor of `S` was of class `empty`, the one class then admitted, with the checked shape, so no
recursor of `S` is `Eq.rec` and the `Eq.rec` clauses hold vacuously. So each theorem taking
`RecFacts` (through `Faith` or `GroundFacts`) implies its statement as parts A and B landed it. -/
theorem recFacts_of_emptyOnly {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop}
    (hcls : ∀ r, S r → ∀ sf kk lvls np nmot nmin ni ind rules ty,
      p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) →
      ∃ k, recClassB p env κ r = some k ∧ k ∈ [RecClass.empty])
    (hst : ∀ r, S r → ∀ sf kk lvls np nmot nmin ni ind rules ty,
      p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) → RecStored p env κ lpsOf r) :
    RecFacts p env κ lpsOf S where
  cls r hr sf kk lvls np nmot nmin ni ind rules ty hd := by
    obtain ⟨k, hk, hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    exact ⟨k, hk, by simp only [List.mem_singleton] at hm; subst hm; simp [admittedClasses]⟩
  stored := hst
  eqRefl r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    simp only [List.mem_singleton] at hm
    subst hm
    rw [hk] at hk'
    cases hk'
  eqRec r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    simp only [List.mem_singleton] at hm
    subst hm
    rw [hk] at hk'
    cases hk'
  flat r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    simp only [List.mem_singleton] at hm
    subst hm
    rw [hk] at hk'
    cases hk'
  noParams r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    simp only [List.mem_singleton] at hm
    subst hm
    rw [hk] at hk'
    cases hk'
  ordinary r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    simp only [List.mem_singleton] at hm
    subst hm
    rw [hk] at hk'
    cases hk'
  noParamsRec r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    simp only [List.mem_singleton] at hm
    subst hm
    rw [hk] at hk'
    cases hk'

/-- **The recursor facts as part C landed them imply today's** (G3, part D): there every recursor
of `S` was of class `empty` or `eqRec`, the classes then admitted, with the checked shape and, at
`Eq.rec`, the `Eq`, `Eq.refl` and `Eq.rec` bases; so no recursor of `S` is flat and the clause
part D adds holds vacuously. So each theorem taking `RecFacts` (through `Faith` or `GroundFacts`)
implies its statement as part C landed it. -/
theorem recFacts_of_eqRecOnly {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop}
    (hcls : ∀ r, S r → ∀ sf kk lvls np nmot nmin ni ind rules ty,
      p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) →
      ∃ k, recClassB p env κ r = some k ∧ k ∈ [RecClass.empty, RecClass.eqRec])
    (hst : ∀ r, S r → ∀ sf kk lvls np nmot nmin ni ind rules ty,
      p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) → RecStored p env κ lpsOf r)
    (hR : ∀ r, S r → recClassB p env κ r = some .eqRec → EqReflBasis env)
    (hB : ∀ r, S r → recClassB p env κ r = some .eqRec → EqBasis env ∧ EqRecBasis env) :
    RecFacts p env κ lpsOf S where
  cls r hr sf kk lvls np nmot nmin ni ind rules ty hd := by
    obtain ⟨k, hk, hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    refine ⟨k, hk, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [admittedClasses]
  stored := hst
  eqRefl := hR
  eqRec := hB
  flat r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    rw [hk] at hk'
    cases hk'
    simp at hm
  noParams r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    rw [hk] at hk'
    cases hk'
    simp at hm
  ordinary r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    rw [hk] at hk'
    cases hk'
    simp at hm
  noParamsRec r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    rw [hk] at hk'
    cases hk'
    simp at hm

/-- **The recursor facts as part D's first step landed them imply today's** (G3, part E): there every
recursor of `S` was of class `empty`, `eqRec` or `flat`, the classes then admitted, with the checked
shape, the `Eq`, `Eq.refl` and `Eq.rec` bases at `Eq.rec` and the flat facts at a flat recursor; so
no recursor of `S` is of class `noParams` and the clause part E adds holds vacuously. So each
theorem taking `RecFacts` (through `Faith` or `GroundFacts`) implies its statement as part D's
first step landed it. -/
theorem recFacts_of_flatOnly {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop}
    (hcls : ∀ r, S r → ∀ sf kk lvls np nmot nmin ni ind rules ty,
      p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) →
      ∃ k, recClassB p env κ r = some k ∧ k ∈ [RecClass.empty, RecClass.eqRec, RecClass.flat])
    (hst : ∀ r, S r → ∀ sf kk lvls np nmot nmin ni ind rules ty,
      p.decl? r = some (.recr sf kk lvls np nmot nmin ni ind rules ty) → RecStored p env κ lpsOf r)
    (hR : ∀ r, S r → recClassB p env κ r = some .eqRec → EqReflBasis env)
    (hB : ∀ r, S r → recClassB p env κ r = some .eqRec → EqBasis env ∧ EqRecBasis env)
    (hF : ∀ r, S r → recClassB p env κ r = some .flat →
      RecTele env (κ r) ∧ RecProg p κ S r ∧ RecCtorsRaw p env κ r) :
    RecFacts p env κ lpsOf S where
  cls r hr sf kk lvls np nmot nmin ni ind rules ty hd := by
    obtain ⟨k, hk, hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    refine ⟨k, hk, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> simp [admittedClasses]
  stored := hst
  eqRefl := hR
  eqRec := hB
  flat := hF
  noParams r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    rw [hk] at hk'
    cases hk'
    simp at hm
  ordinary r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    rw [hk] at hk'
    cases hk'
    simp at hm
  noParamsRec r hr hk := by
    obtain ⟨sf, kk, lvls, np, nmot, nmin, ni, ind, rules, ty, hd⟩ := recClassB_recr hk
    obtain ⟨k, hk', hm⟩ := hcls r hr sf kk lvls np nmot nmin ni ind rules ty hd
    rw [hk] at hk'
    cases hk'
    simp at hm

/-- **The faithfulness clauses**, with the recursors of `S` checked (`RecFacts`) and no word entry
(`NoWord`). -/
abbrev Faith (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) : Prop :=
  FaithWith (RecFacts p env κ lpsOf S) (NoWord p S) p env κ lpsOf S

/-- **The faithfulness clauses over a word clause `Wd`** (step W; `Faith` is it at `NoWord`). -/
abbrev FaithW (Wd : Prop) (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) : Prop :=
  FaithWith (RecFacts p env κ lpsOf S) Wd p env κ lpsOf S

/-- **The checked facts**, the recursors of `S` checked (`RecFacts`), no word entry (`NoWord`). -/
abbrev GroundFacts (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (S : CId → Prop) : Prop :=
  GroundFactsWith (RecFacts p env κ lpsOf S) (NoWord p S) p env κ lpsOf ann S

/-- **The checked facts over a word clause `Wd`** (step W; `GroundFacts` is it at `NoWord`). -/
abbrev GroundFactsW (Wd : Prop) (p : Program) (env : KEnv) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (ann : IxCC.Src.Relevance.Ann) (S : CId → Prop) : Prop :=
  GroundFactsWith (RecFacts p env κ lpsOf S) Wd p env κ lpsOf ann S

/-- **Every landed `GroundFacts` is a `GroundFacts`**: so each theorem taking `GroundFacts`
implies its landed form (`rootSound_noRecr` and the others in `IxCCGrounding.Root`). -/
theorem groundFacts_of_noRecr {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {S : CId → Prop}
    (hG : GroundFactsNoRecr p env κ lpsOf ann S) : GroundFacts p env κ lpsOf ann S :=
  hG.mono recFacts_of_noRecr

/-! ## Canonicity not needed (the canonicity-free family) -/

/-- **A `case` recursor that needs no canonicity**: every rule the reading stores for it does not
compare parameters (`RecRule.compareParams`), and its constructor is stored without level
parameters. -/
def CaseNoCanon (env : KEnv) (kr : KKey) : Prop :=
  ∃ (cvr : ConstantVal .anon) (mI rP : Nat) (rules : List (RecRule .anon)),
    env.find? kr = some (.recInfo cvr mI rP rules) ∧ ∀ rl ∈ rules, rl.compareParams = false ∧
      ∃ (cvC : ConstantVal .anon) (nP nF : Nat), env.find? rl.ctor = some (.ctorInfo cvC nP nF) ∧
        cvC.levelParams = []

/-- **A recursor whose rules' constructors are stored without level parameters.** -/
def RecNoLevels (env : KEnv) (kr : KKey) : Prop :=
  ∃ (cvr : ConstantVal .anon) (mI rP : Nat) (rules : List (RecRule .anon)),
    env.find? kr = some (.recInfo cvr mI rP rules) ∧ ∀ rl ∈ rules,
      ∃ (cvC : ConstantVal .anon) (nP nF : Nat), env.find? rl.ctor = some (.ctorInfo cvC nP nF) ∧
        cvC.levelParams = []

/-- **Canonicity is not needed on `S`** (the decided fact of the canonicity-free family):
`ctor_canon` is read at exactly three places (`caseFires_of_shape`, at every `case` entry;
`ctorImage_canon` and `ctorFields_canon`, at a `flat` or `noParams` rule over a constructor with level
parameters; and `ctorFields_canonP` at an `ordinary` one, W-c), and this excludes all of them.
Classes `empty` and `eqRec` read no canonicity. -/
structure NoCanon (p : Program) (env : KEnv) (κ : CId → KKey) (S : CId → Prop) : Prop where
  cases : ∀ c r, S c → p.table.resolveOf c = some (.case r) → CaseNoCanon env (κ r)
  recs : ∀ r, S r → (recClassB p env κ r = some .flat ∨ recClassB p env κ r = some .noParams ∨
      recClassB p env κ r = some .ordinary) →
    RecNoLevels env (κ r)

/-- Every rule's constructor stored without level parameters (looked up in the indexed reading). -/
def ctorsNoLevelsB (tab : KTab) (rules : List (RecRule .anon)) : Bool :=
  rules.all fun rl => match tab[rl.ctor]? with
    | some (.ctorInfo cvC _ _) => cvC.levelParams.isEmpty
    | _ => false

/-- **`NoCanon`, decided**: one pass over `Sl`; per constant its table entry and its class, per
rule of a recursor it names one lookup in the reading's index (`KTab.of`, built once). No walk, no
reduction. -/
def noCanonB (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId) : Bool :=
  let tab := KTab.of env
  Sl.all fun c =>
    (match p.table.resolveOf c with
      | some (.case r) =>
        match tab[κ r]? with
        | some (.recInfo _ _ _ rules) =>
          rules.all (fun rl => !rl.compareParams) && ctorsNoLevelsB tab rules
        | _ => false
      | _ => true) &&
    (match recClassB p env κ c with
      | some .flat | some .noParams | some .ordinary =>
        match tab[κ c]? with
        | some (.recInfo _ _ _ rules) => ctorsNoLevelsB tab rules
        | _ => false
      | _ => true)

/-- Under `RecNoLevels`, a rule's constructor has no level parameters. -/
theorem recNoLevels_ctor {env : KEnv} {kr : KKey} (h : RecNoLevels env kr)
    {cvr : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)}
    (hf : env.find? kr = some (.recInfo cvr mI rP rules)) {rl : RecRule .anon} (hrl : rl ∈ rules)
    {cvC : ConstantVal .anon} {nP nF : Nat} (hc : env.find? rl.ctor = some (.ctorInfo cvC nP nF)) :
    cvC.levelParams = [] := by
  obtain ⟨cvr', mI', rP', rules', hf', hall⟩ := h
  rw [hf] at hf'
  simp only [Option.some.injEq, ConstantInfo.recInfo.injEq] at hf'
  obtain ⟨-, -, -, rfl⟩ := hf'
  obtain ⟨cvC', nP', nF', hc', hl⟩ := hall rl hrl
  rw [hc] at hc'
  simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hc'
  obtain ⟨rfl, -, -⟩ := hc'
  exact hl

/-! ## The `Nat` roles stored as definitions (the premise of the `NatAccel` adapter) -/

/-- **Every `Nat` role SrcEval accelerates is, where stored, stored as a definition**: #678's
`lit_ops` (`NatLitLaw`) says nothing of a role unless the reading stores it as a definition. A role
the reading does not store needs nothing: no term naming it denotes (`Denotes.const` asks the key
stored), so `NatAccel` is vacuous there (`natAccel_of_litOps` reads the stored constant off the
denotation it is given). -/
def LitDefs (env : KEnv) : Prop :=
  ∀ (op : IxCC.Src.PrimOp) (ci : ConstantInfo .anon), env.find? (primKey op) = some ci →
    ∃ cv v hint, ci = .defnInfo cv v hint

/-- **`LitDefs`, decided**: one lookup per role, fifteen in all. -/
def litDefsB (env : KEnv) : Bool :=
  IxCC.Src.PrimOp.all.all fun op => match env.find? (primKey op) with
    | none => true
    | some (.defnInfo ..) => true
    | some _ => false

theorem litDefs_of_check {env : KEnv} (h : litDefsB env = true) : LitDefs env := by
  intro op ci hf
  have hop : op ∈ IxCC.Src.PrimOp.all := by cases op <;> simp [IxCC.Src.PrimOp.all]
  have h1 := List.all_eq_true.mp h op hop
  rw [hf] at h1
  cases ci with
  | defnInfo cv v hint => exact ⟨cv, v, hint, rfl⟩
  | _ => simp at h1

end IxCC.Grounding
