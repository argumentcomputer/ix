import IxCCCorrect.RefsLit

/-!
# Restricting a model, literal-aware (`IxCCCorrect.Ep1Bridge.RestrictLit`)

**A copy of `IxCCArgument.RestrictLit`** (package `ix-cc-argument`, same statements and proofs,
namespace `IxCC.Correct.Ep1Bridge`): the target statements cannot import that package, which
depends on them. The EP1 bridge (`IxCCCorrect.Ep1Bridge`) restricts a model of the theorem
environment to the binary's environment with it. The two copies can be merged by having
`IxCCArgument` import this module.

IxCK's `Ix.Kernel.Model.restrict` (`IxCK/Kernel/Model/Restrict.lean`), adapted (IxCK is not
edited): a model of `env` is a model of a sub-environment `env'` that agrees with it on lookups at
a key set `K` and on projection tables at the structures in `K`, when `K` holds `env'`'s names,
every key its stored types, definitions' values, recursor rules and tables mention, in the
literal-aware sense `RefsInL` (a string literal mentions the string keys, a projection its
structure), the natural-number literal keys (`NatKeys`), and `False`, `Eq` and the two `Bool`
constructors.

Two differences from IxCK's lemma, both weakenings of its hypotheses: the literal keys are asked
only where a string literal is stored (IxCK asks `LitKeys K` outright), and the projection tables
need agree only at structures in `K` (IxCK asks it at every structure). Denotation reads a table
only at a `.proj T` node, which `RefsInL` puts `T` in `K` for, and at the inductives the model's
projection laws name, which are stored in `env'`.

Written as a building block for transports of a model between environments: the key set and both
agreements are parameters.
-/

set_option autoImplicit false

namespace IxCC.Correct.Ep1Bridge

open Ix.Kernel IxCC.Correct.Lit

universe w

variable {md : Mode} {V : Type w} [SetTheory V]

/-- Strip a definition's reducibility hint (`ReducibilityHint`); every other constant kind is
unchanged. `Denotes` and `Model` never inspect the hint, so two constants that agree after
`stripHint` have the same name, level parameters, type, value and model laws. -/
def stripHint {md : Mode} : ConstantInfo md → ConstantInfo md
  | .defnInfo cv v _ => .defnInfo cv v .opaque
  | c => c

theorem stripHint_toConstantVal {md : Mode} (c : ConstantInfo md) :
    (stripHint c).toConstantVal = c.toConstantVal := by
  cases c <;> rfl

theorem stripHint_name {md : Mode} (c : ConstantInfo md) :
    (stripHint c).name = c.name := by
  cases c <;> rfl

private theorem toConstantVal_of_stripHint {md : Mode} {c c' : ConstantInfo md}
    (h : stripHint c = stripHint c') : c.toConstantVal = c'.toConstantVal := by
  rw [← stripHint_toConstantVal c, h, stripHint_toConstantVal c']

private theorem find?_stripHint_some {md : Mode} {env env' : Env md} {n : Key md}
    {ci : ConstantInfo md}
    (hfind : (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hf : env.find? n = some ci) :
    ∃ ci', env'.find? n = some ci' ∧ stripHint ci' = stripHint ci := by
  rw [hf, Option.map_some] at hfind
  cases h' : env'.find? n with
  | none => simp [h'] at hfind
  | some ci' =>
    rw [h', Option.map_some] at hfind
    exact ⟨ci', rfl, Option.some.inj hfind⟩

private theorem find?_stripHint_defn {md : Mode} {env env' : Env md} {n : Key md}
    {cv : ConstantVal md} {v : Expr md} {hint : ReducibilityHint}
    (hfind : (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hf : env.find? n = some (.defnInfo cv v hint)) :
    ∃ hint', env'.find? n = some (.defnInfo cv v hint') := by
  obtain ⟨ci', hf', hst⟩ := find?_stripHint_some hfind hf
  cases ci' with
  | defnInfo cv' v' hint' =>
    simp only [stripHint, ConstantInfo.defnInfo.injEq] at hst
    obtain ⟨rfl, rfl, -⟩ := hst
    exact ⟨hint', hf'⟩
  | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
    simp [stripHint] at hst

private theorem find?_stripHint_ind {md : Mode} {env env' : Env md} {n : Key md}
    {cv : ConstantVal md} {caps : IndCaps md}
    (hfind : (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hf : env.find? n = some (.indInfo cv caps)) :
    env'.find? n = some (.indInfo cv caps) := by
  obtain ⟨ci', hf', hst⟩ := find?_stripHint_some hfind hf
  cases ci' with
  | indInfo cv' caps' =>
    simp only [stripHint, ConstantInfo.indInfo.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact hf'
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
    simp [stripHint] at hst

private theorem find?_stripHint_ctor {md : Mode} {env env' : Env md} {n : Key md}
    {cv : ConstantVal md} {nP nF : Nat}
    (hfind : (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hf : env.find? n = some (.ctorInfo cv nP nF)) :
    env'.find? n = some (.ctorInfo cv nP nF) := by
  obtain ⟨ci', hf', hst⟩ := find?_stripHint_some hfind hf
  cases ci' with
  | ctorInfo cv' nP' nF' =>
    simp only [stripHint, ConstantInfo.ctorInfo.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    exact hf'
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
    simp [stripHint] at hst

private theorem find?_stripHint_rec {md : Mode} {env env' : Env md} {n : Key md}
    {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)}
    (hfind : (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hf : env.find? n = some (.recInfo cv mI rP rules)) :
    env'.find? n = some (.recInfo cv mI rP rules) := by
  obtain ⟨ci', hf', hst⟩ := find?_stripHint_some hfind hf
  cases ci' with
  | recInfo cv' mI' rP' rules' =>
    simp only [stripHint, ConstantInfo.recInfo.injEq] at hst
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hst
    exact hf'
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
    simp [stripHint] at hst

private theorem denotes_const_stripHint {cval : Key md → (LevelParam → Nat) → V}
    {env env' : Env md} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {n : Key md}
    {us : List Level} {X : V}
    (hfind : (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (h : Denotes cval env φ ρ (.const n us) X) :
    Denotes cval env' φ ρ (.const n us) X := by
  cases h with
  | const hf hlen =>
    obtain ⟨ci', hf', hst⟩ := find?_stripHint_some hfind hf
    have hcv := toConstantVal_of_stripHint hst
    rw [← hcv] at hlen ⊢
    exact .const hf' hlen

/-- **Denotation transports to an environment that agrees (modulo definition reducibility hints)
on the keys a term mentions and on projection tables.** -/
theorem denotes_monoL {cval : Key md → (LevelParam → Nat) → V} {env env' : Env md}
    {φ : LevelParam → Nat} {K : Key md → Prop}
    (hfind : ∀ n, K n → (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hproj : ∀ T i, K T → env'.findProj? T i = env.findProj? T i)
    (hnat : NatKeys K) :
    ∀ {ρ : BVarIdx → V} {e : Expr md} {v : V},
      Denotes cval env φ ρ e v → RefsInL K (e) → Denotes cval env' φ ρ e v := by
  intro ρ e v h
  induction h with
  | bvar => exact fun _ => .bvar
  | sort => exact fun _ => .sort
  | const hf hlen =>
    intro hK
    exact denotes_const_stripHint (hfind _ hK) (.const hf hlen)
  | app _ _ ihf iha =>
    intro hK
    simp only [RefsInL] at hK
    exact .app (ihf hK.1) (iha hK.2)
  | lam _ _ hP ihA ihF =>
    intro hK
    simp only [RefsInL] at hK
    exact .lam (ihA hK.1) (fun x hx => ihF x hx hK.2) hP
  | pi _ _ hP ihA ihB =>
    intro hK
    simp only [RefsInL] at hK
    exact .pi (ihA hK.1) (fun x hx => ihB x hx hK.2) hP
  | proj_table ht _ ih =>
    intro hK
    simp only [RefsInL] at hK
    exact .proj_table (by rw [hproj _ _ hK.1]; exact ht) (ih hK.2)
  | proj_fst ht _ ih =>
    intro hK
    simp only [RefsInL] at hK
    exact .proj_fst (by rw [hproj _ _ hK.1]; exact ht) (ih hK.2)
  | proj_snd ht _ ih =>
    intro hK
    simp only [RefsInL] at hK
    exact .proj_snd (by rw [hproj _ _ hK.1]; exact ht) (ih hK.2)
  | natLit _ ih => exact fun _ => .natLit (ih (refsInL_natLit hnat _))
  | strLit _ ih => exact fun hK => .strLit (ih (refsInL_strLit hK _))

/-- **A list denotation transports** as `denotes_monoL` does. -/
theorem denotesList_monoL {cval : Key md → (LevelParam → Nat) → V} {env env' : Env md}
    {φ : LevelParam → Nat} {K : Key md → Prop}
    (hfind : ∀ n, K n → (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hproj : ∀ T i, K T → env'.findProj? T i = env.findProj? T i)
    (hnat : NatKeys K) {ρ : BVarIdx → V} :
    ∀ {es : List (Expr md)} {vs : List V}, DenotesList cval env φ ρ es vs →
      (∀ e ∈ es, RefsInL K (e)) → DenotesList cval env' φ ρ es vs := by
  intro es vs h
  induction h with
  | nil => exact fun _ => .nil
  | cons he _ ih =>
    intro hK
    exact .cons (denotes_monoL hfind hproj hnat he (hK _ (by simp)))
      (ih fun e he' => hK e (by simp [he']))

/-- **A telescope fit transports** as `denotes_monoL` does, and what remains of the
telescope mentions only the keys the telescope does. -/
theorem fits_monoL {cval : Key md → (LevelParam → Nat) → V} {env env' : Env md}
    {φ : LevelParam → Nat} {K : Key md → Prop}
    (hfind : ∀ n, K n → (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hproj : ∀ T i, K T → env'.findProj? T i = env.findProj? T i)
    (hnat : NatKeys K) :
    ∀ {ρ ρ' : BVarIdx → V} {T R : Expr md} {xs : List V},
      Fits cval env φ ρ T xs ρ' R → RefsInL K (T) → Fits cval env' φ ρ T xs ρ' R ∧ RefsInL K (R) := by
  intro ρ ρ' T R xs h
  induction h with
  | nil => exact fun hK => ⟨.nil, hK⟩
  | cons hA hx _ ih =>
    intro hK
    simp only [RefsInL] at hK
    obtain ⟨h1, h2⟩ := ih hK.2
    exact ⟨.cons (denotes_monoL hfind hproj hnat hA hK.1) hx h1, h2⟩

/-- **A graded reading transports** as `denotes_monoL` does: the grading reads
denotations at its applications (forward) and at its binders' domains (backward), and
the two environments agree on both sides. -/
theorem gradedBy_monoL {cval : Key md → (LevelParam → Nat) → V} {env env' : Env md}
    {φ : LevelParam → Nat} {K : Key md → Prop}
    (hfind : ∀ n, K n → (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hproj : ∀ T i, K T → env'.findProj? T i = env.findProj? T i)
    (hnat : NatKeys K) :
    ∀ {e : Expr md} {ρ : BVarIdx → V},
      GradedBy (Denotes cval env φ) ρ e → RefsInL K (e) → GradedBy (Denotes cval env' φ) ρ e := by
  have hfind' : ∀ n, K n → (env.find? n).map stripHint = (env'.find? n).map stripHint :=
    fun n h => (hfind n h).symm
  have hproj' : ∀ T i, K T → env.findProj? T i = env'.findProj? T i :=
      fun T i h => (hproj T i h).symm
  intro e
  induction e with
  | app f a ihf iha =>
    intro ρ h hK
    simp only [GradedBy] at h ⊢
    simp only [RefsInL] at hK
    obtain ⟨hf, ha, r, A, F, X, B, hF, hX, hmem, hx, h0⟩ := h
    exact ⟨ihf hf hK.1, iha ha hK.2, r, A, F, X, B, denotes_monoL hfind hproj hnat hF hK.1,
      denotes_monoL hfind hproj hnat hX hK.2, hmem, hx, h0⟩
  | lam ty b m ihty ihb =>
    intro ρ h hK
    simp only [GradedBy] at h ⊢
    simp only [RefsInL] at hK
    exact ⟨ihty h.1 hK.1, fun A hA x hx =>
      ihb (h.2 A (denotes_monoL hfind' hproj' hnat hA hK.1) x hx) hK.2⟩
  | forallE ty b m ihty ihb =>
    intro ρ h hK
    simp only [GradedBy] at h ⊢
    simp only [RefsInL] at hK
    exact ⟨ihty h.1 hK.1, fun A hA x hx =>
      ihb (h.2 A (denotes_monoL hfind' hproj' hnat hA hK.1) x hx) hK.2⟩
  | proj s i e ih =>
    intro ρ h hK
    simp only [GradedBy] at h ⊢
    simp only [RefsInL] at hK
    exact ih h hK.2
  | bvar _ => intro _ _ _; exact True.intro
  | fvar _ _ _ => intro _ _ _; exact True.intro
  | sort _ => intro _ _ _; exact True.intro
  | const _ _ => intro _ _ _; exact True.intro
  | letE _ _ _ _ _ _ _ => intro _ _ _; exact True.intro
  | lit _ => intro _ _ _; exact True.intro

/-- **A model restricts** to a sub-environment that agrees with the environment
on the keys its stored constants' names and types, its definitions' values and its
recursor rules' right-hand sides mention (and on `False`, `Eq` and the two `Bool`
constructors), on projection tables, and on the constructor and the keys of the field types
a kept structure's table names. -/
def restrictLit {env env' : Env md} (M : Model V env) {K : Key md → Prop}
    (hfind : ∀ n, K n → (env'.find? n).map stripHint = (env.find? n).map stripHint)
    (hproj : ∀ T i, K T → env'.findProj? T i = env.findProj? T i)
    (hnat : NatKeys K)
    (hsub : ∀ c ∈ env'.consts, ∃ c' ∈ env.consts, stripHint c' = stripHint c)
    (hname : ∀ c ∈ env'.consts, K c.name)
    (htype : ∀ c ∈ env'.consts, RefsInL K (c.toConstantVal.type))
    (hvalue : ∀ cv value hint, ConstantInfo.defnInfo cv value hint ∈ env'.consts →
      RefsInL K (value))
    (hrhs : ∀ cv mI rP rules, ConstantInfo.recInfo cv mI rP rules ∈ env'.consts →
      ∀ rl ∈ rules, RefsInL K (rl.rhs))
    (hF : K falseName) (hE : K eqName)
    (hbool : K boolTrueName ∧ K boolFalseName)
    (hctor : ∀ T i entry, env'.findProj? T i = some entry → K T → K entry.ctor)
    (hbody : ∀ T i entry, env'.findProj? T i = some entry → K T → RefsInL K (entry.body)) :
    Model V env' where
  cval := M.cval
  mem := fun c hc φ ρ => by
    obtain ⟨c', hc', hst⟩ := hsub c hc
    have hcv := toConstantVal_of_stripHint hst
    have hnm : c'.name = c.name := by rw [← stripHint_name c', hst, stripHint_name c]
    obtain ⟨T, hT, hm⟩ := M.mem c' hc' φ ρ
    rw [hcv] at hT
    rw [hnm] at hm
    exact ⟨T, denotes_monoL hfind hproj hnat hT (htype c hc), hm⟩
  false_empty := fun φ ρ F h =>
    M.false_empty φ ρ F (denotes_const_stripHint (hfind _ hF).symm h)
  eq_equality := fun u φ ρ E A a b h =>
    M.eq_equality u φ ρ E A a b (denotes_const_stripHint (hfind _ hE).symm h)
  punit_unit := by
    intro us vs φ ψ ρ ρ' P Q x y hP hQ hx hy
    obtain ⟨ci, hf⟩ := hP.const_stored
    have hK : K punitName := by
      have h := hname _ (List.mem_of_find?_eq_some hf)
      rwa [show ci.name = punitName from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == punitName) hf]
        at h
    exact M.punit_unit us vs φ ψ ρ ρ' P Q x y (denotes_const_stripHint (hfind _ hK).symm hP)
      (denotes_const_stripHint (hfind _ hK).symm hQ) hx hy
  defn_value := fun cv value hint hc φ ρ => by
    obtain ⟨c', hc', hst⟩ := hsub _ hc
    cases c' with
    | defnInfo cv' v' hint' =>
      simp only [stripHint, ConstantInfo.defnInfo.injEq] at hst
      obtain ⟨rfl, rfl, -⟩ := hst
      exact denotes_monoL hfind hproj hnat (M.defn_value cv' v' hint' hc' φ ρ)
        (hvalue cv' v' hint hc)
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp [stripHint] at hst
  cval_params := fun n ci h φ₁ φ₂ agree => by
    have hK : K n := by
      have hn := hname _ (List.mem_of_find?_eq_some h)
      rwa [show ci.name = n from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == n) h] at hn
    obtain ⟨ci', hf', hst⟩ := find?_stripHint_some (hfind n hK).symm h
    have hcv := toConstantVal_of_stripHint hst
    exact M.cval_params n ci' hf' φ₁ φ₂ (by rw [hcv]; exact agree)
  iota_rule := by
    intro r cv mI rP rules rl hf hrl cvC nP nF hC us φ ρ σ σC xs ys dom body RC m D ls R K' X
      hus hxs hys hR hfitR hdomFn hX hK hfitC hmaj hpar hidx
    have hfind' : ∀ n, K n → (env.find? n).map stripHint = (env'.find? n).map stripHint :=
      fun n h => (hfind n h).symm
    have hproj' : ∀ T i, K T → env.findProj? T i = env'.findProj? T i :=
      fun T i h => (hproj T i h).symm
    have hmR := List.mem_of_find?_eq_some hf
    have hmC := List.mem_of_find?_eq_some hC
    have hKr : K r := by
      have h := hname _ hmR
      rwa [show (ConstantInfo.recInfo cv mI rP rules).name = r from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == r) hf] at h
    have hKc : K rl.ctor := by
      have h := hname _ hmC
      rwa [show (ConstantInfo.ctorInfo cvC nP nF).name = rl.ctor from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == rl.ctor) hC] at h
    obtain ⟨hfitR', hresR⟩ := fits_monoL hfind' hproj' hnat hfitR
      (refsInL_instantiateLevelParams _ _ (htype _ hmR))
    have hdomK : RefsInL K (dom) := hresR.1
    obtain ⟨hfitC', hresC⟩ := fits_monoL hfind' hproj' hnat hfitC
      (refsInL_instantiateLevelParams _ _ (htype _ hmC))
    obtain ⟨H, hH, hgH, hspH, heq⟩ := M.iota_rule r cv mI rP rules rl
      (find?_stripHint_rec (hfind r hKr).symm hf) hrl
      cvC nP nF
      (find?_stripHint_ctor (hfind _ hKc).symm hC) us φ ρ σ σC xs ys dom body RC m D ls R K' X
      hus hxs hys (denotes_monoL hfind' hproj' hnat hR hKr) hfitR' hdomFn
      (denotes_monoL hfind' hproj' hnat hX hdomK)
      (denotes_monoL hfind' hproj' hnat hK hKc) hfitC' hmaj
      (fun hc => denotesList_monoL hfind' hproj' hnat (hpar hc)
        (fun e he => refsInL_getAppArgs hdomK e (List.mem_of_mem_take he)))
      (fun hm => denotesList_monoL hfind' hproj' hnat (hidx hm)
        (fun e he => refsInL_getAppArgs hresC e (List.mem_of_mem_drop he)))
    have hrefs := refsInL_instantiateLevelParams cv.levelParams us
      (hrhs cv mI rP rules hmR rl hrl)
    exact ⟨H, denotes_monoL hfind hproj hnat hH hrefs,
      gradedBy_monoL hfind hproj hnat hgH hrefs, hspH, heq⟩
  unit_like := by
    intro T cvT caps hf hu us φ ρ σ ts R F x y hus hts hF hfit hx hy
    have hfind' : ∀ n, K n → (env.find? n).map stripHint = (env'.find? n).map stripHint :=
      fun n h => (hfind n h).symm
    have hproj' : ∀ T i, K T → env.findProj? T i = env'.findProj? T i :=
      fun T i h => (hproj T i h).symm
    have hmT := List.mem_of_find?_eq_some hf
    have hKT : K T := by
      have h := hname _ hmT
      rwa [show (ConstantInfo.indInfo cvT caps).name = T from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == T) hf] at h
    obtain ⟨hfit', -⟩ := fits_monoL hfind' hproj' hnat hfit
      (refsInL_instantiateLevelParams _ _ (htype _ hmT))
    exact M.unit_like T cvT caps (find?_stripHint_ind (hfind T hKT).symm hf) hu us φ ρ σ ts R F x y
      hus hts (denotes_monoL hfind' hproj' hnat hF hKT) hfit' hx hy
  proj_law := by
    intro T i entry cvT capsT hfP hfT
    have hfind' : ∀ n, K n → (env.find? n).map stripHint = (env'.find? n).map stripHint :=
      fun n h => (hfind n h).symm
    have hproj' : ∀ T i, K T → env.findProj? T i = env'.findProj? T i :=
      fun T i h => (hproj T i h).symm
    have hmT := List.mem_of_find?_eq_some hfT
    have hKT : K T := by
      have h := hname _ hmT
      rwa [show (ConstantInfo.indInfo cvT capsT).name = T from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == T) hfT] at h
    have hKC := hctor T i entry hfP hKT
    obtain ⟨hlpsT, cvC, hfC, hlpsC, hresC, hlaws⟩ := M.proj_law T i entry cvT capsT
      (by rw [← hproj _ _ hKT]; exact hfP) (find?_stripHint_ind (hfind T hKT).symm hfT)
    have hfC' : env'.find? entry.ctor = some (.ctorInfo cvC entry.numParams entry.numFields) :=
      find?_stripHint_ctor (hfind _ hKC) hfC
    have hmC := List.mem_of_find?_eq_some hfC'
    refine ⟨hlpsT, cvC, hfC', hlpsC, hresC, ?_⟩
    intro us φ ρ Fd Kd hus hFd hKd
    obtain ⟨hι, hη⟩ := hlaws us φ ρ Fd Kd hus (denotes_monoL hfind' hproj' hnat hFd hKT)
      (denotes_monoL hfind' hproj' hnat hKd hKC)
    refine ⟨fun hg σ R ys hys hfit => hι hg σ R ys hys ?_,
      fun hoff σ R ts x hts hfit hx => hη hoff σ R ts x hts ?_ hx⟩
    · exact (fits_monoL hfind' hproj' hnat hfit
        (refsInL_instantiateLevelParams _ _ (htype _ hmC))).1
    · exact (fits_monoL hfind' hproj' hnat hfit
        (refsInL_instantiateLevelParams _ _ (htype _ hmT))).1
  proj_type := by
    intro T i entry hfP us φ ρ F ts x hus hF hg hts hok hx
    obtain ⟨ci, hfT⟩ := hF.const_stored
    have hKT : K T := by
      have h := hname _ (List.mem_of_find?_eq_some hfT)
      rwa [show ci.name = T from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == T) hfT] at h
    obtain ⟨B, hB, hgB, hmB⟩ := M.proj_type T i entry (by rw [← hproj _ _ hKT]; exact hfP) us φ ρ F ts x
      hus (denotes_const_stripHint (hfind _ hKT).symm hF) hg hts hok hx
    have hK := refsInL_instantiateLevelParams entry.levelParams us (hbody T i entry hfP hKT)
    exact ⟨B, denotes_monoL hfind hproj hnat hB hK, gradedBy_monoL hfind hproj hnat hgB hK,
      hmB⟩
  eta_fn := by
    intro T cvT caps C hf heta hres hC hresC hCst hslots us φ ρ σ R ts x hus hts hfit hx
    have hfind' : ∀ n, K n → (env.find? n).map stripHint = (env'.find? n).map stripHint :=
      fun n h => (hfind n h).symm
    have hproj' : ∀ T i, K T → env.findProj? T i = env'.findProj? T i :=
      fun T i h => (hproj T i h).symm
    have hKof : ∀ {n : Key md} {ci : ConstantInfo md}, env'.find? n = some ci → K n := by
      intro n ci hf
      have h := hname _ (List.mem_of_find?_eq_some hf)
      rwa [show ci.name = n from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == n) hf] at h
    obtain ⟨cvC, nP, nF, hfC⟩ := hCst
    obtain ⟨hfit', -⟩ := fits_monoL hfind' hproj' hnat hfit
      (refsInL_instantiateLevelParams _ _ (htype _ (List.mem_of_find?_eq_some hf)))
    exact M.eta_fn T cvT caps C (find?_stripHint_ind (hfind _ (hKof hf)).symm hf) heta hres hC hresC
      ⟨cvC, nP, nF, find?_stripHint_ctor (hfind _ (hKof hfC)).symm hfC⟩
      (fun j hj => by
        obtain ⟨cv, mI, rP, rules, hj'⟩ := hslots j hj
        exact ⟨cv, mI, rP, rules, find?_stripHint_rec (hfind _ (hKof hj')).symm hj'⟩)
      us φ ρ σ R ts x hus hts hfit' hx
  lit_ops := by
    have hfind' : ∀ n, K n → (env.find? n).map stripHint = (env'.find? n).map stripHint :=
      fun n h => (hfind n h).symm
    have hproj' : ∀ T i, K T → env.findProj? T i = env'.findProj? T i :=
      fun T i h => (hproj T i h).symm
    have hKof : ∀ {n : Key md} {ci : ConstantInfo md}, env'.find? n = some ci → K n := by
      intro n ci hf
      have h := hname _ (List.mem_of_find?_eq_some hf)
      rwa [show ci.name = n from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == n) hf] at h
    obtain ⟨hpred, harith, hcmp⟩ := M.lit_ops
    refine ⟨fun cv v hint hf φ ρ a X h => ?_, fun c f hc cv v hint hf φ ρ a b X h => ?_,
      fun c f hc cv v hint hf φ ρ a b X h => ?_⟩
    · have hK := hKof hf
      obtain ⟨hint', hf'⟩ := find?_stripHint_defn (hfind _ hK).symm hf
      exact denotes_monoL hfind hproj hnat
        (hpred cv v hint' hf' φ ρ a X
          (denotes_monoL hfind' hproj' hnat h
            (by simp only [RefsInL, and_true]; exact hK)))
        (by simp only [RefsInL])
    · have hK := hKof hf
      obtain ⟨hint', hf'⟩ := find?_stripHint_defn (hfind _ hK).symm hf
      exact denotes_monoL hfind hproj hnat
        (harith c f hc cv v hint' hf' φ ρ a b X
          (denotes_monoL hfind' hproj' hnat h
            (by simp only [RefsInL, and_true]; exact hK)))
        (by simp only [RefsInL])
    · have hK := hKof hf
      obtain ⟨hint', hf'⟩ := find?_stripHint_defn (hfind _ hK).symm hf
      refine denotes_monoL hfind hproj hnat
        (hcmp c f hc cv v hint' hf' φ ρ a b X
          (denotes_monoL hfind' hproj' hnat h
            (by simp only [RefsInL, and_true]; exact hK))) ?_
      show K (if f a b = true then boolTrueName else boolFalseName)
      split
      · exact hbool.1
      · exact hbool.2

  nat_add := by
    have hfind' : ∀ n, K n → (env.find? n).map stripHint = (env'.find? n).map stripHint :=
      fun n h => (hfind n h).symm
    have hproj' : ∀ T i, K T → env.findProj? T i = env'.findProj? T i :=
      fun T i h => (hproj T i h).symm
    have hKof : ∀ {n : Key md} {ci : ConstantInfo md}, env'.find? n = some ci → K n := by
      intro n ci hf
      have h := hname _ (List.mem_of_find?_eq_some hf)
      rwa [show ci.name = n from
        by simpa using List.find?_some (p := fun c : ConstantInfo md => c.name == n) hf] at h
    have hKc : ∀ {φ : LevelParam → Nat} {ρ : BVarIdx → V} {n : Key md} {us : List Level} {X : V},
        Denotes M.cval env' φ ρ (.const n us) X → K n := by
      intro φ ρ n us X h
      cases h with
      | const hf _ => exact hKof hf
    intro cv v hint hf φ ρ N Z S A hN hZ hS hA
    obtain ⟨hint', hf'⟩ := find?_stripHint_defn (hfind _ (hKof hf)).symm hf
    exact M.nat_add cv v hint' hf' φ ρ N Z S A
      (denotes_monoL hfind' hproj' hnat hN (hKc hN))
      (denotes_monoL hfind' hproj' hnat hZ (hKc hZ))
      (denotes_monoL hfind' hproj' hnat hS (hKc hS))
      (denotes_monoL hfind' hproj' hnat hA (hKc hA))
  graded := by
    intro c hc φ ρ
    obtain ⟨c', hc', hst⟩ := hsub c hc
    have hcv := toConstantVal_of_stripHint hst
    obtain ⟨hty, hval⟩ := M.graded c' hc' φ ρ
    rw [hcv] at hty
    refine ⟨gradedBy_monoL hfind hproj hnat hty (htype c hc), ?_⟩
    intro cv value hint hceq
    subst hceq
    cases c' with
    | defnInfo cv' v' hint' =>
      simp only [stripHint, ConstantInfo.defnInfo.injEq] at hst
      obtain ⟨rfl, rfl, -⟩ := hst
      exact gradedBy_monoL hfind hproj hnat (hval cv' v' hint' rfl) (hvalue cv' v' hint hc)
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp [stripHint] at hst


end IxCC.Correct.Ep1Bridge
