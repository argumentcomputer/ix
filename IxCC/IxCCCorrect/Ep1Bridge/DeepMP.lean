import IxCCGrounding.Model

/-!
# The deep modus ponens at a stored theorem (`IxCCCorrect.Ep1Bridge.DeepMP`)

Gap G6 of the EP1 bridge (`docs/ep1-bridge.md`). In every model of an environment that stores a
theorem `T : ∀ x : A, @Eq.{u} B (f x) t → P`, if the argument's denotation `X` is in `⟦A⟧` and
`⟦f⟧` applied to `X` is `⟦t⟧`, then `⟦P⟧`, read with the bound variables at `X` and at the
equation's proof, is nonempty: the stored statement holds of the argument. The conclusion is read
under the variable environment (`push`), so no instantiation lemma for `Denotes` is needed.

`holds_of_verifier_true` takes the denotations of `B`, `t` and `f` and their typing as premises;
`holds_of_stored_true` discharges them from the environment's records (`B`, `t` and `f` stored
constants without level parameters, `B : Sort u`, `t : B`) by the model's `mem`.
-/

set_option autoImplicit false

namespace IxCC.Correct.Ep1Bridge

open Ix.Kernel Ix.Kernel.SetTheory Ix.Kernel.SetModel
open IxCC.Grounding (KEnv KKey KExpr den_const0 den_sort find_mem)

universe w

variable {V : Type w} [SetTheory V]

/-- **A key's stored record carries that key.** -/
theorem find?_name {env : KEnv} {n : KKey} {ci : ConstantInfo .anon} (h : env.find? n = some ci) :
    ci.name = n := by
  have h2 := List.find?_some h
  simpa using h2

/-- **Inversion at a `∀`**: what a `∀` denotes is the `piR` of its domain's and body's
denotations. -/
theorem denotes_pi_inv {kenv : KEnv} {cval : KKey → (LevelParam → Nat) → V}
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {ty body : KExpr} {m : BinderMeta} {T : V}
    (h : Denotes cval kenv φ ρ (.forallE ty body m) T) :
    ∃ A B, T = piR (regime φ m.pw) A B ∧ Denotes cval kenv φ ρ ty A ∧
      (∀ x, x ∈ˢ A → Denotes cval kenv φ (push x ρ) body (B x)) ∧
      (regime φ m.pw = 0 → ∀ x, x ∈ˢ A → B x ∈ˢ univ 0) := by
  cases h with
  | pi hA hB hP => exact ⟨_, _, rfl, hA, hB, hP⟩

/-- **The implication step.** A stored theorem whose type is `∀ x : A, ∀ h : H, P`, an
argument `X ∈ ⟦A⟧`, and `pt ∈ ⟦H⟧` at `X`: `⟦P⟧` at `(pt, X)` is nonempty. -/
theorem holds_of_stored_impl {kenv : KEnv} (M : Model V kenv)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ kenv.consts)
    {A H P : KExpr} {m₁ m₂ : BinderMeta} (hty : cv.type = .forallE A (.forallE H P m₂) m₁)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) {X TA TH : V}
    (hA : Denotes M.cval kenv φ ρ A TA) (hX : X ∈ˢ TA)
    (hH : Denotes M.cval kenv φ (push X ρ) H TH) (hpt : (pt : V) ∈ˢ TH) :
    ∃ S z, Denotes M.cval kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  obtain ⟨T, hden, hmem⟩ := M.mem _ hT φ ρ
  change Denotes M.cval kenv φ ρ cv.type T at hden
  rw [hty] at hden
  obtain ⟨A', B, rfl, hA', hB, hP⟩ := denotes_pi_inv hden
  have hAeq := Denotes_functional hA' hA
  subst hAeq
  have h1 := app_mem_piR hmem hX (fun h0 x hx => univ_zero (V := V) ▸ hP h0 x hx)
  obtain ⟨H', C, hBX, hH', hC, hP'⟩ := denotes_pi_inv (hB X hX)
  rw [hBX] at h1
  have hHeq := Denotes_functional hH' hH
  subst hHeq
  have h2 := app_mem_piR h1 hpt (fun h0 y hy => univ_zero (V := V) ▸ hP' h0 y hy)
  exact ⟨_, _, hC pt hpt, h2⟩

/-- **The equation step.** `@Eq.{u} B a b` with `⟦a⟧ = ⟦b⟧ = Y`, `⟦B⟧` in the universe `u`
names and `Y ∈ ⟦B⟧`, holds: it denotes a set containing `pt` (the model's `Eq` law). -/
theorem pt_mem_eq_of_same {kenv : KEnv} (M : Model V kenv) (u : Level)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) {B a b : KExpr} {E TB Y : V}
    (hE : Denotes M.cval kenv φ ρ (.const eqName [u]) E)
    (hB : Denotes M.cval kenv φ ρ B TB) (hBu : TB ∈ˢ univ (Level.eval φ u))
    (ha : Denotes M.cval kenv φ ρ a Y) (hb : Denotes M.cval kenv φ ρ b Y) (hY : Y ∈ˢ TB) :
    ∃ TH, Denotes M.cval kenv φ ρ (.app (.app (.app (.const eqName [u]) B) a) b) TH ∧
      (pt : V) ∈ˢ TH := by
  refine ⟨_, .app (.app (.app hE hB) ha) hb, ?_⟩
  rw [M.eq_equality u φ ρ E TB Y Y hE hBu hY hY]
  exact pt_mem_eqv_self Y

/-- **The deep modus ponens for a `Bool` verifier.** Let the environment store
`T : ∀ x : A, @Eq.{u} B (f x) t → P` (`f`, `t`, `B` closed). If the argument's denotation `X` is
in `⟦A⟧`, `⟦f⟧` applied to `X` is `⟦t⟧` (what `Tier1` gives at `t = Bool.true`), `⟦B⟧` is in the
universe `u` names and `⟦t⟧ ∈ ⟦B⟧`, then `⟦P⟧` holds at `X`. -/
theorem holds_of_verifier_true {kenv : KEnv} (M : Model V kenv)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ kenv.consts)
    {A B f t P : KExpr} {u : Level} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE A (.forallE (.app (.app (.app (.const eqName [u]) B) (.app f (.bvar 0))) t)
        P m₂) m₁)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) {X TA TB Tt E F : V}
    (hA : Denotes M.cval kenv φ ρ A TA) (hX : X ∈ˢ TA)
    (hE : ∀ ρ', Denotes M.cval kenv φ ρ' (.const eqName [u]) E)
    (hB : ∀ ρ', Denotes M.cval kenv φ ρ' B TB) (hBu : TB ∈ˢ univ (Level.eval φ u))
    (hfd : ∀ ρ', Denotes M.cval kenv φ ρ' f F)
    (ht : ∀ ρ', Denotes M.cval kenv φ ρ' t Tt) (htB : Tt ∈ˢ TB)
    (htrue : app F X = Tt) :
    ∃ S z, Denotes M.cval kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  have hfx : Denotes M.cval kenv φ (push X ρ) (.app f (.bvar 0)) Tt := by
    rw [← htrue]
    exact .app (hfd _) .bvar
  obtain ⟨TH, hH, hpt⟩ := pt_mem_eq_of_same M u φ (push X ρ) (hE _) (hB _) hBu hfx (ht _) htB
  exact holds_of_stored_impl M hT hty φ ρ hA hX hH hpt

/-- **The records the deep modus ponens reads**, decided on the environment: `B` a type without
level parameters in the universe `u` names, `t` a constant of `B`, `f` a constant without level
parameters, and `Eq` stored at one level parameter. -/
structure VerifierRecords (kenv : KEnv) (bK tK fK : KKey) (u : Level) : Prop where
  bool : ∃ ci, kenv.find? bK = some ci ∧ ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .sort u
  tru : ∃ ci, kenv.find? tK = some ci ∧ ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .const bK []
  fn : ∃ ci, kenv.find? fK = some ci ∧ ci.toConstantVal.levelParams = []
  eq : ∃ ci, kenv.find? eqName = some ci ∧ ci.toConstantVal.levelParams.length = 1

/-- **`VerifierRecords`, decided.** -/
def verifierRecordsB (kenv : KEnv) (bK tK fK : KKey) (u : Level) : Bool :=
  (match kenv.find? bK with
    | some c => c.toConstantVal.levelParams.isEmpty && decide (c.toConstantVal.type = .sort u)
    | none => false) &&
  (match kenv.find? tK with
    | some c => c.toConstantVal.levelParams.isEmpty &&
        decide (c.toConstantVal.type = .const bK [])
    | none => false) &&
  (match kenv.find? fK with
    | some c => c.toConstantVal.levelParams.isEmpty
    | none => false) &&
  (match kenv.find? eqName with
    | some c => decide (c.toConstantVal.levelParams.length = 1)
    | none => false)

theorem verifierRecords_of_B {kenv : KEnv} {bK tK fK : KKey} {u : Level}
    (h : verifierRecordsB kenv bK tK fK u = true) : VerifierRecords kenv bK tK fK u := by
  simp only [verifierRecordsB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · split at h1
    · rename_i c hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h1
      exact ⟨c, hc, h1.1, h1.2⟩
    · cases h1
  · split at h2
    · rename_i c hc
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h2
      exact ⟨c, hc, h2.1, h2.2⟩
    · cases h2
  · split at h3
    · rename_i c hc
      simp only [List.isEmpty_iff] at h3
      exact ⟨c, hc, h3⟩
    · cases h3
  · split at h4
    · rename_i c hc
      simp only [decide_eq_true_eq] at h4
      exact ⟨c, hc, h4⟩
    · cases h4

/-- **The deep modus ponens, from the records.** With the records of `VerifierRecords`, the
stored theorem `T : ∀ x : A, @Eq.{u} B (f x) t → P` (`B`, `f`, `t` the constants `bK`, `fK`,
`tK`), an argument `a` whose denotation `X` is in `⟦A⟧`, and `f a` denoting what `t` denotes:
`⟦P⟧` holds at `X`. -/
theorem holds_of_stored_true {kenv : KEnv} (M : Model V kenv) {bK tK fK : KKey} {u : Level}
    (hrec : VerifierRecords kenv bK tK fK u)
    {cv : ConstantVal .anon} {pf : KExpr} (hT : ConstantInfo.thmInfo cv pf ∈ kenv.consts)
    {A P : KExpr} {m₁ m₂ : BinderMeta}
    (hty : cv.type =
      .forallE A (.forallE (.app (.app (.app (.const eqName [u]) (.const bK []))
        (.app (.const fK []) (.bvar 0))) (.const tK [])) P m₂) m₁)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) {a : KExpr} {X TA : V}
    (ha : Denotes M.cval kenv φ ρ a X) (hA : Denotes M.cval kenv φ ρ A TA) (hX : X ∈ˢ TA)
    (hsame : ∃ Y, Denotes M.cval kenv φ ρ (.app (.const fK []) a) Y ∧
      Denotes M.cval kenv φ ρ (.const tK []) Y) :
    ∃ S z, Denotes M.cval kenv φ (push pt (push X ρ)) P S ∧ z ∈ˢ S := by
  obtain ⟨⟨ciB, hfB, hlB, htyB⟩, ⟨ciT, hfT, hlT, htyT⟩, ⟨ciF, hfF, hlF⟩, ⟨ciE, hfE, hlE⟩⟩ := hrec
  have hB : ∀ ρ', Denotes M.cval kenv φ ρ' (.const bK []) (M.cval bK φ) :=
    fun _ => (den_const0 hfB hlB).mpr rfl
  have ht : ∀ ρ', Denotes M.cval kenv φ ρ' (.const tK []) (M.cval tK φ) :=
    fun _ => (den_const0 hfT hlT).mpr rfl
  have hfd : ∀ ρ', Denotes M.cval kenv φ ρ' (.const fK []) (M.cval fK φ) :=
    fun _ => (den_const0 hfF hlF).mpr rfl
  have hE : ∀ ρ', Denotes M.cval kenv φ ρ' (.const eqName [u])
      (M.cval eqName (Level.substFn φ ciE.toConstantVal.levelParams [u])) :=
    fun _ => Denotes.const hfE (by rw [hlE]; rfl)
  -- `⟦B⟧ ∈ univ u`: `B`'s stored type is `Sort u`.
  have hBu : M.cval bK φ ∈ˢ univ (Level.eval φ u) := by
    obtain ⟨T, hTd, hm⟩ := M.mem ciB (find_mem hfB) φ ρ
    rw [htyB] at hTd
    rw [den_sort.mp hTd, find?_name hfB] at hm
    exact hm
  -- `⟦t⟧ ∈ ⟦B⟧`: `t`'s stored type is `B`.
  have htB : M.cval tK φ ∈ˢ M.cval bK φ := by
    obtain ⟨T, hTd, hm⟩ := M.mem ciT (find_mem hfT) φ ρ
    rw [htyT] at hTd
    rw [(den_const0 hfB hlB).mp hTd, find?_name hfT] at hm
    exact hm
  -- `⟦f⟧ X = ⟦t⟧`.
  have htrue : app (M.cval fK φ) X = M.cval tK φ := by
    obtain ⟨Y, hY₁, hY₂⟩ := hsame
    obtain ⟨F, A', hF, hA', rfl⟩ := IxCC.Grounding.den_app.mp hY₁
    have hFe := (den_const0 hfF hlF).mp hF
    have hAe := Denotes_functional hA' ha
    have hTe := (den_const0 hfT hlT).mp hY₂
    rw [hFe, hAe] at hTe
    exact hTe
  exact holds_of_verifier_true M hT hty φ ρ hA hX hE hB hBu hfd ht htB htrue

end IxCC.Correct.Ep1Bridge
