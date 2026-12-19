module

public import IxCK.Kernel.Rules.Rel
public import IxCK.Kernel.Rules.TransportKit
public import IxCK.Kernel.Rules.Transport

@[expose] public section

/-!
# Theorem-value erasure, `Red.deltaThm` elimination, and theorem-value-blind transport

In a partitioned check where assuming leaves store placeholder values for assumed
theorems (e.g. `.thmInfo cv (.sort .zero)`) while the owning leaf stores the real
annotated proof term (`.thmInfo cv jv`), exact `EnvExt` fails at assumed theorems.

Every compiled-checker move in `IxCK` (`CoreFast`, `CoreFinal`, `FinalCheck`,
`InductivesFast`) is blind to the `value` field of `.thmInfo cv value`; the unique
rule in `IxCK/Kernel/Rules/Rel.lean` that reads a stored theorem's value is
`Red.deltaThm` (retained for legacy hand-written IxVM compatibility).

This module isolates theorem-value-blind derivations cleanly without altering
`Rules/Rel.lean`:

* `ConstantInfo.eraseThmVal` replaces every `.thmInfo cv _` with `.thmInfo cv (.bvar 0)`
  (leaving every other constant unchanged), and `Env.eraseThmVals` maps it across an
  environment.
* Because `(Expr.bvar 0).looseBVarsBounded 0 = false`, `Red.deltaThm` is **vacuously
  uninhabited** in `env.eraseThmVals` (`Rules.no_deltaThm_eraseThmVals`).
* `EnvExtThmBlind env env'` is the theorem-value-blind environment extension relation
  (matching non-theorems identically, theorems on their `ConstantVal`, and projection
  tables up to erasure). It is characterized unconditionally by
  `EnvExtThmBlind env env' ↔ EnvExt env.eraseThmVals env'.eraseThmVals`.
* `RedND`, `DefEqND`, `InferND`, `CertsND`, `DefEqListND`, `EtaProjCertsND`, and
  `PiRedND` are the `Red.deltaThm`-free rules predicates (`Red env.eraseThmVals`, etc.).
  They weaken in one line along any `EnvExtThmBlind` and lift directly into full
  `Rules` at any `env'` satisfying `EnvExtThmBlind env env'` — including environments
  carrying real theorem proofs (`redND_to_red`, `defEqND_to_defEq`, `inferND_to_infer`).
-/

namespace Ix.Kernel

variable {md : Mode}

/-! ## Theorem-value erasure on `ConstantInfo` and `Env` -/

/-- Replace a stored theorem's value with the ill-scoped sentinel `Expr.bvar 0`,
which has `looseBVarsBounded 0 = false` so `Rules.Red.deltaThm` can never fire.
All other constant kinds are unchanged. -/
def ConstantInfo.eraseThmVal : ConstantInfo md → ConstantInfo md
  | .thmInfo cv _ => .thmInfo cv (.bvar 0)
  | c => c

@[simp] theorem ConstantInfo.eraseThmVal_toConstantVal (c : ConstantInfo md) :
    c.eraseThmVal.toConstantVal = c.toConstantVal := by
  cases c <;> rfl

@[simp] theorem ConstantInfo.eraseThmVal_name (c : ConstantInfo md) :
    c.eraseThmVal.name = c.name := by
  cases c <;> rfl

@[simp] theorem ConstantInfo.eraseThmVal_isTowerEntry (c : ConstantInfo md) :
    c.eraseThmVal.isTowerEntry = c.isTowerEntry := by
  cases c <;> rfl

@[simp] theorem ConstantInfo.eraseThmVal_idemp (c : ConstantInfo md) :
    c.eraseThmVal.eraseThmVal = c.eraseThmVal := by
  cases c <;> rfl

/-- Whether a stored constant is a theorem (the only constant kind affected by
`ConstantInfo.eraseThmVal`). -/
def ConstantInfo.isThm : ConstantInfo md → Bool
  | .thmInfo _ _ => true
  | _ => false

theorem ConstantInfo.isThm_false_iff {c : ConstantInfo md} :
    c.isThm = false ↔ ∀ cv v, c ≠ .thmInfo cv v := by
  cases c with
  | thmInfo cv v => exact ⟨(fun h => nomatch h), fun h => absurd rfl (h cv v)⟩
  | _ => exact ⟨(fun _ _ _ h => nomatch h), fun _ => rfl⟩

theorem ConstantInfo.eraseThmVal_of_nonThm {c : ConstantInfo md}
    (h : ∀ cv v, c ≠ .thmInfo cv v) : c.eraseThmVal = c := by
  cases c with
  | thmInfo cv v => exact absurd rfl (h cv v)
  | _ => rfl

theorem ConstantInfo.eraseThmVal_eq_thmInfo_iff {c : ConstantInfo md}
    {cv : ConstantVal md} {v : Expr md} :
    c.eraseThmVal = .thmInfo cv v ↔ v = .bvar 0 ∧ ∃ v₀, c = .thmInfo cv v₀ := by
  cases c with
  | thmInfo cv₀ v₀ =>
    constructor
    · intro h
      cases h
      exact ⟨rfl, v₀, rfl⟩
    · rintro ⟨rfl, _, h⟩
      cases h
      rfl
  | _ =>
    constructor
    · intro h; exact nomatch h
    · rintro ⟨_, _, h⟩; exact nomatch h

theorem ConstantInfo.eraseThmVal_eq_nonThm_iff {c c' : ConstantInfo md}
    (hnt : ∀ cv v, c' ≠ .thmInfo cv v) :
    c.eraseThmVal = c' ↔ c = c' := by
  cases c with
  | thmInfo cv v =>
    exact ⟨fun h => absurd h.symm (hnt cv (.bvar 0)), fun h => absurd h.symm (hnt cv v)⟩
  | _ => exact Iff.rfl

theorem ConstantInfo.eraseThmVal_eq_nonThm_mp {c c' : ConstantInfo md}
    (h : c.eraseThmVal = c') (hnt : c'.isThm = false) : c = c' :=
  (ConstantInfo.eraseThmVal_eq_nonThm_iff (ConstantInfo.isThm_false_iff.mp hnt)).mp h

theorem ConstantInfo.eraseThmVal_eq_iff {c₁ c₂ : ConstantInfo md} :
    c₁.eraseThmVal = c₂.eraseThmVal ↔
      (∃ cv v₁ v₂, c₁ = .thmInfo cv v₁ ∧ c₂ = .thmInfo cv v₂) ∨ c₁ = c₂ := by
  cases c₁ with
  | thmInfo cv₁ v₁ =>
    cases c₂ with
    | thmInfo cv₂ v₂ =>
      constructor
      · intro h
        have hcv : cv₁ = cv₂ := congrArg ConstantInfo.toConstantVal h
        subst hcv
        exact Or.inl ⟨cv₁, v₁, v₂, rfl, rfl⟩
      · rintro (⟨cv, w₁, w₂, h1, h2⟩ | h)
        · cases h1; cases h2; rfl
        · cases h; rfl
    | _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, _, h2⟩ | h)
        · exact nomatch h2
        · exact nomatch h
  | _ =>
    cases c₂ with
    | thmInfo _ _ =>
      constructor
      · intro h; exact nomatch h
      · rintro (⟨_, _, _, h1, _⟩ | h)
        · exact nomatch h1
        · exact nomatch h
    | _ =>
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨_, _, _, h1, _⟩ | h)
        · exact nomatch h1
        · exact h

/-- Erase all stored theorem values in an environment. -/
def Env.eraseThmVals (env : Env md) : Env md :=
  ⟨env.consts.map ConstantInfo.eraseThmVal⟩

private theorem list_find?_map_pred {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (hpq : ∀ a, p (f a) = q a) : ∀ (xs : List α), (xs.map f).find? p = (xs.find? q).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.find?_cons, hpq]
    cases q x with
    | true => rfl
    | false => exact list_find?_map_pred f p q hpq xs

theorem Env.find?_eraseThmVals (env : Env md) (k : Key md) :
    env.eraseThmVals.find? k = (env.find? k).map ConstantInfo.eraseThmVal := by
  unfold Env.eraseThmVals Env.find?
  exact list_find?_map_pred ConstantInfo.eraseThmVal (·.name == k) (·.name == k)
    (fun c => by simp only [ConstantInfo.eraseThmVal_name]) env.consts

theorem Env.eraseThmVals_idemp (env : Env md) :
    env.eraseThmVals.eraseThmVals = env.eraseThmVals := by
  unfold Env.eraseThmVals
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact ConstantInfo.eraseThmVal_idemp c

theorem Env.eraseThmVals_cons (c : ConstantInfo md) (env : Env md) :
    (⟨c :: env.consts⟩ : Env md).eraseThmVals = ⟨c.eraseThmVal :: env.eraseThmVals.consts⟩ := rfl

theorem Env.eraseThmVals_append (cs : List (ConstantInfo md)) (env : Env md) :
    (⟨cs ++ env.consts⟩ : Env md).eraseThmVals =
      ⟨cs.map ConstantInfo.eraseThmVal ++ env.eraseThmVals.consts⟩ := by
  simp only [Env.eraseThmVals, List.map_append]

theorem Env.find?_eraseThmVals_eq_none_iff (env : Env md) (k : Key md) :
    env.eraseThmVals.find? k = none ↔ env.find? k = none := by
  rw [Env.find?_eraseThmVals, Option.map_eq_none_iff]

theorem Env.find?_eraseThmVals_isSome (env : Env md) (k : Key md) :
    (env.eraseThmVals.find? k).isSome = (env.find? k).isSome := by
  rw [Env.find?_eraseThmVals, Option.isSome_map]

theorem Env.find?_eraseThmVals_isNone (env : Env md) (k : Key md) :
    (env.eraseThmVals.find? k).isNone = (env.find? k).isNone := by
  rw [Env.find?_eraseThmVals, Option.isNone_map]

theorem Env.find?_eraseThmVals_thmInfo {env : Env md} {k : Key md}
    {cv : ConstantVal md} {v : Expr md}
    (h : env.eraseThmVals.find? k = some (.thmInfo cv v)) :
    v = .bvar 0 ∧ ∃ v₀, env.find? k = some (.thmInfo cv v₀) := by
  rw [Env.find?_eraseThmVals] at h
  obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, v₀, rfl⟩ := ConstantInfo.eraseThmVal_eq_thmInfo_iff.mp hce
  exact ⟨rfl, v₀, hc⟩

theorem Env.find?_eraseThmVals_nonThm_iff {env : Env md} {k : Key md} {c : ConstantInfo md}
    (hnt : ∀ cv v, c ≠ .thmInfo cv v) :
    env.eraseThmVals.find? k = some c ↔ env.find? k = some c := by
  rw [Env.find?_eraseThmVals, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c₀, hc₀, heq⟩
    rw [ConstantInfo.eraseThmVal_eq_nonThm_iff hnt] at heq
    subst heq
    exact hc₀
  · intro hc
    exact ⟨c, hc, ConstantInfo.eraseThmVal_of_nonThm hnt⟩

theorem Env.find?_eraseThmVals_nonThm_mp {env : Env md} {k : Key md} {c : ConstantInfo md}
    (hf : env.eraseThmVals.find? k = some c) (hnt : c.isThm = false) :
    env.find? k = some c :=
  (Env.find?_eraseThmVals_nonThm_iff (ConstantInfo.isThm_false_iff.mp hnt)).mp hf

theorem Env.find?_eraseThmVals_nonThm_mpr {env : Env md} {k : Key md} {c : ConstantInfo md}
    (hf : env.find? k = some c) (hnt : c.isThm = false) :
    env.eraseThmVals.find? k = some c :=
  (Env.find?_eraseThmVals_nonThm_iff (ConstantInfo.isThm_false_iff.mp hnt)).mpr hf

theorem Env.findProj?_eraseThmVals (env : Env md) (T : Key md) (i : Nat) :
    env.eraseThmVals.findProj? T i = env.findProj? T i := by
  unfold Env.findProj?
  rw [Env.find?_eraseThmVals]
  cases env.find? (projTableName T) with
  | none => rfl
  | some c => cases c <;> rfl

theorem Expr.constsResolve_eraseThmVals (env : Env md) :
    ∀ e : Expr md, e.constsResolve env.eraseThmVals = e.constsResolve env
  | .bvar _ | .sort _ => rfl
  | .lit (.natVal _) => by
    simp only [Expr.constsResolve, Env.find?_eraseThmVals_isSome]
  | .lit (.strVal _) => by
    simp only [Expr.constsResolve, Env.find?_eraseThmVals_isSome]
  | .const n _ => by
    simp only [Expr.constsResolve, Env.find?_eraseThmVals_isSome]
  | .fvar _ ty => Expr.constsResolve_eraseThmVals env ty
  | .app f a => by
    simp only [Expr.constsResolve, Expr.constsResolve_eraseThmVals env f,
      Expr.constsResolve_eraseThmVals env a]
  | .lam ty b _ => by
    simp only [Expr.constsResolve, Expr.constsResolve_eraseThmVals env ty,
      Expr.constsResolve_eraseThmVals env b]
  | .forallE ty b _ => by
    simp only [Expr.constsResolve, Expr.constsResolve_eraseThmVals env ty,
      Expr.constsResolve_eraseThmVals env b]
  | .letE ty v b _ => by
    simp only [Expr.constsResolve, Expr.constsResolve_eraseThmVals env ty,
      Expr.constsResolve_eraseThmVals env v, Expr.constsResolve_eraseThmVals env b]
  | .proj s _ e => by
    simp only [Expr.constsResolve, Env.find?_eraseThmVals_isSome,
      Expr.constsResolve_eraseThmVals env e]

/-! ## Lookup-level invariance for all Rules-tier readers -/

private theorem option_map_eraseThmVal_eq_of_pred {o₁ o₂ : Option (ConstantInfo md)}
    (h : o₁.map ConstantInfo.eraseThmVal = o₂.map ConstantInfo.eraseThmVal)
    {α : Type} (p : Option (ConstantInfo md) → α)
    (hp : ∀ cv v₁ v₂, p (some (.thmInfo cv v₁)) = p (some (.thmInfo cv v₂))) :
    p o₁ = p o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some _ => exact nomatch h
  | some c₁ =>
    cases o₂ with
    | none => exact nomatch h
    | some c₂ =>
      simp only [Option.map_some, Option.some.injEq] at h
      rcases ConstantInfo.eraseThmVal_eq_iff.mp h with ⟨cv, v₁, v₂, rfl, rfl⟩ | rfl
      · exact hp cv v₁ v₂
      · rfl

theorem headTypePW_of_thmEquiv {f₁ f₂ : Key md → Option (ConstantInfo md)}
    (hf : ∀ k, (f₁ k).map ConstantInfo.eraseThmVal = (f₂ k).map ConstantInfo.eraseThmVal)
    (e : Expr md) (n : Nat) : headTypePW f₁ e n = headTypePW f₂ e n := by
  cases e with
  | const I us =>
    simp only [headTypePW]
    exact option_map_eraseThmVal_eq_of_pred (hf I)
      (fun o => match o with
        | some ci =>
          if ci.isTowerEntry then none
          else
            let cv := ci.toConstantVal
            if us.length = cv.levelParams.length then
              (residualPW (cv.type.peelNeverPis n)).map (Level.substPW cv.levelParams us)
            else none
        | none => none)
      (fun _ _ _ => rfl)
  | _ => rfl

theorem typeSortPW_of_thmEquiv {f₁ f₂ : Key md → Option (ConstantInfo md)}
    (hf : ∀ k, (f₁ k).map ConstantInfo.eraseThmVal = (f₂ k).map ConstantInfo.eraseThmVal)
    (T : Expr md) : typeSortPW f₁ T = typeSortPW f₂ T := by
  unfold typeSortPW
  cases T with
  | forallE _ _ _ | sort _ => rfl
  | _ => dsimp only; exact headTypePW_of_thmEquiv hf _ _

theorem headProofPW_of_thmEquiv {f₁ f₂ : Key md → Option (ConstantInfo md)}
    (hf : ∀ k, (f₁ k).map ConstantInfo.eraseThmVal = (f₂ k).map ConstantInfo.eraseThmVal)
    (e : Expr md) : headProofPW f₁ e = headProofPW f₂ e := by
  cases e with
  | const c us =>
    simp only [headProofPW]
    have hts : ∀ ty, typeSortPW f₁ ty = typeSortPW f₂ ty := typeSortPW_of_thmEquiv hf
    cases h1 : f₁ c with
    | none =>
      have h2 := hf c
      rw [h1] at h2
      cases h2' : f₂ c with
      | none => rfl
      | some _ => rw [h2'] at h2; exact nomatch h2
    | some ci₁ =>
      have h2 := hf c
      rw [h1] at h2
      cases h2' : f₂ c with
      | none => rw [h2'] at h2; exact nomatch h2
      | some ci₂ =>
        rw [h2'] at h2
        simp only [Option.map_some, Option.some.injEq] at h2
        have ht : ci₁.isTowerEntry = ci₂.isTowerEntry := by
          rw [← ConstantInfo.eraseThmVal_isTowerEntry ci₁, h2, ConstantInfo.eraseThmVal_isTowerEntry]
        have hcv : ci₁.toConstantVal = ci₂.toConstantVal := by
          rw [← ConstantInfo.eraseThmVal_toConstantVal ci₁, h2, ConstantInfo.eraseThmVal_toConstantVal]
        simp only [ht, hcv, hts]
  | fvar _ ty =>
    simp only [headProofPW]
    exact typeSortPW_of_thmEquiv hf ty
  | _ => rfl

theorem proofPW_of_thmEquiv {f₁ f₂ : Key md → Option (ConstantInfo md)}
    (hf : ∀ k, (f₁ k).map ConstantInfo.eraseThmVal = (f₂ k).map ConstantInfo.eraseThmVal)
    (a : Expr md) : proofPW f₁ a = proofPW f₂ a := by
  unfold proofPW
  cases a with
  | lam _ _ _ => rfl
  | _ => dsimp only; exact headProofPW_of_thmEquiv hf _

theorem isProofFast_of_thmEquiv {f₁ f₂ : Key md → Option (ConstantInfo md)}
    (hf : ∀ k, (f₁ k).map ConstantInfo.eraseThmVal = (f₂ k).map ConstantInfo.eraseThmVal)
    (a : Expr md) : isProofFast f₁ a = isProofFast f₂ a := by
  unfold isProofFast
  rw [proofPW_of_thmEquiv hf]

theorem notProofFast_of_thmEquiv {f₁ f₂ : Key md → Option (ConstantInfo md)}
    (hf : ∀ k, (f₁ k).map ConstantInfo.eraseThmVal = (f₂ k).map ConstantInfo.eraseThmVal)
    (a : Expr md) : notProofFast f₁ a = notProofFast f₂ a := by
  unfold notProofFast
  rw [proofPW_of_thmEquiv hf]

theorem towerSlotsAll_eraseThmVals (env : Env md) (T : Key md) (nF : Nat) :
    towerSlotsAll env.eraseThmVals T nF = towerSlotsAll env T nF := by
  unfold towerSlotsAll
  simp only [Env.findProj?_eraseThmVals]

theorem etaProjs_eraseThmVals (env : Env md) (T : Key md) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjs env.eraseThmVals T us targs b nF = etaProjs env T us targs b nF := by
  unfold etaProjs
  rw [towerSlotsAll_eraseThmVals]

theorem etaFabArgsE_eraseThmVals (env : Env md) (T : Key md) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaFabArgsE env.eraseThmVals T us targs b nF = etaFabArgsE env T us targs b nF := by
  unfold etaFabArgsE
  rw [etaProjs_eraseThmVals]

private theorem list_all_congr {α : Type} {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.all p = xs.all q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x List.mem_cons_self,
      list_all_congr (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem recSlotsAll_eraseThmVals (env : Env md) (T : Key md) (nF : Nat) :
    recSlotsAll env.eraseThmVals T nF = recSlotsAll env T nF := by
  unfold recSlotsAll
  apply list_all_congr
  intro j _
  rw [Env.find?_eraseThmVals]
  cases env.find? (projFnName T j) with
  | none => rfl
  | some c => cases c <;> rfl

theorem natLitSupported_eraseThmVals (env : Env md) :
    natLitSupported env.eraseThmVals = natLitSupported env := by
  unfold natLitSupported
  have h1 : natIndOk (env.eraseThmVals.find? natName) = natIndOk (env.find? natName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? natName with | none => rfl | some c => cases c <;> rfl
  have h2 : natZeroOk (env.eraseThmVals.find? natZeroName) = natZeroOk (env.find? natZeroName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? natZeroName with | none => rfl | some c => cases c <;> rfl
  have h3 : natSuccOk (env.eraseThmVals.find? natSuccName) = natSuccOk (env.find? natSuccName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? natSuccName with | none => rfl | some c => cases c <;> rfl
  rw [h1, h2, h3]

theorem strLitSupported_eraseThmVals (env : Env md) :
    strLitSupported env.eraseThmVals = strLitSupported env := by
  unfold strLitSupported
  rw [natLitSupported_eraseThmVals]
  have h1 : stringTyOk (env.eraseThmVals.find? stringName) = stringTyOk (env.find? stringName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? stringName with | none => rfl | some c => cases c <;> rfl
  have h2 : stringOfListTyOk (env.eraseThmVals.find? stringOfListName) = stringOfListTyOk (env.find? stringOfListName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? stringOfListName with | none => rfl | some c => cases c <;> rfl
  have h3 : listTyOk (env.eraseThmVals.find? listName) = listTyOk (env.find? listName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? listName with | none => rfl | some c => cases c <;> rfl
  have h4 : listNilTyOk (env.eraseThmVals.find? listNilName) = listNilTyOk (env.find? listNilName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? listNilName with | none => rfl | some c => cases c <;> rfl
  have h5 : listConsTyOk (env.eraseThmVals.find? listConsName) = listConsTyOk (env.find? listConsName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? listConsName with | none => rfl | some c => cases c <;> rfl
  have h6 : charTyOk (env.eraseThmVals.find? charName) = charTyOk (env.find? charName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? charName with | none => rfl | some c => cases c <;> rfl
  have h7 : charOfNatTyOk (env.eraseThmVals.find? charOfNatName) = charOfNatTyOk (env.find? charOfNatName) := by
    rw [Env.find?_eraseThmVals]; cases env.find? charOfNatName with | none => rfl | some c => cases c <;> rfl
  rw [h1, h2, h3, h4, h5, h6, h7]

theorem natOpStored_eraseThmVals (env : Env md) (c : Key md) :
    natOpStored env.eraseThmVals c = natOpStored env c := by
  unfold natOpStored
  rw [Env.find?_eraseThmVals]
  cases env.find? c with
  | none => rfl
  | some ci => cases ci <;> rfl

theorem natAddTyOk_eraseThmVals (env : Env md) (k : Key md) :
    Rules.natAddTyOk (env.eraseThmVals.find? k) = Rules.natAddTyOk (env.find? k) := by
  rw [Env.find?_eraseThmVals]
  cases env.find? k with
  | none => rfl
  | some ci => cases ci <;> rfl

theorem unfoldDefinition_eraseThmVals (env : Env md) (e : Expr md) :
    unfoldDefinition env.eraseThmVals e = unfoldDefinition env e := by
  unfold unfoldDefinition
  cases e.getAppFn with
  | const n us =>
    dsimp only
    rw [Env.find?_eraseThmVals]
    cases env.find? n with
    | none => rfl
    | some ci => cases ci <;> rfl
  | _ => rfl

theorem isUnitLikeTy_eraseThmVals (env : Env md) (e : Expr md) :
    isUnitLikeTy env.eraseThmVals e = isUnitLikeTy env e := by
  cases e with
  | const c us =>
    simp only [isUnitLikeTy]
    congr 1
    · congr 1
      rw [Env.find?_eraseThmVals]
      cases env.find? punitName with | none => rfl | some ci => cases ci <;> rfl
    · rw [Env.find?_eraseThmVals]
      cases env.find? punitRecName with | none => rfl | some ci => cases ci <;> rfl
  | _ => rfl

theorem isProofFast_eraseThmVals (env : Env md) (a : Expr md) :
    isProofFast env.eraseThmVals.find? a = isProofFast env.find? a :=
  isProofFast_of_thmEquiv (fun k => by
    rw [Env.find?_eraseThmVals]
    cases env.find? k with
    | none => rfl
    | some c => exact congrArg some (ConstantInfo.eraseThmVal_idemp c)) a

/-! ## Theorem-value-blind equivalence and extension (`EnvThmEquiv`, `EnvExtThmBlind`) -/

/-- Two environments agree on every lookup up to stored theorem values. -/
def EnvThmEquiv (env₁ env₂ : Env md) : Prop :=
  ∀ k : Key md,
    (env₁.find? k).map ConstantInfo.eraseThmVal =
      (env₂.find? k).map ConstantInfo.eraseThmVal

namespace EnvThmEquiv

theorem refl (env : Env md) : EnvThmEquiv env env := fun _ => rfl

theorem symm {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) : EnvThmEquiv env₂ env₁ :=
  fun k => (h k).symm

theorem trans {env₁ env₂ env₃ : Env md}
    (h₁ : EnvThmEquiv env₁ env₂) (h₂ : EnvThmEquiv env₂ env₃) : EnvThmEquiv env₁ env₃ :=
  fun k => (h₁ k).trans (h₂ k)

theorem of_eraseThmVals_right (env : Env md) : EnvThmEquiv env env.eraseThmVals := by
  intro k
  rw [Env.find?_eraseThmVals]
  cases env.find? k with
  | none => rfl
  | some c => exact congrArg some (ConstantInfo.eraseThmVal_idemp c).symm

theorem of_eraseThmVals_left (env : Env md) : EnvThmEquiv env.eraseThmVals env :=
  (of_eraseThmVals_right env).symm

theorem cons_same {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) (c : ConstantInfo md) :
    EnvThmEquiv ⟨c :: env₁.consts⟩ ⟨c :: env₂.consts⟩ := by
  intro k
  simp only [Env.find?, List.find?_cons]
  cases (c.name == k) with
  | true => rfl
  | false => exact h k

theorem cons_thm_replace {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (cv : ConstantVal md) (v₁ v₂ : Expr md) :
    EnvThmEquiv ⟨.thmInfo cv v₁ :: env₁.consts⟩ ⟨.thmInfo cv v₂ :: env₂.consts⟩ := by
  intro k
  simp only [Env.find?, List.find?_cons, ConstantInfo.name, ConstantInfo.toConstantVal]
  cases (cv.name == k) with
  | true => rfl
  | false => exact h k

theorem append_same {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) :
    ∀ (cs : List (ConstantInfo md)),
      EnvThmEquiv ⟨cs ++ env₁.consts⟩ ⟨cs ++ env₂.consts⟩
  | [] => h
  | c :: cs => (append_same h cs).cons_same c

theorem toEnvExt_eraseThmVals {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) :
    EnvExt env₁.eraseThmVals env₂.eraseThmVals where
  find := fun {k} {_} hf => by
    rw [Env.find?_eraseThmVals] at hf ⊢
    rw [← h k]
    exact hf
  tables := fun {T} _ _ _ => by
    rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, h (projTableName T)]

theorem find?_eq_none_iff {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) (k : Key md) :
    env₁.find? k = none ↔ env₂.find? k = none := by
  rw [← Option.map_eq_none_iff (f := ConstantInfo.eraseThmVal), h k, Option.map_eq_none_iff]

theorem find?_isSome {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) (k : Key md) :
    (env₁.find? k).isSome = (env₂.find? k).isSome := by
  rw [← Option.isSome_map (f := ConstantInfo.eraseThmVal), h k, Option.isSome_map]

theorem find?_isNone {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) (k : Key md) :
    (env₁.find? k).isNone = (env₂.find? k).isNone := by
  rw [← Option.isNone_map (f := ConstantInfo.eraseThmVal), h k, Option.isNone_map]

theorem findProj?_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) (T : Key md) (i : Nat) :
    env₁.findProj? T i = env₂.findProj? T i := by
  rw [← Env.findProj?_eraseThmVals env₁, ← Env.findProj?_eraseThmVals env₂]
  unfold Env.findProj?
  rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals, h (projTableName T)]

theorem find_cases {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) (k : Key md) :
    (env₁.find? k = none ∧ env₂.find? k = none) ∨
    (∃ cv v₁ v₂, env₁.find? k = some (.thmInfo cv v₁) ∧ env₂.find? k = some (.thmInfo cv v₂)) ∨
    (∃ c, env₁.find? k = some c ∧ env₂.find? k = some c) := by
  have hk := h k
  cases h1 : env₁.find? k with
  | none =>
    rw [h1] at hk
    cases h2 : env₂.find? k with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some _ => rw [h2] at hk; exact nomatch hk
  | some c₁ =>
    rw [h1] at hk
    cases h2 : env₂.find? k with
    | none => rw [h2] at hk; exact nomatch hk
    | some c₂ =>
      rw [h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      rcases ConstantInfo.eraseThmVal_eq_iff.mp hk with ⟨cv, v₁, v₂, rfl, rfl⟩ | rfl
      · exact Or.inr (Or.inl ⟨cv, v₁, v₂, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨c₁, rfl, rfl⟩)

theorem find?_nonThm_iff {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {k : Key md} {c : ConstantInfo md} (hnt : ∀ cv v, c ≠ .thmInfo cv v) :
    env₁.find? k = some c ↔ env₂.find? k = some c := by
  rw [← Env.find?_eraseThmVals_nonThm_iff (env := env₁) hnt,
    ← Env.find?_eraseThmVals_nonThm_iff (env := env₂) hnt,
    Env.find?_eraseThmVals, Env.find?_eraseThmVals, h k]

theorem find?_nonThm_mp {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {k : Key md} {c : ConstantInfo md}
    (hf : env₁.find? k = some c) (hnt : c.isThm = false) :
    env₂.find? k = some c :=
  (h.find?_nonThm_iff (ConstantInfo.isThm_false_iff.mp hnt)).mp hf

theorem find?_nonThm_mpr {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {k : Key md} {c : ConstantInfo md}
    (hf : env₂.find? k = some c) (hnt : c.isThm = false) :
    env₁.find? k = some c :=
  (h.find?_nonThm_iff (ConstantInfo.isThm_false_iff.mp hnt)).mpr hf

theorem find?_thmInfo_iff {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {k : Key md} {cv : ConstantVal md} :
    (∃ v, env₁.find? k = some (.thmInfo cv v)) ↔ (∃ v, env₂.find? k = some (.thmInfo cv v)) := by
  constructor
  · rintro ⟨v, hv⟩
    have h1 : env₂.eraseThmVals.find? k = some (.thmInfo cv (.bvar 0)) := by
      rw [Env.find?_eraseThmVals, ← h k, hv]; rfl
    exact (Env.find?_eraseThmVals_thmInfo h1).2
  · rintro ⟨v, hv⟩
    have h1 : env₁.eraseThmVals.find? k = some (.thmInfo cv (.bvar 0)) := by
      rw [Env.find?_eraseThmVals, h k, hv]; rfl
    exact (Env.find?_eraseThmVals_thmInfo h1).2

theorem constsResolve_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂) (e : Expr md) :
    e.constsResolve env₁ = e.constsResolve env₂ := by
  have his : ∀ k, (env₁.find? k).isSome = (env₂.find? k).isSome := h.find?_isSome
  induction e with
  | bvar _ | sort _ => rfl
  | lit l =>
    cases l with
    | natVal _ => simp only [Expr.constsResolve, his]
    | strVal _ => simp only [Expr.constsResolve, his]
  | const n _ => simp only [Expr.constsResolve, his]
  | fvar _ ty ih => exact ih
  | app f a ihf iha => simp only [Expr.constsResolve, ihf, iha]
  | lam ty b _ iht ihb => simp only [Expr.constsResolve, iht, ihb]
  | forallE ty b _ iht ihb => simp only [Expr.constsResolve, iht, ihb]
  | letE ty v b _ iht ihv ihb => simp only [Expr.constsResolve, iht, ihv, ihb]
  | proj s _ e ih => simp only [Expr.constsResolve, his, ih]

end EnvThmEquiv

/-- **Theorem-value-blind environment extension**: every non-theorem constant
present in `env` is present identically in `env'`; every theorem present in `env`
is present in `env'` with the exact same `ConstantVal` (possibly a different proof
or placeholder value); and every stored inductive's projection table agrees up to
theorem-value erasure. -/
structure EnvExtThmBlind (env env' : Env md) : Prop where
  find : ∀ {k : Key md} {c : ConstantInfo md}, env.find? k = some c →
    match c with
    | .thmInfo cv _ => ∃ v', env'.find? k = some (.thmInfo cv v')
    | _ => env'.find? k = some c
  tables : ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
    env.find? T = some (.indInfo cv caps) →
      (env'.find? (projTableName T)).map ConstantInfo.eraseThmVal =
        (env.find? (projTableName T)).map ConstantInfo.eraseThmVal

namespace EnvExtThmBlind

theorem refl (env : Env md) : EnvExtThmBlind env env where
  find := fun {k} {c} h => by cases c with | thmInfo _ v => exact ⟨v, h⟩ | _ => exact h
  tables := fun _ => rfl

theorem of_envExt {env env' : Env md} (h : EnvExt env env') : EnvExtThmBlind env env' where
  find := fun {k} {c} hf => by
    cases c with
    | thmInfo _ v => exact ⟨v, h.find hf⟩
    | _ => exact h.find hf
  tables := fun hT => congrArg (Option.map ConstantInfo.eraseThmVal) (h.tables hT)

theorem of_thmEquiv {env env' : Env md} (h : EnvThmEquiv env env') : EnvExtThmBlind env env' where
  find := fun {k} {c} hf => by
    cases c with
    | thmInfo cv v => exact (h.find?_thmInfo_iff (k := k) (cv := cv)).mp ⟨v, hf⟩
    | axiomInfo _ => exact h.find?_nonThm_mp hf rfl
    | defnInfo _ _ _ => exact h.find?_nonThm_mp hf rfl
    | indInfo _ _ => exact h.find?_nonThm_mp hf rfl
    | ctorInfo _ _ _ => exact h.find?_nonThm_mp hf rfl
    | recInfo _ _ _ _ => exact h.find?_nonThm_mp hf rfl
    | projInfo _ => exact h.find?_nonThm_mp hf rfl
  tables := fun {T} _ _ _ => (h (projTableName T)).symm

theorem of_eraseThmVals_left (env : Env md) : EnvExtThmBlind env.eraseThmVals env :=
  of_thmEquiv (EnvThmEquiv.of_eraseThmVals_left env)

theorem of_eraseThmVals_right (env : Env md) : EnvExtThmBlind env env.eraseThmVals :=
  of_thmEquiv (EnvThmEquiv.of_eraseThmVals_right env)

theorem trans {env env' env'' : Env md}
    (h₁ : EnvExtThmBlind env env') (h₂ : EnvExtThmBlind env' env'') :
    EnvExtThmBlind env env'' where
  find := fun {k} {c} hf => by
    cases c with
    | thmInfo cv _ =>
      obtain ⟨v', hv'⟩ := h₁.find hf
      exact h₂.find hv'
    | axiomInfo _ => exact h₂.find (h₁.find hf)
    | defnInfo _ _ _ => exact h₂.find (h₁.find hf)
    | indInfo _ _ => exact h₂.find (h₁.find hf)
    | ctorInfo _ _ _ => exact h₂.find (h₁.find hf)
    | recInfo _ _ _ _ => exact h₂.find (h₁.find hf)
    | projInfo _ => exact h₂.find (h₁.find hf)
  tables := fun hT => by
    rw [h₂.tables (h₁.find hT), h₁.tables hT]

/-- Exact characterization: `EnvExtThmBlind env env'` holds iff `env'.eraseThmVals`
is a standard `EnvExt` of `env.eraseThmVals`. -/
theorem toEnvExt_eraseThmVals {env env' : Env md} (h : EnvExtThmBlind env env') :
    EnvExt env.eraseThmVals env'.eraseThmVals where
  find := fun {k} {c} hf => by
    rw [Env.find?_eraseThmVals] at hf ⊢
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hf
    cases c₀ with
    | thmInfo cv _ =>
      obtain ⟨v', hv'⟩ := h.find hc₀
      rw [hv']
      rfl
    | axiomInfo _ => rw [h.find hc₀]; rfl
    | defnInfo _ _ _ => rw [h.find hc₀]; rfl
    | indInfo _ _ => rw [h.find hc₀]; rfl
    | ctorInfo _ _ _ => rw [h.find hc₀]; rfl
    | recInfo _ _ _ _ => rw [h.find hc₀]; rfl
    | projInfo _ => rw [h.find hc₀]; rfl
  tables := fun {T} {cv} {caps} hT => by
    have hT₀ : env.find? T = some (.indInfo cv caps) :=
      Env.find?_eraseThmVals_nonThm_mp hT rfl
    rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals]
    exact h.tables hT₀

theorem of_envExt_eraseThmVals {env env' : Env md}
    (h : EnvExt env.eraseThmVals env'.eraseThmVals) : EnvExtThmBlind env env' where
  find := fun {k} {c} hf => by
    have hfE : env'.eraseThmVals.find? k = some c.eraseThmVal :=
      h.find (by rw [Env.find?_eraseThmVals, hf]; rfl)
    cases c with
    | thmInfo cv _ =>
      exact (Env.find?_eraseThmVals_thmInfo hfE).2
    | axiomInfo _ => exact Env.find?_eraseThmVals_nonThm_mp hfE rfl
    | defnInfo _ _ _ => exact Env.find?_eraseThmVals_nonThm_mp hfE rfl
    | indInfo _ _ => exact Env.find?_eraseThmVals_nonThm_mp hfE rfl
    | ctorInfo _ _ _ => exact Env.find?_eraseThmVals_nonThm_mp hfE rfl
    | recInfo _ _ _ _ => exact Env.find?_eraseThmVals_nonThm_mp hfE rfl
    | projInfo _ => exact Env.find?_eraseThmVals_nonThm_mp hfE rfl
  tables := fun {T} {cv} {caps} hT => by
    have hT₀ : env.eraseThmVals.find? T = some (.indInfo cv caps) :=
      Env.find?_eraseThmVals_nonThm_mpr hT rfl
    have ht := h.tables hT₀
    rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals] at ht
    exact ht

theorem iff_envExt_eraseThmVals {env env' : Env md} :
    EnvExtThmBlind env env' ↔ EnvExt env.eraseThmVals env'.eraseThmVals :=
  ⟨toEnvExt_eraseThmVals, of_envExt_eraseThmVals⟩

theorem find_nonThm {env env' : Env md} (h : EnvExtThmBlind env env')
    {k : Key md} {c : ConstantInfo md}
    (hf : env.find? k = some c) (hnt : c.isThm = false) : env'.find? k = some c := by
  have hfE := h.toEnvExt_eraseThmVals.find (Env.find?_eraseThmVals_nonThm_mpr hf hnt)
  exact Env.find?_eraseThmVals_nonThm_mp hfE hnt

theorem find_erase_nonThm {env env' : Env md} (h : EnvExtThmBlind env env')
    {k : Key md} {c : ConstantInfo md}
    (hf : env.eraseThmVals.find? k = some c) (hnt : c.isThm = false) : env'.find? k = some c :=
  h.find_nonThm (Env.find?_eraseThmVals_nonThm_mp hf hnt) hnt

theorem find_erase_any {env env' : Env md} (h : EnvExtThmBlind env env')
    {k : Key md} {c : ConstantInfo md} (hf : env.eraseThmVals.find? k = some c) :
    ∃ c', env'.find? k = some c' ∧ c'.isTowerEntry = c.isTowerEntry ∧
      c'.toConstantVal = c.toConstantVal := by
  have hf' := h.toEnvExt_eraseThmVals.find hf
  rw [Env.find?_eraseThmVals] at hf'
  obtain ⟨c', hc', heq⟩ := Option.map_eq_some_iff.mp hf'
  refine ⟨c', hc', ?_, ?_⟩
  · rw [← ConstantInfo.eraseThmVal_isTowerEntry c', heq]
  · rw [← ConstantInfo.eraseThmVal_toConstantVal c', heq]

theorem findProj?_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    {sn : Key md} {i : Nat} {entry : ProjEntry md}
    (hp : env.eraseThmVals.findProj? sn i = some entry) : env'.findProj? sn i = some entry := by
  rw [← Env.findProj?_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.findProj? hp

theorem findProj?_eq {env env' : Env md} (h : EnvExtThmBlind env env')
    {T : Key md} {cv : ConstantVal md} {caps : IndCaps md}
    (hT : env.find? T = some (.indInfo cv caps)) (j : Nat) :
    env'.findProj? T j = env.findProj? T j := by
  rw [← Env.findProj?_eraseThmVals env', ← Env.findProj?_eraseThmVals env]
  exact h.toEnvExt_eraseThmVals.findProj?_eq (Env.find?_eraseThmVals_nonThm_mpr hT rfl) j

theorem towerSlotsAll_eq_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    {T : Key md} {cv : ConstantVal md} {caps : IndCaps md}
    (hT : env.eraseThmVals.find? T = some (.indInfo cv caps)) (nF : Nat) :
    towerSlotsAll env' T nF = towerSlotsAll env.eraseThmVals T nF := by
  rw [← towerSlotsAll_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.towerSlotsAll_eq hT nF

theorem etaProjs_eq_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    {T : Key md} {cv : ConstantVal md} {caps : IndCaps md}
    (hT : env.eraseThmVals.find? T = some (.indInfo cv caps)) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjs env' T us targs b nF = etaProjs env.eraseThmVals T us targs b nF := by
  rw [← etaProjs_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.etaProjs_eq hT us targs b nF

theorem etaFabArgsE_eq_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    {T : Key md} {cv : ConstantVal md} {caps : IndCaps md}
    (hT : env.eraseThmVals.find? T = some (.indInfo cv caps)) (us : List Level)
    (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaFabArgsE env' T us targs b nF = etaFabArgsE env.eraseThmVals T us targs b nF := by
  rw [← etaFabArgsE_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.etaFabArgsE_eq hT us targs b nF

theorem recSlotsAll_mono_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    {T : Key md} {nF : Nat} (hs : recSlotsAll env.eraseThmVals T nF = true) :
    recSlotsAll env' T nF = true := by
  rw [← recSlotsAll_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.recSlotsAll_mono hs

theorem natLitSupported_mono_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    (hs : natLitSupported env.eraseThmVals = true) : natLitSupported env' = true := by
  rw [← natLitSupported_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.natLitSupported_mono hs

theorem strLitSupported_mono_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    (hs : strLitSupported env.eraseThmVals = true) : strLitSupported env' = true := by
  rw [← strLitSupported_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.strLitSupported_mono hs

theorem natOpStored_mono_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    {c : Key md} (hs : natOpStored env.eraseThmVals c = true) : natOpStored env' c = true := by
  rw [← natOpStored_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.natOpStored_mono hs

theorem natAddTyOk_mono_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    (hs : Rules.natAddTyOk (env.eraseThmVals.find? natAddName) = true) :
    Rules.natAddTyOk (env'.find? natAddName) = true := by
  rw [← natAddTyOk_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.opt_mono (p := Rules.natAddTyOk) hs rfl

theorem unfoldDefinition_mono_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    {e e' : Expr md} (hu : unfoldDefinition env.eraseThmVals e = some e') :
    unfoldDefinition env' e = some e' := by
  rw [← unfoldDefinition_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.unfoldDefinition_mono hu

theorem isUnitLikeTy_mono_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    {e : Expr md} (hs : isUnitLikeTy env.eraseThmVals e = true) :
    isUnitLikeTy env' e = true := by
  rw [← isUnitLikeTy_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.isUnitLikeTy_mono hs

theorem isProofFast_mono_of_erase {env env' : Env md} (h : EnvExtThmBlind env env')
    {a : Expr md} (hs : isProofFast env.eraseThmVals.find? a = true) :
    isProofFast env'.find? a = true := by
  rw [← isProofFast_eraseThmVals env']
  exact h.toEnvExt_eraseThmVals.isProofFast_mono hs

end EnvExtThmBlind

/-! ## `Red.deltaThm`-free rules predicates (`RedND`, `DefEqND`, `InferND`) and direct lift -/

namespace Rules

/-- **`Red.deltaThm` is vacuously impossible in `env.eraseThmVals`**:
every stored theorem has sentinel value `.bvar 0`, which fails `looseBVarsBounded 0 = true`. -/
theorem no_deltaThm_eraseThmVals {env : Env md} {n : Key md}
    {cv : ConstantVal md} {value : Expr md}
    (hf : env.eraseThmVals.find? n = some (.thmInfo cv value)) :
    value.looseBVarsBounded 0 = true → False := by
  obtain ⟨rfl, -⟩ := Env.find?_eraseThmVals_thmInfo hf
  intro hvb
  exact nomatch hvb

/-- Theorem-value-blind (`Red.deltaThm`-free) reduction over `env`. -/
abbrev RedND (env : Env md) : Nat → Expr md → Expr md → Prop :=
  Red env.eraseThmVals

/-- Theorem-value-blind (`Red.deltaThm`-free) definitional equality over `env`. -/
abbrev DefEqND (env : Env md) : Nat → Expr md → Expr md → Prop :=
  DefEq env.eraseThmVals

/-- Theorem-value-blind (`Red.deltaThm`-free) type inference over `env`. -/
abbrev InferND (env : Env md) : Grade → Nat → Expr md → Expr md → Prop :=
  Infer env.eraseThmVals

/-- Theorem-value-blind telescope certification over `env`. -/
abbrev CertsND (env : Env md) : Nat → Bool → Expr md → List (Expr md) → Prop :=
  Certs env.eraseThmVals

/-- Theorem-value-blind pairwise definitional equality over `env`. -/
abbrev DefEqListND (env : Env md) : Nat → List (Expr md) → List (Expr md) → Prop :=
  DefEqList env.eraseThmVals

/-- Theorem-value-blind structure-η projection-function telescope certification over `env`. -/
abbrev EtaProjCertsND (env : Env md) :
    Nat → Key md → List Level → List (Expr md) → Expr md → List LevelParam → List Nat → Prop :=
  EtaProjCerts env.eraseThmVals

/-- Theorem-value-blind `PiRed` over `env`. -/
abbrev PiRedND (env : Env md) : Nat → Expr md → Expr md → Prop :=
  PiRed env.eraseThmVals

/-! ### Weakening of `ND` derivations along `EnvExtThmBlind` -/

theorem RedND.weaken_thmBlind {env env' : Env md} (hx : EnvExtThmBlind env env')
    {d : Nat} {e e' : Expr md} (h : RedND env d e e') : RedND env' d e e' :=
  Red.weaken hx.toEnvExt_eraseThmVals h

theorem DefEqND.weaken_thmBlind {env env' : Env md} (hx : EnvExtThmBlind env env')
    {d : Nat} {a b : Expr md} (h : DefEqND env d a b) : DefEqND env' d a b :=
  DefEq.weaken hx.toEnvExt_eraseThmVals h

theorem InferND.weaken_thmBlind {env env' : Env md} (hx : EnvExtThmBlind env env')
    {g : Grade} {d : Nat} {e t : Expr md} (h : InferND env g d e t) : InferND env' g d e t :=
  Infer.weaken hx.toEnvExt_eraseThmVals h

/-! ### Direct transport from `ND` derivations into full `Rules` at any `EnvExtThmBlind` extension -/

mutual

/-- Every `RedND env` derivation lifts directly to `Red env'` for any `EnvExtThmBlind env env'`
(including real theorem proofs in `env'`). The `.deltaThm` branch is vacuously impossible. -/
theorem redND_to_red {env env' : Env md} (hx : EnvExtThmBlind env env') :
    ∀ {d : Nat} {e e' : Expr md}, RedND env d e e' → Red env' d e e'
  | _, _, _, .refl => .refl
  | _, _, _, .trans h₁ h₂ => .trans (redND_to_red hx h₁) (redND_to_red hx h₂)
  | _, _, _, .appFn h => .appFn (redND_to_red hx h)
  | _, _, _, .projArg h => .projArg (redND_to_red hx h)
  | _, _, _, .appArg h => .appArg (redND_to_red hx h)
  | _, _, _, .betaGate hnev => .betaGate hnev
  | _, _, _, .beta hta hd => .beta (inferND_to_infer hx hta) (defEqND_to_defEq hx hd)
  | _, _, _, .delta hu => .delta (hx.unfoldDefinition_mono_of_erase hu)
  | _, _, _, .deltaThm hf _ _ hvb _ _ _ _ _ =>
    absurd hvb (no_deltaThm_eraseThmVals hf)
  | _, _, _, .eqProof hhead hfE hp hwp hbp hlp ha hda hb hdb hTT hred hv => by
    obtain ⟨ci', hci', -, -⟩ := hx.find_erase_any hfE
    exact .eqProof hhead hci' (inferND_to_infer hx hp) hwp hbp hlp
      (inferND_to_infer hx ha) (defEqND_to_defEq hx hda)
      (inferND_to_infer hx hb) (defEqND_to_defEq hx hdb)
      (inferND_to_infer hx hTT) (redND_to_red hx hred) hv
  | _, _, _, .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b hia hra hib hrb hde =>
    .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b
      (inferND_to_infer hx hia) (redND_to_red hx hra)
      (inferND_to_infer hx hib) (redND_to_red hx hrb)
      (defEqND_to_defEq hx hde)
  | _, _, _, .natLit h => .natLit (hx.natLitSupported_mono_of_erase h)
  | _, _, _, .natZeroLit h => .natZeroLit (hx.natLitSupported_mono_of_erase h)
  | _, _, _, .strLit h => .strLit (hx.strLitSupported_mono_of_erase h)
  | _, _, _, .strLitFold h => .strLitFold (hx.strLitSupported_mono_of_erase h)
  | _, _, _, .natSucc hsup hw hn =>
    .natSucc (hx.natLitSupported_mono_of_erase hsup) (redND_to_red hx hw) hn
  | _, _, _, .natPred hst hw hn =>
    .natPred (hx.natOpStored_mono_of_erase hst) (redND_to_red hx hw) hn
  | _, _, _, .natOp hc hst hwa hn₁ hwb hn₂ hr =>
    .natOp hc (hx.natOpStored_mono_of_erase hst) (redND_to_red hx hwa) hn₁
      (redND_to_red hx hwb) hn₂ hr
  | _, _, _, .natAddSucc hs ht =>
    .natAddSucc (hx.natLitSupported_mono_of_erase hs) (hx.natAddTyOk_mono_of_erase ht)
  | _, _, _, .natAddZero hs ht hw hn =>
    .natAddZero (hx.natLitSupported_mono_of_erase hs) (hx.natAddTyOk_mono_of_erase ht)
      (redND_to_red hx hw) hn
  | _, _, _, .proj hent hhead hi hlen hus hfire hctor hcerts =>
    .proj (hx.findProj?_of_erase hent) hhead hi hlen hus hfire
      (hx.find_erase_nonThm hctor rfl) (certsND_to_certs hx hcerts)
  | _, _, _, .iota hhead hrec hlen hus hmajor hmhead hctor hrule hmlen hfire hlv
      hparams hcertR hcertC hres hidx =>
    .iota hhead (hx.find_erase_nonThm hrec rfl) hlen hus
      (redND_to_red hx hmajor) hmhead
      (hx.find_erase_nonThm hctor rfl) hrule hmlen hfire hlv
      (fun hc => defEqListND_to_defEqList hx (hparams hc))
      (certsND_to_certs hx hcertR) (certsND_to_certs hx hcertC) hres
      (fun hne => defEqListND_to_defEqList hx (hidx hne))
  | _, _, _, .rescueK hrec hk hctor hres hind htm htmaj hthead hlv hnP hfab hws hb hlv'
      hcerts htf hdt hpi =>
    .rescueK (hx.find_erase_nonThm hrec rfl) hk
      (hx.find_erase_nonThm hctor rfl) hres
      (hx.find_erase_nonThm hind rfl)
      (inferND_to_infer hx htm) (redND_to_red hx htmaj) hthead hlv hnP hfab hws hb hlv'
      (certsND_to_certs hx hcerts) (inferND_to_infer hx htf)
      (defEqND_to_defEq hx hdt) (defEqND_to_defEq hx hpi)
  | _, _, _, .rescueEta (major := major) (tmaj := tmaj) (ust := ust) (caps := caps)
      hrec heta hctor hres hind htm htmaj hthead hlen hlv hnz hfab hws hb hlv'
      hcerts hproj hpi => by
    have hargs := hx.etaFabArgsE_eq_of_erase hind ust tmaj.getAppArgs major caps.etaFields
    exact .rescueEta (hx.find_erase_nonThm hrec rfl) heta
      (hx.find_erase_nonThm hctor rfl) hres
      (hx.find_erase_nonThm hind rfl)
      (inferND_to_infer hx htm) (redND_to_red hx htmaj) hthead hlen hlv hnz
      (by rw [hargs]; exact hfab) hws hb hlv'
      (by rw [hargs]; exact certsND_to_certs hx hcerts)
      (fun hno => by
        rw [hx.towerSlotsAll_eq_of_erase hind] at hno
        exact etaProjCertsND_to_etaProjCerts hx (hproj hno))
      (defEqND_to_defEq hx hpi)
  | _, _, _, .rescueAnd hrec hctor hres hind htm htmaj hthead hlen hlv hslots hfab hws hb hlv'
      hcerts htf hdt hpi =>
    .rescueAnd (hx.find_erase_nonThm hrec rfl)
      (hx.find_erase_nonThm hctor rfl) hres
      (hx.find_erase_nonThm hind rfl)
      (inferND_to_infer hx htm) (redND_to_red hx htmaj) hthead hlen hlv
      (fun j hj => by
        obtain ⟨e, hfe, hct, hnP, hnF, hfire⟩ := hslots j hj
        exact ⟨e, hx.findProj?_of_erase hfe, hct, hnP, hnF, hfire⟩)
      hfab hws hb hlv' (certsND_to_certs hx hcerts) (inferND_to_infer hx htf)
      (defEqND_to_defEq hx hdt) (defEqND_to_defEq hx hpi)

/-- Every `DefEqND env` derivation lifts directly to `DefEq env'` for any `EnvExtThmBlind env env'`. -/
theorem defEqND_to_defEq {env env' : Env md} (hx : EnvExtThmBlind env env') :
    ∀ {d : Nat} {a b : Expr md}, DefEqND env d a b → DefEq env' d a b
  | _, _, _, .refl => .refl
  | _, _, _, .symm h => .symm (defEqND_to_defEq hx h)
  | _, _, _, .redL hr hd => .redL (redND_to_red hx hr) (defEqND_to_defEq hx hd)
  | _, _, _, .sort h => .sort h
  | _, _, _, .fvar => .fvar
  | _, _, _, .const h => .const h
  | _, _, _, .natZero => .natZero
  | _, _, _, .natSucc h => .natSucc (defEqND_to_defEq hx h)
  | _, _, _, .natOffset hs ht ha hb h =>
    .natOffset (hx.natLitSupported_mono_of_erase hs)
      (fun ho => hx.natAddTyOk_mono_of_erase (ht ho)) ha hb (defEqND_to_defEq hx h)
  | _, _, _, .forallE ht hb hpw =>
    .forallE (defEqND_to_defEq hx ht) (defEqND_to_defEq hx hb) hpw
  | _, _, _, .lam ht hb hpw =>
    .lam (defEqND_to_defEq hx ht) (defEqND_to_defEq hx hb) hpw
  | _, _, _, .app hf ha => .app (defEqND_to_defEq hx hf) (defEqND_to_defEq hx ha)
  | _, _, _, .proj h => .proj (defEqND_to_defEq hx h)
  | _, _, _, .eta htb hwtb ht hb hpw =>
    .eta (inferND_to_infer hx htb) (redND_to_red hx hwtb)
      (defEqND_to_defEq hx ht) (defEqND_to_defEq hx hb) hpw
  | _, _, _, .proofFast ha hb =>
    .proofFast (hx.isProofFast_mono_of_erase ha) (hx.isProofFast_mono_of_erase hb)
  | _, _, _, .proofIrrel hta htta hu hu0 htb httb hv hv0 =>
    .proofIrrel (inferND_to_infer hx hta) (inferND_to_infer hx htta) (redND_to_red hx hu) hu0
      (inferND_to_infer hx htb) (inferND_to_infer hx httb) (redND_to_red hx hv) hv0
  | _, _, _, .unitLike hta hwta hua htb hwtb hub =>
    .unitLike (inferND_to_infer hx hta) (redND_to_red hx hwta)
      (hx.isUnitLikeTy_mono_of_erase hua)
      (inferND_to_infer hx htb) (redND_to_red hx hwtb)
      (hx.isUnitLikeTy_mono_of_erase hub)
  | _, _, _, .structEta (b := b) (wtb := wtb) (T := T) (us' := us') (caps := caps)
      htb hwtb hhead hctor hlen hthead hind heta hetaCtor hresT hresc htlen hlv hlps
      hslots hus hcerts hproj hparams hfields => by
    have hslots' : (towerSlotsAll env' T caps.etaFields ||
        recSlotsAll env' T caps.etaFields) = true := by
      rw [hx.towerSlotsAll_eq_of_erase hind]
      rw [Bool.or_eq_true] at hslots
      rcases hslots with ht | hr
      · simp only [ht, Bool.true_or]
      · simp only [hx.recSlotsAll_mono_of_erase hr, Bool.or_true]
    have hprojs := hx.etaProjs_eq_of_erase hind us' wtb.getAppArgs b caps.etaFields
    exact .structEta (inferND_to_infer hx htb) (redND_to_red hx hwtb) hhead
      (hx.find_erase_nonThm hctor rfl) hlen hthead
      (hx.find_erase_nonThm hind rfl) heta hetaCtor hresT hresc
      htlen hlv hlps hslots' hus (certsND_to_certs hx hcerts)
      (fun hno => by
        rw [hx.towerSlotsAll_eq_of_erase hind] at hno
        exact etaProjCertsND_to_etaProjCerts hx (hproj hno))
      (defEqListND_to_defEqList hx hparams)
      (by rw [hprojs]; exact defEqListND_to_defEqList hx hfields)
  | _, _, _, .structUnit hta hwta hthead hind hunit hresT htlen hlv htb hwtb hd hcerts =>
    .structUnit (inferND_to_infer hx hta) (redND_to_red hx hwta) hthead
      (hx.find_erase_nonThm hind rfl) hunit hresT htlen hlv
      (inferND_to_infer hx htb) (redND_to_red hx hwtb) (defEqND_to_defEq hx hd)
      (certsND_to_certs hx hcerts)
  | _, _, _, .proofIrrelTy hta htta hu hu0 htb hde =>
    .proofIrrelTy (inferND_to_infer hx hta) (inferND_to_infer hx htta) (redND_to_red hx hu) hu0
      (inferND_to_infer hx htb) (defEqND_to_defEq hx hde)
  | _, _, _, .unitLikeTy hta hwta hthead hind hunit htlen hcerts hres htb hde =>
    .unitLikeTy (inferND_to_infer hx hta) (redND_to_red hx hwta) hthead
      (hx.find_erase_nonThm hind rfl) hunit htlen
      (certsND_to_certs hx hcerts)
      (hres.elim Or.inl (fun hu => Or.inr (hx.isUnitLikeTy_mono_of_erase hu)))
      (inferND_to_infer hx htb) (defEqND_to_defEq hx hde)
  | _, _, _, .structEtaTy hhead hctor hlen hind heta hetaCtor hpos htw hta hwta hcerts
      htb hde hfields =>
    .structEtaTy hhead (hx.find_erase_nonThm hctor rfl) hlen
      (hx.find_erase_nonThm hind rfl) heta hetaCtor hpos
      (by rw [hx.towerSlotsAll_eq_of_erase hind]; exact htw)
      (inferND_to_infer hx hta) (redND_to_red hx hwta) (certsND_to_certs hx hcerts)
      (inferND_to_infer hx htb) (defEqND_to_defEq hx hde) (defEqListND_to_defEqList hx hfields)
  | _, _, _, .eqProof hfE haf hab hbf hbb hpf hpb hp ha hda hb hdb hTT hred hv => by
    obtain ⟨ci', hci', -, -⟩ := hx.find_erase_any hfE
    exact .eqProof hci' haf hab hbf hbb hpf hpb (inferND_to_infer hx hp)
      (inferND_to_infer hx ha) (defEqND_to_defEq hx hda)
      (inferND_to_infer hx hb) (defEqND_to_defEq hx hdb)
      (inferND_to_infer hx hTT) (redND_to_red hx hred) hv
  | _, _, _, .instClosed hlen hla hlb haf hab hbf hbb hde =>
    .instClosed hlen hla hlb haf hab hbf hbb (defEqND_to_defEq hx hde)
  | _, _, _, .transClosed hbf hbb hb'f hb'b hib hpr hab hbc =>
    .transClosed hbf hbb hb'f hb'b (inferND_to_infer hx hib) (piRedND_to_piRed hx hpr)
      (defEqND_to_defEq hx hab) (defEqND_to_defEq hx hbc)

/-- Every `InferND env` derivation lifts directly to `Infer env'` for any `EnvExtThmBlind env env'`. -/
theorem inferND_to_infer {env env' : Env md} (hx : EnvExtThmBlind env env') :
    ∀ {g : Grade} {d : Nat} {e t : Expr md}, InferND env g d e t → Infer env' g d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | g, d, _, _, .const (n := n) (us := us) (ci := ci) hf hnt hlen => by
    obtain ⟨ci', hci', ht, hcv⟩ := hx.find_erase_any hf
    have hconst : Infer env' g d (.const n us)
        (ci'.toConstantVal.type.instantiateLevelParams ci'.toConstantVal.levelParams us) :=
      Infer.const hci' (by rw [ht]; exact hnt) (by rw [hcv]; exact hlen)
    rw [hcv] at hconst
    exact hconst
  | _, _, _, _, .natLit h => .natLit (hx.natLitSupported_mono_of_erase h)
  | _, _, _, _, .strLit h => .strLit (hx.strLitSupported_mono_of_erase h)
  | _, _, _, _, .forallE hty hu hb hv hpw =>
    .forallE (inferND_to_infer hx hty) (redND_to_red hx hu)
      (inferND_to_infer hx hb) (redND_to_red hx hv) hpw
  | _, _, _, _, .lam hty hu hb hpwI hbtt hv hpw =>
    .lam (fun hg => inferND_to_infer hx (hty hg)) (fun hg => redND_to_red hx (hu hg))
      (inferND_to_infer hx hb) hpwI
      (fun hn => inferND_to_infer hx (hbtt hn)) (fun hn => redND_to_red hx (hv hn)) hpw
  | _, _, _, _, .lamPW hty hu hb hnone hts =>
    .lamPW (fun hg => inferND_to_infer hx (hty hg)) (fun hg => redND_to_red hx (hu hg))
      (inferND_to_infer hx hb) hnone
      ((typeSortPW_of_thmEquiv (EnvThmEquiv.of_eraseThmVals_left env') _).symm.trans
        (hx.toEnvExt_eraseThmVals.typeSortPW_mono hts))
  | _, _, _, _, .app hf hwf ha hde =>
    .app (inferND_to_infer hx hf) (redND_to_red hx hwf)
      (inferND_to_infer hx ha) (defEqND_to_defEq hx hde)
  | _, _, _, _, .appSkip hf hwf hnev =>
    .appSkip (inferND_to_infer hx hf) (redND_to_red hx hwf) hnev
  | _, _, _, _, .proj hpe hte hhead hent hlen hus hfire =>
    .proj (inferND_to_infer hx hpe) (redND_to_red hx hte) hhead
      (hx.findProj?_of_erase hent) hlen hus hfire

theorem certsND_to_certs {env env' : Env md} (hx : EnvExtThmBlind env env') :
    ∀ {d : Nat} {lic : Bool} {T : Expr md} {args : List (Expr md)},
      CertsND env d lic T args → Certs env' d lic T args
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .skip hlic hnev rest => .skip hlic hnev (certsND_to_certs hx rest)
  | _, _, _, _, .cert hta hd rest =>
    .cert (inferND_to_infer hx hta) (defEqND_to_defEq hx hd) (certsND_to_certs hx rest)

theorem defEqListND_to_defEqList {env env' : Env md} (hx : EnvExtThmBlind env env') :
    ∀ {d : Nat} {as bs : List (Expr md)}, DefEqListND env d as bs → DefEqList env' d as bs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h rest => .cons (defEqND_to_defEq hx h) (defEqListND_to_defEqList hx rest)

theorem etaProjCertsND_to_etaProjCerts {env env' : Env md} (hx : EnvExtThmBlind env env') :
    ∀ {d : Nat} {T : Key md} {us' : List Level} {targs : List (Expr md)} {b : Expr md}
      {lpsT : List LevelParam} {is : List Nat},
      EtaProjCertsND env d T us' targs b lpsT is → EtaProjCerts env' d T us' targs b lpsT is
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, .cons hf hlps hsp hcerts rest =>
    .cons (hx.find_erase_nonThm hf rfl) hlps hsp
      (certsND_to_certs hx hcerts) (etaProjCertsND_to_etaProjCerts hx rest)

theorem piRedND_to_piRed {env env' : Env md} (hx : EnvExtThmBlind env env') :
    ∀ {d : Nat} {e e' : Expr md}, PiRedND env d e e' → PiRed env' d e e'
  | _, _, _, .ofRed h => .ofRed (redND_to_red hx h)
  | _, _, _, .app hf ha => .app (piRedND_to_piRed hx hf) (piRedND_to_piRed hx ha)
  | _, _, _, .forallE hws hA hB => .forallE hws (piRedND_to_piRed hx hA) (piRedND_to_piRed hx hB)
  | _, _, _, .lam hws hA hB => .lam hws (piRedND_to_piRed hx hA) (piRedND_to_piRed hx hB)

end

/-! ### Self-un-erasing corollaries (`env' = env`) -/

theorem redND_self {env : Env md} {d : Nat} {e e' : Expr md} (h : RedND env d e e') :
    Red env d e e' :=
  redND_to_red (EnvExtThmBlind.refl env) h

theorem defEqND_self {env : Env md} {d : Nat} {a b : Expr md} (h : DefEqND env d a b) :
    DefEq env d a b :=
  defEqND_to_defEq (EnvExtThmBlind.refl env) h

theorem inferND_self {env : Env md} {g : Grade} {d : Nat} {e t : Expr md}
    (h : InferND env g d e t) : Infer env g d e t :=
  inferND_to_infer (EnvExtThmBlind.refl env) h

end Rules

theorem StoreClosed.of_thmEquiv {env₁ env₂ : Env md} (heq : EnvThmEquiv env₁ env₂)
    (h : StoreClosed env₁) : StoreClosed env₂ where
  type := fun {k} {c} hf => by
    have hf₁ : (env₁.find? k).map ConstantInfo.eraseThmVal = some c.eraseThmVal := by
      rw [heq k, hf]; rfl
    obtain ⟨c₁, hc₁, hce⟩ := Option.map_eq_some_iff.mp hf₁
    have hcv : c₁.toConstantVal = c.toConstantVal := by
      rw [← ConstantInfo.eraseThmVal_toConstantVal c₁, hce, ConstantInfo.eraseThmVal_toConstantVal]
    rw [← hcv]
    exact h.type hc₁
  defn := fun hf => h.defn (heq.find?_nonThm_mpr hf rfl)
  rhs := fun hf => h.rhs (heq.find?_nonThm_mpr hf rfl)
  proj := fun hf => h.proj (by rw [heq.findProj?_eq]; exact hf)

theorem StoreClosed.eraseThmVals {env : Env md} (h : StoreClosed env) :
    StoreClosed env.eraseThmVals :=
  h.of_thmEquiv (EnvThmEquiv.of_eraseThmVals_right env)

end Ix.Kernel
