import IxCC.Own.Plain.UnboxReturn
import IxCC.Fir.Proof.Unfold
import IxCC.Fir.Proof.Mono
import IxCC.Fir.Proof.Lang
import IxCC.Src.Proof.NatMap

/-! # Soundness of Certified Multi-Value Return Unboxing (`IxCC.Own.Plain.Proof.UnboxReturn`)

Proves that `Own.Plain.UnboxReturn.run : Fir.Program → Fir.Program` preserves
`size`, `exports`, `ctors`, `known`, and full `Fir.firRun` semantic refinement
(`run_sim`, `run_retained`, `unboxReturn_sound : Sem.Refines P (run A P)`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.UnboxReturn

open IxCC.Fir
open IxCC.Sem (Result Behaviour Sim Lang ClockMono later later_succ)

/-! ## 1. Metadata, `NatMap`, `BackRefines`, and `ValidRetEnv` -/

theorem unboxReturnWith_size (renv : RetEnv) (P : Program) :
    (unboxReturnWith renv P).size = P.size := rfl
theorem unboxReturnWith_exports (renv : RetEnv) (P : Program) :
    (unboxReturnWith renv P).exports = P.exports := rfl
theorem unboxReturnWith_ctors (renv : RetEnv) (P : Program) :
    (unboxReturnWith renv P).ctors = P.ctors := rfl
theorem unboxReturnWith_known (renv : RetEnv) (P : Program) :
    (unboxReturnWith renv P).known = P.known := rfl

theorem step_size (A : CopyGate.Gate) (P : Program) : (step A P).size = P.size := rfl
theorem step_exports (A : CopyGate.Gate) (P : Program) : (step A P).exports = P.exports := rfl
theorem step_ctors (A : CopyGate.Gate) (P : Program) : (step A P).ctors = P.ctors := rfl
theorem step_known (A : CopyGate.Gate) (P : Program) : (step A P).known = P.known := rfl

theorem run_size (A : CopyGate.Gate) (P : Program) : (run A P).size = P.size := rfl
theorem run_size_le (A : CopyGate.Gate) (P : Program) : P.size ≤ (run A P).size := Nat.le_refl _
theorem run_exports (A : CopyGate.Gate) (P : Program) : (run A P).exports = P.exports := rfl
theorem run_ctors (A : CopyGate.Gate) (P : Program) : (run A P).ctors = P.ctors := rfl
theorem run_known (A : CopyGate.Gate) (P : Program) : (run A P).known = P.known := rfl

theorem evalRhs_unboxReturnWith (renv : RetEnv) (P : Program) (ρ : Env) (r : Rhs) :
    Fir.evalRhs (unboxReturnWith renv P) ρ r = Fir.evalRhs P ρ r := by
  cases r <;> rfl

theorem expandFun_params (renv : RetEnv) (self : FunId) (fd : Fun) (bud : Nat) :
    (expandFun renv self fd bud).1.params = fd.params := rfl

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (k : Nat) (x : α) :
    (m.insert k x).get? k = some x :=
  Src.NatMap.get?_insert_self m k x

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {k k' : Nat} {x : α}
    (h : k' ≠ k) : (m.insert k x).get? k' = m.get? k' :=
  Src.NatMap.get?_insert_ne m x h

private theorem nm_get?_erase_self {α : Type} (m : Src.NatMap α) (k : Nat) :
    (m.erase k).get? k = none := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self k)]
  simp

private theorem nm_get?_erase_ne {α : Type} {m : Src.NatMap α} {k k' : Nat}
    (h : k' ≠ k) : (m.erase k).get? k' = m.get? k' := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self k)]
  simp [h]

private theorem natMap_get?_succ {α : Type} (v : Option α) (z o : Src.NatMap α) (n : Nat) :
    (Src.NatMap.node v z o).get? (n + 1) =
      if (n + 1) % 2 = 0 then z.get? ((n + 1) / 2) else o.get? ((n + 1) / 2) := by
  conv => lhs; unfold Src.NatMap.get?
  simp

private theorem mapFunsWithBudget_get? (f : FunId → Fun → Nat → Fun × Nat) :
    ∀ (m : Src.NatMap Fun) (base w bud key : Nat),
      match m.get? key with
      | none => (mapFunsWithBudget f base w bud m).1.get? key = none
      | some fd =>
        ∃ bud', (mapFunsWithBudget f base w bud m).1.get? key = some (f (base + w * key) fd bud').1
  | .leaf, _, _, _, _ => rfl
  | .node v z o, base, w, bud, key => by
    simp only [mapFunsWithBudget]
    cases key with
    | zero =>
      cases v with
      | none => rfl
      | some fd =>
        simp only [Nat.mul_zero, Nat.add_zero]
        exact ⟨bud, by simp [Src.NatMap.get?]⟩
    | succ n =>
      let p1 := match v with
        | none => (none, bud)
        | some fd => let (fd', b') := f base fd bud; (some fd', b')
      rw [natMap_get?_succ, natMap_get?_succ]
      let q := (n + 1) / 2
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with hmod | hmod
      · simp only [hmod, ↓reduceIte]
        have hm := mapFunsWithBudget_get? f z base (2 * w) p1.2 q
        cases hz : z.get? q <;> simp only [hz] at hm ⊢
        · exact hm
        · have hdiv : n + 1 = 2 * q := by omega
          have hidx : base + w * (n + 1) = base + 2 * w * q := by
            rw [hdiv, ← Nat.mul_assoc, Nat.mul_comm w 2]
          rw [hidx]; exact hm
      · simp only [hmod, Nat.one_ne_zero, ↓reduceIte]
        have hm := mapFunsWithBudget_get? f o (base + w) (2 * w)
          (mapFunsWithBudget f base (2 * w) p1.2 z).2 q
        cases ho : o.get? q <;> simp only [ho] at hm ⊢
        · exact hm
        · have hdiv : n + 1 = 1 + 2 * q := by omega
          have hidx : base + w * (n + 1) = base + w + 2 * w * q := by
            rw [hdiv, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm w 2]
          rw [hidx]; exact hm

theorem unboxReturnWith_fun?_none (renv : RetEnv) (P : Program) {f : FunId}
    (h : P.fun? f = none) : (unboxReturnWith renv P).fun? f = none := by
  simp only [Program.fun?, unboxReturnWith] at h ⊢
  have hm := mapFunsWithBudget_get? (expandFun renv) P.funs 0 1 (max minProgGrowth (P.nodes / 2)) f
  rw [h] at hm
  exact hm

theorem unboxReturnWith_fun?_some (renv : RetEnv) (P : Program) {f : FunId} {fd : Fun}
    (h : P.fun? f = some fd) :
    ∃ bud, (unboxReturnWith renv P).fun? f = some (expandFun renv f fd bud).1 := by
  simp only [Program.fun?, unboxReturnWith] at h ⊢
  have hm := mapFunsWithBudget_get? (expandFun renv) P.funs 0 1 (max minProgGrowth (P.nodes / 2)) f
  rw [h] at hm
  simpa using hm

/-- Backward refinement relation: whenever the target does not time out, the
source is either `.stuck` or equals the target. -/
def BackRefines (r₁ r₂ : Result Val) : Prop :=
  r₂ ≠ .timeout → r₁ = .stuck ∨ r₁ = r₂

namespace BackRefines

theorem refl (r : Result Val) : BackRefines r r := fun _ => Or.inr rfl
theorem of_stuck {r₂ : Result Val} : BackRefines .stuck r₂ := fun _ => Or.inl rfl
theorem of_timeout {r₁ : Result Val} : BackRefines r₁ .timeout := fun h => absurd rfl h

theorem bind {r₁ r₂ : Result Val} {f₁ f₂ : Val → Result Val}
    (hr : BackRefines r₁ r₂)
    (hf : ∀ v, r₁ = .ok v → r₂ = .ok v → BackRefines (f₁ v) (f₂ v)) :
    BackRefines (r₁.bind f₁) (r₂.bind f₂) := by
  intro hne
  have hr2 : r₂ ≠ .timeout := by intro ht; subst ht; exact hne rfl
  rcases hr hr2 with hst | heq
  · rw [hst]; exact Or.inl rfl
  · rw [heq]
    cases r₂ with
    | ok v => exact hf v heq rfl hne
    | timeout => exact absurd rfl hr2
    | resource e => exact Or.inr rfl
    | trap => exact Or.inr rfl
    | stuck => exact Or.inl rfl

theorem of_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {c₁ : Nat → Result Val}
    (hm : ClockMono c₁) {r₂ : Result Val} (h : BackRefines (c₁ k₁) r₂) :
    BackRefines (c₁ k₂) r₂ := by
  intro hne
  rcases h hne with hst | heq
  · rw [hm hle (by simp [hst]), hst]; exact Or.inl rfl
  · rw [hm hle (by rw [heq]; exact hne), heq]; exact Or.inr rfl

theorem timeout_of {r₁ r₂ : Result Val} (h : BackRefines r₁ r₂) (ht : r₁ = .timeout) :
    r₂ = .timeout := by
  cases r₂ with
  | timeout => rfl
  | _ =>
    rcases h (by simp) with hst | heq
    · rw [ht] at hst; cases hst
    · rw [ht] at heq; cases heq

end BackRefines

/-- Oracle validity predicate isolating `buildRetEnv` from `unboxReturnWith`. -/
def ValidRetEnv (P : Program) (renv : RetEnv) : Prop :=
  ∀ g rc, renv.get? g = some rc →
    P.fun? g = some rc.fd ∧
    varBoundFun rc.fd ≤ rc.vars ∧
    joinBoundCode rc.fd.body ≤ rc.joins ∧
    allDistinct (rc.fd.params.map (·.1)) = true ∧
    1 ≤ rc.ctor.arity ∧
    returnsProduct g rc.fd.params.length rc.ctor [] rc.fd.body = true ∧
    (rc.selfRec = false → hasSelfTcall g rc.fd.body = false)

theorem buildRetEnv_valid (A : CopyGate.Gate) (P : Program) : ValidRetEnv P (buildRetEnv A P) := by
  unfold buildRetEnv
  have hfold : ∀ (xs : List (FunId × Fun)) (env : RetEnv),
      ValidRetEnv P env →
      (∀ p ∈ xs, P.fun? p.1 = some p.2) →
      ValidRetEnv P (xs.foldl (fun env (g, fd) =>
        if allDistinct (fd.params.map (·.1)) && !hasWrittenContract fd then
          match findReturnCtor P.known [] fd.body with
          | none => env
          | some ci =>
            let cost := codeCost fd.body
            if isNonNatCtor P.known ci && 1 ≤ ci.arity && ci.arity ≤ maxArity &&
                cost ≤ maxCalleeCost &&
                returnsProduct g fd.params.length ci [] fd.body then
              env.insert g
                { fd := fd, ctor := ci, vars := varBoundFun fd, joins := joinBoundCode fd.body,
                  cost := cost, selfRec := hasSelfTcall g fd.body,
                  deny := CopyGate.denied A P fd.key }
            else env
        else env) env) := by
    intro xs
    induction xs with
    | nil => intro env hv _; exact hv
    | cons p rest ih =>
      intro env hv hmem
      obtain ⟨g0, fd0⟩ := p
      dsimp only [List.foldl_cons]
      refine ih _ ?_ (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
      split
      · next h1 =>
        simp only [Bool.and_eq_true] at h1
        cases hf : findReturnCtor P.known [] fd0.body with
        | none => exact hv
        | some ci =>
          dsimp only
          split
          · next h2 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            intro g rc hg
            by_cases hgg : g = g0
            · subst hgg
              rw [nm_get?_insert_self] at hg
              injection hg with hrc; subst hrc
              exact ⟨hmem (g, fd0) (List.mem_cons_self ..), Nat.le_refl _, Nat.le_refl _,
                h1.1, h2.1.1.1.2, h2.2, fun h => h⟩
            · rw [nm_get?_insert_ne hgg] at hg
              exact hv g rc hg
          · exact hv
      · exact hv
  refine hfold P.funList .leaf (fun _ _ h => by cases h) ?_
  intro p hp
  unfold Program.funList at hp
  obtain ⟨f, _, hmap⟩ := List.mem_filterMap.mp hp
  cases hpf : P.fun? f with
  | none => rw [hpf] at hmap; cases hmap
  | some fd =>
    rw [hpf] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    subst hmap
    exact hpf

/-! ## 2. Variable & join-ID upper bounds -/

private theorem varBoundList_mem {ps : List Var} {x : Nat} (hx : x ∈ ps) :
    x < varBoundList ps := by
  induction ps with
  | nil => cases hx
  | cons p rest ih =>
    simp only [varBoundList]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

private theorem varBoundArgs_shiftArgs (vOff : Nat) :
    ∀ (as : List Arg) (b : Nat), varBoundArgs as ≤ b → varBoundArgs (shiftArgs vOff as) ≤ vOff + b
  | [], _, _ => Nat.zero_le _
  | a :: rest, b, h => by
    simp only [varBoundArgs, Nat.max_le] at h
    simp only [shiftArgs, List.map_cons, varBoundArgs, Nat.max_le]
    refine ⟨?_, varBoundArgs_shiftArgs vOff rest b h.2⟩
    cases a with
    | var x => simp only [shiftArg, varBoundArg] at h ⊢; omega
    | lit _ => simp [shiftArg, varBoundArg]
    | erased => simp [shiftArg, varBoundArg]

private theorem varBoundRhs_shiftRhs (vOff : Nat) (r : Rhs) (b : Nat)
    (h : varBoundRhs r ≤ b) : varBoundRhs (shiftRhs vOff r) ≤ vOff + b := by
  cases r with
  | arg a =>
    cases a with
    | var x => simp only [shiftRhs, shiftArg, varBoundRhs, varBoundArg] at h ⊢; omega
    | lit _ => simp [shiftRhs, shiftArg, varBoundRhs, varBoundArg]
    | erased => simp [shiftRhs, shiftArg, varBoundRhs, varBoundArg]
  | ctor ci as => exact varBoundArgs_shiftArgs vOff as b h
  | proj x ck i => simp only [shiftRhs, varBoundRhs] at h ⊢; omega
  | prim op as => exact varBoundArgs_shiftArgs vOff as b h
  | call f as => exact varBoundArgs_shiftArgs vOff as b h

private theorem varBoundList_map_add (vOff : Nat) :
    ∀ (ps : List Var) (b : Nat), varBoundList ps ≤ b → varBoundList (ps.map (vOff + ·)) ≤ vOff + b
  | [], _, _ => Nat.zero_le _
  | p :: rest, b, h => by
    simp only [varBoundList, Nat.max_le] at h
    simp only [List.map_cons, varBoundList, Nat.max_le]
    exact ⟨by omega, varBoundList_map_add vOff rest b h.2⟩

private theorem varBoundArgs_fieldArgs (uBase : Nat) (a : Nat) :
    varBoundArgs (fieldArgs uBase a) ≤ uBase + a := by
  unfold fieldArgs
  have h : ∀ (xs : List Nat), (∀ j ∈ xs, j < a) →
      varBoundArgs (xs.map fun j => Arg.var (uBase + j)) ≤ uBase + a := by
    intro xs
    induction xs with
    | nil => intro _; exact Nat.zero_le _
    | cons x rest ih =>
      intro hlt
      simp only [List.map_cons, varBoundArgs, varBoundArg, Nat.max_le]
      have hx := hlt x (List.mem_cons_self ..)
      exact ⟨by omega, ih fun j hj => hlt j (List.mem_cons_of_mem _ hj)⟩
  exact h (List.range a) fun j hj => List.mem_range.mp hj

private theorem varBoundList_fieldVars (uBase : Nat) (a : Nat) :
    varBoundList (fieldVars uBase a) ≤ uBase + a := by
  unfold fieldVars
  have h : ∀ (xs : List Nat), (∀ j ∈ xs, j < a) →
      varBoundList (xs.map fun j => uBase + j) ≤ uBase + a := by
    intro xs
    induction xs with
    | nil => intro _; exact Nat.zero_le _
    | cons x rest ih =>
      intro hlt
      simp only [List.map_cons, varBoundList, Nat.max_le]
      have hx := hlt x (List.mem_cons_self ..)
      exact ⟨by omega, ih fun j hj => hlt j (List.mem_cons_of_mem _ hj)⟩
  exact h (List.range a) fun j hj => List.mem_range.mp hj

private theorem varBoundArg_substArg {al : Src.NatMap Var} {B : Nat}
    (hal : ∀ x (u : Nat), al.get? x = some u → u < B) (a : Arg) (ha : varBoundArg a ≤ B) :
    varBoundArg (substArg al a) ≤ B := by
  cases a with
  | var x =>
    simp only [substArg, Src.NatMap.getD]
    cases hg : al.get? x with
    | none => exact ha
    | some u => simp only [Option.getD_some, varBoundArg]; have := hal x u hg; omega
  | lit _ => exact Nat.zero_le _
  | erased => exact Nat.zero_le _

private theorem varBoundArgs_substArgs {al : Src.NatMap Var} {B : Nat}
    (hal : ∀ x (u : Nat), al.get? x = some u → u < B) :
    ∀ (as : List Arg), varBoundArgs as ≤ B → varBoundArgs (substArgs al as) ≤ B
  | [], _ => Nat.zero_le _
  | a :: rest, h => by
    simp only [varBoundArgs, Nat.max_le] at h
    simp only [substArgs, List.map_cons, varBoundArgs, Nat.max_le]
    exact ⟨varBoundArg_substArg hal a h.1, varBoundArgs_substArgs hal rest h.2⟩

private theorem varBoundRhs_substRhs {al : Src.NatMap Var} {B : Nat}
    (hal : ∀ x (u : Nat), al.get? x = some u → u < B) (r : Rhs) (hr : varBoundRhs r ≤ B) :
    varBoundRhs (substRhs al r) ≤ B := by
  cases r with
  | arg a => exact varBoundArg_substArg hal a hr
  | ctor ci as => exact varBoundArgs_substArgs hal as hr
  | proj x ck i =>
    simp only [substRhs, varBoundRhs, Src.NatMap.getD]
    cases hg : al.get? x with
    | none => exact hr
    | some u => simp only [Option.getD_some]; have := hal x u hg; omega
  | prim op as => exact varBoundArgs_substArgs hal as hr
  | call f as => exact varBoundArgs_substArgs hal as hr

private theorem eraseAll_get? {α : Type} :
    ∀ (ps : List Var) (m : Src.NatMap α) (x : Var),
      (eraseAll m ps).get? x = if ps.contains x then none else m.get? x
  | [], m, x => by simp [eraseAll]
  | p :: rest, m, x => by
    simp only [eraseAll]
    rw [eraseAll_get? rest (m.erase p) x]
    by_cases hmem : rest.contains x = true
    · simp only [hmem, ↓reduceIte, List.contains_cons, Bool.or_true]
    · have hf : rest.contains x = false := Bool.eq_false_iff.mpr hmem
      by_cases hxp : x = p
      · subst hxp
        simp only [hf, Bool.false_eq_true, ↓reduceIte, nm_get?_erase_self, List.contains_cons, beq_self_eq_true, Bool.true_or]
      · have hne : (x == p) = false := beq_false_of_ne hxp
        simp only [hf, Bool.false_eq_true, ↓reduceIte, nm_get?_erase_ne hxp, List.contains_cons, hne, Bool.false_or]

private theorem al_bound_erase {al : Src.NatMap Var} {B : Nat}
    (hal : ∀ x (u : Nat), al.get? x = some u → u < B) (y : Var) :
    ∀ x (u : Nat), (al.erase y).get? x = some u → u < B := by
  intro x u h
  by_cases hxy : x = y
  · subst hxy; rw [nm_get?_erase_self] at h; cases h
  · rw [nm_get?_erase_ne hxy] at h; exact hal x u h

private theorem al_bound_eraseAll {al : Src.NatMap Var} {B : Nat}
    (hal : ∀ x (u : Nat), al.get? x = some u → u < B) (ps : List Var) :
    ∀ x (u : Nat), (eraseAll al ps).get? x = some u → u < B := by
  intro x u h
  rw [eraseAll_get?] at h
  split at h
  · cases h
  · exact hal x u h

private theorem varBound_joinBound_unpackRetCode (r : Nat) (ci : CtorInfo) (uBase : Nat)
    (hr : r < uBase) :
    ∀ (sz : Nat) (c : Code), sizeOf c ≤ sz →
      ∀ (al : Src.NatMap Var) (rBound : Bool),
        (∀ x (u : Nat), al.get? x = some u → u < uBase + ci.arity) →
        varBoundCode c ≤ uBase →
        varBoundCode (unpackRetCode r ci uBase al rBound c) ≤ uBase + ci.arity ∧
        joinBoundCode (unpackRetCode r ci uBase al rBound c) ≤ joinBoundCode c := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    intro c hsz al rBound hal hvb
    have hfa : varBoundArgs (fieldArgs uBase ci.arity) ≤ uBase + ci.arity :=
      varBoundArgs_fieldArgs uBase ci.arity
    have hleB : uBase ≤ uBase + ci.arity := Nat.le_add_right _ _
    cases c with
    | bind x rhs k =>
      simp only [varBoundCode, Nat.max_le] at hvb
      have hszK : sizeOf k < sz := by simp only [Code.bind.sizeOf_spec] at hsz; omega
      cases rhs with
      | proj y ck j =>
        unfold unpackRetCode; dsimp only
        split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          split
          · have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) (al.erase r) true
              (al_bound_erase hal r) hvb.2.2
            exact ⟨by simp only [varBoundCode, varBoundRhs, varBoundArg, Nat.max_le]; exact ⟨by omega, by omega, hvK⟩,
                   by simp only [joinBoundCode]; exact hjK⟩
          · have hal' : ∀ w (u : Nat), (al.insert x (uBase + j)).get? w = some u → u < uBase + ci.arity := by
              intro w u hw
              by_cases hwx : w = x
              · subst hwx; rw [nm_get?_insert_self] at hw; injection hw with hu; subst hu
                have := hcond.1.2; omega
              · rw [nm_get?_insert_ne hwx] at hw; exact hal w u hw
            exact ih (sizeOf k) hszK k (Nat.le_refl _) (al.insert x (uBase + j)) false hal' hvb.2.2
        · have hrhs : varBoundRhs (substRhs al (.proj y ck j)) ≤ uBase + ci.arity :=
            varBoundRhs_substRhs hal _ (Nat.le_trans hvb.2.1 hleB)
          split
          · have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) (al.erase x) true
              (al_bound_erase hal x) hvb.2.2
            exact ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le]; exact ⟨by omega, hfa, by omega, hrhs, hvK⟩,
                   by simp only [joinBoundCode]; exact hjK⟩
          · have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) (al.erase x) (rBound || x == r)
              (al_bound_erase hal x) hvb.2.2
            exact ⟨by simp only [varBoundCode, Nat.max_le]; exact ⟨by omega, hrhs, hvK⟩,
                   by simp only [joinBoundCode]; exact hjK⟩
      | _ =>
        unfold unpackRetCode; dsimp only
        have hrhs : varBoundRhs (substRhs al _) ≤ uBase + ci.arity :=
          varBoundRhs_substRhs hal _ (Nat.le_trans hvb.2.1 hleB)
        split
        · have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) (al.erase x) true
            (al_bound_erase hal x) hvb.2.2
          exact ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le]; exact ⟨by omega, hfa, by omega, hrhs, hvK⟩,
                 by simp only [joinBoundCode]; exact hjK⟩
        · have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) (al.erase x) (rBound || x == r)
            (al_bound_erase hal x) hvb.2.2
          exact ⟨by simp only [varBoundCode, Nat.max_le]; exact ⟨by omega, hrhs, hvK⟩,
                 by simp only [joinBoundCode]; exact hjK⟩
    | jp j ps rec b k =>
      simp only [varBoundCode, Nat.max_le] at hvb
      have hszB : sizeOf b < sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
      have hszK : sizeOf k < sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
      unfold unpackRetCode; dsimp only
      split
      · have ⟨hvB, hjB⟩ := ih (sizeOf b) hszB b (Nat.le_refl _) (eraseAll al ps) true
          (al_bound_eraseAll hal ps) hvb.2.1
        have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) al true hal hvb.2.2
        refine ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le]; exact ⟨by omega, hfa, Nat.le_trans hvb.1 hleB, hvB, hvK⟩, ?_⟩
        simp only [joinBoundCode, Nat.max_le]
        exact ⟨Nat.le_max_left _ _,
          Nat.le_trans hjB (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
          Nat.le_trans hjK (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
      · have ⟨hvB, hjB⟩ := ih (sizeOf b) hszB b (Nat.le_refl _) (eraseAll al ps) rBound
          (al_bound_eraseAll hal ps) hvb.2.1
        have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) al rBound hal hvb.2.2
        refine ⟨by simp only [varBoundCode, Nat.max_le]; exact ⟨Nat.le_trans hvb.1 hleB, hvB, hvK⟩, ?_⟩
        simp only [joinBoundCode, Nat.max_le]
        exact ⟨Nat.le_max_left _ _,
          Nat.le_trans hjB (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
          Nat.le_trans hjK (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
    | jmp j as =>
      simp only [varBoundCode] at hvb
      have has' := varBoundArgs_substArgs hal as (Nat.le_trans hvb hleB)
      unfold unpackRetCode; dsimp only
      split
      · exact ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le]; exact ⟨by omega, hfa, has'⟩, Nat.le_refl _⟩
      · exact ⟨has', Nat.le_refl _⟩
    | case x alts d =>
      simp only [varBoundCode, Nat.max_le] at hvb
      unfold unpackRetCode; dsimp only
      split
      · have hcase : ∀ (as : List Alt), sizeOf as + sizeOf d < sz →
            varBoundAlts as ≤ uBase →
            varBoundCode (unpackRetCase r ci uBase al as d) ≤ uBase + ci.arity ∧
            joinBoundCode (unpackRetCase r ci uBase al as d) ≤ max (joinBoundAlts as) (joinBoundOpt d) := by
          intro as
          induction as with
          | nil =>
            intro hszA _
            cases d with
            | none =>
              unfold unpackRetCase
              exact ⟨by simp only [varBoundCode, varBoundRhs, varBoundAlts, varBoundOpt, Nat.max_le]
                        exact ⟨by omega, hfa, by omega, Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩
            | some cd =>
              unfold unpackRetCase
              have hszD : sizeOf cd < sz := by simp only [Option.some.sizeOf_spec] at hszA; omega
              have ⟨hvD, hjD⟩ := ih (sizeOf cd) hszD cd (Nat.le_refl _) al false hal hvb.2.2
              exact ⟨hvD, Nat.le_trans hjD (Nat.le_max_right _ _)⟩
          | cons alt rest iha =>
            intro hszA hvA
            cases alt with
            | mk key b =>
              simp only [varBoundAlts, Nat.max_le] at hvA
              unfold unpackRetCase
              split
              · have hszB : sizeOf b < sz := by
                  simp only [List.cons.sizeOf_spec, Alt.mk.sizeOf_spec] at hszA; omega
                have ⟨hvB, hjB⟩ := ih (sizeOf b) hszB b (Nat.le_refl _) al false hal hvA.1
                exact ⟨hvB, Nat.le_trans hjB (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))⟩
              · have hszR : sizeOf rest + sizeOf d < sz := by
                  simp only [List.cons.sizeOf_spec, Alt.mk.sizeOf_spec] at hszA; omega
                have ⟨hvR, hjR⟩ := iha hszR hvA.2
                exact ⟨hvR, by simp only [joinBoundAlts]; omega⟩
        exact hcase alts (by simp only [Code.case.sizeOf_spec] at hsz; omega) hvb.2.1
      · have hcaseBranch : ∀ (rB : Bool),
            varBoundCode (.case (al.getD x x) (unpackRetAlts r ci uBase al rB alts) (unpackRetOpt r ci uBase al rB d)) ≤ uBase + ci.arity ∧
            joinBoundCode (.case (al.getD x x) (unpackRetAlts r ci uBase al rB alts) (unpackRetOpt r ci uBase al rB d)) ≤ joinBoundCode (.case x alts d) := by
          intro rB
          have halts : ∀ (as : List Alt), sizeOf as < sz →
              varBoundAlts as ≤ uBase →
              varBoundAlts (unpackRetAlts r ci uBase al rB as) ≤ uBase + ci.arity ∧
              joinBoundAlts (unpackRetAlts r ci uBase al rB as) ≤ joinBoundAlts as := by
            intro as
            induction as with
            | nil => intro _ _; unfold unpackRetAlts; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
            | cons alt rest iha =>
              intro hszA hvA
              cases alt with
              | mk key b =>
                simp only [varBoundAlts, Nat.max_le] at hvA
                have hszB : sizeOf b < sz := by
                  simp only [List.cons.sizeOf_spec, Alt.mk.sizeOf_spec] at hszA; omega
                have hszR : sizeOf rest < sz := by
                  simp only [List.cons.sizeOf_spec, Alt.mk.sizeOf_spec] at hszA; omega
                have ⟨hvB, hjB⟩ := ih (sizeOf b) hszB b (Nat.le_refl _) al rB hal hvA.1
                have ⟨hvR, hjR⟩ := iha hszR hvA.2
                unfold unpackRetAlts
                exact ⟨Nat.max_le.mpr ⟨hvB, hvR⟩, Nat.max_le.mpr ⟨Nat.le_trans hjB (Nat.le_max_left _ _),
                  Nat.le_trans hjR (Nat.le_max_right _ _)⟩⟩
          have hopt : varBoundOpt (unpackRetOpt r ci uBase al rB d) ≤ uBase + ci.arity ∧
              joinBoundOpt (unpackRetOpt r ci uBase al rB d) ≤ joinBoundOpt d := by
            cases d with
            | none => unfold unpackRetOpt; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
            | some cd =>
              unfold unpackRetOpt
              have hszD : sizeOf cd < sz := by
                simp only [Code.case.sizeOf_spec, Option.some.sizeOf_spec] at hsz; omega
              exact ih (sizeOf cd) hszD cd (Nat.le_refl _) al rB hal hvb.2.2
          have ⟨hvA, hjA⟩ := halts alts (by simp only [Code.case.sizeOf_spec] at hsz; omega) hvb.2.1
          have hx' : (al.getD x x : Nat) + 1 ≤ uBase + ci.arity := by
            cases hg : al.get? x with
            | none =>
              simp only [Src.NatMap.getD, hg, Option.getD_none]
              exact Nat.le_trans hvb.1 hleB
            | some u =>
              simp only [Src.NatMap.getD, hg, Option.getD_some]
              exact hal x u hg
          exact ⟨by simp only [varBoundCode, Nat.max_le]; exact ⟨hx', hvA, hopt.1⟩,
                 by simp only [joinBoundCode, Nat.max_le]
                    exact ⟨Nat.le_trans hjA (Nat.le_max_left _ _), Nat.le_trans hopt.2 (Nat.le_max_right _ _)⟩⟩
        split
        · have ⟨hvC, hjC⟩ := hcaseBranch true
          exact ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le] at hvC ⊢; exact ⟨by omega, hfa, hvC⟩,
                 by simp only [joinBoundCode]; exact hjC⟩
        · exact hcaseBranch rBound
    | ret a =>
      simp only [varBoundCode] at hvb
      have ha' := varBoundArg_substArg hal a (Nat.le_trans hvb hleB)
      unfold unpackRetCode; dsimp only
      split
      · exact ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le]; exact ⟨by omega, hfa, ha'⟩, Nat.zero_le _⟩
      · exact ⟨ha', Nat.zero_le _⟩
    | tcall g as =>
      simp only [varBoundCode] at hvb
      have has' := varBoundArgs_substArgs hal as (Nat.le_trans hvb hleB)
      unfold unpackRetCode; dsimp only
      split
      · exact ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le]; exact ⟨by omega, hfa, has'⟩, Nat.zero_le _⟩
      · exact ⟨has', Nat.zero_le _⟩
    | trap => unfold unpackRetCode; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem lookupCtorArgs_mem {z : Var} {es : List Arg} :
    ∀ {cm : List (Var × List Arg)}, lookupCtorArgs z cm = some es → (z, es) ∈ cm
  | [], h => by cases h
  | (x, es') :: rest, h => by
    unfold lookupCtorArgs at h
    split at h
    · next hxz =>
      have : x = z := beq_iff_eq.mp hxz; subst this
      injection h with hes; subst hes; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupCtorArgs_mem h)

private theorem eraseUsing_subset {x : Var} {cm : List (Var × List Arg)} {p : Var × List Arg}
    (hp : p ∈ eraseUsing x cm) : p ∈ cm :=
  (List.mem_filter.mp hp).1

private theorem eraseUsingList_subset :
    ∀ (ps : List Var) (cm : List (Var × List Arg)) (p : Var × List Arg),
      p ∈ eraseUsingList ps cm → p ∈ cm
  | [], _, _, hp => hp
  | x :: xs, cm, p, hp => eraseUsing_subset (eraseUsingList_subset xs (eraseUsing x cm) p hp)

private theorem varBound_joinBound_spliceUnbox (g : FunId) (ci : CtorInfo)
    (vOff jOff vars joins : Nat) (jLoop : Option Nat) (jCont : Nat)
    (hjc : jCont < jOff) (hjl : ∀ (jl : Nat), jLoop = some jl → jl < jOff) :
    ∀ (sz : Nat) (c : Code), sizeOf c ≤ sz →
      ∀ (cm : List (Var × List Arg)),
        (∀ p ∈ cm, varBoundArgs p.2 ≤ vars) →
        varBoundCode c ≤ vars →
        joinBoundCode c ≤ joins →
        varBoundCode (spliceUnbox g ci vOff jOff jLoop jCont cm c) ≤ vOff + vars ∧
        joinBoundCode (spliceUnbox g ci vOff jOff jLoop jCont cm c) ≤ jOff + joins := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    intro c hsz cm hcm hvb hjb
    cases c with
    | bind x rhs k =>
      simp only [varBoundCode, Nat.max_le] at hvb
      simp only [joinBoundCode] at hjb
      have hszK : sizeOf k < sz := by simp only [Code.bind.sizeOf_spec] at hsz; omega
      have hcmE : ∀ p ∈ eraseUsing x cm, varBoundArgs p.2 ≤ vars :=
        fun p hp => hcm p (eraseUsing_subset hp)
      cases rhs with
      | ctor c' es =>
        simp only [varBoundRhs] at hvb
        unfold spliceUnbox; dsimp only
        split
        · have hcm' : ∀ p ∈ (x, es) :: eraseUsing x cm, varBoundArgs p.2 ≤ vars := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact hvb.2.1
            · exact hcmE p hmem
          have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) _ hcm' hvb.2.2 hjb
          split
          · exact ⟨hvK, hjK⟩
          · exact ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le]
                      exact ⟨by omega, varBoundArgs_shiftArgs vOff es vars hvb.2.1, hvK⟩, hjK⟩
        · have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) _ hcmE hvb.2.2 hjb
          exact ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le]
                    exact ⟨by omega, varBoundArgs_shiftArgs vOff es vars hvb.2.1, hvK⟩, hjK⟩
      | _ =>
        unfold spliceUnbox
        have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) _ hcmE hvb.2.2 hjb
        exact ⟨by simp only [varBoundCode, Nat.max_le]
                  exact ⟨by omega, varBoundRhs_shiftRhs vOff _ vars hvb.2.1, hvK⟩, hjK⟩
    | jp j ps rec b k =>
      simp only [varBoundCode, Nat.max_le] at hvb
      simp only [joinBoundCode, Nat.max_le] at hjb
      have hszB : sizeOf b < sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
      have hszK : sizeOf k < sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
      have hcmB : ∀ p ∈ eraseUsingList ps cm, varBoundArgs p.2 ≤ vars :=
        fun p hp => hcm p (eraseUsingList_subset ps cm p hp)
      have ⟨hvB, hjB⟩ := ih (sizeOf b) hszB b (Nat.le_refl _) _ hcmB hvb.2.1 hjb.2.1
      have ⟨hvK, hjK⟩ := ih (sizeOf k) hszK k (Nat.le_refl _) cm hcm hvb.2.2 hjb.2.2
      unfold spliceUnbox
      exact ⟨by simp only [varBoundCode, Nat.max_le]; exact ⟨varBoundList_map_add vOff ps vars hvb.1, hvB, hvK⟩,
             by simp only [joinBoundCode, Nat.max_le]; exact ⟨by omega, hjB, hjK⟩⟩
    | jmp j as =>
      simp only [varBoundCode] at hvb; simp only [joinBoundCode] at hjb
      unfold spliceUnbox
      exact ⟨varBoundArgs_shiftArgs vOff as vars hvb, by simp only [joinBoundCode]; omega⟩
    | case x alts d =>
      simp only [varBoundCode, Nat.max_le] at hvb
      simp only [joinBoundCode, Nat.max_le] at hjb
      have halts : ∀ (as : List Alt), sizeOf as < sz →
          varBoundAlts as ≤ vars → joinBoundAlts as ≤ joins →
          varBoundAlts (spliceUnboxAlts g ci vOff jOff jLoop jCont cm as) ≤ vOff + vars ∧
          joinBoundAlts (spliceUnboxAlts g ci vOff jOff jLoop jCont cm as) ≤ jOff + joins := by
        intro as
        induction as with
        | nil => intro _ _ _; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        | cons alt rest iha =>
          intro hszA hvA hjA
          cases alt with
          | mk ck b =>
            simp only [varBoundAlts, Nat.max_le] at hvA
            simp only [joinBoundAlts, Nat.max_le] at hjA
            have hszB : sizeOf b < sz := by
              simp only [List.cons.sizeOf_spec, Alt.mk.sizeOf_spec] at hszA; omega
            have hszR : sizeOf rest < sz := by
              simp only [List.cons.sizeOf_spec, Alt.mk.sizeOf_spec] at hszA; omega
            have ⟨hvB, hjB⟩ := ih (sizeOf b) hszB b (Nat.le_refl _) cm hcm hvA.1 hjA.1
            have ⟨hvR, hjR⟩ := iha hszR hvA.2 hjA.2
            unfold spliceUnboxAlts
            exact ⟨Nat.max_le.mpr ⟨hvB, hvR⟩, Nat.max_le.mpr ⟨hjB, hjR⟩⟩
      have hopt : varBoundOpt (spliceUnboxOpt g ci vOff jOff jLoop jCont cm d) ≤ vOff + vars ∧
          joinBoundOpt (spliceUnboxOpt g ci vOff jOff jLoop jCont cm d) ≤ jOff + joins := by
        cases d with
        | none => unfold spliceUnboxOpt; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        | some cd =>
          unfold spliceUnboxOpt
          have hszD : sizeOf cd < sz := by
            simp only [Code.case.sizeOf_spec, Option.some.sizeOf_spec] at hsz; omega
          exact ih (sizeOf cd) hszD cd (Nat.le_refl _) cm hcm hvb.2.2 hjb.2
      have ⟨hvA, hjA⟩ := halts alts (by simp only [Code.case.sizeOf_spec] at hsz; omega) hvb.2.1 hjb.1
      unfold spliceUnbox
      exact ⟨by simp only [varBoundCode, Nat.max_le]; exact ⟨by omega, hvA, hopt.1⟩,
             by simp only [joinBoundCode, Nat.max_le]; exact ⟨hjA, hopt.2⟩⟩
    | ret a =>
      cases a with
      | var z =>
        unfold spliceUnbox
        cases hlu : lookupCtorArgs z cm with
        | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        | some es =>
          have hmem := lookupCtorArgs_mem hlu
          exact ⟨varBoundArgs_shiftArgs vOff es vars (hcm _ hmem), by simp only [joinBoundCode]; omega⟩
      | lit _ => unfold spliceUnbox; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | erased => unfold spliceUnbox; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | tcall h bs =>
      simp only [varBoundCode] at hvb
      unfold spliceUnbox
      split
      · cases hjl' : jLoop with
        | none => exact ⟨varBoundArgs_shiftArgs vOff bs vars hvb, Nat.zero_le _⟩
        | some jl =>
          have := hjl jl hjl'
          exact ⟨varBoundArgs_shiftArgs vOff bs vars hvb, by simp only [joinBoundCode]; omega⟩
      · exact ⟨varBoundArgs_shiftArgs vOff bs vars hvb, Nat.zero_le _⟩
    | trap => unfold spliceUnbox; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem varBound_joinBound_bindParams (vOff bV bJ : Nat) :
    ∀ (ps : List Var) (as : List Arg) (body : Code),
      varBoundList ps + vOff ≤ bV → varBoundArgs as ≤ bV →
      varBoundCode body ≤ bV → joinBoundCode body ≤ bJ →
      varBoundCode (bindParams vOff ps as body) ≤ bV ∧ joinBoundCode (bindParams vOff ps as body) ≤ bJ
  | [], _, body, _, _, hv, hj => ⟨hv, hj⟩
  | _ :: _, [], body, _, _, hv, hj => ⟨hv, hj⟩
  | p :: ps, a :: as, body, hp, ha, hv, hj => by
    simp only [varBoundList] at hp
    simp only [varBoundArgs, Nat.max_le] at ha
    have ⟨hv', hj'⟩ := varBound_joinBound_bindParams vOff bV bJ ps as body (by omega) ha.2 hv hj
    unfold bindParams
    exact ⟨by simp only [varBoundCode, varBoundRhs, Nat.max_le]; exact ⟨by omega, ha.1, hv'⟩, hj'⟩

private theorem pickRetCallee_spec {renv : RetEnv} {self : FunId} {st : ExpSt}
    {r : Var} {g : FunId} {nArgs : Nat} {k : Code} {rc : RetCallee} {cost : Nat}
    (h : pickRetCallee renv self st r g nArgs k = some (rc, cost)) :
    renv.get? g = some rc ∧ nArgs = rc.fd.params.length := by
  unfold pickRetCallee at h
  cases hg : renv.get? g with
  | none => rw [hg] at h; cases h
  | some rc' =>
    rw [hg] at h; dsimp only at h
    split at h
    · next hcond =>
      split at h
      · next hcond2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
        injection h with heq; injection heq with h1 _; subst h1
        exact ⟨rfl, hcond2.1.1.1.2⟩
      · cases h
    · split at h
      · next hcond2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
        injection h with heq; injection heq with h1 _; subst h1
        exact ⟨rfl, hcond2.1.1.1.2⟩
      · cases h

private theorem expandCode_bounds {P : Program} {renv : RetEnv} (hv : ValidRetEnv P renv)
    (self : FunId) :
    ∀ (sz : Nat) (c : Code), sizeOf c ≤ sz →
      ∀ (st : ExpSt),
        varBoundCode c ≤ st.vOff → joinBoundCode c ≤ st.jOff →
        let (c', st') := expandCode renv self st c
        st.vOff ≤ st'.vOff ∧ st.jOff ≤ st'.jOff ∧
        varBoundCode c' ≤ st'.vOff ∧ joinBoundCode c' ≤ st'.jOff := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    intro c hsz st hvb hjb
    cases c with
    | bind x rhs k =>
      simp only [varBoundCode, Nat.max_le] at hvb
      simp only [joinBoundCode] at hjb
      have hszK : sizeOf k < sz := by simp only [Code.bind.sizeOf_spec] at hsz; omega
      have hK := ih (sizeOf k) hszK k (Nat.le_refl _) st hvb.2.2 hjb
      cases rhs with
      | call g as =>
        unfold expandCode; dsimp only
        generalize hexK : expandCode renv self st k = resK at hK ⊢
        obtain ⟨k', st1⟩ := resK; dsimp only at hK ⊢
        cases hpick : pickRetCallee renv self st1 x g as.length k' with
        | none =>
          dsimp only
          refine ⟨hK.1, hK.2.1, ?_, hK.2.2.2⟩
          simp only [varBoundCode, varBoundRhs, Nat.max_le]
          exact ⟨by omega, Nat.le_trans hvb.2.1 hK.1, hK.2.2.1⟩
        | some p =>
          obtain ⟨rc, cost⟩ := p; dsimp only
          obtain ⟨hrc, _⟩ := pickRetCallee_spec hpick
          obtain ⟨_, hrcV, hrcJ, _, _, _, _⟩ := hv g rc hrc
          have hfdP : varBoundList (rc.fd.params.map (·.1)) ≤ rc.vars :=
            Nat.le_trans (Nat.le_max_left _ _) hrcV
          have hfdB : varBoundCode rc.fd.body ≤ rc.vars :=
            Nat.le_trans (Nat.le_max_right _ _) hrcV
          have huUnp := varBound_joinBound_unpackRetCode x rc.ctor st1.vOff (by omega)
            (sizeOf k') k' (Nat.le_refl _) .leaf false (fun _ _ h => by cases h) hK.2.2.1
          have hfv := varBoundList_fieldVars st1.vOff rc.ctor.arity
          split
          · dsimp only
            have hsp := varBound_joinBound_spliceUnbox g rc.ctor (st1.vOff + rc.ctor.arity)
              (st1.jOff + 1 + 1) rc.vars rc.joins (some (st1.jOff + 1)) st1.jOff
              (by omega) (fun jl h => by injection h with h; omega)
              (sizeOf rc.fd.body) rc.fd.body (Nat.le_refl _) [] (fun _ h => by cases h) hfdB hrcJ
            have hlp := varBoundList_map_add (st1.vOff + rc.ctor.arity)
              (rc.fd.params.map (·.1)) rc.vars hfdP
            refine ⟨by omega, by omega, ?_, ?_⟩
            · simp only [varBoundCode, Nat.max_le]
              refine ⟨by omega, by omega, ?_, by omega, by simp only [varBoundRhs] at hvb; omega⟩
              simpa [List.map_map, Function.comp_def] using hlp
            · simp only [joinBoundCode, Nat.max_le]
              exact ⟨by omega, Nat.le_trans huUnp.2 (by omega), by omega, hsp.2, by omega⟩
          · dsimp only
            have hsp := varBound_joinBound_spliceUnbox g rc.ctor (st1.vOff + rc.ctor.arity)
              (st1.jOff + 1) rc.vars rc.joins none st1.jOff
              (by omega) (fun _ h => by cases h)
              (sizeOf rc.fd.body) rc.fd.body (Nat.le_refl _) [] (fun _ h => by cases h) hfdB hrcJ
            have hbp := varBound_joinBound_bindParams (st1.vOff + rc.ctor.arity)
              (st1.vOff + rc.ctor.arity + rc.vars) (st1.jOff + 1 + rc.joins)
              (rc.fd.params.map (·.1)) as _ (by omega)
              (by simp only [varBoundRhs] at hvb; omega) hsp.1 hsp.2
            exact ⟨by omega, by omega,
                   by simp only [varBoundCode, Nat.max_le]; exact ⟨by omega, by omega, hbp.1⟩,
                   by simp only [joinBoundCode, Nat.max_le]; exact ⟨by omega, Nat.le_trans huUnp.2 (by omega), hbp.2⟩⟩
      | _ =>
        unfold expandCode; dsimp only
        generalize hexK : expandCode renv self st k = resK at hK ⊢
        obtain ⟨k', st1⟩ := resK; dsimp only at hK ⊢
        exact ⟨hK.1, hK.2.1,
               by simp only [varBoundCode, Nat.max_le]; exact ⟨by omega, Nat.le_trans hvb.2.1 hK.1, hK.2.2.1⟩,
               hK.2.2.2⟩
    | jp j ps rec b k =>
      simp only [varBoundCode, Nat.max_le] at hvb
      simp only [joinBoundCode, Nat.max_le] at hjb
      have hszB : sizeOf b < sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
      have hszK : sizeOf k < sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
      unfold expandCode; dsimp only
      have hB := ih (sizeOf b) hszB b (Nat.le_refl _) st hvb.2.1 hjb.2.1
      generalize hexB : expandCode renv self st b = resB at hB ⊢
      obtain ⟨b', st1⟩ := resB; dsimp only at hB ⊢
      have hK := ih (sizeOf k) hszK k (Nat.le_refl _) st1
        (Nat.le_trans hvb.2.2 hB.1) (Nat.le_trans hjb.2.2 hB.2.1)
      generalize hexK : expandCode renv self st1 k = resK at hK ⊢
      obtain ⟨k', st2⟩ := resK; dsimp only at hK ⊢
      exact ⟨Nat.le_trans hB.1 hK.1, Nat.le_trans hB.2.1 hK.2.1,
        by simp only [varBoundCode, Nat.max_le]
           exact ⟨Nat.le_trans hvb.1 (Nat.le_trans hB.1 hK.1), Nat.le_trans hB.2.2.1 hK.1, hK.2.2.1⟩,
        by simp only [joinBoundCode, Nat.max_le]
           exact ⟨Nat.le_trans hjb.1 (Nat.le_trans hB.2.1 hK.2.1),
             Nat.le_trans hB.2.2.2 hK.2.1, hK.2.2.2⟩⟩
    | case x alts d =>
      simp only [varBoundCode, Nat.max_le] at hvb
      simp only [joinBoundCode, Nat.max_le] at hjb
      have halts : ∀ (as : List Alt) (st0 : ExpSt), sizeOf as < sz →
          varBoundAlts as ≤ st0.vOff → joinBoundAlts as ≤ st0.jOff →
          let (as', st') := expandAlts renv self st0 as
          st0.vOff ≤ st'.vOff ∧ st0.jOff ≤ st'.jOff ∧
          varBoundAlts as' ≤ st'.vOff ∧ joinBoundAlts as' ≤ st'.jOff := by
        intro as
        induction as with
        | nil => intro st0 _ _ _; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩
        | cons alt rest iha =>
          intro st0 hszA hvA hjA
          cases alt with
          | mk ck b =>
            simp only [varBoundAlts, Nat.max_le] at hvA
            simp only [joinBoundAlts, Nat.max_le] at hjA
            have hszB : sizeOf b < sz := by
              simp only [List.cons.sizeOf_spec, Alt.mk.sizeOf_spec] at hszA; omega
            have hszR : sizeOf rest < sz := by
              simp only [List.cons.sizeOf_spec, Alt.mk.sizeOf_spec] at hszA; omega
            unfold expandAlts; dsimp only
            have hB := ih (sizeOf b) hszB b (Nat.le_refl _) st0 hvA.1 hjA.1
            generalize hexB : expandCode renv self st0 b = resB at hB ⊢
            obtain ⟨b', st1⟩ := resB; dsimp only at hB ⊢
            have hR := iha st1 hszR (Nat.le_trans hvA.2 hB.1) (Nat.le_trans hjA.2 hB.2.1)
            generalize hexR : expandAlts renv self st1 rest = resR at hR ⊢
            obtain ⟨rest', st2⟩ := resR; dsimp only at hR ⊢
            exact ⟨Nat.le_trans hB.1 hR.1, Nat.le_trans hB.2.1 hR.2.1,
              Nat.max_le.mpr ⟨Nat.le_trans hB.2.2.1 hR.1, hR.2.2.1⟩,
              Nat.max_le.mpr ⟨Nat.le_trans hB.2.2.2 hR.2.1, hR.2.2.2⟩⟩
      unfold expandCode; dsimp only
      have hA := halts alts st (by simp only [Code.case.sizeOf_spec] at hsz; omega) hvb.2.1 hjb.1
      generalize hexA : expandAlts renv self st alts = resA at hA ⊢
      obtain ⟨alts', st1⟩ := resA; dsimp only at hA ⊢
      cases d with
      | none =>
        unfold expandOpt; dsimp only
        exact ⟨hA.1, hA.2.1,
          by simp only [varBoundCode, varBoundOpt, Nat.max_le]; exact ⟨Nat.le_trans hvb.1 hA.1, hA.2.2.1, Nat.zero_le _⟩,
          by simp only [joinBoundCode, joinBoundOpt, Nat.max_le]; exact ⟨hA.2.2.2, Nat.zero_le _⟩⟩
      | some cd =>
        unfold expandOpt; dsimp only
        have hszD : sizeOf cd < sz := by
          simp only [Code.case.sizeOf_spec, Option.some.sizeOf_spec] at hsz; omega
        have hD := ih (sizeOf cd) hszD cd (Nat.le_refl _) st1
          (Nat.le_trans hvb.2.2 hA.1) (Nat.le_trans hjb.2 hA.2.1)
        generalize hexD : expandCode renv self st1 cd = resD at hD ⊢
        obtain ⟨d', st2⟩ := resD; dsimp only at hD ⊢
        exact ⟨Nat.le_trans hA.1 hD.1, Nat.le_trans hA.2.1 hD.2.1,
          by simp only [varBoundCode, varBoundOpt, Nat.max_le]
             exact ⟨Nat.le_trans hvb.1 (Nat.le_trans hA.1 hD.1), Nat.le_trans hA.2.2.1 hD.1, hD.2.2.1⟩,
          by simp only [joinBoundCode, joinBoundOpt, Nat.max_le]
             exact ⟨Nat.le_trans hA.2.2.2 hD.2.1, hD.2.2.2⟩⟩
    | jmp _ _ | ret _ | tcall _ _ | trap =>
      unfold expandCode; exact ⟨Nat.le_refl _, Nat.le_refl _, hvb, hjb⟩

/-! ## 3. Exact same-program, same-clock equality for `unpackRetCode` -/

structure UnpackEnvRel (r : Nat) (ci : CtorInfo) (fvs : List Val) (uBase : Nat)
    (al : Src.NatMap Var) (rBound : Bool) (ρ ρ' : Env) : Prop where
  fields : ∀ j (hj : j < fvs.length), ρ'.get? (uBase + j) = some fvs[j]
  al_r_none : al.get? r = none
  r_val : rBound = false → ρ.get? r = some (.ctor ci fvs)
  agree : ∀ (y : Nat), y < uBase → (rBound = false → y ≠ r) →
    match al.get? y with
    | some u => ∃ j, ∃ (hj : j < fvs.length), u = uBase + j ∧ ρ.get? y = some fvs[j]
    | none => ρ'.get? y = ρ.get? y

private theorem evalArgs_fieldArgs {ρ' : Env} {fvs : List Val} {uBase : Nat}
    (hf : ∀ j (hj : j < fvs.length), ρ'.get? (uBase + j) = some fvs[j]) :
    evalArgs ρ' (fieldArgs uBase fvs.length) = some fvs := by
  unfold fieldArgs
  have hconcat : ∀ (as : List Arg) (b : Arg) (vs : List Val) (v : Val),
      evalArgs ρ' as = some vs → b.eval ρ' = some v →
      evalArgs ρ' (as ++ [b]) = some (vs ++ [v]) := by
    intro as b vs v
    induction as generalizing vs with
    | nil =>
      intro h1 h2; simp only [evalArgs, Option.some.injEq] at h1; subst h1
      simp [evalArgs, h2]
    | cons a rest iha =>
      intro h1 h2
      rw [List.cons_append, Fir.evalArgs_cons]; rw [Fir.evalArgs_cons] at h1
      cases ha : a.eval ρ' with
      | none => rw [ha] at h1; cases h1
      | some w =>
        rw [ha] at h1; simp only [Option.bind_some] at h1
        cases hr : evalArgs ρ' rest with
        | none => rw [hr] at h1; cases h1
        | some ws =>
          rw [hr] at h1; simp only [Option.map_some, Option.some.injEq] at h1; subst h1
          rw [iha ws hr h2]; rfl
  have h : ∀ (n : Nat) (hn : n ≤ fvs.length),
      evalArgs ρ' ((List.range n).map fun j => Arg.var (uBase + j)) = some (fvs.take n) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ihm =>
      intro hm
      rw [List.range_succ, List.map_append, List.map_singleton]
      rw [hconcat _ (Arg.var (uBase + m)) _ (fvs[m]'(by omega)) (ihm (by omega)) (hf m (by omega))]
      congr 1
      rw [List.take_succ_eq_append_getElem (by omega)]
  simpa using h fvs.length (Nat.le_refl _)

private theorem unpackEnv_materialize {r : Nat} {ci : CtorInfo} {fvs : List Val} {uBase : Nat}
    {al : Src.NatMap Var} {ρ ρ' : Env}
    (hfvs : fvs.length = ci.arity) (hr : r < uBase)
    (henv : UnpackEnvRel r ci fvs uBase al false ρ ρ') :
    evalArgs ρ' (fieldArgs uBase ci.arity) = some fvs ∧
    UnpackEnvRel r ci fvs uBase al true ρ (ρ'.insert r (.ctor ci fvs)) := by
  have hev : evalArgs ρ' (fieldArgs uBase ci.arity) = some fvs := by
    rw [← hfvs]; exact evalArgs_fieldArgs henv.fields
  refine ⟨hev, ⟨?_, henv.al_r_none, (fun h => by cases h), ?_⟩⟩
  · intro j hj; rw [nm_get?_insert_ne (by omega)]; exact henv.fields j hj
  · intro y hy _
    by_cases hyr : y = r
    · subst hyr; rw [henv.al_r_none, nm_get?_insert_self, henv.r_val rfl]
    · have hag := henv.agree y hy (fun _ => hyr)
      cases hg : al.get? y with
      | some u => rw [hg] at hag; exact hag
      | none => rw [hg] at hag; rw [nm_get?_insert_ne hyr]; exact hag

private theorem unpackEnv_evalArg {r : Nat} {ci : CtorInfo} {fvs : List Val} {uBase : Nat}
    {al : Src.NatMap Var} {rBound : Bool} {ρ ρ' : Env}
    (henv : UnpackEnvRel r ci fvs uBase al rBound ρ ρ')
    (a : Arg) (ha : varBoundArg a ≤ uBase)
    (hnoR : rBound = false → argUsesVar r (substArg al a) = false) :
    (substArg al a).eval ρ' = a.eval ρ := by
  cases a with
  | lit l => rfl
  | erased => rfl
  | var x =>
    simp only [varBoundArg] at ha
    have hx : (x : Nat) < uBase := Nat.lt_of_succ_le ha
    have hneq : rBound = false → (x : Nat) ≠ r := by
      intro hrb hxr; subst hxr
      have h0 := hnoR hrb
      simp only [substArg, Src.NatMap.getD, henv.al_r_none, Option.getD_none, argUsesVar, beq_self_eq_true] at h0
      cases h0
    have hag := henv.agree x hx hneq
    simp only [substArg, Arg.eval, Src.NatMap.getD]
    cases hg : al.get? x with
    | none => rw [hg] at hag; exact hag
    | some u =>
      rw [hg] at hag
      obtain ⟨j, hj, rfl, hval⟩ := hag
      simp only [Option.getD_some]
      rw [henv.fields j hj, hval]

private theorem unpackEnv_evalArgs {r : Nat} {ci : CtorInfo} {fvs : List Val} {uBase : Nat}
    {al : Src.NatMap Var} {rBound : Bool} {ρ ρ' : Env}
    (henv : UnpackEnvRel r ci fvs uBase al rBound ρ ρ') :
    ∀ (as : List Arg), varBoundArgs as ≤ uBase →
      (rBound = false → argsUseVar r (substArgs al as) = false) →
      evalArgs ρ' (substArgs al as) = evalArgs ρ as
  | [], _, _ => rfl
  | a :: rest, ha, hnoR => by
    simp only [varBoundArgs, Nat.max_le] at ha
    simp only [substArgs, List.map_cons, Fir.evalArgs_cons]
    have h1 : rBound = false → argUsesVar r (substArg al a) = false := fun hrb => by
      have h0 := hnoR hrb
      simp only [substArgs, List.map_cons, argsUseVar, Bool.or_eq_false_iff] at h0; exact h0.1
    have h2 : rBound = false → argsUseVar r (substArgs al rest) = false := fun hrb => by
      have h0 := hnoR hrb
      simp only [substArgs, List.map_cons, argsUseVar, Bool.or_eq_false_iff] at h0; exact h0.2
    have hrest := unpackEnv_evalArgs henv rest ha.2 h2
    simp only [substArgs] at hrest
    rw [unpackEnv_evalArg henv a ha.1 h1, hrest]

private theorem unpackEnv_evalRhs (P' : Program) {r : Nat} {ci : CtorInfo} {fvs : List Val}
    {uBase : Nat} {al : Src.NatMap Var} {rBound : Bool} {ρ ρ' : Env}
    (henv : UnpackEnvRel r ci fvs uBase al rBound ρ ρ')
    (rhs : Rhs) (hrhs : varBoundRhs rhs ≤ uBase)
    (hnoR : rBound = false → rhsUsesVar r (substRhs al rhs) = false) :
    Fir.evalRhs P' ρ' (substRhs al rhs) = Fir.evalRhs P' ρ rhs := by
  cases rhs with
  | arg a => simp only [substRhs, Fir.evalRhs]; rw [unpackEnv_evalArg henv a hrhs hnoR]
  | ctor c as => simp only [substRhs, Fir.evalRhs]; rw [unpackEnv_evalArgs henv as hrhs hnoR]
  | proj x ck i =>
    simp only [varBoundRhs] at hrhs
    have harg : (substArg al (.var x)).eval ρ' = (Arg.var x).eval ρ :=
      unpackEnv_evalArg henv (.var x) hrhs hnoR
    simp only [substArg, Arg.eval] at harg
    simp only [substRhs, Fir.evalRhs, harg]
  | prim op as => simp only [substRhs, Fir.evalRhs]; rw [unpackEnv_evalArgs henv as hrhs hnoR]
  | call f as => rfl

private theorem unpackEnv_insert {r : Nat} {ci : CtorInfo} {fvs : List Val} {uBase : Nat}
    {al : Src.NatMap Var} {rBound : Bool} {ρ ρ' : Env}
    (henv : UnpackEnvRel r ci fvs uBase al rBound ρ ρ')
    (x : Nat) (hx : x < uBase) (v : Val) :
    UnpackEnvRel r ci fvs uBase (al.erase x) (rBound || x == r) (ρ.insert x v) (ρ'.insert x v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; rw [nm_get?_insert_ne (by omega)]; exact henv.fields j hj
  · by_cases hxr : x = r
    · subst hxr; exact nm_get?_erase_self al x
    · rw [nm_get?_erase_ne (Ne.symm hxr)]; exact henv.al_r_none
  · intro hrb
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hrb
    rw [nm_get?_insert_ne (Ne.symm hrb.2)]; exact henv.r_val hrb.1
  · intro y hy hneq
    by_cases hyx : y = x
    · subst hyx; rw [nm_get?_erase_self, nm_get?_insert_self, nm_get?_insert_self]
    · rw [nm_get?_erase_ne hyx, nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
      have hneq' : rBound = false → y ≠ r := by
        intro hrb hyr
        by_cases hxr : x = r
        · exact hyx (hyr.trans hxr.symm)
        · exact hneq (by simp [hrb, hxr]) hyr
      exact henv.agree y hy hneq'

private theorem unpackEnv_bindAll_erase {r : Nat} {ci : CtorInfo} {fvs : List Val} {uBase : Nat}
    {rBound : Bool} :
    ∀ (ps : List Var) (vs : List Val) (al : Src.NatMap Var) (ρ ρ' : Env),
      vs.length = ps.length →
      varBoundList ps ≤ uBase →
      (rBound = false → ps.contains r = false) →
      UnpackEnvRel r ci fvs uBase al rBound ρ ρ' →
      UnpackEnvRel r ci fvs uBase (eraseAll al ps) rBound (bindAll ρ ps vs) (bindAll ρ' ps vs)
  | [], [], al, ρ, ρ', _, _, _, henv => henv
  | _ :: _, [], _, _, _, hlen, _, _, _ => by cases hlen
  | [], _ :: _, _, _, _, hlen, _, _, _ => by cases hlen
  | p :: ps, v :: vs, al, ρ, ρ', hlen, hps, hnoR, henv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [varBoundList, Nat.max_le] at hps
    have hpr : rBound = false → (p : Nat) ≠ r := fun hrb h => by
      subst h; have := hnoR hrb; simp at this
    have hpsR : rBound = false → ps.contains r = false := fun hrb => by
      have := hnoR hrb; simp only [List.contains_cons, Bool.or_eq_false_iff] at this; exact this.2
    have h1 := unpackEnv_insert henv p (by omega) v
    have hrbEq : (rBound || p == r) = rBound := by
      cases rBound with
      | true => rfl
      | false => simp [beq_false_of_ne (hpr rfl)]
    rw [hrbEq] at h1
    exact unpackEnv_bindAll_erase ps vs (al.erase p) (ρ.insert p v) (ρ'.insert p v)
      hlen hps.2 hpsR h1

private theorem bindAll_fieldVars_get? {uBase : Nat} :
    ∀ (fvs : List Val) (ρ : Env),
      (∀ j (hj : j < fvs.length), (bindAll ρ (fieldVars uBase fvs.length) fvs).get? (uBase + j) = some fvs[j]) ∧
      (∀ (y : Nat), y < uBase → (bindAll ρ (fieldVars uBase fvs.length) fvs).get? y = ρ.get? y) := by
  intro fvs ρ
  have hgen : ∀ (start : Nat) (xs : List Val) (m : Env),
      (∀ j (hj : j < xs.length),
        (bindAll m ((List.range xs.length).map (fun i => start + i)) xs).get? (start + j) = some xs[j]) ∧
      (∀ (y : Nat), y < start →
        (bindAll m ((List.range xs.length).map (fun i => start + i)) xs).get? y = m.get? y) := by
    intro start xs
    induction xs generalizing start with
    | nil => intro m; exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | cons x rest ih =>
      intro m
      have hmap : (List.range (rest.length + 1)).map (fun i => start + i) =
          start :: (List.range rest.length).map (fun i => (start + 1) + i) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left; intro i _; simp only [Function.comp_def]; omega
      have ⟨h1, h2⟩ := ih (start + 1) (m.insert start x)
      refine ⟨?_, ?_⟩
      · intro j hj
        have hstep : bindAll m ((List.range (x :: rest).length).map (fun i => start + i)) (x :: rest) =
            bindAll (m.insert start x) ((List.range rest.length).map (fun i => (start + 1) + i)) rest := by
          rw [List.length_cons, hmap, bindAll]
        rw [hstep]
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [h2 start (by omega), nm_get?_insert_self]
        | succ j' =>
          have hidx : start + (j' + 1) = (start + 1) + j' := by omega
          rw [hidx, h1 j' (by simp only [List.length_cons] at hj; omega)]
          rfl
      · intro y hy
        have hstep : bindAll m ((List.range (x :: rest).length).map (fun i => start + i)) (x :: rest) =
            bindAll (m.insert start x) ((List.range rest.length).map (fun i => (start + 1) + i)) rest := by
          rw [List.length_cons, hmap, bindAll]
        rw [hstep, h2 y (by omega), nm_get?_insert_ne (by omega)]
  exact hgen uBase fvs ρ

inductive UnpackJRel (r : Nat) (ci : CtorInfo) (fvs : List Val) (uBase : Nat) :
    List JEntry → List JEntry → Prop where
  | same (J : List JEntry) : UnpackJRel r ci fvs uBase J J
  | cons {e e' : JEntry} {rest rest' : List JEntry}
      {alE : Src.NatMap Var} {rBoundE : Bool}
      (hid : e'.id = e.id) (hch : e'.charged = e.charged)
      (hps : e'.params = e.params) (hrec : e'.isRec = e.isRec)
      (hbody : e'.body = unpackRetCode r ci uBase (eraseAll alE e.params) rBoundE e.body)
      (hvb : varBoundCode e.body ≤ uBase)
      (hvps : varBoundList e.params ≤ uBase)
      (hnoR : rBoundE = false → e.params.contains r = false)
      (henv : UnpackEnvRel r ci fvs uBase alE rBoundE e.env e'.env)
      (htail : UnpackJRel r ci fvs uBase rest rest') :
      UnpackJRel r ci fvs uBase (e :: rest) (e' :: rest')

private theorem unpackJRel_lookup {r : Var} {ci : CtorInfo} {fvs : List Val} {uBase : Nat}
    {j : JoinId} {J J' : List JEntry} (hJ : UnpackJRel r ci fvs uBase J J') :
    match lookupJ j J with
    | none => lookupJ j J' = none
    | some (e, rest) =>
      (lookupJ j J' = some (e, rest)) ∨
      ∃ e' rest' alE rBoundE,
        lookupJ j J' = some (e', rest') ∧
        e'.charged = e.charged ∧ e'.params = e.params ∧ e'.isRec = e.isRec ∧
        e'.body = unpackRetCode r ci uBase (eraseAll alE e.params) rBoundE e.body ∧
        varBoundCode e.body ≤ uBase ∧ varBoundList e.params ≤ uBase ∧
        (rBoundE = false → e.params.contains r = false) ∧
        UnpackEnvRel r ci fvs uBase alE rBoundE e.env e'.env ∧
        UnpackJRel r ci fvs uBase (e.after rest) (e'.after rest') := by
  induction hJ with
  | same J0 => cases lookupJ j J0 with | none => rfl | some _ => exact Or.inl rfl
  | @cons e e' rest rest' alE rBoundE hid hch hps hrec hbody hvb hvps hnoR henv htail ih =>
    unfold lookupJ
    rw [hid]
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte]
      refine Or.inr ⟨e', rest', alE, rBoundE, rfl, hch, hps, hrec, hbody, hvb, hvps, hnoR, henv, ?_⟩
      unfold JEntry.after; rw [hrec]
      split
      · exact UnpackJRel.cons hid rfl hps rfl hbody hvb hvps hnoR henv htail
      · exact htail
    · simp only [heq, ↓reduceIte]
      exact ih

theorem unpackRetCode_eq (P' : Program) (r : Nat) (ci : CtorInfo) (fvs : List Val) (uBase : Nat)
    (hfvs : fvs.length = ci.arity) (hr : r < uBase) :
    ∀ k ρ ρ' J J' al rBound c,
      varBoundCode c ≤ uBase →
      UnpackEnvRel r ci fvs uBase al rBound ρ ρ' →
      UnpackJRel r ci fvs uBase J J' →
      Fir.eval P' k ρ' J' (unpackRetCode r ci uBase al rBound c) = Fir.eval P' k ρ J c := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hcode : ∀ m ρ ρ' J J' al rBound c,
        c.size + jweight J ≤ m →
        varBoundCode c ≤ uBase →
        UnpackEnvRel r ci fvs uBase al rBound ρ ρ' →
        UnpackJRel r ci fvs uBase J J' →
        Fir.eval P' k ρ' J' (unpackRetCode r ci uBase al rBound c) = Fir.eval P' k ρ J c := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro ρ ρ' J J' al rBound c hm hvb henv hJ
        cases c with
        | bind x rhs c' =>
          simp only [varBoundCode, Nat.max_le] at hvb
          have hm' : c'.size + jweight J < m := by simp only [Code.size] at hm; omega
          have hxlt : (x : Nat) < uBase := Nat.lt_of_succ_le hvb.1
          cases rhs with
          | proj y ck j =>
            unfold unpackRetCode; dsimp only
            split
            · next hcond =>
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
                Option.isNone_iff_eq_none] at hcond
              obtain ⟨⟨⟨⟨hrbf, hyr⟩, hck⟩, hjlt⟩, _⟩ := hcond
              rw [hyr, hck]
              have hval : Fir.evalRhs P' ρ (.proj r ci.key j) = .ok (fvs[j]'(by omega)) := by
                simp only [Fir.evalRhs, henv.r_val hrbf, Val.asCtor, ↓reduceIte,
                  List.getElem?_eq_getElem (by omega : j < fvs.length), Result.ofOption]
              rw [Fir.eval_bind_proj, hval, Result.bind_ok]
              split
              · next hxr =>
                have hxr' : x = r := beq_iff_eq.mp hxr; rw [hxr']
                rw [Fir.eval_bind_arg]
                simp only [Fir.evalRhs, Arg.eval, henv.fields j (by omega), Result.ofOption, Result.bind_ok]
                have henv' : UnpackEnvRel r ci fvs uBase (al.erase r) true
                    (ρ.insert r (fvs[j]'(by omega))) (ρ'.insert r (fvs[j]'(by omega))) := by
                  simpa using unpackEnv_insert henv r hr (fvs[j]'(by omega))
                exact ihm _ hm' _ _ J J' (al.erase r) true c' (Nat.le_refl _) hvb.2.2 henv' hJ
              · next hxr =>
                have hxr' : (x : Nat) ≠ r := by simpa using hxr
                have henv' : UnpackEnvRel r ci fvs uBase (al.insert x (uBase + j)) false
                    (ρ.insert x (fvs[j]'(by omega))) ρ' := by
                  refine ⟨henv.fields, by rw [nm_get?_insert_ne (Ne.symm hxr')]; exact henv.al_r_none,
                    by intro _; rw [nm_get?_insert_ne (Ne.symm hxr')]; exact henv.r_val hrbf, ?_⟩
                  intro w hw hwr
                  by_cases hwx : w = x
                  · subst hwx; rw [nm_get?_insert_self, nm_get?_insert_self]; exact ⟨j, by omega, rfl, rfl⟩
                  · rw [nm_get?_insert_ne hwx, nm_get?_insert_ne hwx]; exact (hrbf ▸ henv).agree w hw hwr
                exact ihm _ hm' _ _ J J' (al.insert x (uBase + j)) false c' (Nat.le_refl _) hvb.2.2 henv' hJ
            · split
              · next hmat =>
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
                obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
                rw [Fir.eval_bind_ctor]
                simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok, substRhs]
                rw [Fir.eval_bind_proj, Fir.eval_bind_proj]
                have hevR := unpackEnv_evalRhs P' henvM (.proj y ck j) hvb.2.1 (fun h => by cases h)
                simp only [substRhs] at hevR; rw [hevR]
                exact Result.bind_congr _ fun v => by
                  have h1 := unpackEnv_insert henvM x hxlt v; simp only [Bool.true_or] at h1
                  exact ihm _ hm' _ _ J J' (al.erase x) true c' (Nat.le_refl _) hvb.2.2 h1 hJ
              · next hnoMat =>
                have hnoR : rBound = false → rhsUsesVar r (substRhs al (.proj y ck j)) = false := by
                  intro hrb
                  cases hu : rhsUsesVar r (substRhs al (.proj y ck j)) with
                  | false => rfl
                  | true => exact absurd (by simp [hrb, hu]) hnoMat
                have hevR := unpackEnv_evalRhs P' henv (.proj y ck j) hvb.2.1 hnoR
                simp only [substRhs] at hevR ⊢
                rw [Fir.eval_bind_proj, Fir.eval_bind_proj, hevR]
                exact Result.bind_congr _ fun v =>
                  ihm _ hm' _ _ J J' (al.erase x) (rBound || x == r) c' (Nat.le_refl _)
                    hvb.2.2 (unpackEnv_insert henv x hxlt v) hJ
          | call g as =>
            unfold unpackRetCode; dsimp only
            split
            · next hmat =>
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
              obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
              rw [Fir.eval_bind_ctor]
              simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok, substRhs]
              rw [Fir.eval_bindCall, Fir.eval_bindCall]
              rw [unpackEnv_evalArgs henvM as hvb.2.1 (fun h => by cases h)]
              exact Result.bind_congr _ fun vs => Result.bind_congr _ fun v => by
                have h1 := unpackEnv_insert henvM x hxlt v; simp only [Bool.true_or] at h1
                exact ihm _ hm' _ _ J J' (al.erase x) true c' (Nat.le_refl _) hvb.2.2 h1 hJ
            · next hnoMat =>
              have hnoR : rBound = false → argsUseVar r (substArgs al as) = false := by
                intro hrb
                cases hu : argsUseVar r (substArgs al as) with
                | false => rfl
                | true => exact absurd (by simp [hrb, hu, substRhs, rhsUsesVar]) hnoMat
              simp only [substRhs]
              rw [Fir.eval_bindCall, Fir.eval_bindCall, unpackEnv_evalArgs henv as hvb.2.1 hnoR]
              exact Result.bind_congr _ fun vs => Result.bind_congr _ fun v =>
                ihm _ hm' _ _ J J' (al.erase x) (rBound || x == r) c' (Nat.le_refl _)
                  hvb.2.2 (unpackEnv_insert henv x hxlt v) hJ
          | arg a =>
            unfold unpackRetCode; dsimp only
            split
            · next hmat =>
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
              obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
              rw [Fir.eval_bind_ctor]
              simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok, substRhs]
              rw [Fir.eval_bind_arg, Fir.eval_bind_arg]
              simp only [Fir.evalRhs, unpackEnv_evalArg henvM a hvb.2.1 (fun h => by cases h)]
              exact Result.bind_congr _ fun v => by
                have h1 := unpackEnv_insert henvM x hxlt v; simp only [Bool.true_or] at h1
                exact ihm _ hm' _ _ J J' (al.erase x) true c' (Nat.le_refl _) hvb.2.2 h1 hJ
            · next hnoMat =>
              have hnoR : rBound = false → rhsUsesVar r (substRhs al (.arg a)) = false := by
                intro hrb
                cases hu : rhsUsesVar r (substRhs al (.arg a)) with
                | false => rfl
                | true => exact absurd (by simp [hrb, hu]) hnoMat
              have hevR := unpackEnv_evalRhs P' henv (.arg a) hvb.2.1 hnoR
              simp only [substRhs] at hevR ⊢
              rw [Fir.eval_bind_arg, Fir.eval_bind_arg, hevR]
              exact Result.bind_congr _ fun v =>
                ihm _ hm' _ _ J J' (al.erase x) (rBound || x == r) c' (Nat.le_refl _)
                  hvb.2.2 (unpackEnv_insert henv x hxlt v) hJ
          | ctor c0 as =>
            unfold unpackRetCode; dsimp only
            split
            · next hmat =>
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
              obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
              rw [Fir.eval_bind_ctor]
              simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok, substRhs]
              rw [Fir.eval_bind_ctor, Fir.eval_bind_ctor]
              simp only [Fir.evalRhs, unpackEnv_evalArgs henvM as hvb.2.1 (fun h => by cases h)]
              exact Result.bind_congr _ fun v => by
                have h1 := unpackEnv_insert henvM x hxlt v; simp only [Bool.true_or] at h1
                exact ihm _ hm' _ _ J J' (al.erase x) true c' (Nat.le_refl _) hvb.2.2 h1 hJ
            · next hnoMat =>
              have hnoR : rBound = false → rhsUsesVar r (substRhs al (.ctor c0 as)) = false := by
                intro hrb
                cases hu : rhsUsesVar r (substRhs al (.ctor c0 as)) with
                | false => rfl
                | true => exact absurd (by simp [hrb, hu]) hnoMat
              have hevR := unpackEnv_evalRhs P' henv (.ctor c0 as) hvb.2.1 hnoR
              simp only [substRhs] at hevR ⊢
              rw [Fir.eval_bind_ctor, Fir.eval_bind_ctor, hevR]
              exact Result.bind_congr _ fun v =>
                ihm _ hm' _ _ J J' (al.erase x) (rBound || x == r) c' (Nat.le_refl _)
                  hvb.2.2 (unpackEnv_insert henv x hxlt v) hJ
          | prim op as =>
            unfold unpackRetCode; dsimp only
            split
            · next hmat =>
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
              obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
              rw [Fir.eval_bind_ctor]
              simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok, substRhs]
              rw [Fir.eval_bind_prim, Fir.eval_bind_prim]
              simp only [Fir.evalRhs, unpackEnv_evalArgs henvM as hvb.2.1 (fun h => by cases h)]
              exact Result.bind_congr _ fun v => by
                have h1 := unpackEnv_insert henvM x hxlt v; simp only [Bool.true_or] at h1
                exact ihm _ hm' _ _ J J' (al.erase x) true c' (Nat.le_refl _) hvb.2.2 h1 hJ
            · next hnoMat =>
              have hnoR : rBound = false → rhsUsesVar r (substRhs al (.prim op as)) = false := by
                intro hrb
                cases hu : rhsUsesVar r (substRhs al (.prim op as)) with
                | false => rfl
                | true => exact absurd (by simp [hrb, hu]) hnoMat
              have hevR := unpackEnv_evalRhs P' henv (.prim op as) hvb.2.1 hnoR
              simp only [substRhs] at hevR ⊢
              rw [Fir.eval_bind_prim, Fir.eval_bind_prim, hevR]
              exact Result.bind_congr _ fun v =>
                ihm _ hm' _ _ J J' (al.erase x) (rBound || x == r) c' (Nat.le_refl _)
                  hvb.2.2 (unpackEnv_insert henv x hxlt v) hJ
        | jp j ps rec b c' =>
          simp only [varBoundCode, Nat.max_le] at hvb
          let eOrig : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
          have hm' : c'.size + jweight (eOrig :: J) < m := by
            simp only [Code.size, jweight, JEntry.weight, eOrig, Bool.false_eq_true, ↓reduceIte] at hm ⊢
            omega
          unfold unpackRetCode; dsimp only
          split
          · next hmat =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
            obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
            rw [Fir.eval_bind_ctor]
            simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok]
            rw [Fir.eval_jp, Fir.eval_jp]
            let eNew : JEntry :=
              { id := j, charged := false, env := ρ'.insert r (.ctor ci fvs),
                params := ps, body := unpackRetCode r ci uBase (eraseAll al ps) true b, isRec := rec }
            have hJ' := UnpackJRel.cons (r := r) (ci := ci) (fvs := fvs) (uBase := uBase)
              (e := eOrig) (e' := eNew)
              rfl rfl rfl rfl rfl hvb.2.1 hvb.1 (fun h => by cases h) henvM hJ
            exact ihm _ hm' ρ (ρ'.insert r (.ctor ci fvs)) (eOrig :: J) (eNew :: J') al true c'
              (Nat.le_refl _) hvb.2.2 henvM hJ'
          · next hnoMat =>
            rw [Fir.eval_jp, Fir.eval_jp]
            have hnoR : rBound = false → ps.contains r = false := by
              intro hrb
              cases hc : ps.contains r with
              | false => rfl
              | true => exact absurd (by simp only [hrb, hc, Bool.not_false, Bool.true_or, Bool.and_self]) hnoMat
            let eNew : JEntry :=
              { id := j, charged := false, env := ρ',
                params := ps, body := unpackRetCode r ci uBase (eraseAll al ps) rBound b, isRec := rec }
            have hJ' := UnpackJRel.cons (r := r) (ci := ci) (fvs := fvs) (uBase := uBase)
              (e := eOrig) (e' := eNew)
              rfl rfl rfl rfl rfl hvb.2.1 hvb.1 hnoR henv hJ
            exact ihm _ hm' ρ ρ' (eOrig :: J) (eNew :: J') al rBound c' (Nat.le_refl _) hvb.2.2 henv hJ'
        | jmp j as =>
          simp only [varBoundCode] at hvb
          have hJmpCore : ∀ (m' : Env) (rB : Bool),
              UnpackEnvRel r ci fvs uBase al rB ρ m' →
              (rB = false → argsUseVar r (substArgs al as) = false) →
              Fir.eval P' k m' J' (.jmp j (substArgs al as)) = Fir.eval P' k ρ J (.jmp j as) := by
            intro m' rB henv' hnoR
            rw [Fir.eval_jmp, Fir.eval_jmp, unpackEnv_evalArgs henv' as hvb hnoR]
            have hlu := unpackJRel_lookup (j := j) hJ
            cases hL : lookupJ j J with
            | none => rw [hL] at hlu; rw [hlu]
            | some pair =>
              obtain ⟨e, rest⟩ := pair
              rw [hL] at hlu
              rcases hlu with hsame | ⟨e', rest', alE, rBoundE, hL', hch, hps, hrec, hbody, hvbE, hvpsE, hnoRE, henvE, hJafter⟩
              · rw [hsame]
              · rw [hL']
                simp only [Result.ofOption, Result.bind_ok]
                refine Result.bind_congr _ fun vs => ?_
                unfold Fir.jumpTo
                rw [hps, hch]
                by_cases hlen : vs.length = e.params.length
                · simp only [hlen, ↓reduceIte]
                  have henvCall := unpackEnv_bindAll_erase e.params vs alE e.env e'.env hlen hvpsE hnoRE henvE
                  rw [hbody]
                  by_cases hc : e.charged = true
                  · simp only [hc, ↓reduceIte]
                    cases k with
                    | zero => rfl
                    | succ k' => exact ih k' (Nat.lt_succ_self k') _ _ _ _ _ _ e.body hvbE henvCall hJafter
                  · have hcf : e.charged = false := Bool.eq_false_iff.mpr hc
                    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                    have hw := jump_measure hL hcf
                    have hlt : e.body.size + jweight (e.after rest) < m := by
                      simp only [Code.size] at hm hw; omega
                    exact ihm _ hlt _ _ _ _ _ _ e.body (Nat.le_refl _) hvbE henvCall hJafter
                · simp only [hlen, ↓reduceIte]
          unfold unpackRetCode; dsimp only
          split
          · next hmat =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
            obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
            rw [Fir.eval_bind_ctor]
            simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok]
            exact hJmpCore (ρ'.insert r (.ctor ci fvs)) true henvM (fun h => by cases h)
          · next hnoMat =>
            exact hJmpCore ρ' rBound henv fun hrb => by
              cases hu : argsUseVar r (substArgs al as) with
              | false => rfl
              | true => exact absurd (by simp [hrb, hu]) hnoMat
        | case x alts d =>
          simp only [varBoundCode, Nat.max_le] at hvb
          unfold unpackRetCode; dsimp only
          split
          · next hcond =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
            obtain ⟨hrbf, hx'r⟩ := hcond
            have hxr : (x : Nat) = r := by
              dsimp only [Src.NatMap.getD] at hx'r
              cases hg : al.get? x with
              | none => rw [hg, Option.getD_none] at hx'r; exact hx'r
              | some u =>
                rw [hg, Option.getD_some] at hx'r
                by_cases hxr0 : (x : Nat) = r
                · exact hxr0
                · have hag := henv.agree x (Nat.lt_of_succ_le hvb.1) (fun _ => hxr0)
                  rw [hg] at hag; obtain ⟨j, _, hu, _⟩ := hag
                  have hEq : uBase + j = r := hu.symm.trans hx'r
                  omega
            rw [hxr]
            rw [Fir.eval_case, henv.r_val hrbf]
            simp only [Result.ofOption, Result.bind_ok, Val.asCtor]
            have hcase : ∀ (as : List Alt),
                Code.altsSize as + Code.optSize d + jweight J + 2 ≤ m →
                varBoundAlts as ≤ uBase →
                Fir.eval P' k ρ' J' (unpackRetCase r ci uBase al as d) =
                  Fir.evalAlts P' k ρ J ci.key as d := by
              intro as
              induction as with
              | nil =>
                intro ha _
                rw [Fir.evalAlts_nil]
                cases d with
                | none =>
                  unfold unpackRetCase
                  obtain ⟨hevM, _⟩ := unpackEnv_materialize hfvs hr (hrbf ▸ henv)
                  rw [Fir.eval_bind_ctor]
                  simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok]
                  rw [Fir.eval_case, nm_get?_insert_self]
                  simp [Result.ofOption, Val.asCtor, Fir.evalAlts_nil]
                | some cd =>
                  unfold unpackRetCase
                  exact ihm (cd.size + jweight J)
                    (by simp only [Code.altsSize, Code.optSize] at ha; omega)
                    ρ ρ' J J' al false cd (Nat.le_refl _) hvb.2.2 (hrbf ▸ henv) hJ
              | cons alt rest iha =>
                intro ha hvA
                cases alt with
                | mk key b =>
                  simp only [varBoundAlts, Nat.max_le] at hvA
                  unfold unpackRetCase
                  rw [Fir.evalAlts_cons]
                  split
                  · exact ihm (b.size + jweight J)
                      (by simp only [Code.altsSize] at ha; omega)
                      ρ ρ' J J' al false b (Nat.le_refl _) hvA.1 (hrbf ▸ henv) hJ
                  · exact iha (by simp only [Code.altsSize] at ha; have := Code.size_pos b; omega) hvA.2
            exact hcase alts (by simp only [Code.size] at hm; omega) hvb.2.1
          · next hnoFold =>
            have hCaseCore : ∀ (m' : Env) (rB : Bool),
                UnpackEnvRel r ci fvs uBase al rB ρ m' →
                (rB = false → argUsesVar r (substArg al (.var x)) = false) →
                Fir.eval P' k m' J' (.case (al.getD x x) (unpackRetAlts r ci uBase al rB alts) (unpackRetOpt r ci uBase al rB d)) =
                  Fir.eval P' k ρ J (.case x alts d) := by
              intro m' rB henv' hnoR
              rw [Fir.eval_case, Fir.eval_case]
              have harg : (substArg al (.var x)).eval m' = (Arg.var x).eval ρ :=
                unpackEnv_evalArg henv' (.var x) hvb.1 hnoR
              simp only [substArg, Arg.eval] at harg
              rw [harg]
              refine Result.bind_congr _ fun v => ?_
              cases v.asCtor P'.known with
              | none => rfl
              | some kf =>
                have halts : ∀ (as : List Alt),
                    Code.altsSize as + Code.optSize d + jweight J + 2 ≤ m →
                    varBoundAlts as ≤ uBase →
                    Fir.evalAlts P' k m' J' kf.1 (unpackRetAlts r ci uBase al rB as)
                      (unpackRetOpt r ci uBase al rB d) =
                    Fir.evalAlts P' k ρ J kf.1 as d := by
                  intro as
                  induction as with
                  | nil =>
                    intro ha _
                    unfold unpackRetAlts
                    rw [Fir.evalAlts_nil, Fir.evalAlts_nil]
                    cases d with
                    | none => unfold unpackRetOpt; rfl
                    | some cd =>
                      unfold unpackRetOpt
                      exact ihm (cd.size + jweight J)
                        (by simp only [Code.altsSize, Code.optSize] at ha; omega)
                        ρ m' J J' al rB cd (Nat.le_refl _) hvb.2.2 henv' hJ
                  | cons alt rest iha =>
                    intro ha hvA
                    cases alt with
                    | mk key b =>
                      simp only [varBoundAlts, Nat.max_le] at hvA
                      unfold unpackRetAlts
                      rw [Fir.evalAlts_cons, Fir.evalAlts_cons]
                      split
                      · exact ihm (b.size + jweight J)
                          (by simp only [Code.altsSize] at ha; omega)
                          ρ m' J J' al rB b (Nat.le_refl _) hvA.1 henv' hJ
                      · exact iha (by simp only [Code.altsSize] at ha; have := Code.size_pos b; omega) hvA.2
                exact halts alts (by simp only [Code.size] at hm; omega) hvb.2.1
            split
            · next hmat =>
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
              obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
              rw [Fir.eval_bind_ctor]
              simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok]
              exact hCaseCore (ρ'.insert r (.ctor ci fvs)) true henvM (fun h => by cases h)
            · exact hCaseCore ρ' rBound henv fun hrb => by
                cases hu : argUsesVar r (substArg al (.var x)) with
                | false => rfl
                | true =>
                  simp only [substArg, argUsesVar, beq_iff_eq] at hu
                  exact absurd (by simp [hrb, hu]) hnoFold
        | ret a =>
          simp only [varBoundCode] at hvb
          unfold unpackRetCode; dsimp only
          split
          · next hmat =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
            obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
            rw [Fir.eval_bind_ctor]
            simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok]
            rw [Fir.eval_ret, Fir.eval_ret, unpackEnv_evalArg henvM a hvb (fun h => by cases h)]
          · next hnoMat =>
            rw [Fir.eval_ret, Fir.eval_ret]
            have hnoR : rBound = false → argUsesVar r (substArg al a) = false := by
              intro hrb
              cases hu : argUsesVar r (substArg al a) with
              | false => rfl
              | true => exact absurd (by simp [hrb, hu]) hnoMat
            rw [unpackEnv_evalArg henv a hvb hnoR]
        | tcall g as =>
          simp only [varBoundCode] at hvb
          unfold unpackRetCode; dsimp only
          split
          · next hmat =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmat
            obtain ⟨hevM, henvM⟩ := unpackEnv_materialize hfvs hr (hmat.1 ▸ henv)
            rw [Fir.eval_bind_ctor]
            simp only [Fir.evalRhs, hevM, hfvs, ↓reduceIte, Result.bind_ok]
            rw [Fir.eval_tcall, Fir.eval_tcall, unpackEnv_evalArgs henvM as hvb (fun h => by cases h)]
          · next hnoMat =>
            rw [Fir.eval_tcall, Fir.eval_tcall]
            have hnoR : rBound = false → argsUseVar r (substArgs al as) = false := by
              intro hrb
              cases hu : argsUseVar r (substArgs al as) with
              | false => rfl
              | true => exact absurd (by simp [hrb, hu]) hnoMat
            rw [unpackEnv_evalArgs henv as hvb hnoR]
        | trap => unfold unpackRetCode; rw [Fir.eval_trap, Fir.eval_trap]
    exact fun ρ ρ' J J' al rBound c => hcode (c.size + jweight J) ρ ρ' J J' al rBound c (Nat.le_refl _)

/-! ## 4. Callee return-unboxing simulation (`spliceUnbox_fwd` & `spliceUnbox_bwd`) -/

/-- Environment relation for `spliceUnbox`:
* every `x < vars` not in `dropped` satisfies `ρ'.get? (vOff + x) = ρ.get? x`,
* every `(z, es)` in `cm` corresponds to a concrete tuple `fvs` with
  `ρ.get? z = some (.ctor ci fvs)` and `evalArgs ρ' (shiftArgs vOff es) = some fvs`. -/
structure SpliceEnvRel (vOff vars : Nat) (ci : CtorInfo)
    (cm : List (Var × List Arg)) (dropped : List Var) (ρ ρ' : Env) : Prop where
  agree : ∀ x < vars, x ∉ dropped → ∀ v, ρ.get? x = some v → ρ'.get? (vOff + x) = some v
  cm_ok : ∀ p ∈ cm,
    ∃ fvs, fvs.length = ci.arity ∧ ρ.get? p.1 = some (.ctor ci fvs) ∧
      evalArgs ρ' (shiftArgs vOff p.2) = some fvs

private theorem argUsesVar_false_eval {ρ' : Env} {vOff x : Nat} {v : Val}
    (a : Arg) (h : argUsesVar x a = false) :
    (shiftArg vOff a).eval (ρ'.insert (vOff + x) v) = (shiftArg vOff a).eval ρ' := by
  cases a with
  | lit _ => rfl
  | erased => rfl
  | var y =>
    simp only [argUsesVar, beq_eq_false_iff_ne] at h
    simp only [shiftArg, Arg.eval]
    exact nm_get?_insert_ne (fun heq => h (Nat.add_left_cancel heq))

private theorem argsUseVar_false_eval {ρ' : Env} {vOff x : Nat} {v : Val} :
    ∀ (as : List Arg), argsUseVar x as = false →
      evalArgs (ρ'.insert (vOff + x) v) (shiftArgs vOff as) = evalArgs ρ' (shiftArgs vOff as)
  | [], _ => rfl
  | a :: rest, h => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at h
    simp only [shiftArgs, List.map_cons, Fir.evalArgs_cons]
    have hr := argsUseVar_false_eval (ρ' := ρ') (vOff := vOff) (x := x) (v := v) rest h.2
    simp only [shiftArgs] at hr
    rw [argUsesVar_false_eval a h.1, hr]

private theorem spliceEnv_evalArg {vOff vars : Nat} {ci : CtorInfo}
    {cm : List (Var × List Arg)} {dropped : List Var} {ρ ρ' : Env}
    (henv : SpliceEnvRel vOff vars ci cm dropped ρ ρ')
    (a : Arg) (ha : varBoundArg a ≤ vars)
    (hnd : ∀ z ∈ dropped, argUsesVar z a = false) {v : Val}
    (hv : a.eval ρ = some v) :
    (shiftArg vOff a).eval ρ' = some v := by
  cases a with
  | lit _ => exact hv
  | erased => exact hv
  | var x =>
    simp only [varBoundArg] at ha
    have hnot : x ∉ dropped := fun hx => by
      have := hnd x hx; simp [argUsesVar] at this
    exact henv.agree x (by omega) hnot v hv

private theorem spliceEnv_evalArgs {vOff vars : Nat} {ci : CtorInfo}
    {cm : List (Var × List Arg)} {dropped : List Var} {ρ ρ' : Env}
    (henv : SpliceEnvRel vOff vars ci cm dropped ρ ρ') :
    ∀ (as : List Arg), varBoundArgs as ≤ vars →
      (∀ z ∈ dropped, argsUseVar z as = false) →
      ∀ {vs : List Val}, evalArgs ρ as = some vs →
      evalArgs ρ' (shiftArgs vOff as) = some vs
  | [], _, _, _, hev => by simp only [evalArgs, Option.some.injEq] at hev; subst hev; rfl
  | a :: rest, ha, hnd, vs, hev => by
    simp only [varBoundArgs, Nat.max_le] at ha
    rw [Fir.evalArgs_cons] at hev
    cases ha1 : a.eval ρ with
    | none => rw [ha1] at hev; cases hev
    | some v =>
      rw [ha1] at hev; simp only [Option.bind_some] at hev
      cases hrest : evalArgs ρ rest with
      | none => rw [hrest] at hev; cases hev
      | some ws =>
        rw [hrest] at hev; simp only [Option.map_some, Option.some.injEq] at hev; subst hev
        have h1 : ∀ z ∈ dropped, argUsesVar z a = false := fun z hz => by
          have := hnd z hz; simp only [argsUseVar, Bool.or_eq_false_iff] at this; exact this.1
        have h2 : ∀ z ∈ dropped, argsUseVar z rest = false := fun z hz => by
          have := hnd z hz; simp only [argsUseVar, Bool.or_eq_false_iff] at this; exact this.2
        simp only [shiftArgs, List.map_cons, Fir.evalArgs_cons]
        have hr := spliceEnv_evalArgs henv rest ha.2 h2 hrest
        simp only [shiftArgs] at hr
        rw [spliceEnv_evalArg henv a ha.1 h1 ha1, hr]; rfl

private theorem spliceEnv_evalRhs {P P' : Program}
    (hct : P'.ctors = P.ctors) (hkn : P'.known = P.known)
    {vOff vars : Nat} {ci : CtorInfo}
    {cm : List (Var × List Arg)} {dropped : List Var} {ρ ρ' : Env}
    (henv : SpliceEnvRel vOff vars ci cm dropped ρ ρ')
    (rhs : Rhs) (hrhs : varBoundRhs rhs ≤ vars)
    (hnd : ∀ z ∈ dropped, rhsUsesVar z rhs = false)
    (hne : Fir.evalRhs P ρ rhs ≠ .stuck) :
    Fir.evalRhs P' ρ' (shiftRhs vOff rhs) = Fir.evalRhs P ρ rhs := by
  have hPeq : ∀ r, Fir.evalRhs P' ρ' r = Fir.evalRhs P ρ' r := by
    intro r; cases r with
    | arg _ | ctor _ _ | call _ _ => rfl
    | proj _ _ _ => simp [Fir.evalRhs, hkn]
    | prim _ _ => simp [Fir.evalRhs, primResult, boolVal, Program.ctorInfo?, hct, hkn]
  rw [hPeq]
  cases rhs with
  | arg a =>
    simp only [Fir.evalRhs] at hne ⊢
    cases ha : a.eval ρ with
    | none => rw [ha] at hne; exact absurd rfl hne
    | some v => simp only [shiftRhs, spliceEnv_evalArg henv a hrhs hnd ha]
  | ctor c as =>
    simp only [Fir.evalRhs] at hne ⊢
    cases ha : evalArgs ρ as with
    | none => rw [ha] at hne; exact absurd rfl hne
    | some vs => simp only [shiftRhs, spliceEnv_evalArgs henv as hrhs hnd ha]
  | proj x ck i =>
    simp only [varBoundRhs] at hrhs
    simp only [Fir.evalRhs] at hne ⊢
    cases hx : ρ.get? x with
    | none => rw [hx] at hne; exact absurd rfl hne
    | some v =>
      have hnot : x ∉ dropped := fun h => by have := hnd x h; simp [rhsUsesVar] at this
      simp only [shiftRhs, henv.agree x (by omega) hnot v hx]
  | prim op as =>
    simp only [Fir.evalRhs] at hne ⊢
    cases ha : evalArgs ρ as with
    | none => rw [ha] at hne; exact absurd rfl hne
    | some vs => simp only [shiftRhs, spliceEnv_evalArgs henv as hrhs hnd ha]
  | call _ _ => exact absurd rfl hne

private theorem spliceEnv_insert {vOff vars : Nat} {ci : CtorInfo}
    {cm : List (Var × List Arg)} {dropped : List Var} {ρ ρ' : Env}
    (henv : SpliceEnvRel vOff vars ci cm dropped ρ ρ') (x : Var) (v : Val) :
    SpliceEnvRel vOff vars ci (eraseUsing x cm) (dropped.filter (· != x))
      (ρ.insert x v) (ρ'.insert (vOff + x) v) := by
  refine ⟨?_, ?_⟩
  · intro y hy hnot w hw
    by_cases hyx : y = x
    · subst hyx; rw [nm_get?_insert_self] at hw; injection hw with h; subst h; exact nm_get?_insert_self _ _ _
    · have hnot' : y ∉ dropped := fun h => hnot (List.mem_filter.mpr ⟨h, by simp [hyx]⟩)
      rw [nm_get?_insert_ne hyx] at hw
      rw [nm_get?_insert_ne (by omega)]
      exact henv.agree y hy hnot' w hw
  · intro p hp
    have hmem := List.mem_filter.mp hp
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hmem
    obtain ⟨fvs, hlen, hρ, hρ'⟩ := henv.cm_ok p hmem.1
    exact ⟨fvs, hlen, by rw [nm_get?_insert_ne hmem.2.1]; exact hρ,
      by rw [argsUseVar_false_eval p.2 hmem.2.2]; exact hρ'⟩

private theorem spliceEnv_dropCtor {vOff vars : Nat} {ci : CtorInfo}
    {cm : List (Var × List Arg)} {dropped : List Var} {ρ ρ' : Env}
    (henv : SpliceEnvRel vOff vars ci cm dropped ρ ρ')
    (z : Var) (es : List Arg) (fvs : List Val) (hlen : fvs.length = ci.arity)
    (hev : evalArgs ρ' (shiftArgs vOff es) = some fvs) :
    SpliceEnvRel vOff vars ci ((z, es) :: eraseUsing z cm) (z :: dropped)
      (ρ.insert z (.ctor ci fvs)) ρ' := by
  refine ⟨?_, ?_⟩
  · intro y hy hnot w hw
    have hyz : y ≠ z := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : y ∉ dropped := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [nm_get?_insert_ne hyz] at hw
    exact henv.agree y hy hnot' w hw
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨fvs, hlen, nm_get?_insert_self ρ z (.ctor ci fvs), hev⟩
    · have hf := List.mem_filter.mp hmem
      simp only [Bool.and_eq_true, bne_iff_ne] at hf
      obtain ⟨fvs', hlen', hρ', hev'⟩ := henv.cm_ok p hf.1
      exact ⟨fvs', hlen', by rw [nm_get?_insert_ne hf.2.1]; exact hρ', hev'⟩

private theorem spliceEnv_keepCtor {vOff vars : Nat} {ci : CtorInfo}
    {cm : List (Var × List Arg)} {dropped : List Var} {ρ ρ' : Env}
    (henv : SpliceEnvRel vOff vars ci cm dropped ρ ρ')
    (z : Var) (es : List Arg) (fvs : List Val) (hlen : fvs.length = ci.arity)
    (hev : evalArgs ρ' (shiftArgs vOff es) = some fvs)
    (hzNo : argsUseVar z es = false) :
    SpliceEnvRel vOff vars ci ((z, es) :: eraseUsing z cm) (dropped.filter (· != z))
      (ρ.insert z (.ctor ci fvs)) (ρ'.insert (vOff + z) (.ctor ci fvs)) := by
  have h1 := spliceEnv_insert henv z (.ctor ci fvs)
  refine ⟨h1.agree, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hmem
  · exact ⟨fvs, hlen, nm_get?_insert_self ρ z (.ctor ci fvs),
      by rw [argsUseVar_false_eval es hzNo]; exact hev⟩
  · exact h1.cm_ok p hmem

private theorem spliceEnv_bindAll {vOff vars : Nat} {ci : CtorInfo} :
    ∀ (ps : List Var) (vs : List Val) (cm : List (Var × List Arg)) (dropped : List Var) (ρ ρ' : Env),
      vs.length = ps.length →
      SpliceEnvRel vOff vars ci cm dropped ρ ρ' →
      SpliceEnvRel vOff vars ci (eraseUsingList ps cm) (dropped.filter fun z => !ps.contains z)
        (bindAll ρ ps vs) (bindAll ρ' (ps.map (vOff + ·)) vs)
  | [], [], cm, dropped, ρ, ρ', _, henv => by
    have hft : ∀ (xs : List Var), xs.filter (fun _ => !false) = xs := by
      intro xs; induction xs with | nil => rfl | cons _ _ ih => rw [List.filter_cons, ih]; rfl
    simp only [eraseUsingList, List.foldl_nil, List.contains_nil, hft,
      List.map_nil, bindAll]; exact henv
  | _ :: _, [], _, _, _, _, hlen, _ => by cases hlen
  | [], _ :: _, _, _, _, _, hlen, _ => by cases hlen
  | p :: ps, v :: vs, cm, dropped, ρ, ρ', hlen, henv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [eraseUsingList, List.foldl_cons, List.map_cons, bindAll]
    have hstep := spliceEnv_insert henv p v
    have hrec := spliceEnv_bindAll ps vs (eraseUsing p cm) (dropped.filter (· != p))
      (ρ.insert p v) (ρ'.insert (vOff + p) v) hlen hstep
    have hfilt : (dropped.filter (· != p)).filter (fun z => !ps.contains z) =
        dropped.filter (fun z => !(p :: ps).contains z) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro z _
      simp only [List.contains_cons, Bool.not_or]
      cases ps.contains z <;> by_cases hzp : z = p <;> simp [hzp, bne]
    rw [hfilt] at hrec; exact hrec

private theorem bindAll_shift_fresh {vOff vars : Nat} {ci : CtorInfo}
    (ps : List Var) (vs : List Val) (ρ' : Env) (hlen : vs.length = ps.length) :
    SpliceEnvRel vOff vars ci [] [] (bindAll .leaf ps vs) (bindAll ρ' (ps.map (vOff + ·)) vs) := by
  have h0 : SpliceEnvRel vOff vars ci [] [] .leaf ρ' :=
    ⟨(fun _ _ _ _ h => by cases h), (fun _ h => by cases h)⟩
  have h1 := spliceEnv_bindAll ps vs [] [] .leaf ρ' hlen h0
  have he : ∀ (xs : List Var), eraseUsingList xs [] = [] := by
    intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih
  rw [he ps] at h1
  exact h1

private theorem eval_bindParams (P' : Program) (k vOff : Nat) :
    ∀ (ps : List Var) (as : List Arg) (vs : List Val) (ρ ρ0 : Env) (J : List JEntry) (body : Code),
      ps.length = as.length →
      evalArgs ρ0 as = some vs →
      varBoundArgs as ≤ vOff →
      (∀ x < vOff, ρ.get? x = ρ0.get? x) →
      Fir.eval P' k ρ J (bindParams vOff ps as body) =
        Fir.eval P' k (bindAll ρ (ps.map (vOff + ·)) vs) J body
  | [], [], vs, ρ, _, J, body, _, hev, _, _ => by
    simp only [evalArgs, Option.some.injEq] at hev; subst hev; rfl
  | [], _ :: _, _, _, _, _, _, hlen, _, _, _ => by cases hlen
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _ => by cases hlen
  | p :: ps, a :: as, vs, ρ, ρ0, J, body, hlen, hev, hba, hag => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [varBoundArgs, Nat.max_le] at hba
    rw [Fir.evalArgs_cons] at hev
    cases ha : a.eval ρ0 with
    | none => rw [ha] at hev; cases hev
    | some v =>
      rw [ha] at hev; simp only [Option.bind_some] at hev
      cases hrest : evalArgs ρ0 as with
      | none => rw [hrest] at hev; cases hev
      | some ws =>
        rw [hrest] at hev; simp only [Option.map_some, Option.some.injEq] at hev; subst hev
        have haρ : a.eval ρ = some v := by
          cases a with
          | lit _ => exact ha
          | erased => exact ha
          | var y => simp only [varBoundArg] at hba; simp only [Arg.eval]; rw [hag y (by omega)]; exact ha
        unfold bindParams
        rw [Fir.eval_bind_arg]
        simp only [Fir.evalRhs, haρ, Result.ofOption, Result.bind_ok, List.map_cons, bindAll]
        exact eval_bindParams P' k vOff ps as ws (ρ.insert (vOff + p) v) ρ0 J body
          hlen hrest hba.2 fun x hx => by rw [nm_get?_insert_ne (by omega)]; exact hag x hx

inductive SpliceJRel (g : FunId) (nParams : Nat) (ci : CtorInfo)
    (vOff jOff vars joins : Nat) (jLoop : Option JoinId) (jCont : JoinId)
    (JBase : List JEntry) : List JEntry → List JEntry → Prop where
  | base : SpliceJRel g nParams ci vOff jOff vars joins jLoop jCont JBase [] JBase
  | cons {e e' : JEntry} {rest rest' : List JEntry}
      {cmE : List (Var × List Arg)} {droppedE : List Var}
      (hid : e'.id = jOff + e.id)
      (hch : e'.charged = e.charged)
      (hps : e'.params = e.params.map (vOff + ·))
      (hrec : e'.isRec = e.isRec)
      (hbody : e'.body = spliceUnbox g ci vOff jOff jLoop jCont (eraseUsingList e.params cmE) e.body)
      (hvb : varBoundCode e.body ≤ vars)
      (hjb : joinBoundCode e.body ≤ joins)
      (hret : returnsProduct g nParams ci (eraseUsingList e.params cmE) e.body = true)
      (hself : jLoop = none → hasSelfTcall g e.body = false)
      (hdropped : ∀ z ∈ droppedE, e.params.contains z = true ∨ usedOnlyInRet z e.body = true)
      (henv : SpliceEnvRel vOff vars ci cmE droppedE e.env e'.env)
      (htail : SpliceJRel g nParams ci vOff jOff vars joins jLoop jCont JBase rest rest') :
      SpliceJRel g nParams ci vOff jOff vars joins jLoop jCont JBase (e :: rest) (e' :: rest')

private theorem spliceJRel_lookup_lt {g nParams ci vOff jOff vars joins jLoop jCont JBase}
    {j : Nat} (hj : j < jOff) {J J' : List JEntry}
    (hJ : SpliceJRel g nParams ci vOff jOff vars joins jLoop jCont JBase J J') :
    lookupJ j J' = lookupJ j JBase := by
  induction hJ with
  | base => rfl
  | @cons e e' rest rest' _ _ hid _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hne : jOff + e.id ≠ j := Nat.ne_of_gt (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
    simp only [lookupJ, hid, hne, ↓reduceIte]
    exact ih

private theorem spliceJRel_lookup_shift {g nParams ci vOff jOff vars joins jLoop jCont JBase}
    (hBase : ∀ e ∈ JBase, e.id < jOff)
    {j : Nat} {J J' : List JEntry}
    (hJ : SpliceJRel g nParams ci vOff jOff vars joins jLoop jCont JBase J J') :
    match lookupJ j J with
    | none => lookupJ (jOff + j) J' = none
    | some (e, rest) =>
      ∃ e' rest' cmE droppedE,
        lookupJ (jOff + j) J' = some (e', rest') ∧
        e'.charged = e.charged ∧
        e'.params = e.params.map (vOff + ·) ∧
        e'.isRec = e.isRec ∧
        e'.body = spliceUnbox g ci vOff jOff jLoop jCont (eraseUsingList e.params cmE) e.body ∧
        varBoundCode e.body ≤ vars ∧
        joinBoundCode e.body ≤ joins ∧
        returnsProduct g nParams ci (eraseUsingList e.params cmE) e.body = true ∧
        (jLoop = none → hasSelfTcall g e.body = false) ∧
        (∀ z ∈ droppedE, e.params.contains z = true ∨ usedOnlyInRet z e.body = true) ∧
        SpliceEnvRel vOff vars ci cmE droppedE e.env e'.env ∧
        SpliceJRel g nParams ci vOff jOff vars joins jLoop jCont JBase (e.after rest) (e'.after rest') := by
  induction hJ with
  | base =>
    simp only [lookupJ]
    have hnone : ∀ (xs : List JEntry), (∀ e ∈ xs, e.id < jOff) → lookupJ (jOff + j) xs = none := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons hd tl ih =>
        intro hall
        have hhd := hall hd (List.mem_cons_self ..)
        have hne : hd.id ≠ jOff + j := Nat.ne_of_lt (Nat.lt_of_lt_of_le hhd (Nat.le_add_right _ _))
        simp only [lookupJ, hne, ↓reduceIte]
        exact ih fun e he => hall e (List.mem_cons_of_mem _ he)
    exact hnone JBase hBase
  | @cons e e' rest rest' cmE droppedE hid hch hps hrec hbody hvb hjb hret hself hdropped henv htail ih =>
    unfold lookupJ
    rw [hid]
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte]
      refine ⟨e', rest', cmE, droppedE, rfl, hch, hps, hrec, hbody, hvb, hjb, hret, hself, hdropped, henv, ?_⟩
      unfold JEntry.after; rw [hrec]
      split
      · exact SpliceJRel.cons hid rfl hps rfl hbody hvb hjb hret hself hdropped henv htail
      · exact htail
    · have hne : jOff + e.id ≠ jOff + j := fun h => heq (Nat.add_left_cancel h)
      simp only [heq, hne, ↓reduceIte]
      exact ih

/-- Forward call-simulation hypothesis up to clock `k`. -/
def CallFwd (P P' : Program) (k : Nat) : Prop :=
  ∀ j ≤ k, ∀ f vs, Fir.evalCall P j f vs ≠ .timeout →
    ∃ k', Result.Refines Eq (Fir.evalCall P j f vs) (Fir.evalCall P' k' f vs)

/-- Backward clock map: doubles clock + 2 per round. -/
def roundClock (k : Nat) : Nat := 2 * k + 2

/-- Backward call-simulation hypothesis up to clock `k'`. -/
def CallBwd (P P' : Program) (k' : Nat) : Prop :=
  ∀ j ≤ k', ∀ kP, 2 * j + 1 ≤ kP → ∀ f vs,
    BackRefines (Fir.evalCall P kP f vs) (Fir.evalCall P' j f vs)

private theorem spliceUnbox_fwd {P P' : Program}
    (hct : P'.ctors = P.ctors) (hkn : P'.known = P.known)
    {g : FunId} {fd : Fun} {ci : CtorInfo} {vOff jOff vars joins : Nat}
    {jLoop : Option Nat} {jCont : Nat}
    {eCont : JEntry} {JCont JBase : List JEntry}
    (hPfun : P.fun? g = some fd)
    (hfdV : varBoundFun fd ≤ vars) (hfdJ : joinBoundCode fd.body ≤ joins)
    (hfdRet : returnsProduct g fd.params.length ci [] fd.body = true)
    (hfdSelf : jLoop = none → hasSelfTcall g fd.body = false)
    (hjc : jCont < jOff) (hjl : ∀ jl, jLoop = some jl → jl < jOff)
    (hBase : ∀ e ∈ JBase, e.id < jOff)
    (hContLu : lookupJ jCont JBase = some (eCont, JCont))
    (hContCh : eCont.charged = false)
    (hContPs : eCont.params.length = ci.arity)
    (hLoopSpec : ∀ jl, jLoop = some jl →
      ∃ eLoop, lookupJ jl JBase = some (eLoop, eCont :: JCont) ∧
        eLoop.charged = true ∧ eLoop.isRec = true ∧
        eLoop.params = fd.params.map (fun (p, _) => vOff + p) ∧
        eLoop.body = spliceUnbox g ci vOff jOff (some jl) jCont [] fd.body ∧
        JBase = eLoop :: eCont :: JCont)
    (contRun : Val → Result Val)
    (hContRun : ∀ fvs, fvs.length = ci.arity → contRun (.ctor ci fvs) ≠ .timeout →
      ∃ k', Result.Refines Eq (contRun (.ctor ci fvs))
        (Fir.eval P' k' (bindAll eCont.env eCont.params fvs) (eCont.after JCont) eCont.body)) :
    ∀ k, CallFwd P P' k →
      ∀ ρ ρ' J J' cm dropped c,
        varBoundCode c ≤ vars → joinBoundCode c ≤ joins →
        returnsProduct g fd.params.length ci cm c = true →
        (jLoop = none → hasSelfTcall g c = false) →
        (∀ z ∈ dropped, usedOnlyInRet z c = true) →
        SpliceEnvRel vOff vars ci cm dropped ρ ρ' →
        SpliceJRel g fd.params.length ci vOff jOff vars joins jLoop jCont JBase J J' →
        ((Fir.eval P k ρ J c).bind contRun) ≠ .timeout →
        ∃ k', Result.Refines Eq ((Fir.eval P k ρ J c).bind contRun)
          (Fir.eval P' k' ρ' J' (spliceUnbox g ci vOff jOff jLoop jCont cm c)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hCallFwd
    have hcode : ∀ m ρ ρ' J J' cm dropped c,
        c.size + jweight J ≤ m →
        varBoundCode c ≤ vars → joinBoundCode c ≤ joins →
        returnsProduct g fd.params.length ci cm c = true →
        (jLoop = none → hasSelfTcall g c = false) →
        (∀ z ∈ dropped, usedOnlyInRet z c = true) →
        SpliceEnvRel vOff vars ci cm dropped ρ ρ' →
        SpliceJRel g fd.params.length ci vOff jOff vars joins jLoop jCont JBase J J' →
        ((Fir.eval P k ρ J c).bind contRun) ≠ .timeout →
        ∃ k', Result.Refines Eq ((Fir.eval P k ρ J c).bind contRun)
          (Fir.eval P' k' ρ' J' (spliceUnbox g ci vOff jOff jLoop jCont cm c)) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro ρ ρ' J J' cm dropped c hm hvb hjb hret hself hdrop henv hJ hne
        cases c with
        | bind x rhs c' =>
          simp only [varBoundCode, Nat.max_le] at hvb
          simp only [joinBoundCode] at hjb
          have hm' : c'.size + jweight J < m := by simp only [Code.size] at hm; omega
          have hself' : jLoop = none → hasSelfTcall g c' = false := fun h => hself h
          have hndRhs : ∀ z ∈ dropped, rhsUsesVar z rhs = false := fun z hz => by
            have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true, Bool.not_eq_true'] at this
            exact this.1
          have hdropFilt : ∀ z ∈ dropped.filter (· != x), usedOnlyInRet z c' = true := fun z hz => by
            have hf := List.mem_filter.mp hz
            have hd := hdrop z hf.1
            simp only [usedOnlyInRet, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hd
            simp only [bne_iff_ne] at hf
            rcases hd.2 with hxz | hu
            · exact absurd hxz.symm hf.2
            · exact hu
          cases rhs with
          | call h bs =>
            simp only [returnsProduct, Bool.and_eq_true] at hret
            unfold spliceUnbox; simp only [shiftRhs]
            rw [Fir.eval_bindCall] at hne ⊢
            cases has : evalArgs ρ bs with
            | none => rw [has] at hne; exact ⟨0, .stuck⟩
            | some ws =>
              rw [has] at hne
              simp only [Result.ofOption, Result.bind_ok, Result.bind_assoc] at hne ⊢
              have has' := spliceEnv_evalArgs henv bs hvb.2.1 hndRhs has
              cases hcall : Fir.evalCall P k h ws with
              | timeout => rw [hcall] at hne; exact absurd rfl hne
              | stuck => exact ⟨0, .stuck⟩
              | trap =>
                rw [hcall] at hne
                obtain ⟨k1, hk1⟩ := hCallFwd k (Nat.le_refl _) h ws (by simp [hcall])
                rw [hcall] at hk1
                refine ⟨k1, ?_⟩
                rw [Fir.eval_bindCall, has']; simp only [Result.ofOption, Result.bind_ok]
                cases h1 : Fir.evalCall P' k1 h ws <;> rw [h1] at hk1 <;> cases hk1
                · exact .resource _
                · exact .trap
              | resource e =>
                rw [hcall] at hne
                obtain ⟨k1, hk1⟩ := hCallFwd k (Nat.le_refl _) h ws (by simp [hcall])
                rw [hcall] at hk1
                refine ⟨k1, ?_⟩
                rw [Fir.eval_bindCall, has']; simp only [Result.ofOption, Result.bind_ok]
                cases h1 : Fir.evalCall P' k1 h ws <;> rw [h1] at hk1 <;> cases hk1
                exact .resource _
              | ok v =>
                rw [hcall] at hne; simp only [Result.bind_ok] at hne ⊢
                obtain ⟨k1, hk1⟩ := hCallFwd k (Nat.le_refl _) h ws (by simp [hcall])
                rw [hcall] at hk1
                obtain ⟨k2, hk2⟩ := ihm _ hm' (ρ.insert x v) (ρ'.insert (vOff + x) v) J J'
                  (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _) hvb.2.2 hjb
                  hret.2 hself' hdropFilt (spliceEnv_insert henv x v) hJ hne
                refine ⟨max k1 k2, ?_⟩
                rw [Fir.eval_bindCall, has']; simp only [Result.ofOption, Result.bind_ok]
                cases h1 : Fir.evalCall P' k1 h ws with
                | resource e =>
                  have hmo := Fir.evalCall_mono P' h ws (Nat.le_max_left k1 k2) (by simp [h1])
                  dsimp only at hmo; rw [hmo, h1]
                  exact .resource e
                | ok v' =>
                  rw [h1] at hk1
                  cases hk1 with
                  | ok hveq =>
                    subst hveq
                    have hmo := Fir.evalCall_mono P' h ws (Nat.le_max_left k1 k2) (by simp [h1])
                    dsimp only at hmo; rw [hmo, h1, Result.bind_ok]
                    cases h2 : Fir.eval P' k2 (ρ'.insert (vOff + x) v) J'
                        (spliceUnbox g ci vOff jOff jLoop jCont (eraseUsing x cm) c') with
                    | timeout =>
                      rw [h2] at hk2
                      rcases hk2.of_timeout with ht | hst
                      · exact absurd ht hne
                      · rw [hst]; exact .stuck
                    | _ =>
                      have hmo2 := Fir.eval_mono P' (ρ'.insert (vOff + x) v) J'
                        (spliceUnbox g ci vOff jOff jLoop jCont (eraseUsing x cm) c')
                        (Nat.le_max_right k1 k2) (by simp [h2])
                      dsimp only at hmo2; rw [hmo2]
                      exact hk2
                | timeout => rw [h1] at hk1; cases hk1
                | trap => rw [h1] at hk1; cases hk1
                | stuck => rw [h1] at hk1; cases hk1
          | ctor c0 es =>
            rw [Fir.eval_bind_ctor, Result.bind_assoc] at hne ⊢
            cases has : evalArgs ρ es with
            | none => simp only [Fir.evalRhs, has] at hne ⊢; exact ⟨0, .stuck⟩
            | some fvs =>
              by_cases hlen : fvs.length = c0.arity
              · have hevP : Fir.evalRhs P ρ (.ctor c0 es) = .ok (.ctor c0 fvs) := by
                  simp [Fir.evalRhs, has, hlen]
                rw [hevP, Result.bind_ok] at hne ⊢
                have has' := spliceEnv_evalArgs henv es hvb.2.1 hndRhs has
                unfold returnsProduct at hret; dsimp only at hret
                unfold spliceUnbox; dsimp only
                by_cases hmatch : (c0 == ci && es.length == ci.arity && !argsUseVar x es) = true
                · simp only [hmatch, ↓reduceIte] at hret ⊢
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmatch
                  obtain ⟨⟨hc0, _⟩, hnoSelf⟩ := hmatch
                  subst hc0
                  by_cases hu : usedOnlyInRet x c' = true
                  · simp only [hu, ↓reduceIte]
                    have hdrop' : ∀ z ∈ x :: dropped, usedOnlyInRet z c' = true := by
                      intro z hz
                      rcases List.mem_cons.mp hz with rfl | hmem
                      · exact hu
                      · have hd := hdrop z hmem
                        simp only [usedOnlyInRet, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hd
                        rcases hd.2 with rfl | hu'
                        · exact hu
                        · exact hu'
                    exact ihm _ hm' (ρ.insert x (.ctor c0 fvs)) ρ' J J'
                      ((x, es) :: eraseUsing x cm) (x :: dropped) c' (Nat.le_refl _) hvb.2.2 hjb
                      hret hself' hdrop' (spliceEnv_dropCtor henv x es fvs hlen has') hJ hne
                  · have huf : usedOnlyInRet x c' = false := Bool.eq_false_iff.mpr hu
                    simp only [huf, Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨k', hk'⟩ := ihm _ hm' (ρ.insert x (.ctor c0 fvs)) (ρ'.insert (vOff + x) (.ctor c0 fvs))
                      J J' ((x, es) :: eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _)
                      hvb.2.2 hjb hret hself' hdropFilt
                      (spliceEnv_keepCtor henv x es fvs hlen has' hnoSelf) hJ hne
                    refine ⟨k', ?_⟩
                    rw [Fir.eval_bind_ctor]
                    simp only [Fir.evalRhs, has', hlen, ↓reduceIte, Result.bind_ok]
                    exact hk'
                · have hmf : (c0 == ci && es.length == ci.arity && !argsUseVar x es) = false :=
                    Bool.eq_false_iff.mpr hmatch
                  simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hret ⊢
                  obtain ⟨k', hk'⟩ := ihm _ hm' (ρ.insert x (.ctor c0 fvs)) (ρ'.insert (vOff + x) (.ctor c0 fvs))
                    J J' (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _)
                    hvb.2.2 hjb hret hself' hdropFilt (spliceEnv_insert henv x (.ctor c0 fvs)) hJ hne
                  refine ⟨k', ?_⟩
                  rw [Fir.eval_bind_ctor]
                  simp only [Fir.evalRhs, has', hlen, ↓reduceIte, Result.bind_ok]
                  exact hk'
              · simp only [Fir.evalRhs, has, hlen, ↓reduceIte] at hne ⊢; exact ⟨0, .stuck⟩
          | arg a =>
            simp only [returnsProduct] at hret; unfold spliceUnbox; simp only [shiftRhs]
            rw [Fir.eval_bind_arg, Result.bind_assoc] at hne ⊢
            cases hr : Fir.evalRhs P ρ (.arg a) with
            | stuck => exact ⟨0, .stuck⟩
            | timeout => rw [hr] at hne; exact absurd rfl hne
            | trap =>
              rw [hr] at hne
              have hevR := spliceEnv_evalRhs hct hkn henv (.arg a) hvb.2.1 hndRhs (by simp [hr])
              simp only [shiftRhs] at hevR
              refine ⟨0, ?_⟩; rw [Fir.eval_bind_arg, hevR, hr]; exact .trap
            | resource e =>
              rw [hr] at hne
              have hevR := spliceEnv_evalRhs hct hkn henv (.arg a) hvb.2.1 hndRhs (by simp [hr])
              simp only [shiftRhs] at hevR
              refine ⟨0, ?_⟩; rw [Fir.eval_bind_arg, hevR, hr]; exact .resource e
            | ok v =>
              rw [hr] at hne; simp only [Result.bind_ok] at hne ⊢
              obtain ⟨k', hk'⟩ := ihm _ hm' (ρ.insert x v) (ρ'.insert (vOff + x) v) J J'
                (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _) hvb.2.2 hjb
                hret hself' hdropFilt (spliceEnv_insert henv x v) hJ hne
              have hevR := spliceEnv_evalRhs hct hkn henv (.arg a) hvb.2.1 hndRhs (by simp [hr])
              simp only [shiftRhs] at hevR
              refine ⟨k', ?_⟩
              rw [Fir.eval_bind_arg, hevR, hr, Result.bind_ok]
              exact hk'
          | proj y ck i =>
            simp only [returnsProduct] at hret; unfold spliceUnbox; simp only [shiftRhs]
            rw [Fir.eval_bind_proj, Result.bind_assoc] at hne ⊢
            cases hr : Fir.evalRhs P ρ (.proj y ck i) with
            | stuck => exact ⟨0, .stuck⟩
            | timeout => rw [hr] at hne; exact absurd rfl hne
            | trap =>
              rw [hr] at hne
              have hevR := spliceEnv_evalRhs hct hkn henv (.proj y ck i) hvb.2.1 hndRhs (by simp [hr])
              simp only [shiftRhs] at hevR
              refine ⟨0, ?_⟩; rw [Fir.eval_bind_proj, hevR, hr]; exact .trap
            | resource e =>
              rw [hr] at hne
              have hevR := spliceEnv_evalRhs hct hkn henv (.proj y ck i) hvb.2.1 hndRhs (by simp [hr])
              simp only [shiftRhs] at hevR
              refine ⟨0, ?_⟩; rw [Fir.eval_bind_proj, hevR, hr]; exact .resource e
            | ok v =>
              rw [hr] at hne; simp only [Result.bind_ok] at hne ⊢
              obtain ⟨k', hk'⟩ := ihm _ hm' (ρ.insert x v) (ρ'.insert (vOff + x) v) J J'
                (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _) hvb.2.2 hjb
                hret hself' hdropFilt (spliceEnv_insert henv x v) hJ hne
              have hevR := spliceEnv_evalRhs hct hkn henv (.proj y ck i) hvb.2.1 hndRhs (by simp [hr])
              simp only [shiftRhs] at hevR
              refine ⟨k', ?_⟩
              rw [Fir.eval_bind_proj, hevR, hr, Result.bind_ok]
              exact hk'
          | prim op as =>
            simp only [returnsProduct] at hret; unfold spliceUnbox; simp only [shiftRhs]
            rw [Fir.eval_bind_prim, Result.bind_assoc] at hne ⊢
            cases hr : Fir.evalRhs P ρ (.prim op as) with
            | stuck => exact ⟨0, .stuck⟩
            | timeout => rw [hr] at hne; exact absurd rfl hne
            | trap =>
              rw [hr] at hne
              have hevR := spliceEnv_evalRhs hct hkn henv (.prim op as) hvb.2.1 hndRhs (by simp [hr])
              simp only [shiftRhs] at hevR
              refine ⟨0, ?_⟩; rw [Fir.eval_bind_prim, hevR, hr]; exact .trap
            | resource e =>
              rw [hr] at hne
              have hevR := spliceEnv_evalRhs hct hkn henv (.prim op as) hvb.2.1 hndRhs (by simp [hr])
              simp only [shiftRhs] at hevR
              refine ⟨0, ?_⟩; rw [Fir.eval_bind_prim, hevR, hr]; exact .resource e
            | ok v =>
              rw [hr] at hne; simp only [Result.bind_ok] at hne ⊢
              obtain ⟨k', hk'⟩ := ihm _ hm' (ρ.insert x v) (ρ'.insert (vOff + x) v) J J'
                (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _) hvb.2.2 hjb
                hret hself' hdropFilt (spliceEnv_insert henv x v) hJ hne
              have hevR := spliceEnv_evalRhs hct hkn henv (.prim op as) hvb.2.1 hndRhs (by simp [hr])
              simp only [shiftRhs] at hevR
              refine ⟨k', ?_⟩
              rw [Fir.eval_bind_prim, hevR, hr, Result.bind_ok]
              exact hk'
        | jp j ps rec b c' =>
          simp only [varBoundCode, Nat.max_le] at hvb
          simp only [joinBoundCode, Nat.max_le] at hjb
          simp only [returnsProduct, Bool.and_eq_true] at hret
          unfold spliceUnbox
          rw [Fir.eval_jp] at hne ⊢
          let eOrig : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
          let eNew : JEntry :=
            { id := jOff + j, charged := false, env := ρ', params := ps.map (vOff + ·),
              body := spliceUnbox g ci vOff jOff jLoop jCont (eraseUsingList ps cm) b, isRec := rec }
          have hm' : c'.size + jweight (eOrig :: J) < m := by
            simp only [Code.size, jweight, JEntry.weight, eOrig, Bool.false_eq_true, ↓reduceIte] at hm ⊢; omega
          have hselfB : jLoop = none → hasSelfTcall g b = false := fun h => by
            have := hself h; simp only [hasSelfTcall, Bool.or_eq_false_iff] at this; exact this.1
          have hselfK : jLoop = none → hasSelfTcall g c' = false := fun h => by
            have := hself h; simp only [hasSelfTcall, Bool.or_eq_false_iff] at this; exact this.2
          have hdropB : ∀ z ∈ dropped, ps.contains z = true ∨ usedOnlyInRet z b = true := fun z hz => by
            have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true, Bool.or_eq_true] at this
            exact this.1
          have hdropK : ∀ z ∈ dropped, usedOnlyInRet z c' = true := fun z hz => by
            have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true] at this; exact this.2
          have hJ' := SpliceJRel.cons (e := eOrig) (e' := eNew) rfl rfl rfl rfl rfl
            hvb.2.1 hjb.2.1 hret.1 hselfB hdropB henv hJ
          obtain ⟨k', hk'⟩ := ihm _ hm' ρ ρ' (eOrig :: J) (eNew :: J') cm dropped c'
            (Nat.le_refl _) hvb.2.2 hjb.2.2 hret.2 hselfK hdropK henv hJ' hne
          exact ⟨k', by rw [Fir.eval_jp]; exact hk'⟩
        | jmp j as =>
          simp only [varBoundCode] at hvb
          unfold spliceUnbox
          rw [Fir.eval_jmp] at hne ⊢
          have hnd : ∀ z ∈ dropped, argsUseVar z as = false := fun z hz => by
            have := hdrop z hz; simp only [usedOnlyInRet, Bool.not_eq_true'] at this; exact this
          have hlu := spliceJRel_lookup_shift hBase (j := j) hJ
          cases hL : lookupJ j J with
          | none => rw [hL] at hne; exact ⟨0, .stuck⟩
          | some pair =>
            obtain ⟨e, rest⟩ := pair
            rw [hL] at hlu hne
            obtain ⟨e', rest', cmE, droppedE, hL', hch, hps, hrec, hbody, hvbE, hjbE, hretE, hselfE, hdropE, henvE, hJafter⟩ := hlu
            simp only [Result.ofOption, Result.bind_ok] at hne ⊢
            cases has : evalArgs ρ as with
            | none => rw [has] at hne; exact ⟨0, .stuck⟩
            | some ws =>
              rw [has] at hne; simp only [Result.bind_ok] at hne ⊢
              have has' := spliceEnv_evalArgs henv as hvb hnd has
              unfold Fir.jumpTo at hne ⊢
              by_cases hlen : ws.length = e.params.length
              · simp only [hlen, ↓reduceIte] at hne ⊢
                have henvCall := spliceEnv_bindAll e.params ws cmE droppedE e.env e'.env hlen henvE
                have hdropCall : ∀ z ∈ droppedE.filter (fun z => !e.params.contains z), usedOnlyInRet z e.body = true := by
                  intro z hz
                  have hf := List.mem_filter.mp hz
                  simp only [Bool.not_eq_true'] at hf
                  rcases hdropE z hf.1 with hmem | hu
                  · rw [hmem] at hf; cases hf.2
                  · exact hu
                by_cases hc : e.charged = true
                · simp only [hc, ↓reduceIte] at hne ⊢
                  cases k with
                  | zero => exact absurd rfl hne
                  | succ k1 =>
                    simp only [later_succ] at hne ⊢
                    have hCF1 : CallFwd P P' k1 := fun j hj => hCallFwd j (Nat.le_trans hj (Nat.le_succ _))
                    obtain ⟨k'1, hk'1⟩ := ih k1 (Nat.lt_succ_self k1) hCF1 _ _ _ _ _ _ e.body
                      hvbE hjbE hretE hselfE hdropCall henvCall hJafter hne
                    refine ⟨k'1 + 1, ?_⟩
                    rw [Fir.eval_jmp, hL', has']
                    simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, hps, List.length_map,
                      hlen, ↓reduceIte, hch, hc, later_succ, hbody]
                    exact hk'1
                · have hcf : e.charged = false := Bool.eq_false_iff.mpr hc
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hne ⊢
                  have hw := jump_measure hL hcf
                  have hlt : e.body.size + jweight (e.after rest) < m := by
                    simp only [Code.size] at hm hw; omega
                  obtain ⟨k', hk'⟩ := ihm _ hlt _ _ _ _ _ _ e.body (Nat.le_refl _)
                    hvbE hjbE hretE hselfE hdropCall henvCall hJafter hne
                  refine ⟨k', ?_⟩
                  rw [Fir.eval_jmp, hL', has']
                  simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, hps, List.length_map,
                    hlen, ↓reduceIte, hch, hcf, Bool.false_eq_true, ↓reduceIte, hbody]
                  exact hk'
              · simp only [hlen, ↓reduceIte] at hne ⊢; exact ⟨0, .stuck⟩
        | case x alts d =>
          simp only [varBoundCode, Nat.max_le] at hvb
          simp only [joinBoundCode, Nat.max_le] at hjb
          simp only [returnsProduct, Bool.and_eq_true] at hret
          unfold spliceUnbox
          rw [Fir.eval_case] at hne ⊢
          cases hx : ρ.get? x with
          | none => rw [hx] at hne; exact ⟨0, .stuck⟩
          | some v =>
            rw [hx] at hne; simp only [Result.ofOption, Result.bind_ok] at hne ⊢
            have hnot : x ∉ dropped := fun h => by
              have := hdrop x h; simp only [usedOnlyInRet, Bool.and_eq_true, bne_iff_ne] at this
              exact this.1.1 rfl
            have hx' := henv.agree x (by omega) hnot v hx
            cases hctor : v.asCtor P.known with
            | none => rw [hctor] at hne; exact ⟨0, .stuck⟩
            | some kf =>
              rw [hctor] at hne
              have hselfA : jLoop = none → hasSelfTcallAlts g alts = false := fun h => by
                have := hself h; simp only [hasSelfTcall, Bool.or_eq_false_iff] at this; exact this.1
              have hselfD : jLoop = none → hasSelfTcallOpt g d = false := fun h => by
                have := hself h; simp only [hasSelfTcall, Bool.or_eq_false_iff] at this; exact this.2
              have hdropA : ∀ z ∈ dropped, usedOnlyInRetAlts z alts = true := fun z hz => by
                have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true] at this; exact this.1.2
              have hdropD : ∀ z ∈ dropped, usedOnlyInRetOpt z d = true := fun z hz => by
                have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true] at this; exact this.2
              have halts : ∀ (as : List Alt),
                  Code.altsSize as + Code.optSize d + jweight J + 2 ≤ m →
                  varBoundAlts as ≤ vars → joinBoundAlts as ≤ joins →
                  returnsProductAlts g fd.params.length ci cm as = true →
                  (jLoop = none → hasSelfTcallAlts g as = false) →
                  (∀ z ∈ dropped, usedOnlyInRetAlts z as = true) →
                  ((Fir.evalAlts P k ρ J kf.1 as d).bind contRun) ≠ .timeout →
                  ∃ k', Result.Refines Eq ((Fir.evalAlts P k ρ J kf.1 as d).bind contRun)
                    (Fir.evalAlts P' k' ρ' J' kf.1 (spliceUnboxAlts g ci vOff jOff jLoop jCont cm as)
                      (spliceUnboxOpt g ci vOff jOff jLoop jCont cm d)) := by
                intro as
                induction as with
                | nil =>
                  intro ha _ _ _ _ _ hneA
                  rw [Fir.evalAlts_nil] at hneA ⊢
                  cases d with
                  | none => exact ⟨0, .stuck⟩
                  | some cd =>
                    unfold spliceUnboxAlts spliceUnboxOpt
                    obtain ⟨k', hk'⟩ := ihm (cd.size + jweight J)
                      (by simp only [Code.altsSize, Code.optSize] at ha; omega)
                      ρ ρ' J J' cm dropped cd (Nat.le_refl _) hvb.2.2 hjb.2 hret.2 hselfD hdropD henv hJ hneA
                    exact ⟨k', by rw [Fir.evalAlts_nil]; exact hk'⟩
                | cons alt rest iha =>
                  intro ha hvA hjA hrA hsA hdA hneA
                  cases alt with
                  | mk key b =>
                    simp only [varBoundAlts, Nat.max_le] at hvA
                    simp only [joinBoundAlts, Nat.max_le] at hjA
                    simp only [returnsProductAlts, Bool.and_eq_true] at hrA
                    unfold spliceUnboxAlts
                    rw [Fir.evalAlts_cons] at hneA ⊢
                    by_cases heq : key = kf.1
                    · simp only [heq, ↓reduceIte] at hneA ⊢
                      obtain ⟨k', hk'⟩ := ihm (b.size + jweight J)
                        (by simp only [Code.altsSize] at ha; omega)
                        ρ ρ' J J' cm dropped b (Nat.le_refl _) hvA.1 hjA.1 hrA.1
                        (fun h => by have := hsA h; simp only [hasSelfTcallAlts, Bool.or_eq_false_iff] at this; exact this.1)
                        (fun z hz => by have := hdA z hz; simp only [usedOnlyInRetAlts, Bool.and_eq_true] at this; exact this.1)
                        henv hJ hneA
                      exact ⟨k', by rw [Fir.evalAlts_cons]; simp only [↓reduceIte]; exact hk'⟩
                    · simp only [heq, ↓reduceIte] at hneA ⊢
                      obtain ⟨k', hk'⟩ := iha (by simp only [Code.altsSize] at ha; have := Code.size_pos b; omega)
                        hvA.2 hjA.2 hrA.2
                        (fun h => by have := hsA h; simp only [hasSelfTcallAlts, Bool.or_eq_false_iff] at this; exact this.2)
                        (fun z hz => by have := hdA z hz; simp only [usedOnlyInRetAlts, Bool.and_eq_true] at this; exact this.2)
                        hneA
                      exact ⟨k', by rw [Fir.evalAlts_cons]; simp only [heq, ↓reduceIte]; exact hk'⟩
              obtain ⟨k', hk'⟩ := halts alts (by simp only [Code.size] at hm; omega)
                hvb.2.1 hjb.1 hret.1 hselfA hdropA hne
              refine ⟨k', ?_⟩
              rw [Fir.eval_case, hx']; simp only [Result.ofOption, Result.bind_ok, hkn, hctor]
              exact hk'
        | ret a =>
          cases a with
          | lit _ => simp [returnsProduct] at hret
          | erased => simp [returnsProduct] at hret
          | var z =>
            simp only [returnsProduct] at hret
            cases hlu : lookupCtorArgs z cm with
            | none => rw [hlu] at hret; cases hret
            | some es =>
              obtain ⟨fvs, hfvs, hρz, hev'⟩ := henv.cm_ok (z, es) (lookupCtorArgs_mem hlu)
              rw [Fir.eval_ret] at hne ⊢
              simp only [Arg.eval, hρz, Result.ofOption, Result.bind_ok] at hne ⊢
              obtain ⟨k', hk'⟩ := hContRun fvs hfvs hne
              refine ⟨k', ?_⟩
              unfold spliceUnbox
              rw [hlu, Fir.eval_jmp, spliceJRel_lookup_lt hjc hJ, hContLu, hev']
              simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, hContPs, hfvs, ↓reduceIte,
                hContCh, Bool.false_eq_true]
              exact hk'
        | tcall h bs =>
          simp only [varBoundCode] at hvb
          simp only [returnsProduct, Bool.and_eq_true, beq_iff_eq] at hret
          obtain ⟨rfl, hblen⟩ := hret
          cases hjl' : jLoop with
          | none => have hs := hself hjl'; simp [hasSelfTcall] at hs
          | some jl =>
            obtain ⟨eLoop, hLoopLu, hLoopCh, hLoopRec, hLoopPs, hLoopBody, hJBaseEq⟩ := hLoopSpec jl hjl'
            have hnd : ∀ z ∈ dropped, argsUseVar z bs = false := fun z hz => by
              have := hdrop z hz; simp only [usedOnlyInRet, Bool.not_eq_true'] at this; exact this
            rw [Fir.eval_tcall] at hne ⊢
            cases has : evalArgs ρ bs with
            | none => rw [has] at hne; exact ⟨0, .stuck⟩
            | some ws =>
              rw [has] at hne; simp only [Result.ofOption, Result.bind_ok] at hne ⊢
              have has' := spliceEnv_evalArgs henv bs hvb hnd has
              have hwlen : ws.length = fd.params.length := by
                have := Fir.evalArgs_length ρ has; omega
              rw [Fir.evalCall_of P k hPfun ws] at hne ⊢
              simp only [Fir.callFun, hwlen, ↓reduceIte] at hne ⊢
              cases k with
              | zero => exact absurd rfl hne
              | succ k1 =>
                simp only [later_succ] at hne ⊢
                have hCF1 : CallFwd P P' k1 := fun j hj => hCallFwd j (Nat.le_trans hj (Nat.le_succ _))
                have henvFresh : SpliceEnvRel vOff vars ci [] []
                    (bindAll .leaf (fd.params.map (·.1)) ws)
                    (bindAll eLoop.env eLoop.params ws) := by
                  have hmap : eLoop.params = (fd.params.map (·.1)).map (vOff + ·) := by
                    rw [hLoopPs, List.map_map]; rfl
                  rw [hmap]
                  exact bindAll_shift_fresh (fd.params.map (·.1)) ws eLoop.env (by simp [hwlen])
                have hJbase : eLoop.after (eCont :: JCont) = JBase := by
                  rw [JEntry.after, hLoopRec, hJBaseEq]
                  simp only [↓reduceIte, List.cons.injEq, and_true]
                  cases eLoop; simp only [JEntry.mk.injEq, true_and] at hLoopCh hLoopRec ⊢
                  exact ⟨hLoopCh.symm, hLoopRec.symm⟩
                obtain ⟨k'1, hk'1⟩ := ih k1 (Nat.lt_succ_self k1) hCF1 _ _ [] JBase [] [] fd.body
                  (Nat.le_trans (Nat.le_max_right _ _) hfdV) hfdJ hfdRet
                  (fun h => by rw [hjl'] at h; cases h) (fun _ h => by cases h)
                  henvFresh SpliceJRel.base hne
                refine ⟨k'1 + 1, ?_⟩
                unfold spliceUnbox
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [Fir.eval_jmp, spliceJRel_lookup_lt (hjl jl hjl') hJ, hLoopLu, has']
                simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, hLoopPs, List.length_map,
                  hwlen, ↓reduceIte, hLoopCh, later_succ, hJbase, hLoopBody]
                rw [← hLoopPs, ← hjl']
                exact hk'1
        | trap =>
          unfold spliceUnbox; rw [Fir.eval_trap]; exact ⟨0, by rw [Fir.eval_trap]; exact .trap⟩
    exact fun ρ ρ' J J' cm dropped c => hcode (c.size + jweight J) ρ ρ' J J' cm dropped c (Nat.le_refl _)

private theorem spliceUnbox_bwd {P P' : Program}
    (hct : P'.ctors = P.ctors) (hkn : P'.known = P.known)
    {g : FunId} {fd : Fun} {ci : CtorInfo} {vOff jOff vars joins : Nat}
    {jLoop : Option Nat} {jCont : Nat}
    {eCont : JEntry} {JCont JBase : List JEntry}
    (hPfun : P.fun? g = some fd)
    (hfdV : varBoundFun fd ≤ vars) (hfdJ : joinBoundCode fd.body ≤ joins)
    (hfdRet : returnsProduct g fd.params.length ci [] fd.body = true)
    (hfdSelf : jLoop = none → hasSelfTcall g fd.body = false)
    (hjc : jCont < jOff) (hjl : ∀ jl, jLoop = some jl → jl < jOff)
    (hBase : ∀ e ∈ JBase, e.id < jOff)
    (hContLu : lookupJ jCont JBase = some (eCont, JCont))
    (hContCh : eCont.charged = false)
    (hContPs : eCont.params.length = ci.arity)
    (hLoopSpec : ∀ jl, jLoop = some jl →
      ∃ eLoop, lookupJ jl JBase = some (eLoop, eCont :: JCont) ∧
        eLoop.charged = true ∧ eLoop.isRec = true ∧
        eLoop.params = fd.params.map (fun (p, _) => vOff + p) ∧
        eLoop.body = spliceUnbox g ci vOff jOff (some jl) jCont [] fd.body ∧
        JBase = eLoop :: eCont :: JCont)
    (contP : Val → Result Val)
    (kMax : Nat)
    (hContBwd : ∀ fvs k1, fvs.length = ci.arity → k1 ≤ kMax →
      BackRefines (contP (.ctor ci fvs))
        (Fir.eval P' k1 (bindAll eCont.env eCont.params fvs) (eCont.after JCont) eCont.body)) :
    ∀ k', k' ≤ kMax → CallBwd P P' k' →
      ∀ kP, 2 * k' + 1 ≤ kP →
      ∀ ρ ρ' J J' cm dropped c,
        varBoundCode c ≤ vars → joinBoundCode c ≤ joins →
        returnsProduct g fd.params.length ci cm c = true →
        (jLoop = none → hasSelfTcall g c = false) →
        (∀ z ∈ dropped, usedOnlyInRet z c = true) →
        SpliceEnvRel vOff vars ci cm dropped ρ ρ' →
        SpliceJRel g fd.params.length ci vOff jOff vars joins jLoop jCont JBase J J' →
        BackRefines ((Fir.eval P kP ρ J c).bind contP)
          (Fir.eval P' k' ρ' J' (spliceUnbox g ci vOff jOff jLoop jCont cm c)) := by
  intro k'
  induction k' using Nat.strongRecOn with
  | ind k' ih =>
    intro hkMax hCallBwd kP hkP
    have hcode : ∀ m ρ ρ' J J' cm dropped c,
        c.size + jweight J ≤ m →
        varBoundCode c ≤ vars → joinBoundCode c ≤ joins →
        returnsProduct g fd.params.length ci cm c = true →
        (jLoop = none → hasSelfTcall g c = false) →
        (∀ z ∈ dropped, usedOnlyInRet z c = true) →
        SpliceEnvRel vOff vars ci cm dropped ρ ρ' →
        SpliceJRel g fd.params.length ci vOff jOff vars joins jLoop jCont JBase J J' →
        BackRefines ((Fir.eval P kP ρ J c).bind contP)
          (Fir.eval P' k' ρ' J' (spliceUnbox g ci vOff jOff jLoop jCont cm c)) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro ρ ρ' J J' cm dropped c hm hvb hjb hret hself hdrop henv hJ
        cases c with
        | bind x rhs c' =>
          simp only [varBoundCode, Nat.max_le] at hvb
          simp only [joinBoundCode] at hjb
          have hm' : c'.size + jweight J < m := by simp only [Code.size] at hm; omega
          have hself' : jLoop = none → hasSelfTcall g c' = false := fun h => hself h
          have hndRhs : ∀ z ∈ dropped, rhsUsesVar z rhs = false := fun z hz => by
            have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true, Bool.not_eq_true'] at this
            exact this.1
          have hdropFilt : ∀ z ∈ dropped.filter (· != x), usedOnlyInRet z c' = true := fun z hz => by
            have hf := List.mem_filter.mp hz
            have hd := hdrop z hf.1
            simp only [usedOnlyInRet, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hd
            simp only [bne_iff_ne] at hf
            rcases hd.2 with hxz | hu
            · exact absurd hxz.symm hf.2
            · exact hu
          cases rhs with
          | call h bs =>
            simp only [returnsProduct, Bool.and_eq_true] at hret
            unfold spliceUnbox; simp only [shiftRhs]
            rw [Fir.eval_bindCall, Fir.eval_bindCall]
            cases has : evalArgs ρ bs with
            | none => exact BackRefines.of_stuck
            | some ws =>
              rw [spliceEnv_evalArgs henv bs hvb.2.1 hndRhs has]
              simp only [Result.ofOption, Result.bind_ok, Result.bind_assoc]
              exact BackRefines.bind (hCallBwd k' (Nat.le_refl _) kP hkP h ws) fun v _ _ =>
                ihm _ hm' (ρ.insert x v) (ρ'.insert (vOff + x) v) J J'
                  (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _) hvb.2.2 hjb
                  hret.2 hself' hdropFilt (spliceEnv_insert henv x v) hJ
          | ctor c0 es =>
            rw [Fir.eval_bind_ctor, Result.bind_assoc]
            cases has : evalArgs ρ es with
            | none => simp only [Fir.evalRhs, has]; exact BackRefines.of_stuck
            | some fvs =>
              by_cases hlen : fvs.length = c0.arity
              · have hevP : Fir.evalRhs P ρ (.ctor c0 es) = .ok (.ctor c0 fvs) := by
                  simp [Fir.evalRhs, has, hlen]
                rw [hevP, Result.bind_ok]
                have has' := spliceEnv_evalArgs henv es hvb.2.1 hndRhs has
                unfold returnsProduct at hret; dsimp only at hret
                unfold spliceUnbox; dsimp only
                by_cases hmatch : (c0 == ci && es.length == ci.arity && !argsUseVar x es) = true
                · simp only [hmatch, ↓reduceIte] at hret ⊢
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmatch
                  obtain ⟨⟨hc0, _⟩, hnoSelf⟩ := hmatch
                  subst hc0
                  by_cases hu : usedOnlyInRet x c' = true
                  · simp only [hu, ↓reduceIte]
                    have hdrop' : ∀ z ∈ x :: dropped, usedOnlyInRet z c' = true := by
                      intro z hz
                      rcases List.mem_cons.mp hz with rfl | hmem
                      · exact hu
                      · have hd := hdrop z hmem
                        simp only [usedOnlyInRet, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hd
                        rcases hd.2 with rfl | hu'
                        · exact hu
                        · exact hu'
                    exact ihm _ hm' (ρ.insert x (.ctor c0 fvs)) ρ' J J'
                      ((x, es) :: eraseUsing x cm) (x :: dropped) c' (Nat.le_refl _) hvb.2.2 hjb
                      hret hself' hdrop' (spliceEnv_dropCtor henv x es fvs hlen has') hJ
                  · have huf : usedOnlyInRet x c' = false := Bool.eq_false_iff.mpr hu
                    simp only [huf, Bool.false_eq_true, ↓reduceIte]
                    rw [Fir.eval_bind_ctor]
                    simp only [Fir.evalRhs, has', hlen, ↓reduceIte, Result.bind_ok]
                    exact ihm _ hm' (ρ.insert x (.ctor c0 fvs)) (ρ'.insert (vOff + x) (.ctor c0 fvs))
                      J J' ((x, es) :: eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _)
                      hvb.2.2 hjb hret hself' hdropFilt
                      (spliceEnv_keepCtor henv x es fvs hlen has' hnoSelf) hJ
                · have hmf : (c0 == ci && es.length == ci.arity && !argsUseVar x es) = false :=
                    Bool.eq_false_iff.mpr hmatch
                  simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hret ⊢
                  rw [Fir.eval_bind_ctor]
                  simp only [Fir.evalRhs, has', hlen, ↓reduceIte, Result.bind_ok]
                  exact ihm _ hm' (ρ.insert x (.ctor c0 fvs)) (ρ'.insert (vOff + x) (.ctor c0 fvs))
                    J J' (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _)
                    hvb.2.2 hjb hret hself' hdropFilt (spliceEnv_insert henv x (.ctor c0 fvs)) hJ
              · simp only [Fir.evalRhs, has, hlen, ↓reduceIte]; exact BackRefines.of_stuck
          | arg a =>
            simp only [returnsProduct] at hret; unfold spliceUnbox; simp only [shiftRhs]
            rw [Fir.eval_bind_arg, Fir.eval_bind_arg, Result.bind_assoc]
            by_cases hst : Fir.evalRhs P ρ (.arg a) = .stuck
            · rw [hst]; exact BackRefines.of_stuck
            · have hevR := spliceEnv_evalRhs hct hkn henv (.arg a) hvb.2.1 hndRhs hst
              simp only [shiftRhs] at hevR; rw [hevR]
              exact BackRefines.bind (BackRefines.refl _) fun v _ _ =>
                ihm _ hm' (ρ.insert x v) (ρ'.insert (vOff + x) v) J J'
                  (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _) hvb.2.2 hjb
                  hret hself' hdropFilt (spliceEnv_insert henv x v) hJ
          | proj y ck i =>
            simp only [returnsProduct] at hret; unfold spliceUnbox; simp only [shiftRhs]
            rw [Fir.eval_bind_proj, Fir.eval_bind_proj, Result.bind_assoc]
            by_cases hst : Fir.evalRhs P ρ (.proj y ck i) = .stuck
            · rw [hst]; exact BackRefines.of_stuck
            · have hevR := spliceEnv_evalRhs hct hkn henv (.proj y ck i) hvb.2.1 hndRhs hst
              simp only [shiftRhs] at hevR; rw [hevR]
              exact BackRefines.bind (BackRefines.refl _) fun v _ _ =>
                ihm _ hm' (ρ.insert x v) (ρ'.insert (vOff + x) v) J J'
                  (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _) hvb.2.2 hjb
                  hret hself' hdropFilt (spliceEnv_insert henv x v) hJ
          | prim op as =>
            simp only [returnsProduct] at hret; unfold spliceUnbox; simp only [shiftRhs]
            rw [Fir.eval_bind_prim, Fir.eval_bind_prim, Result.bind_assoc]
            by_cases hst : Fir.evalRhs P ρ (.prim op as) = .stuck
            · rw [hst]; exact BackRefines.of_stuck
            · have hevR := spliceEnv_evalRhs hct hkn henv (.prim op as) hvb.2.1 hndRhs hst
              simp only [shiftRhs] at hevR; rw [hevR]
              exact BackRefines.bind (BackRefines.refl _) fun v _ _ =>
                ihm _ hm' (ρ.insert x v) (ρ'.insert (vOff + x) v) J J'
                  (eraseUsing x cm) (dropped.filter (· != x)) c' (Nat.le_refl _) hvb.2.2 hjb
                  hret hself' hdropFilt (spliceEnv_insert henv x v) hJ
        | jp j ps rec b c' =>
          simp only [varBoundCode, Nat.max_le] at hvb
          simp only [joinBoundCode, Nat.max_le] at hjb
          simp only [returnsProduct, Bool.and_eq_true] at hret
          unfold spliceUnbox
          rw [Fir.eval_jp, Fir.eval_jp]
          let eOrig : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
          let eNew : JEntry :=
            { id := jOff + j, charged := false, env := ρ', params := ps.map (vOff + ·),
              body := spliceUnbox g ci vOff jOff jLoop jCont (eraseUsingList ps cm) b, isRec := rec }
          have hm' : c'.size + jweight (eOrig :: J) < m := by
            simp only [Code.size, jweight, JEntry.weight, eOrig, Bool.false_eq_true, ↓reduceIte] at hm ⊢; omega
          have hselfB : jLoop = none → hasSelfTcall g b = false := fun h => by
            have := hself h; simp only [hasSelfTcall, Bool.or_eq_false_iff] at this; exact this.1
          have hselfK : jLoop = none → hasSelfTcall g c' = false := fun h => by
            have := hself h; simp only [hasSelfTcall, Bool.or_eq_false_iff] at this; exact this.2
          have hdropB : ∀ z ∈ dropped, ps.contains z = true ∨ usedOnlyInRet z b = true := fun z hz => by
            have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true, Bool.or_eq_true] at this
            exact this.1
          have hdropK : ∀ z ∈ dropped, usedOnlyInRet z c' = true := fun z hz => by
            have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true] at this; exact this.2
          have hJ' := SpliceJRel.cons (e := eOrig) (e' := eNew) rfl rfl rfl rfl rfl
            hvb.2.1 hjb.2.1 hret.1 hselfB hdropB henv hJ
          exact ihm _ hm' ρ ρ' (eOrig :: J) (eNew :: J') cm dropped c'
            (Nat.le_refl _) hvb.2.2 hjb.2.2 hret.2 hselfK hdropK henv hJ'
        | jmp j as =>
          simp only [varBoundCode] at hvb
          unfold spliceUnbox
          rw [Fir.eval_jmp, Fir.eval_jmp]
          have hnd : ∀ z ∈ dropped, argsUseVar z as = false := fun z hz => by
            have := hdrop z hz; simp only [usedOnlyInRet, Bool.not_eq_true'] at this; exact this
          have hlu := spliceJRel_lookup_shift hBase (j := j) hJ
          cases hL : lookupJ j J with
          | none => exact BackRefines.of_stuck
          | some pair =>
            obtain ⟨e, rest⟩ := pair
            rw [hL] at hlu
            obtain ⟨e', rest', cmE, droppedE, hL', hch, hps, hrec, hbody, hvbE, hjbE, hretE, hselfE, hdropE, henvE, hJafter⟩ := hlu
            rw [hL']
            simp only [Result.ofOption, Result.bind_ok]
            cases has : evalArgs ρ as with
            | none => exact BackRefines.of_stuck
            | some ws =>
              rw [spliceEnv_evalArgs henv as hvb hnd has]
              simp only [Result.bind_ok]
              unfold Fir.jumpTo
              rw [hps, List.length_map, hch]
              by_cases hlen : ws.length = e.params.length
              · simp only [hlen, ↓reduceIte]
                have henvCall := spliceEnv_bindAll e.params ws cmE droppedE e.env e'.env hlen henvE
                have hdropCall : ∀ z ∈ droppedE.filter (fun z => !e.params.contains z), usedOnlyInRet z e.body = true := by
                  intro z hz
                  have hf := List.mem_filter.mp hz; simp only [Bool.not_eq_true'] at hf
                  rcases hdropE z hf.1 with hmem | hu
                  · rw [hmem] at hf; cases hf.2
                  · exact hu
                rw [hbody]
                by_cases hc : e.charged = true
                · simp only [hc, ↓reduceIte]
                  cases k' with
                  | zero => exact BackRefines.of_timeout
                  | succ k'1 =>
                    cases kP with
                    | zero => omega
                    | succ kP1 =>
                      simp only [later_succ]
                      have hCB1 : CallBwd P P' k'1 := fun j hj => hCallBwd j (Nat.le_trans hj (Nat.le_succ _))
                      exact ih k'1 (Nat.lt_succ_self k'1) (by omega) hCB1 kP1 (by omega) _ _ _ _ _ _ e.body
                        hvbE hjbE hretE hselfE hdropCall henvCall hJafter
                · have hcf : e.charged = false := Bool.eq_false_iff.mpr hc
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                  have hw := jump_measure hL hcf
                  have hlt : e.body.size + jweight (e.after rest) < m := by
                    simp only [Code.size] at hm hw; omega
                  exact ihm _ hlt _ _ _ _ _ _ e.body (Nat.le_refl _)
                    hvbE hjbE hretE hselfE hdropCall henvCall hJafter
              · simp only [hlen, ↓reduceIte]; exact BackRefines.of_stuck
        | case x alts d =>
          simp only [varBoundCode, Nat.max_le] at hvb
          simp only [joinBoundCode, Nat.max_le] at hjb
          simp only [returnsProduct, Bool.and_eq_true] at hret
          unfold spliceUnbox
          rw [Fir.eval_case, Fir.eval_case]
          cases hx : ρ.get? x with
          | none => exact BackRefines.of_stuck
          | some v =>
            have hnot : x ∉ dropped := fun h => by
              have := hdrop x h; simp only [usedOnlyInRet, Bool.and_eq_true, bne_iff_ne] at this
              exact this.1.1 rfl
            rw [henv.agree x (by omega) hnot v hx]
            simp only [Result.ofOption, Result.bind_ok, hkn]
            cases hctor : v.asCtor P.known with
            | none => exact BackRefines.of_stuck
            | some kf =>
              have hselfA : jLoop = none → hasSelfTcallAlts g alts = false := fun h => by
                have := hself h; simp only [hasSelfTcall, Bool.or_eq_false_iff] at this; exact this.1
              have hselfD : jLoop = none → hasSelfTcallOpt g d = false := fun h => by
                have := hself h; simp only [hasSelfTcall, Bool.or_eq_false_iff] at this; exact this.2
              have hdropA : ∀ z ∈ dropped, usedOnlyInRetAlts z alts = true := fun z hz => by
                have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true] at this; exact this.1.2
              have hdropD : ∀ z ∈ dropped, usedOnlyInRetOpt z d = true := fun z hz => by
                have := hdrop z hz; simp only [usedOnlyInRet, Bool.and_eq_true] at this; exact this.2
              have halts : ∀ (as : List Alt),
                  Code.altsSize as + Code.optSize d + jweight J + 2 ≤ m →
                  varBoundAlts as ≤ vars → joinBoundAlts as ≤ joins →
                  returnsProductAlts g fd.params.length ci cm as = true →
                  (jLoop = none → hasSelfTcallAlts g as = false) →
                  (∀ z ∈ dropped, usedOnlyInRetAlts z as = true) →
                  BackRefines ((Fir.evalAlts P kP ρ J kf.1 as d).bind contP)
                    (Fir.evalAlts P' k' ρ' J' kf.1 (spliceUnboxAlts g ci vOff jOff jLoop jCont cm as)
                      (spliceUnboxOpt g ci vOff jOff jLoop jCont cm d)) := by
                intro as
                induction as with
                | nil =>
                  intro ha _ _ _ _ _
                  unfold spliceUnboxAlts
                  rw [Fir.evalAlts_nil, Fir.evalAlts_nil]
                  cases d with
                  | none => exact BackRefines.of_stuck
                  | some cd =>
                    unfold spliceUnboxOpt
                    exact ihm (cd.size + jweight J)
                      (by simp only [Code.altsSize, Code.optSize] at ha; omega)
                      ρ ρ' J J' cm dropped cd (Nat.le_refl _) hvb.2.2 hjb.2 hret.2 hselfD hdropD henv hJ
                | cons alt rest iha =>
                  intro ha hvA hjA hrA hsA hdA
                  cases alt with
                  | mk key b =>
                    simp only [varBoundAlts, Nat.max_le] at hvA
                    simp only [joinBoundAlts, Nat.max_le] at hjA
                    simp only [returnsProductAlts, Bool.and_eq_true] at hrA
                    unfold spliceUnboxAlts
                    rw [Fir.evalAlts_cons, Fir.evalAlts_cons]
                    split
                    · exact ihm (b.size + jweight J)
                        (by simp only [Code.altsSize] at ha; omega)
                        ρ ρ' J J' cm dropped b (Nat.le_refl _) hvA.1 hjA.1 hrA.1
                        (fun h => by have := hsA h; simp only [hasSelfTcallAlts, Bool.or_eq_false_iff] at this; exact this.1)
                        (fun z hz => by have := hdA z hz; simp only [usedOnlyInRetAlts, Bool.and_eq_true] at this; exact this.1)
                        henv hJ
                    · exact iha (by simp only [Code.altsSize] at ha; have := Code.size_pos b; omega)
                        hvA.2 hjA.2 hrA.2
                        (fun h => by have := hsA h; simp only [hasSelfTcallAlts, Bool.or_eq_false_iff] at this; exact this.2)
                        (fun z hz => by have := hdA z hz; simp only [usedOnlyInRetAlts, Bool.and_eq_true] at this; exact this.2)
              exact halts alts (by simp only [Code.size] at hm; omega) hvb.2.1 hjb.1 hret.1 hselfA hdropA
        | ret a =>
          cases a with
          | lit _ => simp [returnsProduct] at hret
          | erased => simp [returnsProduct] at hret
          | var z =>
            simp only [returnsProduct] at hret
            cases hlu : lookupCtorArgs z cm with
            | none => rw [hlu] at hret; cases hret
            | some es =>
              obtain ⟨fvs, hfvs, hρz, hev'⟩ := henv.cm_ok (z, es) (lookupCtorArgs_mem hlu)
              rw [Fir.eval_ret]
              simp only [Arg.eval, hρz, Result.ofOption, Result.bind_ok]
              unfold spliceUnbox
              rw [hlu, Fir.eval_jmp, spliceJRel_lookup_lt hjc hJ, hContLu, hev']
              simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, hContPs, hfvs, ↓reduceIte,
                hContCh, Bool.false_eq_true]
              exact hContBwd fvs k' hfvs hkMax
        | tcall h bs =>
          simp only [varBoundCode] at hvb
          simp only [returnsProduct, Bool.and_eq_true, beq_iff_eq] at hret
          obtain ⟨rfl, hblen⟩ := hret
          cases hjl' : jLoop with
          | none => have hs := hself hjl'; simp [hasSelfTcall] at hs
          | some jl =>
            obtain ⟨eLoop, hLoopLu, hLoopCh, hLoopRec, hLoopPs, hLoopBody, hJBaseEq⟩ := hLoopSpec jl hjl'
            have hnd : ∀ z ∈ dropped, argsUseVar z bs = false := fun z hz => by
              have := hdrop z hz; simp only [usedOnlyInRet, Bool.not_eq_true'] at this; exact this
            rw [Fir.eval_tcall]
            cases has : evalArgs ρ bs with
            | none => exact BackRefines.of_stuck
            | some ws =>
              have has' := spliceEnv_evalArgs henv bs hvb hnd has
              have hwlen : ws.length = fd.params.length := by
                have := Fir.evalArgs_length ρ has; omega
              simp only [Result.ofOption, Result.bind_ok]
              rw [Fir.evalCall_of P kP hPfun ws]
              simp only [Fir.callFun, hwlen, ↓reduceIte]
              unfold spliceUnbox
              simp only [beq_self_eq_true, ↓reduceIte]
              rw [Fir.eval_jmp, spliceJRel_lookup_lt (hjl jl hjl') hJ, hLoopLu, has']
              simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, hLoopPs, List.length_map,
                hwlen, ↓reduceIte, hLoopCh, hLoopBody]
              cases k' with
              | zero => exact BackRefines.of_timeout
              | succ k'1 =>
                cases kP with
                | zero => omega
                | succ kP1 =>
                  simp only [later_succ]
                  have hCB1 : CallBwd P P' k'1 := fun j hj => hCallBwd j (Nat.le_trans hj (Nat.le_succ _))
                  have henvFresh : SpliceEnvRel vOff vars ci [] []
                      (bindAll .leaf (fd.params.map (·.1)) ws)
                      (bindAll eLoop.env eLoop.params ws) := by
                    have hmap : eLoop.params = (fd.params.map (·.1)).map (vOff + ·) := by
                      rw [hLoopPs, List.map_map]; rfl
                    rw [hmap]
                    exact bindAll_shift_fresh (fd.params.map (·.1)) ws eLoop.env (by simp [hwlen])
                  have hJbase : eLoop.after (eCont :: JCont) = JBase := by
                    rw [JEntry.after, hLoopRec, hJBaseEq]
                    simp only [↓reduceIte, List.cons.injEq, and_true]
                    cases eLoop; simp only [JEntry.mk.injEq, true_and] at hLoopCh hLoopRec ⊢
                    exact ⟨hLoopCh.symm, hLoopRec.symm⟩
                  rw [hJbase, ← hLoopPs, ← hjl']
                  exact ih k'1 (Nat.lt_succ_self k'1) (by omega) hCB1 kP1 (by omega) _ _ [] JBase [] [] fd.body
                    (Nat.le_trans (Nat.le_max_right _ _) hfdV) hfdJ hfdRet
                    (fun h => by rw [hjl'] at h; cases h) (fun _ h => by cases h)
                    henvFresh SpliceJRel.base
        | trap =>
          unfold spliceUnbox; rw [Fir.eval_trap, Fir.eval_trap]; exact BackRefines.refl .trap
    exact fun ρ ρ' J J' cm dropped c => hcode (c.size + jweight J) ρ ρ' J J' cm dropped c (Nat.le_refl _)

/-! ## 5. Whole-program caller expansion simulation (`eval_fwd_all` & `eval_bwd_all`) -/

/-- Join-stack relation for `expandCode`: every join entry in `J'` is the
`expandCode` image of the corresponding entry in `J` at some `stE` whose
bounds sit above the entry's code and join IDs. -/
inductive ExpandJRel (renv : RetEnv) (self : FunId) : List JEntry → List JEntry → Prop where
  | nil : ExpandJRel renv self [] []
  | cons {e e' : JEntry} {rest rest' : List JEntry} {stE : ExpSt}
      (hid : e'.id = e.id) (hch : e'.charged = e.charged)
      (henv : e'.env = e.env) (hps : e'.params = e.params) (hrec : e'.isRec = e.isRec)
      (hbody : e'.body = (expandCode renv self stE e.body).1)
      (hvb : varBoundCode e.body ≤ stE.vOff)
      (hjb : joinBoundCode e.body ≤ stE.jOff)
      (hidLt : e.id < stE.jOff)
      (hJlt : ∀ e0 ∈ rest', e0.id < stE.jOff)
      (htail : ExpandJRel renv self rest rest') :
      ExpandJRel renv self (e :: rest) (e' :: rest')

private theorem expandJRel_lookup {renv : RetEnv} {self : FunId} {j : JoinId}
    {J J' : List JEntry} (hJ : ExpandJRel renv self J J') :
    match lookupJ j J with
    | none => lookupJ j J' = none
    | some (e, rest) =>
      ∃ e' rest' stE,
        lookupJ j J' = some (e', rest') ∧
        e'.charged = e.charged ∧ e'.env = e.env ∧ e'.params = e.params ∧ e'.isRec = e.isRec ∧
        e'.body = (expandCode renv self stE e.body).1 ∧
        varBoundCode e.body ≤ stE.vOff ∧ joinBoundCode e.body ≤ stE.jOff ∧
        (∀ e0 ∈ e'.after rest', e0.id < stE.jOff) ∧
        ExpandJRel renv self (e.after rest) (e'.after rest') := by
  induction hJ with
  | nil => rfl
  | @cons e e' rest rest' stE hid hch henv hps hrec hbody hvb hjb hidLt hJlt htail ih =>
    unfold lookupJ
    rw [hid]
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte]
      refine ⟨e', rest', stE, rfl, hch, henv, hps, hrec, hbody, hvb, hjb, ?_, ?_⟩
      · intro e0 he0
        unfold JEntry.after at he0
        rw [hrec] at he0
        split at he0
        · rcases List.mem_cons.mp he0 with rfl | hmem
          · simp only [hid]; exact hidLt
          · exact hJlt e0 hmem
        · exact hJlt e0 he0
      · unfold JEntry.after; rw [hrec]
        split
        · exact ExpandJRel.cons hid rfl henv hps rfl hbody hvb hjb hidLt hJlt htail
        · exact htail
    · simp only [heq, ↓reduceIte]
      exact ih

private theorem expandAlts_bounds {P : Program} {renv : RetEnv}
    (hValid : ValidRetEnv P renv) (self : FunId) :
    ∀ (as : List Alt) (st : ExpSt),
      varBoundAlts as ≤ st.vOff → joinBoundAlts as ≤ st.jOff →
      let r := expandAlts renv self st as
      st.vOff ≤ r.2.vOff ∧ st.jOff ≤ r.2.jOff ∧
      varBoundAlts r.1 ≤ r.2.vOff ∧ joinBoundAlts r.1 ≤ r.2.jOff
  | [], st, _, _ => by unfold expandAlts; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩
  | .mk ck b :: rest, st, hvb, hjb => by
    simp only [varBoundAlts, joinBoundAlts, Nat.max_le] at hvb hjb
    unfold expandAlts; dsimp only
    have hB := expandCode_bounds hValid self (sizeOf b) b (Nat.le_refl _) st hvb.1 hjb.1
    generalize hexB : expandCode renv self st b = resB at hB ⊢
    obtain ⟨b', st1⟩ := resB; dsimp only at hB ⊢
    have hR := expandAlts_bounds hValid self rest st1
      (Nat.le_trans hvb.2 hB.1) (Nat.le_trans hjb.2 hB.2.1)
    generalize hexR : expandAlts renv self st1 rest = resR at hR ⊢
    obtain ⟨rest', st2⟩ := resR; dsimp only at hR ⊢
    exact ⟨Nat.le_trans hB.1 hR.1, Nat.le_trans hB.2.1 hR.2.1,
      by simp only [varBoundAlts, Nat.max_le]; exact ⟨Nat.le_trans hB.2.2.1 hR.1, hR.2.2.1⟩,
      by simp only [joinBoundAlts, Nat.max_le]; exact ⟨Nat.le_trans hB.2.2.2 hR.2.1, hR.2.2.2⟩⟩

private theorem eval_fwd_all {P : Program} {renv : RetEnv} (hValid : ValidRetEnv P renv) :
    let P' := unboxReturnWith renv P
    ∀ k, CallFwd P P' k := by
  intro P' k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hCodeFwd : ∀ (j : Nat), j < k →
        ∀ (self : FunId) (m : Nat) (st : ExpSt) (ρ : Env) (J J' : List JEntry) (c : Code),
          c.size + jweight J ≤ m →
          varBoundCode c ≤ st.vOff → joinBoundCode c ≤ st.jOff →
          (∀ e' ∈ J', e'.id < st.jOff) →
          ExpandJRel renv self J J' →
          Fir.eval P j ρ J c ≠ .timeout →
          ∃ k', Result.Refines Eq (Fir.eval P j ρ J c)
            (Fir.eval P' k' ρ J' (expandCode renv self st c).1) := by
      intro j hjk
      have hCFj : CallFwd P P' j := ih j hjk
      have hrec : ∀ (j0 : Nat), j0 ≤ j →
          ∀ (self : FunId) (m : Nat) (st : ExpSt) (ρ : Env) (J J' : List JEntry) (c : Code),
            c.size + jweight J ≤ m →
            varBoundCode c ≤ st.vOff → joinBoundCode c ≤ st.jOff →
            (∀ e' ∈ J', e'.id < st.jOff) →
            ExpandJRel renv self J J' →
            Fir.eval P j0 ρ J c ≠ .timeout →
            ∃ k', Result.Refines Eq (Fir.eval P j0 ρ J c)
              (Fir.eval P' k' ρ J' (expandCode renv self st c).1) := by
        intro j0
        induction j0 using Nat.strongRecOn with
        | ind j0 ihj =>
          intro hj0le self m
          have hCF0 : CallFwd P P' j0 := fun i hi => hCFj i (Nat.le_trans hi hj0le)
          induction m using Nat.strongRecOn with
          | ind m ihm =>
            intro st ρ J J' c hm hvb hjb hJlt hJ hne
            cases c with
            | bind x rhs c' =>
              simp only [varBoundCode, Nat.max_le] at hvb
              simp only [joinBoundCode] at hjb
              have hm' : c'.size + jweight J < m := by simp only [Code.size] at hm; omega
              have hKbd := expandCode_bounds hValid self (sizeOf c') c' (Nat.le_refl _) st hvb.2.2 hjb
              cases rhs with
              | call g as =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bindCall] at hne ⊢
                cases has : evalArgs ρ as with
                | none => rw [has] at hne; exact ⟨0, .stuck⟩
                | some ws =>
                  rw [has] at hne; simp only [Result.ofOption, Result.bind_ok] at hne ⊢
                  cases hpick : pickRetCallee renv self st1 x g as.length k' with
                  | none =>
                    dsimp only
                    cases hc : Fir.evalCall P j0 g ws with
                    | timeout => rw [hc] at hne; exact absurd rfl hne
                    | stuck => exact ⟨0, .stuck⟩
                    | trap =>
                      rw [hc] at hne
                      obtain ⟨k1, hk1⟩ := hCF0 j0 (Nat.le_refl _) g ws (by simp [hc])
                      rw [hc] at hk1
                      refine ⟨k1, ?_⟩
                      rw [Fir.eval_bindCall, has]; simp only [Result.ofOption, Result.bind_ok]
                      cases h1 : Fir.evalCall P' k1 g ws <;> rw [h1] at hk1 <;> cases hk1
                      · exact .resource _
                      · exact .trap
                    | resource e =>
                      rw [hc] at hne
                      obtain ⟨k1, hk1⟩ := hCF0 j0 (Nat.le_refl _) g ws (by simp [hc])
                      rw [hc] at hk1
                      refine ⟨k1, ?_⟩
                      rw [Fir.eval_bindCall, has]; simp only [Result.ofOption, Result.bind_ok]
                      cases h1 : Fir.evalCall P' k1 g ws <;> rw [h1] at hk1 <;> cases hk1
                      exact .resource _
                    | ok v =>
                      rw [hc] at hne; simp only [Result.bind_ok] at hne ⊢
                      obtain ⟨k1, hk1⟩ := hCF0 j0 (Nat.le_refl _) g ws (by simp [hc])
                      rw [hc] at hk1
                      obtain ⟨k2, hk2⟩ := ihm _ hm' st (ρ.insert x v) J J' c' (Nat.le_refl _)
                        hvb.2.2 hjb hJlt hJ hne
                      rw [hexK] at hk2; dsimp only at hk2
                      refine ⟨max k1 k2, ?_⟩
                      rw [Fir.eval_bindCall, has]; simp only [Result.ofOption, Result.bind_ok]
                      cases h1 : Fir.evalCall P' k1 g ws with
                      | resource e =>
                        have hmo := Fir.evalCall_mono P' g ws (Nat.le_max_left k1 k2) (by simp [h1])
                        dsimp only at hmo; rw [hmo, h1]
                        exact .resource e
                      | ok v' =>
                        rw [h1] at hk1
                        cases hk1 with
                        | ok hveq =>
                          subst hveq
                          have hmo := Fir.evalCall_mono P' g ws (Nat.le_max_left k1 k2) (by simp [h1])
                          dsimp only at hmo; rw [hmo, h1, Result.bind_ok]
                          cases h2 : Fir.eval P' k2 (ρ.insert x v) J' k' with
                          | timeout =>
                            rw [h2] at hk2
                            rcases hk2.of_timeout with ht | hst
                            · exact absurd ht hne
                            · rw [hst]; exact .stuck
                          | _ =>
                            have hmo2 := Fir.eval_mono P' (ρ.insert x v) J' k' (Nat.le_max_right k1 k2) (by simp [h2])
                            dsimp only at hmo2; rw [hmo2]
                            exact hk2
                      | timeout => rw [h1] at hk1; cases hk1
                      | trap => rw [h1] at hk1; cases hk1
                      | stuck => rw [h1] at hk1; cases hk1
                  | some p =>
                    obtain ⟨rc, cost⟩ := p; dsimp only
                    obtain ⟨hrc, hargLen⟩ := pickRetCallee_spec hpick
                    obtain ⟨hPfun, hrcV, hrcJ, _, _, hrcRet, hrcSelf⟩ := hValid g rc hrc
                    have hwsLen : ws.length = rc.fd.params.length := by
                      have := Fir.evalArgs_length ρ has; omega
                    rw [Fir.evalCall_of P j0 hPfun ws] at hne ⊢
                    simp only [Fir.callFun, hwsLen, ↓reduceIte] at hne ⊢
                    cases j0 with
                    | zero => exact absurd rfl hne
                    | succ j1 =>
                      simp only [later_succ] at hne ⊢
                      have hCF1 : CallFwd P P' j1 := fun i hi => hCF0 i (Nat.le_trans hi (Nat.le_succ _))
                      let uBase := st1.vOff
                      let jCont := st1.jOff
                      let a := rc.ctor.arity
                      let vOffBody := uBase + a
                      let kUnpacked := unpackRetCode x rc.ctor uBase .leaf false k'
                      let eCont : JEntry :=
                        { id := jCont, charged := false, env := ρ,
                          params := fieldVars uBase a, body := kUnpacked, isRec := false }
                      have hContRun : ∀ fvs, fvs.length = a →
                          Fir.eval P (j1 + 1) (ρ.insert x (.ctor rc.ctor fvs)) J c' ≠ .timeout →
                          ∃ k2, Result.Refines Eq (Fir.eval P (j1 + 1) (ρ.insert x (.ctor rc.ctor fvs)) J c')
                            (Fir.eval P' k2 (bindAll eCont.env eCont.params fvs) (eCont.after J') eCont.body) := by
                        intro fvs hfvs hneC
                        obtain ⟨k2, hk2⟩ := ihm _ hm' st (ρ.insert x (.ctor rc.ctor fvs)) J J' c'
                          (Nat.le_refl _) hvb.2.2 hjb hJlt hJ hneC
                        rw [hexK] at hk2; dsimp only at hk2
                        refine ⟨k2, ?_⟩
                        simp only [eCont, JEntry.after, Bool.false_eq_true, ↓reduceIte, kUnpacked]
                        have ⟨hf1, hf2⟩ := bindAll_fieldVars_get? (uBase := uBase) fvs ρ
                        have henvU : UnpackEnvRel x rc.ctor fvs uBase .leaf false
                            (ρ.insert x (.ctor rc.ctor fvs)) (bindAll ρ (fieldVars uBase a) fvs) := by
                          refine ⟨fun i hi => by rw [← hfvs]; exact hf1 i hi, rfl,
                            fun _ => nm_get?_insert_self _ _ _, ?_⟩
                          intro y hy hneX
                          rw [← hfvs, hf2 y hy, nm_get?_insert_ne (hneX rfl)]; rfl
                        rw [unpackRetCode_eq P' x rc.ctor fvs uBase hfvs (by omega) k2
                          (ρ.insert x (.ctor rc.ctor fvs)) (bindAll ρ (fieldVars uBase a) fvs)
                          J' J' .leaf false k' hKbd.2.2.1 henvU (UnpackJRel.same J')]
                        exact hk2
                      have hJlt1 : ∀ e0 ∈ J', e0.id < jCont := fun e0 he0 => Nat.lt_of_lt_of_le (hJlt e0 he0) hKbd.2.1
                      by_cases hsr : rc.selfRec = true
                      · simp only [hsr, ↓reduceIte]
                        let jLoop := jCont + 1
                        let jOffBody := jLoop + 1
                        let spliced := spliceUnbox g rc.ctor vOffBody jOffBody (some jLoop) jCont [] rc.fd.body
                        let eLoop : JEntry :=
                          { id := jLoop, charged := true, env := ρ,
                            params := rc.fd.params.map (fun (p, _) => vOffBody + p),
                            body := spliced, isRec := true }
                        let JBase := eLoop :: eCont :: J'
                        have hBaseLt : ∀ e0 ∈ JBase, e0.id < jOffBody := by
                          intro e0 he0
                          rcases List.mem_cons.mp he0 with rfl | h1
                          · exact Nat.lt_succ_self jLoop
                          · rcases List.mem_cons.mp h1 with rfl | h2
                            · exact Nat.lt_trans (Nat.lt_succ_self jCont) (Nat.lt_succ_self jLoop)
                            · exact Nat.lt_trans (hJlt1 e0 h2) (Nat.lt_trans (Nat.lt_succ_self jCont) (Nat.lt_succ_self jLoop))
                        have hContLu : lookupJ jCont JBase = some (eCont, J') := by
                          simp [JBase, lookupJ, eLoop, eCont, jLoop]
                        have hLoopSpec : ∀ jl, some jLoop = some jl →
                            ∃ eL, lookupJ jl JBase = some (eL, eCont :: J') ∧
                              eL.charged = true ∧ eL.isRec = true ∧
                              eL.params = rc.fd.params.map (fun (p, _) => vOffBody + p) ∧
                              eL.body = spliceUnbox g rc.ctor vOffBody jOffBody (some jl) jCont [] rc.fd.body ∧
                              JBase = eL :: eCont :: J' := by
                          intro jl hjl; injection hjl with hjl; subst hjl
                          exact ⟨eLoop, by simp [JBase, lookupJ, eLoop], rfl, rfl, rfl, rfl, rfl⟩
                        have henvFresh : SpliceEnvRel vOffBody rc.vars rc.ctor [] []
                            (bindAll .leaf (rc.fd.params.map (·.1)) ws)
                            (bindAll ρ (rc.fd.params.map (fun (p, _) => vOffBody + p)) ws) := by
                          have hmap : rc.fd.params.map (fun (p, _) => vOffBody + p) =
                              (rc.fd.params.map (·.1)).map (vOffBody + ·) := by
                            rw [List.map_map]; rfl
                          rw [hmap]
                          exact bindAll_shift_fresh (rc.fd.params.map (·.1)) ws ρ (by simp [hwsLen])
                        obtain ⟨k', hk'⟩ := spliceUnbox_fwd (P' := P')
                          (unboxReturnWith_ctors renv P) (unboxReturnWith_known renv P) hPfun hrcV hrcJ hrcRet
                          (fun h => by cases h) (Nat.lt_trans (Nat.lt_succ_self jCont) (Nat.lt_succ_self jLoop))
                          (fun jl h => by injection h with h; subst h; exact Nat.lt_succ_self jLoop)
                          hBaseLt hContLu rfl (by simp [eCont, fieldVars, a]) hLoopSpec
                          (fun v => Fir.eval P (j1 + 1) (ρ.insert x v) J c') hContRun j1 hCF1
                          _ _ [] JBase [] [] rc.fd.body (Nat.le_trans (Nat.le_max_right _ _) hrcV) hrcJ
                          hrcRet (fun h => by cases h) (fun _ h => by cases h)
                          henvFresh SpliceJRel.base hne
                        refine ⟨k', ?_⟩
                        rw [Fir.eval_jp, Fir.eval_jp, Fir.eval_jmp]
                        simp only [lookupJ, ↓reduceIte, Result.ofOption, Result.bind_ok, has,
                          Fir.jumpTo, List.length_map, hwsLen, Bool.false_eq_true, JEntry.after]
                        exact hk'
                      · have hsrf : rc.selfRec = false := Bool.eq_false_iff.mpr hsr
                        simp only [hsrf, Bool.false_eq_true, ↓reduceIte]
                        let jOffBody := jCont + 1
                        let JBase := eCont :: J'
                        have hBaseLt : ∀ e0 ∈ JBase, e0.id < jOffBody := by
                          intro e0 he0
                          rcases List.mem_cons.mp he0 with rfl | h1
                          · exact Nat.lt_succ_self jCont
                          · exact Nat.lt_trans (hJlt1 e0 h1) (Nat.lt_succ_self jCont)
                        have hContLu : lookupJ jCont JBase = some (eCont, J') := by
                          simp [JBase, lookupJ, eCont]
                        have henvFresh := bindAll_shift_fresh (vOff := vOffBody) (vars := rc.vars) (ci := rc.ctor)
                          (rc.fd.params.map (·.1)) ws ρ (by simp [hwsLen])
                        obtain ⟨k', hk'⟩ := spliceUnbox_fwd (P' := P') (jLoop := none)
                          (unboxReturnWith_ctors renv P) (unboxReturnWith_known renv P) hPfun hrcV hrcJ hrcRet
                          (fun _ => hrcSelf hsrf) (Nat.lt_succ_self jCont) (fun _ h => by cases h)
                          hBaseLt hContLu rfl (by simp [eCont, fieldVars, a]) (fun _ h => by cases h)
                          (fun v => Fir.eval P (j1 + 1) (ρ.insert x v) J c') hContRun j1 hCF1
                          _ _ [] JBase [] [] rc.fd.body (Nat.le_trans (Nat.le_max_right _ _) hrcV) hrcJ
                          hrcRet (fun _ => hrcSelf hsrf) (fun _ h => by cases h)
                          henvFresh SpliceJRel.base hne
                        refine ⟨k', ?_⟩
                        rw [Fir.eval_jp]
                        rw [eval_bindParams P' k' vOffBody (rc.fd.params.map (·.1)) as ws ρ ρ JBase _
                          (by simp [hargLen]) has (by simp only [varBoundRhs] at hvb; omega) (fun _ _ => rfl)]
                        exact hk'
              | arg a =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bind_arg] at hne ⊢
                cases hr : Fir.evalRhs P ρ (.arg a) with
                | timeout => rw [hr] at hne; exact absurd rfl hne
                | stuck => exact ⟨0, .stuck⟩
                | trap => exact ⟨0, by rw [Fir.eval_bind_arg, evalRhs_unboxReturnWith, hr]; exact .trap⟩
                | resource e => exact ⟨0, by rw [Fir.eval_bind_arg, evalRhs_unboxReturnWith, hr]; exact .resource e⟩
                | ok v =>
                  rw [hr] at hne; simp only [Result.bind_ok] at hne ⊢
                  obtain ⟨k2, hk2⟩ := ihm _ hm' st (ρ.insert x v) J J' c' (Nat.le_refl _) hvb.2.2 hjb hJlt hJ hne
                  rw [hexK] at hk2; dsimp only at hk2
                  exact ⟨k2, by rw [Fir.eval_bind_arg, evalRhs_unboxReturnWith, hr, Result.bind_ok]; exact hk2⟩
              | ctor ci0 as =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bind_ctor] at hne ⊢
                cases hr : Fir.evalRhs P ρ (.ctor ci0 as) with
                | timeout => rw [hr] at hne; exact absurd rfl hne
                | stuck => exact ⟨0, .stuck⟩
                | trap => exact ⟨0, by rw [Fir.eval_bind_ctor, evalRhs_unboxReturnWith, hr]; exact .trap⟩
                | resource e => exact ⟨0, by rw [Fir.eval_bind_ctor, evalRhs_unboxReturnWith, hr]; exact .resource e⟩
                | ok v =>
                  rw [hr] at hne; simp only [Result.bind_ok] at hne ⊢
                  obtain ⟨k2, hk2⟩ := ihm _ hm' st (ρ.insert x v) J J' c' (Nat.le_refl _) hvb.2.2 hjb hJlt hJ hne
                  rw [hexK] at hk2; dsimp only at hk2
                  exact ⟨k2, by rw [Fir.eval_bind_ctor, evalRhs_unboxReturnWith, hr, Result.bind_ok]; exact hk2⟩
              | proj y ck i =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bind_proj] at hne ⊢
                cases hr : Fir.evalRhs P ρ (.proj y ck i) with
                | timeout => rw [hr] at hne; exact absurd rfl hne
                | stuck => exact ⟨0, .stuck⟩
                | trap => exact ⟨0, by rw [Fir.eval_bind_proj, evalRhs_unboxReturnWith, hr]; exact .trap⟩
                | resource e => exact ⟨0, by rw [Fir.eval_bind_proj, evalRhs_unboxReturnWith, hr]; exact .resource e⟩
                | ok v =>
                  rw [hr] at hne; simp only [Result.bind_ok] at hne ⊢
                  obtain ⟨k2, hk2⟩ := ihm _ hm' st (ρ.insert x v) J J' c' (Nat.le_refl _) hvb.2.2 hjb hJlt hJ hne
                  rw [hexK] at hk2; dsimp only at hk2
                  exact ⟨k2, by rw [Fir.eval_bind_proj, evalRhs_unboxReturnWith, hr, Result.bind_ok]; exact hk2⟩
              | prim op as =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bind_prim] at hne ⊢
                cases hr : Fir.evalRhs P ρ (.prim op as) with
                | timeout => rw [hr] at hne; exact absurd rfl hne
                | stuck => exact ⟨0, .stuck⟩
                | trap => exact ⟨0, by rw [Fir.eval_bind_prim, evalRhs_unboxReturnWith, hr]; exact .trap⟩
                | resource e => exact ⟨0, by rw [Fir.eval_bind_prim, evalRhs_unboxReturnWith, hr]; exact .resource e⟩
                | ok v =>
                  rw [hr] at hne; simp only [Result.bind_ok] at hne ⊢
                  obtain ⟨k2, hk2⟩ := ihm _ hm' st (ρ.insert x v) J J' c' (Nat.le_refl _) hvb.2.2 hjb hJlt hJ hne
                  rw [hexK] at hk2; dsimp only at hk2
                  exact ⟨k2, by rw [Fir.eval_bind_prim, evalRhs_unboxReturnWith, hr, Result.bind_ok]; exact hk2⟩
            | jp jn ps rec b c' =>
              simp only [varBoundCode, Nat.max_le] at hvb
              simp only [joinBoundCode, Nat.max_le] at hjb
              unfold expandCode; dsimp only
              have hBbd := expandCode_bounds hValid self (sizeOf b) b (Nat.le_refl _) st hvb.2.1 hjb.2.1
              generalize hexB : expandCode renv self st b = resB at hBbd ⊢
              obtain ⟨b', st1⟩ := resB; dsimp only at hBbd ⊢
              generalize hexK : expandCode renv self st1 c' = resK
              obtain ⟨k', st2⟩ := resK; dsimp only
              rw [Fir.eval_jp] at hne ⊢
              let eOrig : JEntry := { id := jn, charged := false, env := ρ, params := ps, body := b, isRec := rec }
              let eNew : JEntry := { id := jn, charged := false, env := ρ, params := ps, body := b', isRec := rec }
              have hm' : c'.size + jweight (eOrig :: J) < m := by
                simp only [Code.size, jweight, JEntry.weight, eOrig, Bool.false_eq_true, ↓reduceIte] at hm ⊢; omega
              have hJlt1 : ∀ e0 ∈ eNew :: J', e0.id < st1.jOff := by
                intro e0 he0
                rcases List.mem_cons.mp he0 with rfl | hmem
                · exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hjb.1) hBbd.2.1
                · exact Nat.lt_of_lt_of_le (hJlt e0 hmem) hBbd.2.1
              have hJ' := ExpandJRel.cons (renv := renv) (self := self) (e := eOrig) (e' := eNew)
                (stE := st) rfl rfl rfl rfl rfl (by rw [hexB]) hvb.2.1 hjb.2.1 (Nat.lt_of_succ_le hjb.1) hJlt hJ
              obtain ⟨k2, hk2⟩ := ihm _ hm' st1 ρ (eOrig :: J) (eNew :: J') c' (Nat.le_refl _)
                (Nat.le_trans hvb.2.2 hBbd.1) (Nat.le_trans hjb.2.2 hBbd.2.1) hJlt1 hJ' hne
              rw [hexK] at hk2; dsimp only at hk2
              exact ⟨k2, by rw [Fir.eval_jp]; exact hk2⟩
            | jmp jn as =>
              unfold expandCode; dsimp only
              rw [Fir.eval_jmp] at hne ⊢
              have hlu := expandJRel_lookup (j := jn) hJ
              cases hL : lookupJ jn J with
              | none => rw [hL] at hne; exact ⟨0, .stuck⟩
              | some pair =>
                obtain ⟨e, rest⟩ := pair
                rw [hL] at hlu hne
                obtain ⟨e', rest', stE, hL', hch, henvE, hps, hrec, hbody, hvbE, hjbE, hJltAfter, hJafter⟩ := hlu
                simp only [Result.ofOption, Result.bind_ok] at hne ⊢
                cases has : evalArgs ρ as with
                | none => rw [has] at hne; exact ⟨0, .stuck⟩
                | some ws =>
                  rw [has] at hne; simp only [Result.bind_ok] at hne ⊢
                  unfold Fir.jumpTo at hne ⊢
                  by_cases hlen : ws.length = e.params.length
                  · simp only [hlen, ↓reduceIte] at hne ⊢
                    by_cases hc : e.charged = true
                    · simp only [hc, ↓reduceIte] at hne ⊢
                      cases j0 with
                      | zero => exact absurd rfl hne
                      | succ j1 =>
                        simp only [later_succ] at hne ⊢
                        obtain ⟨k'1, hk'1⟩ := ihj j1 (Nat.lt_succ_self j1) (Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self _)) hj0le)
                          self (e.body.size + jweight (e.after rest)) stE
                          (bindAll e.env e.params ws) (e.after rest) (e'.after rest') e.body
                          (Nat.le_refl _) hvbE hjbE hJltAfter hJafter hne
                        refine ⟨k'1 + 1, ?_⟩
                        rw [Fir.eval_jmp, hL', has]
                        simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, hps, hlen, ↓reduceIte,
                          hch, hc, later_succ, henvE, hbody]
                        exact hk'1
                    · have hcf : e.charged = false := Bool.eq_false_iff.mpr hc
                      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hne ⊢
                      have hw := jump_measure hL hcf
                      have hlt : e.body.size + jweight (e.after rest) < m := by
                        simp only [Code.size] at hm hw; omega
                      obtain ⟨k'1, hk'1⟩ := ihm _ hlt stE (bindAll e.env e.params ws)
                        (e.after rest) (e'.after rest') e.body (Nat.le_refl _)
                        hvbE hjbE hJltAfter hJafter hne
                      refine ⟨k'1, ?_⟩
                      rw [Fir.eval_jmp, hL', has]
                      simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, hps, hlen, ↓reduceIte,
                        hch, hcf, Bool.false_eq_true, henvE, hbody]
                      exact hk'1
                  · simp only [hlen, ↓reduceIte] at hne ⊢; exact ⟨0, .stuck⟩
            | case x alts d =>
              simp only [varBoundCode, Nat.max_le] at hvb
              simp only [joinBoundCode, Nat.max_le] at hjb
              unfold expandCode; dsimp only
              have hAbd := expandAlts_bounds hValid self alts st hvb.2.1 hjb.1
              generalize hexA : expandAlts renv self st alts = resA at hAbd ⊢
              obtain ⟨alts', st1⟩ := resA; dsimp only at hAbd ⊢
              generalize hexD : expandOpt renv self st1 d = resD
              obtain ⟨d', st2⟩ := resD; dsimp only
              rw [Fir.eval_case] at hne ⊢
              cases hx : ρ.get? x with
              | none => rw [hx] at hne; exact ⟨0, .stuck⟩
              | some v =>
                rw [hx] at hne; simp only [Result.ofOption, Result.bind_ok] at hne ⊢
                cases hctor : v.asCtor P.known with
                | none => rw [hctor] at hne; exact ⟨0, .stuck⟩
                | some kf =>
                  rw [hctor] at hne
                  have haltsClean : ∀ (as : List Alt) (stA : ExpSt),
                      Code.altsSize as + Code.optSize d + jweight J + 2 ≤ m →
                      varBoundAlts as ≤ stA.vOff → joinBoundAlts as ≤ stA.jOff →
                      varBoundOpt d ≤ stA.vOff → joinBoundOpt d ≤ stA.jOff →
                      (∀ e' ∈ J', e'.id < stA.jOff) →
                      Fir.evalAlts P j0 ρ J kf.1 as d ≠ .timeout →
                      ∃ k', Result.Refines Eq (Fir.evalAlts P j0 ρ J kf.1 as d)
                        (Fir.evalAlts P' k' ρ J' kf.1 (expandAlts renv self stA as).1
                          (expandOpt renv self (expandAlts renv self stA as).2 d).1) := by
                    intro as
                    induction as with
                    | nil =>
                      intro stA ha _ _ hvd hjd hJltA hneA
                      unfold expandAlts; dsimp only
                      rw [Fir.evalAlts_nil] at hneA ⊢
                      cases d with
                      | none => unfold expandOpt; dsimp only; exact ⟨0, .stuck⟩
                      | some cd =>
                        unfold expandOpt; dsimp only
                        simp only [varBoundOpt, joinBoundOpt] at hvd hjd
                        obtain ⟨k', hk'⟩ := ihm (cd.size + jweight J)
                          (by simp only [Code.altsSize, Code.optSize] at ha; omega)
                          stA ρ J J' cd (Nat.le_refl _) hvd hjd hJltA hJ hneA
                        refine ⟨k', ?_⟩
                        rw [Fir.evalAlts_nil]; exact hk'
                    | cons alt rest iha =>
                      intro stA ha hvA hjA hvd hjd hJltA hneA
                      cases alt with
                      | mk key b =>
                        simp only [varBoundAlts, joinBoundAlts, Nat.max_le] at hvA hjA
                        unfold expandAlts; dsimp only
                        have hBbd := expandCode_bounds hValid self (sizeOf b) b (Nat.le_refl _) stA hvA.1 hjA.1
                        generalize hexB : expandCode renv self stA b = resB at hBbd ⊢
                        obtain ⟨b', stB⟩ := resB; dsimp only at hBbd ⊢
                        rw [Fir.evalAlts_cons] at hneA ⊢
                        by_cases hk : key = kf.1
                        · simp only [hk, ↓reduceIte] at hneA ⊢
                          obtain ⟨k', hk'⟩ := ihm (b.size + jweight J)
                            (by simp only [Code.altsSize] at ha; omega)
                            stA ρ J J' b (Nat.le_refl _) hvA.1 hjA.1 hJltA hJ hneA
                          rw [hexB] at hk'; dsimp only at hk'
                          refine ⟨k', ?_⟩
                          rw [Fir.evalAlts_cons]; simp only [↓reduceIte]; exact hk'
                        · simp only [hk, ↓reduceIte] at hneA ⊢
                          have hJltB : ∀ e' ∈ J', e'.id < stB.jOff := fun e' he' =>
                            Nat.lt_of_lt_of_le (hJltA e' he') hBbd.2.1
                          obtain ⟨k', hk'⟩ := iha stB
                            (by simp only [Code.altsSize] at ha; have := Code.size_pos b; omega)
                            (Nat.le_trans hvA.2 hBbd.1) (Nat.le_trans hjA.2 hBbd.2.1)
                            (Nat.le_trans hvd hBbd.1) (Nat.le_trans hjd hBbd.2.1) hJltB hneA
                          refine ⟨k', ?_⟩
                          rw [Fir.evalAlts_cons]; simp only [hk, ↓reduceIte]; exact hk'
                  obtain ⟨k', hk'⟩ := haltsClean alts st (by simp only [Code.size] at hm; omega)
                    hvb.2.1 hjb.1 hvb.2.2 hjb.2 hJlt hne
                  rw [hexA] at hk'; dsimp only at hk'
                  rw [hexD] at hk'; dsimp only at hk'
                  refine ⟨k', ?_⟩
                  rw [Fir.eval_case, hx]
                  have hkn' : P'.known = P.known := unboxReturnWith_known renv P
                  simp only [Result.ofOption, Result.bind_ok, hkn', hctor]
                  exact hk'
            | ret a =>
              unfold expandCode; dsimp only
              rw [Fir.eval_ret] at hne ⊢
              exact ⟨0, by rw [Fir.eval_ret]; exact Result.Refines.refl (fun _ => rfl)⟩
            | tcall h bs =>
              unfold expandCode; dsimp only
              rw [Fir.eval_tcall] at hne ⊢
              cases has : evalArgs ρ bs with
              | none => rw [has] at hne; exact ⟨0, .stuck⟩
              | some ws =>
                rw [has] at hne; simp only [Result.ofOption, Result.bind_ok] at hne ⊢
                obtain ⟨k', hk'⟩ := hCF0 j0 (Nat.le_refl _) h ws hne
                refine ⟨k', ?_⟩
                rw [Fir.eval_tcall, has]; simp only [Result.ofOption, Result.bind_ok]
                exact hk'
            | trap =>
              unfold expandCode; dsimp only
              rw [Fir.eval_trap]; exact ⟨0, by rw [Fir.eval_trap]; exact .trap⟩
      exact hrec j (Nat.le_refl _)
    -- Now prove `CallFwd P P' k`
    intro j hj f vs hne
    by_cases hlt : j < k
    · exact ih j hlt j (Nat.le_refl _) f vs hne
    · have hjEq : j = k := by omega
      subst hjEq
      cases hf : P.fun? f with
      | none =>
        rw [Fir.evalCall_eq P j f vs, hf]; exact ⟨0, .stuck⟩
      | some fd =>
        obtain ⟨bud, hf'⟩ := unboxReturnWith_fun?_some renv P hf
        rw [Fir.evalCall_of P j hf vs] at hne ⊢
        unfold Fir.callFun at hne ⊢
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte] at hne ⊢
          cases j with
          | zero => exact absurd rfl hne
          | succ k1 =>
            simp only [later_succ] at hne ⊢
            let v0 := max fd.vars (varBoundFun fd)
            let j0 := max fd.joins (joinBoundCode fd.body)
            let st0 : ExpSt := { vOff := v0, jOff := j0, callerSz := codeCost fd.body, progRem := bud }
            have hvb : varBoundCode fd.body ≤ st0.vOff :=
              Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            have hjb : joinBoundCode fd.body ≤ st0.jOff := Nat.le_max_right _ _
            obtain ⟨k', hk'⟩ := hCodeFwd k1 (Nat.lt_succ_self k1) f (fd.body.size + jweight []) st0
              (bindAll .leaf (fd.params.map (·.1)) vs) [] [] fd.body (Nat.le_refl _)
              hvb hjb (fun _ h => by cases h) ExpandJRel.nil hne
            refine ⟨k' + 1, ?_⟩
            rw [Fir.evalCall_of P' (k' + 1) hf' vs]
            simp only [Fir.callFun, expandFun, hlen, ↓reduceIte, later_succ]
            exact hk'
        · simp only [hlen, ↓reduceIte] at hne ⊢; exact ⟨0, .stuck⟩

private theorem eval_bwd_all {P : Program} {renv : RetEnv} (hValid : ValidRetEnv P renv) :
    let P' := unboxReturnWith renv P
    ∀ k', CallBwd P P' k' := by
  intro P' k'
  induction k' using Nat.strongRecOn with
  | ind k' ih =>
    have hCodeBwd : ∀ (j : Nat), j < k' →
        ∀ (self : FunId) (m : Nat) (kP : Nat), 2 * j + 2 ≤ kP →
        ∀ (st : ExpSt) (ρ : Env) (J J' : List JEntry) (c : Code),
          c.size + jweight J ≤ m →
          varBoundCode c ≤ st.vOff → joinBoundCode c ≤ st.jOff →
          (∀ e' ∈ J', e'.id < st.jOff) →
          ExpandJRel renv self J J' →
          BackRefines (Fir.eval P kP ρ J c)
            (Fir.eval P' j ρ J' (expandCode renv self st c).1) := by
      intro j hjk
      have hCBj : CallBwd P P' j := ih j hjk
      have hrec : ∀ (j0 : Nat), j0 ≤ j →
          ∀ (self : FunId) (m : Nat) (kP : Nat), 2 * j0 + 2 ≤ kP →
          ∀ (st : ExpSt) (ρ : Env) (J J' : List JEntry) (c : Code),
            c.size + jweight J ≤ m →
            varBoundCode c ≤ st.vOff → joinBoundCode c ≤ st.jOff →
            (∀ e' ∈ J', e'.id < st.jOff) →
            ExpandJRel renv self J J' →
            BackRefines (Fir.eval P kP ρ J c)
              (Fir.eval P' j0 ρ J' (expandCode renv self st c).1) := by
        intro j0
        induction j0 using Nat.strongRecOn with
        | ind j0 ihj =>
          intro hj0le self m
          have hCB0 : CallBwd P P' j0 := fun i hi => hCBj i (Nat.le_trans hi hj0le)
          induction m using Nat.strongRecOn with
          | ind m ihm =>
            intro kP hkP st ρ J J' c hm hvb hjb hJlt hJ
            cases c with
            | bind x rhs c' =>
              simp only [varBoundCode, Nat.max_le] at hvb
              simp only [joinBoundCode] at hjb
              have hm' : c'.size + jweight J < m := by simp only [Code.size] at hm; omega
              have hKbd := expandCode_bounds hValid self (sizeOf c') c' (Nat.le_refl _) st hvb.2.2 hjb
              cases rhs with
              | call g as =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bindCall]
                cases has : evalArgs ρ as with
                | none => exact BackRefines.of_stuck
                | some ws =>
                  simp only [Result.ofOption, Result.bind_ok]
                  cases hpick : pickRetCallee renv self st1 x g as.length k' with
                  | none =>
                    dsimp only
                    rw [Fir.eval_bindCall, has]; simp only [Result.ofOption, Result.bind_ok]
                    refine BackRefines.bind (hCB0 j0 (Nat.le_refl _) kP (by omega) g ws) (fun v _ _ => ?_)
                    have := ihm _ hm' kP hkP st (ρ.insert x v) J J' c' (Nat.le_refl _) hvb.2.2 hjb hJlt hJ
                    rw [hexK] at this; exact this
                  | some p =>
                    obtain ⟨rc, cost⟩ := p; dsimp only
                    obtain ⟨hrc, hargLen⟩ := pickRetCallee_spec hpick
                    obtain ⟨hPfun, hrcV, hrcJ, _, _, hrcRet, hrcSelf⟩ := hValid g rc hrc
                    have hwsLen : ws.length = rc.fd.params.length := by
                      have := Fir.evalArgs_length ρ has; omega
                    rw [Fir.evalCall_of P kP hPfun ws]
                    simp only [Fir.callFun, hwsLen, ↓reduceIte]
                    cases kP with
                    | zero => omega
                    | succ kP1 =>
                      simp only [later_succ]
                      let uBase := st1.vOff
                      let jCont := st1.jOff
                      let a := rc.ctor.arity
                      let vOffBody := uBase + a
                      let kUnpacked := unpackRetCode x rc.ctor uBase .leaf false k'
                      let eCont : JEntry :=
                        { id := jCont, charged := false, env := ρ,
                          params := fieldVars uBase a, body := kUnpacked, isRec := false }
                      have hContBwd : ∀ fvs k1, fvs.length = a → k1 ≤ j0 →
                          BackRefines (Fir.eval P (kP1 + 1) (ρ.insert x (.ctor rc.ctor fvs)) J c')
                            (Fir.eval P' k1 (bindAll eCont.env eCont.params fvs) (eCont.after J') eCont.body) := by
                        intro fvs k1 hfvs hk1le
                        have hBR : BackRefines (Fir.eval P (kP1 + 1) (ρ.insert x (.ctor rc.ctor fvs)) J c')
                            (Fir.eval P' k1 (ρ.insert x (.ctor rc.ctor fvs)) J' k') := by
                          by_cases hlt : k1 < j0
                          · have := ihj k1 hlt (Nat.le_trans (Nat.le_of_lt hlt) hj0le) self (c'.size + jweight J)
                              (kP1 + 1) (by omega) st (ρ.insert x (.ctor rc.ctor fvs)) J J' c'
                              (Nat.le_refl _) hvb.2.2 hjb hJlt hJ
                            rw [hexK] at this; exact this
                          · have hk1Eq : k1 = j0 := by omega
                            subst hk1Eq
                            have := ihm _ hm' (kP1 + 1) hkP st (ρ.insert x (.ctor rc.ctor fvs)) J J' c'
                              (Nat.le_refl _) hvb.2.2 hjb hJlt hJ
                            rw [hexK] at this; exact this
                        simp only [eCont, JEntry.after, Bool.false_eq_true, ↓reduceIte, kUnpacked]
                        have ⟨hf1, hf2⟩ := bindAll_fieldVars_get? (uBase := uBase) fvs ρ
                        have henvU : UnpackEnvRel x rc.ctor fvs uBase .leaf false
                            (ρ.insert x (.ctor rc.ctor fvs)) (bindAll ρ (fieldVars uBase a) fvs) := by
                          refine ⟨fun i hi => by rw [← hfvs]; exact hf1 i hi, rfl,
                            fun _ => nm_get?_insert_self _ _ _, ?_⟩
                          intro y hy hneX
                          rw [← hfvs, hf2 y hy, nm_get?_insert_ne (hneX rfl)]; rfl
                        rw [unpackRetCode_eq P' x rc.ctor fvs uBase hfvs (by omega) k1
                          (ρ.insert x (.ctor rc.ctor fvs)) (bindAll ρ (fieldVars uBase a) fvs)
                          J' J' .leaf false k' hKbd.2.2.1 henvU (UnpackJRel.same J')]
                        exact hBR
                      have hJlt1 : ∀ e0 ∈ J', e0.id < jCont := fun e0 he0 => Nat.lt_of_lt_of_le (hJlt e0 he0) hKbd.2.1
                      by_cases hsr : rc.selfRec = true
                      · simp only [hsr, ↓reduceIte]
                        let jLoop := jCont + 1
                        let jOffBody := jLoop + 1
                        let spliced := spliceUnbox g rc.ctor vOffBody jOffBody (some jLoop) jCont [] rc.fd.body
                        let eLoop : JEntry :=
                          { id := jLoop, charged := true, env := ρ,
                            params := rc.fd.params.map (fun (p, _) => vOffBody + p),
                            body := spliced, isRec := true }
                        let JBase := eLoop :: eCont :: J'
                        have hBaseLt : ∀ e0 ∈ JBase, e0.id < jOffBody := by
                          intro e0 he0
                          rcases List.mem_cons.mp he0 with rfl | h1
                          · exact Nat.lt_succ_self jLoop
                          · rcases List.mem_cons.mp h1 with rfl | h2
                            · exact Nat.lt_trans (Nat.lt_succ_self jCont) (Nat.lt_succ_self jLoop)
                            · exact Nat.lt_trans (hJlt1 e0 h2) (Nat.lt_trans (Nat.lt_succ_self jCont) (Nat.lt_succ_self jLoop))
                        have hContLu : lookupJ jCont JBase = some (eCont, J') := by
                          simp [JBase, lookupJ, eLoop, eCont, jLoop]
                        have hLoopSpec : ∀ jl, some jLoop = some jl →
                            ∃ eL, lookupJ jl JBase = some (eL, eCont :: J') ∧
                              eL.charged = true ∧ eL.isRec = true ∧
                              eL.params = rc.fd.params.map (fun (p, _) => vOffBody + p) ∧
                              eL.body = spliceUnbox g rc.ctor vOffBody jOffBody (some jl) jCont [] rc.fd.body ∧
                              JBase = eL :: eCont :: J' := by
                          intro jl hjl; injection hjl with hjl; subst hjl
                          exact ⟨eLoop, by simp [JBase, lookupJ, eLoop], rfl, rfl, rfl, rfl, rfl⟩
                        have henvFresh : SpliceEnvRel vOffBody rc.vars rc.ctor [] []
                            (bindAll .leaf (rc.fd.params.map (·.1)) ws)
                            (bindAll ρ (rc.fd.params.map (fun (p, _) => vOffBody + p)) ws) := by
                          have hmap : rc.fd.params.map (fun (p, _) => vOffBody + p) =
                              (rc.fd.params.map (·.1)).map (vOffBody + ·) := by
                            rw [List.map_map]; rfl
                          rw [hmap]
                          exact bindAll_shift_fresh (rc.fd.params.map (·.1)) ws ρ (by simp [hwsLen])
                        rw [Fir.eval_jp, Fir.eval_jp, Fir.eval_jmp]
                        simp only [lookupJ, ↓reduceIte, Result.ofOption, Result.bind_ok, has,
                          Fir.jumpTo, List.length_map, hwsLen, Bool.false_eq_true, JEntry.after]
                        exact spliceUnbox_bwd (P' := P')
                          (unboxReturnWith_ctors renv P) (unboxReturnWith_known renv P) hPfun hrcV hrcJ hrcRet
                          (fun h => by cases h) (Nat.lt_trans (Nat.lt_succ_self jCont) (Nat.lt_succ_self jLoop))
                          (fun jl h => by injection h with h; subst h; exact Nat.lt_succ_self jLoop)
                          hBaseLt hContLu rfl (by simp [eCont, fieldVars, a]) hLoopSpec
                          (fun v => Fir.eval P (kP1 + 1) (ρ.insert x v) J c') j0 hContBwd
                          j0 (Nat.le_refl _) hCB0 kP1 (by omega)
                          _ _ [] JBase [] [] rc.fd.body (Nat.le_trans (Nat.le_max_right _ _) hrcV) hrcJ
                          hrcRet (fun h => by cases h) (fun _ h => by cases h)
                          henvFresh SpliceJRel.base
                      · have hsrf : rc.selfRec = false := Bool.eq_false_iff.mpr hsr
                        simp only [hsrf, Bool.false_eq_true, ↓reduceIte]
                        let jOffBody := jCont + 1
                        let JBase := eCont :: J'
                        have hBaseLt : ∀ e0 ∈ JBase, e0.id < jOffBody := by
                          intro e0 he0
                          rcases List.mem_cons.mp he0 with rfl | h1
                          · exact Nat.lt_succ_self jCont
                          · exact Nat.lt_trans (hJlt1 e0 h1) (Nat.lt_succ_self jCont)
                        have hContLu : lookupJ jCont JBase = some (eCont, J') := by
                          simp [JBase, lookupJ, eCont]
                        have henvFresh := bindAll_shift_fresh (vOff := vOffBody) (vars := rc.vars) (ci := rc.ctor)
                          (rc.fd.params.map (·.1)) ws ρ (by simp [hwsLen])
                        rw [Fir.eval_jp]
                        rw [eval_bindParams P' j0 vOffBody (rc.fd.params.map (·.1)) as ws ρ ρ JBase _
                          (by simp [hargLen]) has (by simp only [varBoundRhs] at hvb; omega) (fun _ _ => rfl)]
                        exact spliceUnbox_bwd (P' := P') (jLoop := none)
                          (unboxReturnWith_ctors renv P) (unboxReturnWith_known renv P) hPfun hrcV hrcJ hrcRet
                          (fun _ => hrcSelf hsrf) (Nat.lt_succ_self jCont) (fun _ h => by cases h)
                          hBaseLt hContLu rfl (by simp [eCont, fieldVars, a]) (fun _ h => by cases h)
                          (fun v => Fir.eval P (kP1 + 1) (ρ.insert x v) J c') j0 hContBwd
                          j0 (Nat.le_refl _) hCB0 kP1 (by omega)
                          _ _ [] JBase [] [] rc.fd.body (Nat.le_trans (Nat.le_max_right _ _) hrcV) hrcJ
                          hrcRet (fun _ => hrcSelf hsrf) (fun _ h => by cases h)
                          henvFresh SpliceJRel.base
              | arg a =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bind_arg, Fir.eval_bind_arg, evalRhs_unboxReturnWith]
                refine BackRefines.bind (BackRefines.refl _) (fun v _ _ => ?_)
                have := ihm _ hm' kP hkP st (ρ.insert x v) J J' c' (Nat.le_refl _) hvb.2.2 hjb hJlt hJ
                rw [hexK] at this; exact this
              | ctor ci0 as =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bind_ctor, Fir.eval_bind_ctor, evalRhs_unboxReturnWith]
                refine BackRefines.bind (BackRefines.refl _) (fun v _ _ => ?_)
                have := ihm _ hm' kP hkP st (ρ.insert x v) J J' c' (Nat.le_refl _) hvb.2.2 hjb hJlt hJ
                rw [hexK] at this; exact this
              | proj y ck i =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bind_proj, Fir.eval_bind_proj, evalRhs_unboxReturnWith]
                refine BackRefines.bind (BackRefines.refl _) (fun v _ _ => ?_)
                have := ihm _ hm' kP hkP st (ρ.insert x v) J J' c' (Nat.le_refl _) hvb.2.2 hjb hJlt hJ
                rw [hexK] at this; exact this
              | prim op as =>
                unfold expandCode; dsimp only
                generalize hexK : expandCode renv self st c' = resK at hKbd ⊢
                obtain ⟨k', st1⟩ := resK; dsimp only at hKbd ⊢
                rw [Fir.eval_bind_prim, Fir.eval_bind_prim, evalRhs_unboxReturnWith]
                refine BackRefines.bind (BackRefines.refl _) (fun v _ _ => ?_)
                have := ihm _ hm' kP hkP st (ρ.insert x v) J J' c' (Nat.le_refl _) hvb.2.2 hjb hJlt hJ
                rw [hexK] at this; exact this
            | jp jn ps rec b c' =>
              simp only [varBoundCode, Nat.max_le] at hvb
              simp only [joinBoundCode, Nat.max_le] at hjb
              unfold expandCode; dsimp only
              have hBbd := expandCode_bounds hValid self (sizeOf b) b (Nat.le_refl _) st hvb.2.1 hjb.2.1
              generalize hexB : expandCode renv self st b = resB at hBbd ⊢
              obtain ⟨b', st1⟩ := resB; dsimp only at hBbd ⊢
              generalize hexK : expandCode renv self st1 c' = resK
              obtain ⟨k', st2⟩ := resK; dsimp only
              rw [Fir.eval_jp, Fir.eval_jp]
              let eOrig : JEntry := { id := jn, charged := false, env := ρ, params := ps, body := b, isRec := rec }
              let eNew : JEntry := { id := jn, charged := false, env := ρ, params := ps, body := b', isRec := rec }
              have hm' : c'.size + jweight (eOrig :: J) < m := by
                simp only [Code.size, jweight, JEntry.weight, eOrig, Bool.false_eq_true, ↓reduceIte] at hm ⊢; omega
              have hJlt1 : ∀ e0 ∈ eNew :: J', e0.id < st1.jOff := by
                intro e0 he0
                rcases List.mem_cons.mp he0 with rfl | hmem
                · exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hjb.1) hBbd.2.1
                · exact Nat.lt_of_lt_of_le (hJlt e0 hmem) hBbd.2.1
              have hJ' := ExpandJRel.cons (renv := renv) (self := self) (e := eOrig) (e' := eNew)
                (stE := st) rfl rfl rfl rfl rfl (by rw [hexB]) hvb.2.1 hjb.2.1 (Nat.lt_of_succ_le hjb.1) hJlt hJ
              have := ihm _ hm' kP hkP st1 ρ (eOrig :: J) (eNew :: J') c' (Nat.le_refl _)
                (Nat.le_trans hvb.2.2 hBbd.1) (Nat.le_trans hjb.2.2 hBbd.2.1) hJlt1 hJ'
              rw [hexK] at this; exact this
            | jmp jn as =>
              unfold expandCode; dsimp only
              rw [Fir.eval_jmp, Fir.eval_jmp]
              have hlu := expandJRel_lookup (j := jn) hJ
              cases hL : lookupJ jn J with
              | none => exact BackRefines.of_stuck
              | some pair =>
                obtain ⟨e, rest⟩ := pair
                rw [hL] at hlu
                obtain ⟨e', rest', stE, hL', hch, henvE, hps, hrec, hbody, hvbE, hjbE, hJltAfter, hJafter⟩ := hlu
                rw [hL']
                simp only [Result.ofOption, Result.bind_ok]
                cases has : evalArgs ρ as with
                | none => exact BackRefines.of_stuck
                | some ws =>
                  simp only [Result.bind_ok]
                  unfold Fir.jumpTo
                  rw [hps, hch, henvE, hbody]
                  by_cases hlen : ws.length = e.params.length
                  · simp only [hlen, ↓reduceIte]
                    by_cases hc : e.charged = true
                    · simp only [hc, ↓reduceIte]
                      cases j0 with
                      | zero => exact BackRefines.of_timeout
                      | succ j1 =>
                        cases kP with
                        | zero => omega
                        | succ kP1 =>
                          simp only [later_succ]
                          exact ihj j1 (Nat.lt_succ_self j1) (Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self _)) hj0le)
                            self (e.body.size + jweight (e.after rest)) kP1 (by omega) stE
                            (bindAll e.env e.params ws) (e.after rest) (e'.after rest') e.body
                            (Nat.le_refl _) hvbE hjbE hJltAfter hJafter
                    · have hcf : e.charged = false := Bool.eq_false_iff.mpr hc
                      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                      have hw := jump_measure hL hcf
                      have hlt : e.body.size + jweight (e.after rest) < m := by
                        simp only [Code.size] at hm hw; omega
                      exact ihm _ hlt kP hkP stE (bindAll e.env e.params ws)
                        (e.after rest) (e'.after rest') e.body (Nat.le_refl _)
                        hvbE hjbE hJltAfter hJafter
                  · simp only [hlen, ↓reduceIte]; exact BackRefines.of_stuck
            | case x alts d =>
              simp only [varBoundCode, Nat.max_le] at hvb
              simp only [joinBoundCode, Nat.max_le] at hjb
              unfold expandCode; dsimp only
              have hAbd := expandAlts_bounds hValid self alts st hvb.2.1 hjb.1
              generalize hexA : expandAlts renv self st alts = resA at hAbd ⊢
              obtain ⟨alts', st1⟩ := resA; dsimp only at hAbd ⊢
              generalize hexD : expandOpt renv self st1 d = resD
              obtain ⟨d', st2⟩ := resD; dsimp only
              rw [Fir.eval_case, Fir.eval_case]
              cases hx : ρ.get? x with
              | none => exact BackRefines.of_stuck
              | some v =>
                have hkn' : P'.known = P.known := unboxReturnWith_known renv P
                simp only [Result.ofOption, Result.bind_ok, hkn']
                cases hctor : v.asCtor P.known with
                | none => exact BackRefines.of_stuck
                | some kf =>
                  have haltsClean : ∀ (as : List Alt) (stA : ExpSt),
                      Code.altsSize as + Code.optSize d + jweight J + 2 ≤ m →
                      varBoundAlts as ≤ stA.vOff → joinBoundAlts as ≤ stA.jOff →
                      varBoundOpt d ≤ stA.vOff → joinBoundOpt d ≤ stA.jOff →
                      (∀ e' ∈ J', e'.id < stA.jOff) →
                      BackRefines (Fir.evalAlts P kP ρ J kf.1 as d)
                        (Fir.evalAlts P' j0 ρ J' kf.1 (expandAlts renv self stA as).1
                          (expandOpt renv self (expandAlts renv self stA as).2 d).1) := by
                    intro as
                    induction as with
                    | nil =>
                      intro stA ha _ _ hvd hjd hJltA
                      unfold expandAlts; dsimp only
                      rw [Fir.evalAlts_nil, Fir.evalAlts_nil]
                      cases d with
                      | none => unfold expandOpt; dsimp only; exact BackRefines.of_stuck
                      | some cd =>
                        unfold expandOpt; dsimp only
                        simp only [varBoundOpt, joinBoundOpt] at hvd hjd
                        exact ihm (cd.size + jweight J)
                          (by simp only [Code.altsSize, Code.optSize] at ha; omega)
                          kP hkP stA ρ J J' cd (Nat.le_refl _) hvd hjd hJltA hJ
                    | cons alt rest iha =>
                      intro stA ha hvA hjA hvd hjd hJltA
                      cases alt with
                      | mk key b =>
                        simp only [varBoundAlts, joinBoundAlts, Nat.max_le] at hvA hjA
                        unfold expandAlts; dsimp only
                        have hBbd := expandCode_bounds hValid self (sizeOf b) b (Nat.le_refl _) stA hvA.1 hjA.1
                        generalize hexB : expandCode renv self stA b = resB at hBbd ⊢
                        obtain ⟨b', stB⟩ := resB; dsimp only at hBbd ⊢
                        rw [Fir.evalAlts_cons, Fir.evalAlts_cons]
                        split
                        · have := ihm (b.size + jweight J)
                            (by simp only [Code.altsSize] at ha; omega)
                            kP hkP stA ρ J J' b (Nat.le_refl _) hvA.1 hjA.1 hJltA hJ
                          rw [hexB] at this; exact this
                        · have hJltB : ∀ e' ∈ J', e'.id < stB.jOff := fun e' he' =>
                            Nat.lt_of_lt_of_le (hJltA e' he') hBbd.2.1
                          exact iha stB
                            (by simp only [Code.altsSize] at ha; have := Code.size_pos b; omega)
                            (Nat.le_trans hvA.2 hBbd.1) (Nat.le_trans hjA.2 hBbd.2.1)
                            (Nat.le_trans hvd hBbd.1) (Nat.le_trans hjd hBbd.2.1) hJltB
                  have := haltsClean alts st (by simp only [Code.size] at hm; omega)
                    hvb.2.1 hjb.1 hvb.2.2 hjb.2 hJlt
                  rw [hexA] at this; dsimp only at this
                  rw [hexD] at this; exact this
            | ret a =>
              unfold expandCode; dsimp only
              rw [Fir.eval_ret, Fir.eval_ret]; exact BackRefines.refl _
            | tcall h bs =>
              unfold expandCode; dsimp only
              rw [Fir.eval_tcall, Fir.eval_tcall]
              cases has : evalArgs ρ bs with
              | none => exact BackRefines.of_stuck
              | some ws =>
                simp only [Result.ofOption, Result.bind_ok]
                exact hCB0 j0 (Nat.le_refl _) kP (by omega) h ws
            | trap =>
              unfold expandCode; dsimp only
              rw [Fir.eval_trap, Fir.eval_trap]; exact BackRefines.refl .trap
      exact hrec j (Nat.le_refl _)
    -- Now prove `CallBwd P P' k'`
    intro j hj kP hkP f vs
    by_cases hlt : j < k'
    · exact ih j hlt j (Nat.le_refl _) kP hkP f vs
    · have hjEq : j = k' := by omega
      subst hjEq
      cases hf : P.fun? f with
      | none =>
        rw [Fir.evalCall_eq P kP f vs, hf]; exact BackRefines.of_stuck
      | some fd =>
        obtain ⟨bud, hf'⟩ := unboxReturnWith_fun?_some renv P hf
        rw [Fir.evalCall_of P kP hf vs, Fir.evalCall_of P' j hf' vs]
        simp only [Fir.callFun, expandFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases j with
          | zero => exact BackRefines.of_timeout
          | succ k1 =>
            cases kP with
            | zero => omega
            | succ kP1 =>
              simp only [later_succ]
              let v0 := max fd.vars (varBoundFun fd)
              let j0 := max fd.joins (joinBoundCode fd.body)
              let st0 : ExpSt := { vOff := v0, jOff := j0, callerSz := codeCost fd.body, progRem := bud }
              have hvb : varBoundCode fd.body ≤ st0.vOff :=
                Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
              have hjb : joinBoundCode fd.body ≤ st0.jOff := Nat.le_max_right _ _
              exact hCodeBwd k1 (Nat.lt_succ_self k1) f (fd.body.size + jweight []) kP1 (by omega)
                st0 (bindAll .leaf (fd.params.map (·.1)) vs) [] [] fd.body (Nat.le_refl _)
                hvb hjb (fun _ h => by cases h) ExpandJRel.nil
        · simp only [hlen, ↓reduceIte]; exact BackRefines.of_stuck

/-! ## 6. Top-level `Sim`, `Retained`, and `Sem.Refines` (`unboxReturn_sound`) -/

/-- Clock map witnessing backward timeout preservation for `UnboxReturn.run`. -/
def clockMap (k : Nat) : Nat := roundClock k

theorem unboxReturnWith_sim {P : Program} {renv : RetEnv}
    (hValid : ValidRetEnv P renv) (i : Nat × List Nat) :
    Sim Eq roundClock (firRun P i) (firRun (unboxReturnWith renv P) i) := by
  let P' := unboxReturnWith renv P
  have hCall : ∀ fid args,
      Sim Eq roundClock (fun k => Fir.run P k fid args) (fun k => Fir.run P' k fid args) := by
    intro fid args
    exact {
      forward := fun k hk => by
        rw [Fir.run_eq] at hk
        obtain ⟨k', hk'⟩ := eval_fwd_all hValid k k (Nat.le_refl _) fid args hk
        refine ⟨k', ?_⟩
        rw [Fir.run_eq, Fir.run_eq]
        exact hk'
      timeout := fun k' ht => by
        rw [Fir.run_eq] at ht
        have hbr := eval_bwd_all hValid k' k' (Nat.le_refl _) (roundClock k')
          (by unfold roundClock; omega) fid args
        rw [ht] at hbr
        rw [Fir.run_eq]
        exact Or.inl (hbr.timeout_of rfl)
    }
  obtain ⟨r, ns⟩ := i
  show Sim Eq roundClock (firRun P (r, ns)) (firRun P' (r, ns))
  unfold firRun; rw [unboxReturnWith_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    cases hf : P.fun? f with
    | none =>
      have hf' := unboxReturnWith_fun?_none renv P hf
      simp only [P', hf, hf']
      exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      obtain ⟨_, hf'⟩ := unboxReturnWith_fun?_some renv P hf
      simp only [P', hf, hf', expandFun_params]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]; exact hCall f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]
            exact Sim.laterConst rfl (fun _ h => by unfold roundClock at h; omega)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (hCall f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

theorem run_sim (A : CopyGate.Gate) (P : Program) (i : Nat × List Nat) :
    Sim Eq clockMap (firRun P i) (firRun (run A P) i) :=
  unboxReturnWith_sim (buildRetEnv_valid A P) i

theorem run_retained (A : CopyGate.Gate) (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run A P) i) :=
  (run_sim A P i).refines (Lang.mono P i) (Lang.mono (run A P) i)

/-- End-to-end semantic refinement theorem for certified multi-value return unboxing. -/
theorem unboxReturn_sound (A : CopyGate.Gate) (P : Program) : Sem.Refines P (run A P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap, (run_sim A P i).mono fun _ _ h => by rw [h]; rfl⟩

theorem unboxReturnWith_call_sim {P : Program} {renv : RetEnv}
    (hValid : ValidRetEnv P renv) (fid : FunId) (args : List Val) :
    Sim Eq roundClock (fun k => Fir.run P k fid args)
      (fun k => Fir.run (unboxReturnWith renv P) k fid args) where
  forward k hk := by
    rw [Fir.run_eq] at hk
    obtain ⟨k', hk'⟩ := eval_fwd_all hValid k k (Nat.le_refl _) fid args hk
    refine ⟨k', ?_⟩
    rw [Fir.run_eq, Fir.run_eq]
    exact hk'
  timeout k' ht := by
    rw [Fir.run_eq] at ht
    have hbr := eval_bwd_all hValid k' k' (Nat.le_refl _) (roundClock k')
      (by unfold roundClock; omega) fid args
    rw [ht] at hbr
    rw [Fir.run_eq]
    exact Or.inl (hbr.timeout_of rfl)

/-- Call-level simulation for `UnboxReturn.run` on every callee. -/
theorem run_call_sim (A : CopyGate.Gate) (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq clockMap (fun k => Fir.run P k f vs) (fun k => Fir.run (run A P) k f vs) :=
  unboxReturnWith_call_sim (buildRetEnv_valid A P) f vs

theorem run_fun_params (A : CopyGate.Gate) (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run A P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  obtain ⟨bud, h⟩ := unboxReturnWith_fun?_some (buildRetEnv A P) P hfd
  exact ⟨_, h, by rw [expandFun_params]⟩

end IxCC.Own.Plain.UnboxReturn
