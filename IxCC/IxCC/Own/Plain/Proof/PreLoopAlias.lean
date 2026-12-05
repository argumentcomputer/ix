import IxCC.Own.Plain.PreLoopAlias
import IxCC.Own.Plain.Proof.AlphaRename

/-! # Soundness proof for `IxCC.Own.Plain.PreLoopAlias`

Proves exact-clock semantic equivalence `Sim Eq id (firRun P i) (firRun (PreLoopAlias.run P) i)`
with zero `sorry` and zero new axioms, for both composed passes (`promoteJoinCaps` and
`wrapAliases`), plus `run_size`, `run_exports`, `run_ctors`, `run_known`, `run_retained`,
`run_refines`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.PreLoopAlias

open IxCC.Fir
open IxCC.Sem (Result Sim Lang)

/-! ## Metadata preservation -/

theorem promoteJoinCaps_size (P : Program) : (promoteJoinCaps P).size = P.size := rfl
theorem promoteJoinCaps_exports (P : Program) : (promoteJoinCaps P).exports = P.exports := rfl
theorem promoteJoinCaps_ctors (P : Program) : (promoteJoinCaps P).ctors = P.ctors := rfl
theorem promoteJoinCaps_known (P : Program) : (promoteJoinCaps P).known = P.known := rfl

theorem wrapAliases_size (P : Program) : (wrapAliases P).size = P.size := rfl
theorem wrapAliases_exports (P : Program) : (wrapAliases P).exports = P.exports := rfl
theorem wrapAliases_ctors (P : Program) : (wrapAliases P).ctors = P.ctors := rfl
theorem wrapAliases_known (P : Program) : (wrapAliases P).known = P.known := rfl

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

private theorem mapWithKeyAux_get? {α β : Type} (f : Nat → α → β) :
    ∀ (m : Src.NatMap α) (base step k : Nat),
      (AlphaRename.mapWithKeyAux f base step m).get? k = (m.get? k).map (f (base + k * step))
  | .leaf, _, _, _ => rfl
  | .node v z o, base, step, k => by
    simp only [AlphaRename.mapWithKeyAux, Src.NatMap.get?]
    split
    · next hk =>
      have hk0 : k = 0 := beq_iff_eq.mp hk
      subst hk0; simp
    · next hk =>
      have hne : k ≠ 0 := fun h => hk (beq_iff_eq.mpr h)
      split
      · next hev =>
        have hmod : k % 2 = 0 := beq_iff_eq.mp hev
        rw [mapWithKeyAux_get? f z base (2 * step) (k / 2)]
        have hmul : k / 2 * (2 * step) = k * step := by
          have : k / 2 * 2 = k := by omega
          rw [← Nat.mul_assoc, this]
        rw [hmul]
      · next hodd =>
        have hmod : k % 2 = 1 := by
          have : k % 2 ≠ 0 := fun h => hodd (beq_iff_eq.mpr h)
          omega
        rw [mapWithKeyAux_get? f o (base + step) (2 * step) (k / 2)]
        have hmul : base + step + k / 2 * (2 * step) = base + k * step := by
          have h1 : k = 2 * (k / 2) + 1 := by omega
          calc base + step + k / 2 * (2 * step)
              = base + (1 + 2 * (k / 2)) * step := by
                rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (k / 2) 2, Nat.add_assoc]
            _ = base + k * step := by congr 2; omega
        rw [hmul]

theorem promoteJoinCaps_fun? (P : Program) (f : FunId) :
    (promoteJoinCaps P).fun? f = (P.fun? f).map (promoteFun (programAllMutMasks P) f) := by
  unfold promoteJoinCaps Program.fun?
  rw [mapWithKeyAux_get? (promoteFun (programAllMutMasks P)) P.funs 0 1 f]
  simp

theorem wrapAliases_fun? (P : Program) (f : FunId) :
    (wrapAliases P).fun? f = (P.fun? f).map (rewriteFun (programMutMasks P) f) := by
  unfold wrapAliases Program.fun?
  rw [mapWithKeyAux_get? (rewriteFun (programMutMasks P)) P.funs 0 1 f]
  simp

/-! ## Common helpers (variable bounds, `jweight`, `bindAll`, `evalArgs`) -/

private theorem maxArgsVar_foldl_mono : ∀ (xs : List Arg) (u v : Nat), u ≤ v →
    xs.foldl (fun m y => max m (maxArgVar y)) u ≤ xs.foldl (fun m y => max m (maxArgVar y)) v
  | [], _, _, huv => huv
  | _ :: ys, _, _, huv => maxArgsVar_foldl_mono ys _ _
      (Nat.max_le.mpr ⟨Nat.le_trans huv (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

private theorem maxArgsVar_le_foldl : ∀ (as : List Arg) (init : Nat),
    init ≤ as.foldl (fun m a => max m (maxArgVar a)) init
  | [], _ => Nat.le_refl _
  | a :: as, init =>
    Nat.le_trans (Nat.le_max_left init (maxArgVar a)) (maxArgsVar_le_foldl as _)

private theorem maxArgVar_cons_le {a : Arg} {as : List Arg} {base : Nat}
    (h : maxArgsVar (a :: as) ≤ base) : maxArgVar a ≤ base ∧ maxArgsVar as ≤ base := by
  simp only [maxArgsVar, List.foldl_cons] at h ⊢
  refine ⟨Nat.le_trans (Nat.le_trans (Nat.le_max_right 0 _) (maxArgsVar_le_foldl as _)) h,
    Nat.le_trans (maxArgsVar_foldl_mono as 0 (max 0 (maxArgVar a)) (Nat.zero_le _)) h⟩

private theorem maxListVar_foldl_mono : ∀ (xs : List Var) (u v : Nat), u ≤ v →
    xs.foldl (fun m y => max m (y + 1)) u ≤ xs.foldl (fun m y => max m (y + 1)) v
  | [], _, _, huv => huv
  | _ :: ys, _, _, huv => maxListVar_foldl_mono ys _ _
      (Nat.max_le.mpr ⟨Nat.le_trans huv (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)

private theorem maxListVar_le_foldl : ∀ (xs : List Var) (init : Nat),
    init ≤ xs.foldl (fun m x => max m (x + 1)) init
  | [], _ => Nat.le_refl _
  | x :: xs, init =>
    Nat.le_trans (Nat.le_max_left init (x + 1)) (maxListVar_le_foldl xs _)

private theorem maxListVar_cons_le {x : Var} {xs : List Var} {base : Nat}
    (h : maxListVar (x :: xs) ≤ base) : x < base ∧ maxListVar xs ≤ base := by
  simp only [maxListVar, List.foldl_cons] at h ⊢
  have hx : x + 1 ≤ base :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right 0 _) (maxListVar_le_foldl xs _)) h
  exact ⟨Nat.lt_of_succ_le hx,
    Nat.le_trans (maxListVar_foldl_mono xs 0 (max 0 (x + 1)) (Nat.zero_le _)) h⟩

private theorem jweight_after_eq (e : JEntry) (rest : List JEntry) :
    jweight (e.after rest) = jweight rest := by
  unfold JEntry.after
  cases e.isRec <;> simp [jweight, JEntry.weight]

private theorem lookupJ_jweight_le (j : JoinId) : ∀ {J : List JEntry} {e : JEntry} {rest : List JEntry},
    lookupJ j J = some (e, rest) → e.weight + jweight rest ≤ jweight J
  | [], _, _, h => by cases h
  | e' :: rest', e, rest, h => by
    simp only [lookupJ] at h
    split at h
    · cases h; simp [jweight]
    · have ih := lookupJ_jweight_le j h
      simp only [jweight]; omega

private theorem evalArgs_append (ρ : Env) :
    ∀ (as bs : List Arg) (ws₁ ws₂ : List Val),
      Fir.evalArgs ρ as = some ws₁ → Fir.evalArgs ρ bs = some ws₂ →
      Fir.evalArgs ρ (as ++ bs) = some (ws₁ ++ ws₂)
  | [], bs, ws₁, ws₂, h1, h2 => by
    simp only [Fir.evalArgs, Option.some.injEq] at h1
    subst h1; simpa using h2
  | a :: as, bs, ws₁, ws₂, h1, h2 => by
    simp only [Fir.evalArgs] at h1
    cases ha : a.eval ρ with
    | none => simp [ha] at h1
    | some w =>
      cases has : Fir.evalArgs ρ as with
      | none => simp [ha, has] at h1
      | some ws₁' =>
        simp only [ha, has, Option.some.injEq] at h1
        subst h1
        simp only [List.cons_append, Fir.evalArgs, ha, evalArgs_append ρ as bs ws₁' ws₂ has h2]

private theorem bindAll_append :
    ∀ (ρ : Env) (ps₁ ps₂ : List Var) (ws₁ ws₂ : List Val),
      ws₁.length = ps₁.length →
      Fir.bindAll ρ (ps₁ ++ ps₂) (ws₁ ++ ws₂) = Fir.bindAll (Fir.bindAll ρ ps₁ ws₁) ps₂ ws₂
  | ρ, [], _, [], _, _ => rfl
  | _, [], _, _ :: _, _, h => by simp at h
  | _, _ :: _, _, [], _, h => by simp at h
  | ρ, p :: ps₁, ps₂, w :: ws₁, ws₂, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.cons_append, Fir.bindAll]
    exact bindAll_append (ρ.insert p w) ps₁ ps₂ ws₁ ws₂ h

private theorem bindAll_get?_not_mem :
    ∀ (ρ : Env) (ps : List Var) (ws : List Val) (c : Var),
      ps.contains c = false → (Fir.bindAll ρ ps ws).get? c = ρ.get? c
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | ρ, p :: ps, w :: ws, c, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [Fir.bindAll]
    rw [bindAll_get?_not_mem (ρ.insert p w) ps ws c h.2]
    exact Src.NatMap.get?_insert_ne ρ w h.1

/-! ## Part 1: Soundness of `promoteJoinCaps` -/

section PromoteProof

private theorem natMap_get?_erase {α : Type} (m : Src.NatMap α) (k k' : Nat) :
    (m.erase k).get? k' = if k' = k then none else m.get? k' :=
  Src.NatMap.get?_setF (k + 1) m k none k' (Nat.lt_succ_self k)

private theorem natMap_get?_erase_self {α : Type} (m : Src.NatMap α) (k : Nat) :
    (m.erase k).get? k = none := by
  simp [natMap_get?_erase]

private theorem natMap_get?_erase_ne {α : Type} (m : Src.NatMap α) {k k' : Nat} (h : k' ≠ k) :
    (m.erase k).get? k' = m.get? k' := by
  simp [natMap_get?_erase, h]

private theorem mem_of_mem_take {α : Type} :
    ∀ {n : Nat} {xs : List α} {x : α}, x ∈ xs.take n → x ∈ xs
  | 0, _, _, h => by simp at h
  | _ + 1, [], _, h => by simp at h
  | _ + 1, a :: rest, x, h => by
    simp only [List.take_succ_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_of_mem_take h)

private def SubstBound (base next : Nat) (subst : Src.NatMap Var) : Prop :=
  ∀ x y, subst.get? x = some y → x < base ∧ base ≤ y ∧ y < next

private theorem SubstBound.leaf (base next : Nat) : SubstBound base next .leaf := by
  intro x y h; simp [Src.NatMap.get?] at h

private theorem SubstBound.mono {base n₁ n₂ : Nat} {subst : Src.NatMap Var}
    (hle : n₁ ≤ n₂) (h : SubstBound base n₁ subst) : SubstBound base n₂ subst := by
  intro x y hxy
  obtain ⟨h1, h2, h3⟩ := h x y hxy
  exact ⟨h1, h2, Nat.lt_of_lt_of_le h3 hle⟩

private theorem SubstBound.erase {base next : Nat} {subst : Src.NatMap Var}
    (h : SubstBound base next subst) (z : Var) : SubstBound base next (subst.erase z) := by
  intro x y hxy
  by_cases he : x = z
  · subst he; rw [natMap_get?_erase_self] at hxy; cases hxy
  · rw [natMap_get?_erase_ne _ he] at hxy; exact h x y hxy

private theorem SubstBound.eraseList {base next : Nat} :
    ∀ (ps : List Var) (subst : Src.NatMap Var),
      SubstBound base next subst → SubstBound base next (ps.foldl (fun m p => m.erase p) subst)
  | [], _, h => h
  | p :: ps, subst, h => SubstBound.eraseList ps (subst.erase p) (h.erase p)

private theorem SubstBound.insert_fresh {base next : Nat} {subst : Src.NatMap Var}
    (h : SubstBound base next subst) {c c' : Var} (hc : c < base) (h1 : base ≤ c') (h2 : c' < next) :
    SubstBound base next (subst.insert c c') := by
  intro x y hxy
  by_cases he : x = c
  · subst he; rw [Src.NatMap.get?_insert_self] at hxy; cases hxy; exact ⟨hc, h1, h2⟩
  · rw [Src.NatMap.get?_insert_ne _ _ he] at hxy; exact h x y hxy

private def EnvRel (base : Nat) (subst : Src.NatMap Var) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x, x < base → ρ₂.get? (substVar subst x) = ρ₁.get? x

private theorem EnvRel.refl (base : Nat) (ρ : Env) : EnvRel base .leaf ρ ρ := by
  intro x _; simp [substVar, Src.NatMap.getD, Src.NatMap.get?]

private theorem EnvRel.insert_both {base next : Nat} {subst : Src.NatMap Var} {ρ₁ ρ₂ : Env}
    (hsb : SubstBound base next subst) (h : EnvRel base subst ρ₁ ρ₂)
    {x : Var} (hx : x < base) (w : Val) :
    EnvRel base (subst.erase x) (ρ₁.insert x w) (ρ₂.insert x w) := by
  intro y hy
  by_cases he : y = x
  · subst he
    simp only [substVar, Src.NatMap.getD, natMap_get?_erase_self, Option.getD_none, Src.NatMap.get?_insert_self]
  · simp only [substVar, Src.NatMap.getD, natMap_get?_erase_ne _ he]
    rw [Src.NatMap.get?_insert_ne _ _ he]
    cases hs : subst.get? y with
    | none =>
      simp only [Option.getD_none]
      rw [Src.NatMap.get?_insert_ne _ _ he]
      have h0 := h y hy
      simp only [substVar, Src.NatMap.getD, hs, Option.getD_none] at h0
      exact h0
    | some z =>
      simp only [Option.getD_some]
      have ⟨_, hzb, _⟩ := hsb y z hs
      have hne : z ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hx hzb)
      rw [Src.NatMap.get?_insert_ne _ _ hne]
      have h0 := h y hy
      simp only [substVar, Src.NatMap.getD, hs, Option.getD_some] at h0
      exact h0

private theorem EnvRel.bindAll {base next : Nat} :
    ∀ (ps : List Var) (ws : List Val) (subst : Src.NatMap Var) (ρ₁ ρ₂ : Env),
      SubstBound base next subst → EnvRel base subst ρ₁ ρ₂ →
      maxListVar ps ≤ base → ws.length = ps.length →
      EnvRel base (ps.foldl (fun m p => m.erase p) subst) (Fir.bindAll ρ₁ ps ws) (Fir.bindAll ρ₂ ps ws)
  | [], [], _, _, _, _, h, _, _ => h
  | [], _ :: _, _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, hl => by simp at hl
  | p :: ps, w :: ws, subst, ρ₁, ρ₂, hsb, h, hps, hl => by
    obtain ⟨hp, hrest⟩ := maxListVar_cons_le hps
    simp only [List.length_cons, Nat.succ.injEq] at hl
    simp only [List.foldl_cons, Fir.bindAll]
    exact EnvRel.bindAll ps ws (subst.erase p) (ρ₁.insert p w) (ρ₂.insert p w)
      (hsb.erase p) (h.insert_both hsb hp w) hrest hl

private theorem EnvRel.insert_fresh_pair {base next : Nat} {subst : Src.NatMap Var} {ρ₁ ρ₂ : Env}
    (hsb : SubstBound base next subst) (h : EnvRel base subst ρ₁ ρ₂)
    (hbn : base ≤ next) {c c' : Var} {w : Val} (hc' : next ≤ c') (hval : ρ₁.get? c = some w) :
    EnvRel base (subst.insert c c') ρ₁ (ρ₂.insert c' w) := by
  intro y hy
  by_cases he : y = c
  · subst he
    simp only [substVar, Src.NatMap.getD, Src.NatMap.get?_insert_self, Option.getD_some, hval]
  · simp only [substVar, Src.NatMap.getD, Src.NatMap.get?_insert_ne _ _ he]
    cases hs : subst.get? y with
    | none =>
      simp only [Option.getD_none]
      have hne : y ≠ c' := Nat.ne_of_lt (Nat.lt_of_lt_of_le hy (Nat.le_trans hbn hc'))
      rw [Src.NatMap.get?_insert_ne _ _ hne]
      have h0 := h y hy
      simp only [substVar, Src.NatMap.getD, hs, Option.getD_none] at h0
      exact h0
    | some z =>
      simp only [Option.getD_some]
      have ⟨_, _, hzn⟩ := hsb y z hs
      have hne : z ≠ c' := Nat.ne_of_lt (Nat.lt_of_lt_of_le hzn hc')
      rw [Src.NatMap.get?_insert_ne _ _ hne]
      have h0 := h y hy
      simp only [substVar, Src.NatMap.getD, hs, Option.getD_some] at h0
      exact h0

private theorem EnvRel.evalArg {base : Nat} {subst : Src.NatMap Var} {ρ₁ ρ₂ : Env}
    (h : EnvRel base subst ρ₁ ρ₂) {a : Arg} (hb : maxArgVar a ≤ base) :
    (substArg subst a).eval ρ₂ = a.eval ρ₁ := by
  cases a with
  | var x =>
    simp only [maxArgVar] at hb
    exact h x (by omega)
  | lit _ | erased => rfl

private theorem EnvRel.evalArgs {base : Nat} {subst : Src.NatMap Var} {ρ₁ ρ₂ : Env}
    (h : EnvRel base subst ρ₁ ρ₂) :
    ∀ {as : List Arg}, maxArgsVar as ≤ base →
      Fir.evalArgs ρ₂ (as.map (substArg subst)) = Fir.evalArgs ρ₁ as
  | [], _ => rfl
  | a :: as, hb => by
    obtain ⟨ha, has⟩ := maxArgVar_cons_le hb
    simp only [List.map_cons, Fir.evalArgs, h.evalArg ha, h.evalArgs has]

private theorem EnvRel.evalRhs {P P' : Program} {base : Nat} {subst : Src.NatMap Var} {ρ₁ ρ₂ : Env}
    (hct : P'.ctors = P.ctors) (hkn : P'.known = P.known)
    (h : EnvRel base subst ρ₁ ρ₂) {r : Rhs} (hb : maxRhsVar r ≤ base) :
    Fir.evalRhs P' ρ₂ (substRhs subst r) = Fir.evalRhs P ρ₁ r := by
  cases r with
  | arg a => simp only [substRhs, Fir.evalRhs, h.evalArg hb]
  | ctor c as => simp only [substRhs, Fir.evalRhs, h.evalArgs hb]
  | proj x ck i =>
    simp only [maxRhsVar] at hb
    simp only [substRhs, Fir.evalRhs, hkn, h x (by omega)]
  | prim op as =>
    simp only [substRhs, Fir.evalRhs, h.evalArgs hb]
    cases Fir.evalArgs ρ₁ as with
    | none => rfl
    | some ws => simp [Fir.primResult, Fir.boolVal, Program.ctorInfo?, hct, hkn]
  | call _ _ => rfl

private def DefinedOk (defined : Src.NatSet) (ρ : Env) : Prop :=
  ∀ x, defined.contains x = true → ∃ w, ρ.get? x = some w

private theorem DefinedOk.leaf (ρ : Env) : DefinedOk .leaf ρ := by
  intro x h; simp [Src.NatMap.contains, Src.NatMap.get?] at h

private theorem DefinedOk.insert {defined : Src.NatSet} {ρ : Env}
    (h : DefinedOk defined ρ) (x : Var) (w : Val) :
    DefinedOk (Src.NatSet.insert defined x) (ρ.insert x w) := by
  intro y hy
  by_cases he : y = x
  · subst he; exact ⟨w, by simp [Src.NatMap.get?_insert_self]⟩
  · simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ he] at hy
    rw [Src.NatMap.get?_insert_ne _ _ he]
    exact h y hy

private theorem DefinedOk.bindAll :
    ∀ (ps : List Var) (ws : List Val) (defined : Src.NatSet) (ρ : Env),
      DefinedOk defined ρ → ws.length = ps.length →
      DefinedOk (ps.foldl (fun s p => Src.NatSet.insert s p) defined) (Fir.bindAll ρ ps ws)
  | [], [], _, _, h, _ => h
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl
  | p :: ps, w :: ws, defined, ρ, h, hl => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    simp only [List.foldl_cons, Fir.bindAll]
    exact DefinedOk.bindAll ps ws (Src.NatSet.insert defined p) (ρ.insert p w) (h.insert p w) hl

private theorem DefinedOk.bindAll_params :
    ∀ (ps : List (Var × Rep)) (ws : List Val) (defined : Src.NatSet) (ρ : Env),
      DefinedOk defined ρ → ws.length = ps.length →
      DefinedOk (ps.foldl (fun s (p, _) => Src.NatSet.insert s p) defined) (Fir.bindAll ρ (ps.map (·.1)) ws)
  | [], [], _, _, h, _ => h
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl
  | (p, _) :: ps, w :: ws, defined, ρ, h, hl => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    simp only [List.foldl_cons, List.map_cons, Fir.bindAll]
    exact DefinedOk.bindAll_params ps ws (Src.NatSet.insert defined p) (ρ.insert p w) (h.insert p w) hl

private theorem allocFresh_next_le :
    ∀ (next : Nat) (caps : List Var), next ≤ (allocFresh next caps).2
  | next, [] => Nat.le_refl next
  | next, _ :: rest => Nat.le_trans (Nat.le_succ next) (allocFresh_next_le (next + 1) rest)

private theorem allocFresh_length :
    ∀ (next : Nat) (caps : List Var), (allocFresh next caps).1.length = caps.length
  | _, [] => rfl
  | next, _ :: rest => by simp only [allocFresh, List.length_cons, allocFresh_length (next + 1) rest]

private theorem allocFresh_bind_step {base : Nat} :
    ∀ (caps : List Var) (next : Nat) (subst substK : Src.NatMap Var) (ρ₁ ρ₁e ρ₂ ρ₂k : Env),
      base ≤ next →
      SubstBound base next subst →
      EnvRel base subst ρ₁ ρ₂ →
      EnvRel base substK ρ₁e ρ₂k →
      (∀ c ∈ caps, c < base ∧ (∃ w, ρ₁.get? c = some w) ∧ ρ₁.get? c = ρ₁e.get? c) →
      ∃ wsCaps,
        wsCaps.length = caps.length ∧
        Fir.evalArgs ρ₂k (caps.map fun c => .var (substVar substK c)) = some wsCaps ∧
        SubstBound base (allocFresh next caps).2
          ((allocFresh next caps).1.foldl (fun m (c, c') => m.insert c c') subst) ∧
        EnvRel base ((allocFresh next caps).1.foldl (fun m (c, c') => m.insert c c') subst)
          ρ₁ (Fir.bindAll ρ₂ ((allocFresh next caps).1.map (·.2)) wsCaps)
  | [], next, subst, _, _, _, _, _, _, hsb, hrel, _, _ =>
    ⟨[], rfl, rfl, hsb, hrel⟩
  | c :: rest, next, subst, substK, ρ₁, ρ₁e, ρ₂, ρ₂k, hbn, hsb, hrel, hrelK, hcaps => by
    have hc := hcaps c (List.mem_cons_self ..)
    obtain ⟨hclt, ⟨w, hw⟩, hceq⟩ := hc
    have hwK : ρ₂k.get? (substVar substK c) = some w := by
      rw [hrelK c hclt, ← hceq, hw]
    have hsb1 : SubstBound base (next + 1) (subst.insert c next) :=
      (hsb.mono (Nat.le_succ next)).insert_fresh hclt hbn (Nat.lt_succ_self next)
    have hrel1 : EnvRel base (subst.insert c next) ρ₁ (ρ₂.insert next w) :=
      hrel.insert_fresh_pair hsb hbn (Nat.le_refl next) hw
    have hrest : ∀ c' ∈ rest, c' < base ∧ (∃ w', ρ₁.get? c' = some w') ∧ ρ₁.get? c' = ρ₁e.get? c' :=
      fun c' hm => hcaps c' (List.mem_cons_of_mem c hm)
    obtain ⟨wsRest, hlenR, hevR, hsbR, hrelR⟩ :=
      allocFresh_bind_step rest (next + 1) (subst.insert c next) substK ρ₁ ρ₁e (ρ₂.insert next w) ρ₂k
        (Nat.le_succ_of_le hbn) hsb1 hrel1 hrelK hrest
    refine ⟨w :: wsRest, by simp [hlenR], ?_, ?_, ?_⟩
    · simp only [List.map_cons, Fir.evalArgs, Arg.eval, hwK, hevR]
    · simpa only [allocFresh, List.foldl_cons] using hsbR
    · simpa only [allocFresh, List.foldl_cons, List.map_cons, Fir.bindAll] using hrelR

private theorem promoteCode_next_le (base : Nat) (muts : Src.NatMap (List Bool)) :
    ∀ (c : Code) (jMut : Src.NatMap (List Bool)) (defined : Src.NatSet)
      (subst : Src.NatMap Var) (jExtra : Src.NatMap (List Var)) (next : Nat),
      next ≤ (promoteCode base muts jMut defined subst jExtra next c).2
  | .bind _ _ k, jMut, defined, subst, jExtra, next =>
    promoteCode_next_le base muts k jMut _ _ jExtra next
  | .jp j ps rec b k, jMut, defined, subst, jExtra, next => by
    simp only [promoteCode]
    cases rec with
    | true =>
      simp only [↓reduceIte]
      have hb := promoteCode_next_le base muts b (jMut.erase j)
        (ps.foldl (fun s p => Src.NatSet.insert s p) defined)
        (ps.foldl (fun m p => m.erase p) subst) (jExtra.insert j []) next
      exact Nat.le_trans hb (promoteCode_next_le base muts k _ defined subst (jExtra.insert j []) _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let mb := mutVarsCode muts (jMut.erase j) b
      let mask := ps.map fun p => mb.contains p
      let jMutK := if mask.any id then jMut.insert j mask else jMut.erase j
      let caps := ((natSetToList (ps.foldl (fun s p => s.erase p) mb)).filter fun c =>
        decide (c < base) && defined.contains c && !ps.contains c && notShadowed c k).take 8
      have ha := allocFresh_next_le next caps
      have hb := promoteCode_next_le base muts b (jMut.erase j)
        (ps.foldl (fun s p => Src.NatSet.insert s p) defined)
        ((allocFresh next caps).1.foldl (fun m (c, c') => m.insert c c')
          (ps.foldl (fun m p => m.erase p) subst))
        jExtra (allocFresh next caps).2
      have hk := promoteCode_next_le base muts k jMutK defined subst (jExtra.insert j caps)
        (promoteCode base muts (jMut.erase j)
          (ps.foldl (fun s p => Src.NatSet.insert s p) defined)
          ((allocFresh next caps).1.foldl (fun m (c, c') => m.insert c c')
            (ps.foldl (fun m p => m.erase p) subst))
          jExtra (allocFresh next caps).2 b).2
      exact Nat.le_trans ha (Nat.le_trans hb hk)
  | .jmp .., _, _, _, _, next => Nat.le_refl next
  | .case _ alts d, jMut, defined, subst, jExtra, next => by
    simp only [promoteCode]
    have ha := promoteAlts_next_le base muts alts jMut defined subst jExtra next
    exact Nat.le_trans ha (promoteOpt_next_le base muts d jMut defined subst jExtra _)
  | .ret _, _, _, _, _, next => Nat.le_refl next
  | .tcall .., _, _, _, _, next => Nat.le_refl next
  | .trap, _, _, _, _, next => Nat.le_refl next
where
  promoteAlts_next_le (base : Nat) (muts : Src.NatMap (List Bool)) :
      ∀ (alts : List Alt) (jMut : Src.NatMap (List Bool)) (defined : Src.NatSet)
        (subst : Src.NatMap Var) (jExtra : Src.NatMap (List Var)) (next : Nat),
        next ≤ (promoteAlts base muts jMut defined subst jExtra next alts).2
    | [], _, _, _, _, next => Nat.le_refl next
    | .mk _ b :: rest, jMut, defined, subst, jExtra, next => by
      simp only [promoteAlts]
      have hb := promoteCode_next_le base muts b jMut defined subst jExtra next
      exact Nat.le_trans hb (promoteAlts_next_le base muts rest jMut defined subst jExtra _)
  promoteOpt_next_le (base : Nat) (muts : Src.NatMap (List Bool)) :
      ∀ (d : Option Code) (jMut : Src.NatMap (List Bool)) (defined : Src.NatSet)
        (subst : Src.NatMap Var) (jExtra : Src.NatMap (List Var)) (next : Nat),
        next ≤ (promoteOpt base muts jMut defined subst jExtra next d).2
    | none, _, _, _, _, next => Nat.le_refl next
    | some c, jMut, defined, subst, jExtra, next =>
      promoteCode_next_le base muts c jMut defined subst jExtra next

private def lookupExtra (j : JoinId) : List (JoinId × List Var) → List Var
  | [] => []
  | (j', cs) :: rest => if j' == j then cs else lookupExtra j rest

private def JExtraMatches (jExtra : Src.NatMap (List Var)) (extras : List (JoinId × List Var)) : Prop :=
  ∀ j, jExtra.getD j [] = lookupExtra j extras

private theorem JExtraMatches.nil : JExtraMatches .leaf [] := by
  intro j; simp [Src.NatMap.getD, Src.NatMap.get?, lookupExtra]

private theorem JExtraMatches.cons {jExtra : Src.NatMap (List Var)} {extras : List (JoinId × List Var)}
    (h : JExtraMatches jExtra extras) (j : JoinId) (cs : List Var) :
    JExtraMatches (jExtra.insert j cs) ((j, cs) :: extras) := by
  intro j'
  by_cases he : j = j'
  · subst he; simp [Src.NatMap.getD, Src.NatMap.get?_insert_self, lookupExtra]
  · simp only [Src.NatMap.getD, Src.NatMap.get?_insert_ne _ _ (Ne.symm he), lookupExtra,
      beq_iff_eq, he, ↓reduceIte]
    exact h j'

private inductive ActiveExtras : List JEntry → List (JoinId × List Var) → Env → Code → Prop where
  | nil {ρ c} : ActiveExtras [] [] ρ c
  | cons {e₁ : JEntry} {rest₁ : List JEntry} {j : JoinId} {caps : List Var}
      {restEx : List (JoinId × List Var)} {ρ : Env} {c : Code}
      (heq : j = e₁.id)
      (hcap : ∀ x ∈ caps, e₁.env.get? x = ρ.get? x ∧ notShadowed x c = true)
      (htail : ActiveExtras rest₁ restEx ρ c) :
      ActiveExtras (e₁ :: rest₁) ((j, caps) :: restEx) ρ c

private inductive StackBodyExtras :
    List JEntry → List (JoinId × List Var) → Env → List Var → Code → Prop where
  | nil {ρ ps b} : StackBodyExtras [] [] ρ ps b
  | cons {e₁ : JEntry} {rest₁ : List JEntry} {j : JoinId} {caps : List Var}
      {restEx : List (JoinId × List Var)} {ρ : Env} {ps : List Var} {b : Code}
      (heq : j = e₁.id)
      (hcap : ∀ x ∈ caps, e₁.env.get? x = ρ.get? x ∧ ps.contains x = false ∧ notShadowed x b = true)
      (htail : StackBodyExtras rest₁ restEx ρ ps b) :
      StackBodyExtras (e₁ :: rest₁) ((j, caps) :: restEx) ρ ps b

private theorem ActiveExtras.step_bind {x : Var} {r : Rhs} {k : Code} (w : Val) :
    ∀ {J₁ : List JEntry} {extras : List (JoinId × List Var)} {ρ : Env},
      ActiveExtras J₁ extras ρ (.bind x r k) →
      ActiveExtras J₁ extras (ρ.insert x w) k
  | _, _, _, .nil => .nil
  | _, _, _, .cons heq hcap htail => by
    refine .cons heq (fun c hc => ?_) (ActiveExtras.step_bind w htail)
    have ⟨henv, hns⟩ := hcap c hc
    simp only [notShadowed, Bool.and_eq_true, bne_iff_ne] at hns
    exact ⟨by rw [Src.NatMap.get?_insert_ne _ _ (Ne.symm hns.1), henv], hns.2⟩

private theorem ActiveExtras.step_jp_k {j : JoinId} {ps : List Var} {rec : Bool} {b k : Code} :
    ∀ {J₁ : List JEntry} {extras : List (JoinId × List Var)} {ρ : Env},
      ActiveExtras J₁ extras ρ (.jp j ps rec b k) →
      ActiveExtras J₁ extras ρ k
  | _, _, _, .nil => .nil
  | _, _, _, .cons heq hcap htail => by
    refine .cons heq (fun c hc => ?_) (ActiveExtras.step_jp_k htail)
    have ⟨henv, hns⟩ := hcap c hc
    simp only [notShadowed, Bool.and_eq_true] at hns
    exact ⟨henv, hns.2⟩

private theorem ActiveExtras.toStackBody {j : JoinId} {ps : List Var} {rec : Bool} {b k : Code} :
    ∀ {J₁ : List JEntry} {extras : List (JoinId × List Var)} {ρ : Env},
      ActiveExtras J₁ extras ρ (.jp j ps rec b k) →
      StackBodyExtras J₁ extras ρ ps b
  | _, _, _, .nil => .nil
  | _, _, _, .cons heq hcap htail => by
    refine .cons heq (fun c hc => ?_) (ActiveExtras.toStackBody htail)
    have ⟨henv, hns⟩ := hcap c hc
    simp only [notShadowed, Bool.and_eq_true, Bool.not_eq_true'] at hns
    exact ⟨henv, hns.1.1, hns.1.2⟩

private theorem StackBodyExtras.toActive {ps : List Var} {ws : List Val} {b : Code} :
    ∀ {J₁ : List JEntry} {extras : List (JoinId × List Var)} {ρ : Env},
      StackBodyExtras J₁ extras ρ ps b →
      ActiveExtras J₁ extras (Fir.bindAll ρ ps ws) b
  | _, _, _, .nil => .nil
  | _, _, _, .cons heq hcap htail => by
    refine .cons heq (fun c hc => ?_) (StackBodyExtras.toActive htail)
    have ⟨henv, hnot, hns⟩ := hcap c hc
    exact ⟨by rw [bindAll_get?_not_mem _ ps ws c hnot, henv], hns⟩

private theorem ActiveExtras.step_case_dflt {s : Var} {alts : List Alt} {dc : Code} :
    ∀ {J₁ : List JEntry} {extras : List (JoinId × List Var)} {ρ : Env},
      ActiveExtras J₁ extras ρ (.case s alts (some dc)) →
      ActiveExtras J₁ extras ρ dc
  | _, _, _, .nil => .nil
  | _, _, _, .cons heq hcap htail => by
    refine .cons heq (fun c hc => ?_) (ActiveExtras.step_case_dflt htail)
    have ⟨henv, hns⟩ := hcap c hc
    simp only [notShadowed, notShadowedOpt, Bool.and_eq_true] at hns
    exact ⟨henv, hns.2⟩

private theorem ActiveExtras.step_case_arm {s : Var} {key : Key.CtorKey} {b : Code}
    {rest : List Alt} {d : Option Code} :
    ∀ {J₁ : List JEntry} {extras : List (JoinId × List Var)} {ρ : Env},
      ActiveExtras J₁ extras ρ (.case s (.mk key b :: rest) d) →
      ActiveExtras J₁ extras ρ b ∧ ActiveExtras J₁ extras ρ (.case s rest d)
  | _, _, _, .nil => ⟨.nil, .nil⟩
  | _, _, _, .cons heq hcap htail => by
    have ih := ActiveExtras.step_case_arm htail
    refine ⟨.cons heq (fun c hc => ?_) ih.1, .cons heq (fun c hc => ?_) ih.2⟩
    · have ⟨henv, hns⟩ := hcap c hc
      simp only [notShadowed, notShadowedAlts, Bool.and_eq_true] at hns
      exact ⟨henv, hns.1.1⟩
    · have ⟨henv, hns⟩ := hcap c hc
      simp only [notShadowed, notShadowedAlts, Bool.and_eq_true] at hns
      exact ⟨henv, by simp [notShadowed, hns.1.2, hns.2]⟩

private inductive PromoteStackRel (base : Nat) (muts : Src.NatMap (List Bool)) :
    List JEntry → List JEntry → List (JoinId × List Var) → Prop where
  | nil : PromoteStackRel base muts [] [] []
  | cons {e₁ e₂ : JEntry} {rest₁ rest₂ : List JEntry} {restEx : List (JoinId × List Var)}
      {jMut : Src.NatMap (List Bool)} {defined : Src.NatSet}
      {subst : Src.NatMap Var} {jExtra : Src.NatMap (List Var)}
      {next : Nat} {caps : List Var}
      (hid : e₂.id = e₁.id)
      (hisRec : e₂.isRec = e₁.isRec)
      (hcharged : e₂.charged = e₁.charged)
      (hrecCaps : e₁.isRec = true → caps = [])
      (hbn : base ≤ next)
      (hmaxB : maxCodeVar e₁.body ≤ base)
      (hmaxP : maxListVar e₁.params ≤ base)
      (hsb : SubstBound base next subst)
      (henv : EnvRel base subst e₁.env e₂.env)
      (hdef : DefinedOk defined e₁.env)
      (hje : JExtraMatches jExtra restEx)
      (hcaps : ∀ c ∈ caps, c < base ∧ defined.contains c = true ∧ e₁.params.contains c = false)
      (hparams : e₂.params = e₁.params ++ (allocFresh next caps).1.map (·.2))
      (hbody : e₂.body =
        (promoteCode base muts jMut
          (e₁.params.foldl (fun s p => Src.NatSet.insert s p) defined)
          ((allocFresh next caps).1.foldl (fun m (c, c') => m.insert c c')
            (e₁.params.foldl (fun m p => m.erase p) subst))
          (if e₁.isRec then jExtra.insert e₁.id [] else jExtra)
          (allocFresh next caps).2 e₁.body).1)
      (hsbe : StackBodyExtras rest₁ restEx e₁.env e₁.params e₁.body)
      (htail : PromoteStackRel base muts rest₁ rest₂ restEx) :
      PromoteStackRel base muts (e₁ :: rest₁) (e₂ :: rest₂) ((e₁.id, caps) :: restEx)

private theorem PromoteStackRel.lookup {base : Nat} {muts : Src.NatMap (List Bool)}
    {J₁ J₂ : List JEntry} {extras : List (JoinId × List Var)} {ρ₁ : Env} {c : Code}
    (hJ : PromoteStackRel base muts J₁ J₂ extras)
    (hA : ActiveExtras J₁ extras ρ₁ c)
    (j : JoinId) :
    match lookupJ j J₁, lookupJ j J₂ with
    | none, none => True
    | some (e₁, rest₁), some (e₂, rest₂) =>
      ∃ restEx jMut defined subst jExtra next caps,
        lookupExtra j extras = caps ∧
        e₂.id = e₁.id ∧ e₂.isRec = e₁.isRec ∧ e₂.charged = e₁.charged ∧
        (e₁.isRec = true → caps = []) ∧
        base ≤ next ∧ maxCodeVar e₁.body ≤ base ∧ maxListVar e₁.params ≤ base ∧
        SubstBound base next subst ∧ EnvRel base subst e₁.env e₂.env ∧
        DefinedOk defined e₁.env ∧ JExtraMatches jExtra restEx ∧
        (∀ x ∈ caps, x < base ∧ defined.contains x = true ∧ e₁.params.contains x = false ∧
          e₁.env.get? x = ρ₁.get? x) ∧
        e₂.params = e₁.params ++ (allocFresh next caps).1.map (·.2) ∧
        e₂.body =
          (promoteCode base muts jMut
            (e₁.params.foldl (fun s p => Src.NatSet.insert s p) defined)
            ((allocFresh next caps).1.foldl (fun m (c, c') => m.insert c c')
              (e₁.params.foldl (fun m p => m.erase p) subst))
            (if e₁.isRec then jExtra.insert e₁.id [] else jExtra)
            (allocFresh next caps).2 e₁.body).1 ∧
        StackBodyExtras rest₁ restEx e₁.env e₁.params e₁.body ∧
        PromoteStackRel base muts rest₁ rest₂ restEx
    | _, _ => False := by
  induction hJ with
  | nil => trivial
  | @cons e₁ e₂ rest₁ rest₂ restEx jMut defined subst jExtra next caps
      hid hisRec hcharged hrecCaps hbn hmaxB hmaxP hsb henv hdef hje hcaps
      hparams hbody hsbe htail ih =>
    cases hA with
    | cons _ hcapA htailA =>
      simp only [lookupJ, lookupExtra, hid]
      by_cases h : e₁.id = j
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨restEx, jMut, defined, subst, jExtra, next, caps, rfl,
          hid, hisRec, hcharged, hrecCaps, hbn, hmaxB, hmaxP, hsb, henv, hdef, hje, ?_,
          hparams, hbody, hsbe, htail⟩
        intro x hx
        obtain ⟨h1, h2, h3⟩ := hcaps x hx
        exact ⟨h1, h2, h3, (hcapA x hx).1⟩
      · simp only [h, beq_iff_eq, ↓reduceIte]
        exact ih htailA

private theorem eval_promote_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (promoteJoinCaps P) k g vs))
    (hSmaller : ∀ k0, k0 < k → ∀ base jMut defined subst jExtra next ρ₁ ρ₂ J₁ J₂ extras c,
      base ≤ next → maxCodeVar c ≤ base → SubstBound base next subst →
      EnvRel base subst ρ₁ ρ₂ → DefinedOk defined ρ₁ → JExtraMatches jExtra extras →
      ActiveExtras J₁ extras ρ₁ c → PromoteStackRel base (programAllMutMasks P) J₁ J₂ extras →
      Result.Refines Eq (eval P k0 ρ₁ J₁ c)
        (eval (promoteJoinCaps P) k0 ρ₂ J₂
          (promoteCode base (programAllMutMasks P) jMut defined subst jExtra next c).1)) :
    ∀ (m : Nat) (base : Nat) (jMut : Src.NatMap (List Bool)) (defined : Src.NatSet)
      (subst : Src.NatMap Var) (jExtra : Src.NatMap (List Var)) (next : Nat)
      (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (extras : List (JoinId × List Var)),
      c.size + jweight J₁ ≤ m → base ≤ next → maxCodeVar c ≤ base →
      SubstBound base next subst → EnvRel base subst ρ₁ ρ₂ →
      DefinedOk defined ρ₁ → JExtraMatches jExtra extras →
      ActiveExtras J₁ extras ρ₁ c → PromoteStackRel base (programAllMutMasks P) J₁ J₂ extras →
      Result.Refines Eq (eval P k ρ₁ J₁ c)
        (eval (promoteJoinCaps P) k ρ₂ J₂
          (promoteCode base (programAllMutMasks P) jMut defined subst jExtra next c).1) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _ _ c _ _ _ _ _ hm
    have := Code.size_pos c; omega
  | succ m ih =>
    intro base jMut defined subst jExtra next c ρ₁ ρ₂ J₁ J₂ extras hm hbn hmax hsb henv hdef hje hA hJ
    match c with
    | .ret a =>
      simp only [promoteCode]
      rw [Fir.eval_ret, Fir.eval_ret, henv.evalArg hmax]
      cases a.eval ρ₁ with
      | none => exact .stuck
      | some w => exact .ok rfl
    | .trap =>
      simp only [promoteCode]
      rw [Fir.eval_trap, Fir.eval_trap]
      exact .trap
    | .tcall g as =>
      simp only [promoteCode]
      rw [Fir.eval_tcall, Fir.eval_tcall, henv.evalArgs hmax]
      cases Fir.evalArgs ρ₁ as with
      | none => exact .stuck
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok]
        exact hCall g ws
    | .jmp j as =>
      rw [Fir.eval_jmp]
      have hlook := hJ.lookup hA j
      cases hl1 : lookupJ j J₁ with
      | none => exact .stuck
      | some pair1 =>
        obtain ⟨e₁, rest₁⟩ := pair1
        rw [hl1] at hlook
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlook; exact False.elim hlook
        | some pair2 =>
          obtain ⟨e₂, rest₂⟩ := pair2
          rw [hl2] at hlook
          obtain ⟨restEx, jMutE, defE, substE, jExtraE, nextE, caps,
            hlex, hid, hisRec, hcharged, hrecCaps, hbnE, hmaxBE, hmaxPE, hsbE, henvE,
            hdefE, hjeE, hcapsE, hparamsE, hbodyE, hsbeE, htailE⟩ := hlook
          cases hev : Fir.evalArgs ρ₁ as with
          | none => simp only [Result.ofOption, Result.bind_ok]; exact .stuck
          | some ws =>
            simp only [Result.ofOption, Result.bind_ok, promoteCode, Fir.eval_jmp, hl2]
            by_cases hlen : ws.length = e₁.params.length
            · -- Evaluate original args + appended promoted capture args
              have hargs1 : Fir.evalArgs ρ₂ (as.map (substArg subst)) = some ws := by
                rw [henv.evalArgs hmax, hev]
              let ρ₁' := Fir.bindAll e₁.env e₁.params ws
              let ρ₂' := Fir.bindAll e₂.env e₁.params ws
              have hsbC : SubstBound base nextE (e₁.params.foldl (fun m p => m.erase p) substE) :=
                hsbE.eraseList e₁.params substE
              have henvC : EnvRel base (e₁.params.foldl (fun m p => m.erase p) substE) ρ₁' ρ₂' :=
                EnvRel.bindAll e₁.params ws substE e₁.env e₂.env hsbE henvE hmaxPE hlen
              have hcaps' : ∀ x ∈ caps, x < base ∧ (∃ w, ρ₁'.get? x = some w) ∧ ρ₁'.get? x = ρ₁.get? x := by
                intro x hx
                obtain ⟨hxlt, hxdef, hxnot, hxeq⟩ := hcapsE x hx
                have hget : ρ₁'.get? x = e₁.env.get? x := bindAll_get?_not_mem e₁.env e₁.params ws x hxnot
                exact ⟨hxlt, hget.symm ▸ hdefE x hxdef, hget.trans hxeq⟩
              obtain ⟨wsCaps, hlenC, hargsC, hsbB, henvB⟩ :=
                allocFresh_bind_step caps nextE (e₁.params.foldl (fun m p => m.erase p) substE)
                  subst ρ₁' ρ₁ ρ₂' ρ₂ hbnE hsbC henvC henv hcaps'
              have hevAll : Fir.evalArgs ρ₂
                  (as.map (substArg subst) ++ (jExtra.getD j []).map (fun c => .var (substVar subst c))) =
                  some (ws ++ wsCaps) := by
                rw [hje j, hlex]
                exact evalArgs_append ρ₂ _ _ ws wsCaps hargs1 hargsC
              rw [hevAll]
              simp only [Result.bind_ok, jumpTo, hparamsE, hcharged]
              have hlenAll : (ws ++ wsCaps).length = (e₁.params ++ (allocFresh nextE caps).1.map (·.2)).length := by
                simp only [List.length_append, List.length_map, allocFresh_length, hlen, hlenC]
              simp only [hlen, hlenAll, ↓reduceIte]
              rw [bindAll_append e₂.env e₁.params _ ws wsCaps hlen, hbodyE]
              have hdefB : DefinedOk (e₁.params.foldl (fun s p => Src.NatSet.insert s p) defE) ρ₁' :=
                hdefE.bindAll e₁.params ws defE e₁.env hlen
              have hbnB : base ≤ (allocFresh nextE caps).2 := Nat.le_trans hbnE (allocFresh_next_le nextE caps)
              -- Establish `JExtraMatches`, `ActiveExtras`, and `PromoteStackRel` for `e₁.after rest₁`
              cases hrec : e₁.isRec with
              | false =>
                simp only [JEntry.after, hisRec, hrec, Bool.false_eq_true, ↓reduceIte]
                have hA' : ActiveExtras rest₁ restEx ρ₁' e₁.body := hsbeE.toActive
                cases hch : e₁.charged with
                | true =>
                  simp only [↓reduceIte]
                  cases k with
                  | zero => exact .timeout
                  | succ k' =>
                    exact hSmaller k' (Nat.lt_succ_self k') base jMutE _ _ jExtraE _
                      ρ₁' _ rest₁ rest₂ restEx e₁.body hbnB hmaxBE hsbB henvB hdefB hjeE hA' htailE
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hw := lookupJ_jweight_le j hl1
                  have hmeas : e₁.body.size + jweight rest₁ ≤ m := by
                    simp only [Code.size, JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hm hw
                    omega
                  exact ih base jMutE _ _ jExtraE _ e₁.body ρ₁' _ rest₁ rest₂ restEx
                    hmeas hbnB hmaxBE hsbB henvB hdefB hjeE hA' htailE
              | true =>
                have hce : caps = [] := hrecCaps hrec
                subst hce
                simp only [JEntry.after, hisRec, hrec, ↓reduceIte]
                have hJ' : PromoteStackRel base (programAllMutMasks P)
                    ({ e₁ with charged := true } :: rest₁)
                    ({ e₂ with charged := true } :: rest₂)
                    ((e₁.id, []) :: restEx) :=
                  .cons hid hisRec rfl (fun _ => rfl) hbnE hmaxBE hmaxPE hsbE henvE
                    hdefE hjeE (fun _ h => nomatch h) hparamsE hbodyE hsbeE htailE
                have hje' : JExtraMatches (jExtraE.insert e₁.id []) ((e₁.id, []) :: restEx) :=
                  hjeE.cons e₁.id []
                have hA' : ActiveExtras ({ e₁ with charged := true } :: rest₁)
                    ((e₁.id, []) :: restEx) ρ₁' e₁.body :=
                  .cons rfl (fun _ h => nomatch h) hsbeE.toActive
                cases hch : e₁.charged with
                | true =>
                  simp only [↓reduceIte]
                  cases k with
                  | zero => exact .timeout
                  | succ k' =>
                    simpa only [Sem.later, hrec, hisRec] using
                      hSmaller k' (Nat.lt_succ_self k') base jMutE _ _ (jExtraE.insert e₁.id []) _
                        ρ₁' _ ({ e₁ with charged := true } :: rest₁) ({ e₂ with charged := true } :: rest₂)
                        ((e₁.id, []) :: restEx) e₁.body hbnB hmaxBE hsbB henvB hdefB hje' hA' hJ'
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hw := lookupJ_jweight_le j hl1
                  have hwa : jweight ({ e₁ with charged := true } :: rest₁) = jweight rest₁ := by
                    simp [jweight, JEntry.weight]
                  have hmeas : e₁.body.size + jweight ({ e₁ with charged := true } :: rest₁) ≤ m := by
                    rw [hwa]
                    simp only [Code.size, JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hm hw
                    omega
                  simpa only [hrec, hisRec] using
                    ih base jMutE _ _ (jExtraE.insert e₁.id []) _ e₁.body ρ₁' _
                      ({ e₁ with charged := true } :: rest₁) ({ e₂ with charged := true } :: rest₂)
                      ((e₁.id, []) :: restEx)
                      hmeas hbnB hmaxBE hsbB henvB hdefB hje' hA' hJ'
            · simp only [jumpTo, hlen, ↓reduceIte]
              exact .stuck
    | .jp j ps rec b k' =>
      have hmaxP : maxListVar ps ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.1.1
      have hmaxB : maxCodeVar b ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.1.2
      have hmaxK : maxCodeVar k' ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.2
      have hmeas : k'.size + jweight ({ id := j, params := ps, isRec := rec, charged := false, body := b, env := ρ₁ } :: J₁) ≤ m := by
        simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hm ⊢
        omega
      have hsbe : StackBodyExtras J₁ extras ρ₁ ps b := hA.toStackBody
      have hAk : ActiveExtras J₁ extras ρ₁ k' := hA.step_jp_k
      simp only [promoteCode]
      cases rec with
      | true =>
        simp only [↓reduceIte]
        rw [Fir.eval_jp, Fir.eval_jp]
        have hle1 : next ≤ (promoteCode base (programAllMutMasks P) (jMut.erase j)
            (ps.foldl (fun s p => Src.NatSet.insert s p) defined)
            (ps.foldl (fun m p => m.erase p) subst)
            (jExtra.insert j []) next b).2 :=
          promoteCode_next_le base (programAllMutMasks P) b (jMut.erase j)
            (ps.foldl (fun s p => Src.NatSet.insert s p) defined)
            (ps.foldl (fun m p => m.erase p) subst)
            (jExtra.insert j []) next
        have hbn1 : base ≤ _ := Nat.le_trans hbn hle1
        have hsb1 : SubstBound base _ subst := hsb.mono hle1
        have hJ' : PromoteStackRel base (programAllMutMasks P)
            ({ id := j, params := ps, isRec := true, charged := false, body := b, env := ρ₁ } :: J₁)
            ({ id := j, params := ps, isRec := true, charged := false,
               body := (promoteCode base (programAllMutMasks P) (jMut.erase j)
                 (ps.foldl (fun s p => Src.NatSet.insert s p) defined)
                 (ps.foldl (fun m p => m.erase p) subst)
                 (jExtra.insert j []) next b).1,
               env := ρ₂ } :: J₂)
            ((j, []) :: extras) :=
          .cons (jMut := jMut.erase j) rfl rfl rfl (fun _ => rfl) hbn hmaxB hmaxP hsb henv hdef hje
            (fun _ h => nomatch h) (by simp [allocFresh]) (by simp [allocFresh]) hsbe hJ
        exact ih base _ defined subst (jExtra.insert j []) _ k' ρ₁ ρ₂ _ _ ((j, []) :: extras)
          hmeas hbn1 hmaxK hsb1 henv hdef (hje.cons j []) (.cons rfl (fun _ h => nomatch h) hAk) hJ'
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Fir.eval_jp, Fir.eval_jp]
        let mb := mutVarsCode (programAllMutMasks P) (jMut.erase j) b
        let mbFree := ps.foldl (fun s p => s.erase p) mb
        let caps := ((natSetToList mbFree).filter fun c =>
          decide (c < base) && defined.contains c && !ps.contains c && notShadowed c k').take 8
        have hcapsAll : ∀ c ∈ caps,
            c < base ∧ defined.contains c = true ∧ ps.contains c = false ∧ notShadowed c k' = true := by
          intro c hc
          have hm1 := mem_of_mem_take hc
          rw [List.mem_filter] at hm1
          have hpred := hm1.2
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpred
          exact ⟨hpred.1.1.1, hpred.1.1.2, hpred.1.2, hpred.2⟩
        have hleNext : next ≤ (promoteCode base (programAllMutMasks P) (jMut.erase j)
            (ps.foldl (fun s p => Src.NatSet.insert s p) defined)
            ((allocFresh next caps).1.foldl (fun m (c, c') => m.insert c c')
              (ps.foldl (fun m p => m.erase p) subst))
            jExtra (allocFresh next caps).2 b).2 :=
          Nat.le_trans (allocFresh_next_le next caps)
            (promoteCode_next_le base (programAllMutMasks P) b _ _ _ _ _)
        have hbn2 : base ≤ _ := Nat.le_trans hbn hleNext
        have hsb2 : SubstBound base _ subst := hsb.mono hleNext
        have hJ' : PromoteStackRel base (programAllMutMasks P)
            ({ id := j, params := ps, isRec := false, charged := false, body := b, env := ρ₁ } :: J₁)
            ({ id := j, params := ps ++ (allocFresh next caps).1.map (·.2),
               isRec := false, charged := false,
               body := (promoteCode base (programAllMutMasks P) (jMut.erase j)
                 (ps.foldl (fun s p => Src.NatSet.insert s p) defined)
                 ((allocFresh next caps).1.foldl (fun m (c, c') => m.insert c c')
                   (ps.foldl (fun m p => m.erase p) subst))
                 jExtra (allocFresh next caps).2 b).1,
               env := ρ₂ } :: J₂)
            ((j, caps) :: extras) :=
          .cons rfl rfl rfl (fun h => by cases h) hbn hmaxB hmaxP hsb henv hdef hje
            (fun c hc => let ⟨h1, h2, h3, _⟩ := hcapsAll c hc; ⟨h1, h2, h3⟩)
            rfl rfl hsbe hJ
        have hA' : ActiveExtras
            ({ id := j, params := ps, isRec := false, charged := false, body := b, env := ρ₁ } :: J₁)
            ((j, caps) :: extras) ρ₁ k' :=
          .cons rfl (fun c hc => ⟨rfl, (hcapsAll c hc).2.2.2⟩) hAk
        exact ih base _ defined subst (jExtra.insert j caps) _ k' ρ₁ ρ₂ _ _ ((j, caps) :: extras)
          hmeas hbn2 hmaxK hsb2 henv hdef (hje.cons j caps) hA' hJ'
    | .case s alts d =>
      simp only [promoteCode]
      rw [Fir.eval_case, Fir.eval_case]
      have hs : s < base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact Nat.lt_of_succ_le hmax.1.1
      have hmaxA : maxAltsVar alts ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.1.2
      have hmaxD : maxOptVar d ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.2
      rw [henv s hs]
      cases ρ₁.get? s with
      | none => exact .stuck
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        have hknown : (promoteJoinCaps P).known = P.known := rfl
        rw [hknown]
        cases v.asCtor P.known with
        | none => exact .stuck
        | some pair =>
          obtain ⟨key, _⟩ := pair
          have hAlts : ∀ (as : List Alt) (nx : Nat),
              base ≤ nx → SubstBound base nx subst → maxAltsVar as ≤ base →
              ActiveExtras J₁ extras ρ₁ (.case s as d) →
              Code.altsSize as + Code.optSize d + 2 + jweight J₁ ≤ m + 1 →
              Result.Refines Eq
                (evalAlts P k ρ₁ J₁ key as d)
                (evalAlts (promoteJoinCaps P) k ρ₂ J₂ key
                  (promoteAlts base (programAllMutMasks P) jMut defined subst jExtra nx as).1
                  (promoteOpt base (programAllMutMasks P) jMut defined subst jExtra
                    (promoteAlts base (programAllMutMasks P) jMut defined subst jExtra nx as).2 d).1) := by
            intro as
            induction as with
            | nil =>
              intro nx hbnx hsbx _ hAx hms
              simp only [promoteAlts, Fir.evalAlts_nil]
              cases d with
              | none => exact .stuck
              | some dc =>
                simp only [promoteOpt]
                have hmeasD : dc.size + jweight J₁ ≤ m := by
                  simp only [Code.altsSize, Code.optSize] at hms; omega
                exact ih base jMut defined subst jExtra nx dc ρ₁ ρ₂ J₁ J₂ extras
                  hmeasD hbnx hmaxD hsbx henv hdef hje hAx.step_case_dflt hJ
            | cons a rest ihA =>
              intro nx hbnx hsbx hmaxAs hAx hms
              cases a with
              | mk key' body =>
                obtain ⟨hAb, hArest⟩ := hAx.step_case_arm
                simp only [promoteAlts, Fir.evalAlts_cons]
                by_cases hk : key' = key
                · simp only [hk, ↓reduceIte]
                  have hmaxB : maxCodeVar body ≤ base := by simp only [maxAltsVar, Nat.max_le] at hmaxAs; exact hmaxAs.1
                  have hmeasB : body.size + jweight J₁ ≤ m := by
                    simp only [Code.altsSize] at hms; omega
                  exact ih base jMut defined subst jExtra nx body ρ₁ ρ₂ J₁ J₂ extras
                    hmeasB hbnx hmaxB hsbx henv hdef hje hAb hJ
                · simp only [hk, ↓reduceIte]
                  have hmaxR : maxAltsVar rest ≤ base := by simp only [maxAltsVar, Nat.max_le] at hmaxAs; exact hmaxAs.2
                  have hle := promoteCode_next_le base (programAllMutMasks P) body jMut defined subst jExtra nx
                  have hmeasR : Code.altsSize rest + Code.optSize d + 2 + jweight J₁ ≤ m + 1 := by
                    simp only [Code.altsSize] at hms; omega
                  exact ihA _ (Nat.le_trans hbnx hle) (hsbx.mono hle) hmaxR hArest hmeasR
          exact hAlts alts next hbn hsb hmaxA hA (by simpa [Code.size] using hm)
    | .bind x r k' =>
      have hx : x < base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact Nat.lt_of_succ_le hmax.1.1
      have hmaxR : maxRhsVar r ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.1.2
      have hmaxK : maxCodeVar k' ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.2
      have hmeasK : k'.size + jweight J₁ ≤ m := by simp only [Code.size] at hm; omega
      cases r with
      | call g as =>
        simp only [promoteCode, substRhs]
        rw [Fir.eval_bindCall, Fir.eval_bindCall, henv.evalArgs hmaxR]
        cases Fir.evalArgs ρ₁ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          have hc := hCall g ws
          generalize evalCall P k g ws = r1 at hc ⊢
          generalize evalCall (promoteJoinCaps P) k g ws = r2 at hc ⊢
          cases hc with
          | ok heq =>
            subst heq
            simp only [Result.bind_ok]
            exact ih base jMut (Src.NatSet.insert defined x) (subst.erase x) jExtra next k'
              (ρ₁.insert x _) (ρ₂.insert x _) J₁ J₂ extras
              hmeasK hbn hmaxK (hsb.erase x) (henv.insert_both hsb hx _) (hdef.insert x _) hje
              (hA.step_bind _) hJ
          | timeout => simp [Result.bind]; exact .timeout
          | trap => simp [Result.bind]; exact .trap
          | resource r => simp [Result.bind]; exact .resource r
          | stuck => simp [Result.bind]; exact .stuck
      | arg a =>
        simp only [promoteCode]
        rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.arg a) k' (fun _ _ h => by cases h)]
        rw [Fir.eval_bindRhs (promoteJoinCaps P) k ρ₂ J₂ x (substRhs subst (.arg a)) _ (fun _ _ h => by cases h)]
        rw [henv.evalRhs (promoteJoinCaps_ctors P) (promoteJoinCaps_known P) hmaxR]
        cases Fir.evalRhs P ρ₁ (.arg a) with
        | ok w =>
          simp only [Result.bind_ok]
          exact ih base jMut (Src.NatSet.insert defined x) (subst.erase x) jExtra next k'
            (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂ extras
            hmeasK hbn hmaxK (hsb.erase x) (henv.insert_both hsb hx w) (hdef.insert x w) hje
            (hA.step_bind w) hJ
        | timeout => exact .timeout
        | trap => exact .trap
        | resource r => exact .resource r
        | stuck => exact .stuck
      | ctor c as =>
        simp only [promoteCode]
        rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.ctor c as) k' (fun _ _ h => by cases h)]
        rw [Fir.eval_bindRhs (promoteJoinCaps P) k ρ₂ J₂ x (substRhs subst (.ctor c as)) _ (fun _ _ h => by cases h)]
        rw [henv.evalRhs (promoteJoinCaps_ctors P) (promoteJoinCaps_known P) hmaxR]
        cases Fir.evalRhs P ρ₁ (.ctor c as) with
        | ok w =>
          simp only [Result.bind_ok]
          exact ih base jMut (Src.NatSet.insert defined x) (subst.erase x) jExtra next k'
            (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂ extras
            hmeasK hbn hmaxK (hsb.erase x) (henv.insert_both hsb hx w) (hdef.insert x w) hje
            (hA.step_bind w) hJ
        | timeout => exact .timeout
        | trap => exact .trap
        | resource r => exact .resource r
        | stuck => exact .stuck
      | proj y ck i =>
        simp only [promoteCode]
        rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.proj y ck i) k' (fun _ _ h => by cases h)]
        rw [Fir.eval_bindRhs (promoteJoinCaps P) k ρ₂ J₂ x (substRhs subst (.proj y ck i)) _ (fun _ _ h => by cases h)]
        rw [henv.evalRhs (promoteJoinCaps_ctors P) (promoteJoinCaps_known P) hmaxR]
        cases Fir.evalRhs P ρ₁ (.proj y ck i) with
        | ok w =>
          simp only [Result.bind_ok]
          exact ih base jMut (Src.NatSet.insert defined x) (subst.erase x) jExtra next k'
            (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂ extras
            hmeasK hbn hmaxK (hsb.erase x) (henv.insert_both hsb hx w) (hdef.insert x w) hje
            (hA.step_bind w) hJ
        | timeout => exact .timeout
        | trap => exact .trap
        | resource r => exact .resource r
        | stuck => exact .stuck
      | prim op as =>
        simp only [promoteCode]
        rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.prim op as) k' (fun _ _ h => by cases h)]
        rw [Fir.eval_bindRhs (promoteJoinCaps P) k ρ₂ J₂ x (substRhs subst (.prim op as)) _ (fun _ _ h => by cases h)]
        rw [henv.evalRhs (promoteJoinCaps_ctors P) (promoteJoinCaps_known P) hmaxR]
        cases Fir.evalRhs P ρ₁ (.prim op as) with
        | ok w =>
          simp only [Result.bind_ok]
          exact ih base jMut (Src.NatSet.insert defined x) (subst.erase x) jExtra next k'
            (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂ extras
            hmeasK hbn hmaxK (hsb.erase x) (henv.insert_both hsb hx w) (hdef.insert x w) hje
            (hA.step_bind w) hJ
        | timeout => exact .timeout
        | trap => exact .trap
        | resource r => exact .resource r
        | stuck => exact .stuck

private theorem promote_joint (P : Program) :
    ∀ k,
      (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (promoteJoinCaps P) k g vs)) ∧
      (∀ base jMut defined subst jExtra next ρ₁ ρ₂ J₁ J₂ extras c,
        base ≤ next → maxCodeVar c ≤ base → SubstBound base next subst →
        EnvRel base subst ρ₁ ρ₂ → DefinedOk defined ρ₁ → JExtraMatches jExtra extras →
        ActiveExtras J₁ extras ρ₁ c → PromoteStackRel base (programAllMutMasks P) J₁ J₂ extras →
        Result.Refines Eq (eval P k ρ₁ J₁ c)
          (eval (promoteJoinCaps P) k ρ₂ J₂
            (promoteCode base (programAllMutMasks P) jMut defined subst jExtra next c).1))
  | 0 => by
    have hCall : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (promoteJoinCaps P) 0 g vs) := by
      intro g vs
      simp only [evalCall, promoteJoinCaps_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, promoteFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hCall, fun base jMut defined subst jExtra next ρ₁ ρ₂ J₁ J₂ extras c
        hbn hmax hsb henv hdef hje hA hJ =>
      eval_promote_step P 0 hCall (fun _ h => nomatch h) (c.size + jweight J₁)
        base jMut defined subst jExtra next c ρ₁ ρ₂ J₁ J₂ extras (Nat.le_refl _)
        hbn hmax hsb henv hdef hje hA hJ⟩
  | k + 1 => by
    obtain ⟨_, ihCode⟩ := promote_joint P k
    have hCall : ∀ g vs, Result.Refines Eq (evalCall P (k + 1) g vs) (evalCall (promoteJoinCaps P) (k + 1) g vs) := by
      intro g vs
      simp only [evalCall, promoteJoinCaps_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, promoteFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          have hmaxB : maxCodeVar fd.body ≤ funVarBound fd := by unfold funVarBound; omega
          have hdef0 : DefinedOk (fd.params.foldl (fun s (p, _) => Src.NatSet.insert s p) .leaf)
              (Fir.bindAll .leaf (fd.params.map (·.1)) vs) :=
            DefinedOk.bindAll_params fd.params vs .leaf .leaf (DefinedOk.leaf .leaf) hlen
          exact ihCode (funVarBound fd) .leaf _ .leaf .leaf (funVarBound fd)
            (Fir.bindAll .leaf (fd.params.map (·.1)) vs)
            (Fir.bindAll .leaf (fd.params.map (·.1)) vs)
            [] [] [] fd.body (Nat.le_refl _) hmaxB (SubstBound.leaf _ _) (EnvRel.refl _ _)
            hdef0 JExtraMatches.nil .nil .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hCall, fun base jMut defined subst jExtra next ρ₁ ρ₂ J₁ J₂ extras c
        hbn hmax hsb henv hdef hje hA hJ =>
      eval_promote_step P (k + 1) hCall (fun k0 hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact (promote_joint P k0).2
        · exact ihCode)
        (c.size + jweight J₁) base jMut defined subst jExtra next c ρ₁ ρ₂ J₁ J₂ extras
        (Nat.le_refl _) hbn hmax hsb henv hdef hje hA hJ⟩

private theorem promote_call_sim (P : Program) (f : FunId) (args : List Val) :
    Sim Eq id (fun k => evalCall P k f args) (fun k => evalCall (promoteJoinCaps P) k f args) where
  forward k _ := ⟨k, (promote_joint P k).1 f args⟩
  timeout k h := by
    have href := (promote_joint P k).1 f args
    dsimp only [id] at h
    rw [h] at href
    generalize evalCall (promoteJoinCaps P) k f args = r at href ⊢
    cases href with
    | timeout => exact .inl rfl
    | resource => exact .inr ⟨_, rfl⟩

theorem promoteJoinCaps_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (promoteJoinCaps P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (promoteJoinCaps P) (r, ns))
  unfold firRun
  rw [promoteJoinCaps_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    dsimp only
    cases hfd : P.fun? f with
    | none =>
      dsimp only
      exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      dsimp only
      rw [promoteJoinCaps_fun?, hfd, Option.map_some]
      dsimp only [promoteFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact promote_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (promote_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

end PromoteProof

/-! ## Part 2: Soundness of `wrapAliases` -/

/-! ### Environment agreement below `base` -/

def AgreeBelow (base : Nat) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x, x < base → ρ₁.get? x = ρ₂.get? x

theorem AgreeBelow.refl (base : Nat) (ρ : Env) : AgreeBelow base ρ ρ :=
  fun _ _ => rfl

theorem AgreeBelow.trans {base : Nat} {ρ₁ ρ₂ ρ₃ : Env}
    (h1 : AgreeBelow base ρ₁ ρ₂) (h2 : AgreeBelow base ρ₂ ρ₃) : AgreeBelow base ρ₁ ρ₃ :=
  fun x hx => (h1 x hx).trans (h2 x hx)

theorem AgreeBelow.mono {b₁ b₂ : Nat} {ρ₁ ρ₂ : Env} (hle : b₁ ≤ b₂)
    (h : AgreeBelow b₂ ρ₁ ρ₂) : AgreeBelow b₁ ρ₁ ρ₂ :=
  fun x hx => h x (Nat.lt_of_lt_of_le hx hle)

theorem AgreeBelow.insert_both {base : Nat} {ρ₁ ρ₂ : Env} (h : AgreeBelow base ρ₁ ρ₂)
    (x : Var) (w : Val) : AgreeBelow base (ρ₁.insert x w) (ρ₂.insert x w) := by
  intro y hy
  by_cases he : y = x
  · subst he; simp [Src.NatMap.get?_insert_self]
  · simp [Src.NatMap.get?_insert_ne _ _ he, h y hy]

theorem AgreeBelow.insert_right_ge {base : Nat} {ρ₁ ρ₂ : Env} (h : AgreeBelow base ρ₁ ρ₂)
    {v : Var} (hv : base ≤ v) (w : Val) : AgreeBelow base ρ₁ (ρ₂.insert v w) := by
  intro y hy
  have hne : y ≠ v := by omega
  rw [Src.NatMap.get?_insert_ne _ _ hne]
  exact h y hy

theorem AgreeBelow.bindAll {base : Nat} {ρ₁ ρ₂ : Env} (h : AgreeBelow base ρ₁ ρ₂) :
    ∀ (ps : List Var) (vs : List Val), AgreeBelow base (Fir.bindAll ρ₁ ps vs) (Fir.bindAll ρ₂ ps vs)
  | [], _ => h
  | _ :: _, [] => h
  | p :: ps, v :: vs => (h.insert_both p v).bindAll ps vs

theorem AgreeBelow.evalArg {base : Nat} {ρ₁ ρ₂ : Env} (h : AgreeBelow base ρ₁ ρ₂)
    {a : Arg} (hb : maxArgVar a ≤ base) : a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | var x =>
    simp only [maxArgVar] at hb
    exact h x (by omega)
  | lit _ | erased => rfl

theorem AgreeBelow.evalArgs {base : Nat} {ρ₁ ρ₂ : Env} (h : AgreeBelow base ρ₁ ρ₂) :
    ∀ {as : List Arg}, maxArgsVar as ≤ base → Fir.evalArgs ρ₁ as = Fir.evalArgs ρ₂ as
  | [], _ => rfl
  | a :: as, hb => by
    obtain ⟨ha, has⟩ := maxArgVar_cons_le hb
    simp only [Fir.evalArgs, h.evalArg ha, h.evalArgs has]

theorem AgreeBelow.evalRhs {P : Program} {base : Nat} {ρ₁ ρ₂ : Env} (h : AgreeBelow base ρ₁ ρ₂)
    {r : Rhs} (hb : maxRhsVar r ≤ base) :
    Fir.evalRhs P ρ₁ r = Fir.evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [Fir.evalRhs, h.evalArg hb]
  | ctor c as => simp only [Fir.evalRhs, h.evalArgs hb]
  | proj x ck i =>
    simp only [maxRhsVar] at hb
    simp only [Fir.evalRhs, h x (by omega)]
  | prim op as => simp only [Fir.evalRhs, h.evalArgs hb]
  | call _ _ => rfl

/-! ### `wrapBinds` & `wrapArgs` exact evaluation -/

private def execWrapBinds (ρ : Env) : List (Var × Var) → Option Env
  | [] => some ρ
  | (v, a) :: rest =>
    match ρ.get? a with
    | none => none
    | some w => execWrapBinds (ρ.insert v w) rest

private theorem wrapArgs_next_le :
    ∀ (next : Nat) (mask : List Bool) (as : List Arg),
      next ≤ (wrapArgs next mask as).2.2
  | next, [], _ => Nat.le_refl next
  | next, true :: _, [] => Nat.le_refl next
  | next, false :: _, [] => Nat.le_refl next
  | next, true :: ms, .var _ :: rest =>
    Nat.le_trans (Nat.le_succ next) (wrapArgs_next_le (next + 1) ms rest)
  | next, true :: ms, .lit _ :: rest => wrapArgs_next_le next ms rest
  | next, true :: ms, .erased :: rest => wrapArgs_next_le next ms rest
  | next, false :: ms, _ :: rest => wrapArgs_next_le next ms rest

private theorem eval_wrapBinds (P' : Program) (k : Nat) (J : List JEntry) (c : Code) :
    ∀ (bs : List (Var × Var)) (ρ : Env),
      eval P' k ρ J (wrapBinds bs c) =
        match execWrapBinds ρ bs with
        | none => .stuck
        | some ρ' => eval P' k ρ' J c
  | [], _ => rfl
  | (v, a) :: rest, ρ => by
    simp only [wrapBinds, execWrapBinds]
    rw [Fir.eval_bindRhs P' k ρ J v (.arg (.var a)) (wrapBinds rest c) (fun _ _ h => by cases h)]
    cases ha : ρ.get? a with
    | none =>
      simp [Fir.evalRhs, Arg.eval, ha, Result.ofOption, Result.bind]
    | some w =>
      have hr : Fir.evalRhs P' ρ (.arg (.var a)) = .ok w := by
        simp [Fir.evalRhs, Arg.eval, ha, Result.ofOption]
      rw [hr, Result.bind_ok]
      exact eval_wrapBinds P' k J c rest (ρ.insert v w)

private theorem execWrapBinds_wrapArgs {base : Nat} :
    ∀ (next : Nat) (mask : List Bool) (as : List Arg) (ρ₁ ρ₂ : Env) (ws : List Val),
      base ≤ next → maxArgsVar as ≤ base → AgreeBelow base ρ₁ ρ₂ →
      Fir.evalArgs ρ₁ as = some ws →
      ∃ ρ₂', execWrapBinds ρ₂ (wrapArgs next mask as).1 = some ρ₂' ∧
        AgreeBelow next ρ₂ ρ₂' ∧
        Fir.evalArgs ρ₂' (wrapArgs next mask as).2.1 = some ws
  | next, [], as, ρ₁, ρ₂, ws, _, has, hag, hev =>
    ⟨ρ₂, rfl, AgreeBelow.refl next ρ₂, by simp only [wrapArgs]; rw [← hag.evalArgs has, hev]⟩
  | next, m :: _, [], ρ₁, ρ₂, ws, _, _, _, hev => by
    cases m <;> exact ⟨ρ₂, rfl, AgreeBelow.refl next ρ₂, by simpa [wrapArgs, Fir.evalArgs] using hev⟩
  | next, false :: ms, a :: rest, ρ₁, ρ₂, ws, hbn, has, hag, hev => by
    obtain ⟨ha, hrest⟩ := maxArgVar_cons_le has
    cases hea : a.eval ρ₁ with
    | none => simp [Fir.evalArgs, hea] at hev
    | some w =>
      cases her : Fir.evalArgs ρ₁ rest with
      | none => simp [Fir.evalArgs, hea, her] at hev
      | some ws' =>
        simp only [Fir.evalArgs, hea, her, Option.some.injEq] at hev
        subst hev
        obtain ⟨ρ₂', hex, hagn, hargs⟩ :=
          execWrapBinds_wrapArgs next ms rest ρ₁ ρ₂ ws' hbn hrest hag her
        refine ⟨ρ₂', hex, hagn, ?_⟩
        have hagb : AgreeBelow base ρ₁ ρ₂' := hag.trans (hagn.mono hbn)
        simp only [wrapArgs, Fir.evalArgs, ← hagb.evalArg ha, hea, hargs]
  | next, true :: ms, .lit l :: rest, ρ₁, ρ₂, ws, hbn, has, hag, hev => by
    obtain ⟨_, hrest⟩ := maxArgVar_cons_le has
    cases her : Fir.evalArgs ρ₁ rest with
    | none => simp [Fir.evalArgs, Arg.eval, her] at hev
    | some ws' =>
      simp only [Fir.evalArgs, Arg.eval, her, Option.some.injEq] at hev
      subst hev
      obtain ⟨ρ₂', hex, hagn, hargs⟩ :=
        execWrapBinds_wrapArgs next ms rest ρ₁ ρ₂ ws' hbn hrest hag her
      exact ⟨ρ₂', hex, hagn, by simp [wrapArgs, Fir.evalArgs, Arg.eval, hargs]⟩
  | next, true :: ms, .erased :: rest, ρ₁, ρ₂, ws, hbn, has, hag, hev => by
    obtain ⟨_, hrest⟩ := maxArgVar_cons_le has
    cases her : Fir.evalArgs ρ₁ rest with
    | none => simp [Fir.evalArgs, Arg.eval, her] at hev
    | some ws' =>
      simp only [Fir.evalArgs, Arg.eval, her, Option.some.injEq] at hev
      subst hev
      obtain ⟨ρ₂', hex, hagn, hargs⟩ :=
        execWrapBinds_wrapArgs next ms rest ρ₁ ρ₂ ws' hbn hrest hag her
      exact ⟨ρ₂', hex, hagn, by simp [wrapArgs, Fir.evalArgs, Arg.eval, hargs]⟩
  | next, true :: ms, .var x :: rest, ρ₁, ρ₂, ws, hbn, has, hag, hev => by
    obtain ⟨ha, hrest⟩ := maxArgVar_cons_le has
    have hxlt : x < base := Nat.lt_of_succ_le (by simpa only [maxArgVar] using ha)
    cases hxv : ρ₁.get? x with
    | none => simp [Fir.evalArgs, Arg.eval, hxv] at hev
    | some w =>
      cases her : Fir.evalArgs ρ₁ rest with
      | none => simp [Fir.evalArgs, Arg.eval, hxv, her] at hev
      | some ws' =>
        simp only [Fir.evalArgs, Arg.eval, hxv, her, Option.some.injEq] at hev
        subst hev
        have hx2 : ρ₂.get? x = some w := (hag x hxlt).symm.trans hxv
        have hag1 : AgreeBelow base ρ₁ (ρ₂.insert next w) := hag.insert_right_ge hbn w
        obtain ⟨ρ₂', hex, hagn1, hargs⟩ :=
          execWrapBinds_wrapArgs (next + 1) ms rest ρ₁ (ρ₂.insert next w) ws'
            (Nat.le_succ_of_le hbn) hrest hag1 her
        refine ⟨ρ₂', ?_, ?_, ?_⟩
        · simp only [wrapArgs, execWrapBinds, hx2]; exact hex
        · intro y hy
          have hne : y ≠ next := by omega
          have h1 := hagn1 y (Nat.lt_trans hy (Nat.lt_succ_self next))
          rw [Src.NatMap.get?_insert_ne _ _ hne] at h1
          exact h1
        · have hnext : ρ₂'.get? next = some w := by
            have h1 := hagn1 next (Nat.lt_succ_self next)
            rw [Src.NatMap.get?_insert_self] at h1
            exact h1.symm
          simp only [wrapArgs, Fir.evalArgs, Arg.eval, hnext, hargs]

/-! ### Join-stack relation & `rewriteCode` monotonicity -/

private theorem rewriteCode_next_le (self : FunId) (fMasks : Src.NatMap (List Bool)) :
    ∀ (c : Code) (jMasks : Src.NatMap (List Bool)) (pv : Src.NatSet) (next : Nat),
      next ≤ (rewriteCode self fMasks jMasks pv next c).2
  | .bind x (.call g as) k, jMasks, pv, next => by
    simp only [rewriteCode]
    have hk := rewriteCode_next_le self fMasks k jMasks (pv.erase x) next
    generalize (if g == self then maskForSelf pv (fMasks.getD g []) as else fMasks.getD g []) = mask
    split
    · exact hk
    · exact Nat.le_trans hk (wrapArgs_next_le _ _ _)
  | .bind x (.proj _ _ _) k, jMasks, pv, next =>
    rewriteCode_next_le self fMasks k jMasks (Src.NatSet.insert pv x) next
  | .bind x (.arg (.var y)) k, jMasks, pv, next =>
    rewriteCode_next_le self fMasks k jMasks (if pv.contains y then Src.NatSet.insert pv x else pv.erase x) next
  | .bind x (.arg (.lit _)) k, jMasks, pv, next
  | .bind x (.arg .erased) k, jMasks, pv, next
  | .bind x (.ctor _ _) k, jMasks, pv, next
  | .bind x (.prim _ _) k, jMasks, pv, next =>
    rewriteCode_next_le self fMasks k jMasks (pv.erase x) next
  | .jp j ps rec b k, jMasks, pv, next => by
    simp only [rewriteCode]
    have hb := rewriteCode_next_le self fMasks b (jMasks.erase j) (ps.foldl (fun s p => s.erase p) pv) next
    exact Nat.le_trans hb (rewriteCode_next_le self fMasks k _ pv _)
  | .jmp j as, jMasks, _, next => by
    simp only [rewriteCode]
    split
    · exact Nat.le_refl next
    · exact wrapArgs_next_le next _ as
  | .tcall g as, _, pv, next => by
    simp only [rewriteCode]
    generalize (if g == self then maskForSelf pv (fMasks.getD g []) as else fMasks.getD g []) = mask
    split
    · exact Nat.le_refl next
    · exact wrapArgs_next_le next _ as
  | .case s alts d, jMasks, pv, next => by
    simp only [rewriteCode]
    have ha := rewriteAlts_next_le self fMasks alts jMasks pv next
    exact Nat.le_trans ha (rewriteOpt_next_le self fMasks d jMasks pv _)
  | .ret _, _, _, next => Nat.le_refl next
  | .trap, _, _, next => Nat.le_refl next
where
  rewriteAlts_next_le (self : FunId) (fMasks : Src.NatMap (List Bool)) :
      ∀ (alts : List Alt) (jMasks : Src.NatMap (List Bool)) (pv : Src.NatSet) (next : Nat),
        next ≤ (rewriteAlts self fMasks jMasks pv next alts).2
    | [], _, _, next => Nat.le_refl next
    | .mk _ b :: rest, jMasks, pv, next => by
      simp only [rewriteAlts]
      have hb := rewriteCode_next_le self fMasks b jMasks pv next
      exact Nat.le_trans hb (rewriteAlts_next_le self fMasks rest jMasks pv _)
  rewriteOpt_next_le (self : FunId) (fMasks : Src.NatMap (List Bool)) :
      ∀ (d : Option Code) (jMasks : Src.NatMap (List Bool)) (pv : Src.NatSet) (next : Nat),
        next ≤ (rewriteOpt self fMasks jMasks pv next d).2
    | none, _, _, next => Nat.le_refl next
    | some c, jMasks, pv, next => rewriteCode_next_le self fMasks c jMasks pv next

private inductive StackRel (self : FunId) (fMasks : Src.NatMap (List Bool)) (base : Nat) :
    List JEntry → List JEntry → Prop where
  | nil : StackRel self fMasks base [] []
  | cons {e₁ e₂ : JEntry} {rest₁ rest₂ : List JEntry} {jMasks : Src.NatMap (List Bool)}
      {pv : Src.NatSet} {next : Nat}
      (hid : e₂.id = e₁.id)
      (hparams : e₂.params = e₁.params)
      (hisRec : e₂.isRec = e₁.isRec)
      (hcharged : e₂.charged = e₁.charged)
      (hbn : base ≤ next)
      (hmax : maxCodeVar e₁.body ≤ base)
      (hbody : e₂.body = (rewriteCode self fMasks jMasks pv next e₁.body).1)
      (henv : AgreeBelow base e₁.env e₂.env)
      (htail : StackRel self fMasks base rest₁ rest₂) :
      StackRel self fMasks base (e₁ :: rest₁) (e₂ :: rest₂)

private theorem StackRel.lookup {self : FunId} {fMasks : Src.NatMap (List Bool)} {base : Nat}
    {J₁ J₂ : List JEntry} (hJ : StackRel self fMasks base J₁ J₂) (j : JoinId) :
    match lookupJ j J₁, lookupJ j J₂ with
    | none, none => True
    | some (e₁, rest₁), some (e₂, rest₂) =>
      ∃ jMasks pv next, e₂.id = e₁.id ∧ e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
        e₂.charged = e₁.charged ∧ base ≤ next ∧ maxCodeVar e₁.body ≤ base ∧
        e₂.body = (rewriteCode self fMasks jMasks pv next e₁.body).1 ∧
        AgreeBelow base e₁.env e₂.env ∧ StackRel self fMasks base rest₁ rest₂
    | _, _ => False := by
  induction hJ with
  | nil => trivial
  | @cons e₁ e₂ rest₁ rest₂ jMasks pv next hid hparams hisRec hcharged hbn hmax hbody henv htail ih =>
    simp only [lookupJ, hid]
    by_cases h : e₁.id = j
    · simp only [h, ↓reduceIte]
      exact ⟨jMasks, pv, next, h ▸ hid, hparams, hisRec, hcharged, hbn, hmax, hbody, henv, htail⟩
    · simp only [h, ↓reduceIte]
      exact ih

private theorem StackRel.after {self : FunId} {fMasks : Src.NatMap (List Bool)} {base : Nat}
    {e₁ e₂ : JEntry} {rest₁ rest₂ : List JEntry} {jMasks : Src.NatMap (List Bool)}
    {pv : Src.NatSet} {next : Nat}
    (hid : e₂.id = e₁.id) (hparams : e₂.params = e₁.params) (hisRec : e₂.isRec = e₁.isRec)
    (hbn : base ≤ next) (hmax : maxCodeVar e₁.body ≤ base)
    (hbody : e₂.body = (rewriteCode self fMasks jMasks pv next e₁.body).1)
    (henv : AgreeBelow base e₁.env e₂.env) (htail : StackRel self fMasks base rest₁ rest₂) :
    StackRel self fMasks base (e₁.after rest₁) (e₂.after rest₂) := by
  unfold JEntry.after
  rw [hisRec]
  cases e₁.isRec with
  | false => exact htail
  | true => exact .cons hid hparams rfl rfl hbn hmax hbody henv htail

/-! ### Main step simulation for `wrapAliases` at clock `k` -/

private theorem eval_rewrite_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (wrapAliases P) k g vs))
    (hSmaller : ∀ k0, k0 < k → ∀ self base jMasks pv next ρ₁ ρ₂ J₁ J₂ c,
      base ≤ next → maxCodeVar c ≤ base → AgreeBelow base ρ₁ ρ₂ →
      StackRel self (programMutMasks P) base J₁ J₂ →
      Result.Refines Eq (eval P k0 ρ₁ J₁ c)
        (eval (wrapAliases P) k0 ρ₂ J₂ (rewriteCode self (programMutMasks P) jMasks pv next c).1)) :
    ∀ (m : Nat) (self base : Nat) (jMasks : Src.NatMap (List Bool)) (pv : Src.NatSet) (next : Nat)
      (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m → base ≤ next → maxCodeVar c ≤ base →
      AgreeBelow base ρ₁ ρ₂ → StackRel self (programMutMasks P) base J₁ J₂ →
      Result.Refines Eq (eval P k ρ₁ J₁ c)
        (eval (wrapAliases P) k ρ₂ J₂ (rewriteCode self (programMutMasks P) jMasks pv next c).1) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _ c _ _ _ _ hm
    have := Code.size_pos c; omega
  | succ m ih =>
    intro self base jMasks pv next c ρ₁ ρ₂ J₁ J₂ hm hbn hmax hag hJ
    match c with
    | .ret a =>
      simp only [rewriteCode]
      rw [Fir.eval_ret, Fir.eval_ret]
      have harg := hag.evalArg hmax
      rw [← harg]
      cases a.eval ρ₁ with
      | none => exact .stuck
      | some w => exact .ok rfl
    | .trap =>
      simp only [rewriteCode]
      rw [Fir.eval_trap, Fir.eval_trap]
      exact .trap
    | .tcall g as =>
      rw [Fir.eval_tcall]
      cases hev : Fir.evalArgs ρ₁ as with
      | none => exact .stuck
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok, rewriteCode]
        generalize (if g == self then maskForSelf pv ((programMutMasks P).getD g []) as else (programMutMasks P).getD g []) = mask
        split
        · rw [Fir.eval_tcall, ← hag.evalArgs hmax, hev]
          simp only [Result.ofOption, Result.bind_ok]
          exact hCall g ws
        · rw [eval_wrapBinds]
          obtain ⟨ρ₂', hex, _, hargs⟩ :=
            execWrapBinds_wrapArgs next _ as ρ₁ ρ₂ ws hbn hmax hag hev
          rw [hex]; dsimp only
          rw [Fir.eval_tcall, hargs]
          simp only [Result.ofOption, Result.bind_ok]
          exact hCall g ws
    | .jmp j as =>
      rw [Fir.eval_jmp]
      have hlook := hJ.lookup j
      cases hl1 : lookupJ j J₁ with
      | none => exact .stuck
      | some pair1 =>
        obtain ⟨e₁, rest₁⟩ := pair1
        rw [hl1] at hlook
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlook; exact False.elim hlook
        | some pair2 =>
          obtain ⟨e₂, rest₂⟩ := pair2
          rw [hl2] at hlook
          obtain ⟨jmE, pvE, nxE, hid, hparams, hisRec, hcharged, hbnE, hmaxE, hbodyE, henvE, htailE⟩ := hlook
          cases hev : Fir.evalArgs ρ₁ as with
          | none => simp only [Result.ofOption, Result.bind_ok]; exact .stuck
          | some ws =>
            simp only [Result.ofOption, Result.bind_ok, rewriteCode]
            have hstep : ∀ ρ₂' as', Fir.evalArgs ρ₂' as' = some ws →
                Result.Refines Eq
                  (jumpTo P k e₁ rest₁ ws)
                  (eval (wrapAliases P) k ρ₂' J₂ (.jmp j as')) := by
              intro ρ₂' as' hargs
              rw [Fir.eval_jmp, hl2, hargs]
              simp only [Result.ofOption, Result.bind_ok, jumpTo, hparams, hcharged]
              by_cases hlen : ws.length = e₁.params.length
              · simp only [hlen, ↓reduceIte]
                have henv' := henvE.bindAll e₁.params ws
                have hJ' := StackRel.after hid hparams hisRec hbnE hmaxE hbodyE henvE htailE
                rw [hbodyE]
                cases hch : e₁.charged with
                | true =>
                  simp only [↓reduceIte]
                  cases k with
                  | zero => exact .timeout
                  | succ k' => exact hSmaller k' (Nat.lt_succ_self k') self base jmE pvE nxE _ _ _ _ e₁.body hbnE hmaxE henv' hJ'
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hw := lookupJ_jweight_le j hl1
                  have hwa := jweight_after_eq e₁ rest₁
                  have hmeas : e₁.body.size + jweight (e₁.after rest₁) ≤ m := by
                    simp only [Code.size, JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hm hw
                    omega
                  exact ih self base jmE pvE nxE e₁.body _ _ _ _ hmeas hbnE hmaxE henv' hJ'
              · simp only [hlen, ↓reduceIte]; exact .stuck
            split
            · exact hstep ρ₂ as (by rw [← hag.evalArgs hmax, hev])
            · rw [eval_wrapBinds]
              obtain ⟨ρ₂', hex, _, hargs⟩ :=
                execWrapBinds_wrapArgs next _ as ρ₁ ρ₂ ws hbn hmax hag hev
              rw [hex]; dsimp only
              exact hstep ρ₂' _ hargs
    | .jp j ps rec b k' =>
      simp only [rewriteCode]
      rw [Fir.eval_jp, Fir.eval_jp]
      have hmaxB : maxCodeVar b ≤ base := by
        simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.1.2
      have hmaxK : maxCodeVar k' ≤ base := by
        simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.2
      have hbn1 : base ≤ (rewriteCode self (programMutMasks P) (jMasks.erase j) (ps.foldl (fun s p => s.erase p) pv) next b).2 :=
        Nat.le_trans hbn (rewriteCode_next_le self (programMutMasks P) b (jMasks.erase j) _ next)
      have hmeas : k'.size + jweight ({ id := j, params := ps, isRec := rec, charged := false, body := b, env := ρ₁ } :: J₁) ≤ m := by
        simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hm ⊢
        omega
      have hJ' : StackRel self (programMutMasks P) base
          ({ id := j, params := ps, isRec := rec, charged := false, body := b, env := ρ₁ } :: J₁)
          ({ id := j, params := ps, isRec := rec, charged := false,
             body := (rewriteCode self (programMutMasks P) (jMasks.erase j) (ps.foldl (fun s p => s.erase p) pv) next b).1, env := ρ₂ } :: J₂) :=
        .cons rfl rfl rfl rfl hbn hmaxB rfl hag hJ
      exact ih self base _ pv _ k' ρ₁ ρ₂ _ _ hmeas hbn1 hmaxK hag hJ'
    | .case s alts d =>
      simp only [rewriteCode]
      rw [Fir.eval_case, Fir.eval_case]
      have hs : s < base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact Nat.lt_of_succ_le hmax.1.1
      have hmaxA : maxAltsVar alts ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.1.2
      have hmaxD : maxOptVar d ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.2
      rw [← hag s hs]
      cases ρ₁.get? s with
      | none => exact .stuck
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        have hknown : (wrapAliases P).known = P.known := rfl
        rw [hknown]
        cases v.asCtor P.known with
        | none => exact .stuck
        | some pair =>
          obtain ⟨key, _⟩ := pair
          have hAlts : ∀ (as : List Alt) (nx : Nat),
              base ≤ nx → maxAltsVar as ≤ base →
              Code.altsSize as + Code.optSize d + 2 + jweight J₁ ≤ m + 1 →
              Result.Refines Eq
                (evalAlts P k ρ₁ J₁ key as d)
                (evalAlts (wrapAliases P) k ρ₂ J₂ key
                  (rewriteAlts self (programMutMasks P) jMasks pv nx as).1
                  (rewriteOpt self (programMutMasks P) jMasks pv
                    (rewriteAlts self (programMutMasks P) jMasks pv nx as).2 d).1) := by
            intro as
            induction as with
            | nil =>
              intro nx hbnx _ hms
              simp only [rewriteAlts, Fir.evalAlts_nil]
              cases d with
              | none => exact .stuck
              | some dc =>
                simp only [rewriteOpt]
                have hmeasD : dc.size + jweight J₁ ≤ m := by
                  simp only [Code.altsSize, Code.optSize] at hms; omega
                exact ih self base jMasks pv nx dc ρ₁ ρ₂ J₁ J₂ hmeasD hbnx hmaxD hag hJ
            | cons a rest ihA =>
              intro nx hbnx hmaxAs hms
              cases a with
              | mk key' body =>
                simp only [rewriteAlts, Fir.evalAlts_cons]
                by_cases hk : key' = key
                · simp only [hk, ↓reduceIte]
                  have hmaxB : maxCodeVar body ≤ base := by simp only [maxAltsVar, Nat.max_le] at hmaxAs; exact hmaxAs.1
                  have hmeasB : body.size + jweight J₁ ≤ m := by
                    simp only [Code.altsSize] at hms; omega
                  exact ih self base jMasks pv nx body ρ₁ ρ₂ J₁ J₂ hmeasB hbnx hmaxB hag hJ
                · simp only [hk, ↓reduceIte]
                  have hmaxR : maxAltsVar rest ≤ base := by simp only [maxAltsVar, Nat.max_le] at hmaxAs; exact hmaxAs.2
                  have hbnx1 : base ≤ (rewriteCode self (programMutMasks P) jMasks pv nx body).2 :=
                    Nat.le_trans hbnx (rewriteCode_next_le self (programMutMasks P) body jMasks pv nx)
                  have hmeasR : Code.altsSize rest + Code.optSize d + 2 + jweight J₁ ≤ m + 1 := by
                    simp only [Code.altsSize] at hms; omega
                  exact ihA _ hbnx1 hmaxR hmeasR
          exact hAlts alts next hbn hmaxA (by simpa [Code.size] using hm)
    | .bind x r k' =>
      have hmaxR : maxRhsVar r ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.1.2
      have hmaxK : maxCodeVar k' ≤ base := by simp only [maxCodeVar, Nat.max_le] at hmax; exact hmax.2
      have hmeasK : k'.size + jweight J₁ ≤ m := by simp only [Code.size] at hm; omega
      cases r with
      | call g as =>
        rw [Fir.eval_bindCall]
        cases hev : Fir.evalArgs ρ₁ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok, rewriteCode]
          have hbn1 : base ≤ (rewriteCode self (programMutMasks P) jMasks (pv.erase x) next k').2 :=
            Nat.le_trans hbn (rewriteCode_next_le self (programMutMasks P) k' jMasks (pv.erase x) next)
          have hstep : ∀ ρ₂' as', AgreeBelow base ρ₁ ρ₂' → Fir.evalArgs ρ₂' as' = some ws →
              Result.Refines Eq
                (Result.bind (evalCall P k g ws) fun w => eval P k (ρ₁.insert x w) J₁ k')
                (eval (wrapAliases P) k ρ₂' J₂ (.bind x (.call g as')
                  (rewriteCode self (programMutMasks P) jMasks (pv.erase x) next k').1)) := by
            intro ρ₂' as' hag' hargs
            rw [Fir.eval_bindCall, hargs]
            simp only [Result.ofOption, Result.bind_ok]
            have hc := hCall g ws
            generalize evalCall P k g ws = r1 at hc ⊢
            generalize evalCall (wrapAliases P) k g ws = r2 at hc ⊢
            cases hc with
            | ok heq =>
              subst heq
              simp only [Result.bind_ok]
              exact ih self base jMasks (pv.erase x) next k' (ρ₁.insert x _) (ρ₂'.insert x _) J₁ J₂
                hmeasK hbn hmaxK (hag'.insert_both x _) hJ
            | timeout => simp [Result.bind]; exact .timeout
            | trap => simp [Result.bind]; exact .trap
            | resource r => simp [Result.bind]; exact .resource r
            | stuck => simp [Result.bind]; exact .stuck
          generalize (if g == self then maskForSelf pv ((programMutMasks P).getD g []) as else (programMutMasks P).getD g []) = mask
          split
          · exact hstep ρ₂ as hag (by rw [← hag.evalArgs hmaxR, hev])
          · rw [eval_wrapBinds]
            obtain ⟨ρ₂', hex, hagn, hargs⟩ :=
              execWrapBinds_wrapArgs _ _ as ρ₁ ρ₂ ws hbn1 hmaxR hag hev
            rw [hex]; dsimp only
            exact hstep ρ₂' _ (hag.trans (hagn.mono hbn1)) hargs
      | arg a =>
        cases a with
        | var y =>
          simp only [rewriteCode]
          rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.arg (.var y)) k' (fun _ _ h => by cases h)]
          rw [Fir.eval_bindRhs (wrapAliases P) k ρ₂ J₂ x (.arg (.var y)) _ (fun _ _ h => by cases h)]
          have hr : Fir.evalRhs (wrapAliases P) ρ₂ (.arg (.var y)) = Fir.evalRhs P ρ₁ (.arg (.var y)) := by
            simp only [Fir.evalRhs, ← hag.evalArg (a := .var y) hmaxR]
          rw [hr]
          cases Fir.evalRhs P ρ₁ (.arg (.var y)) with
          | ok w =>
            simp only [Result.bind_ok]
            exact ih self base jMasks _ next k' (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂
              hmeasK hbn hmaxK (hag.insert_both x w) hJ
          | timeout => exact .timeout
          | trap => exact .trap
          | resource r => exact .resource r
          | stuck => exact .stuck
        | lit l =>
          simp only [rewriteCode]
          rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.arg (.lit l)) k' (fun _ _ h => by cases h)]
          rw [Fir.eval_bindRhs (wrapAliases P) k ρ₂ J₂ x (.arg (.lit l)) _ (fun _ _ h => by cases h)]
          have hr : Fir.evalRhs (wrapAliases P) ρ₂ (.arg (.lit l)) = Fir.evalRhs P ρ₁ (.arg (.lit l)) := rfl
          rw [hr]
          cases Fir.evalRhs P ρ₁ (.arg (.lit l)) with
          | ok w =>
            simp only [Result.bind_ok]
            exact ih self base jMasks (pv.erase x) next k' (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂
              hmeasK hbn hmaxK (hag.insert_both x w) hJ
          | timeout => exact .timeout
          | trap => exact .trap
          | resource r => exact .resource r
          | stuck => exact .stuck
        | erased =>
          simp only [rewriteCode]
          rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.arg .erased) k' (fun _ _ h => by cases h)]
          rw [Fir.eval_bindRhs (wrapAliases P) k ρ₂ J₂ x (.arg .erased) _ (fun _ _ h => by cases h)]
          have hr : Fir.evalRhs (wrapAliases P) ρ₂ (.arg .erased) = Fir.evalRhs P ρ₁ (.arg .erased) := rfl
          rw [hr]
          cases Fir.evalRhs P ρ₁ (.arg .erased) with
          | ok w =>
            simp only [Result.bind_ok]
            exact ih self base jMasks (pv.erase x) next k' (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂
              hmeasK hbn hmaxK (hag.insert_both x w) hJ
          | timeout => exact .timeout
          | trap => exact .trap
          | resource r => exact .resource r
          | stuck => exact .stuck
      | ctor c as =>
        simp only [rewriteCode]
        rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.ctor c as) k' (fun _ _ h => by cases h)]
        rw [Fir.eval_bindRhs (wrapAliases P) k ρ₂ J₂ x (.ctor c as) _ (fun _ _ h => by cases h)]
        have hr : Fir.evalRhs (wrapAliases P) ρ₂ (.ctor c as) = Fir.evalRhs P ρ₁ (.ctor c as) := by
          simp only [Fir.evalRhs, hag.evalArgs hmaxR]
        rw [hr]
        cases Fir.evalRhs P ρ₁ (.ctor c as) with
        | ok w =>
          simp only [Result.bind_ok]
          exact ih self base jMasks (pv.erase x) next k' (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂
            hmeasK hbn hmaxK (hag.insert_both x w) hJ
        | timeout => exact .timeout
        | trap => exact .trap
        | resource r => exact .resource r
        | stuck => exact .stuck
      | proj y ck i =>
        simp only [rewriteCode]
        rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.proj y ck i) k' (fun _ _ h => by cases h)]
        rw [Fir.eval_bindRhs (wrapAliases P) k ρ₂ J₂ x (.proj y ck i) _ (fun _ _ h => by cases h)]
        have hy : y < base := by simp only [maxRhsVar] at hmaxR; exact Nat.lt_of_succ_le hmaxR
        have hr : Fir.evalRhs (wrapAliases P) ρ₂ (.proj y ck i) = Fir.evalRhs P ρ₁ (.proj y ck i) := by
          simp only [Fir.evalRhs, wrapAliases_known, hag y hy]
        rw [hr]
        cases Fir.evalRhs P ρ₁ (.proj y ck i) with
        | ok w =>
          simp only [Result.bind_ok]
          exact ih self base jMasks (Src.NatSet.insert pv x) next k' (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂
            hmeasK hbn hmaxK (hag.insert_both x w) hJ
        | timeout => exact .timeout
        | trap => exact .trap
        | resource r => exact .resource r
        | stuck => exact .stuck
      | prim op as =>
        simp only [rewriteCode]
        rw [Fir.eval_bindRhs P k ρ₁ J₁ x (.prim op as) k' (fun _ _ h => by cases h)]
        rw [Fir.eval_bindRhs (wrapAliases P) k ρ₂ J₂ x (.prim op as) _ (fun _ _ h => by cases h)]
        have hr : Fir.evalRhs (wrapAliases P) ρ₂ (.prim op as) = Fir.evalRhs P ρ₁ (.prim op as) := by
          simp only [Fir.evalRhs, hag.evalArgs hmaxR]
          cases Fir.evalArgs ρ₂ as with
          | none => rfl
          | some ws => simp [Fir.primResult, Fir.boolVal, Program.ctorInfo?, wrapAliases_ctors, wrapAliases_known]
        rw [hr]
        cases Fir.evalRhs P ρ₁ (.prim op as) with
        | ok w =>
          simp only [Result.bind_ok]
          exact ih self base jMasks (pv.erase x) next k' (ρ₁.insert x w) (ρ₂.insert x w) J₁ J₂
            hmeasK hbn hmaxK (hag.insert_both x w) hJ
        | timeout => exact .timeout
        | trap => exact .trap
        | resource r => exact .resource r
        | stuck => exact .stuck

private theorem wrap_joint (P : Program) :
    ∀ k,
      (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (wrapAliases P) k g vs)) ∧
      (∀ self base jMasks pv next ρ₁ ρ₂ J₁ J₂ c,
        base ≤ next → maxCodeVar c ≤ base → AgreeBelow base ρ₁ ρ₂ →
        StackRel self (programMutMasks P) base J₁ J₂ →
        Result.Refines Eq (eval P k ρ₁ J₁ c)
          (eval (wrapAliases P) k ρ₂ J₂ (rewriteCode self (programMutMasks P) jMasks pv next c).1))
  | 0 => by
    have hCall : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (wrapAliases P) 0 g vs) := by
      intro g vs
      simp only [evalCall, wrapAliases_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, rewriteFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hCall, fun self base jMasks pv next ρ₁ ρ₂ J₁ J₂ c hbn hmax hag hJ =>
      eval_rewrite_step P 0 hCall (fun _ h => nomatch h) (c.size + jweight J₁)
        self base jMasks pv next c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hbn hmax hag hJ⟩
  | k + 1 => by
    obtain ⟨_, ihCode⟩ := wrap_joint P k
    have hCall : ∀ g vs, Result.Refines Eq (evalCall P (k + 1) g vs) (evalCall (wrapAliases P) (k + 1) g vs) := by
      intro g vs
      simp only [evalCall, wrapAliases_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, rewriteFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          have hmaxB : maxCodeVar fd.body ≤ funVarBound fd := by
            unfold funVarBound; omega
          exact ihCode g (funVarBound fd) .leaf .leaf (funVarBound fd)
            (Fir.bindAll .leaf (fd.params.map (·.1)) vs)
            (Fir.bindAll .leaf (fd.params.map (·.1)) vs)
            [] [] fd.body (Nat.le_refl _) hmaxB (AgreeBelow.refl _ _) .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hCall, fun self base jMasks pv next ρ₁ ρ₂ J₁ J₂ c hbn hmax hag hJ =>
      eval_rewrite_step P (k + 1) hCall (fun k0 hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact (wrap_joint P k0).2
        · exact ihCode)
        (c.size + jweight J₁) self base jMasks pv next c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hbn hmax hag hJ⟩

private theorem wrap_call_sim (P : Program) (f : FunId) (args : List Val) :
    Sim Eq id (fun k => evalCall P k f args) (fun k => evalCall (wrapAliases P) k f args) where
  forward k _ := ⟨k, (wrap_joint P k).1 f args⟩
  timeout k h := by
    have href := (wrap_joint P k).1 f args
    dsimp only [id] at h
    rw [h] at href
    generalize evalCall (wrapAliases P) k f args = r at href ⊢
    cases href with
    | timeout => exact .inl rfl
    | resource => exact .inr ⟨_, rfl⟩

theorem wrapAliases_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (wrapAliases P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (wrapAliases P) (r, ns))
  unfold firRun
  rw [wrapAliases_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    dsimp only
    cases hfd : P.fun? f with
    | none =>
      dsimp only
      exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      dsimp only
      rw [wrapAliases_fun?, hfd, Option.map_some]
      dsimp only [rewriteFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact wrap_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (wrap_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

/-! ## Top-level composition: `run = wrapAliases ∘ promoteJoinCaps` -/

private theorem run_call_refines (P : Program) (k : Nat) (f : FunId) (args : List Val) :
    Result.Refines Eq (evalCall P k f args) (evalCall (run P) k f args) :=
  ((promote_joint P k).1 f args |>.trans ((wrap_joint (promoteJoinCaps P) k).1 f args)).mono
    fun _ _ ⟨_, h₁, h₂⟩ => h₁.trans h₂

private theorem run_call_sim (P : Program) (f : FunId) (args : List Val) :
    Sim Eq id (fun k => evalCall P k f args) (fun k => evalCall (run P) k f args) where
  forward k _ := ⟨k, run_call_refines P k f args⟩
  timeout k h := by
    have href := run_call_refines P k f args
    dsimp only [id] at h
    rw [h] at href
    generalize evalCall (run P) k f args = r at href ⊢
    cases href with
    | timeout => exact .inl rfl
    | resource => exact .inr ⟨_, rfl⟩

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (run P) (r, ns))
  unfold firRun
  rw [run_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    dsimp only
    cases hfd : P.fun? f with
    | none =>
      dsimp only
      exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      dsimp only
      unfold run
      rw [wrapAliases_fun?, promoteJoinCaps_fun?, hfd, Option.map_some, Option.map_some]
      dsimp only [rewriteFun, promoteFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact run_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (run_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.PreLoopAlias
