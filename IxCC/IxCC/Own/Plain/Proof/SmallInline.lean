import IxCC.Own.Plain.SmallInline
import IxCC.Fir.Proof.Unfold
import IxCC.Fir.Proof.Mono
import IxCC.Fir.Proof.Lang

/-! # Soundness of certified FIR small-helper inlining (`IxCC.Own.Plain.SmallInline`)

CompCert `Inliningproof`-style decoupled proof: `ValidEnv P fenv` isolates the untrusted
`buildInlineEnv` oracle from `inlineRoundWith fenv`, and a single direction-parametric
simulation (`Matches dir`) proves both forward preservation and backward non-timeout
(yielding `Sem.Sim Eq clockMap` and `Sem.Refines P (run P)`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.SmallInline

open IxCC.Fir
open IxCC.Sem (Result Sim Lang Forall2 later)
open IxCC.Sem.Result (Agrees)

/-! ## Metadata, lookup, and oracle validity -/

theorem inlineRoundWith_size (hot : Src.NatSet) (fenv : InlineEnv) (P : Program) : (inlineRoundWith hot fenv P).size = P.size := rfl
theorem inlineRoundWith_exports (hot : Src.NatSet) (fenv : InlineEnv) (P : Program) : (inlineRoundWith hot fenv P).exports = P.exports := rfl
theorem inlineRoundWith_ctors (hot : Src.NatSet) (fenv : InlineEnv) (P : Program) : (inlineRoundWith hot fenv P).ctors = P.ctors := rfl
theorem inlineRoundWith_known (hot : Src.NatSet) (fenv : InlineEnv) (P : Program) : (inlineRoundWith hot fenv P).known = P.known := rfl
theorem pruneWith_size (keep : Src.NatSet) (P : Program) : (pruneWith keep P).size = P.size := by unfold pruneWith; split <;> rfl
theorem pruneWith_exports (keep : Src.NatSet) (P : Program) : (pruneWith keep P).exports = P.exports := by unfold pruneWith; split <;> rfl
theorem pruneWith_ctors (keep : Src.NatSet) (P : Program) : (pruneWith keep P).ctors = P.ctors := by unfold pruneWith; split <;> rfl
theorem pruneWith_known (keep : Src.NatSet) (P : Program) : (pruneWith keep P).known = P.known := by unfold pruneWith; split <;> rfl
theorem pruneUnreachable_size (P : Program) : (pruneUnreachable P).size = P.size := pruneWith_size _ P
theorem pruneUnreachable_exports (P : Program) : (pruneUnreachable P).exports = P.exports := pruneWith_exports _ P
theorem pruneUnreachable_ctors (P : Program) : (pruneUnreachable P).ctors = P.ctors := pruneWith_ctors _ P
theorem pruneUnreachable_known (P : Program) : (pruneUnreachable P).known = P.known := pruneWith_known _ P
theorem run_size (A : CopyGate.Gate) (P : Program) : (run A P).size = P.size := by
  simp only [run, pruneUnreachable_size, inlineRound, inlineRoundWith_size]
theorem run_exports (A : CopyGate.Gate) (P : Program) : (run A P).exports = P.exports := by
  simp only [run, pruneUnreachable_exports, inlineRound, inlineRoundWith_exports]
theorem run_ctors (A : CopyGate.Gate) (P : Program) : (run A P).ctors = P.ctors := by
  simp only [run, pruneUnreachable_ctors, inlineRound, inlineRoundWith_ctors]
theorem run_known (A : CopyGate.Gate) (P : Program) : (run A P).known = P.known := by
  simp only [run, pruneUnreachable_known, inlineRound, inlineRoundWith_known]

theorem evalRhs_inlineRoundWith (hot : Src.NatSet) (fenv : InlineEnv) (P : Program) (ρ : Env) (r : Rhs) :
    Fir.evalRhs (inlineRoundWith hot fenv P) ρ r = Fir.evalRhs P ρ r := by cases r <;> rfl

theorem inlineFun_params (fenv : InlineEnv) (self : FunId) (fd : Fun) (bud : Nat) :
    (inlineFun fenv self fd bud).1.params = fd.params := rfl

private theorem natMap_get?_succ {α : Type} (v : Option α) (z o : Src.NatMap α) (n : Nat) :
    (Src.NatMap.node v z o).get? (n + 1) =
      if (n + 1) % 2 = 0 then z.get? ((n + 1) / 2) else o.get? ((n + 1) / 2) := by
  conv => lhs; unfold Src.NatMap.get?
  simp

private theorem mapFunsWhere_get? (pred : FunId → Bool) (step : FunId → Fun → Nat → Fun × Nat) :
    ∀ (m : Src.NatMap Fun) (base w bud key : Nat),
      (match m.get? key with
       | none => (mapFunsWhere pred step base w bud m).1.get? key = none
       | some fd =>
         if pred (base + w * key) = true then
           ∃ bud', (mapFunsWhere pred step base w bud m).1.get? key = some (step (base + w * key) fd bud').1
         else
           (mapFunsWhere pred step base w bud m).1.get? key = some fd)
  | .leaf, _, _, _, _ => rfl
  | .node v z o, base, w, bud, key => by
    simp only [mapFunsWhere]
    cases key with
    | zero =>
      cases v with
      | none => rfl
      | some fd =>
        simp only [Nat.mul_zero, Nat.add_zero]
        by_cases hp : pred base = true
        · simp only [hp, ↓reduceIte]; exact ⟨bud, by simp [Src.NatMap.get?]⟩
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]; rfl
    | succ n =>
      let p1 := match v with
        | none => (none, bud)
        | some fd => if pred base then let (fd', b') := step base fd bud; (some fd', b') else (some fd, bud)
      rw [natMap_get?_succ, natMap_get?_succ]
      let q := (n + 1) / 2
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with hmod | hmod
      · simp only [hmod, ↓reduceIte]
        have hm := mapFunsWhere_get? pred step z base (2 * w) p1.2 q
        cases hz : z.get? q <;> simp only [hz] at hm ⊢
        · exact hm
        · have hdiv : n + 1 = 2 * q := by omega
          have hidx : base + w * (n + 1) = base + 2 * w * q := by
            rw [hdiv, ← Nat.mul_assoc, Nat.mul_comm w 2]
          rw [hidx]; exact hm
      · simp only [hmod, Nat.one_ne_zero, ↓reduceIte]
        have hm := mapFunsWhere_get? pred step o (base + w) (2 * w) (mapFunsWhere pred step base (2 * w) p1.2 z).2 q
        cases ho : o.get? q <;> simp only [ho] at hm ⊢
        · exact hm
        · have hdiv : n + 1 = 1 + 2 * q := by omega
          have hidx : base + w * (n + 1) = base + w + 2 * w * q := by
            rw [hdiv, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm w 2]
          rw [hidx]; exact hm

theorem inlineRoundWith_fun?_none (hot : Src.NatSet) (fenv : InlineEnv) (P : Program) {f : FunId}
    (h : P.fun? f = none) : (inlineRoundWith hot fenv P).fun? f = none := by
  simp only [Program.fun?, inlineRoundWith] at h ⊢
  have h1 := mapFunsWhere_get? hot.contains (inlineFun fenv) P.funs 0 1 (max minProgGrowth (P.nodes / 2)) f
  rw [h] at h1
  have h2 := mapFunsWhere_get? (fun k => !hot.contains k) (inlineFun fenv)
    (mapFunsWhere hot.contains (inlineFun fenv) 0 1 (max minProgGrowth (P.nodes / 2)) P.funs).1 0 1
    (mapFunsWhere hot.contains (inlineFun fenv) 0 1 (max minProgGrowth (P.nodes / 2)) P.funs).2 f
  rw [h1] at h2; exact h2

theorem inlineRoundWith_fun?_some (hot : Src.NatSet) (fenv : InlineEnv) (P : Program) {f : FunId} {fd : Fun}
    (h : P.fun? f = some fd) :
    ∃ bud, (inlineRoundWith hot fenv P).fun? f = some (inlineFun fenv f fd bud).1 := by
  simp only [Program.fun?, inlineRoundWith] at h ⊢
  have h1 := mapFunsWhere_get? hot.contains (inlineFun fenv) P.funs 0 1 (max minProgGrowth (P.nodes / 2)) f
  rw [h] at h1; simp only [Nat.zero_add, Nat.one_mul] at h1
  have h2 := mapFunsWhere_get? (fun k => !hot.contains k) (inlineFun fenv)
    (mapFunsWhere hot.contains (inlineFun fenv) 0 1 (max minProgGrowth (P.nodes / 2)) P.funs).1 0 1
    (mapFunsWhere hot.contains (inlineFun fenv) 0 1 (max minProgGrowth (P.nodes / 2)) P.funs).2 f
  simp only [Nat.zero_add, Nat.one_mul] at h2
  cases hh : hot.contains f with
  | true =>
    simp only [hh, ↓reduceIte] at h1; rcases h1 with ⟨b1, hb1⟩
    rw [hb1] at h2; simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
    exact ⟨b1, h2⟩
  | false =>
    simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1
    rw [h1] at h2; simp only [hh, Bool.not_false, ↓reduceIte] at h2
    exact h2

def ValidEnv (P : Program) (fenv : InlineEnv) : Prop :=
  ∀ g ic, fenv.get? g = some ic →
    P.fun? g = some ic.fd ∧ varBoundFun ic.fd ≤ ic.vars ∧ joinBoundCode ic.fd.body ≤ ic.joins ∧
    allDistinct (ic.fd.params.map (·.1)) = true ∧ hasRecJp ic.fd.body = false ∧
    (ic.straight = true → isStraightLine ic.fd.body = true) ∧
    (ic.selfRec = true → isSelfTailOnly g ic.fd.params.length ic.fd.body = true)

theorem buildInlineEnvWith_valid (A : CopyGate.Gate) (P : Program) (cyclic selfOnly : Src.NatSet) (counts : Src.NatMap Nat) :
    ValidEnv P (buildInlineEnvWith A P cyclic selfOnly counts) := by
  unfold buildInlineEnvWith; dsimp only
  suffices ∀ (xs : List (FunId × Fun)) (acc : InlineEnv),
      (∀ p ∈ xs, P.fun? p.1 = some p.2) → ValidEnv P acc →
      ValidEnv P (xs.foldl (fun env (g, fd) =>
        if allDistinct (fd.params.map (·.1)) && !hasRecJp fd.body && !hasWrittenContract fd then
          let c := codeCost fd.body
          if !cyclic.contains g then
            let straight := isStraightLine fd.body
            let smallOk := (straight && c ≤ maxSmallSize) || c ≤ 32
            let singleOk := counts.getD g 0 == 1 && !(Src.NatSet.ofList P.exports).contains g && c ≤ maxSingleUseSize
            let leafOk := counts.getD g 0 ≤ 2 && !(Src.NatSet.ofList P.exports).contains g && c ≤ 280 && isLeafCode fd.body
            if (smallOk || singleOk || leafOk) && (straight || !hasCloCtor fd.body) then
              env.insert g ⟨fd, varBoundFun fd, joinBoundCode fd.body, straight, c, false,
                CopyGate.denied A P fd.key⟩
            else env
          else if selfOnly.contains g && !(Src.NatSet.ofList P.exports).contains g && !hasCloCtor fd.body &&
              isSelfTailOnly g fd.params.length fd.body && hasSelfTcall g fd.body && hasRet fd.body &&
              returnsLocalCtor P.known .leaf fd.body && c ≤ maxSelfRecSize && counts.getD g 0 ≤ 2 then
            env.insert g ⟨fd, varBoundFun fd, joinBoundCode fd.body, false, c, true,
              CopyGate.denied A P fd.key⟩
          else env
        else env) acc) by
    refine this P.funList .leaf (fun p hp => ?_) (fun _ _ h => by simp [Src.NatMap.get?] at h)
    unfold Program.funList at hp
    rcases List.mem_filterMap.mp hp with ⟨f, _, hf⟩
    cases hfp : P.fun? f with
    | none => simp [hfp] at hf
    | some fd => simp [hfp] at hf; subst hf; exact hfp
  intro xs; induction xs with
  | nil => intro acc _ hAcc; exact hAcc
  | cons p rest ih =>
    intro acc hMem hAcc; rcases p with ⟨g0, fd0⟩
    refine ih _ (fun q hq => hMem q (List.mem_cons_of_mem _ hq)) ?_
    dsimp only; split
    · rename_i hCond; split
      · split
        · intro g ic hGet
          by_cases hEq : g = g0
          · subst hEq; rw [Src.NatMap.get?_insert_self] at hGet; cases hGet
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
            exact ⟨hMem (g, fd0) (List.mem_cons_self ..), Nat.le_refl _, Nat.le_refl _,
              hCond.1.1, hCond.1.2, fun h => h, fun h => nomatch h⟩
          · rw [Src.NatMap.get?_insert_ne _ _ hEq] at hGet; exact hAcc g ic hGet
        · exact hAcc
      · split
        · rename_i hSelf
          intro g ic hGet
          by_cases hEq : g = g0
          · subst hEq; rw [Src.NatMap.get?_insert_self] at hGet; cases hGet
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond hSelf
            exact ⟨hMem (g, fd0) (List.mem_cons_self ..), Nat.le_refl _, Nat.le_refl _,
              hCond.1.1, hCond.1.2, fun h => Bool.false_ne_true h |>.elim, fun _ => hSelf.1.1.1.1.1.2⟩
          · rw [Src.NatMap.get?_insert_ne _ _ hEq] at hGet; exact hAcc g ic hGet
        · exact hAcc
    · exact hAcc

theorem buildInlineEnv_valid (A : CopyGate.Gate) (P : Program) : ValidEnv P (buildInlineEnv A P) :=
  buildInlineEnvWith_valid A P _ _ _

private theorem pickCallee_spec {P : Program} {fenv : InlineEnv} (hValid : ValidEnv P fenv)
    {self : FunId} {st : ExpSt} {g : FunId} {nArgs extra : Nat} {allowSelfRec : Bool}
    {ic : InlineCallee} {cost : Nat}
    (hPick : pickCallee fenv self st g nArgs extra allowSelfRec = some (ic, cost)) :
    P.fun? g = some ic.fd ∧ nArgs = ic.fd.params.length ∧
    varBoundFun ic.fd ≤ ic.vars ∧ joinBoundCode ic.fd.body ≤ ic.joins ∧
    allDistinct (ic.fd.params.map (·.1)) = true ∧ hasRecJp ic.fd.body = false ∧
    (ic.straight = true → isStraightLine ic.fd.body = true) ∧
    (ic.selfRec = true → isSelfTailOnly g ic.fd.params.length ic.fd.body = true) ∧
    (allowSelfRec = false → ic.selfRec = false) := by
  unfold pickCallee at hPick
  cases hg : fenv.get? g with
  | none => simp [hg] at hPick
  | some ic' =>
    simp only [hg] at hPick; split at hPick
    · rename_i hCond; simp only [Option.some.injEq, Prod.mk.injEq] at hPick
      rcases hPick with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hValid g ic' hg with ⟨hFun, hV, hJ, hD, hR, hS, hSR⟩
      refine ⟨hFun, hCond.1.1.1.2, hV, hJ, hD, hR, hS, hSR, fun hNo => ?_⟩
      have hOr := hCond.1.1.2
      simp only [hNo, Bool.false_or, Bool.not_eq_true'] at hOr
      exact hOr
    · simp at hPick

/-! ## Supply monotonicity, shift invariants, and join lookup -/

mutual
theorem expandCode_supply_le (fenv : InlineEnv) (self : FunId) :
    ∀ (c : Code) (st : ExpSt), st.vOff ≤ (expandCode fenv self st c).2.vOff ∧ st.jOff ≤ (expandCode fenv self st c).2.jOff
  | .bind _ (.call g as) k, st => by
    simp only [expandCode]
    cases pickCallee fenv self st g as.length
        (match fenv.get? g with | some ic => if ic.straight then 0 else if ic.selfRec then 4 else 2 | none => 0) true with
    | none => exact expandCode_supply_le fenv self k st
    | some p =>
      rcases p with ⟨ic, cost⟩; dsimp only; split
      · have hk := expandCode_supply_le fenv self k ⟨st.vOff + ic.vars + 1, st.jOff + 2 + ic.joins, st.callerSz + cost, st.progRem - cost⟩
        exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hk.1,
          Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _)) hk.2⟩
      · split
        · have hk := expandCode_supply_le fenv self k ⟨st.vOff + ic.vars, st.jOff, st.callerSz + cost, st.progRem - cost⟩
          exact ⟨Nat.le_trans (Nat.le_add_right _ _) hk.1, hk.2⟩
        · have hk := expandCode_supply_le fenv self k ⟨st.vOff + ic.vars + 1, st.jOff + 1 + ic.joins, st.callerSz + cost, st.progRem - cost⟩
          exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hk.1,
            Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) hk.2⟩
  | .bind _ (.arg _) k, st | .bind _ (.ctor _ _) k, st | .bind _ (.proj _ _ _) k, st | .bind _ (.prim _ _) k, st =>
    expandCode_supply_le fenv self k st
  | .jp _ _ _ b k, st => by
    simp only [expandCode]
    have hb := expandCode_supply_le fenv self b st
    have hk := expandCode_supply_le fenv self k (expandCode fenv self st b).2
    exact ⟨Nat.le_trans hb.1 hk.1, Nat.le_trans hb.2 hk.2⟩
  | .jmp _ _, _ | .ret _, _ | .trap, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | .case _ alts d, st => by
    simp only [expandCode]
    have ha := expandAlts_supply_le fenv self alts st
    have hd := expandOpt_supply_le fenv self d (expandAlts fenv self st alts).2
    exact ⟨Nat.le_trans ha.1 hd.1, Nat.le_trans ha.2 hd.2⟩
  | .tcall g as, st => by
    simp only [expandCode]
    cases pickCallee fenv self st g as.length 0 false with
    | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | some _ => exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
theorem expandAlts_supply_le (fenv : InlineEnv) (self : FunId) :
    ∀ (alts : List Alt) (st : ExpSt), st.vOff ≤ (expandAlts fenv self st alts).2.vOff ∧ st.jOff ≤ (expandAlts fenv self st alts).2.jOff
  | [], _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | .mk _ b :: r, st => by
    simp only [expandAlts]
    have hb := expandCode_supply_le fenv self b st
    have hr := expandAlts_supply_le fenv self r (expandCode fenv self st b).2
    exact ⟨Nat.le_trans hb.1 hr.1, Nat.le_trans hb.2 hr.2⟩
theorem expandOpt_supply_le (fenv : InlineEnv) (self : FunId) :
    ∀ (d : Option Code) (st : ExpSt), st.vOff ≤ (expandOpt fenv self st d).2.vOff ∧ st.jOff ≤ (expandOpt fenv self st d).2.jOff
  | none, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | some c, st => expandCode_supply_le fenv self c st
end

def EnvAgreeBelow (v0 : Nat) (ρ₁ ρ₂ : Env) : Prop := ∀ x, x < v0 → ρ₁.get? x = ρ₂.get? x
def DomBelow (vOff : Nat) (ρ : Env) : Prop := ∀ x, vOff ≤ x → ρ.get? x = none
def EnvShifted (vOff : Nat) (ρc ρh : Env) : Prop := ∀ y, ρc.get? y = ρh.get? (vOff + y)
def JDomBelow (jOff : Nat) (J : List JEntry) : Prop := ∀ e ∈ J, e.id < jOff

private theorem EnvAgreeBelow.insert {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂) (x : Var) (v : Val) :
    EnvAgreeBelow v0 (ρ₁.insert x v) (ρ₂.insert x v) := fun y hy => by
  by_cases heq : y = x
  · subst heq; simp [Src.NatMap.get?_insert_self]
  · simp [Src.NatMap.get?_insert_ne _ _ heq, h y hy]

private theorem EnvAgreeBelow.insert_ge {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂)
    {x : Var} (hx : v0 ≤ x) (v : Val) : EnvAgreeBelow v0 ρ₁ (ρ₂.insert x v) := fun y hy => by
  rw [Src.NatMap.get?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hx))]; exact h y hy

private theorem EnvAgreeBelow.bindAll {v0 : Nat} : ∀ (ps : List Var) (vs : List Val) {ρ₁ ρ₂ : Env},
    EnvAgreeBelow v0 ρ₁ ρ₂ → EnvAgreeBelow v0 (Fir.bindAll ρ₁ ps vs) (Fir.bindAll ρ₂ ps vs)
  | p :: ps, v :: vs, _, _, h => EnvAgreeBelow.bindAll ps vs (h.insert p v)
  | [], _, _, _, h | _ :: _, [], _, _, h => h

private theorem DomBelow.mono {v1 v2 : Nat} {ρ : Env} (h : DomBelow v1 ρ) (hle : v1 ≤ v2) : DomBelow v2 ρ :=
  fun x hx => h x (Nat.le_trans hle hx)

private theorem DomBelow.insert {vOff : Nat} {ρ : Env} (h : DomBelow vOff ρ) {x : Var} (hx : x < vOff) (v : Val) :
    DomBelow vOff (ρ.insert x v) := fun y hy => by
  rw [Src.NatMap.get?_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hx hy))]; exact h y hy

private theorem DomBelow.bindAll {vOff : Nat} : ∀ (ps : List Var) (vs : List Val) {ρ : Env},
    DomBelow vOff ρ → varBoundList ps ≤ vOff → DomBelow vOff (Fir.bindAll ρ ps vs)
  | p :: ps, v :: vs, _, h, hB => by
    simp only [varBoundList, Nat.max_le] at hB
    exact DomBelow.bindAll ps vs (h.insert (Nat.lt_of_succ_le hB.1) v) hB.2
  | [], _, _, h, _ | _ :: _, [], _, h, _ => h

private theorem bindAll_dom_of_ge {vOff gV : Nat} : ∀ (ps : List Var) (vs : List Val) {ρ : Env},
    DomBelow (vOff + gV) ρ → varBoundList ps ≤ gV → DomBelow (vOff + gV) (Fir.bindAll ρ (ps.map (vOff + ·)) vs)
  | p :: ps, v :: vs, _, h, hB => by
    simp only [varBoundList, Nat.max_le] at hB
    exact bindAll_dom_of_ge ps vs (h.insert (Nat.add_lt_add_left (Nat.lt_of_succ_le hB.1) vOff) v) hB.2
  | [], _, _, h, _ | _ :: _, [], _, h, _ => h

private theorem EnvShifted.of_domBelow {vOff : Nat} {ρ : Env} (h : DomBelow vOff ρ) :
    EnvShifted vOff .leaf ρ := fun y => by rw [Src.NatMap.get?, h (vOff + y) (Nat.le_add_right _ _)]

private theorem EnvShifted.insert {vOff : Nat} {ρc ρh : Env} (h : EnvShifted vOff ρc ρh) (y : Var) (v : Val) :
    EnvShifted vOff (ρc.insert y v) (ρh.insert (vOff + y) v) := fun z => by
  by_cases heq : z = y
  · subst heq; simp [Src.NatMap.get?_insert_self]
  · rw [Src.NatMap.get?_insert_ne _ _ heq,
      Src.NatMap.get?_insert_ne _ _ (fun hEq => heq (Nat.add_left_cancel hEq))]; exact h z

private theorem EnvShifted.bindAll {vOff : Nat} : ∀ (ps : List Var) (vs : List Val) {ρc ρh : Env},
    EnvShifted vOff ρc ρh → EnvShifted vOff (Fir.bindAll ρc ps vs) (Fir.bindAll ρh (ps.map (vOff + ·)) vs)
  | p :: ps, v :: vs, _, _, h => EnvShifted.bindAll ps vs (h.insert p v)
  | [], _, _, _, h | _ :: _, [], _, _, h => h

private theorem arg_eval_agree {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂)
    {a : Arg} (ha : varBoundArg a ≤ v0) : a.eval ρ₁ = a.eval ρ₂ := by
  cases a with | var x => simp [Arg.eval, h x (Nat.lt_of_succ_le ha)] | _ => rfl

private theorem evalArgs_agree {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂) :
    ∀ {as : List Arg}, varBoundArgs as ≤ v0 → Fir.evalArgs ρ₁ as = Fir.evalArgs ρ₂ as
  | [], _ => rfl
  | a :: r, hB => by
    simp only [varBoundArgs, Nat.max_le] at hB
    simp only [Fir.evalArgs, arg_eval_agree h hB.1, evalArgs_agree h hB.2]

private theorem evalRhs_agree {Q : Program} {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂)
    {r : Rhs} (hr : varBoundRhs r ≤ v0) : Fir.evalRhs Q ρ₁ r = Fir.evalRhs Q ρ₂ r := by
  cases r with
  | arg a => simp [Fir.evalRhs, arg_eval_agree h hr]
  | ctor _ as | prim _ as => simp [Fir.evalRhs, evalArgs_agree h hr]
  | proj x _ _ => simp [Fir.evalRhs, h x (Nat.lt_of_succ_le hr)]
  | call _ _ => rfl

private theorem shiftArg_eval {vOff : Nat} {ρc ρh : Env} (h : EnvShifted vOff ρc ρh) (a : Arg) :
    (shiftArg vOff a).eval ρh = a.eval ρc := by
  cases a with | var x => simp [shiftArg, Arg.eval, h x] | _ => rfl

private theorem shiftArgs_eval {vOff : Nat} {ρc ρh : Env} (h : EnvShifted vOff ρc ρh) :
    ∀ (as : List Arg), Fir.evalArgs ρh (shiftArgs vOff as) = Fir.evalArgs ρc as
  | [] => rfl | a :: r => by simp [shiftArgs, Fir.evalArgs, shiftArg_eval h a, shiftArgs_eval h r]

private theorem shiftRhs_eval {Q : Program} {vOff : Nat} {ρc ρh : Env} (h : EnvShifted vOff ρc ρh) (r : Rhs) :
    Fir.evalRhs Q ρh (shiftRhs vOff r) = Fir.evalRhs Q ρc r := by
  cases r with
  | arg a => simp [shiftRhs, Fir.evalRhs, shiftArg_eval h a]
  | ctor _ as | prim _ as => simp [shiftRhs, Fir.evalRhs, shiftArgs_eval h as]
  | proj x _ _ => simp [shiftRhs, Fir.evalRhs, h x]
  | call _ _ => rfl

private theorem eval_bindParams_some (Q : Program) (k : Nat) {v0 vOff : Nat} (hv : v0 ≤ vOff) :
    ∀ (ps : List Var) (as : List Arg) (ρ₁ ρ₂ : Env) (J : List JEntry) (body : Code) (vs : List Val),
      ps.length = as.length → varBoundArgs as ≤ v0 → EnvAgreeBelow v0 ρ₁ ρ₂ →
      Fir.evalArgs ρ₁ as = some vs →
      EnvAgreeBelow v0 ρ₁ (Fir.bindAll ρ₂ (ps.map (vOff + ·)) vs) ∧
        Fir.eval Q k ρ₂ J (bindParams vOff ps as body) = Fir.eval Q k (Fir.bindAll ρ₂ (ps.map (vOff + ·)) vs) J body
  | [], [], _, _, _, _, vs, _, _, hAg, hArgs => by
    simp only [Fir.evalArgs, Option.some.injEq] at hArgs; subst hArgs; exact ⟨hAg, rfl⟩
  | p :: ps, a :: as, ρ₁, ρ₂, J, body, vs, hLen, hB, hAg, hArgs => by
    simp only [varBoundArgs, Nat.max_le] at hB; rw [evalArgs_cons] at hArgs
    cases ha : a.eval ρ₁ with
    | none => simp [ha] at hArgs
    | some v =>
      simp only [ha, Option.bind_some] at hArgs
      cases hRest : Fir.evalArgs ρ₁ as with
      | none => simp [hRest] at hArgs
      | some ws =>
        simp only [hRest, Option.map_some, Option.some.injEq] at hArgs; subst hArgs
        have ha2 : a.eval ρ₂ = some v := by rw [← arg_eval_agree hAg hB.1, ha]
        have hStep := eval_bindParams_some Q k hv ps as ρ₁ (ρ₂.insert (vOff + p) v) J body ws
          (Nat.succ.inj hLen) hB.2 (hAg.insert_ge (Nat.le_trans hv (Nat.le_add_right _ _)) v) hRest
        refine ⟨hStep.1, ?_⟩
        rw [bindParams, eval_bind_arg, evalRhs_arg, ha2]; exact hStep.2
  | [], _ :: _, _, _, _, _, _, hLen, _, _, _ | _ :: _, [], _, _, _, _, _, hLen, _, _, _ => by simp at hLen

private theorem eval_bindParams_none (Q : Program) (k : Nat) {v0 vOff : Nat} (hv : v0 ≤ vOff) :
    ∀ (ps : List Var) (as : List Arg) (ρ₁ ρ₂ : Env) (J : List JEntry) (body : Code),
      ps.length = as.length → varBoundArgs as ≤ v0 → EnvAgreeBelow v0 ρ₁ ρ₂ →
      Fir.evalArgs ρ₁ as = none →
      Fir.eval Q k ρ₂ J (bindParams vOff ps as body) = .stuck
  | [], [], _, _, _, _, _, _, _, hNone => by simp [Fir.evalArgs] at hNone
  | p :: ps, a :: as, ρ₁, ρ₂, J, body, hLen, hB, hAg, hNone => by
    simp only [varBoundArgs, Nat.max_le] at hB; rw [evalArgs_cons] at hNone
    rw [bindParams, eval_bind_arg, evalRhs_arg, ← arg_eval_agree hAg hB.1]
    cases ha : a.eval ρ₁ with
    | none => rfl
    | some v =>
      simp only [ha, Option.bind_some] at hNone
      cases hRest : Fir.evalArgs ρ₁ as with
      | some ws => simp [hRest] at hNone
      | none =>
        exact eval_bindParams_none Q k hv ps as ρ₁ (ρ₂.insert (vOff + p) v) J body (Nat.succ.inj hLen) hB.2
          (hAg.insert_ge (Nat.le_trans hv (Nat.le_add_right _ _)) v) hRest
  | [], _ :: _, _, _, _, _, hLen, _, _, _ | _ :: _, [], _, _, _, _, hLen, _, _, _ => by simp at hLen

private theorem lookupJ_none_of_domBelow {jOff j : Nat} {J : List JEntry}
    (h : JDomBelow jOff J) (hj : jOff ≤ j) : Fir.lookupJ j J = none := by
  induction J with
  | nil => rfl
  | cons e rest ih =>
    have hne : e.id ≠ j := Nat.ne_of_lt (Nat.lt_of_lt_of_le (h e (List.mem_cons_self ..)) hj)
    simp only [Fir.lookupJ, hne, ↓reduceIte]
    exact ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-! ## Unified direction-parametric simulation (`Matches dir`) -/

def roundClock (k : Nat) : Nat := 2 * k + 2
def dirClock (dir : Bool) (n : Nat) : Nat := if dir then n else roundClock n
def Matches (dir : Bool) (r₁ r₂ : Result Val) : Prop := if dir then Agrees r₂ r₁ else Agrees r₁ r₂

private theorem Matches.refl {dir : Bool} {r : Result Val} : Matches dir r r := by cases dir <;> exact Agrees.refl _

private theorem Matches.bind {dir : Bool} {a₁ a₂ : Result Val} {b₁ b₂ : Val → Result Val}
    (ha : Matches dir a₁ a₂) (hb : ∀ v, Matches dir (b₁ v) (b₂ v)) : Matches dir (a₁.bind b₁) (a₂.bind b₂) := by
  cases dir <;> exact Agrees.bind ha fun v _ => hb v

private theorem Matches.bind_same {dir : Bool} {a : Result Val} {b₁ b₂ : Val → Result Val}
    (hb : ∀ v, Matches dir (b₁ v) (b₂ v)) : Matches dir (a.bind b₁) (a.bind b₂) := Matches.bind Matches.refl hb

private theorem Matches.bind_opt {α : Type} {dir : Bool} (o : Option α) {b₁ b₂ : α → Result Val}
    (hb : ∀ v, Matches dir (b₁ v) (b₂ v)) : Matches dir ((Result.ofOption o).bind b₁) ((Result.ofOption o).bind b₂) := by
  cases o with
  | none => exact Matches.refl
  | some v => exact hb v

private theorem Matches.mono_left {Q : Program} {k₁ k₁' : Nat} {ρ : Env} {J : List JEntry} {c : Code} {r₂ : Result Val}
    (hle : k₁ ≤ k₁') (hm : Matches false (Fir.eval Q k₁ ρ J c) r₂) : Matches false (Fir.eval Q k₁' ρ J c) r₂ :=
  Agrees.trans (Fir.eval_mono Q ρ J c hle) hm

private theorem Matches.mono_call_right {Q : Program} {k₂ k₂' : Nat} {f : FunId} {vs : List Val} {r₁ : Result Val}
    (hle : k₂ ≤ k₂') (hm : Matches true r₁ (Fir.evalCall Q k₂ f vs)) : Matches true r₁ (Fir.evalCall Q k₂' f vs) :=
  Agrees.trans (Fir.evalCall_mono Q f vs hle) hm

private def applyCont (retJoin : Option (JoinId × Var)) (cont : Val → Result Val) (r : Result Val) : Result Val :=
  match retJoin with | none => r | some _ => r.bind cont

private theorem applyCont_bind {α : Type} (retJoin : Option (JoinId × Var)) (cont : Val → Result Val)
    (a : Result α) (b : α → Result Val) : applyCont retJoin cont (a.bind b) = a.bind fun v => applyCont retJoin cont (b v) := by
  cases retJoin with | none => rfl | some _ => cases a <;> rfl

private theorem applyCont_nonOk {dir : Bool} (retJoin : Option (JoinId × Var)) (cont : Val → Result Val)
    (r : Result Val) (hr : ∀ v, r ≠ .ok v) : Matches dir (applyCont retJoin cont r) r := by
  cases r with
  | ok v => exact absurd rfl (hr v)
  | _ => cases retJoin <;> exact Matches.refl

private def ContMatches (dir : Bool) (P' : Program) (k₂ : Nat) (retJoin : Option (JoinId × Var))
    (tailJ : List JEntry) (cont : Val → Result Val) : Prop :=
  ∀ jRet vTmp, retJoin = some (jRet, vTmp) →
    ∃ x eEnv eBody rest, Fir.lookupJ jRet tailJ = some ({ id := jRet, charged := false, env := eEnv, params := [x], body := eBody, isRec := false }, rest) ∧
      ∀ v, Matches dir (cont v) (Fir.eval P' k₂ (eEnv.insert x v) rest eBody)

private def RetTailOk (jOff : Nat) (retJoin : Option (JoinId × Var)) (tailJ : List JEntry) : Prop :=
  JDomBelow jOff tailJ ∧ ∀ jRet vTmp, retJoin = some (jRet, vTmp) → jRet < jOff

/-! ## Splicing simulation (`eval_splice_sim` and `eval_spliceStraight_sim`) -/

private inductive ShiftJStack (P P' : Program) (dir : Bool) (k₁ k₂ vOff jOff : Nat)
    (retJoin : Option (JoinId × Var)) (tailJ : List JEntry) (cont : Val → Result Val) :
    List JEntry → List JEntry → Prop where
  | nil : ShiftJStack P P' dir k₁ k₂ vOff jOff retJoin tailJ cont [] []
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      e₂.id = jOff + e₁.id → e₂.params = e₁.params.map (vOff + ·) →
      e₁.charged = false → e₂.charged = false → e₁.isRec = false → e₂.isRec = false →
      EnvShifted vOff e₁.env e₂.env →
      (∀ ρc' ρh', EnvShifted vOff ρc' ρh' →
        Matches dir (applyCont retJoin cont (Fir.eval P k₁ ρc' r₁ e₁.body))
          (Fir.eval P' k₂ ρh' (r₂ ++ tailJ) e₂.body)) →
      ShiftJStack P P' dir k₁ k₂ vOff jOff retJoin tailJ cont r₁ r₂ →
      ShiftJStack P P' dir k₁ k₂ vOff jOff retJoin tailJ cont (e₁ :: r₁) (e₂ :: r₂)

private theorem lookupJ_shiftStack {P P' : Program} {dir : Bool} {k₁ k₂ vOff jOff : Nat}
    {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (hTail : JDomBelow jOff tailJ) (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, ShiftJStack P P' dir k₁ k₂ vOff jOff retJoin tailJ cont J₁ J₂ →
      match Fir.lookupJ j J₁ with
      | none => Fir.lookupJ (jOff + j) (J₂ ++ tailJ) = none
      | some (e₁, r₁) => ∃ e₂ r₂, Fir.lookupJ (jOff + j) (J₂ ++ tailJ) = some (e₂, r₂ ++ tailJ) ∧
          e₂.params = e₁.params.map (vOff + ·) ∧ e₁.charged = false ∧ e₂.charged = false ∧
          e₁.isRec = false ∧ e₂.isRec = false ∧ EnvShifted vOff e₁.env e₂.env ∧
          (∀ ρc' ρh', EnvShifted vOff ρc' ρh' →
            Matches dir (applyCont retJoin cont (Fir.eval P k₁ ρc' r₁ e₁.body))
              (Fir.eval P' k₂ ρh' (r₂ ++ tailJ) e₂.body))
  | [], [], .nil => lookupJ_none_of_domBelow hTail (Nat.le_add_right _ _)
  | e₁ :: _, e₂ :: _, .cons hid hps hc1 hc2 hr1 hr2 henv hbody hrest => by
    simp only [List.cons_append, Fir.lookupJ]
    by_cases heq : e₁.id = j
    · subst heq; simp only [hid, ↓reduceIte]; exact ⟨e₂, _, rfl, hps, hc1, hc2, hr1, hr2, henv, hbody⟩
    · have h2 : e₂.id ≠ jOff + j := by rw [hid]; exact fun h => heq (Nat.add_left_cancel h)
      simp only [heq, h2, ↓reduceIte]; exact lookupJ_shiftStack hTail j hrest

private theorem lookupJ_retStack {P P' : Program} {dir : Bool} {k₁ k₂ vOff jOff jRet : Nat}
    {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val} (hLt : jRet < jOff) :
    ∀ {J₁ J₂ : List JEntry}, ShiftJStack P P' dir k₁ k₂ vOff jOff retJoin tailJ cont J₁ J₂ →
      Fir.lookupJ jRet (J₂ ++ tailJ) = Fir.lookupJ jRet tailJ
  | [], [], .nil => rfl
  | _ :: _, e₂ :: _, .cons hid _ _ _ _ _ _ _ hrest => by
    have hne : e₂.id ≠ jRet := Nat.ne_of_gt (Nat.lt_of_lt_of_le hLt (hid ▸ Nat.le_add_right _ _))
    simp only [List.cons_append, Fir.lookupJ, hne, ↓reduceIte]; exact lookupJ_retStack hLt hrest

mutual
private theorem eval_splice_sim {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} {dir : Bool} {k₁ k₂ : Nat}
    (ihCall : ∀ h ws, Matches dir (Fir.evalCall P k₁ h ws) (Fir.evalCall (inlineRoundWith hot fenv P) k₂ h ws))
    {vOff jOff : Nat} {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (hRet : RetTailOk jOff retJoin tailJ) (hCont : ContMatches dir (inlineRoundWith hot fenv P) k₂ retJoin tailJ cont) :
    ∀ (c : Code) (ρc ρh : Env) (J₁ J₂ : List JEntry),
      hasRecJp c = false → EnvShifted vOff ρc ρh →
      ShiftJStack P (inlineRoundWith hot fenv P) dir k₁ k₂ vOff jOff retJoin tailJ cont J₁ J₂ →
      Matches dir (applyCont retJoin cont (Fir.eval P k₁ ρc J₁ c))
        (Fir.eval (inlineRoundWith hot fenv P) k₂ ρh (J₂ ++ tailJ) (spliceCallee vOff jOff retJoin c))
  | .bind y r body, ρc, ρh, J₁, J₂, hnr, hSh, hJ => by
    cases r with
    | call h bs =>
      rw [spliceCallee, shiftRhs, eval_bindCall, eval_bindCall, shiftArgs_eval hSh, applyCont_bind]
      refine Matches.bind_opt _ fun ws => ?_; rw [applyCont_bind]
      exact Matches.bind (ihCall h ws) fun v =>
        eval_splice_sim ihCall hRet hCont body _ _ J₁ J₂ hnr (hSh.insert y v) hJ
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      rw [spliceCallee, eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h),
        eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h),
        evalRhs_inlineRoundWith, shiftRhs_eval hSh, applyCont_bind]
      exact Matches.bind_same fun v =>
        eval_splice_sim ihCall hRet hCont body _ _ J₁ J₂ hnr (hSh.insert y v) hJ
  | .jp j ps rec b body, ρc, ρh, J₁, J₂, hnr, hSh, hJ => by
    simp only [hasRecJp, Bool.or_eq_false_iff] at hnr
    rcases hnr with ⟨⟨rfl, hnrB⟩, hnrBody⟩
    rw [spliceCallee, eval_jp, eval_jp]
    exact eval_splice_sim ihCall hRet hCont body ρc ρh _ _ hnrBody hSh
      (.cons rfl rfl rfl rfl rfl rfl hSh (fun ρc' ρh' h => eval_splice_sim ihCall hRet hCont b ρc' ρh' J₁ J₂ hnrB h hJ) hJ)
  | .jmp j as, ρc, ρh, J₁, J₂, _, hSh, hJ => by
    rw [spliceCallee, eval_jmp, eval_jmp, shiftArgs_eval hSh]
    have hLk := lookupJ_shiftStack hRet.1 j hJ
    cases hL : Fir.lookupJ j J₁ with
    | none => simp only [hL] at hLk; rw [hLk]; exact applyCont_nonOk retJoin cont .stuck (by simp)
    | some pair =>
      rcases pair with ⟨e₁, r₁⟩; simp only [hL] at hLk
      rcases hLk with ⟨e₂, r₂, hLk2, hps, hc1, hc2, hr1, hr2, henv, hbody⟩
      rw [hLk2, Result.ofOption, Result.bind_ok, Result.ofOption, Result.bind_ok, applyCont_bind]
      refine Matches.bind_opt _ fun vs => ?_
      simp only [jumpTo, hps, List.length_map, hc1, hc2, JEntry.after, hr1, hr2]
      by_cases hLen : vs.length = e₁.params.length
      · simp only [hLen, ↓reduceIte]; exact hbody _ _ (henv.bindAll e₁.params vs)
      · simp only [hLen, ↓reduceIte]; exact applyCont_nonOk retJoin cont .stuck (by simp)
  | .case y alts d, ρc, ρh, J₁, J₂, hnr, hSh, hJ => by
    simp only [hasRecJp, Bool.or_eq_false_iff] at hnr
    rw [spliceCallee, eval_case, eval_case, ← hSh y, inlineRoundWith_known, applyCont_bind]
    refine Matches.bind_opt _ fun val => ?_
    cases hKey : val.asCtor P.known with
    | none => exact applyCont_nonOk retJoin cont .stuck (by simp)
    | some pair => exact eval_spliceAlts_sim ihCall hRet hCont alts pair.1 d ρc ρh J₁ J₂ hnr.1 hnr.2 hSh hJ
  | .ret a, ρc, ρh, J₁, J₂, _, hSh, hJ => by
    simp only [spliceCallee, eval_ret]
    cases hRJ : retJoin with
    | none => rw [eval_ret, shiftArg_eval hSh]; exact Matches.refl
    | some pair =>
      rcases pair with ⟨jRet, vTmp⟩; rw [eval_jmp, lookupJ_retStack (hRet.2 jRet vTmp hRJ) hJ]
      rcases hCont jRet vTmp hRJ with ⟨x, eEnv, eBody, rest, hLk, hM⟩
      simp only [hLk, Result.ofOption, Result.bind_ok, Fir.evalArgs, shiftArg_eval hSh, applyCont]
      cases ha : a.eval ρc with
      | none => exact Matches.refl
      | some v => simp only [Result.bind_ok, jumpTo, JEntry.after, Fir.bindAll]; exact hM v
  | .tcall h bs, ρc, ρh, J₁, J₂, _, hSh, hJ => by
    simp only [spliceCallee, eval_tcall]
    cases hRJ : retJoin with
    | none => rw [eval_tcall, shiftArgs_eval hSh, applyCont]; exact Matches.bind_opt _ (ihCall h)
    | some pair =>
      rcases pair with ⟨jRet, vTmp⟩
      rw [eval_bindCall, shiftArgs_eval hSh, applyCont_bind]
      refine Matches.bind_opt _ fun ws => ?_; simp only [applyCont]
      refine Matches.bind (ihCall h ws) fun v => ?_
      rw [eval_jmp, lookupJ_retStack (hRet.2 jRet vTmp hRJ) hJ]
      rcases hCont jRet vTmp hRJ with ⟨x, eEnv, eBody, rest, hLk, hM⟩
      simp only [hLk, Result.ofOption, Result.bind_ok, Fir.evalArgs, Arg.eval, Src.NatMap.get?_insert_self,
        jumpTo, JEntry.after, Fir.bindAll]
      exact hM v
  | .trap, _, _, _, _, _, _, _ => by
    simp only [spliceCallee, eval_trap]; exact applyCont_nonOk retJoin cont .trap (by simp)
termination_by c => sizeOf c

private theorem eval_spliceAlts_sim {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} {dir : Bool} {k₁ k₂ : Nat}
    (ihCall : ∀ h ws, Matches dir (Fir.evalCall P k₁ h ws) (Fir.evalCall (inlineRoundWith hot fenv P) k₂ h ws))
    {vOff jOff : Nat} {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (hRet : RetTailOk jOff retJoin tailJ) (hCont : ContMatches dir (inlineRoundWith hot fenv P) k₂ retJoin tailJ cont) :
    ∀ (alts : List Alt) (key : Key.CtorKey) (d : Option Code) (ρc ρh : Env) (J₁ J₂ : List JEntry),
      hasRecJpAlts alts = false → hasRecJpOpt d = false → EnvShifted vOff ρc ρh →
      ShiftJStack P (inlineRoundWith hot fenv P) dir k₁ k₂ vOff jOff retJoin tailJ cont J₁ J₂ →
      Matches dir (applyCont retJoin cont (Fir.evalAlts P k₁ ρc J₁ key alts d))
        (Fir.evalAlts (inlineRoundWith hot fenv P) k₂ ρh (J₂ ++ tailJ) key
          (spliceCalleeAlts vOff jOff retJoin alts) (spliceCalleeOpt vOff jOff retJoin d))
  | [], key, d, ρc, ρh, J₁, J₂, _, hnrD, hSh, hJ => by
    rw [spliceCalleeAlts, evalAlts_nil, evalAlts_nil]
    cases d with
    | none => exact applyCont_nonOk retJoin cont .stuck (by simp)
    | some dc => exact eval_splice_sim ihCall hRet hCont dc ρc ρh J₁ J₂ hnrD hSh hJ
  | .mk ck b :: r, key, d, ρc, ρh, J₁, J₂, hnr, hnrD, hSh, hJ => by
    simp only [hasRecJpAlts, Bool.or_eq_false_iff] at hnr
    rw [spliceCalleeAlts, evalAlts_cons, evalAlts_cons]
    by_cases hEq : ck = key
    · simp only [hEq, ↓reduceIte]; exact eval_splice_sim ihCall hRet hCont b ρc ρh J₁ J₂ hnr.1 hSh hJ
    · simp only [hEq, ↓reduceIte]; exact eval_spliceAlts_sim ihCall hRet hCont r key d ρc ρh J₁ J₂ hnr.2 hnrD hSh hJ
termination_by alts _ d => sizeOf alts + sizeOf d
end

private def LoopMatches (P : Program) (P' : Program) (g : FunId) (nParams k₁ k₂ jOff jLoop : Nat)
    (retJoin : Option (JoinId × Var)) (tailJ : List JEntry) (cont : Val → Result Val) : Prop :=
  jLoop < jOff ∧
  ∃ eLoop rest, Fir.lookupJ jLoop tailJ = some (eLoop, rest) ∧
    ∀ ws, ws.length = nParams →
      Matches false (applyCont retJoin cont (Fir.evalCall P k₁ g ws)) (jumpTo P' k₂ eLoop rest ws)

mutual
private theorem eval_spliceSelfRec_sim {P : Program} {hot : Src.NatSet} {fenv : InlineEnv}
    {g : FunId} {nParams k₁ k₂ vOff jOff jLoop : Nat}
    {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (ihCall : ∀ h ws, Matches false (Fir.evalCall P k₁ h ws) (Fir.evalCall (inlineRoundWith hot fenv P) k₂ h ws))
    (hRet : RetTailOk jOff retJoin tailJ)
    (hCont : ContMatches false (inlineRoundWith hot fenv P) k₂ retJoin tailJ cont)
    (hLoop : LoopMatches P (inlineRoundWith hot fenv P) g nParams k₁ k₂ jOff jLoop retJoin tailJ cont) :
    ∀ (c : Code) (ρc ρh : Env) (J₁ J₂ : List JEntry),
      hasRecJp c = false → isSelfTailOnly g nParams c = true → EnvShifted vOff ρc ρh →
      ShiftJStack P (inlineRoundWith hot fenv P) false k₁ k₂ vOff jOff retJoin tailJ cont J₁ J₂ →
      Matches false (applyCont retJoin cont (Fir.eval P k₁ ρc J₁ c))
        (Fir.eval (inlineRoundWith hot fenv P) k₂ ρh (J₂ ++ tailJ) (spliceSelfRec g vOff jOff jLoop retJoin c))
  | .bind y r body, ρc, ρh, J₁, J₂, hnr, hst, hSh, hJ => by
    cases r with
    | call h bs =>
      simp only [isSelfTailOnly, Bool.and_eq_true] at hst
      rw [spliceSelfRec, shiftRhs, eval_bindCall, eval_bindCall, shiftArgs_eval hSh, applyCont_bind]
      refine Matches.bind_opt _ fun ws => ?_; rw [applyCont_bind]
      exact Matches.bind (ihCall h ws) fun v =>
        eval_spliceSelfRec_sim ihCall hRet hCont hLoop body _ _ J₁ J₂ hnr hst.2 (hSh.insert y v) hJ
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      simp only [isSelfTailOnly] at hst
      rw [spliceSelfRec, eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h),
        eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h),
        evalRhs_inlineRoundWith, shiftRhs_eval hSh, applyCont_bind]
      exact Matches.bind_same fun v =>
        eval_spliceSelfRec_sim ihCall hRet hCont hLoop body _ _ J₁ J₂ hnr hst (hSh.insert y v) hJ
  | .jp j ps rec b body, ρc, ρh, J₁, J₂, hnr, hst, hSh, hJ => by
    simp only [hasRecJp, Bool.or_eq_false_iff] at hnr
    simp only [isSelfTailOnly, Bool.and_eq_true] at hst
    rcases hnr with ⟨⟨rfl, hnrB⟩, hnrBody⟩
    rw [spliceSelfRec, eval_jp, eval_jp]
    exact eval_spliceSelfRec_sim ihCall hRet hCont hLoop body ρc ρh _ _ hnrBody hst.2 hSh
      (.cons rfl rfl rfl rfl rfl rfl hSh (fun ρc' ρh' h =>
        eval_spliceSelfRec_sim ihCall hRet hCont hLoop b ρc' ρh' J₁ J₂ hnrB hst.1 h hJ) hJ)
  | .jmp j as, ρc, ρh, J₁, J₂, _, _, hSh, hJ => by
    rw [spliceSelfRec, eval_jmp, eval_jmp, shiftArgs_eval hSh]
    have hLk := lookupJ_shiftStack hRet.1 j hJ
    cases hL : Fir.lookupJ j J₁ with
    | none => simp only [hL] at hLk; rw [hLk]; exact applyCont_nonOk retJoin cont .stuck (by simp)
    | some pair =>
      rcases pair with ⟨e₁, r₁⟩; simp only [hL] at hLk
      rcases hLk with ⟨e₂, r₂, hLk2, hps, hc1, hc2, hr1, hr2, henv, hbody⟩
      rw [hLk2, Result.ofOption, Result.bind_ok, Result.ofOption, Result.bind_ok, applyCont_bind]
      refine Matches.bind_opt _ fun vs => ?_
      simp only [jumpTo, hps, List.length_map, hc1, hc2, JEntry.after, hr1, hr2]
      by_cases hLen : vs.length = e₁.params.length
      · simp only [hLen, ↓reduceIte]; exact hbody _ _ (henv.bindAll e₁.params vs)
      · simp only [hLen, ↓reduceIte]; exact applyCont_nonOk retJoin cont .stuck (by simp)
  | .case y alts d, ρc, ρh, J₁, J₂, hnr, hst, hSh, hJ => by
    simp only [hasRecJp, Bool.or_eq_false_iff] at hnr
    simp only [isSelfTailOnly, Bool.and_eq_true] at hst
    rw [spliceSelfRec, eval_case, eval_case, ← hSh y, inlineRoundWith_known, applyCont_bind]
    refine Matches.bind_opt _ fun val => ?_
    cases hKey : val.asCtor P.known with
    | none => exact applyCont_nonOk retJoin cont .stuck (by simp)
    | some pair =>
      exact eval_spliceSelfRecAlts_sim ihCall hRet hCont hLoop alts pair.1 d ρc ρh J₁ J₂ hnr.1 hnr.2 hst.1 hst.2 hSh hJ
  | .ret a, ρc, ρh, J₁, J₂, _, _, hSh, hJ => by
    simp only [spliceSelfRec, eval_ret]
    cases hRJ : retJoin with
    | none => rw [eval_ret, shiftArg_eval hSh]; exact Matches.refl
    | some pair =>
      rcases pair with ⟨jRet, vTmp⟩; rw [eval_jmp, lookupJ_retStack (hRet.2 jRet vTmp hRJ) hJ]
      rcases hCont jRet vTmp hRJ with ⟨x, eEnv, eBody, rest, hLk, hM⟩
      simp only [hLk, Result.ofOption, Result.bind_ok, Fir.evalArgs, shiftArg_eval hSh, applyCont]
      cases ha : a.eval ρc with
      | none => exact Matches.refl
      | some v => simp only [Result.bind_ok, jumpTo, JEntry.after, Fir.bindAll]; exact hM v
  | .tcall h bs, ρc, ρh, J₁, J₂, _, hst, hSh, hJ => by
    simp only [spliceSelfRec, eval_tcall]
    by_cases hEq : h = g
    · subst hEq
      simp only [isSelfTailOnly, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hst
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [eval_jmp, lookupJ_retStack hLoop.1 hJ, shiftArgs_eval hSh]
      rcases hLoop.2 with ⟨eLoop, rest, hLk, hJm⟩
      rw [hLk, Result.ofOption, Result.bind_ok]
      cases hA : Fir.evalArgs ρc bs with
      | none => exact applyCont_nonOk retJoin cont .stuck (by simp)
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok]
        have hLen : ws.length = nParams := by rw [Fir.evalArgs_length ρc hA, hst]
        exact hJm ws hLen
    · simp only [beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]
      cases hRJ : retJoin with
      | none => rw [eval_tcall, shiftArgs_eval hSh, applyCont]; exact Matches.bind_opt _ (ihCall h)
      | some pair =>
        rcases pair with ⟨jRet, vTmp⟩
        rw [eval_bindCall, shiftArgs_eval hSh, applyCont_bind]
        refine Matches.bind_opt _ fun ws => ?_; simp only [applyCont]
        refine Matches.bind (ihCall h ws) fun v => ?_
        rw [eval_jmp, lookupJ_retStack (hRet.2 jRet vTmp hRJ) hJ]
        rcases hCont jRet vTmp hRJ with ⟨x, eEnv, eBody, rest, hLk, hM⟩
        simp only [hLk, Result.ofOption, Result.bind_ok, Fir.evalArgs, Arg.eval, Src.NatMap.get?_insert_self,
          jumpTo, JEntry.after, Fir.bindAll]
        exact hM v
  | .trap, _, _, _, _, _, _, _, _ => by
    simp only [spliceSelfRec, eval_trap]; exact applyCont_nonOk retJoin cont .trap (by simp)
termination_by c => sizeOf c

private theorem eval_spliceSelfRecAlts_sim {P : Program} {hot : Src.NatSet} {fenv : InlineEnv}
    {g : FunId} {nParams k₁ k₂ vOff jOff jLoop : Nat}
    {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (ihCall : ∀ h ws, Matches false (Fir.evalCall P k₁ h ws) (Fir.evalCall (inlineRoundWith hot fenv P) k₂ h ws))
    (hRet : RetTailOk jOff retJoin tailJ)
    (hCont : ContMatches false (inlineRoundWith hot fenv P) k₂ retJoin tailJ cont)
    (hLoop : LoopMatches P (inlineRoundWith hot fenv P) g nParams k₁ k₂ jOff jLoop retJoin tailJ cont) :
    ∀ (alts : List Alt) (key : Key.CtorKey) (d : Option Code) (ρc ρh : Env) (J₁ J₂ : List JEntry),
      hasRecJpAlts alts = false → hasRecJpOpt d = false →
      isSelfTailOnlyAlts g nParams alts = true → isSelfTailOnlyOpt g nParams d = true →
      EnvShifted vOff ρc ρh →
      ShiftJStack P (inlineRoundWith hot fenv P) false k₁ k₂ vOff jOff retJoin tailJ cont J₁ J₂ →
      Matches false (applyCont retJoin cont (Fir.evalAlts P k₁ ρc J₁ key alts d))
        (Fir.evalAlts (inlineRoundWith hot fenv P) k₂ ρh (J₂ ++ tailJ) key
          (spliceSelfRecAlts g vOff jOff jLoop retJoin alts) (spliceSelfRecOpt g vOff jOff jLoop retJoin d))
  | [], key, d, ρc, ρh, J₁, J₂, _, hnrD, _, hstD, hSh, hJ => by
    rw [spliceSelfRecAlts, evalAlts_nil, evalAlts_nil]
    cases d with
    | none => exact applyCont_nonOk retJoin cont .stuck (by simp)
    | some dc => exact eval_spliceSelfRec_sim ihCall hRet hCont hLoop dc ρc ρh J₁ J₂ hnrD hstD hSh hJ
  | .mk ck b :: r, key, d, ρc, ρh, J₁, J₂, hnr, hnrD, hst, hstD, hSh, hJ => by
    simp only [hasRecJpAlts, Bool.or_eq_false_iff] at hnr
    simp only [isSelfTailOnlyAlts, Bool.and_eq_true] at hst
    rw [spliceSelfRecAlts, evalAlts_cons, evalAlts_cons]
    by_cases hEq : ck = key
    · simp only [hEq, ↓reduceIte]; exact eval_spliceSelfRec_sim ihCall hRet hCont hLoop b ρc ρh J₁ J₂ hnr.1 hst.1 hSh hJ
    · simp only [hEq, ↓reduceIte]; exact eval_spliceSelfRecAlts_sim ihCall hRet hCont hLoop r key d ρc ρh J₁ J₂ hnr.2 hnrD hst.2 hstD hSh hJ
termination_by alts _ d => sizeOf alts + sizeOf d
end

private theorem eval_spliceStraight_sim {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} {dir : Bool} {k₁ k₂ vOff gV : Nat}
    (ihCall : ∀ h ws, Matches dir (Fir.evalCall P k₁ h ws) (Fir.evalCall (inlineRoundWith hot fenv P) k₂ h ws))
    {x : Var} {k' : Code} {J₂ : List JEntry} {cont : Val → Result Val} :
    ∀ (c : Code) (ρc ρh : Env),
      isStraightLine c = true → varBoundCode c ≤ gV → EnvShifted vOff ρc ρh → DomBelow (vOff + gV) ρh →
      (∀ ρh' v, EnvAgreeBelow vOff ρh ρh' → DomBelow (vOff + gV) ρh' →
        Matches dir (cont v) (Fir.eval (inlineRoundWith hot fenv P) k₂ (ρh'.insert x v) J₂ k')) →
      Matches dir ((Fir.eval P k₁ ρc [] c).bind cont)
        (Fir.eval (inlineRoundWith hot fenv P) k₂ ρh J₂ (spliceStraight vOff x k' c))
  | .ret a, ρc, ρh, _, _, hSh, hDom, hK => by
    rw [spliceStraight, eval_ret, eval_bind_arg, evalRhs_arg, shiftArg_eval hSh]
    exact Matches.bind_opt _ fun v => hK ρh v (fun _ _ => rfl) hDom
  | .tcall h bs, ρc, ρh, _, _, hSh, hDom, hK => by
    rw [spliceStraight, eval_tcall, eval_bindCall, shiftArgs_eval hSh, Result.bind_assoc]
    exact Matches.bind_opt _ fun ws => Matches.bind (ihCall h ws) fun v => hK ρh v (fun _ _ => rfl) hDom
  | .bind y r body, ρc, ρh, hSt, hB, hSh, hDom, hK => by
    simp only [varBoundCode, Nat.max_le] at hB
    have hK' : ∀ v ρh' w, EnvAgreeBelow vOff (ρh.insert (vOff + y) v) ρh' → DomBelow (vOff + gV) ρh' →
        Matches dir (cont w) (Fir.eval (inlineRoundWith hot fenv P) k₂ (ρh'.insert x w) J₂ k') :=
      fun v ρh' w hAg hD => hK ρh' w (fun z hz => by
        rw [← hAg z hz, Src.NatMap.get?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hz (Nat.le_add_right _ _)))]) hD
    have hDomIns : ∀ v, DomBelow (vOff + gV) (ρh.insert (vOff + y) v) := fun v =>
      hDom.insert (Nat.add_lt_add_left (Nat.lt_of_succ_le hB.1) vOff) v
    cases r with
    | call h bs =>
      rw [spliceStraight, shiftRhs, eval_bindCall, eval_bindCall, shiftArgs_eval hSh, Result.bind_assoc]
      refine Matches.bind_opt _ fun ws => ?_; rw [Result.bind_assoc]
      exact Matches.bind (ihCall h ws) fun v =>
        eval_spliceStraight_sim ihCall body _ _ hSt hB.2.2 (hSh.insert y v) (hDomIns v) (hK' v)
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      rw [spliceStraight, eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h),
        eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h),
        evalRhs_inlineRoundWith, shiftRhs_eval hSh, Result.bind_assoc]
      exact Matches.bind_same fun v =>
        eval_spliceStraight_sim ihCall body _ _ hSt hB.2.2 (hSh.insert y v) (hDomIns v) (hK' v)
  | .jp .., _, _, hSt, _, _, _, _ | .jmp .., _, _, hSt, _, _, _, _ | .case .., _, _, hSt, _, _, _, _ | .trap, _, _, hSt, _, _, _, _ => by
    simp [isStraightLine] at hSt

/-! ## Expansion simulation (`eval_expand_with_stack` and `eval_all`) -/

def ExpandJRel (fenv : InlineEnv) (self : FunId) (v0 j0 : Nat) (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₁.id < j0 ∧ e₂.charged = e₁.charged ∧ e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
  varBoundList e₁.params ≤ v0 ∧ varBoundCode e₁.body ≤ v0 ∧ joinBoundCode e₁.body ≤ j0 ∧
  EnvAgreeBelow v0 e₁.env e₂.env ∧
  ∃ st st', v0 ≤ st.vOff ∧ j0 ≤ st.jOff ∧ DomBelow st.vOff e₂.env ∧ expandCode fenv self st e₁.body = (e₂.body, st')

private theorem ExpandJRel.after {fenv : InlineEnv} {self : FunId} {v0 j0 : Nat} {e₁ e₂ : JEntry}
    (he : ExpandJRel fenv self v0 j0 e₁ e₂) {r₁ r₂ : List JEntry}
    (hr : Forall2 (ExpandJRel fenv self v0 j0) r₁ r₂) :
    Forall2 (ExpandJRel fenv self v0 j0) (e₁.after r₁) (e₂.after r₂) := by
  simp only [JEntry.after, he.2.2.2.2.1]; cases hRec : e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨he.1, he.2.1, rfl, he.2.2.2.1, rfl, he.2.2.2.2.2⟩ hr

private theorem JDomBelow_of_expand {fenv : InlineEnv} {self : FunId} {v0 j0 : Nat} :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ → JDomBelow j0 J₂
  | [], [], .nil => fun _ h => nomatch h
  | _ :: _, _ :: _, .cons he hrest => fun e h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact he.1 ▸ he.2.1
    · exact JDomBelow_of_expand hrest e h'

private inductive ExpandJStack (P P' : Program) (fenv : InlineEnv) (self : FunId) (dir : Bool) (n v0 j0 : Nat) :
    List JEntry → List JEntry → Prop where
  | nil : ExpandJStack P P' fenv self dir n v0 j0 [] []
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      ExpandJRel fenv self v0 j0 e₁ e₂ →
      (e₁.charged = false → ∀ ρ₁' ρ₂', EnvAgreeBelow v0 ρ₁' ρ₂' →
        (∃ st st', v0 ≤ st.vOff ∧ j0 ≤ st.jOff ∧ DomBelow st.vOff ρ₂' ∧ expandCode fenv self st e₁.body = (e₂.body, st')) →
        Matches dir (Fir.eval P (dirClock dir n) ρ₁' (e₁.after r₁) e₁.body) (Fir.eval P' n ρ₂' (e₂.after r₂) e₂.body)) →
      ExpandJStack P P' fenv self dir n v0 j0 r₁ r₂ →
      ExpandJStack P P' fenv self dir n v0 j0 (e₁ :: r₁) (e₂ :: r₂)

private theorem ExpandJStack.toForall2 {P P' : Program} {fenv : InlineEnv} {self : FunId} {dir : Bool} {n v0 j0 : Nat} :
    ∀ {J₁ J₂}, ExpandJStack P P' fenv self dir n v0 j0 J₁ J₂ → Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons he _ hr => .cons he hr.toForall2

private theorem lookupJ_expandStack {P P' : Program} {fenv : InlineEnv} {self : FunId} {dir : Bool} {n v0 j0 : Nat} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, ExpandJStack P P' fenv self dir n v0 j0 J₁ J₂ →
      match Fir.lookupJ j J₁ with
      | none => Fir.lookupJ j J₂ = none
      | some (e₁, r₁) => ∃ e₂ r₂, Fir.lookupJ j J₂ = some (e₂, r₂) ∧ ExpandJRel fenv self v0 j0 e₁ e₂ ∧
          Forall2 (ExpandJRel fenv self v0 j0) r₁ r₂ ∧
          (e₁.charged = false → ∀ ρ₁' ρ₂', EnvAgreeBelow v0 ρ₁' ρ₂' →
            (∃ st st', v0 ≤ st.vOff ∧ j0 ≤ st.jOff ∧ DomBelow st.vOff ρ₂' ∧ expandCode fenv self st e₁.body = (e₂.body, st')) →
            Matches dir (Fir.eval P (dirClock dir n) ρ₁' (e₁.after r₁) e₁.body) (Fir.eval P' n ρ₂' (e₂.after r₂) e₂.body))
  | [], [], .nil => rfl
  | e₁ :: _, e₂ :: _, .cons he hU hrest => by
    simp only [Fir.lookupJ]
    by_cases heq : e₁.id = j
    · subst heq; simp only [he.1, ↓reduceIte]; exact ⟨e₂, _, rfl, he, hrest.toForall2, hU⟩
    · have h2 : e₂.id ≠ j := he.1 ▸ heq
      simp only [heq, h2, ↓reduceIte]; exact lookupJ_expandStack j hrest

private theorem evalCall_step {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} {dir : Bool} {m : Nat}
    (ihExp : ∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      Matches dir (Fir.eval P (dirClock dir m) ρ₁ J₁ c) (Fir.eval (inlineRoundWith hot fenv P) m ρ₂ J₂ c'))
    (f : FunId) (args : List Val) :
    Matches dir (Fir.evalCall P (dirClock dir m + 1) f args) (Fir.evalCall (inlineRoundWith hot fenv P) (m + 1) f args) := by
  let P' := inlineRoundWith hot fenv P
  rw [evalCall_eq, evalCall_eq]
  cases hf : P.fun? f with
  | none => rw [inlineRoundWith_fun?_none hot fenv P hf]; exact Matches.refl
  | some fd =>
    rcases inlineRoundWith_fun?_some hot fenv P hf with ⟨bud, hf'⟩
    rw [hf']; simp only [Result.ofOption, Result.bind_ok, callFun, inlineFun_params]
    by_cases hLen : args.length = fd.params.length
    · simp only [hLen, ↓reduceIte, later, inlineFun]
      have hV0 : varBoundFun fd ≤ max fd.vars (varBoundFun fd) := Nat.le_max_right _ _
      have hVPar : varBoundList (fd.params.map (·.1)) ≤ max fd.vars (varBoundFun fd) := Nat.le_trans (Nat.le_max_left _ _) hV0
      have hVBody : varBoundCode fd.body ≤ max fd.vars (varBoundFun fd) := Nat.le_trans (Nat.le_max_right _ _) hV0
      exact ihExp f (max fd.vars (varBoundFun fd)) (max fd.joins (joinBoundCode fd.body))
        ⟨max fd.vars (varBoundFun fd), max fd.joins (joinBoundCode fd.body), codeCost fd.body,
          match fd.key with | .dispatch _ => 0 | _ => bud⟩
        fd.body _ _ _ _ [] [] rfl hVBody (Nat.le_max_right _ _) (Nat.le_refl _) (Nat.le_refl _)
        (fun _ _ => rfl) (DomBelow.bindAll (fd.params.map (·.1)) args (fun _ _ => rfl) hVPar) .nil
    · simp only [hLen, ↓reduceIte]; exact Matches.refl

private theorem ihSpliceCall_lem {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} {dir : Bool} {n : Nat}
    (ihCall : ∀ m < n, ∀ f args, Matches dir (Fir.evalCall P (dirClock dir m) f args) (Fir.evalCall (inlineRoundWith hot fenv P) m f args))
    (ihExp : ∀ m < n, ∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      Matches dir (Fir.eval P (dirClock dir m) ρ₁ J₁ c) (Fir.eval (inlineRoundWith hot fenv P) m ρ₂ J₂ c'))
    (hOk : dir = false ∨ n > 0) (h : FunId) (ws : List Val) :
    Matches dir (Fir.evalCall P (dirClock dir n - 1) h ws) (Fir.evalCall (inlineRoundWith hot fenv P) n h ws) := by
  cases dir with
  | true =>
    cases n with
    | zero => rcases hOk with h | h <;> simp at h
    | succ m =>
      simp only [dirClock, ↓reduceIte, Nat.add_sub_cancel]
      exact Matches.mono_call_right (Nat.le_succ m) (ihCall m (Nat.lt_succ_self m) h ws)
  | false =>
    cases n with
    | zero =>
      rw [evalCall_eq, evalCall_eq]
      cases hf : P.fun? h with
      | none => rw [inlineRoundWith_fun?_none hot fenv P hf]; exact Matches.refl
      | some fd =>
        rcases inlineRoundWith_fun?_some hot fenv P hf with ⟨_, hf'⟩
        rw [hf']; simp only [Result.ofOption, Result.bind_ok, callFun, inlineFun_params]
        by_cases hLen : ws.length = fd.params.length
        · simp only [hLen, ↓reduceIte]; exact Agrees.of_timeout
        · simp only [hLen, ↓reduceIte]; exact Matches.refl
    | succ m =>
      have hEq : dirClock false (m + 1) - 1 = dirClock false m + 1 := by simp [dirClock, roundClock]; omega
      rw [hEq]; exact evalCall_step (ihExp m (Nat.lt_succ_self m)) h ws

mutual
private theorem eval_expand_with_stack {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} (hValid : ValidEnv P fenv) {n : Nat}
    (ihCall : ∀ m < n, ∀ f args, Matches false (Fir.evalCall P (dirClock false m) f args) (Fir.evalCall (inlineRoundWith hot fenv P) m f args))
    (ihExp : ∀ m < n, ∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      Matches false (Fir.eval P (dirClock false m) ρ₁ J₁ c) (Fir.eval (inlineRoundWith hot fenv P) m ρ₂ J₂ c'))
    (ihSelfCall : ∀ f args, Matches false (Fir.evalCall P (dirClock false n) f args) (Fir.evalCall (inlineRoundWith hot fenv P) n f args))
    {self : FunId} {v0 j0 : Nat} :
    ∀ (c : Code) (st : ExpSt) (c' : Code) (st' : ExpSt) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      ExpandJStack P (inlineRoundWith hot fenv P) fenv self false n v0 j0 J₁ J₂ →
      Matches false (Fir.eval P (dirClock false n) ρ₁ J₁ c) (Fir.eval (inlineRoundWith hot fenv P) n ρ₂ J₂ c')
  | .bind x r k, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, hJ, hv, hj, hAg, hDom, hJS => by
    let P' := inlineRoundWith hot fenv P
    simp only [varBoundCode, Nat.max_le] at hV; rcases hV with ⟨hVx, hVr, hVk⟩
    cases r with
    | call g as =>
      simp only [expandCode] at hExp
      split at hExp
      · rename_i ic cost hP
        rcases pickCallee_spec hValid hP with ⟨hFun, hArity, hGV, _, _, hNR, hStr, hSR, _⟩
        have hVPar : varBoundList (ic.fd.params.map (·.1)) ≤ ic.vars := Nat.le_trans (Nat.le_max_left _ _) hGV
        have hVBody : varBoundCode ic.fd.body ≤ ic.vars := Nat.le_trans (Nat.le_max_right _ _) hGV
        have hPSLen : (ic.fd.params.map (·.1)).length = as.length := by simp [hArity]
        rw [eval_bindCall]
        cases hRec : ic.selfRec with
        | true =>
          simp only [hRec, ↓reduceIte] at hExp
          cases hk : expandCode fenv self ⟨st.vOff + ic.vars + 1, st.jOff + 2 + ic.joins, st.callerSz + cost, st.progRem - cost⟩ k with
          | mk k' st1 =>
            simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
            let eRet : JEntry := { id := st.jOff, charged := false, env := ρ₂, params := [x], body := k', isRec := false }
            let body' := spliceSelfRec g st.vOff (st.jOff + 2) (st.jOff + 1) (some (st.jOff, st.vOff + ic.vars)) ic.fd.body
            let ps' := (ic.fd.params.map (·.1)).map (st.vOff + ·)
            let eLoopC : JEntry := { id := st.jOff + 1, charged := true, env := ρ₂, params := ps', body := body', isRec := true }
            rw [eval_jp, eval_jp, eval_jmp, evalArgs_agree hAg hVr]
            simp only [Fir.lookupJ, ↓reduceIte, Result.ofOption, Result.bind_ok]
            cases hA : Fir.evalArgs ρ₂ as with
            | none => exact Matches.refl
            | some vs =>
              simp only [Result.bind_ok, jumpTo, JEntry.after, Bool.false_eq_true, ↓reduceIte]
              have hLenVs : vs.length = ic.fd.params.length := by
                rw [Fir.evalArgs_length ρ₂ hA, hArity]
              have hLenPs' : vs.length = ((ic.fd.params.map (·.1)).map (st.vOff + ·)).length := by simp [hLenVs]
              simp only [hLenPs', ↓reduceIte]
              have hTailJ : JDomBelow (st.jOff + 2) (eLoopC :: eRet :: J₂) := fun e he => by
                rcases List.mem_cons.mp he with rfl | he1
                · exact Nat.lt_succ_self (st.jOff + 1)
                · rcases List.mem_cons.mp he1 with rfl | he2
                  · exact Nat.lt_trans (Nat.lt_succ_self st.jOff) (Nat.lt_succ_self (st.jOff + 1))
                  · have hlt := Nat.lt_of_lt_of_le (JDomBelow_of_expand hJS.toForall2 e he2) hj
                    exact Nat.lt_trans hlt (Nat.lt_trans (Nat.lt_succ_self st.jOff) (Nat.lt_succ_self (st.jOff + 1)))
              have hv1 : v0 ≤ st.vOff + ic.vars + 1 := Nat.le_trans hv (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
              have hj1 : j0 ≤ st.jOff + 2 + ic.joins := Nat.le_trans hj (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))
              have hContAt : ∀ j ≤ n, ContMatches false P' j (some (st.jOff, st.vOff + ic.vars))
                  (eLoopC :: eRet :: J₂) (fun v => Fir.eval P (dirClock false n) (ρ₁.insert x v) J₁ k) := by
                intro j hjn jR vT hEq; cases hEq
                refine ⟨x, ρ₂, k', J₂, by simp [Fir.lookupJ, eLoopC, eRet], fun v => ?_⟩
                by_cases hlt : j < n
                · have hM := ihExp j hlt self v0 j0 _ k k' st1 (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
                    hk hVk hJ hv1 hj1 (hAg.insert x v)
                    ((hDom.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))).insert
                      (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) hv1) v) hJS.toForall2
                  exact Matches.mono_left (by simp [dirClock, roundClock]; omega) hM
                · have hEqJ : j = n := by omega
                  subst hEqJ
                  exact eval_expand_with_stack hValid ihCall ihExp ihSelfCall k _ k' st1 _ _ J₁ J₂
                    hk hVk hJ hv1 hj1 (hAg.insert x v)
                    ((hDom.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))).insert
                      (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) hv1) v) hJS
              have hRunLoop : ∀ j ≤ n, ∀ ws, ws.length = ic.fd.params.length →
                  Matches false
                    (applyCont (some (st.jOff, st.vOff + ic.vars))
                      (fun v => Fir.eval P (dirClock false n) (ρ₁.insert x v) J₁ k)
                      (Fir.eval P (dirClock false j - 1) (Fir.bindAll .leaf (ic.fd.params.map (·.1)) ws) [] ic.fd.body))
                    (Fir.eval P' j (Fir.bindAll ρ₂ ps' ws) (eLoopC :: eRet :: J₂) body') := by
                intro j; induction j with
                | zero =>
                  intro h0 ws hws
                  have hCall0 : ∀ h us, Matches false (Fir.evalCall P (dirClock false 0 - 1) h us) (Fir.evalCall P' 0 h us) :=
                    ihSpliceCall_lem (dir := false) (n := 0) (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) (Or.inl rfl)
                  have hLoop0 : LoopMatches P P' g ic.fd.params.length (dirClock false 0 - 1) 0
                      (st.jOff + 2) (st.jOff + 1) (some (st.jOff, st.vOff + ic.vars)) (eLoopC :: eRet :: J₂)
                      (fun v => Fir.eval P (dirClock false n) (ρ₁.insert x v) J₁ k) := by
                    refine ⟨Nat.lt_succ_self (st.jOff + 1), eLoopC, eRet :: J₂, by simp [Fir.lookupJ, eLoopC], fun us hus => ?_⟩
                    have hLu : us.length = ps'.length := by simp [ps', hus]
                    simp only [jumpTo, eLoopC, hLu, ↓reduceIte]
                    exact Agrees.of_timeout
                  exact eval_spliceSelfRec_sim hCall0
                    ⟨hTailJ, fun _ _ hE => by cases hE; exact Nat.lt_trans (Nat.lt_succ_self st.jOff) (Nat.lt_succ_self (st.jOff + 1))⟩
                    (hContAt 0 h0) hLoop0 ic.fd.body _ _ [] [] hNR (hSR hRec)
                    ((EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) ws) .nil
                | succ m ihJ =>
                  intro hmn ws hws
                  have hCallM : ∀ h us, Matches false (Fir.evalCall P (dirClock false (m + 1) - 1) h us) (Fir.evalCall P' (m + 1) h us) :=
                    ihSpliceCall_lem (dir := false) (n := m + 1)
                      (fun m' hm' => ihCall m' (by omega))
                      (fun m' hm' => ihExp m' (by omega)) (Or.inl rfl)
                  have hLoopM : LoopMatches P P' g ic.fd.params.length (dirClock false (m + 1) - 1) (m + 1)
                      (st.jOff + 2) (st.jOff + 1) (some (st.jOff, st.vOff + ic.vars)) (eLoopC :: eRet :: J₂)
                      (fun v => Fir.eval P (dirClock false n) (ρ₁.insert x v) J₁ k) := by
                    refine ⟨Nat.lt_succ_self (st.jOff + 1), eLoopC, eRet :: J₂, by simp [Fir.lookupJ, eLoopC], fun us hus => ?_⟩
                    have hLu : us.length = ps'.length := by simp [ps', hus]
                    simp only [jumpTo, eLoopC, hLu, ↓reduceIte, later, JEntry.after]
                    rw [evalCall_of P _ hFun, callFun]
                    simp only [hus, ↓reduceIte]
                    have hClkM : dirClock false (m + 1) - 1 = (dirClock false (m + 1) - 2) + 1 := by
                      simp [dirClock, roundClock]
                    rw [hClkM, later]
                    have hStep := ihJ (by omega) us hus
                    have hMono : Agrees
                        (Fir.eval P (dirClock false (m + 1) - 2) (Fir.bindAll .leaf (ic.fd.params.map (·.1)) us) [] ic.fd.body)
                        (Fir.eval P (dirClock false m - 1) (Fir.bindAll .leaf (ic.fd.params.map (·.1)) us) [] ic.fd.body) :=
                      Fir.eval_mono P _ [] ic.fd.body (by simp [dirClock, roundClock]; omega)
                    exact Agrees.trans (Agrees.bind hMono fun _ _ => Agrees.refl _) hStep
                  exact eval_spliceSelfRec_sim hCallM
                    ⟨hTailJ, fun _ _ hE => by cases hE; exact Nat.lt_trans (Nat.lt_succ_self st.jOff) (Nat.lt_succ_self (st.jOff + 1))⟩
                    (hContAt (m + 1) hmn) hLoopM ic.fd.body _ _ [] [] hNR (hSR hRec)
                    ((EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) ws) .nil
              rw [evalCall_of P _ hFun, callFun]
              simp only [hLenVs, ↓reduceIte]
              have hClk : dirClock false n = (dirClock false n - 1) + 1 := by simp [dirClock, roundClock]
              conv => lhs; arg 1; rw [hClk, later]
              exact hRunLoop n (Nat.le_refl n) vs hLenVs
        | false =>
          simp only [hRec, Bool.false_eq_true, ↓reduceIte] at hExp
          cases hS : ic.straight with
          | true =>
            simp only [hS, ↓reduceIte] at hExp
            cases hk : expandCode fenv self ⟨st.vOff + ic.vars, st.jOff, st.callerSz + cost, st.progRem - cost⟩ k with
            | mk k' st1 =>
              simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
              cases hA : Fir.evalArgs ρ₁ as with
              | none => rw [eval_bindParams_none P' n hv _ _ ρ₁ ρ₂ J₂ _ hPSLen hVr hAg hA]; exact Matches.refl
              | some vs =>
                simp only [Result.ofOption, Result.bind_ok]
                have hBP := eval_bindParams_some P' n hv _ _ ρ₁ ρ₂ J₂ (spliceStraight st.vOff x k' ic.fd.body) vs hPSLen hVr hAg hA
                rw [hBP.2, evalCall_of P _ hFun, callFun]
                have hLenVs : vs.length = ic.fd.params.length := by rw [Fir.evalArgs_length ρ₁ hA, hArity]
                simp only [hLenVs, ↓reduceIte]
                have hClk : dirClock false n = (dirClock false n - 1) + 1 := by simp [dirClock, roundClock]
                rw [hClk, later, ← hClk]
                have hSh := (EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) vs
                have hDom' := bindAll_dom_of_ge (ic.fd.params.map (·.1)) vs (hDom.mono (Nat.le_add_right _ _)) hVPar
                refine eval_spliceStraight_sim (ihSpliceCall_lem ihCall ihExp (Or.inl rfl)) ic.fd.body _ _ (hStr hS) hVBody hSh hDom' ?_
                intro ρh' v hAgH hDomH
                have hAgSub : EnvAgreeBelow v0 ρ₁ ρh' := fun z hz => by rw [hBP.1 z hz, hAgH z (Nat.lt_of_lt_of_le hz hv)]
                exact eval_expand_with_stack hValid ihCall ihExp ihSelfCall k _ k' st1 _ _ J₁ J₂ hk hVk hJ
                  (Nat.le_trans hv (Nat.le_add_right _ _)) hj (hAgSub.insert x v)
                  (hDomH.insert (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) (Nat.le_trans hv (Nat.le_add_right _ _))) v) hJS
          | false =>
            simp only [hS, Bool.false_eq_true, ↓reduceIte] at hExp
            cases hk : expandCode fenv self ⟨st.vOff + ic.vars + 1, st.jOff + 1 + ic.joins, st.callerSz + cost, st.progRem - cost⟩ k with
            | mk k' st1 =>
              simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
              rw [eval_jp]
              cases hA : Fir.evalArgs ρ₁ as with
              | none => rw [eval_bindParams_none P' n hv _ _ ρ₁ ρ₂ _ _ hPSLen hVr hAg hA]; exact Matches.refl
              | some vs =>
                simp only [Result.ofOption, Result.bind_ok]
                let Jret : List JEntry := { id := st.jOff, charged := false, env := ρ₂, params := [x], body := k', isRec := false } :: J₂
                have hBP := eval_bindParams_some P' n hv _ _ ρ₁ ρ₂ Jret
                  (spliceCallee st.vOff (st.jOff + 1) (some (st.jOff, st.vOff + ic.vars)) ic.fd.body) vs hPSLen hVr hAg hA
                rw [hBP.2, evalCall_of P _ hFun, callFun]
                have hLenVs : vs.length = ic.fd.params.length := by rw [Fir.evalArgs_length ρ₁ hA, hArity]
                simp only [hLenVs, ↓reduceIte]
                have hClk : dirClock false n = (dirClock false n - 1) + 1 := by simp [dirClock, roundClock]
                rw [hClk, later, ← hClk]
                have hSh := (EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) vs
                have hTailJ : JDomBelow (st.jOff + 1) Jret := fun e he => by
                  rcases List.mem_cons.mp he with rfl | he'
                  · exact Nat.lt_succ_self _
                  · exact Nat.lt_trans (Nat.lt_of_lt_of_le (JDomBelow_of_expand hJS.toForall2 e he') hj) (Nat.lt_succ_self _)
                have hCont : ContMatches false P' n (some (st.jOff, st.vOff + ic.vars))
                    ({ id := st.jOff, charged := false, env := ρ₂, params := [x], body := k', isRec := false } :: J₂)
                    (fun v => Fir.eval P (dirClock false n) (ρ₁.insert x v) J₁ k) := by
                  intro jR vT hEq; cases hEq
                  refine ⟨x, ρ₂, k', J₂, by simp [Fir.lookupJ], fun v => ?_⟩
                  have hv1 : v0 ≤ st.vOff + ic.vars + 1 := Nat.le_trans hv (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
                  have hj1 : j0 ≤ st.jOff + 1 + ic.joins := Nat.le_trans hj (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
                  exact eval_expand_with_stack hValid ihCall ihExp ihSelfCall k _ k' st1 _ _ J₁ J₂ hk hVk hJ hv1 hj1 (hAg.insert x v)
                    ((hDom.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))).insert
                      (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) hv1) v) hJS
                exact eval_splice_sim (ihSpliceCall_lem ihCall ihExp (Or.inl rfl))
                  ⟨hTailJ, fun _ _ hEq => by cases hEq; exact Nat.lt_succ_self _⟩ hCont
                  ic.fd.body _ _ [] [] hNR hSh .nil
      · cases hk : expandCode fenv self st k with
        | mk k' st1 =>
          simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
          rw [eval_bindCall, eval_bindCall, evalArgs_agree hAg hVr]
          refine Matches.bind_opt _ fun vs => Matches.bind (ihSelfCall g vs) fun v =>
            eval_expand_with_stack hValid ihCall ihExp ihSelfCall k st k' st1 _ _ J₁ J₂ hk hVk hJ hv hj (hAg.insert x v)
              (hDom.insert (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) hv) v) hJS
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      simp only [expandCode] at hExp
      cases hk : expandCode fenv self st k with
      | mk k' st1 =>
        simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
        rw [eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h),
          eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h),
          evalRhs_inlineRoundWith, evalRhs_agree hAg hVr]
        exact Matches.bind_same fun v =>
          eval_expand_with_stack hValid ihCall ihExp ihSelfCall k st k' st1 _ _ J₁ J₂ hk hVk hJ hv hj (hAg.insert x v)
            (hDom.insert (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) hv) v) hJS
  | .jp j ps rec b k, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, hJ, hv, hj, hAg, hDom, hJS => by
    let P' := inlineRoundWith hot fenv P
    simp only [varBoundCode, Nat.max_le] at hV; rcases hV with ⟨hVp, hVb, hVk⟩
    simp only [joinBoundCode, Nat.max_le] at hJ; rcases hJ with ⟨hJj, hJb, hJk⟩
    simp only [expandCode] at hExp
    cases hb : expandCode fenv self st b with
    | mk b' st1 =>
      simp only [hb] at hExp
      cases hk : expandCode fenv self st1 k with
      | mk k' st2 =>
        simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
        have hSup : st.vOff ≤ st1.vOff ∧ st.jOff ≤ st1.jOff := by
          have := expandCode_supply_le fenv self b st; rw [hb] at this; exact this
        rw [eval_jp, eval_jp]
        let e₁ : JEntry := { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
        let e₂ : JEntry := { id := j, charged := false, env := ρ₂, params := ps, body := b', isRec := rec }
        have hRel : ExpandJRel fenv self v0 j0 e₁ e₂ :=
          ⟨rfl, Nat.lt_of_succ_le hJj, rfl, rfl, rfl, hVp, hVb, hJb, hAg, st, st1, hv, hj, hDom, hb⟩
        have hU : (e₁.charged = false) → ∀ ρ₁' ρ₂', EnvAgreeBelow v0 ρ₁' ρ₂' →
            (∃ stB stB', v0 ≤ stB.vOff ∧ j0 ≤ stB.jOff ∧ DomBelow stB.vOff ρ₂' ∧ expandCode fenv self stB b = (b', stB')) →
            Matches false (Fir.eval P (dirClock false n) ρ₁' (e₁.after J₁) b) (Fir.eval P' n ρ₂' (e₂.after J₂) b') := by
          intro _ ρ₁' ρ₂' hAg' ⟨stB, stB', hvB, hjB, hDomB, hExpB⟩
          cases rec with
          | false => exact eval_expand_with_stack hValid ihCall ihExp ihSelfCall b stB b' stB' ρ₁' ρ₂' J₁ J₂ hExpB hVb hJb hvB hjB hAg' hDomB hJS
          | true =>
            have hRelC : ExpandJRel fenv self v0 j0 { e₁ with charged := true } { e₂ with charged := true } :=
              ⟨rfl, Nat.lt_of_succ_le hJj, rfl, rfl, rfl, hVp, hVb, hJb, hAg, st, st1, hv, hj, hDom, hb⟩
            exact eval_expand_with_stack hValid ihCall ihExp ihSelfCall b stB b' stB' ρ₁' ρ₂' _ _ hExpB hVb hJb hvB hjB hAg' hDomB (.cons hRelC (fun h => nomatch h) hJS)
        exact eval_expand_with_stack hValid ihCall ihExp ihSelfCall k st1 k' st2 ρ₁ ρ₂ _ _ hk hVk hJk
          (Nat.le_trans hv hSup.1) (Nat.le_trans hj hSup.2) hAg (hDom.mono hSup.1) (.cons hRel hU hJS)
  | .jmp j as, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, _, _, _, hAg, _, hJS => by
    simp only [expandCode, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
    rw [eval_jmp, eval_jmp, evalArgs_agree hAg hV]
    have hLk := lookupJ_expandStack j hJS
    cases hL : Fir.lookupJ j J₁ with
    | none => simp only [hL] at hLk; rw [hLk]; exact Matches.refl
    | some pair =>
      rcases pair with ⟨e₁, r₁⟩; simp only [hL] at hLk
      rcases hLk with ⟨e₂, r₂, hLk2, he, hrF, hU⟩
      rcases he with ⟨hid, hlt, hch, hps, hrec, hVp, hVb, hJb, hEag, stE, stE', hvE, hjE, hDomE, hExpE⟩
      simp only [hLk2, Result.ofOption, Result.bind_ok]
      refine Matches.bind_opt _ fun vs => ?_
      simp only [jumpTo, hps, hch]
      by_cases hLen : vs.length = e₁.params.length
      · simp only [hLen, ↓reduceIte]
        have hAg' := hEag.bindAll e₁.params vs
        have hDom' := DomBelow.bindAll e₁.params vs hDomE (Nat.le_trans hVp hvE)
        cases hCh : e₁.charged with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hU hCh _ _ hAg' ⟨stE, stE', hvE, hjE, hDom', hExpE⟩
        | true =>
          simp only [↓reduceIte]
          cases n with
          | zero => exact Agrees.of_timeout
          | succ m =>
            have hHe : ExpandJRel fenv self v0 j0 e₁ e₂ :=
              ⟨hid, hlt, hch, hps, hrec, hVp, hVb, hJb, hEag, stE, stE', hvE, hjE, hDomE, hExpE⟩
            have hM := ihExp m (Nat.lt_succ_self m) self v0 j0 stE e₁.body e₂.body stE' _ _ (e₁.after r₁) (e₂.after r₂)
              hExpE hVb hJb hvE hjE hAg' hDom' (hHe.after hrF)
            simp only [dirClock, roundClock, Bool.false_eq_true, ↓reduceIte, later] at hM ⊢
            exact Matches.mono_left (by omega) hM
      · simp only [hLen, ↓reduceIte]; exact Matches.refl
  | .case x alts d, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, hJ, hv, hj, hAg, hDom, hJS => by
    simp only [varBoundCode, Nat.max_le] at hV; rcases hV with ⟨hVx, hVa, hVd⟩
    simp only [joinBoundCode, Nat.max_le] at hJ; rcases hJ with ⟨hJa, hJd⟩
    simp only [expandCode] at hExp
    cases ha : expandAlts fenv self st alts with
    | mk alts' st1 =>
      simp only [ha] at hExp
      cases hd : expandOpt fenv self st1 d with
      | mk d' st2 =>
        simp only [hd, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
        rw [eval_case, eval_case, hAg x (Nat.lt_of_succ_le hVx), inlineRoundWith_known]
        refine Matches.bind_opt _ fun val => ?_
        cases hKey : val.asCtor P.known with
        | none => exact Matches.refl
        | some pair =>
          exact eval_expandAlts_with_stack hValid ihCall ihExp ihSelfCall alts pair.1 st alts' st1 d d' st2 ρ₁ ρ₂ J₁ J₂
            ha hd hVa hJa hVd hJd hv hj hAg hDom hJS
  | .ret a, st, c', st', ρ₁, ρ₂, _, _, hExp, hV, _, _, _, hAg, _, _ => by
    simp only [expandCode, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
    rw [eval_ret, eval_ret, arg_eval_agree hAg hV]; exact Matches.refl
  | .tcall g as, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, _, hv, hj, hAg, hDom, hJS => by
    let P' := inlineRoundWith hot fenv P
    simp only [expandCode] at hExp
    cases hP : pickCallee fenv self st g as.length 0 false with
    | none =>
      simp only [hP, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
      rw [eval_tcall, eval_tcall, evalArgs_agree hAg hV]; exact Matches.bind_opt _ (ihSelfCall g)
    | some p =>
      rcases p with ⟨ic, cost⟩; simp only [hP, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
      rcases pickCallee_spec hValid hP with ⟨hFun, hArity, _, _, _, hNR, _, _, _⟩
      have hPSLen : (ic.fd.params.map (·.1)).length = as.length := by simp [hArity]
      rw [eval_tcall]
      cases hA : Fir.evalArgs ρ₁ as with
      | none => rw [eval_bindParams_none P' n hv _ _ ρ₁ ρ₂ J₂ _ hPSLen hV hAg hA]; exact Matches.refl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        have hBP := eval_bindParams_some P' n hv _ _ ρ₁ ρ₂ J₂ (spliceCallee st.vOff st.jOff none ic.fd.body) vs hPSLen hV hAg hA
        rw [hBP.2, evalCall_of P _ hFun, callFun]
        have hLenVs : vs.length = ic.fd.params.length := by rw [Fir.evalArgs_length ρ₁ hA, hArity]
        simp only [hLenVs, ↓reduceIte]
        have hClk : dirClock false n = (dirClock false n - 1) + 1 := by simp [dirClock, roundClock]
        rw [hClk, later]
        have hSh := (EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) vs
        have hTailJ : JDomBelow st.jOff J₂ := fun e he => Nat.lt_of_lt_of_le (JDomBelow_of_expand hJS.toForall2 e he) hj
        exact eval_splice_sim (cont := fun _ => .stuck) (ihSpliceCall_lem ihCall ihExp (Or.inl rfl))
          ⟨hTailJ, fun _ _ h => by cases h⟩ (fun _ _ h => by cases h) ic.fd.body _ _ [] [] hNR hSh .nil
  | .trap, st, c', st', _, _, _, _, hExp, _, _, _, _, _, _, _ => by
    simp only [expandCode, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
    rw [eval_trap, eval_trap]; exact Matches.refl
termination_by c => sizeOf c

private theorem eval_expandAlts_with_stack {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} (hValid : ValidEnv P fenv) {n : Nat}
    (ihCall : ∀ m < n, ∀ f args, Matches false (Fir.evalCall P (dirClock false m) f args) (Fir.evalCall (inlineRoundWith hot fenv P) m f args))
    (ihExp : ∀ m < n, ∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      Matches false (Fir.eval P (dirClock false m) ρ₁ J₁ c) (Fir.eval (inlineRoundWith hot fenv P) m ρ₂ J₂ c'))
    (ihSelfCall : ∀ f args, Matches false (Fir.evalCall P (dirClock false n) f args) (Fir.evalCall (inlineRoundWith hot fenv P) n f args))
    {self : FunId} {v0 j0 : Nat} :
    ∀ (alts : List Alt) (key : Key.CtorKey) (st : ExpSt) (alts' : List Alt) (st' : ExpSt)
      (d d' : Option Code) (st'' : ExpSt) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      expandAlts fenv self st alts = (alts', st') → expandOpt fenv self st' d = (d', st'') →
      varBoundAlts alts ≤ v0 → joinBoundAlts alts ≤ j0 → varBoundOpt d ≤ v0 → joinBoundOpt d ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      ExpandJStack P (inlineRoundWith hot fenv P) fenv self false n v0 j0 J₁ J₂ →
      Matches false (Fir.evalAlts P (dirClock false n) ρ₁ J₁ key alts d)
        (Fir.evalAlts (inlineRoundWith hot fenv P) n ρ₂ J₂ key alts' d')
  | [], key, st, alts', st', d, d', st'', ρ₁, ρ₂, J₁, J₂, hEa, hEd, _, _, hVd, hJd, hv, hj, hAg, hDom, hJS => by
    simp only [expandAlts, Prod.mk.injEq] at hEa; rcases hEa with ⟨rfl, rfl⟩
    rw [evalAlts_nil, evalAlts_nil]
    cases d with
    | none => simp only [expandOpt, Prod.mk.injEq] at hEd; rcases hEd with ⟨rfl, rfl⟩; exact Matches.refl
    | some dc =>
      simp only [expandOpt] at hEd
      cases hc : expandCode fenv self st dc with
      | mk dc' st1 =>
        simp only [hc, Prod.mk.injEq] at hEd; rcases hEd with ⟨rfl, rfl⟩
        exact eval_expand_with_stack hValid ihCall ihExp ihSelfCall dc st dc' st1 ρ₁ ρ₂ J₁ J₂ hc hVd hJd hv hj hAg hDom hJS
  | .mk ck b :: r, key, st, alts', st', d, d', st'', ρ₁, ρ₂, J₁, J₂, hEa, hEd, hVa, hJa, hVd, hJd, hv, hj, hAg, hDom, hJS => by
    simp only [varBoundAlts, Nat.max_le] at hVa; simp only [joinBoundAlts, Nat.max_le] at hJa
    simp only [expandAlts] at hEa
    cases hb : expandCode fenv self st b with
    | mk b' st1 =>
      simp only [hb] at hEa
      cases hr : expandAlts fenv self st1 r with
      | mk r' st2 =>
        simp only [hr, Prod.mk.injEq] at hEa; rcases hEa with ⟨rfl, rfl⟩
        have hSup : st.vOff ≤ st1.vOff ∧ st.jOff ≤ st1.jOff := by
          have := expandCode_supply_le fenv self b st; rw [hb] at this; exact this
        rw [evalAlts_cons, evalAlts_cons]
        by_cases hEq : ck = key
        · simp only [hEq, ↓reduceIte]
          exact eval_expand_with_stack hValid ihCall ihExp ihSelfCall b st b' st1 ρ₁ ρ₂ J₁ J₂ hb hVa.1 hJa.1 hv hj hAg hDom hJS
        · simp only [hEq, ↓reduceIte]
          exact eval_expandAlts_with_stack hValid ihCall ihExp ihSelfCall r key st1 r' st2 d d' st'' ρ₁ ρ₂ J₁ J₂
            hr hEd hVa.2 hJa.2 hVd hJd (Nat.le_trans hv hSup.1) (Nat.le_trans hj hSup.2) hAg (hDom.mono hSup.1) hJS
termination_by alts _ _ _ _ d => sizeOf alts + sizeOf d
end

private theorem eval_backward_all {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} (hValid : ValidEnv P fenv) :
    ∀ (n : Nat),
      (∀ f args, Matches false (Fir.evalCall P (dirClock false n) f args) (Fir.evalCall (inlineRoundWith hot fenv P) n f args)) ∧
      (∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
        expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
        v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
        Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
        Matches false (Fir.eval P (dirClock false n) ρ₁ J₁ c) (Fir.eval (inlineRoundWith hot fenv P) n ρ₂ J₂ c')) := by
  let P' := inlineRoundWith hot fenv P
  intro n; refine Nat.strongRecOn n fun n ih => ?_
  have ihCall : ∀ m < n, ∀ f args, Matches false (Fir.evalCall P (dirClock false m) f args) (Fir.evalCall P' m f args) :=
    fun m hm => (ih m hm).1
  have ihExp : ∀ m < n, ∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      Matches false (Fir.eval P (dirClock false m) ρ₁ J₁ c) (Fir.eval P' m ρ₂ J₂ c') :=
    fun m hm => (ih m hm).2
  have hSelfCall : ∀ f args, Matches false (Fir.evalCall P (dirClock false n) f args) (Fir.evalCall P' n f args) := by
    intro f args; cases n with
    | zero =>
      rw [evalCall_eq, evalCall_eq]
      cases hf : P.fun? f with
      | none => rw [inlineRoundWith_fun?_none hot fenv P hf]; exact Matches.refl
      | some fd =>
        rcases inlineRoundWith_fun?_some hot fenv P hf with ⟨_, hf'⟩
        rw [hf']; simp only [Result.ofOption, Result.bind_ok, callFun, inlineFun_params]
        by_cases hLen : args.length = fd.params.length
        · simp only [hLen, ↓reduceIte]; exact Agrees.of_timeout
        · simp only [hLen, ↓reduceIte]; exact Matches.refl
    | succ m =>
      have hStep := evalCall_step (ihExp m (Nat.lt_succ_self m)) f args
      have hLe : dirClock false m + 1 ≤ dirClock false (m + 1) := by simp [dirClock, roundClock]; omega
      exact Agrees.trans (Fir.evalCall_mono P f args hLe) hStep
  have hStack : ∀ self v0 j0 J₁ J₂, Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      ExpandJStack P P' fenv self false n v0 j0 J₁ J₂ := by
    intro self v0 j0 J₁ J₂ hF2; induction hF2 with
    | nil => exact .nil
    | @cons e₁ e₂ r₁ r₂ he _ ihS =>
      refine .cons he (fun _ ρ₁' ρ₂' hAg' ⟨stE, stE', hvE, hjE, hDomE, hExpE⟩ => ?_) ihS
      have hAfter : ExpandJStack P P' fenv self false n v0 j0 (e₁.after r₁) (e₂.after r₂) := by
        simp only [JEntry.after, he.2.2.2.2.1]; cases hR : e₁.isRec with
        | false => exact ihS
        | true => exact .cons ⟨he.1, he.2.1, rfl, he.2.2.2.1, rfl, he.2.2.2.2.2⟩ (fun h => nomatch h) ihS
      exact eval_expand_with_stack hValid ihCall ihExp hSelfCall _ stE _ stE' ρ₁' ρ₂' _ _
        hExpE he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1 hvE hjE hAg' hDomE hAfter
  exact ⟨hSelfCall, fun self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂ hExp hV hJ hv hj hAg hDom hF2 =>
    eval_expand_with_stack hValid ihCall ihExp hSelfCall c st c' st' ρ₁ ρ₂ J₁ J₂ hExp hV hJ hv hj hAg hDom
      (hStack self v0 j0 J₁ J₂ hF2)⟩

/-! ## Forward preservation (`eval_forward_all`) -/

private def Fwd (r₁ : Result Val) (f₂ : Nat → Result Val) : Prop :=
  r₁ ≠ .timeout → ∃ k', f₂ k' = r₁

private def FMono (f : Nat → Result Val) : Prop :=
  ∀ {a b}, a ≤ b → f a ≠ .timeout → f b = f a

private theorem FMono.eval (Q : Program) (ρ : Env) (J : List JEntry) (c : Code) :
    FMono (fun k => Fir.eval Q k ρ J c) :=
  fun hle hne => Fir.eval_mono Q ρ J c hle hne

private theorem FMono.evalCall (Q : Program) (f : FunId) (args : List Val) :
    FMono (fun k => Fir.evalCall Q k f args) :=
  fun hle hne => Fir.evalCall_mono Q f args hle hne

private theorem Fwd.refl {r : Result Val} : Fwd r (fun _ => r) :=
  fun _ => ⟨0, rfl⟩

private theorem Fwd.of_eq' {r₁ : Result Val} {f₂ g₂ : Nat → Result Val}
    (hf : Fwd r₁ g₂) (h : ∀ k, f₂ k = g₂ k) : Fwd r₁ f₂ :=
  fun hne => let ⟨k, hk⟩ := hf hne; ⟨k, (h k).trans hk⟩

private theorem Fwd.bind_same {a : Result Val} {b₁ : Val → Result Val} {b₂ : Val → Nat → Result Val}
    (hb : ∀ v, Fwd (b₁ v) (b₂ v)) :
    Fwd (a.bind b₁) (fun k => a.bind fun v => b₂ v k) := by
  cases a with
  | ok v => exact hb v
  | timeout | resource _ | trap | stuck => exact Fwd.refl

private theorem Fwd.bind_mono {a₁ : Result Val} {fa₂ : Nat → Result Val}
    {b₁ : Val → Result Val} {fb₂ : Val → Nat → Result Val}
    (hmA : FMono fa₂) (hmB : ∀ v, FMono (fb₂ v))
    (ha : Fwd a₁ fa₂) (hb : ∀ v, Fwd (b₁ v) (fb₂ v)) :
    Fwd (a₁.bind b₁) (fun k => (fa₂ k).bind fun v => fb₂ v k) := by
  intro hne
  cases a₁ with
  | timeout => exact absurd rfl hne
  | ok v =>
    simp only [Result.bind_ok] at hne
    rcases ha (by simp) with ⟨k1, hk1⟩
    rcases hb v hne with ⟨k2, hk2⟩
    refine ⟨max k1 k2, ?_⟩
    have hA : fa₂ (max k1 k2) = .ok v := by
      rw [hmA (Nat.le_max_left k1 k2) (by rw [hk1]; simp), hk1]
    have hB : fb₂ v (max k1 k2) = b₁ v := by
      rw [hmB v (Nat.le_max_right k1 k2) (by rw [hk2]; exact hne), hk2]
    dsimp only; rw [hA, Result.bind_ok, Result.bind_ok, hB]
  | trap =>
    rcases ha (by simp) with ⟨k1, hk1⟩
    exact ⟨k1, by dsimp only; rw [hk1]; rfl⟩
  | stuck =>
    rcases ha (by simp) with ⟨k1, hk1⟩
    exact ⟨k1, by dsimp only; rw [hk1]; rfl⟩
  | resource r =>
    rcases ha (by simp) with ⟨k1, hk1⟩
    exact ⟨k1, by dsimp only; rw [hk1]; rfl⟩

private theorem Fwd.applyCont_nonOk (retJoin : Option (JoinId × Var)) (cont : Val → Result Val)
    (r : Result Val) (hr : ∀ v, r ≠ .ok v) : Fwd (applyCont retJoin cont r) (fun _ => r) := by
  cases r with
  | ok v => exact absurd rfl (hr v)
  | _ => cases retJoin <;> exact Fwd.refl

private def ContFwd (P' : Program) (retJoin : Option (JoinId × Var)) (tailJ : List JEntry)
    (cont : Val → Result Val) : Prop :=
  ∀ jRet vTmp, retJoin = some (jRet, vTmp) →
    ∃ x eEnv eBody rest, Fir.lookupJ jRet tailJ = some ({ id := jRet, charged := false, env := eEnv, params := [x], body := eBody, isRec := false }, rest) ∧
      ∀ v, Fwd (cont v) (fun k => Fir.eval P' k (eEnv.insert x v) rest eBody)

private inductive ShiftJStackFwd (P P' : Program) (k₁ vOff jOff : Nat)
    (retJoin : Option (JoinId × Var)) (tailJ : List JEntry) (cont : Val → Result Val) :
    List JEntry → List JEntry → Prop where
  | nil : ShiftJStackFwd P P' k₁ vOff jOff retJoin tailJ cont [] []
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      e₂.id = jOff + e₁.id → e₂.params = e₁.params.map (vOff + ·) →
      e₁.charged = false → e₂.charged = false → e₁.isRec = false → e₂.isRec = false →
      EnvShifted vOff e₁.env e₂.env →
      (∀ ρc' ρh', EnvShifted vOff ρc' ρh' →
        Fwd (applyCont retJoin cont (Fir.eval P k₁ ρc' r₁ e₁.body))
          (fun k => Fir.eval P' k ρh' (r₂ ++ tailJ) e₂.body)) →
      ShiftJStackFwd P P' k₁ vOff jOff retJoin tailJ cont r₁ r₂ →
      ShiftJStackFwd P P' k₁ vOff jOff retJoin tailJ cont (e₁ :: r₁) (e₂ :: r₂)

private theorem lookupJ_shiftStackFwd {P P' : Program} {k₁ vOff jOff : Nat}
    {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (hTail : JDomBelow jOff tailJ) (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, ShiftJStackFwd P P' k₁ vOff jOff retJoin tailJ cont J₁ J₂ →
      match Fir.lookupJ j J₁ with
      | none => Fir.lookupJ (jOff + j) (J₂ ++ tailJ) = none
      | some (e₁, r₁) => ∃ e₂ r₂, Fir.lookupJ (jOff + j) (J₂ ++ tailJ) = some (e₂, r₂ ++ tailJ) ∧
          e₂.params = e₁.params.map (vOff + ·) ∧ e₁.charged = false ∧ e₂.charged = false ∧
          e₁.isRec = false ∧ e₂.isRec = false ∧ EnvShifted vOff e₁.env e₂.env ∧
          (∀ ρc' ρh', EnvShifted vOff ρc' ρh' →
            Fwd (applyCont retJoin cont (Fir.eval P k₁ ρc' r₁ e₁.body))
              (fun k => Fir.eval P' k ρh' (r₂ ++ tailJ) e₂.body))
  | [], [], .nil => lookupJ_none_of_domBelow hTail (Nat.le_add_right _ _)
  | e₁ :: _, e₂ :: _, .cons hid hps hc1 hc2 hr1 hr2 henv hbody hrest => by
    simp only [List.cons_append, Fir.lookupJ]
    by_cases heq : e₁.id = j
    · subst heq; simp only [hid, ↓reduceIte]; exact ⟨e₂, _, rfl, hps, hc1, hc2, hr1, hr2, henv, hbody⟩
    · have h2 : e₂.id ≠ jOff + j := by rw [hid]; exact fun h => heq (Nat.add_left_cancel h)
      simp only [heq, h2, ↓reduceIte]; exact lookupJ_shiftStackFwd hTail j hrest

private theorem lookupJ_retStackFwd {P P' : Program} {k₁ vOff jOff jRet : Nat}
    {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val} (hLt : jRet < jOff) :
    ∀ {J₁ J₂ : List JEntry}, ShiftJStackFwd P P' k₁ vOff jOff retJoin tailJ cont J₁ J₂ →
      Fir.lookupJ jRet (J₂ ++ tailJ) = Fir.lookupJ jRet tailJ
  | [], [], .nil => rfl
  | _ :: _, e₂ :: _, .cons hid _ _ _ _ _ _ _ hrest => by
    have hne : e₂.id ≠ jRet := Nat.ne_of_gt (Nat.lt_of_lt_of_le hLt (hid ▸ Nat.le_add_right _ _))
    simp only [List.cons_append, Fir.lookupJ, hne, ↓reduceIte]; exact lookupJ_retStackFwd hLt hrest

mutual
private theorem eval_splice_fwd {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} {k₁ : Nat}
    (ihCall : ∀ h ws, Fwd (Fir.evalCall P k₁ h ws) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k h ws))
    {vOff jOff : Nat} {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (hRet : RetTailOk jOff retJoin tailJ) (hCont : ContFwd (inlineRoundWith hot fenv P) retJoin tailJ cont) :
    ∀ (c : Code) (ρc ρh : Env) (J₁ J₂ : List JEntry),
      hasRecJp c = false → EnvShifted vOff ρc ρh →
      ShiftJStackFwd P (inlineRoundWith hot fenv P) k₁ vOff jOff retJoin tailJ cont J₁ J₂ →
      Fwd (applyCont retJoin cont (Fir.eval P k₁ ρc J₁ c))
        (fun k => Fir.eval (inlineRoundWith hot fenv P) k ρh (J₂ ++ tailJ) (spliceCallee vOff jOff retJoin c))
  | .bind y r body, ρc, ρh, J₁, J₂, hnr, hSh, hJ => by
    let P' := inlineRoundWith hot fenv P
    cases r with
    | call h bs =>
      rw [eval_bindCall]
      cases hA : Fir.evalArgs ρc bs with
      | none =>
        refine Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
          rw [spliceCallee, shiftRhs, eval_bindCall, shiftArgs_eval hSh, hA]; rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok, applyCont_bind]
        refine Fwd.of_eq'
          (Fwd.bind_mono (FMono.evalCall P' h ws) (fun v => FMono.eval P' (ρh.insert (vOff + y) v) (J₂ ++ tailJ) _)
            (ihCall h ws) (fun v => eval_splice_fwd ihCall hRet hCont body _ _ J₁ J₂ hnr (hSh.insert y v) hJ))
          fun k => by rw [spliceCallee, shiftRhs, eval_bindCall, shiftArgs_eval hSh, hA]; rfl
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      rw [eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h), applyCont_bind]
      refine Fwd.of_eq'
        (Fwd.bind_same fun v => eval_splice_fwd ihCall hRet hCont body _ _ J₁ J₂ hnr (hSh.insert y v) hJ)
        fun k => by
          rw [spliceCallee, eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h), evalRhs_inlineRoundWith, shiftRhs_eval hSh]
  | .jp j ps rec b body, ρc, ρh, J₁, J₂, hnr, hSh, hJ => by
    simp only [hasRecJp, Bool.or_eq_false_iff] at hnr
    rcases hnr with ⟨⟨rfl, hnrB⟩, hnrBody⟩
    rw [eval_jp]
    refine Fwd.of_eq'
      (eval_splice_fwd ihCall hRet hCont body ρc ρh _ _ hnrBody hSh
        (.cons rfl rfl rfl rfl rfl rfl hSh (fun ρc' ρh' h => eval_splice_fwd ihCall hRet hCont b ρc' ρh' J₁ J₂ hnrB h hJ) hJ))
      fun k => by rw [spliceCallee, eval_jp]; rfl
  | .jmp j as, ρc, ρh, J₁, J₂, _, hSh, hJ => by
    have hLk := lookupJ_shiftStackFwd hRet.1 j hJ
    cases hL : Fir.lookupJ j J₁ with
    | none =>
      simp only [hL] at hLk
      rw [eval_jmp, hL]
      exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
        rw [spliceCallee, eval_jmp, hLk]; rfl
    | some pair =>
      rcases pair with ⟨e₁, r₁⟩; simp only [hL] at hLk
      rcases hLk with ⟨e₂, r₂, hLk2, hps, hc1, hc2, hr1, hr2, henv, hbody⟩
      rw [eval_jmp, hL]
      cases hA : Fir.evalArgs ρc as with
      | none =>
        exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
          rw [spliceCallee, eval_jmp, hLk2, shiftArgs_eval hSh, hA]; rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok, jumpTo, hc1, JEntry.after, hr1]
        by_cases hLen : vs.length = e₁.params.length
        · simp only [hLen, ↓reduceIte]
          refine Fwd.of_eq' (hbody _ _ (henv.bindAll e₁.params vs)) fun k => by
            rw [spliceCallee, eval_jmp, hLk2, shiftArgs_eval hSh, hA]
            simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hc2, JEntry.after, hr2, List.length_map, hLen, Bool.false_eq_true, ↓reduceIte]
        · simp only [hLen, ↓reduceIte]
          refine Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
            rw [spliceCallee, eval_jmp, hLk2, shiftArgs_eval hSh, hA]
            simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, JEntry.after, List.length_map, hLen, ↓reduceIte]
  | .case y alts d, ρc, ρh, J₁, J₂, hnr, hSh, hJ => by
    simp only [hasRecJp, Bool.or_eq_false_iff] at hnr
    rw [eval_case]
    cases hY : ρc.get? y with
    | none =>
      exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
        rw [spliceCallee, eval_case, ← hSh y, hY]; rfl
    | some val =>
      simp only [Result.ofOption, Result.bind_ok]
      cases hKey : val.asCtor P.known with
      | none =>
        exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
          rw [spliceCallee, eval_case, ← hSh y, hY, inlineRoundWith_known]
          simp only [Result.ofOption, Result.bind_ok, hKey]
      | some pair =>
        refine Fwd.of_eq' (eval_spliceAlts_fwd ihCall hRet hCont alts pair.1 d ρc ρh J₁ J₂ hnr.1 hnr.2 hSh hJ) fun k => by
          rw [spliceCallee, eval_case, ← hSh y, hY, inlineRoundWith_known]
          simp only [Result.ofOption, Result.bind_ok, hKey]
  | .ret a, ρc, ρh, J₁, J₂, _, hSh, hJ => by
    cases hRJ : retJoin with
    | none =>
      rw [eval_ret, applyCont]
      exact Fwd.of_eq' Fwd.refl fun k => by rw [spliceCallee, eval_ret, shiftArg_eval hSh]
    | some pair =>
      rcases pair with ⟨jRet, vTmp⟩
      rcases hCont jRet vTmp hRJ with ⟨x, eEnv, eBody, rest, hLk, hM⟩
      rw [eval_ret, applyCont]
      cases ha : a.eval ρc with
      | none =>
        exact Fwd.of_eq' Fwd.refl fun k => by
          rw [spliceCallee, eval_jmp, lookupJ_retStackFwd (hRet.2 jRet vTmp hRJ) hJ, hLk]
          simp only [Result.ofOption, Result.bind_ok, Fir.evalArgs, shiftArg_eval hSh, ha]; rfl
      | some v =>
        refine Fwd.of_eq' (hM v) fun k => by
          rw [spliceCallee, eval_jmp, lookupJ_retStackFwd (hRet.2 jRet vTmp hRJ) hJ, hLk]
          simp [Result.ofOption, Fir.evalArgs, shiftArg_eval hSh, ha, jumpTo, JEntry.after, Fir.bindAll]
  | .tcall h bs, ρc, ρh, J₁, J₂, _, hSh, hJ => by
    let P' := inlineRoundWith hot fenv P
    cases hRJ : retJoin with
    | none =>
      rw [eval_tcall, applyCont]
      cases hA : Fir.evalArgs ρc bs with
      | none =>
        exact Fwd.of_eq' Fwd.refl fun k => by rw [spliceCallee, eval_tcall, shiftArgs_eval hSh, hA]; rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok]
        exact Fwd.of_eq' (ihCall h ws) fun k => by rw [spliceCallee, eval_tcall, shiftArgs_eval hSh, hA]; rfl
    | some pair =>
      rcases pair with ⟨jRet, vTmp⟩
      rcases hCont jRet vTmp hRJ with ⟨x, eEnv, eBody, rest, hLk, hM⟩
      rw [eval_tcall]
      cases hA : Fir.evalArgs ρc bs with
      | none =>
        exact Fwd.of_eq' Fwd.refl fun k => by rw [spliceCallee, eval_bindCall, shiftArgs_eval hSh, hA]; rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok, applyCont]
        refine Fwd.of_eq' (Fwd.bind_mono (FMono.evalCall P' h ws) (fun v => FMono.eval P' (eEnv.insert x v) rest eBody) (ihCall h ws) hM) fun k => by
          rw [spliceCallee, eval_bindCall, shiftArgs_eval hSh, hA]
          simp only [Result.ofOption, Result.bind_ok]
          congr 1; funext v
          rw [eval_jmp, lookupJ_retStackFwd (hRet.2 jRet vTmp hRJ) hJ, hLk]
          simp [Result.ofOption, Fir.evalArgs, Arg.eval, Src.NatMap.get?_insert_self, jumpTo, JEntry.after, Fir.bindAll]; rfl
  | .trap, _, _, _, _, _, _, _ => by
    rw [eval_trap]
    exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .trap (by simp)) fun _ => by rw [spliceCallee, eval_trap]
termination_by c => sizeOf c

private theorem eval_spliceAlts_fwd {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} {k₁ : Nat}
    (ihCall : ∀ h ws, Fwd (Fir.evalCall P k₁ h ws) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k h ws))
    {vOff jOff : Nat} {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (hRet : RetTailOk jOff retJoin tailJ) (hCont : ContFwd (inlineRoundWith hot fenv P) retJoin tailJ cont) :
    ∀ (alts : List Alt) (key : Key.CtorKey) (d : Option Code) (ρc ρh : Env) (J₁ J₂ : List JEntry),
      hasRecJpAlts alts = false → hasRecJpOpt d = false → EnvShifted vOff ρc ρh →
      ShiftJStackFwd P (inlineRoundWith hot fenv P) k₁ vOff jOff retJoin tailJ cont J₁ J₂ →
      Fwd (applyCont retJoin cont (Fir.evalAlts P k₁ ρc J₁ key alts d))
        (fun k => Fir.evalAlts (inlineRoundWith hot fenv P) k ρh (J₂ ++ tailJ) key
          (spliceCalleeAlts vOff jOff retJoin alts) (spliceCalleeOpt vOff jOff retJoin d))
  | [], key, d, ρc, ρh, J₁, J₂, _, hnrD, hSh, hJ => by
    rw [evalAlts_nil]
    cases d with
    | none =>
      exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun _ => by
        rw [spliceCalleeAlts, evalAlts_nil]; rfl
    | some dc =>
      exact Fwd.of_eq' (eval_splice_fwd ihCall hRet hCont dc ρc ρh J₁ J₂ hnrD hSh hJ) fun _ => by
        rw [spliceCalleeAlts, evalAlts_nil]; rfl
  | .mk ck b :: r, key, d, ρc, ρh, J₁, J₂, hnr, hnrD, hSh, hJ => by
    simp only [hasRecJpAlts, Bool.or_eq_false_iff] at hnr
    by_cases hEq : ck = key
    · rw [evalAlts_cons]; simp only [hEq, ↓reduceIte]
      exact Fwd.of_eq' (eval_splice_fwd ihCall hRet hCont b ρc ρh J₁ J₂ hnr.1 hSh hJ) fun _ => by
        rw [spliceCalleeAlts, evalAlts_cons]; simp only [↓reduceIte]
    · rw [evalAlts_cons]; simp only [hEq, ↓reduceIte]
      exact Fwd.of_eq' (eval_spliceAlts_fwd ihCall hRet hCont r key d ρc ρh J₁ J₂ hnr.2 hnrD hSh hJ) fun _ => by
        rw [spliceCalleeAlts, evalAlts_cons]; simp only [hEq, ↓reduceIte]
termination_by alts _ d => sizeOf alts + sizeOf d
end

private def LoopFwd (P P' : Program) (g : FunId) (nParams k₁ jOff jLoop : Nat)
    (retJoin : Option (JoinId × Var)) (tailJ : List JEntry) (cont : Val → Result Val) : Prop :=
  jLoop < jOff ∧
  ∃ eLoop rest, Fir.lookupJ jLoop tailJ = some (eLoop, rest) ∧
    ∀ ws, ws.length = nParams →
      Fwd (applyCont retJoin cont (Fir.evalCall P k₁ g ws)) (fun k => jumpTo P' k eLoop rest ws)

mutual
private theorem eval_spliceSelfRec_fwd {P : Program} {hot : Src.NatSet} {fenv : InlineEnv}
    {g : FunId} {nParams k₁ vOff jOff jLoop : Nat}
    {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (ihCall : ∀ h ws, Fwd (Fir.evalCall P k₁ h ws) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k h ws))
    (hRet : RetTailOk jOff retJoin tailJ)
    (hCont : ContFwd (inlineRoundWith hot fenv P) retJoin tailJ cont)
    (hLoop : LoopFwd P (inlineRoundWith hot fenv P) g nParams k₁ jOff jLoop retJoin tailJ cont) :
    ∀ (c : Code) (ρc ρh : Env) (J₁ J₂ : List JEntry),
      hasRecJp c = false → isSelfTailOnly g nParams c = true → EnvShifted vOff ρc ρh →
      ShiftJStackFwd P (inlineRoundWith hot fenv P) k₁ vOff jOff retJoin tailJ cont J₁ J₂ →
      Fwd (applyCont retJoin cont (Fir.eval P k₁ ρc J₁ c))
        (fun k => Fir.eval (inlineRoundWith hot fenv P) k ρh (J₂ ++ tailJ) (spliceSelfRec g vOff jOff jLoop retJoin c))
  | .bind y r body, ρc, ρh, J₁, J₂, hnr, hst, hSh, hJ => by
    let P' := inlineRoundWith hot fenv P
    cases r with
    | call h bs =>
      simp only [isSelfTailOnly, Bool.and_eq_true] at hst
      rw [eval_bindCall]
      cases hA : Fir.evalArgs ρc bs with
      | none =>
        exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
          rw [spliceSelfRec, shiftRhs, eval_bindCall, shiftArgs_eval hSh, hA]; rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok, applyCont_bind]
        refine Fwd.of_eq'
          (Fwd.bind_mono (FMono.evalCall P' h ws) (fun v => FMono.eval P' (ρh.insert (vOff + y) v) (J₂ ++ tailJ) _)
            (ihCall h ws) (fun v => eval_spliceSelfRec_fwd ihCall hRet hCont hLoop body _ _ J₁ J₂ hnr hst.2 (hSh.insert y v) hJ))
          fun k => by rw [spliceSelfRec, shiftRhs, eval_bindCall, shiftArgs_eval hSh, hA]; rfl
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      simp only [isSelfTailOnly] at hst
      rw [eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h), applyCont_bind]
      refine Fwd.of_eq'
        (Fwd.bind_same fun v => eval_spliceSelfRec_fwd ihCall hRet hCont hLoop body _ _ J₁ J₂ hnr hst (hSh.insert y v) hJ)
        fun k => by
          rw [spliceSelfRec, eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h), evalRhs_inlineRoundWith, shiftRhs_eval hSh]
  | .jp j ps rec b body, ρc, ρh, J₁, J₂, hnr, hst, hSh, hJ => by
    simp only [hasRecJp, Bool.or_eq_false_iff] at hnr
    simp only [isSelfTailOnly, Bool.and_eq_true] at hst
    rcases hnr with ⟨⟨rfl, hnrB⟩, hnrBody⟩
    rw [eval_jp]
    refine Fwd.of_eq'
      (eval_spliceSelfRec_fwd ihCall hRet hCont hLoop body ρc ρh _ _ hnrBody hst.2 hSh
        (.cons rfl rfl rfl rfl rfl rfl hSh (fun ρc' ρh' h =>
          eval_spliceSelfRec_fwd ihCall hRet hCont hLoop b ρc' ρh' J₁ J₂ hnrB hst.1 h hJ) hJ))
      fun k => by rw [spliceSelfRec, eval_jp]; rfl
  | .jmp j as, ρc, ρh, J₁, J₂, _, _, hSh, hJ => by
    have hLk := lookupJ_shiftStackFwd hRet.1 j hJ
    cases hL : Fir.lookupJ j J₁ with
    | none =>
      simp only [hL] at hLk
      rw [eval_jmp, hL]
      exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
        rw [spliceSelfRec, eval_jmp, hLk]; rfl
    | some pair =>
      rcases pair with ⟨e₁, r₁⟩; simp only [hL] at hLk
      rcases hLk with ⟨e₂, r₂, hLk2, hps, hc1, hc2, hr1, hr2, henv, hbody⟩
      rw [eval_jmp, hL]
      cases hA : Fir.evalArgs ρc as with
      | none =>
        exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
          rw [spliceSelfRec, eval_jmp, hLk2, shiftArgs_eval hSh, hA]; rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok, jumpTo, hc1, JEntry.after, hr1]
        by_cases hLen : vs.length = e₁.params.length
        · simp only [hLen, ↓reduceIte]
          refine Fwd.of_eq' (hbody _ _ (henv.bindAll e₁.params vs)) fun k => by
            rw [spliceSelfRec, eval_jmp, hLk2, shiftArgs_eval hSh, hA]
            simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hc2, JEntry.after, hr2, List.length_map, hLen, Bool.false_eq_true, ↓reduceIte]
        · simp only [hLen, ↓reduceIte]
          refine Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
            rw [spliceSelfRec, eval_jmp, hLk2, shiftArgs_eval hSh, hA]
            simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, JEntry.after, List.length_map, hLen, ↓reduceIte]
  | .case y alts d, ρc, ρh, J₁, J₂, hnr, hst, hSh, hJ => by
    simp only [hasRecJp, Bool.or_eq_false_iff] at hnr
    simp only [isSelfTailOnly, Bool.and_eq_true] at hst
    rw [eval_case]
    cases hY : ρc.get? y with
    | none =>
      exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
        rw [spliceSelfRec, eval_case, ← hSh y, hY]; rfl
    | some val =>
      simp only [Result.ofOption, Result.bind_ok]
      cases hKey : val.asCtor P.known with
      | none =>
        exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
          rw [spliceSelfRec, eval_case, ← hSh y, hY, inlineRoundWith_known]
          simp only [Result.ofOption, Result.bind_ok, hKey]
      | some pair =>
        refine Fwd.of_eq' (eval_spliceSelfRecAlts_fwd ihCall hRet hCont hLoop alts pair.1 d ρc ρh J₁ J₂ hnr.1 hnr.2 hst.1 hst.2 hSh hJ) fun k => by
          rw [spliceSelfRec, eval_case, ← hSh y, hY, inlineRoundWith_known]
          simp only [Result.ofOption, Result.bind_ok, hKey]
  | .ret a, ρc, ρh, J₁, J₂, _, _, hSh, hJ => by
    cases hRJ : retJoin with
    | none =>
      rw [eval_ret, applyCont]
      exact Fwd.of_eq' Fwd.refl fun k => by rw [spliceSelfRec, eval_ret, shiftArg_eval hSh]
    | some pair =>
      rcases pair with ⟨jRet, vTmp⟩
      rcases hCont jRet vTmp hRJ with ⟨x, eEnv, eBody, rest, hLk, hM⟩
      rw [eval_ret, applyCont]
      cases ha : a.eval ρc with
      | none =>
        exact Fwd.of_eq' Fwd.refl fun k => by
          rw [spliceSelfRec, eval_jmp, lookupJ_retStackFwd (hRet.2 jRet vTmp hRJ) hJ, hLk]
          simp only [Result.ofOption, Result.bind_ok, Fir.evalArgs, shiftArg_eval hSh, ha]; rfl
      | some v =>
        refine Fwd.of_eq' (hM v) fun k => by
          rw [spliceSelfRec, eval_jmp, lookupJ_retStackFwd (hRet.2 jRet vTmp hRJ) hJ, hLk]
          simp [Result.ofOption, Fir.evalArgs, shiftArg_eval hSh, ha, jumpTo, JEntry.after, Fir.bindAll]
  | .tcall h bs, ρc, ρh, J₁, J₂, _, hst, hSh, hJ => by
    let P' := inlineRoundWith hot fenv P
    by_cases hEq : h = g
    · subst hEq
      simp only [isSelfTailOnly, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hst
      rcases hLoop.2 with ⟨eLoop, rest, hLk, hJm⟩
      rw [eval_tcall]
      cases hA : Fir.evalArgs ρc bs with
      | none =>
        exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun k => by
          simp only [spliceSelfRec, beq_self_eq_true, ↓reduceIte]
          rw [eval_jmp, lookupJ_retStackFwd hLoop.1 hJ, hLk, shiftArgs_eval hSh, hA]; rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok]
        have hLen : ws.length = nParams := by rw [Fir.evalArgs_length ρc hA, hst]
        refine Fwd.of_eq' (hJm ws hLen) fun k => by
          simp only [spliceSelfRec, beq_self_eq_true, ↓reduceIte]
          rw [eval_jmp, lookupJ_retStackFwd hLoop.1 hJ, hLk, shiftArgs_eval hSh, hA]; rfl
    · cases hRJ : retJoin with
      | none =>
        rw [eval_tcall, applyCont]
        cases hA : Fir.evalArgs ρc bs with
        | none =>
          exact Fwd.of_eq' Fwd.refl fun k => by
            simp only [spliceSelfRec, beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]
            rw [eval_tcall, shiftArgs_eval hSh, hA]; rfl
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          exact Fwd.of_eq' (ihCall h ws) fun k => by
            simp only [spliceSelfRec, beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]
            rw [eval_tcall, shiftArgs_eval hSh, hA]; rfl
      | some pair =>
        rcases pair with ⟨jRet, vTmp⟩
        rcases hCont jRet vTmp hRJ with ⟨x, eEnv, eBody, rest, hLk, hM⟩
        rw [eval_tcall]
        cases hA : Fir.evalArgs ρc bs with
        | none =>
          exact Fwd.of_eq' Fwd.refl fun k => by
            simp only [spliceSelfRec, beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]
            rw [eval_bindCall, shiftArgs_eval hSh, hA]; rfl
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok, applyCont]
          refine Fwd.of_eq' (Fwd.bind_mono (FMono.evalCall P' h ws) (fun v => FMono.eval P' (eEnv.insert x v) rest eBody) (ihCall h ws) hM) fun k => by
            simp only [spliceSelfRec, beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte]
            rw [eval_bindCall, shiftArgs_eval hSh, hA]
            simp only [Result.ofOption, Result.bind_ok]
            congr 1; funext v
            rw [eval_jmp, lookupJ_retStackFwd (hRet.2 jRet vTmp hRJ) hJ, hLk]
            simp [Result.ofOption, Fir.evalArgs, Arg.eval, Src.NatMap.get?_insert_self, jumpTo, JEntry.after, Fir.bindAll]; rfl
  | .trap, _, _, _, _, _, _, _, _ => by
    rw [eval_trap]
    exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .trap (by simp)) fun _ => by rw [spliceSelfRec, eval_trap]
termination_by c => sizeOf c

private theorem eval_spliceSelfRecAlts_fwd {P : Program} {hot : Src.NatSet} {fenv : InlineEnv}
    {g : FunId} {nParams k₁ vOff jOff jLoop : Nat}
    {retJoin : Option (JoinId × Var)} {tailJ : List JEntry} {cont : Val → Result Val}
    (ihCall : ∀ h ws, Fwd (Fir.evalCall P k₁ h ws) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k h ws))
    (hRet : RetTailOk jOff retJoin tailJ)
    (hCont : ContFwd (inlineRoundWith hot fenv P) retJoin tailJ cont)
    (hLoop : LoopFwd P (inlineRoundWith hot fenv P) g nParams k₁ jOff jLoop retJoin tailJ cont) :
    ∀ (alts : List Alt) (key : Key.CtorKey) (d : Option Code) (ρc ρh : Env) (J₁ J₂ : List JEntry),
      hasRecJpAlts alts = false → hasRecJpOpt d = false →
      isSelfTailOnlyAlts g nParams alts = true → isSelfTailOnlyOpt g nParams d = true →
      EnvShifted vOff ρc ρh →
      ShiftJStackFwd P (inlineRoundWith hot fenv P) k₁ vOff jOff retJoin tailJ cont J₁ J₂ →
      Fwd (applyCont retJoin cont (Fir.evalAlts P k₁ ρc J₁ key alts d))
        (fun k => Fir.evalAlts (inlineRoundWith hot fenv P) k ρh (J₂ ++ tailJ) key
          (spliceSelfRecAlts g vOff jOff jLoop retJoin alts) (spliceSelfRecOpt g vOff jOff jLoop retJoin d))
  | [], key, d, ρc, ρh, J₁, J₂, _, hnrD, _, hstD, hSh, hJ => by
    rw [evalAlts_nil]
    cases d with
    | none =>
      exact Fwd.of_eq' (Fwd.applyCont_nonOk retJoin cont .stuck (by simp)) fun _ => by
        rw [spliceSelfRecAlts, evalAlts_nil]; rfl
    | some dc =>
      exact Fwd.of_eq' (eval_spliceSelfRec_fwd ihCall hRet hCont hLoop dc ρc ρh J₁ J₂ hnrD hstD hSh hJ) fun _ => by
        rw [spliceSelfRecAlts, evalAlts_nil]; rfl
  | .mk ck b :: r, key, d, ρc, ρh, J₁, J₂, hnr, hnrD, hst, hstD, hSh, hJ => by
    simp only [hasRecJpAlts, Bool.or_eq_false_iff] at hnr
    simp only [isSelfTailOnlyAlts, Bool.and_eq_true] at hst
    by_cases hEq : ck = key
    · rw [evalAlts_cons]; simp only [hEq, ↓reduceIte]
      exact Fwd.of_eq' (eval_spliceSelfRec_fwd ihCall hRet hCont hLoop b ρc ρh J₁ J₂ hnr.1 hst.1 hSh hJ) fun _ => by
        rw [spliceSelfRecAlts, evalAlts_cons]; simp only [↓reduceIte]
    · rw [evalAlts_cons]; simp only [hEq, ↓reduceIte]
      exact Fwd.of_eq' (eval_spliceSelfRecAlts_fwd ihCall hRet hCont hLoop r key d ρc ρh J₁ J₂ hnr.2 hnrD hst.2 hstD hSh hJ) fun _ => by
        rw [spliceSelfRecAlts, evalAlts_cons]; simp only [hEq, ↓reduceIte]
termination_by alts _ d => sizeOf alts + sizeOf d
end

private theorem eval_spliceStraight_fwd {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} {k₁ vOff gV : Nat}
    (ihCall : ∀ h ws, Fwd (Fir.evalCall P k₁ h ws) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k h ws))
    {x : Var} {k' : Code} {J₂ : List JEntry} {cont : Val → Result Val} :
    ∀ (c : Code) (ρc ρh : Env),
      isStraightLine c = true → varBoundCode c ≤ gV → EnvShifted vOff ρc ρh → DomBelow (vOff + gV) ρh →
      (∀ ρh' v, EnvAgreeBelow vOff ρh ρh' → DomBelow (vOff + gV) ρh' →
        Fwd (cont v) (fun k => Fir.eval (inlineRoundWith hot fenv P) k (ρh'.insert x v) J₂ k')) →
      Fwd ((Fir.eval P k₁ ρc [] c).bind cont)
        (fun k => Fir.eval (inlineRoundWith hot fenv P) k ρh J₂ (spliceStraight vOff x k' c))
  | .ret a, ρc, ρh, _, _, hSh, hDom, hK => by
    rw [eval_ret]
    cases ha : a.eval ρc with
    | none =>
      exact Fwd.of_eq' Fwd.refl fun k => by
        rw [spliceStraight, eval_bind_arg, evalRhs_arg, shiftArg_eval hSh, ha]; rfl
    | some v =>
      simp only [Result.ofOption, Result.bind_ok]
      exact Fwd.of_eq' (hK ρh v (fun _ _ => rfl) hDom) fun k => by
        rw [spliceStraight, eval_bind_arg, evalRhs_arg, shiftArg_eval hSh, ha]; rfl
  | .tcall h bs, ρc, ρh, _, _, hSh, hDom, hK => by
    let P' := inlineRoundWith hot fenv P
    rw [eval_tcall]
    cases hA : Fir.evalArgs ρc bs with
    | none =>
      exact Fwd.of_eq' Fwd.refl fun k => by rw [spliceStraight, eval_bindCall, shiftArgs_eval hSh, hA]; rfl
    | some ws =>
      simp only [Result.ofOption, Result.bind_ok]
      refine Fwd.of_eq'
        (Fwd.bind_mono (FMono.evalCall P' h ws) (fun v => FMono.eval P' (ρh.insert x v) J₂ k') (ihCall h ws) fun v =>
          hK ρh v (fun _ _ => rfl) hDom)
        fun k => by rw [spliceStraight, eval_bindCall, shiftArgs_eval hSh, hA]; rfl
  | .bind y r body, ρc, ρh, hSt, hB, hSh, hDom, hK => by
    let P' := inlineRoundWith hot fenv P
    simp only [varBoundCode, Nat.max_le] at hB
    have hK' : ∀ v ρh' w, EnvAgreeBelow vOff (ρh.insert (vOff + y) v) ρh' → DomBelow (vOff + gV) ρh' →
        Fwd (cont w) (fun k => Fir.eval P' k (ρh'.insert x w) J₂ k') :=
      fun v ρh' w hAg hD => hK ρh' w (fun z hz => by
        rw [← hAg z hz, Src.NatMap.get?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hz (Nat.le_add_right _ _)))]) hD
    have hDomIns : ∀ v, DomBelow (vOff + gV) (ρh.insert (vOff + y) v) := fun v =>
      hDom.insert (Nat.add_lt_add_left (Nat.lt_of_succ_le hB.1) vOff) v
    cases r with
    | call h bs =>
      rw [eval_bindCall]
      cases hA : Fir.evalArgs ρc bs with
      | none =>
        exact Fwd.of_eq' Fwd.refl fun k => by
          rw [spliceStraight, shiftRhs, eval_bindCall, shiftArgs_eval hSh, hA]; rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok, Result.bind_assoc]
        refine Fwd.of_eq'
          (Fwd.bind_mono (FMono.evalCall P' h ws) (fun v => FMono.eval P' (ρh.insert (vOff + y) v) J₂ _) (ihCall h ws) fun v =>
            eval_spliceStraight_fwd ihCall body _ _ hSt hB.2.2 (hSh.insert y v) (hDomIns v) (hK' v))
          fun k => by rw [spliceStraight, shiftRhs, eval_bindCall, shiftArgs_eval hSh, hA]; rfl
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      rw [eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h), Result.bind_assoc]
      refine Fwd.of_eq'
        (Fwd.bind_same fun v =>
          eval_spliceStraight_fwd ihCall body _ _ hSt hB.2.2 (hSh.insert y v) (hDomIns v) (hK' v))
        fun k => by
          rw [spliceStraight, eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h), evalRhs_inlineRoundWith, shiftRhs_eval hSh]
  | .jp .., _, _, hSt, _, _, _, _ | .jmp .., _, _, hSt, _, _, _, _ | .case .., _, _, hSt, _, _, _, _ | .trap, _, _, hSt, _, _, _, _ => by
    simp [isStraightLine] at hSt

private inductive ExpandJStackFwd (P P' : Program) (fenv : InlineEnv) (self : FunId) (n v0 j0 : Nat) :
    List JEntry → List JEntry → Prop where
  | nil : ExpandJStackFwd P P' fenv self n v0 j0 [] []
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      ExpandJRel fenv self v0 j0 e₁ e₂ →
      (e₁.charged = false → ∀ ρ₁' ρ₂', EnvAgreeBelow v0 ρ₁' ρ₂' →
        (∃ st st', v0 ≤ st.vOff ∧ j0 ≤ st.jOff ∧ DomBelow st.vOff ρ₂' ∧ expandCode fenv self st e₁.body = (e₂.body, st')) →
        Fwd (Fir.eval P n ρ₁' (e₁.after r₁) e₁.body) (fun k => Fir.eval P' k ρ₂' (e₂.after r₂) e₂.body)) →
      ExpandJStackFwd P P' fenv self n v0 j0 r₁ r₂ →
      ExpandJStackFwd P P' fenv self n v0 j0 (e₁ :: r₁) (e₂ :: r₂)

private theorem ExpandJStackFwd.toForall2 {P P' : Program} {fenv : InlineEnv} {self : FunId} {n v0 j0 : Nat} :
    ∀ {J₁ J₂}, ExpandJStackFwd P P' fenv self n v0 j0 J₁ J₂ → Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons he _ hr => .cons he hr.toForall2

private theorem lookupJ_expandStackFwd {P P' : Program} {fenv : InlineEnv} {self : FunId} {n v0 j0 : Nat} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, ExpandJStackFwd P P' fenv self n v0 j0 J₁ J₂ →
      match Fir.lookupJ j J₁ with
      | none => Fir.lookupJ j J₂ = none
      | some (e₁, r₁) => ∃ e₂ r₂, Fir.lookupJ j J₂ = some (e₂, r₂) ∧ ExpandJRel fenv self v0 j0 e₁ e₂ ∧
          Forall2 (ExpandJRel fenv self v0 j0) r₁ r₂ ∧
          (e₁.charged = false → ∀ ρ₁' ρ₂', EnvAgreeBelow v0 ρ₁' ρ₂' →
            (∃ st st', v0 ≤ st.vOff ∧ j0 ≤ st.jOff ∧ DomBelow st.vOff ρ₂' ∧ expandCode fenv self st e₁.body = (e₂.body, st')) →
            Fwd (Fir.eval P n ρ₁' (e₁.after r₁) e₁.body) (fun k => Fir.eval P' k ρ₂' (e₂.after r₂) e₂.body))
  | [], [], .nil => rfl
  | e₁ :: _, e₂ :: _, .cons he hU hrest => by
    simp only [Fir.lookupJ]
    by_cases heq : e₁.id = j
    · subst heq; simp only [he.1, ↓reduceIte]; exact ⟨e₂, _, rfl, he, hrest.toForall2, hU⟩
    · have h2 : e₂.id ≠ j := he.1 ▸ heq
      simp only [heq, h2, ↓reduceIte]; exact lookupJ_expandStackFwd j hrest

mutual
private theorem eval_expand_fwd {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} (hValid : ValidEnv P fenv) {n : Nat}
    (ihCall : ∀ m < n, ∀ f args, Fwd (Fir.evalCall P m f args) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k f args))
    (ihExp : ∀ m < n, ∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      Fwd (Fir.eval P m ρ₁ J₁ c) (fun k => Fir.eval (inlineRoundWith hot fenv P) k ρ₂ J₂ c'))
    (ihSelfCall : ∀ f args, Fwd (Fir.evalCall P n f args) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k f args))
    {self : FunId} {v0 j0 : Nat} :
    ∀ (c : Code) (st : ExpSt) (c' : Code) (st' : ExpSt) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      ExpandJStackFwd P (inlineRoundWith hot fenv P) fenv self n v0 j0 J₁ J₂ →
      Fwd (Fir.eval P n ρ₁ J₁ c) (fun k => Fir.eval (inlineRoundWith hot fenv P) k ρ₂ J₂ c')
  | .bind x r k, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, hJ, hv, hj, hAg, hDom, hJS => by
    let P' := inlineRoundWith hot fenv P
    simp only [varBoundCode, Nat.max_le] at hV; rcases hV with ⟨hVx, hVr, hVk⟩
    cases r with
    | call g as =>
      simp only [expandCode] at hExp
      split at hExp
      · rename_i ic cost hP
        rcases pickCallee_spec hValid hP with ⟨hFun, hArity, hGV, _, _, hNR, hStr, hSR, _⟩
        have hVPar : varBoundList (ic.fd.params.map (·.1)) ≤ ic.vars := Nat.le_trans (Nat.le_max_left _ _) hGV
        have hVBody : varBoundCode ic.fd.body ≤ ic.vars := Nat.le_trans (Nat.le_max_right _ _) hGV
        have hPSLen : (ic.fd.params.map (·.1)).length = as.length := by simp [hArity]
        cases hRec : ic.selfRec with
        | true =>
          simp only [hRec, ↓reduceIte] at hExp
          cases hk : expandCode fenv self ⟨st.vOff + ic.vars + 1, st.jOff + 2 + ic.joins, st.callerSz + cost, st.progRem - cost⟩ k with
          | mk k' st1 =>
            simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
            let eRet : JEntry := { id := st.jOff, charged := false, env := ρ₂, params := [x], body := k', isRec := false }
            let body' := spliceSelfRec g st.vOff (st.jOff + 2) (st.jOff + 1) (some (st.jOff, st.vOff + ic.vars)) ic.fd.body
            let ps' := (ic.fd.params.map (·.1)).map (st.vOff + ·)
            let eLoopC : JEntry := { id := st.jOff + 1, charged := true, env := ρ₂, params := ps', body := body', isRec := true }
            rw [eval_bindCall]
            cases hA : Fir.evalArgs ρ₁ as with
            | none =>
              exact Fwd.of_eq' Fwd.refl fun k2 => by
                rw [eval_jp, eval_jp, eval_jmp, ← evalArgs_agree hAg hVr, hA]
                simp [Fir.lookupJ, Result.ofOption]; rfl
            | some vs =>
              have hLenVs : vs.length = ic.fd.params.length := by rw [Fir.evalArgs_length ρ₁ hA, hArity]
              have hLenPs' : vs.length = ((ic.fd.params.map (·.1)).map (st.vOff + ·)).length := by simp [hLenVs]
              simp only [Result.ofOption, Result.bind_ok]
              cases n with
              | zero =>
                rw [evalCall_of P _ hFun, callFun]; simp only [hLenVs, ↓reduceIte]
                intro hne; exact absurd rfl hne
              | succ m =>
                have hTailJ : JDomBelow (st.jOff + 2) (eLoopC :: eRet :: J₂) := fun e he => by
                  rcases List.mem_cons.mp he with rfl | he1
                  · exact Nat.lt_succ_self (st.jOff + 1)
                  · rcases List.mem_cons.mp he1 with rfl | he2
                    · exact Nat.lt_trans (Nat.lt_succ_self st.jOff) (Nat.lt_succ_self (st.jOff + 1))
                    · have hlt := Nat.lt_of_lt_of_le (JDomBelow_of_expand hJS.toForall2 e he2) hj
                      exact Nat.lt_trans hlt (Nat.lt_trans (Nat.lt_succ_self st.jOff) (Nat.lt_succ_self (st.jOff + 1)))
                have hv1 : v0 ≤ st.vOff + ic.vars + 1 := Nat.le_trans hv (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
                have hj1 : j0 ≤ st.jOff + 2 + ic.joins := Nat.le_trans hj (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))
                have hCont : ContFwd P' (some (st.jOff, st.vOff + ic.vars)) (eLoopC :: eRet :: J₂)
                    (fun v => Fir.eval P (m + 1) (ρ₁.insert x v) J₁ k) := by
                  intro jR vT hEq; cases hEq
                  refine ⟨x, ρ₂, k', J₂, by simp [Fir.lookupJ, eLoopC, eRet], fun v => ?_⟩
                  exact eval_expand_fwd hValid ihCall ihExp ihSelfCall k _ k' st1 _ _ J₁ J₂
                    hk hVk hJ hv1 hj1 (hAg.insert x v)
                    ((hDom.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))).insert
                      (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) hv1) v) hJS
                have hRunLoop : ∀ j ≤ m, ∀ ws, ws.length = ic.fd.params.length →
                    Fwd (applyCont (some (st.jOff, st.vOff + ic.vars))
                          (fun v => Fir.eval P (m + 1) (ρ₁.insert x v) J₁ k)
                          (Fir.eval P j (Fir.bindAll .leaf (ic.fd.params.map (·.1)) ws) [] ic.fd.body))
                      (fun k2 => Fir.eval P' k2 (Fir.bindAll ρ₂ ps' ws) (eLoopC :: eRet :: J₂) body') := by
                  intro j; induction j with
                  | zero =>
                    intro h0 ws hws
                    have hLoop0 : LoopFwd P P' g ic.fd.params.length 0 (st.jOff + 2) (st.jOff + 1)
                        (some (st.jOff, st.vOff + ic.vars)) (eLoopC :: eRet :: J₂)
                        (fun v => Fir.eval P (m + 1) (ρ₁.insert x v) J₁ k) := by
                      refine ⟨Nat.lt_succ_self (st.jOff + 1), eLoopC, eRet :: J₂, by simp [Fir.lookupJ, eLoopC], fun us hus => ?_⟩
                      rw [evalCall_of P _ hFun, callFun]; simp only [hus, ↓reduceIte]
                      intro hne; exact absurd rfl hne
                    exact eval_spliceSelfRec_fwd (ihCall 0 (by omega))
                      ⟨hTailJ, fun _ _ hE => by cases hE; exact Nat.lt_trans (Nat.lt_succ_self st.jOff) (Nat.lt_succ_self (st.jOff + 1))⟩
                      hCont hLoop0 ic.fd.body _ _ [] [] hNR (hSR hRec)
                      ((EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) ws) .nil
                  | succ j0 ihJ =>
                    intro hjm ws hws
                    have hLoopJ : LoopFwd P P' g ic.fd.params.length (j0 + 1) (st.jOff + 2) (st.jOff + 1)
                        (some (st.jOff, st.vOff + ic.vars)) (eLoopC :: eRet :: J₂)
                        (fun v => Fir.eval P (m + 1) (ρ₁.insert x v) J₁ k) := by
                      refine ⟨Nat.lt_succ_self (st.jOff + 1), eLoopC, eRet :: J₂, by simp [Fir.lookupJ, eLoopC], fun us hus hne => ?_⟩
                      rw [evalCall_of P _ hFun, callFun] at hne ⊢
                      simp only [hus, ↓reduceIte, later] at hne ⊢
                      rcases ihJ (by omega) us hus hne with ⟨kSub, hkSub⟩
                      have hLu : us.length = ps'.length := by simp [ps', hus]
                      exact ⟨kSub + 1, by simp only [jumpTo, eLoopC, hLu, ↓reduceIte, later, JEntry.after]; exact hkSub⟩
                    exact eval_spliceSelfRec_fwd (ihCall (j0 + 1) (by omega))
                      ⟨hTailJ, fun _ _ hE => by cases hE; exact Nat.lt_trans (Nat.lt_succ_self st.jOff) (Nat.lt_succ_self (st.jOff + 1))⟩
                      hCont hLoopJ ic.fd.body _ _ [] [] hNR (hSR hRec)
                      ((EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) ws) .nil
                rw [evalCall_of P _ hFun, callFun]; simp only [hLenVs, ↓reduceIte, later]
                refine Fwd.of_eq' (hRunLoop m (Nat.le_refl m) vs hLenVs) fun k2 => by
                  rw [eval_jp, eval_jp, eval_jmp, ← evalArgs_agree hAg hVr, hA]
                  simp only [Fir.lookupJ, ↓reduceIte, Result.ofOption, Result.bind_ok, jumpTo, JEntry.after, Bool.false_eq_true, hLenPs']
                  rfl
        | false =>
          simp only [hRec, Bool.false_eq_true, ↓reduceIte] at hExp
          cases hS : ic.straight with
          | true =>
            simp only [hS, ↓reduceIte] at hExp
            cases hk : expandCode fenv self ⟨st.vOff + ic.vars, st.jOff, st.callerSz + cost, st.progRem - cost⟩ k with
            | mk k' st1 =>
              simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
              rw [eval_bindCall]
              cases hA : Fir.evalArgs ρ₁ as with
              | none =>
                exact Fwd.of_eq' Fwd.refl fun k2 => eval_bindParams_none P' k2 hv _ _ ρ₁ ρ₂ J₂ _ hPSLen hVr hAg hA
              | some vs =>
                have hLenVs : vs.length = ic.fd.params.length := by rw [Fir.evalArgs_length ρ₁ hA, hArity]
                simp only [Result.ofOption, Result.bind_ok]
                have hBP := fun k2 => eval_bindParams_some P' k2 hv _ _ ρ₁ ρ₂ J₂ (spliceStraight st.vOff x k' ic.fd.body) vs hPSLen hVr hAg hA
                rw [evalCall_of P _ hFun, callFun]; simp only [hLenVs, ↓reduceIte]
                cases n with
                | zero => intro hne; exact absurd rfl hne
                | succ m =>
                  rw [later]
                  have hSh := (EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) vs
                  have hDom' := bindAll_dom_of_ge (ic.fd.params.map (·.1)) vs (hDom.mono (Nat.le_add_right _ _)) hVPar
                  refine Fwd.of_eq'
                    (eval_spliceStraight_fwd (ihCall m (Nat.lt_succ_self m)) ic.fd.body _ _ (hStr hS) hVBody hSh hDom' fun ρh' v hAgH hDomH => by
                      have hAgSub : EnvAgreeBelow v0 ρ₁ ρh' := fun z hz => by rw [(hBP 0).1 z hz, hAgH z (Nat.lt_of_lt_of_le hz hv)]
                      exact eval_expand_fwd hValid ihCall ihExp ihSelfCall k _ k' st1 _ _ J₁ J₂ hk hVk hJ
                        (Nat.le_trans hv (Nat.le_add_right _ _)) hj (hAgSub.insert x v)
                        (hDomH.insert (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) (Nat.le_trans hv (Nat.le_add_right _ _))) v) hJS)
                    fun k2 => (hBP k2).2
          | false =>
            simp only [hS, Bool.false_eq_true, ↓reduceIte] at hExp
            cases hk : expandCode fenv self ⟨st.vOff + ic.vars + 1, st.jOff + 1 + ic.joins, st.callerSz + cost, st.progRem - cost⟩ k with
            | mk k' st1 =>
              simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
              rw [eval_bindCall]
              let Jret : List JEntry := { id := st.jOff, charged := false, env := ρ₂, params := [x], body := k', isRec := false } :: J₂
              cases hA : Fir.evalArgs ρ₁ as with
              | none =>
                exact Fwd.of_eq' Fwd.refl fun k2 => by
                  rw [eval_jp]; exact eval_bindParams_none P' k2 hv _ _ ρ₁ ρ₂ Jret _ hPSLen hVr hAg hA
              | some vs =>
                have hLenVs : vs.length = ic.fd.params.length := by rw [Fir.evalArgs_length ρ₁ hA, hArity]
                simp only [Result.ofOption, Result.bind_ok]
                rw [evalCall_of P _ hFun, callFun]; simp only [hLenVs, ↓reduceIte]
                cases n with
                | zero => intro hne; exact absurd rfl hne
                | succ m =>
                  rw [later]
                  have hSh := (EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) vs
                  have hTailJ : JDomBelow (st.jOff + 1) Jret := fun e he => by
                    rcases List.mem_cons.mp he with rfl | he'
                    · exact Nat.lt_succ_self _
                    · exact Nat.lt_trans (Nat.lt_of_lt_of_le (JDomBelow_of_expand hJS.toForall2 e he') hj) (Nat.lt_succ_self _)
                  have hCont : ContFwd P' (some (st.jOff, st.vOff + ic.vars)) Jret
                      (fun v => Fir.eval P (m + 1) (ρ₁.insert x v) J₁ k) := by
                    intro jR vT hEq; cases hEq
                    refine ⟨x, ρ₂, k', J₂, by simp [Fir.lookupJ, Jret], fun v => ?_⟩
                    have hv1 : v0 ≤ st.vOff + ic.vars + 1 := Nat.le_trans hv (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
                    have hj1 : j0 ≤ st.jOff + 1 + ic.joins := Nat.le_trans hj (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
                    exact eval_expand_fwd hValid ihCall ihExp ihSelfCall k _ k' st1 _ _ J₁ J₂ hk hVk hJ hv1 hj1 (hAg.insert x v)
                      ((hDom.mono (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))).insert
                        (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) hv1) v) hJS
                  refine Fwd.of_eq'
                    (eval_splice_fwd (ihCall m (Nat.lt_succ_self m))
                      ⟨hTailJ, fun _ _ hEq => by cases hEq; exact Nat.lt_succ_self _⟩ hCont
                      ic.fd.body _ _ [] [] hNR hSh .nil)
                    fun k2 => by rw [eval_jp]; exact (eval_bindParams_some P' k2 hv _ _ ρ₁ ρ₂ Jret _ vs hPSLen hVr hAg hA).2
      · cases hk : expandCode fenv self st k with
        | mk k' st1 =>
          simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
          rw [eval_bindCall]
          cases hA : Fir.evalArgs ρ₁ as with
          | none =>
            exact Fwd.of_eq' Fwd.refl fun k2 => by rw [eval_bindCall, ← evalArgs_agree hAg hVr, hA]; rfl
          | some vs =>
            simp only [Result.ofOption, Result.bind_ok]
            refine Fwd.of_eq'
              (Fwd.bind_mono (FMono.evalCall P' g vs) (fun v => FMono.eval P' (ρ₂.insert x v) J₂ k') (ihSelfCall g vs) fun v =>
                eval_expand_fwd hValid ihCall ihExp ihSelfCall k st k' st1 _ _ J₁ J₂ hk hVk hJ hv hj (hAg.insert x v)
                  (hDom.insert (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) hv) v) hJS)
              fun k2 => by rw [eval_bindCall, ← evalArgs_agree hAg hVr, hA]; rfl
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      simp only [expandCode] at hExp
      cases hk : expandCode fenv self st k with
      | mk k' st1 =>
        simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
        rw [eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h)]
        refine Fwd.of_eq'
          (Fwd.bind_same fun v =>
            eval_expand_fwd hValid ihCall ihExp ihSelfCall k st k' st1 _ _ J₁ J₂ hk hVk hJ hv hj (hAg.insert x v)
              (hDom.insert (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hVx) hv) v) hJS)
          fun k2 => by
            rw [eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h), evalRhs_inlineRoundWith, ← evalRhs_agree hAg hVr]
  | .jp j ps rec b k, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, hJ, hv, hj, hAg, hDom, hJS => by
    let P' := inlineRoundWith hot fenv P
    simp only [varBoundCode, Nat.max_le] at hV; rcases hV with ⟨hVp, hVb, hVk⟩
    simp only [joinBoundCode, Nat.max_le] at hJ; rcases hJ with ⟨hJj, hJb, hJk⟩
    simp only [expandCode] at hExp
    cases hb : expandCode fenv self st b with
    | mk b' st1 =>
      simp only [hb] at hExp
      cases hk : expandCode fenv self st1 k with
      | mk k' st2 =>
        simp only [hk, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
        have hSup : st.vOff ≤ st1.vOff ∧ st.jOff ≤ st1.jOff := by
          have := expandCode_supply_le fenv self b st; rw [hb] at this; exact this
        let e₁ : JEntry := { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
        let e₂ : JEntry := { id := j, charged := false, env := ρ₂, params := ps, body := b', isRec := rec }
        rw [eval_jp]
        have hRel : ExpandJRel fenv self v0 j0 e₁ e₂ :=
          ⟨rfl, Nat.lt_of_succ_le hJj, rfl, rfl, rfl, hVp, hVb, hJb, hAg, st, st1, hv, hj, hDom, hb⟩
        have hU : (e₁.charged = false) → ∀ ρ₁' ρ₂', EnvAgreeBelow v0 ρ₁' ρ₂' →
            (∃ stB stB', v0 ≤ stB.vOff ∧ j0 ≤ stB.jOff ∧ DomBelow stB.vOff ρ₂' ∧ expandCode fenv self stB b = (b', stB')) →
            Fwd (Fir.eval P n ρ₁' (e₁.after J₁) b) (fun k2 => Fir.eval P' k2 ρ₂' (e₂.after J₂) b') := by
          intro _ ρ₁' ρ₂' hAg' ⟨stB, stB', hvB, hjB, hDomB, hExpB⟩
          cases rec with
          | false => exact eval_expand_fwd hValid ihCall ihExp ihSelfCall b stB b' stB' ρ₁' ρ₂' J₁ J₂ hExpB hVb hJb hvB hjB hAg' hDomB hJS
          | true =>
            have hRelC : ExpandJRel fenv self v0 j0 { e₁ with charged := true } { e₂ with charged := true } :=
              ⟨rfl, Nat.lt_of_succ_le hJj, rfl, rfl, rfl, hVp, hVb, hJb, hAg, st, st1, hv, hj, hDom, hb⟩
            exact eval_expand_fwd hValid ihCall ihExp ihSelfCall b stB b' stB' ρ₁' ρ₂' _ _ hExpB hVb hJb hvB hjB hAg' hDomB (.cons hRelC (fun h => nomatch h) hJS)
        exact Fwd.of_eq'
          (eval_expand_fwd hValid ihCall ihExp ihSelfCall k st1 k' st2 ρ₁ ρ₂ _ _ hk hVk hJk
            (Nat.le_trans hv hSup.1) (Nat.le_trans hj hSup.2) hAg (hDom.mono hSup.1) (.cons hRel hU hJS))
          fun k2 => eval_jp ..
  | .jmp j as, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, _, _, _, hAg, _, hJS => by
    simp only [expandCode, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
    have hLk := lookupJ_expandStackFwd j hJS
    cases hL : Fir.lookupJ j J₁ with
    | none =>
      simp only [hL] at hLk
      rw [eval_jmp, hL]
      exact Fwd.of_eq' Fwd.refl fun k2 => by rw [eval_jmp, hLk]; rfl
    | some pair =>
      rcases pair with ⟨e₁, r₁⟩; simp only [hL] at hLk
      rcases hLk with ⟨e₂, r₂, hLk2, he, hrF, hU⟩
      rcases he with ⟨hid, hlt, hch, hps, hrec, hVp, hVb, hJb, hEag, stE, stE', hvE, hjE, hDomE, hExpE⟩
      rw [eval_jmp, hL]
      cases hA : Fir.evalArgs ρ₁ as with
      | none =>
        exact Fwd.of_eq' Fwd.refl fun k2 => by rw [eval_jmp, hLk2, ← evalArgs_agree hAg hV, hA]; rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok, jumpTo]
        by_cases hLen : vs.length = e₁.params.length
        · simp only [hLen, ↓reduceIte]
          have hAg' := hEag.bindAll e₁.params vs
          have hDom' := DomBelow.bindAll e₁.params vs hDomE (Nat.le_trans hVp hvE)
          cases hCh : e₁.charged with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Fwd.of_eq' (hU hCh _ _ hAg' ⟨stE, stE', hvE, hjE, hDom', hExpE⟩) fun k2 => by
              rw [eval_jmp, hLk2, ← evalArgs_agree hAg hV, hA]
              simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hch, hCh, hLen, Bool.false_eq_true, ↓reduceIte]
          | true =>
            simp only [↓reduceIte]
            cases n with
            | zero => intro hne; exact absurd rfl hne
            | succ m =>
              intro hne
              have hHe : ExpandJRel fenv self v0 j0 e₁ e₂ :=
                ⟨hid, hlt, hch, hps, hrec, hVp, hVb, hJb, hEag, stE, stE', hvE, hjE, hDomE, hExpE⟩
              rcases ihExp m (Nat.lt_succ_self m) self v0 j0 stE e₁.body e₂.body stE' _ _ (e₁.after r₁) (e₂.after r₂)
                hExpE hVb hJb hvE hjE hAg' hDom' (hHe.after hrF) hne with ⟨kSub, hkSub⟩
              refine ⟨kSub + 1, ?_⟩
              dsimp only
              rw [eval_jmp, hLk2, ← evalArgs_agree hAg hV, hA]
              simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hch, hCh, hLen, ↓reduceIte, later]
              exact hkSub
        · simp only [hLen, ↓reduceIte]
          exact Fwd.of_eq' Fwd.refl fun k2 => by
            rw [eval_jmp, hLk2, ← evalArgs_agree hAg hV, hA]
            simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hLen, ↓reduceIte]
  | .case x alts d, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, hJ, hv, hj, hAg, hDom, hJS => by
    simp only [varBoundCode, Nat.max_le] at hV; rcases hV with ⟨hVx, hVa, hVd⟩
    simp only [joinBoundCode, Nat.max_le] at hJ; rcases hJ with ⟨hJa, hJd⟩
    simp only [expandCode] at hExp
    cases ha : expandAlts fenv self st alts with
    | mk alts' st1 =>
      simp only [ha] at hExp
      cases hd : expandOpt fenv self st1 d with
      | mk d' st2 =>
        simp only [hd, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
        rw [eval_case]
        cases hX : ρ₁.get? x with
        | none =>
          exact Fwd.of_eq' Fwd.refl fun k2 => by
            rw [eval_case, ← hAg x (Nat.lt_of_succ_le hVx), hX]; rfl
        | some val =>
          simp only [Result.ofOption, Result.bind_ok]
          cases hKey : val.asCtor P.known with
          | none =>
            exact Fwd.of_eq' Fwd.refl fun k2 => by
              rw [eval_case, ← hAg x (Nat.lt_of_succ_le hVx), hX, inlineRoundWith_known]
              simp only [Result.ofOption, Result.bind_ok, hKey]
          | some pair =>
            refine Fwd.of_eq'
              (eval_expandAlts_fwd hValid ihCall ihExp ihSelfCall alts pair.1 st alts' st1 d d' st2 ρ₁ ρ₂ J₁ J₂
                ha hd hVa hJa hVd hJd hv hj hAg hDom hJS)
              fun k2 => by
                rw [eval_case, ← hAg x (Nat.lt_of_succ_le hVx), hX, inlineRoundWith_known]
                simp only [Result.ofOption, Result.bind_ok, hKey]
  | .ret a, st, c', st', ρ₁, ρ₂, _, _, hExp, hV, _, _, _, hAg, _, _ => by
    simp only [expandCode, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
    rw [eval_ret]
    exact Fwd.of_eq' Fwd.refl fun k2 => by rw [eval_ret, ← arg_eval_agree hAg hV]
  | .tcall g as, st, c', st', ρ₁, ρ₂, J₁, J₂, hExp, hV, _, hv, hj, hAg, hDom, hJS => by
    let P' := inlineRoundWith hot fenv P
    simp only [expandCode] at hExp
    cases hP : pickCallee fenv self st g as.length 0 false with
    | none =>
      simp only [hP, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
      rw [eval_tcall]
      cases hA : Fir.evalArgs ρ₁ as with
      | none =>
        exact Fwd.of_eq' Fwd.refl fun k2 => by rw [eval_tcall, ← evalArgs_agree hAg hV, hA]; rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        exact Fwd.of_eq' (ihSelfCall g vs) fun k2 => by rw [eval_tcall, ← evalArgs_agree hAg hV, hA]; rfl
    | some p =>
      rcases p with ⟨ic, cost⟩; simp only [hP, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
      rcases pickCallee_spec hValid hP with ⟨hFun, hArity, _, _, _, hNR, _, _, _⟩
      have hPSLen : (ic.fd.params.map (·.1)).length = as.length := by simp [hArity]
      rw [eval_tcall]
      cases hA : Fir.evalArgs ρ₁ as with
      | none =>
        exact Fwd.of_eq' Fwd.refl fun k2 => eval_bindParams_none P' k2 hv _ _ ρ₁ ρ₂ J₂ _ hPSLen hV hAg hA
      | some vs =>
        have hLenVs : vs.length = ic.fd.params.length := by rw [Fir.evalArgs_length ρ₁ hA, hArity]
        simp only [Result.ofOption, Result.bind_ok]
        rw [evalCall_of P _ hFun, callFun]; simp only [hLenVs, ↓reduceIte]
        cases n with
        | zero => intro hne; exact absurd rfl hne
        | succ m =>
          rw [later]
          have hSh := (EnvShifted.of_domBelow hDom).bindAll (ic.fd.params.map (·.1)) vs
          have hTailJ : JDomBelow st.jOff J₂ := fun e he => Nat.lt_of_lt_of_le (JDomBelow_of_expand hJS.toForall2 e he) hj
          refine Fwd.of_eq'
            (eval_splice_fwd (retJoin := none) (cont := fun _ => .stuck) (ihCall m (Nat.lt_succ_self m))
              ⟨hTailJ, fun _ _ h => by cases h⟩ (fun _ _ h => by cases h) ic.fd.body _ _ [] [] hNR hSh .nil)
            fun k2 => (eval_bindParams_some P' k2 hv _ _ ρ₁ ρ₂ J₂ _ vs hPSLen hV hAg hA).2
  | .trap, st, c', st', _, _, _, _, hExp, _, _, _, _, _, _, _ => by
    simp only [expandCode, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl⟩
    rw [eval_trap]
    exact Fwd.of_eq' Fwd.refl fun _ => eval_trap ..
termination_by c => sizeOf c

private theorem eval_expandAlts_fwd {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} (hValid : ValidEnv P fenv) {n : Nat}
    (ihCall : ∀ m < n, ∀ f args, Fwd (Fir.evalCall P m f args) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k f args))
    (ihExp : ∀ m < n, ∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      Fwd (Fir.eval P m ρ₁ J₁ c) (fun k => Fir.eval (inlineRoundWith hot fenv P) k ρ₂ J₂ c'))
    (ihSelfCall : ∀ f args, Fwd (Fir.evalCall P n f args) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k f args))
    {self : FunId} {v0 j0 : Nat} :
    ∀ (alts : List Alt) (key : Key.CtorKey) (st : ExpSt) (alts' : List Alt) (st' : ExpSt)
      (d d' : Option Code) (st'' : ExpSt) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      expandAlts fenv self st alts = (alts', st') → expandOpt fenv self st' d = (d', st'') →
      varBoundAlts alts ≤ v0 → joinBoundAlts alts ≤ j0 → varBoundOpt d ≤ v0 → joinBoundOpt d ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      ExpandJStackFwd P (inlineRoundWith hot fenv P) fenv self n v0 j0 J₁ J₂ →
      Fwd (Fir.evalAlts P n ρ₁ J₁ key alts d)
        (fun k => Fir.evalAlts (inlineRoundWith hot fenv P) k ρ₂ J₂ key alts' d')
  | [], key, st, alts', st', d, d', st'', ρ₁, ρ₂, J₁, J₂, hEa, hEd, _, _, hVd, hJd, hv, hj, hAg, hDom, hJS => by
    simp only [expandAlts, Prod.mk.injEq] at hEa; rcases hEa with ⟨rfl, rfl⟩
    cases d with
    | none =>
      simp only [expandOpt, Prod.mk.injEq] at hEd; rcases hEd with ⟨rfl, rfl⟩
      rw [evalAlts_nil]; exact Fwd.of_eq' Fwd.refl fun _ => evalAlts_nil ..
    | some dc =>
      simp only [expandOpt] at hEd
      cases hc : expandCode fenv self st dc with
      | mk dc' st1 =>
        simp only [hc, Prod.mk.injEq] at hEd; rcases hEd with ⟨rfl, rfl⟩
        rw [evalAlts_nil]
        exact Fwd.of_eq'
          (eval_expand_fwd hValid ihCall ihExp ihSelfCall dc st dc' st1 ρ₁ ρ₂ J₁ J₂ hc hVd hJd hv hj hAg hDom hJS)
          fun _ => evalAlts_nil ..
  | .mk ck b :: r, key, st, alts', st', d, d', st'', ρ₁, ρ₂, J₁, J₂, hEa, hEd, hVa, hJa, hVd, hJd, hv, hj, hAg, hDom, hJS => by
    simp only [varBoundAlts, Nat.max_le] at hVa; simp only [joinBoundAlts, Nat.max_le] at hJa
    simp only [expandAlts] at hEa
    cases hb : expandCode fenv self st b with
    | mk b' st1 =>
      simp only [hb] at hEa
      cases hr : expandAlts fenv self st1 r with
      | mk r' st2 =>
        simp only [hr, Prod.mk.injEq] at hEa; rcases hEa with ⟨rfl, rfl⟩
        have hSup : st.vOff ≤ st1.vOff ∧ st.jOff ≤ st1.jOff := by
          have := expandCode_supply_le fenv self b st; rw [hb] at this; exact this
        by_cases hEq : ck = key
        · rw [evalAlts_cons]; simp only [hEq, ↓reduceIte]
          exact Fwd.of_eq'
            (eval_expand_fwd hValid ihCall ihExp ihSelfCall b st b' st1 ρ₁ ρ₂ J₁ J₂ hb hVa.1 hJa.1 hv hj hAg hDom hJS)
            fun _ => by rw [evalAlts_cons]; simp only [↓reduceIte]
        · rw [evalAlts_cons]; simp only [hEq, ↓reduceIte]
          exact Fwd.of_eq'
            (eval_expandAlts_fwd hValid ihCall ihExp ihSelfCall r key st1 r' st2 d d' st'' ρ₁ ρ₂ J₁ J₂
              hr hEd hVa.2 hJa.2 hVd hJd (Nat.le_trans hv hSup.1) (Nat.le_trans hj hSup.2) hAg (hDom.mono hSup.1) hJS)
            fun _ => by rw [evalAlts_cons]; simp only [hEq, ↓reduceIte]
termination_by alts _ _ _ _ d => sizeOf alts + sizeOf d
end

private theorem eval_forward_all {P : Program} {hot : Src.NatSet} {fenv : InlineEnv} (hValid : ValidEnv P fenv) :
    ∀ (n : Nat),
      (∀ f args, Fwd (Fir.evalCall P n f args) (fun k => Fir.evalCall (inlineRoundWith hot fenv P) k f args)) ∧
      (∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
        expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
        v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
        Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
        Fwd (Fir.eval P n ρ₁ J₁ c) (fun k => Fir.eval (inlineRoundWith hot fenv P) k ρ₂ J₂ c')) := by
  let P' := inlineRoundWith hot fenv P
  intro n; refine Nat.strongRecOn n fun n ih => ?_
  have ihCall : ∀ m < n, ∀ f args, Fwd (Fir.evalCall P m f args) (fun k => Fir.evalCall P' k f args) :=
    fun m hm => (ih m hm).1
  have ihExp : ∀ m < n, ∀ self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂,
      expandCode fenv self st c = (c', st') → varBoundCode c ≤ v0 → joinBoundCode c ≤ j0 →
      v0 ≤ st.vOff → j0 ≤ st.jOff → EnvAgreeBelow v0 ρ₁ ρ₂ → DomBelow st.vOff ρ₂ →
      Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      Fwd (Fir.eval P m ρ₁ J₁ c) (fun k => Fir.eval P' k ρ₂ J₂ c') :=
    fun m hm => (ih m hm).2
  have hSelfCall : ∀ f args, Fwd (Fir.evalCall P n f args) (fun k => Fir.evalCall P' k f args) := by
    intro f args hne
    cases hf : P.fun? f with
    | none =>
      exact ⟨0, by dsimp only; rw [evalCall_eq, evalCall_eq, inlineRoundWith_fun?_none hot fenv P hf, hf]; rfl⟩
    | some fd =>
      have hCallEq : Fir.evalCall P n f args = callFun P n fd args := by
        rw [evalCall_eq, hf]; rfl
      rw [hCallEq] at hne ⊢
      rcases inlineRoundWith_fun?_some hot fenv P hf with ⟨bud, hf'⟩
      by_cases hLen : args.length = fd.params.length
      · simp only [callFun, hLen, ↓reduceIte] at hne ⊢
        cases n with
        | zero => exact absurd rfl hne
        | succ m =>
          rw [later] at hne ⊢
          have hV0 : varBoundFun fd ≤ max fd.vars (varBoundFun fd) := Nat.le_max_right _ _
          have hVPar : varBoundList (fd.params.map (·.1)) ≤ max fd.vars (varBoundFun fd) := Nat.le_trans (Nat.le_max_left _ _) hV0
          have hVBody : varBoundCode fd.body ≤ max fd.vars (varBoundFun fd) := Nat.le_trans (Nat.le_max_right _ _) hV0
          rcases ihExp m (Nat.lt_succ_self m) f (max fd.vars (varBoundFun fd)) (max fd.joins (joinBoundCode fd.body))
            ⟨max fd.vars (varBoundFun fd), max fd.joins (joinBoundCode fd.body), codeCost fd.body,
              match fd.key with | .dispatch _ => 0 | _ => bud⟩
            fd.body _ _ _ _ [] [] rfl hVBody (Nat.le_max_right _ _) (Nat.le_refl _) (Nat.le_refl _)
            (fun _ _ => rfl) (DomBelow.bindAll (fd.params.map (·.1)) args (fun _ _ => rfl) hVPar) .nil hne with ⟨kSub, hkSub⟩
          refine ⟨kSub + 1, ?_⟩
          rw [evalCall_eq, hf']
          simp only [Result.ofOption, Result.bind_ok, callFun, hLen, ↓reduceIte, later, inlineFun]
          exact hkSub
      · exact ⟨0, by dsimp only; rw [evalCall_eq, hf']; simp [Result.ofOption, callFun, inlineFun_params, hLen]⟩
  have hStack : ∀ self v0 j0 J₁ J₂, Forall2 (ExpandJRel fenv self v0 j0) J₁ J₂ →
      ExpandJStackFwd P P' fenv self n v0 j0 J₁ J₂ := by
    intro self v0 j0 J₁ J₂ hF2; induction hF2 with
    | nil => exact .nil
    | @cons e₁ e₂ r₁ r₂ he _ ihS =>
      refine .cons he (fun _ ρ₁' ρ₂' hAg' ⟨stE, stE', hvE, hjE, hDomE, hExpE⟩ => ?_) ihS
      have hAfter : ExpandJStackFwd P P' fenv self n v0 j0 (e₁.after r₁) (e₂.after r₂) := by
        simp only [JEntry.after, he.2.2.2.2.1]; cases hR : e₁.isRec with
        | false => exact ihS
        | true => exact .cons ⟨he.1, he.2.1, rfl, he.2.2.2.1, rfl, he.2.2.2.2.2⟩ (fun h => nomatch h) ihS
      exact eval_expand_fwd hValid ihCall ihExp hSelfCall _ stE _ stE' ρ₁' ρ₂' _ _
        hExpE he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1 hvE hjE hAg' hDomE hAfter
  exact ⟨hSelfCall, fun self v0 j0 st c c' st' ρ₁ ρ₂ J₁ J₂ hExp hV hJ hv hj hAg hDom hF2 =>
    eval_expand_fwd hValid ihCall ihExp hSelfCall c st c' st' ρ₁ ρ₂ J₁ J₂ hExp hV hJ hv hj hAg hDom
      (hStack self v0 j0 J₁ J₂ hF2)⟩

/-! ## Exact-clock soundness of dead unreachable-callee stubbing (`pruneUnreachable`) -/

private theorem isClosedMap_get? (keep : Src.NatSet) :
    ∀ (m : Src.NatMap Fun) (base w key : Nat) (fd : Fun),
      isClosedMap keep base w m = true → m.get? key = some fd →
      keep.contains (base + w * key) = true → callsIn keep fd.body = true
  | .leaf, _, _, _, _, _, hGet, _ => by simp [Src.NatMap.get?] at hGet
  | .node v z o, base, w, key, fd, hCl, hGet, hKeep => by
    simp only [isClosedMap, Bool.and_eq_true] at hCl
    cases key with
    | zero =>
      simp only [Src.NatMap.get?] at hGet; subst hGet
      simp only [Nat.mul_zero, Nat.add_zero] at hKeep
      have h1 := hCl.1.1; simp only [hKeep, Bool.not_true, Bool.false_or] at h1; exact h1
    | succ n =>
      rw [natMap_get?_succ] at hGet
      let q := (n + 1) / 2
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with hmod | hmod
      · simp only [hmod, ↓reduceIte] at hGet
        have hdiv : n + 1 = 2 * q := by omega
        have hidx : base + w * (n + 1) = base + 2 * w * q := by
          rw [hdiv, ← Nat.mul_assoc, Nat.mul_comm w 2]
        exact isClosedMap_get? keep z base (2 * w) q fd hCl.1.2 hGet (hidx ▸ hKeep)
      · simp only [hmod, Nat.one_ne_zero, ↓reduceIte] at hGet
        have hdiv : n + 1 = 1 + 2 * q := by omega
        have hidx : base + w * (n + 1) = base + w + 2 * w * q := by
          rw [hdiv, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm w 2]
        exact isClosedMap_get? keep o (base + w) (2 * w) q fd hCl.2 hGet (hidx ▸ hKeep)

private theorem pruneMap_get? (keep : Src.NatSet) :
    ∀ (m : Src.NatMap Fun) (base w key : Nat),
      keep.contains (base + w * key) = true →
      (pruneMap keep base w m).get? key = m.get? key
  | .leaf, _, _, _, _ => rfl
  | .node v z o, base, w, key, hKeep => by
    simp only [pruneMap]
    cases key with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hKeep
      cases v <;> simp [Src.NatMap.get?, hKeep]
    | succ n =>
      rw [natMap_get?_succ, natMap_get?_succ]
      let q := (n + 1) / 2
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with hmod | hmod
      · simp only [hmod, ↓reduceIte]
        have hdiv : n + 1 = 2 * q := by omega
        have hidx : base + w * (n + 1) = base + 2 * w * q := by
          rw [hdiv, ← Nat.mul_assoc, Nat.mul_comm w 2]
        exact pruneMap_get? keep z base (2 * w) q (hidx ▸ hKeep)
      · simp only [hmod, Nat.one_ne_zero, ↓reduceIte]
        have hdiv : n + 1 = 1 + 2 * q := by omega
        have hidx : base + w * (n + 1) = base + w + 2 * w * q := by
          rw [hdiv, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm w 2]
        exact pruneMap_get? keep o (base + w) (2 * w) q (hidx ▸ hKeep)

private inductive PruneJStack (P : Program) (keep : Src.NatSet) (n : Nat) : List JEntry → Prop
  | nil : PruneJStack P keep n []
  | cons {e : JEntry} {rest : List JEntry} :
      callsIn keep e.body = true →
      (e.charged = false → ∀ ρ,
        Fir.eval { P with funs := pruneMap keep 0 1 P.funs } n ρ (e.after rest) e.body =
          Fir.eval P n ρ (e.after rest) e.body) →
      PruneJStack P keep n rest →
      PruneJStack P keep n (e :: rest)

private theorem PruneJStack.toCallsIn {P : Program} {keep : Src.NatSet} {n : Nat} :
    ∀ {J : List JEntry}, PruneJStack P keep n J → ∀ e ∈ J, callsIn keep e.body = true
  | _, .nil, _, h => nomatch h
  | _, .cons hB _ hR, e, h => by
    rcases List.mem_cons.mp h with rfl | h'; exact hB; exact hR.toCallsIn e h'

private theorem lookupJ_pruneStack {P : Program} {keep : Src.NatSet} {n : Nat} {j : JoinId} :
    ∀ {J : List JEntry} {e : JEntry} {rest : List JEntry},
      PruneJStack P keep n J → Fir.lookupJ j J = some (e, rest) →
      callsIn keep e.body = true ∧
      (∀ e' ∈ e.after rest, callsIn keep e'.body = true) ∧
      (e.charged = false → ∀ ρ,
        Fir.eval { P with funs := pruneMap keep 0 1 P.funs } n ρ (e.after rest) e.body =
          Fir.eval P n ρ (e.after rest) e.body)
  | _, _, _, .nil, h => by simp [Fir.lookupJ] at h
  | _, e, rest, .cons hB hU hR, hLk => by
    rename_i x xs
    simp only [Fir.lookupJ] at hLk
    by_cases hEq : x.id = j
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLk
      rcases hLk with ⟨rfl, rfl⟩
      refine ⟨hB, ?_, hU⟩
      unfold JEntry.after; cases x.isRec
      · exact hR.toCallsIn
      · intro e' he'; simp only [↓reduceIte, List.mem_cons] at he'
        rcases he' with rfl | he'
        · exact hB
        · exact hR.toCallsIn e' he'
    · simp only [hEq, ↓reduceIte] at hLk
      exact lookupJ_pruneStack hR hLk

mutual
private theorem eval_prune_code {P : Program} {keep : Src.NatSet} {n : Nat}
    (hCall : ∀ f args, keep.contains f = true →
      Fir.evalCall { P with funs := pruneMap keep 0 1 P.funs } n f args = Fir.evalCall P n f args)
    (ihPrev : ∀ m < n, ∀ ρ J c, callsIn keep c = true → (∀ e ∈ J, callsIn keep e.body = true) →
      Fir.eval { P with funs := pruneMap keep 0 1 P.funs } m ρ J c = Fir.eval P m ρ J c) :
    ∀ (c : Code) (ρ : Env) (J : List JEntry),
      callsIn keep c = true → PruneJStack P keep n J →
      Fir.eval { P with funs := pruneMap keep 0 1 P.funs } n ρ J c = Fir.eval P n ρ J c
  | .bind x r k, ρ, J, hC, hJ => by
    let P' : Program := { P with funs := pruneMap keep 0 1 P.funs }
    have hRhs : Fir.evalRhs P' ρ r = Fir.evalRhs P ρ r := by cases r <;> rfl
    cases r with
    | call g as =>
      simp only [callsIn, Bool.and_eq_true] at hC
      rw [eval_bindCall, eval_bindCall]
      cases Fir.evalArgs ρ as with
      | none => rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok, hCall g ws hC.1]
        cases Fir.evalCall P n g ws with
        | ok v => exact eval_prune_code hCall ihPrev k _ J hC.2 hJ
        | timeout | trap | stuck | resource _ => rfl
    | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
      simp only [callsIn] at hC
      rw [eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h),
        eval_bindRhs _ _ _ _ _ _ _ (by intro _ _ h; cases h), hRhs]
      cases Fir.evalRhs P ρ _ with
      | ok v => exact eval_prune_code hCall ihPrev k _ J hC hJ
      | timeout | trap | stuck | resource _ => rfl
  | .jp j ps rec b k, ρ, J, hC, hJ => by
    simp only [callsIn, Bool.and_eq_true] at hC
    rw [eval_jp, eval_jp]
    refine eval_prune_code hCall ihPrev k ρ _ hC.2 (.cons hC.1 (fun _ ρ' => ?_) hJ)
    have hAfterS : PruneJStack P keep n (({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } : JEntry).after J) := by
      unfold JEntry.after; cases rec
      · exact hJ
      · exact .cons hC.1 (fun h => nomatch h) hJ
    exact eval_prune_code hCall ihPrev b ρ' _ hC.1 hAfterS
  | .jmp j as, ρ, J, _, hJ => by
    rw [eval_jmp, eval_jmp]
    cases hLk : Fir.lookupJ j J with
    | none => rfl
    | some pair =>
      rcases pair with ⟨e, rest⟩
      simp only [Result.ofOption, Result.bind_ok]
      cases Fir.evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Result.bind_ok, jumpTo]
        by_cases hLen : vs.length = e.params.length
        · simp only [hLen, ↓reduceIte]
          rcases lookupJ_pruneStack hJ hLk with ⟨hEB, hAfter, hU⟩
          cases hCh : e.charged with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hU hCh _
          | true =>
            simp only [↓reduceIte]
            cases n with
            | zero => rfl
            | succ m => exact ihPrev m (Nat.lt_succ_self m) _ _ e.body hEB hAfter
        · simp only [hLen, ↓reduceIte]
  | .case x alts d, ρ, J, hC, hJ => by
    simp only [callsIn, Bool.and_eq_true] at hC
    rw [eval_case, eval_case]
    cases ρ.get? x with
    | none => rfl
    | some val =>
      simp only [Result.ofOption, Result.bind_ok]
      cases hKey : val.asCtor P.known with
      | none => rfl
      | some pair => exact eval_prune_alts hCall ihPrev alts pair.1 d ρ J hC.1 hC.2 hJ
  | .ret a, _, _, _, _ => by rw [eval_ret, eval_ret]
  | .tcall g as, ρ, _, hC, _ => by
    simp only [callsIn] at hC
    rw [eval_tcall, eval_tcall]
    cases Fir.evalArgs ρ as with
    | none => rfl
    | some ws => exact hCall g ws hC
  | .trap, _, _, _, _ => by rw [eval_trap, eval_trap]
termination_by c => sizeOf c

private theorem eval_prune_alts {P : Program} {keep : Src.NatSet} {n : Nat}
    (hCall : ∀ f args, keep.contains f = true →
      Fir.evalCall { P with funs := pruneMap keep 0 1 P.funs } n f args = Fir.evalCall P n f args)
    (ihPrev : ∀ m < n, ∀ ρ J c, callsIn keep c = true → (∀ e ∈ J, callsIn keep e.body = true) →
      Fir.eval { P with funs := pruneMap keep 0 1 P.funs } m ρ J c = Fir.eval P m ρ J c) :
    ∀ (alts : List Alt) (key : Key.CtorKey) (d : Option Code) (ρ : Env) (J : List JEntry),
      callsInAlts keep alts = true → callsInOpt keep d = true → PruneJStack P keep n J →
      Fir.evalAlts { P with funs := pruneMap keep 0 1 P.funs } n ρ J key alts d = Fir.evalAlts P n ρ J key alts d
  | [], _, d, ρ, J, _, hD, hJ => by
    rw [evalAlts_nil, evalAlts_nil]
    cases d with
    | none => rfl
    | some dc => exact eval_prune_code hCall ihPrev dc ρ J hD hJ
  | .mk ck b :: r, key, d, ρ, J, hA, hD, hJ => by
    simp only [callsInAlts, Bool.and_eq_true] at hA
    rw [evalAlts_cons, evalAlts_cons]
    by_cases hEq : ck = key
    · simp only [hEq, ↓reduceIte]; exact eval_prune_code hCall ihPrev b ρ J hA.1 hJ
    · simp only [hEq, ↓reduceIte]; exact eval_prune_alts hCall ihPrev r key d ρ J hA.2 hD hJ
termination_by alts _ d => sizeOf alts + sizeOf d
end

private theorem eval_prune_eq {P : Program} {keep : Src.NatSet} (hCl : isClosed P keep = true) :
    let P' : Program := { P with funs := pruneMap keep 0 1 P.funs }
    ∀ (n : Nat),
      (∀ f args, keep.contains f = true → Fir.evalCall P' n f args = Fir.evalCall P n f args) ∧
      (∀ ρ J c, callsIn keep c = true → (∀ e ∈ J, callsIn keep e.body = true) →
        Fir.eval P' n ρ J c = Fir.eval P n ρ J c) := by
  intro P' n
  have hFunEq : ∀ f, keep.contains f = true → P'.fun? f = P.fun? f := fun f hf =>
    pruneMap_get? keep P.funs 0 1 f (by simpa using hf)
  have hBodyCl : ∀ f fd, P.fun? f = some fd → keep.contains f = true → callsIn keep fd.body = true :=
    fun f fd hfd hf => by
      simp only [isClosed, Bool.and_eq_true] at hCl
      exact isClosedMap_get? keep P.funs 0 1 f fd hCl.2 hfd (by simpa using hf)
  refine Nat.strongRecOn n fun n ih => ?_
  have hCall : ∀ f args, keep.contains f = true → Fir.evalCall P' n f args = Fir.evalCall P n f args := by
    intro f args hf
    rw [evalCall_eq, evalCall_eq, hFunEq f hf]
    cases hfd : P.fun? f with
    | none => rfl
    | some fd =>
      simp only [Result.ofOption, Result.bind_ok, callFun]
      by_cases hLen : args.length = fd.params.length
      · simp only [hLen, ↓reduceIte]
        cases n with
        | zero => rfl
        | succ m =>
          exact (ih m (Nat.lt_succ_self m)).2 _ [] fd.body (hBodyCl f fd hfd hf) (fun _ h => nomatch h)
      · simp only [hLen, ↓reduceIte]
  have hMkStack : ∀ J, (∀ e ∈ J, callsIn keep e.body = true) → PruneJStack P keep n J := by
    intro J; induction J with
    | nil => intro _; exact .nil
    | cons e rest ihR =>
      intro hJ
      have hB : callsIn keep e.body = true := hJ e (List.mem_cons_self ..)
      have hRS : PruneJStack P keep n rest := ihR (fun e' he' => hJ e' (List.mem_cons_of_mem _ he'))
      refine .cons hB (fun hUnc ρ' => ?_) hRS
      have hAfterS : PruneJStack P keep n (e.after rest) := by
        unfold JEntry.after; cases hRec : e.isRec with
        | false => exact hRS
        | true => exact .cons hB (fun h => nomatch h) hRS
      exact eval_prune_code hCall (fun m hm => (ih m hm).2) e.body ρ' (e.after rest) hB hAfterS
  exact ⟨hCall, fun ρ J c hC hJ => eval_prune_code hCall (fun m hm => (ih m hm).2) c ρ J hC (hMkStack J hJ)⟩

theorem firRun_pruneWith (keep : Src.NatSet) (P : Program) (i : Nat × List Nat) :
    firRun (pruneWith keep P) i = firRun P i := by
  unfold pruneWith; split
  · rename_i hCl
    funext k; obtain ⟨r, ns⟩ := i
    unfold firRun; dsimp only
    cases hExp : P.exports[r]? with
    | none => rfl
    | some f =>
      have hMem : f ∈ P.exports := List.mem_of_getElem? hExp
      have hKeep : keep.contains f = true :=
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hCl).1) f hMem
      have hFun : ({ P with funs := pruneMap keep 0 1 P.funs } : Program).fun? f = P.fun? f :=
        pruneMap_get? keep P.funs 0 1 f (by simpa using hKeep)
      simp only [hFun]
      cases hfd : P.fun? f with
      | none => rfl
      | some fd =>
        simp only [Sem.entryRun]
        by_cases he : ns.length = fd.params.length
        · simp only [he, ↓reduceIte, Fir.run_eq]
          exact (eval_prune_eq hCl k).1 f (litArgs ns) hKeep
        · by_cases hlt : ns.length < fd.params.length
          · simp only [he, hlt, ↓reduceIte]
          · simp only [he, hlt, ↓reduceIte, Fir.run_eq]
            rw [(eval_prune_eq hCl k).1 f (litArgs (ns.take fd.params.length)) hKeep]
  · rfl

theorem firRun_pruneUnreachable (P : Program) (i : Nat × List Nat) :
    firRun (pruneUnreachable P) i = firRun P i := firRun_pruneWith _ P i

theorem run_call_pruneWith (keep : Src.NatSet) (P : Program) {f : FunId}
    (hf : f ∈ P.exports) (args : List Val) (k : Nat) :
    Fir.run (pruneWith keep P) k f args = Fir.run P k f args := by
  unfold pruneWith; split
  · rename_i hCl
    have hKeep : keep.contains f = true :=
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hCl).1) f hf
    rw [Fir.run_eq, Fir.run_eq]
    exact (eval_prune_eq hCl k).1 f args hKeep
  · rfl

theorem inlineRoundWith_call_sim {P : Program} {hot : Src.NatSet} {fenv : InlineEnv}
    (hValid : ValidEnv P fenv) (fid : FunId) (args : List Val) :
    Sim Eq roundClock (fun k => Fir.run P k fid args)
      (fun k => Fir.run (inlineRoundWith hot fenv P) k fid args) where
  forward k hk := by
    rw [Fir.run_eq] at hk
    rcases (eval_forward_all (hot := hot) hValid k).1 fid args hk with ⟨k', hk'⟩
    refine ⟨k', ?_⟩
    dsimp only at hk'
    rw [Fir.run_eq, Fir.run_eq, hk']
    exact Result.Refines.refl (fun _ => rfl)
  timeout k' ht := by
    have hm : Agrees (Fir.evalCall P (roundClock k') fid args)
        (Fir.evalCall (inlineRoundWith hot fenv P) k' fid args) :=
      (eval_backward_all hValid k').1 fid args
    rw [Fir.run_eq] at ht
    cases hE : Fir.run (inlineRoundWith hot fenv P) k' fid args with
    | timeout => exact Or.inl rfl
    | resource f => exact Or.inr ⟨f, rfl⟩
    | ok v => rw [Fir.run_eq] at hE; have := hm (by simp [hE]); rw [ht, hE] at this; cases this
    | trap => rw [Fir.run_eq] at hE; have := hm (by simp [hE]); rw [ht, hE] at this; cases this
    | stuck => rw [Fir.run_eq] at hE; have := hm (by simp [hE]); rw [ht, hE] at this; cases this

/-! ## Top-level `Sim`, `Retained`, and `Refines` -/

theorem inlineRoundWith_sim {P : Program} {hot : Src.NatSet} {fenv : InlineEnv}
    (hValid : ValidEnv P fenv) (i : Nat × List Nat) :
    Sim Eq roundClock (firRun P i) (firRun (inlineRoundWith hot fenv P) i) := by
  let P' := inlineRoundWith hot fenv P
  have hCall : ∀ fid args, Sim Eq roundClock (fun k => Fir.run P k fid args) (fun k => Fir.run P' k fid args) := by
    intro fid args
    exact {
      forward := fun k hk => by
        rw [Fir.run_eq] at hk
        rcases (eval_forward_all hValid k).1 fid args hk with ⟨k', hk'⟩
        refine ⟨k', ?_⟩
        dsimp only at hk'
        rw [Fir.run_eq, Fir.run_eq, hk']
        exact Result.Refines.refl (fun _ => rfl)
      timeout := fun k' ht => by
        have hm : Agrees (Fir.evalCall P (roundClock k') fid args) (Fir.evalCall P' k' fid args) := (eval_backward_all hValid k').1 fid args
        rw [Fir.run_eq] at ht
        cases hE : Fir.run P' k' fid args with
        | timeout => exact Or.inl rfl
        | resource f => exact Or.inr ⟨f, rfl⟩
        | ok v => rw [Fir.run_eq] at hE; have := hm (by simp [hE]); rw [ht, hE] at this; cases this
        | trap => rw [Fir.run_eq] at hE; have := hm (by simp [hE]); rw [ht, hE] at this; cases this
        | stuck => rw [Fir.run_eq] at hE; have := hm (by simp [hE]); rw [ht, hE] at this; cases this
    }
  obtain ⟨r, ns⟩ := i
  show Sim Eq roundClock (firRun P (r, ns)) (firRun P' (r, ns))
  unfold firRun; rw [inlineRoundWith_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    cases hf : P.fun? f with
    | none =>
      have hf' := inlineRoundWith_fun?_none hot fenv P hf
      simp only [P', hf, hf']; exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      rcases inlineRoundWith_fun?_some hot fenv P hf with ⟨_, hf'⟩
      simp only [P', hf, hf', inlineFun_params]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]; exact hCall f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => by unfold roundClock at h; omega)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (hCall f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

def clockMap (k : Nat) : Nat := roundClock (roundClock k)

theorem pruneWith_export_fun? (keep : Src.NatSet) (P : Program) {f : FunId} (hf : f ∈ P.exports) :
    (pruneWith keep P).fun? f = P.fun? f := by
  unfold pruneWith
  split
  · rename_i hCl
    have hKeep : keep.contains f = true :=
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hCl).1) f hf
    exact pruneMap_get? keep P.funs 0 1 f (by simpa using hKeep)
  · rfl

theorem pruneUnreachable_export_fun? (P : Program) {f : FunId} (hf : f ∈ P.exports) :
    (pruneUnreachable P).fun? f = P.fun? f :=
  pruneWith_export_fun? _ P hf

theorem run_export_fun_params (A : CopyGate.Gate) (P : Program) {f : FunId} {fd : Fun}
    (hf : f ∈ P.exports) (hfd : P.fun? f = some fd) :
    ∃ fd', (run A P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  unfold run
  let P0 := pruneUnreachable P
  let P1 := inlineRound A P0
  let P1p := pruneUnreachable P1
  let P2 := inlineRound A P1p
  have hf0 : f ∈ P0.exports := by simpa [P0, pruneUnreachable_exports] using hf
  have hf1 : f ∈ P1.exports := by simpa [P1, inlineRound, inlineRoundWith_exports] using hf0
  have hf1p : f ∈ P1p.exports := by simpa [P1p, pruneUnreachable_exports] using hf1
  have hf2 : f ∈ P2.exports := by simpa [P2, inlineRound, inlineRoundWith_exports] using hf1p
  have h0 : P0.fun? f = some fd := (pruneUnreachable_export_fun? P hf).trans hfd
  obtain ⟨b1, h1⟩ := inlineRoundWith_fun?_some _ _ P0 h0
  have h1p : P1p.fun? f = some (inlineFun _ f fd b1).1 := (pruneUnreachable_export_fun? P1 hf1).trans h1
  obtain ⟨b2, h2⟩ := inlineRoundWith_fun?_some _ _ P1p h1p
  have h2p : (pruneUnreachable P2).fun? f = some (inlineFun _ f (inlineFun _ f fd b1).1 b2).1 :=
    (pruneUnreachable_export_fun? P2 hf2).trans h2
  exact ⟨_, h2p, by simp [inlineFun_params]⟩

theorem run_export_call_sim (A : CopyGate.Gate) (P : Program) {f : FunId} (hf : f ∈ P.exports) (args : List Val) :
    Sim Eq clockMap (fun k => Fir.run P k f args) (fun k => Fir.run (run A P) k f args) := by
  unfold run
  let P0 := pruneUnreachable P
  let P1 := inlineRound A P0
  let P1p := pruneUnreachable P1
  let P2 := inlineRound A P1p
  have hf0 : f ∈ P0.exports := by simpa [P0, pruneUnreachable_exports] using hf
  have hf1 : f ∈ P1.exports := by simpa [P1, inlineRound, inlineRoundWith_exports] using hf0
  have hf1p : f ∈ P1p.exports := by simpa [P1p, pruneUnreachable_exports] using hf1
  have hf2 : f ∈ P2.exports := by simpa [P2, inlineRound, inlineRoundWith_exports] using hf1p
  have s1 : Sim Eq roundClock (fun k => Fir.run P k f args) (fun k => Fir.run P1p k f args) := by
    have h0 : (fun k => Fir.run P0 k f args) = (fun k => Fir.run P k f args) :=
      funext fun k => run_call_pruneWith _ P hf args k
    have h1 : (fun k => Fir.run P1p k f args) = (fun k => Fir.run P1 k f args) :=
      funext fun k => run_call_pruneWith _ P1 hf1 args k
    rw [← h0, h1]
    exact inlineRoundWith_call_sim (buildInlineEnvWith_valid A P0 _ _ _) f args
  have s2 : Sim Eq roundClock (fun k => Fir.run P1p k f args)
      (fun k => Fir.run (pruneUnreachable P2) k f args) := by
    have h2 : (fun k => Fir.run (pruneUnreachable P2) k f args) = (fun k => Fir.run P2 k f args) :=
      funext fun k => run_call_pruneWith _ P2 hf2 args k
    rw [h2]
    exact inlineRoundWith_call_sim (buildInlineEnvWith_valid A P1p _ _ _) f args
  exact (Sim.comp (Fir.run_mono (pruneUnreachable P2) f args) s1 s2).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem inlineRound_sim (A : CopyGate.Gate) (P : Program) (i : Nat × List Nat) :
    Sim Eq roundClock (firRun P i) (firRun (inlineRound A P) i) :=
  inlineRoundWith_sim (buildInlineEnvWith_valid A P _ _ _) i

theorem run_sim (A : CopyGate.Gate) (P : Program) (i : Nat × List Nat) :
    Sim Eq clockMap (firRun P i) (firRun (run A P) i) := by
  unfold run
  let P0 := pruneUnreachable P
  let P1 := inlineRound A P0
  let P1p := pruneUnreachable P1
  let P2 := inlineRound A P1p
  have h0 : firRun P0 i = firRun P i := firRun_pruneUnreachable P i
  have h1 : firRun P1p i = firRun P1 i := firRun_pruneUnreachable P1 i
  have h2 : firRun (pruneUnreachable P2) i = firRun P2 i := firRun_pruneUnreachable P2 i
  have s1 : Sim Eq roundClock (firRun P i) (firRun P1p i) := by
    rw [← h0, h1]; exact inlineRound_sim A P0 i
  have s2 : Sim Eq roundClock (firRun P1p i) (firRun (pruneUnreachable P2) i) := by
    rw [h2]; exact inlineRound_sim A P1p i
  exact (Sim.comp (Lang.mono (pruneUnreachable P2) i) s1 s2).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained (A : CopyGate.Gate) (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run A P) i) :=
  (run_sim A P i).refines (Lang.mono P i) (Lang.mono (run A P) i)

theorem run_refines (A : CopyGate.Gate) (P : Program) : Sem.Refines P (run A P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap, (run_sim A P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.SmallInline
