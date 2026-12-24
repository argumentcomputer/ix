import IxCC.Own.Plain.ArrLitFuse
import IxCC.Own.Plain.Proof.Sink
import IxCC.Fir.Proof.Mono

/-! # Soundness proof for `IxCC.Own.Plain.ArrLitFuse`

Proves exact-clock semantic refinement `Sim Eq id (firRun P i) (firRun (ArrLitFuse.run P) i)`
plus `run_size`, `run_exports`, `run_ctors`, `run_known`, `run_retained`, and `run_refines`,
with zero `sorry` and zero custom axioms. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.ArrLitFuse

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)

/-! ## `NatMap` / `NatSet` / `filterMapVal` lemmas -/

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (x : Nat) (v : α) :
    (m.insert x v).get? x = some v :=
  Src.NatMap.get?_insert_self m x v

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {x y : Nat} {v : α}
    (hne : y ≠ x) : (m.insert x v).get? y = m.get? y :=
  Src.NatMap.get?_insert_ne m v hne

private theorem nm_get?_erase_self {α : Type} (m : Src.NatMap α) (x : Nat) :
    (m.erase x).get? x = none := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp

private theorem nm_get?_erase_ne {α : Type} {m : Src.NatMap α} {x y : Nat}
    (hne : y ≠ x) : (m.erase x).get? y = m.get? y := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp [hne]

private theorem nm_map_get? {α β : Type} (f : α → β) :
    ∀ (m : Src.NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?]
    split
    · rfl
    · split
      · exact nm_map_get? f z (k / 2)
      · exact nm_map_get? f o (k / 2)

private theorem filterMapVal_get? {α : Type} (p : α → Bool) :
    ∀ (m : Src.NatMap α) (k : Nat),
      (filterMapVal p m).get? k =
        match m.get? k with
        | some a => if p a then some a else none
        | none => none
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [filterMapVal, Src.NatMap.get?]
    split
    · cases v <;> rfl
    · split
      · exact filterMapVal_get? p z (k / 2)
      · exact filterMapVal_get? p o (k / 2)

private theorem contains_leaf (x : Var) :
    (Src.NatMap.leaf : Src.NatSet).contains x = false := rfl

private theorem contains_insert (s : Src.NatSet) (y x : Var) :
    (Src.NatSet.insert s y).contains x = ((y == x) || s.contains x) := by
  unfold Src.NatSet.insert Src.NatMap.contains
  by_cases h : x = y
  · subst h; rw [nm_get?_insert_self]; simp
  · rw [nm_get?_insert_ne h]; simp [Ne.symm h]

private theorem contains_erase (s : Src.NatSet) (y x : Var) :
    (s.erase y).contains x = ((y != x) && s.contains x) := by
  unfold Src.NatMap.contains
  by_cases h : x = y
  · subst h; rw [nm_get?_erase_self]; simp
  · rw [nm_get?_erase_ne h]; simp [Ne.symm h]

private theorem contains_unionSet : ∀ (s1 s2 : Src.NatSet) (x : Var),
    (unionSet s1 s2).contains x = (s1.contains x || s2.contains x)
  | .leaf, s2, x => by simp [unionSet, contains_leaf]
  | s1, .leaf, x => by cases s1 <;> simp [unionSet, contains_leaf]
  | .node v1 z1 o1, .node v2 z2 o2, x => by
    simp only [unionSet, Src.NatMap.contains, Src.NatMap.get?]
    split
    · cases v1 <;> cases v2 <;> rfl
    · split
      · exact contains_unionSet z1 z2 (x / 2)
      · exact contains_unionSet o1 o2 (x / 2)

private theorem contains_addArgSet (s : Src.NatSet) (a : Arg) (x : Var) :
    (addArgSet s a).contains x = (argUsesVar x a || s.contains x) := by
  cases a with
  | var y => simp [addArgSet, argUsesVar, contains_insert]
  | lit _ | erased => simp [addArgSet, argUsesVar]

private theorem contains_addArgsSet (s : Src.NatSet) : ∀ (as : List Arg) (x : Var),
    (addArgsSet s as).contains x = (argsUseVar x as || s.contains x)
  | [], _ => by simp [addArgsSet, argsUseVar]
  | a :: rest, x => by
    simp only [addArgsSet, argsUseVar, contains_addArgSet, contains_addArgsSet s rest x, Bool.or_assoc]

private theorem contains_addRhsSet (s : Src.NatSet) (r : Rhs) (x : Var) :
    (addRhsSet s r).contains x = (rhsUsesVar x r || s.contains x) := by
  cases r with
  | arg a => exact contains_addArgSet s a x
  | ctor _ as | call _ as | prim _ as => exact contains_addArgsSet s as x
  | proj y _ _ => simp [addRhsSet, rhsUsesVar, contains_insert]

private theorem contains_eraseAllSet : ∀ (s : Src.NatSet) (ps : List Var) (x : Var),
    (eraseAllSet s ps).contains x = (!ps.contains x && s.contains x)
  | s, [], x => by simp [eraseAllSet]
  | s, p :: ps, x => by
    rw [eraseAllSet, contains_eraseAllSet (s.erase p) ps x, contains_erase]
    by_cases hp : x = p
    · subst hp; simp
    · have h1 : (p != x) = true := bne_iff_ne.mpr (Ne.symm hp)
      simp [hp, h1]

/-! ## Metadata preservation -/

theorem run_size (P : Program) : (run P).size = P.size := by
  unfold run; cases Fir.listCtors P.ctors P.known <;> rfl

theorem run_exports (P : Program) : (run P).exports = P.exports := by
  unfold run; cases Fir.listCtors P.ctors P.known <;> rfl

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := by
  unfold run; cases Fir.listCtors P.ctors P.known <;> rfl

theorem run_known (P : Program) : (run P).known = P.known := by
  unfold run; cases Fir.listCtors P.ctors P.known <;> rfl

theorem run_fun?_of_some {P : Program} {nilC consC : CtorInfo}
    (hlc : Fir.listCtors P.ctors P.known = some (nilC, consC)) (f : FunId) :
    (run P).fun? f = (P.fun? f).map (fuseFun nilC consC) := by
  unfold run Program.fun?
  rw [hlc]
  exact nm_map_get? (fuseFun nilC consC) P.funs f

theorem evalRhs_run (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (run P) ρ r = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ | call _ _ => rfl
  | proj _ _ _ => simp [evalRhs, run_known]
  | prim _ _ => simp [evalRhs, primResult, boolVal, Program.ctorInfo?, run_ctors, run_known]

/-! ## Basic bound and `usesVar` helpers -/

private theorem argUsesVar_lt {a : Arg} {base y : Nat}
    (hm : maxArgVar a ≤ base) (hu : argUsesVar y a = true) : y < base := by
  cases a with
  | var z =>
    simp only [argUsesVar, beq_iff_eq] at hu
    subst hu
    exact Nat.lt_of_succ_le hm
  | lit _ | erased => simp [argUsesVar] at hu

private theorem argsUseVar_lt {base y : Nat} : ∀ {as : List Arg},
    maxArgsVar as ≤ base → argsUseVar y as = true → y < base
  | [], _, hu => by simp [argsUseVar] at hu
  | a :: rest, hm, hu => by
    simp only [maxArgsVar, Nat.max_le] at hm
    simp only [argsUseVar, Bool.or_eq_true] at hu
    rcases hu with ha | hr
    · exact argUsesVar_lt hm.1 ha
    · exact argsUseVar_lt hm.2 hr

private theorem rhsUsesVar_lt {r : Rhs} {base y : Nat}
    (hm : maxRhsVar r ≤ base) (hu : rhsUsesVar y r = true) : y < base := by
  cases r with
  | arg a => exact argUsesVar_lt hm hu
  | ctor _ as | call _ as | prim _ as => exact argsUseVar_lt hm hu
  | proj z _ _ =>
    simp only [rhsUsesVar, beq_iff_eq] at hu
    subst hu
    exact Nat.lt_of_succ_le hm

private theorem arg_eval_insert_unused {ρ : Env} {x : Var} {w : Val} {a : Arg}
    (hu : argUsesVar x a = false) : a.eval (ρ.insert x w) = a.eval ρ := by
  cases a with
  | var z =>
    simp only [argUsesVar, beq_eq_false_iff_ne] at hu
    exact nm_get?_insert_ne hu
  | lit _ | erased => rfl

private theorem evalArgs_insert_unused {ρ : Env} {x : Var} {w : Val} :
    ∀ {as : List Arg}, argsUseVar x as = false → evalArgs (ρ.insert x w) as = evalArgs ρ as
  | [], _ => rfl
  | a :: rest, hu => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at hu
    simp only [evalArgs, arg_eval_insert_unused hu.1, evalArgs_insert_unused hu.2]

private theorem evalArgs_length {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val}, evalArgs ρ as = some vs → vs.length = as.length
  | [], vs, h => by simp [evalArgs] at h; cases h; rfl
  | a :: rest, vs, h => by
    simp only [evalArgs] at h
    cases ha : a.eval ρ with
    | none => simp [ha] at h
    | some v =>
      cases hrest : evalArgs ρ rest with
      | none => simp [ha, hrest] at h
      | some vr =>
        simp only [ha, hrest, Option.some.injEq] at h
        cases h
        simp [evalArgs_length hrest]

private theorem Val.asList_ofList (nilC consC : CtorInfo) :
    ∀ vs : List Val, Val.asList nilC consC (Val.ofList nilC consC vs) = some vs
  | [] => by simp [Val.ofList, Val.asList]
  | v :: vs => by simp [Val.ofList, Val.asList, Val.asList_ofList nilC consC vs]

/-! ## `emitArrSets` / `emitArrLit` static and semantic lemmas -/

private theorem emitArrSets_next_le (x prev idx : Nat) :
    ∀ (es : List Arg) (next : Nat) (k : Code), next ≤ (emitArrSets x prev idx es next k).2
  | [], next, _ => Nat.le_refl next
  | [_], next, _ => Nat.le_refl next
  | _ :: e' :: rest, next, k =>
    Nat.le_trans (Nat.le_succ next) (emitArrSets_next_le x next (idx + 1) (e' :: rest) (next + 1) k)

private theorem emitArrLit_next_le (x : Var) (es : List Arg) (next : Nat) (k : Code) :
    next ≤ (emitArrLit x es next k).2 := by
  cases es with
  | nil => exact Nat.le_refl next
  | cons e0 rest =>
    cases rest with
    | nil => exact Nat.le_refl next
    | cons e1 rest' =>
      exact Nat.le_trans (Nat.le_succ next) (emitArrSets_next_le x next 1 (e1 :: rest') (next + 1) k)

private theorem usesVar_emitArrSets (x : Var) :
    ∀ (es : List Arg) (prev idx next : Nat) (k : Code) (y : Var),
      es ≠ [] →
      maxArgsVar es ≤ next →
      (∀ z, usesVar z k = true → z < next) →
      prev < next →
      usesVar y (emitArrSets x prev idx es next k).1 =
        (prev == y || argsUseVar y es || (x != y && usesVar y k))
  | [], _, _, _, _, _, hne, _, _, _ => absurd rfl hne
  | [e], prev, idx, next, k, y, _, _, _, _ => by
    simp only [emitArrSets, usesVar, rhsUsesVar, argsUseVar, argUsesVar, Bool.or_false, Bool.false_or]
  | e :: e' :: rest, prev, idx, next, k, y, _, hm, hk, hprev => by
    simp only [emitArrSets]
    simp only [maxArgsVar, Nat.max_le] at hm
    have ih := usesVar_emitArrSets x (e' :: rest) next (idx + 1) (next + 1) k y
      (List.cons_ne_nil _ _)
      (by simp only [maxArgsVar, Nat.max_le]; exact ⟨Nat.le_trans hm.2.1 (Nat.le_succ _), Nat.le_trans hm.2.2 (Nat.le_succ _)⟩)
      (fun z hz => Nat.lt_of_lt_of_le (hk z hz) (Nat.le_succ _))
      (Nat.lt_succ_self next)
    simp only [usesVar, rhsUsesVar, ih]
    have hargsEq : argsUseVar y [.var prev, .lit (.nat idx), e] = (prev == y || argUsesVar y e) := by
      simp [argsUseVar, argUsesVar]
    rw [hargsEq]
    by_cases hy : y = next
    · subst y
      have hnePrev : (prev == next) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hprev)
      have hneE : argUsesVar next e = false := by
        cases h : argUsesVar next e
        · rfl
        · exact absurd (argUsesVar_lt hm.1 h) (Nat.lt_irrefl next)
      have hneRest : argsUseVar next (e' :: rest) = false := by
        cases h : argsUseVar next (e' :: rest)
        · rfl
        · exact absurd (argsUseVar_lt (by simp only [maxArgsVar, Nat.max_le]; exact hm.2) h) (Nat.lt_irrefl next)
      have hneK : usesVar next k = false := by
        cases h : usesVar next k
        · rfl
        · exact absurd (hk next h) (Nat.lt_irrefl next)
      rw [hnePrev, hneE, hneRest, hneK]
      rw [argsUseVar]
      simp [hneE, hneRest]
    · have hne : (next != y) = true := bne_iff_ne.mpr (Ne.symm hy)
      have hbeq : (next == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hy)
      simp only [argsUseVar, hne, Bool.true_and, hbeq, Bool.false_or, Bool.or_assoc]

private theorem usesVar_emitArrLit (x : Var) (es : List Arg) (next : Nat) (k : Code) (y : Var)
    (hm : maxArgsVar es ≤ next) (hk : ∀ z, usesVar z k = true → z < next) :
    usesVar y (emitArrLit x es next k).1 = (argsUseVar y es || (x != y && usesVar y k)) := by
  cases es with
  | nil =>
    simp [emitArrLit, usesVar, rhsUsesVar, argsUseVar, argUsesVar]
  | cons e0 rest =>
    cases rest with
    | nil =>
      simp [emitArrLit, usesVar, rhsUsesVar, argsUseVar, argUsesVar]
    | cons e1 rest' =>
      simp only [emitArrLit]
      simp only [maxArgsVar, Nat.max_le] at hm
      have ih := usesVar_emitArrSets x (e1 :: rest') next 1 (next + 1) k y
        (List.cons_ne_nil _ _)
        (by simp only [maxArgsVar, Nat.max_le]; exact ⟨Nat.le_trans hm.2.1 (Nat.le_succ _), Nat.le_trans hm.2.2 (Nat.le_succ _)⟩)
        (fun z hz => Nat.lt_of_lt_of_le (hk z hz) (Nat.le_succ _))
        (Nat.lt_succ_self next)
      simp only [usesVar, rhsUsesVar, ih]
      have hargsEq : argsUseVar y [.lit (.nat (2 + rest'.length)), e0] = argUsesVar y e0 := by
        simp [argsUseVar, argUsesVar]
      rw [hargsEq]
      by_cases hy : y = next
      · subst y
        have hneE0 : argUsesVar next e0 = false := by
          cases h : argUsesVar next e0
          · rfl
          · exact absurd (argUsesVar_lt hm.1 h) (Nat.lt_irrefl next)
        have hneRest : argsUseVar next (e1 :: rest') = false := by
          cases h : argsUseVar next (e1 :: rest')
          · rfl
          · exact absurd (argsUseVar_lt (by simp only [maxArgsVar, Nat.max_le]; exact hm.2) h) (Nat.lt_irrefl next)
        have hneK : usesVar next k = false := by
          cases h : usesVar next k
          · rfl
          · exact absurd (hk next h) (Nat.lt_irrefl next)
        rw [hneE0, hneRest, hneK]
        rw [argsUseVar]
        simp [hneE0, hneRest]
      · have hne : (next != y) = true := bne_iff_ne.mpr (Ne.symm hy)
        have hbeq : (next == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hy)
        simp only [argsUseVar, hne, Bool.true_and, hbeq, Bool.false_or, Bool.or_assoc]

private theorem list_take_set_succ {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α),
      i < xs.length → (xs.set i v).take (i + 1) = xs.take i ++ [v]
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp
  | x :: xs, i + 1, v, h => by
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
    simp [list_take_set_succ xs i v h]

private theorem list_set_last {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α),
      i + 1 = xs.length → xs.set i v = xs.take i ++ [v]
  | [], _, _, h => by simp at h
  | [_], 0, _, _ => rfl
  | _ :: _ :: _, 0, _, h => by simp at h
  | x :: xs, i + 1, v, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [list_set_last xs i v h]

private theorem eval_emitArrSets (P : Program) (k : Nat) (J : List JEntry) (x : Var) (base : Nat) :
    ∀ (es : List Arg) (vs arr : List Val) (prev idx next : Nat) (ρ : Env) (body : Code),
      es ≠ [] →
      evalArgs ρ es = some vs →
      ρ.get? prev = some (.ctor (arrInfo arr.length) arr) →
      idx + vs.length = arr.length →
      base ≤ next →
      maxArgsVar es ≤ base →
      ∃ ρ',
        eval P k ρ J (emitArrSets x prev idx es next body).1 = eval P k ρ' J body ∧
        (∀ y < base, ρ'.get? y = (ρ.insert x (.ctor (arrInfo arr.length) (arr.take idx ++ vs))).get? y)
  | [], _, _, _, _, _, _, _, hne, _, _, _, _, _ => absurd rfl hne
  | [e], vs, arr, prev, idx, next, ρ, body, _, hev, hprev, hlen, _, _ => by
    rw [evalArgs, evalArgs] at hev
    cases he : e.eval ρ with
    | none => simp [he] at hev
    | some v =>
      simp only [he, Option.some.injEq] at hev
      subst vs
      simp only [List.length_singleton] at hlen
      have hlt : idx < arr.length := by omega
      have htakeLen : (arr.take idx ++ [v]).length = arr.length := by simp; omega
      have hargs : evalArgs ρ [.var prev, .lit (.nat idx), e] =
          some [.ctor (arrInfo arr.length) arr, .lit (.nat idx), v] := by
        rw [evalArgs, Arg.eval, hprev, evalArgs, Arg.eval, evalArgs, he, evalArgs]
      have hrhs : evalRhs P ρ (.prim (.arr .set) [.var prev, .lit (.nat idx), e]) =
          .ok (.ctor (arrInfo arr.length) (arr.take idx ++ [v])) := by
        simp only [evalRhs, hargs, primResult_arr, Src.ArrOp.eval, modelOf,
          Val.asArr, Val.asNat, arrInfo, ↓reduceIte, hlt, list_set_last arr idx v hlen, htakeLen]
      refine ⟨ρ.insert x (.ctor (arrInfo arr.length) (arr.take idx ++ [v])), ?_, fun _ _ => rfl⟩
      simp only [emitArrSets]
      rw [eval.eq_def]; simp only [hrhs]
  | e :: e' :: rest, vs, arr, prev, idx, next, ρ, body, _, hev, hprev, hlen, hbn, hm => by
    rw [evalArgs] at hev
    cases he : e.eval ρ with
    | none => simp [he] at hev
    | some v =>
      cases hrest : evalArgs ρ (e' :: rest) with
      | none => simp [he, hrest] at hev
      | some vrest =>
        simp only [he, hrest, Option.some.injEq] at hev
        subst vs
        simp only [List.length_cons] at hlen
        have hlt : idx < arr.length := by omega
        let arr1 := arr.set idx v
        have harr1Len : arr1.length = arr.length := List.length_set
        have hargs : evalArgs ρ [.var prev, .lit (.nat idx), e] =
            some [.ctor (arrInfo arr.length) arr, .lit (.nat idx), v] := by
          rw [evalArgs, Arg.eval, hprev, evalArgs, Arg.eval, evalArgs, he, evalArgs]
        have hrhs : evalRhs P ρ (.prim (.arr .set) [.var prev, .lit (.nat idx), e]) =
            .ok (.ctor (arrInfo arr1.length) arr1) := by
          simp only [evalRhs, hargs, primResult_arr, Src.ArrOp.eval, modelOf,
            Val.asArr, Val.asNat, arrInfo, ↓reduceIte, hlt, arr1]
        let ρ1 := ρ.insert next (.ctor (arrInfo arr1.length) arr1)
        simp only [maxArgsVar, Nat.max_le] at hm
        have hmRest : maxArgsVar (e' :: rest) ≤ base := by
          simp only [maxArgsVar, Nat.max_le]; exact hm.2
        have hnu : argsUseVar next (e' :: rest) = false := by
          cases h : argsUseVar next (e' :: rest)
          · rfl
          · exfalso; have := argsUseVar_lt hmRest h; omega
        have hev1 : evalArgs ρ1 (e' :: rest) = some vrest := by
          rw [evalArgs_insert_unused hnu]; exact hrest
        obtain ⟨ρ', heval', hag'⟩ := eval_emitArrSets P k J x base (e' :: rest) vrest arr1
          next (idx + 1) (next + 1) ρ1 body (List.cons_ne_nil _ _) hev1
          (nm_get?_insert_self ρ next _) (by omega) (by omega) hmRest
        refine ⟨ρ', ?_, ?_⟩
        · simp only [emitArrSets]
          rw [eval.eq_def]; simp only [hrhs]
          exact heval'
        · intro y hy
          rw [hag' y hy]
          have htake : arr1.take (idx + 1) ++ vrest = arr.take idx ++ (v :: vrest) := by
            simp only [arr1, list_take_set_succ arr idx v hlt, List.append_assoc, List.singleton_append]
          rw [harr1Len, htake]
          by_cases hyx : y = x
          · subst hyx; simp [nm_get?_insert_self]
          · have hyn : y ≠ next := by omega
            simp [ρ1, nm_get?_insert_ne hyx, nm_get?_insert_ne hyn]

private theorem eval_emitArrLit (P : Program) (k : Nat) (J : List JEntry) (x : Var) (base : Nat)
    (es : List Arg) (vs : List Val) (next : Nat) (ρ : Env) (body : Code)
    (hev : evalArgs ρ es = some vs) (hbn : base ≤ next) (hm : maxArgsVar es ≤ base) :
    ∃ ρ',
      eval P k ρ J (emitArrLit x es next body).1 = eval P k ρ' J body ∧
      (∀ y < base, ρ'.get? y = (ρ.insert x (.ctor (arrInfo vs.length) vs)).get? y) := by
  cases es with
  | nil =>
    simp only [evalArgs, Option.some.injEq] at hev
    subst vs
    have hrhs : evalRhs P ρ (.prim (.arr .empty) [.lit (.nat 0)]) = .ok (.ctor (arrInfo 0) []) := by
      simp [evalRhs, evalArgs, Arg.eval, primResult_arr, Src.ArrOp.eval, modelOf, Val.asNat]
    refine ⟨ρ.insert x (.ctor (arrInfo 0) []), ?_, fun _ _ => rfl⟩
    simp only [emitArrLit]; rw [eval.eq_def]; simp only [hrhs]
  | cons e0 rest =>
    cases rest with
    | nil =>
      rw [evalArgs, evalArgs] at hev
      cases he0 : e0.eval ρ with
      | none => simp [he0] at hev
      | some v0 =>
        simp only [he0, Option.some.injEq] at hev
        subst vs
        have hargs : evalArgs ρ [.lit (.nat 1), e0] = some [.lit (.nat 1), v0] := by
          rw [evalArgs, Arg.eval, evalArgs, he0, evalArgs]
        have hrhs : evalRhs P ρ (.prim (.arr .replicate) [.lit (.nat 1), e0]) =
            .ok (.ctor (arrInfo 1) [v0]) := by
          simp [evalRhs, hargs, primResult_arr, Src.ArrOp.eval, modelOf, Val.asNat]
        refine ⟨ρ.insert x (.ctor (arrInfo 1) [v0]), ?_, fun _ _ => rfl⟩
        simp only [emitArrLit]; rw [eval.eq_def]; simp only [hrhs]
    | cons e1 rest' =>
      rw [evalArgs] at hev
      cases he0 : e0.eval ρ with
      | none => simp [he0] at hev
      | some v0 =>
        cases hrest : evalArgs ρ (e1 :: rest') with
        | none => simp [he0, hrest] at hev
        | some vrest =>
          simp only [he0, hrest, Option.some.injEq] at hev
          subst vs
          have hlenRest : vrest.length = (e1 :: rest').length := evalArgs_length hrest
          let n := 2 + rest'.length
          let arr0 := List.replicate n v0
          have harr0Len : arr0.length = n := List.length_replicate
          have hargs : evalArgs ρ [.lit (.nat n), e0] = some [.lit (.nat n), v0] := by
            rw [evalArgs, Arg.eval, evalArgs, he0, evalArgs]
          have hrhs : evalRhs P ρ (.prim (.arr .replicate) [.lit (.nat n), e0]) =
              .ok (.ctor (arrInfo arr0.length) arr0) := by
            simp only [evalRhs, hargs, primResult_arr, Src.ArrOp.eval, modelOf,
              Val.asNat, arr0]
          let ρ1 := ρ.insert next (.ctor (arrInfo arr0.length) arr0)
          simp only [maxArgsVar, Nat.max_le] at hm
          have hmRest : maxArgsVar (e1 :: rest') ≤ base := by
            simp only [maxArgsVar, Nat.max_le]; exact hm.2
          have hnu : argsUseVar next (e1 :: rest') = false := by
            cases h : argsUseVar next (e1 :: rest')
            · rfl
            · exfalso; have := argsUseVar_lt hmRest h; omega
          have hev1 : evalArgs ρ1 (e1 :: rest') = some vrest := by
            rw [evalArgs_insert_unused hnu]; exact hrest
          obtain ⟨ρ', heval', hag'⟩ := eval_emitArrSets P k J x base (e1 :: rest') vrest arr0
            next 1 (next + 1) ρ1 body (List.cons_ne_nil _ _) hev1
            (nm_get?_insert_self ρ next _) (by simp [harr0Len, n, hlenRest]; omega)
            (by omega) hmRest
          refine ⟨ρ', ?_, ?_⟩
          · simp only [emitArrLit]; rw [eval.eq_def]; dsimp only
            dsimp only [n] at hrhs
            rw [hrhs]
            exact heval'
          · intro y hy
            rw [hag' y hy]
            have htake : arr0.take 1 ++ vrest = v0 :: vrest := by
              have hn : n = (1 + rest'.length) + 1 := by omega
              simp [arr0, hn, List.replicate_succ]
            have hlenEq : arr0.length = (v0 :: vrest).length := by
              simp [harr0Len, n, hlenRest]; omega
            rw [hlenEq, htake]
            by_cases hyx : y = x
            · subst hyx; simp [nm_get?_insert_self]
            · have hyn : y ≠ next := by omega
              simp [ρ1, nm_get?_insert_ne hyx, nm_get?_insert_ne hyn]

/-! ## Static invariants of `fuseCodeFV` (`next` monotonicity, exact FV, `< base` bound) -/

private def ListBound (base : Nat) (st : ListState) : Prop :=
  ∀ y elems, st.lists.get? y = some elems → maxArgsVar elems ≤ base

private theorem ListBound.leaf (base : Nat) : ListBound base {} := by
  intro y elems h; simp [Src.NatMap.get?] at h

private theorem ListBound.invalidate {base : Nat} {st : ListState}
    (hb : ListBound base st) (x : Var) : ListBound base (st.invalidate x) := by
  intro y elems h
  simp only [ListState.invalidate] at h
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_erase_self] at h; cases h
  · rw [nm_get?_erase_ne hyx] at h
    split at h
    · rw [filterMapVal_get?] at h
      cases hg : st.lists.get? y with
      | none => simp [hg] at h
      | some e =>
        simp only [hg] at h
        split at h
        · cases h; exact hb y elems hg
        · cases h
    · exact hb y elems h

private theorem ListBound.invalidateList {base : Nat} :
    ∀ {st : ListState} (ps : List Var), ListBound base st → ListBound base (st.invalidateList ps)
  | _, [], hb => hb
  | _st, p :: ps, hb => ListBound.invalidateList ps (hb.invalidate p)

private theorem ListBound.record {base : Nat} {st : ListState}
    (hb : ListBound base st) (x : Var) {elems : List Arg} (he : maxArgsVar elems ≤ base) :
    ListBound base (st.record x elems) := by
  intro y es h
  unfold ListState.record at h
  split at h
  · dsimp only at h
    by_cases hyx : y = x
    · subst hyx; rw [nm_get?_insert_self] at h; cases h; exact he
    · rw [nm_get?_insert_ne hyx] at h; exact hb.invalidate x y es h
  · exact hb.invalidate x y es h

private def CodeProps (nilC consC : CtorInfo) (base : Nat) (c : Code) : Prop :=
  ∀ (st : ListState) (next : Nat),
    maxCodeVar c ≤ base → base ≤ next → ListBound base st →
    let res := fuseCodeFV nilC consC st next c
    next ≤ res.2.1 ∧
    (∀ y, res.2.2.contains y = usesVar y res.1) ∧
    (∀ y, res.2.2.contains y = true → y < base)

private def AltsProps (nilC consC : CtorInfo) (base : Nat) (alts : List Alt) : Prop :=
  ∀ (st : ListState) (next : Nat),
    maxAltsVar alts ≤ base → base ≤ next → ListBound base st →
    let res := fuseAltsFV nilC consC st next alts
    next ≤ res.2.1 ∧
    (∀ y, res.2.2.contains y = altsUseVar y res.1) ∧
    (∀ y, res.2.2.contains y = true → y < base)

private def OptProps (nilC consC : CtorInfo) (base : Nat) (d : Option Code) : Prop :=
  ∀ (st : ListState) (next : Nat),
    maxOptVar d ≤ base → base ≤ next → ListBound base st →
    let res := fuseOptFV nilC consC st next d
    next ≤ res.2.1 ∧
    (∀ y, res.2.2.contains y = optUsesVar y res.1) ∧
    (∀ y, res.2.2.contains y = true → y < base)

mutual
private theorem fuseCodeFV_props (nilC consC : CtorInfo) (base : Nat) :
    ∀ (c : Code), CodeProps nilC consC base c
  | .bind x r k => by
    intro st next hm hbn hlb
    simp only [maxCodeVar, Nat.max_le] at hm
    obtain ⟨⟨hx, hr⟩, hk⟩ := hm
    have hgeneric : ∀ (st' : ListState), ListBound base st' →
        let res := fuseCodeFV nilC consC st' next k
        next ≤ res.2.1 ∧
        (∀ y, (addRhsSet (res.2.2.erase x) r).contains y = usesVar y (.bind x r res.1)) ∧
        (∀ y, (addRhsSet (res.2.2.erase x) r).contains y = true → y < base) := by
      intro st' hlb'
      obtain ⟨hle, hfv, hlt⟩ := fuseCodeFV_props nilC consC base k st' next hk hbn hlb'
      refine ⟨hle, fun y => ?_, fun y hy => ?_⟩
      · simp only [usesVar, contains_addRhsSet, contains_erase, hfv y]
      · simp only [contains_addRhsSet, contains_erase, Bool.or_eq_true, Bool.and_eq_true] at hy
        rcases hy with hry | ⟨_, hky⟩
        · exact rhsUsesVar_lt hr hry
        · exact hlt y hky
    match r with
    | .ctor c as =>
      simp only [fuseCodeFV]
      split
      · next hnil =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hnil
        obtain ⟨_, rfl⟩ := hnil
        obtain ⟨hle, hfv, hlt⟩ := fuseCodeFV_props nilC consC base k (st.record x []) next hk hbn
          (hlb.record x (Nat.zero_le _))
        split
        · exact ⟨hle, hfv, hlt⟩
        · refine ⟨hle, fun y => ?_, fun y hy => ?_⟩
          · simp [usesVar, rhsUsesVar, argsUseVar, contains_erase, hfv y]
          · simp only [contains_erase, Bool.and_eq_true] at hy; exact hlt y hy.2
      · split
        · match as with
          | [hd, .var tlVar] =>
            dsimp only
            let st' := match st.lists.get? tlVar with
              | some elems => st.record x (hd :: elems)
              | none => st.invalidate x
            have hlb' : ListBound base st' := by
              dsimp only [st']
              cases hg : st.lists.get? tlVar with
              | none => exact hlb.invalidate x
              | some elems =>
                simp only [maxRhsVar, maxArgsVar, Nat.max_le] at hr
                exact hlb.record x (by simp only [maxArgsVar, Nat.max_le]; exact ⟨hr.1, hlb tlVar elems hg⟩)
            obtain ⟨hle, hfv, hlt⟩ := fuseCodeFV_props nilC consC base k st' next hk hbn hlb'
            change let res := if !(fuseCodeFV nilC consC st' next k).2.2.contains x then
                fuseCodeFV nilC consC st' next k
              else (.bind x (.ctor c [hd, .var tlVar]) (fuseCodeFV nilC consC st' next k).1,
                (fuseCodeFV nilC consC st' next k).2.1,
                addArgsSet ((fuseCodeFV nilC consC st' next k).2.2.erase x) [hd, .var tlVar])
              next ≤ res.2.1 ∧ (∀ y, res.2.2.contains y = usesVar y res.1) ∧ (∀ y, res.2.2.contains y = true → y < base)
            split
            · exact ⟨hle, hfv, hlt⟩
            · refine ⟨hle, fun y => ?_, fun y hy => ?_⟩
              · simp [usesVar, rhsUsesVar, contains_addArgsSet, contains_erase, hfv y]
              · simp only [contains_addArgsSet, contains_erase, Bool.or_eq_true, Bool.and_eq_true] at hy
                rcases hy with ha | ⟨_, hk'⟩
                · exact argsUseVar_lt hr ha
                · exact hlt y hk'
          | [] | [_] | [_, .lit _] | [_, .erased] =>
            exact hgeneric (st.invalidate x) (hlb.invalidate x)
          | _ :: _ :: _ :: _ =>
            simp only
            exact hgeneric (st.invalidate x) (hlb.invalidate x)
        · exact hgeneric (st.invalidate x) (hlb.invalidate x)
    | .arg (.var y0) =>
      simp only [fuseCodeFV]
      let st' := match st.lists.get? y0 with
        | some elems => st.record x elems
        | none => st.invalidate x
      have hlb' : ListBound base st' := by
        dsimp only [st']
        cases hg : st.lists.get? y0 with
        | none => exact hlb.invalidate x
        | some elems => exact hlb.record x (hlb y0 elems hg)
      obtain ⟨hle, hfv, hlt⟩ := fuseCodeFV_props nilC consC base k st' next hk hbn hlb'
      change let res := if st.lists.contains y0 && !(fuseCodeFV nilC consC st' next k).2.2.contains x then
          fuseCodeFV nilC consC st' next k
        else (.bind x (.arg (.var y0)) (fuseCodeFV nilC consC st' next k).1,
          (fuseCodeFV nilC consC st' next k).2.1,
          Src.NatSet.insert ((fuseCodeFV nilC consC st' next k).2.2.erase x) y0)
        next ≤ res.2.1 ∧ (∀ y, res.2.2.contains y = usesVar y res.1) ∧ (∀ y, res.2.2.contains y = true → y < base)
      split
      · exact ⟨hle, hfv, hlt⟩
      · refine ⟨hle, fun y => ?_, fun y hy => ?_⟩
        · simp [usesVar, rhsUsesVar, argUsesVar, contains_insert, contains_erase, hfv y]
        · simp only [contains_insert, contains_erase, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hy
          rcases hy with rfl | ⟨_, hk'⟩
          · simp only [maxRhsVar, maxArgVar] at hr; omega
          · exact hlt y hk'
    | .prim (.arr .ofList) [.var xs] =>
      simp only [fuseCodeFV]
      obtain ⟨hle, hfv, hlt⟩ := fuseCodeFV_props nilC consC base k (st.invalidate x) next hk hbn
        (hlb.invalidate x)
      cases hg : st.lists.get? xs with
      | none =>
        refine ⟨hle, fun y => ?_, fun y hy => ?_⟩
        · simp [usesVar, rhsUsesVar, argsUseVar, argUsesVar, contains_insert, contains_erase, hfv y]
        · simp only [contains_insert, contains_erase, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hy
          rcases hy with rfl | ⟨_, hk'⟩
          · simp only [maxRhsVar, maxArgsVar, maxArgVar, Nat.max_le] at hr; omega
          · exact hlt y hk'
      | some elems =>
        dsimp only
        split
        · have hmElems : maxArgsVar elems ≤ base := hlb xs elems hg
          have hle2 := emitArrLit_next_le x elems (fuseCodeFV nilC consC (st.invalidate x) next k).2.1
            (fuseCodeFV nilC consC (st.invalidate x) next k).1
          refine ⟨Nat.le_trans hle hle2, fun y => ?_, fun y hy => ?_⟩
          · have hfvK : ∀ z, usesVar z (fuseCodeFV nilC consC (st.invalidate x) next k).1 = true →
                z < (fuseCodeFV nilC consC (st.invalidate x) next k).2.1 := fun z hz => by
              rw [← hfv z] at hz
              exact Nat.lt_of_lt_of_le (hlt z hz) (Nat.le_trans hbn hle)
            rw [usesVar_emitArrLit x elems _ _ y (Nat.le_trans hmElems (Nat.le_trans hbn hle)) hfvK]
            simp only [contains_addArgsSet, contains_erase, hfv y]
          · simp only [contains_addArgsSet, contains_erase, Bool.or_eq_true, Bool.and_eq_true] at hy
            rcases hy with ha | ⟨_, hk'⟩
            · exact argsUseVar_lt hmElems ha
            · exact hlt y hk'
        · refine ⟨hle, fun y => ?_, fun y hy => ?_⟩
          · simp [usesVar, rhsUsesVar, argsUseVar, argUsesVar, contains_insert, contains_erase, hfv y]
          · simp only [contains_insert, contains_erase, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hy
            rcases hy with rfl | ⟨_, hk'⟩
            · simp only [maxRhsVar, maxArgsVar, maxArgVar, Nat.max_le] at hr; omega
            · exact hlt y hk'
    | .arg (.lit _) | .arg .erased | .proj _ _ _ | .call _ _
    | .prim (.arr .ofList) [] | .prim (.arr .ofList) [.lit _] | .prim (.arr .ofList) [.erased]
    | .prim (.arr .ofList) (_ :: _ :: _)
    | .prim (.arr .empty) _ | .prim (.arr .replicate) _ | .prim (.arr .size) _
    | .prim (.arr .get) _ | .prim (.arr .set) _ | .prim (.arr .push) _ | .prim (.arr .pop) _
    | .prim (.arr .append) _ | .prim (.arr .extract) _ | .prim (.arr .copySlice) _
    | .prim (.arr .toList) _ | .prim (.arr .toLimbs) _ | .prim (.arr .ofLimbs) _
    | .prim .natAdd _ | .prim .natSub _ | .prim .natMul _ | .prim .natDiv _ | .prim .natMod _
    | .prim .natPow _ | .prim .natGcd _ | .prim .natLand _ | .prim .natLor _ | .prim .natXor _
    | .prim .natShl _ | .prim .natShr _ | .prim .natPred _ | .prim .natBeq _ | .prim .natBle _
    | .prim .natBlt _ | .prim (.word _ _) _ =>
      simp only [fuseCodeFV]
      exact hgeneric (st.invalidate x) (hlb.invalidate x)
  | .jp j ps rec b k => by
    intro st next hm hbn hlb
    simp only [maxCodeVar, Nat.max_le] at hm
    obtain ⟨⟨_, hb⟩, hk⟩ := hm
    simp only [fuseCodeFV]
    obtain ⟨hle1, hfv1, hlt1⟩ := fuseCodeFV_props nilC consC base b (st.invalidateList ps) next hb hbn
      (hlb.invalidateList ps)
    obtain ⟨hle2, hfv2, hlt2⟩ := fuseCodeFV_props nilC consC base k st
      (fuseCodeFV nilC consC (st.invalidateList ps) next b).2.1 hk (Nat.le_trans hbn hle1) hlb
    refine ⟨Nat.le_trans hle1 hle2, fun y => ?_, fun y hy => ?_⟩
    · simp only [usesVar, contains_unionSet, contains_eraseAllSet, hfv1 y, hfv2 y]
    · simp only [contains_unionSet, contains_eraseAllSet, Bool.or_eq_true, Bool.and_eq_true] at hy
      rcases hy with ⟨_, hby⟩ | hky
      · exact hlt1 y hby
      · exact hlt2 y hky
  | .jmp j as => by
    intro st next hm _ _
    simp only [fuseCodeFV]
    refine ⟨Nat.le_refl _, fun y => by simp [usesVar, contains_addArgsSet, contains_leaf], fun y hy => ?_⟩
    simp only [contains_addArgsSet, contains_leaf, Bool.or_false] at hy
    exact argsUseVar_lt hm hy
  | .case s alts d => by
    intro st next hm hbn hlb
    simp only [maxCodeVar, Nat.max_le] at hm
    obtain ⟨⟨hs, ha⟩, hd⟩ := hm
    simp only [fuseCodeFV]
    obtain ⟨hle1, hfv1, hlt1⟩ := fuseAltsFV_props nilC consC base alts st next ha hbn hlb
    obtain ⟨hle2, hfv2, hlt2⟩ := fuseOptFV_props nilC consC base d st
      (fuseAltsFV nilC consC st next alts).2.1 hd (Nat.le_trans hbn hle1) hlb
    refine ⟨Nat.le_trans hle1 hle2, fun y => ?_, fun y hy => ?_⟩
    · simp only [usesVar, contains_insert, contains_unionSet, hfv1 y, hfv2 y, Bool.or_assoc]
    · simp only [contains_insert, contains_unionSet, Bool.or_eq_true, beq_iff_eq] at hy
      rcases hy with rfl | hay | hdy
      · omega
      · exact hlt1 y hay
      · exact hlt2 y hdy
  | .ret a => by
    intro st next hm _ _
    simp only [fuseCodeFV]
    refine ⟨Nat.le_refl _, fun y => by simp [usesVar, contains_addArgSet, contains_leaf], fun y hy => ?_⟩
    simp only [contains_addArgSet, contains_leaf, Bool.or_false] at hy
    exact argUsesVar_lt hm hy
  | .tcall g as => by
    intro st next hm _ _
    simp only [fuseCodeFV]
    refine ⟨Nat.le_refl _, fun y => by simp [usesVar, contains_addArgsSet, contains_leaf], fun y hy => ?_⟩
    simp only [contains_addArgsSet, contains_leaf, Bool.or_false] at hy
    exact argsUseVar_lt hm hy
  | .trap => by
    intro st next _ _ _
    simp only [fuseCodeFV]
    exact ⟨Nat.le_refl _, fun _ => rfl, fun _ h => by simp [contains_leaf] at h⟩

private theorem fuseAltsFV_props (nilC consC : CtorInfo) (base : Nat) :
    ∀ (alts : List Alt), AltsProps nilC consC base alts
  | [] => by
    intro st next _ _ _
    simp only [fuseAltsFV]
    exact ⟨Nat.le_refl _, fun _ => rfl, fun _ h => by simp [contains_leaf] at h⟩
  | .mk key b :: rest => by
    intro st next hm hbn hlb
    simp only [maxAltsVar, Nat.max_le] at hm
    simp only [fuseAltsFV]
    obtain ⟨hle1, hfv1, hlt1⟩ := fuseCodeFV_props nilC consC base b st next hm.1 hbn hlb
    obtain ⟨hle2, hfv2, hlt2⟩ := fuseAltsFV_props nilC consC base rest st
      (fuseCodeFV nilC consC st next b).2.1 hm.2 (Nat.le_trans hbn hle1) hlb
    refine ⟨Nat.le_trans hle1 hle2, fun y => ?_, fun y hy => ?_⟩
    · simp only [altsUseVar, contains_unionSet, hfv1 y, hfv2 y]
    · simp only [contains_unionSet, Bool.or_eq_true] at hy
      rcases hy with hby | hry
      · exact hlt1 y hby
      · exact hlt2 y hry

private theorem fuseOptFV_props (nilC consC : CtorInfo) (base : Nat) :
    ∀ (d : Option Code), OptProps nilC consC base d
  | none => by
    intro st next _ _ _
    simp only [fuseOptFV]
    exact ⟨Nat.le_refl _, fun _ => rfl, fun _ h => by simp [contains_leaf] at h⟩
  | some c => by
    intro st next hm hbn hlb
    simp only [maxOptVar] at hm
    simp only [fuseOptFV]
    exact fuseCodeFV_props nilC consC base c st next hm hbn hlb
end

/-! ## Evaluation invariance under agreement on free variables (`eval_agree_used`) -/

private theorem arg_eval_agree_used {ρ₁ ρ₂ : Env} {a : Arg}
    (h : ∀ y, argUsesVar y a = true → ρ₁.get? y = ρ₂.get? y) :
    a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | var z => exact h z (by simp [argUsesVar])
  | lit _ | erased => rfl

private theorem evalArgs_agree_used {ρ₁ ρ₂ : Env} :
    ∀ {as : List Arg}, (∀ y, argsUseVar y as = true → ρ₁.get? y = ρ₂.get? y) →
      evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: rest, h => by
    have ha : a.eval ρ₁ = a.eval ρ₂ :=
      arg_eval_agree_used fun y hy => h y (by simp [argsUseVar, hy])
    have hr : evalArgs ρ₁ rest = evalArgs ρ₂ rest :=
      evalArgs_agree_used fun y hy => h y (by simp [argsUseVar, hy])
    simp only [evalArgs, ha, hr]

private theorem evalRhs_agree_used {P : Program} {ρ₁ ρ₂ : Env} {r : Rhs}
    (h : ∀ y, rhsUsesVar y r = true → ρ₁.get? y = ρ₂.get? y) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp [evalRhs, arg_eval_agree_used h]
  | ctor _ as | prim _ as => simp [evalRhs, evalArgs_agree_used h]
  | proj z _ _ => simp [evalRhs, h z (by simp [rhsUsesVar])]
  | call _ _ => rfl

private theorem bindAll_agree_used {ρ₁ ρ₂ : Env} :
    ∀ {ps : List Var} {vs : List Val} {y : Var},
      ps.length = vs.length →
      (ps.contains y = false → ρ₁.get? y = ρ₂.get? y) →
      (bindAll ρ₁ ps vs).get? y = (bindAll ρ₂ ps vs).get? y
  | [], [], _, _, h => h rfl
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, y, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [bindAll]
    apply bindAll_agree_used hlen
    intro hnot
    by_cases hyp : y = p
    · subst hyp; simp [nm_get?_insert_self]
    · simp only [nm_get?_insert_ne hyp]
      apply h
      rw [List.contains_cons, beq_eq_false_iff_ne.mpr hyp, hnot]
      rfl

private def JEntryEqUsed (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.params = e₁.params ∧
    e₂.body = e₁.body ∧ e₂.isRec = e₁.isRec ∧
    ∀ y, e₁.params.contains y = false → usesVar y e₁.body = true → e₁.env.get? y = e₂.env.get? y

private theorem JEntryEqUsed.refl (e : JEntry) : JEntryEqUsed e e :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem JEntryEqUsed.after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryEqUsed e₁ e₂) (hr : Forall2 JEntryEqUsed r₁ r₂) :
    Forall2 JEntryEqUsed (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, hch, hps, hbody, hrec, hfree⟩ := he
  unfold JEntry.after
  rw [hrec]
  cases e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, hps, hbody, rfl, hfree⟩ hr

private theorem lookupJ_eq_used {j : JoinId} {J₁ J₂ : List JEntry}
    (hJ : Forall2 JEntryEqUsed J₁ J₂) :
    (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
    (∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
      JEntryEqUsed e₁ e₂ ∧ Forall2 JEntryEqUsed r₁ r₂) := by
  induction hJ with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons he hrest ih =>
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨_, _, _, _, rfl, rfl, he, hrest⟩
    · exact ih

private theorem eval_agree_used_step (P : Program) (k : Nat)
    (ihk : ∀ (m : Nat) (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      Forall2 JEntryEqUsed J₁ J₂ →
      (∀ y, usesVar y c = true → ρ₁.get? y = ρ₂.get? y) →
      ∀ k', k' < k → eval P k' ρ₁ J₁ c = eval P k' ρ₂ J₂ c) :
    ∀ (m : Nat) (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      Forall2 JEntryEqUsed J₁ J₂ →
      (∀ y, usesVar y c = true → ρ₁.get? y = ρ₂.get? y) →
      eval P k ρ₁ J₁ c = eval P k ρ₂ J₂ c := by
  intro m
  induction m with
  | zero =>
    intro c _ _ _ _ hm _ _
    have := Code.size_pos c; omega
  | succ m ih =>
    intro c ρ₁ ρ₂ J₁ J₂ hm hJ hρ
    cases c with
    | bind x r body =>
      cases r with
      | call f as =>
        rw [eval, eval]
        have has : evalArgs ρ₁ as = evalArgs ρ₂ as :=
          evalArgs_agree_used fun y hy => hρ y (by simp [usesVar, rhsUsesVar, hy])
        rw [has]
        cases evalArgs ρ₂ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall P k f vs with
          | ok v =>
            dsimp only
            apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
              (by simp only [Code.size] at hm; omega) hJ
            intro y hy
            by_cases hyx : y = x
            · subst hyx; simp [nm_get?_insert_self]
            · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
              exact hρ y (by simp [usesVar, bne_iff_ne.mpr (Ne.symm hyx), hy])
          | timeout | resource _ | trap | stuck => rfl
      | arg a =>
        rw [eval.eq_def, eval.eq_def]; dsimp only
        have hr : evalRhs P ρ₁ (.arg a) = evalRhs P ρ₂ (.arg a) :=
          evalRhs_agree_used fun y hy => hρ y (by simp [usesVar, hy])
        rw [hr]
        cases evalRhs P ρ₂ (.arg a) with
        | ok v =>
          dsimp only
          apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp only [Code.size] at hm; omega) hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
            exact hρ y (by simp [usesVar, bne_iff_ne.mpr (Ne.symm hyx), hy])
        | timeout | resource _ | trap | stuck => rfl
      | ctor ci as =>
        rw [eval.eq_def, eval.eq_def]; dsimp only
        have hr : evalRhs P ρ₁ (.ctor ci as) = evalRhs P ρ₂ (.ctor ci as) :=
          evalRhs_agree_used fun y hy => hρ y (by simp [usesVar, hy])
        rw [hr]
        cases evalRhs P ρ₂ (.ctor ci as) with
        | ok v =>
          dsimp only
          apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp only [Code.size] at hm; omega) hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
            exact hρ y (by simp [usesVar, bne_iff_ne.mpr (Ne.symm hyx), hy])
        | timeout | resource _ | trap | stuck => rfl
      | proj px pc pi =>
        rw [eval.eq_def, eval.eq_def]; dsimp only
        have hr : evalRhs P ρ₁ (.proj px pc pi) = evalRhs P ρ₂ (.proj px pc pi) :=
          evalRhs_agree_used fun y hy => hρ y (by simp [usesVar, hy])
        rw [hr]
        cases evalRhs P ρ₂ (.proj px pc pi) with
        | ok v =>
          dsimp only
          apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp only [Code.size] at hm; omega) hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
            exact hρ y (by simp [usesVar, bne_iff_ne.mpr (Ne.symm hyx), hy])
        | timeout | resource _ | trap | stuck => rfl
      | prim op as =>
        rw [eval.eq_def, eval.eq_def]; dsimp only
        have hr : evalRhs P ρ₁ (.prim op as) = evalRhs P ρ₂ (.prim op as) :=
          evalRhs_agree_used fun y hy => hρ y (by simp [usesVar, hy])
        rw [hr]
        cases evalRhs P ρ₂ (.prim op as) with
        | ok v =>
          dsimp only
          apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp only [Code.size] at hm; omega) hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
            exact hρ y (by simp [usesVar, bne_iff_ne.mpr (Ne.symm hyx), hy])
        | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      rw [eval.eq_def, eval.eq_def]
      dsimp only
      exact ih body ρ₁ ρ₂
        ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁)
        ({ id := j, charged := false, env := ρ₂, params := ps, body := b, isRec := rec } :: J₂)
        (by simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hm ⊢; omega)
        (.cons ⟨rfl, rfl, rfl, rfl, rfl, fun y hnot hy => by
          dsimp only at hnot hy
          exact hρ y (by rw [usesVar, hnot, hy]; rfl)⟩ hJ)
        (fun y hy => hρ y (by simp [usesVar, hy]))
    | jmp j as =>
      rw [eval.eq_def, eval.eq_def]
      dsimp only
      have has : evalArgs ρ₁ as = evalArgs ρ₂ as :=
        evalArgs_agree_used fun y hy => hρ y (by simp [usesVar, hy])
      rw [has]
      rcases lookupJ_eq_used (j := j) hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
      · rw [h1, h2]
      · rw [h1, h2]
        cases evalArgs ρ₂ as with
        | none => rfl
        | some vs =>
          dsimp only
          have hAfter := JEntryEqUsed.after he hr
          obtain ⟨_, hch, hps, hbody, _, hfree⟩ := he
          rw [hps, hch]
          split
          · next hlen =>
            cases hc : e₁.charged with
            | true =>
              cases k with
              | zero => rfl
              | succ k' =>
                rw [hbody]
                exact ihk (e₁.body.size + jweight (e₁.after r₁)) e₁.body
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂) (Nat.le_refl _) hAfter
                  (fun y hy => bindAll_agree_used hlen.symm (fun hnot => hfree y hnot hy))
                  k' (Nat.lt_succ_self k')
            | false =>
              rw [hbody]
              have hw := lookupJ_weight j h1
              simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
              simp only [Code.size] at hm
              exact ih e₁.body (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                (e₁.after r₁) (e₂.after r₂)
                (by rw [JEntry.jweight_after]; omega) hAfter
                (fun y hy => bindAll_agree_used hlen.symm (fun hnot => hfree y hnot hy))
          · rfl
    | case s alts d =>
      rw [eval.eq_def, eval.eq_def]
      dsimp only
      have hs : ρ₁.get? s = ρ₂.get? s := hρ s (by simp [usesVar])
      rw [hs]
      cases ρ₂.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => rfl
        | some p =>
          dsimp only
          let rec goAlts : ∀ (as : List Alt),
              Code.altsSize as + Code.optSize d + jweight J₁ + 1 ≤ m →
              (∀ y, altsUseVar y as = true → ρ₁.get? y = ρ₂.get? y) →
              (∀ y, optUsesVar y d = true → ρ₁.get? y = ρ₂.get? y) →
              evalAlts P k ρ₁ J₁ p.1 as d = evalAlts P k ρ₂ J₂ p.1 as d
            | [], hm', _, hd => by
              rw [evalAlts.eq_def, evalAlts.eq_def]
              dsimp only
              cases d with
              | none => rfl
              | some c' => exact ih c' ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hm'; omega) hJ hd
            | .mk key b :: rest, hm', ha, hd => by
              rw [evalAlts.eq_def, evalAlts.eq_def]
              dsimp only
              split
              · exact ih b ρ₁ ρ₂ J₁ J₂
                  (by simp [Code.altsSize] at hm'; omega) hJ
                  (fun y hy => ha y (by simp [altsUseVar, hy]))
              · exact goAlts rest (by simp [Code.altsSize] at hm'; have := Code.size_pos b; omega)
                  (fun y hy => ha y (by simp [altsUseVar, hy])) hd
          exact goAlts alts (by simp [Code.size] at hm; omega)
            (fun y hy => hρ y (by simp [usesVar, hy]))
            (fun y hy => hρ y (by simp [usesVar, hy]))
    | ret a =>
      rw [eval.eq_def, eval.eq_def]; dsimp only; rw [arg_eval_agree_used hρ]
    | tcall f as =>
      rw [eval.eq_def, eval.eq_def]; dsimp only; rw [evalArgs_agree_used hρ]
    | trap => rw [eval.eq_def, eval.eq_def]

private theorem eval_agree_used_strong (P : Program) :
    ∀ (k : Nat) (k' : Nat), k' ≤ k →
      ∀ (m : Nat) (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
        c.size + jweight J₁ ≤ m →
        Forall2 JEntryEqUsed J₁ J₂ →
        (∀ y, usesVar y c = true → ρ₁.get? y = ρ₂.get? y) →
        eval P k' ρ₁ J₁ c = eval P k' ρ₂ J₂ c := by
  intro k
  induction k with
  | zero =>
    intro k' hk'
    have h0 : k' = 0 := by omega
    subst h0
    exact eval_agree_used_step P 0 (fun _ _ _ _ _ _ _ _ _ _ hlt => by omega)
  | succ k ih =>
    intro k' hk'
    by_cases hlt : k' ≤ k
    · exact ih k' hlt
    · have heq : k' = k + 1 := by omega
      subst heq
      exact eval_agree_used_step P (k + 1)
        (fun m c ρ₁ ρ₂ J₁ J₂ hm hJ hρ j hj => ih j (by omega) m c ρ₁ ρ₂ J₁ J₂ hm hJ hρ)

private theorem forall2_JEntryEqUsed_refl : ∀ (J : List JEntry), Forall2 JEntryEqUsed J J
  | [] => .nil
  | e :: rest => .cons (JEntryEqUsed.refl e) (forall2_JEntryEqUsed_refl rest)

private theorem eval_agree_used (P : Program) (k : Nat) (ρ₁ ρ₂ : Env) (J : List JEntry) (c : Code)
    (h : ∀ y, usesVar y c = true → ρ₁.get? y = ρ₂.get? y) :
    eval P k ρ₁ J c = eval P k ρ₂ J c :=
  eval_agree_used_strong P k k (Nat.le_refl k) (c.size + jweight J) c ρ₁ ρ₂ J J (Nat.le_refl _)
    (forall2_JEntryEqUsed_refl J) h

private theorem eval_insert_unused (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (x : Var) (v : Val) (c : Code) (hu : usesVar x c = false) :
    eval P k (ρ.insert x v) J c = eval P k ρ J c :=
  eval_agree_used P k (ρ.insert x v) ρ J c fun y hy => by
    have hne : y ≠ x := fun h => by subst h; rw [hu] at hy; cases hy
    exact nm_get?_insert_ne hne

/-! ## Semantic + bound + refs invariant `ListStateOk` -/

private def ListStateOk (nilC consC : CtorInfo) (base : Nat) (ρ : Env) (st : ListState) : Prop :=
  ∀ y elems, st.lists.get? y = some elems →
    maxArgsVar elems ≤ base ∧
    (∀ z, argsUseVar z elems = true → st.refs.contains z = true) ∧
    (∃ vs, evalArgs ρ elems = some vs ∧ ρ.get? y = some (Val.ofList nilC consC vs))

private theorem ListStateOk.bound {nilC consC : CtorInfo} {base : Nat} {ρ : Env} {st : ListState}
    (h : ListStateOk nilC consC base ρ st) : ListBound base st :=
  fun y elems hg => (h y elems hg).1

private theorem ListStateOk.leaf (nilC consC : CtorInfo) (base : Nat) (ρ : Env) :
    ListStateOk nilC consC base ρ {} := by
  intro y elems hg; simp [Src.NatMap.get?] at hg

private theorem ListStateOk.invalidate {nilC consC : CtorInfo} {base : Nat} {ρ : Env} {st : ListState}
    (h : ListStateOk nilC consC base ρ st) (x : Var) (w : Val) :
    ListStateOk nilC consC base (ρ.insert x w) (st.invalidate x) := by
  intro y elems hg
  simp only [ListState.invalidate] at hg
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_erase_self] at hg; cases hg
  · rw [nm_get?_erase_ne hyx] at hg
    cases hrefs : st.refs.contains x with
    | true =>
      simp only [hrefs, ↓reduceIte, filterMapVal_get?] at hg
      cases hg0 : st.lists.get? y with
      | none => simp [hg0] at hg
      | some e =>
        simp only [hg0] at hg
        split at hg
        · next hnu =>
          simp only [Bool.not_eq_true'] at hnu
          cases hg
          obtain ⟨hm, hr, vs, hev, hget⟩ := h y elems hg0
          refine ⟨hm, hr, vs, ?_, ?_⟩
          · rw [evalArgs_insert_unused hnu]; exact hev
          · rw [nm_get?_insert_ne hyx]; exact hget
        · cases hg
    | false =>
      simp only [hrefs, Bool.false_eq_true, ↓reduceIte] at hg
      obtain ⟨hm, hr, vs, hev, hget⟩ := h y elems hg
      have hnu : argsUseVar x elems = false := by
        cases hx : argsUseVar x elems
        · rfl
        · exfalso; have := hr x hx; rw [hrefs] at this; cases this
      refine ⟨hm, hr, vs, ?_, ?_⟩
      · rw [evalArgs_insert_unused hnu]; exact hev
      · rw [nm_get?_insert_ne hyx]; exact hget

private theorem ListStateOk.invalidateList {nilC consC : CtorInfo} {base : Nat} :
    ∀ {ρ : Env} {st : ListState} {ps : List Var} {vs : List Val},
      ps.length = vs.length →
      ListStateOk nilC consC base ρ st →
      ListStateOk nilC consC base (bindAll ρ ps vs) (st.invalidateList ps)
  | _, _, [], [], _, h => h
  | _, _, _ :: _, [], hlen, _ => by simp at hlen
  | _, _, [], _ :: _, hlen, _ => by simp at hlen
  | ρ, st, p :: ps, v :: vs, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact ListStateOk.invalidateList (ps := ps) (vs := vs) hlen (h.invalidate p v)

private theorem ListStateOk.record {nilC consC : CtorInfo} {base : Nat} {ρ : Env} {st : ListState}
    (h : ListStateOk nilC consC base ρ st) (x : Var) {elems : List Arg} {vs : List Val}
    (hm : maxArgsVar elems ≤ base) (hev : evalArgs ρ elems = some vs) :
    ListStateOk nilC consC base (ρ.insert x (Val.ofList nilC consC vs)) (st.record x elems) := by
  have hinv := h.invalidate x (Val.ofList nilC consC vs)
  unfold ListState.record
  split
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    intro y es hg
    dsimp only at hg ⊢
    by_cases hyx : y = x
    · subst hyx
      rw [nm_get?_insert_self] at hg; cases hg
      refine ⟨hm, fun z hz => ?_, vs, ?_, nm_get?_insert_self ..⟩
      · simp [contains_addArgsSet, hz]
      · rw [evalArgs_insert_unused hcond.1]; exact hev
    · rw [nm_get?_insert_ne hyx] at hg
      obtain ⟨hm', hr', vs', hev', hget'⟩ := hinv y es hg
      exact ⟨hm', fun z hz => by simp [contains_addArgsSet, hr' z hz], vs', hev', hget'⟩
  · exact hinv

/-! ## Join-stack relation and main simulation theorem -/

private def JEntryRel (nilC consC : CtorInfo) (base : Nat) (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
    e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
    ∃ st next,
      maxCodeVar e₁.body ≤ base ∧
      base ≤ next ∧
      ListStateOk nilC consC base e₁.env st ∧
      e₂.body = (fuseCodeFV nilC consC (st.invalidateList e₁.params) next e₁.body).1

private theorem JEntryRel.after {nilC consC : CtorInfo} {base : Nat}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryRel nilC consC base e₁ e₂) (hr : Forall2 (JEntryRel nilC consC base) r₁ r₂) :
    Forall2 (JEntryRel nilC consC base) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, hch, henv, hps, hrec, st, next, hmax, hbn, hst, hbody⟩ := he
  unfold JEntry.after
  rw [hrec]
  cases e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, henv, hps, rfl, st, next, hmax, hbn, hst, hbody⟩ hr

private theorem lookupJ_rel {nilC consC : CtorInfo} {base : Nat} {j : JoinId}
    {J₁ J₂ : List JEntry} (hJ : Forall2 (JEntryRel nilC consC base) J₁ J₂) :
    (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
    (∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
      JEntryRel nilC consC base e₁ e₂ ∧ Forall2 (JEntryRel nilC consC base) r₁ r₂) := by
  induction hJ with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons he hrest ih =>
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨_, _, _, _, rfl, rfl, he, hrest⟩
    · exact ih

private theorem fuse_eval_step (P : Program) (nilC consC : CtorInfo)
    (hlc : Fir.listCtors P.ctors P.known = some (nilC, consC)) (k : Nat)
    (hCall : ∀ f vs, Result.Refines Eq (evalCall P k f vs) (evalCall (run P) k f vs))
    (ihPrev : ∀ k', k' < k →
      ∀ (m : Nat) (base : Nat) (c : Code) (st : ListState) (next : Nat)
          (ρ : Env) (J₁ J₂ : List JEntry),
        c.size + jweight J₁ ≤ m →
        maxCodeVar c ≤ base →
        base ≤ next →
        ListStateOk nilC consC base ρ st →
        Forall2 (JEntryRel nilC consC base) J₁ J₂ →
        Result.Refines Eq
          (eval P k' ρ J₁ c)
          (eval (run P) k' ρ J₂ (fuseCodeFV nilC consC st next c).1)) :
    ∀ (m : Nat) (base : Nat) (c : Code) (st : ListState) (next : Nat)
        (ρ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      maxCodeVar c ≤ base →
      base ≤ next →
      ListStateOk nilC consC base ρ st →
      Forall2 (JEntryRel nilC consC base) J₁ J₂ →
      Result.Refines Eq
        (eval P k ρ J₁ c)
        (eval (run P) k ρ J₂ (fuseCodeFV nilC consC st next c).1) := by
  have ⟨hnilAr, hconsAr, _, _, _, _⟩ := Fir.listCtors_spec hlc
  intro m
  induction m with
  | zero =>
    intro _ c _ _ _ _ _ hm _ _ _ _
    have := Code.size_pos c; omega
  | succ m ih =>
    intro base c st next ρ J₁ J₂ hm hmax hbn hst hJ
    cases c with
    | bind x r body =>
      simp only [Code.size] at hm
      simp only [maxCodeVar, Nat.max_le] at hmax
      obtain ⟨⟨hx, hr⟩, hk⟩ := hmax
      have hbodySz : body.size + jweight J₁ ≤ m := by omega
      have hkeep : ∀ (st' : ListState)
          (hnext : ∀ v, evalRhs P ρ r = .ok v → ListStateOk nilC consC base (ρ.insert x v) st'),
          (match r with | .call _ _ => False | _ => True) →
          Result.Refines Eq
            (eval P k ρ J₁ (.bind x r body))
            (eval (run P) k ρ J₂ (.bind x r (fuseCodeFV nilC consC st' next body).1)) := by
        intro st' hnext hnc
        cases r with
        | call _ _ => exact False.elim hnc
        | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
          rw [eval.eq_def, eval.eq_def]; dsimp only; rw [evalRhs_run]
          cases hrhs : evalRhs P ρ _ with
          | ok v =>
            dsimp only
            exact ih base body st' next (ρ.insert x v) J₁ J₂ hbodySz hk hbn (hnext v hrhs) hJ
          | timeout => exact .timeout
          | resource e => exact .resource e
          | trap => exact .trap
          | stuck => exact .stuck
      match r with
      | .call f as =>
        simp only [fuseCodeFV]
        rw [eval.eq_def, eval.eq_def]; dsimp only
        cases evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          dsimp only
          have hcf := hCall f vs
          generalize evalCall P k f vs = r1 at hcf ⊢
          generalize evalCall (run P) k f vs = r2 at hcf ⊢
          cases hcf with
          | ok heq =>
            subst heq; dsimp only
            exact ih base body (st.invalidate x) next (ρ.insert x _) J₁ J₂ hbodySz hk hbn
              (hst.invalidate x _) hJ
          | timeout => exact .timeout
          | resource => cases r1 <;> exact .resource _
          | trap => exact .trap
          | stuck => exact .stuck
      | .ctor c as =>
        simp only [fuseCodeFV]
        split
        · next hnil =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hnil
          obtain ⟨hceq, rfl⟩ := hnil
          subst c
          have hst' : ∀ v, evalRhs P ρ (.ctor nilC []) = .ok v →
              ListStateOk nilC consC base (ρ.insert x v) (st.record x []) := by
            intro v hv
            simp only [evalRhs, evalArgs, List.length_nil, hnilAr, ↓reduceIte, Result.ok.injEq] at hv
            subst hv
            exact hst.record x (Nat.zero_le _) (vs := []) rfl
          split
          · next hdead =>
            simp only [Bool.not_eq_true'] at hdead
            have hprops := fuseCodeFV_props nilC consC base body (st.record x []) next
              hk hbn (hst.bound.record x (Nat.zero_le _))
            have hnu : usesVar x (fuseCodeFV nilC consC (st.record x []) next body).1 = false := by
              rw [← hprops.2.1 x]; exact hdead
            have hrhs : evalRhs P ρ (.ctor nilC []) = .ok (Val.ofList nilC consC []) := by
              simp [evalRhs, evalArgs, hnilAr, Val.ofList]
            rw [eval.eq_def]; dsimp only; rw [hrhs]
            rw [← eval_insert_unused (run P) k ρ J₂ x (Val.ofList nilC consC []) _ hnu]
            exact ih base body (st.record x []) next (ρ.insert x (Val.ofList nilC consC []))
              J₁ J₂ hbodySz hk hbn (hst' _ hrhs) hJ
          · exact hkeep (st.record x []) hst' trivial
        · split
          · next hcons =>
            simp only [beq_iff_eq] at hcons
            subst c
            match as with
            | [hd, .var tlVar] =>
              dsimp only
              have hbodyCase : ∀ (st' : ListState),
                  (∀ v, evalRhs P ρ (.ctor consC [hd, .var tlVar]) = .ok v →
                    ListStateOk nilC consC base (ρ.insert x v) st') →
                  ListBound base st' →
                  Result.Refines Eq (eval P k ρ J₁ (.bind x (.ctor consC [hd, .var tlVar]) body))
                    (eval (run P) k ρ J₂
                      (if !(fuseCodeFV nilC consC st' next body).2.2.contains x then
                        (fuseCodeFV nilC consC st' next body).1
                      else .bind x (.ctor consC [hd, .var tlVar]) (fuseCodeFV nilC consC st' next body).1)) := by
                intro st' hst' hlb'
                split
                · next hdead =>
                  simp only [Bool.not_eq_true'] at hdead
                  have hprops := fuseCodeFV_props nilC consC base body st' next hk hbn hlb'
                  have hnu : usesVar x (fuseCodeFV nilC consC st' next body).1 = false := by
                    rw [← hprops.2.1 x]; exact hdead
                  rw [eval.eq_def]; dsimp only
                  cases hrhs : evalRhs P ρ (.ctor consC [hd, .var tlVar]) with
                  | ok v =>
                    dsimp only
                    rw [← eval_insert_unused (run P) k ρ J₂ x v _ hnu]
                    exact ih base body st' next (ρ.insert x v) J₁ J₂ hbodySz hk hbn (hst' v hrhs) hJ
                  | stuck => exact .stuck
                  | timeout | resource _ | trap =>
                    simp only [evalRhs] at hrhs
                    cases ha : evalArgs ρ [hd, .var tlVar] with
                    | none => simp [ha] at hrhs
                    | some ws => simp only [ha] at hrhs; split at hrhs <;> cases hrhs
                · exact hkeep st' hst' trivial
              cases hg : st.lists.get? tlVar with
              | none =>
                dsimp only; rw [apply_ite Prod.fst]; dsimp only
                exact hbodyCase (st.invalidate x) (fun v _ => hst.invalidate x v) (hst.bound.invalidate x)
              | some elems =>
                dsimp only; rw [apply_ite Prod.fst]; dsimp only
                simp only [maxRhsVar, maxArgsVar, Nat.max_le] at hr
                exact hbodyCase (st.record x (hd :: elems))
                  (fun v hv => by
                    obtain ⟨hmE, _, vsE, hevE, hgetE⟩ := hst tlVar elems hg
                    cases hhd : hd.eval ρ with
                    | none =>
                      have hargs : evalArgs ρ [hd, .var tlVar] = none := by rw [evalArgs, hhd]
                      simp [evalRhs, hargs] at hv
                    | some vhd =>
                      have hargs : evalArgs ρ [hd, .var tlVar] = some [vhd, Val.ofList nilC consC vsE] := by
                        rw [evalArgs, hhd, evalArgs, Arg.eval, hgetE, evalArgs]
                      simp only [evalRhs, hargs, List.length_cons, List.length_nil, hconsAr,
                        ↓reduceIte, Result.ok.injEq] at hv
                      subst hv
                      exact hst.record x (by simp only [maxArgsVar, Nat.max_le]; exact ⟨hr.1, hmE⟩)
                        (vs := vhd :: vsE) (by rw [evalArgs, hhd, hevE]))
                  (hst.bound.record x (by simp only [maxArgsVar, Nat.max_le]; exact ⟨hr.1, hst.bound tlVar elems hg⟩))
            | [] | [_] | [_, .lit _] | [_, .erased] =>
              exact hkeep (st.invalidate x) (fun v _ => hst.invalidate x v) trivial
            | _ :: _ :: _ :: _ =>
              simp only
              exact hkeep (st.invalidate x) (fun v _ => hst.invalidate x v) trivial
          · exact hkeep (st.invalidate x) (fun v _ => hst.invalidate x v) trivial
      | .arg (.var y0) =>
        simp only [fuseCodeFV]
        have hbodyCase : ∀ (st' : ListState),
            (∀ v, evalRhs P ρ (.arg (.var y0)) = .ok v →
              ListStateOk nilC consC base (ρ.insert x v) st') →
            ListBound base st' →
            Result.Refines Eq (eval P k ρ J₁ (.bind x (.arg (.var y0)) body))
              (eval (run P) k ρ J₂
                (if st.lists.contains y0 && !(fuseCodeFV nilC consC st' next body).2.2.contains x then
                  (fuseCodeFV nilC consC st' next body).1
                else .bind x (.arg (.var y0)) (fuseCodeFV nilC consC st' next body).1)) := by
          intro st' hst' hlb'
          split
          · next hcond =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            have hprops := fuseCodeFV_props nilC consC base body st' next hk hbn hlb'
            have hnu : usesVar x (fuseCodeFV nilC consC st' next body).1 = false := by
              rw [← hprops.2.1 x]; exact hcond.2
            rw [eval.eq_def]; dsimp only
            cases hrhs : evalRhs P ρ (.arg (.var y0)) with
            | ok v =>
              dsimp only
              rw [← eval_insert_unused (run P) k ρ J₂ x v _ hnu]
              exact ih base body st' next (ρ.insert x v) J₁ J₂ hbodySz hk hbn (hst' v hrhs) hJ
            | stuck => exact .stuck
            | timeout | resource _ | trap =>
              simp only [evalRhs, Arg.eval, Result.ofOption] at hrhs
              cases hg0 : ρ.get? y0 <;> simp [hg0] at hrhs
          · exact hkeep st' hst' trivial
        cases hg : st.lists.get? y0 with
        | none =>
          dsimp only; rw [apply_ite Prod.fst]; dsimp only
          exact hbodyCase (st.invalidate x) (fun v _ => hst.invalidate x v) (hst.bound.invalidate x)
        | some elems =>
          dsimp only; rw [apply_ite Prod.fst]; dsimp only
          exact hbodyCase (st.record x elems)
            (fun v hv => by
              obtain ⟨hmE, _, vsE, hevE, hgetE⟩ := hst y0 elems hg
              simp only [evalRhs, Arg.eval, hgetE, Result.ofOption, Result.ok.injEq] at hv
              subst hv
              exact hst.record x hmE hevE)
            (hst.bound.record x (hst.bound y0 elems hg))
      | .prim (.arr .ofList) [.var xs] =>
        simp only [fuseCodeFV]
        cases hg : st.lists.get? xs with
        | none => exact hkeep (st.invalidate x) (fun v _ => hst.invalidate x v) trivial
        | some elems =>
          dsimp only
          split
          · obtain ⟨hmE, _, vs, hev, hgetXs⟩ := hst xs elems hg
            have hprops := fuseCodeFV_props nilC consC base body (st.invalidate x) next
              hk hbn (hst.bound.invalidate x)
            let body' := (fuseCodeFV nilC consC (st.invalidate x) next body).1
            let next1 := (fuseCodeFV nilC consC (st.invalidate x) next body).2.1
            have hbn1 : base ≤ next1 := Nat.le_trans hbn hprops.1
            obtain ⟨ρ', heval', hag'⟩ := eval_emitArrLit (run P) k J₂ x base elems vs next1 ρ body'
              hev hbn1 hmE
            rw [heval']
            have hEqBody : eval (run P) k ρ' J₂ body' =
                eval (run P) k (ρ.insert x (.ctor (arrInfo vs.length) vs)) J₂ body' :=
              eval_agree_used (run P) k ρ' (ρ.insert x (.ctor (arrInfo vs.length) vs)) J₂ body'
                fun y hy => hag' y (hprops.2.2 y (by rw [hprops.2.1 y]; exact hy))
            rw [hEqBody]
            have hrhs : evalRhs P ρ (.prim (.arr .ofList) [.var xs]) =
                .ok (.ctor (arrInfo vs.length) vs) := by
              simp [evalRhs, evalArgs, Arg.eval, hgetXs, primResult_arr, Src.ArrOp.eval,
                modelOf, hlc, Val.asList_ofList]
            rw [eval.eq_def]; dsimp only; rw [hrhs]
            exact ih base body (st.invalidate x) next (ρ.insert x (.ctor (arrInfo vs.length) vs))
              J₁ J₂ hbodySz hk hbn (hst.invalidate x _) hJ
          · exact hkeep (st.invalidate x) (fun v _ => hst.invalidate x v) trivial
      | .arg (.lit _) | .arg .erased | .proj _ _ _
      | .prim (.arr .ofList) [] | .prim (.arr .ofList) [.lit _] | .prim (.arr .ofList) [.erased]
      | .prim (.arr .ofList) (_ :: _ :: _)
      | .prim (.arr .empty) _ | .prim (.arr .replicate) _ | .prim (.arr .size) _
      | .prim (.arr .get) _ | .prim (.arr .set) _ | .prim (.arr .push) _ | .prim (.arr .pop) _
      | .prim (.arr .append) _ | .prim (.arr .extract) _ | .prim (.arr .copySlice) _
      | .prim (.arr .toList) _ | .prim (.arr .toLimbs) _ | .prim (.arr .ofLimbs) _
      | .prim .natAdd _ | .prim .natSub _ | .prim .natMul _ | .prim .natDiv _ | .prim .natMod _
      | .prim .natPow _ | .prim .natGcd _ | .prim .natLand _ | .prim .natLor _ | .prim .natXor _
      | .prim .natShl _ | .prim .natShr _ | .prim .natPred _ | .prim .natBeq _ | .prim .natBle _
      | .prim .natBlt _ | .prim (.word _ _) _ =>
        simp only [fuseCodeFV]
        exact hkeep (st.invalidate x) (fun v _ => hst.invalidate x v) trivial
    | jp j ps rec b body =>
      simp only [Code.size] at hm
      simp only [maxCodeVar, Nat.max_le] at hmax
      obtain ⟨⟨_, hb⟩, hk⟩ := hmax
      simp only [fuseCodeFV, eval]
      have hpropsB := fuseCodeFV_props nilC consC base b (st.invalidateList ps) next
        hb hbn (hst.bound.invalidateList ps)
      have hJ' : Forall2 (JEntryRel nilC consC base)
          ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J₁)
          ({ id := j, charged := false, env := ρ, params := ps,
             body := (fuseCodeFV nilC consC (st.invalidateList ps) next b).1, isRec := rec } :: J₂) :=
        .cons ⟨rfl, rfl, rfl, rfl, rfl, st, next, hb, hbn, hst, rfl⟩ hJ
      exact ih base body st (fuseCodeFV nilC consC (st.invalidateList ps) next b).2.1 ρ _ _
        (by simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
        hk (Nat.le_trans hbn hpropsB.1) hst hJ'
    | jmp j as =>
      simp only [fuseCodeFV, eval]
      rcases lookupJ_rel (j := j) hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
      · rw [h1, h2]; exact .stuck
      · rw [h1, h2]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          dsimp only
          have hAfter := JEntryRel.after he hr
          obtain ⟨_, hch, henv, hps, _, stE, nextE, hmaxE, hbnE, hstE, hbodyE⟩ := he
          rw [hps, hch]
          split
          · next hlen =>
            cases hc : e₁.charged with
            | true =>
              cases k with
              | zero => exact .timeout
              | succ k' =>
                rw [henv, hbodyE]
                exact ihPrev k' (Nat.lt_succ_self k') (e₁.body.size + jweight (e₁.after r₁))
                  base e₁.body (stE.invalidateList e₁.params) nextE (bindAll e₁.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂) (Nat.le_refl _) hmaxE hbnE
                  (hstE.invalidateList hlen.symm) hAfter
            | false =>
              rw [henv, hbodyE]
              have hw := lookupJ_weight j h1
              simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
              simp only [Code.size] at hm
              exact ih base e₁.body (stE.invalidateList e₁.params) nextE
                (bindAll e₁.env e₁.params vs) (e₁.after r₁) (e₂.after r₂)
                (by rw [JEntry.jweight_after]; omega) hmaxE hbnE
                (hstE.invalidateList hlen.symm) hAfter
          · exact .stuck
    | case s alts d =>
      simp only [Code.size] at hm
      simp only [maxCodeVar, Nat.max_le] at hmax
      obtain ⟨⟨_, ha⟩, hd⟩ := hmax
      simp only [fuseCodeFV]
      rw [eval, eval, run_known]
      cases ρ.get? s with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact .stuck
        | some p =>
          dsimp only
          have hpropsA := fuseAltsFV_props nilC consC base alts st next ha hbn hst.bound
          let rec goAlts : ∀ (as : List Alt) (nx : Nat),
              Code.altsSize as + Code.optSize d + jweight J₁ + 1 ≤ m →
              maxAltsVar as ≤ base → base ≤ nx →
              (fuseAltsFV nilC consC st nx as).2.1 = (fuseAltsFV nilC consC st next alts).2.1 →
              Result.Refines Eq
                (evalAlts P k ρ J₁ p.1 as d)
                (evalAlts (run P) k ρ J₂ p.1 (fuseAltsFV nilC consC st nx as).1
                  (fuseOptFV nilC consC st (fuseAltsFV nilC consC st next alts).2.1 d).1)
            | [], nx, hm', _, _, _ => by
              simp only [fuseAltsFV]
              rw [evalAlts.eq_def, evalAlts.eq_def]; dsimp only
              cases d with
              | none => exact .stuck
              | some c' =>
                simp only [fuseOptFV]
                exact ih base c' st (fuseAltsFV nilC consC st next alts).2.1 ρ J₁ J₂
                  (by simp [Code.optSize] at hm'; omega) hd (Nat.le_trans hbn hpropsA.1) hst hJ
            | .mk key b :: rest, nx, hm', hma, hbn', hnxEq => by
              simp only [maxAltsVar, Nat.max_le] at hma
              simp only [fuseAltsFV] at hnxEq ⊢
              rw [evalAlts.eq_def, evalAlts.eq_def]; dsimp only
              split
              · exact ih base b st nx ρ J₁ J₂
                  (by simp [Code.altsSize] at hm'; omega) hma.1 hbn' hst hJ
              · have hpb := fuseCodeFV_props nilC consC base b st nx hma.1 hbn' hst.bound
                exact goAlts rest (fuseCodeFV nilC consC st nx b).2.1
                  (by simp [Code.altsSize] at hm'; have := Code.size_pos b; omega)
                  hma.2 (Nat.le_trans hbn' hpb.1) hnxEq
          exact goAlts alts next (by omega) ha hbn rfl
    | ret a =>
      simp only [fuseCodeFV]
      rw [eval.eq_def, eval.eq_def]; dsimp only
      exact Result.Refines.refl fun _ => rfl
    | tcall f as =>
      simp only [fuseCodeFV]
      rw [eval.eq_def, eval.eq_def]; dsimp only
      cases evalArgs ρ as with
      | none => exact .stuck
      | some vs => exact hCall f vs
    | trap =>
      simp only [fuseCodeFV]
      rw [eval.eq_def, eval.eq_def]; dsimp only
      exact .trap

private theorem fuse_eval_strong (P : Program) (nilC consC : CtorInfo)
    (hlc : Fir.listCtors P.ctors P.known = some (nilC, consC)) :
    ∀ (k : Nat) (k' : Nat), k' ≤ k →
      (∀ f vs, Result.Refines Eq (evalCall P k' f vs) (evalCall (run P) k' f vs)) ∧
      (∀ (m : Nat) (base : Nat) (c : Code) (st : ListState) (next : Nat)
          (ρ : Env) (J₁ J₂ : List JEntry),
        c.size + jweight J₁ ≤ m →
        maxCodeVar c ≤ base →
        base ≤ next →
        ListStateOk nilC consC base ρ st →
        Forall2 (JEntryRel nilC consC base) J₁ J₂ →
        Result.Refines Eq
          (eval P k' ρ J₁ c)
          (eval (run P) k' ρ J₂ (fuseCodeFV nilC consC st next c).1)) := by
  intro k
  induction k with
  | zero =>
    intro k' hk'
    have h0 : k' = 0 := by omega
    subst h0
    have hCall0 : ∀ f vs, Result.Refines Eq (evalCall P 0 f vs) (evalCall (run P) 0 f vs) := by
      intro f vs
      rw [evalCall, evalCall, run_fun?_of_some hlc f]
      cases P.fun? f with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, fuseFun]
        split
        · exact .timeout
        · exact .stuck
    exact ⟨hCall0, fuse_eval_step P nilC consC hlc 0 hCall0 (fun _ h => by omega)⟩
  | succ k ih =>
    intro k' hk'
    by_cases hle : k' ≤ k
    · exact ih k' hle
    · have heq : k' = k + 1 := by omega
      subst heq
      have hCallS : ∀ f vs, Result.Refines Eq (evalCall P (k + 1) f vs) (evalCall (run P) (k + 1) f vs) := by
        intro f vs
        rw [evalCall, evalCall, run_fun?_of_some hlc f]
        cases P.fun? f with
        | none => exact .stuck
        | some fd =>
          simp only [Option.map_some, fuseFun]
          split
          · exact (ih k (Nat.le_refl k)).2 (fd.body.size + 0) (funVarBound fd) fd.body {} (funVarBound fd)
              (bindAll .leaf (fd.params.map (·.1)) vs) [] []
              (Nat.le_refl _)
              (by unfold funVarBound; omega)
              (Nat.le_refl _)
              (ListStateOk.leaf nilC consC (funVarBound fd) _)
              .nil
          · exact .stuck
      exact ⟨hCallS, fuse_eval_step P nilC consC hlc (k + 1) hCallS
        (fun j hj => (ih j (by omega)).2)⟩

/-! ## Top-level `Sim`, `Refines`, and `retained` theorems -/

theorem run_call_refines (P : Program) (k : Nat) (f : FunId) (args : List Val) :
    Result.Refines Eq (evalCall P k f args) (evalCall (run P) k f args) := by
  cases hlc : Fir.listCtors P.ctors P.known with
  | none =>
    unfold run
    rw [hlc]
    exact Result.Refines.refl fun _ => rfl
  | some p =>
    exact (fuse_eval_strong P p.1 p.2 hlc k k (Nat.le_refl k)).1 f args

theorem run_call_sim (P : Program) (f : FunId) (args : List Val) :
    Sim Eq id (fun k => Fir.run P k f args) (fun k => Fir.run (run P) k f args) where
  forward k _ := ⟨k, run_call_refines P k f args⟩
  timeout k h := by
    have href := run_call_refines P k f args
    dsimp only [id] at h
    unfold Fir.run at h ⊢
    rw [h] at href
    generalize evalCall (run P) k f args = r at href ⊢
    cases href with
    | timeout => exact .inl rfl
    | resource => exact .inr ⟨_, rfl⟩

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  cases hlc : Fir.listCtors P.ctors P.known with
  | none =>
    unfold run
    rw [hlc]
    dsimp only
    exact Sim.refl (c := firRun P i) fun _ => rfl
  | some p =>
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
        rw [run_fun?_of_some hlc f, hfd, Option.map_some]
        dsimp only [fuseFun]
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

end IxCC.Own.Plain.ArrLitFuse
