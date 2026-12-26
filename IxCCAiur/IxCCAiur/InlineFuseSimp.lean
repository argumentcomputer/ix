import IxCCAiur.InlineFuseCore
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false

/-! # `simpExpr` Backward Soundness (`IxCCAiur.InlineFuseSimp`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn no_evalExit_of_plain evalFn_plain_inv
   evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv evalExpr_tuple2_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_let_tuple2_inv
   evalExpr_let_tuple2_wild_inv)
open IxCC.AiurBackend.TypedRep (u8Ty u32Ty u64Ty)
open IxCC.AiurBackend.TypedLower (u32OfFieldFn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 evalExpr_call3_inv evalExpr_array4_inv)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.Peephole (isU32Val isU32Val_lt isU32Val_unique isU32Val_val_unique)
open IxCC.AiurBackend.InlineFuse


open private qualifyExprF_letValue matchPattern_bind_ok evalExpr_let_bind_qual_inv
  lookup_append_of_not_mem_poly lookup_append_of_mem_poly
  find?_append_of_not_mem_poly find?_append_of_mem_poly
  map_qualifyPatF_eq armsNoPrefixGe_mem from IxCCAiur.InlineFuseCore

/-! ## Section 8: Stage 6 (`simpExpr`: Copy Prop, Ctor Folding, Dead-Let & Compact Round-Trip) Backward Soundness -/

section SimpExprProof

variable {extra : ExtraSigs}

/-! ### Part 8A: Structural Characterization Lemmas for `simpExpr`, `shadowMaps`, `pickCtorArm` -/

theorem mem_of_lookup_eq_some {α : Type} :
    ∀ {l : List (String × α)} {k : String} {v : α}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (k0, v0) :: tl, k, v, h => by
    simp only [List.lookup] at h
    by_cases hk : k = k0
    · subst hk; simp only [beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · simp only [beq_false_of_ne hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

theorem lookup_filter_key_eq {α : Type} (bs : List String) :
    ∀ (l : List (String × α)) (x : String),
      x ∉ bs → (l.filter fun q => !bs.contains q.1).lookup x = l.lookup x
  | [], _, _ => rfl
  | (k, v) :: tl, x, hnot => by
    simp only [List.filter_cons]
    by_cases hk : k ∈ bs
    · have hne : x ≠ k := fun heq => hnot (heq ▸ hk)
      have hc : (!bs.contains k) = false := by simp [hk]
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.lookup, beq_false_of_ne hne]
      exact lookup_filter_key_eq bs tl x hnot
    · have hc : (!bs.contains k) = true := by simp [hk]
      simp only [hc, ↓reduceIte, List.lookup]
      by_cases hxk : x = k
      · subst hxk; simp
      · simp only [beq_false_of_ne hxk]
        exact lookup_filter_key_eq bs tl x hnot

theorem lookup_filter_key_none {α : Type} (bs : List String) :
    ∀ (l : List (String × α)) (x : String),
      x ∈ bs → (l.filter fun q => !bs.contains q.1).lookup x = none
  | [], _, _ => rfl
  | (k, v) :: tl, x, hmem => by
    simp only [List.filter_cons]
    by_cases hk : k ∈ bs
    · have hc : (!bs.contains k) = false := by simp [hk]
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact lookup_filter_key_none bs tl x hmem
    · have hc : (!bs.contains k) = true := by simp [hk]
      have hne : x ≠ k := fun heq => hk (heq ▸ hmem)
      simp only [hc, ↓reduceIte, List.lookup, beq_false_of_ne hne]
      exact lookup_filter_key_none bs tl x hmem

theorem shadowMaps_aliases_eq (bs : List String) (aliases : AliasMap)
    (ctors : CtorMap) (compacts : AliasMap)
    (hno2 : ∀ q ∈ aliases, q.2 ∉ bs) :
    (shadowMaps bs aliases ctors compacts).1 = aliases.filter (fun q => !bs.contains q.1) := by
  simp only [shadowMaps]
  induction aliases with
  | nil => rfl
  | cons q tl ih =>
    have hq2 : (!bs.contains q.2) = true := by simp [hno2 q List.mem_cons_self]
    simp only [List.filter_cons, hq2, Bool.and_true]
    rw [ih (fun r hr => hno2 r (List.mem_cons_of_mem _ hr))]

theorem resolveAlias_shadowMaps (bs : List String) (aliases : AliasMap)
    (ctors : CtorMap) (compacts : AliasMap)
    (hno2 : ∀ q ∈ aliases, q.2 ∉ bs) (x : String) :
    resolveAlias (shadowMaps bs aliases ctors compacts).1 x =
      if x ∈ bs then x else resolveAlias aliases x := by
  rw [shadowMaps_aliases_eq bs aliases ctors compacts hno2]
  unfold resolveAlias
  by_cases hx : x ∈ bs
  · rw [lookup_filter_key_none bs aliases x hx]; simp [hx]
  · rw [lookup_filter_key_eq bs aliases x hx]; simp [hx]

theorem resolveAlias_cons_filter (v y : String) (aliases : AliasMap) (x : String) :
    resolveAlias ((v, y) :: aliases.filter (fun q => q.1 != v)) x =
      if x = v then y else resolveAlias aliases x := by
  unfold resolveAlias
  by_cases hx : x = v
  · subst hx; simp [List.lookup]
  · simp only [hx, ↓reduceIte, List.lookup, beq_false_of_ne hx]
    have hfilt : (aliases.filter fun q => q.1 != v) = aliases.filter (fun q => !([v].contains q.1)) := by
      congr 1; funext q; cases h : (q.1 == v) <;> simp_all [bne, beq_iff_eq]
    rw [hfilt, lookup_filter_key_eq [v] aliases x (by simp [hx])]

theorem resolveAlias_append_filter (binds : AliasMap) (aliases : AliasMap) (x : String) :
    resolveAlias (binds ++ aliases.filter (fun q => !(binds.map Prod.fst).contains q.1)) x =
      match binds.lookup x with
      | some y => y
      | none => resolveAlias aliases x := by
  unfold resolveAlias
  by_cases hx : x ∈ binds.map Prod.fst
  · rw [lookup_append_of_mem_poly hx]
    cases hl : binds.lookup x with
    | some y => rfl
    | none =>
      exfalso
      induction binds with
      | nil => cases hx
      | cons q tl ih =>
        rcases q with ⟨k, v⟩
        simp only [List.map_cons, List.mem_cons] at hx
        simp only [List.lookup] at hl
        by_cases hxk : x = k
        · subst hxk; simp at hl
        · simp only [beq_false_of_ne hxk] at hl
          exact ih (hx.resolve_left hxk) hl
  · rw [lookup_append_of_not_mem_poly hx, lookup_filter_key_eq (binds.map Prod.fst) aliases x hx]
    have hnone : binds.lookup x = none := by
      induction binds with
      | nil => rfl
      | cons q tl ih =>
        rcases q with ⟨k, v⟩
        simp only [List.map_cons, List.mem_cons, not_or] at hx
        simp only [List.lookup, beq_false_of_ne hx.1]
        exact ih hx.2
    rw [hnone]

theorem allVarNames_inv : ∀ {args : List Expr} {fvs : List String},
    allVarNames args = some fvs → args = fvs.map Aiur.Generic.Expr.var
  | [], _, h => by simp [allVarNames] at h; subst h; rfl
  | .var v :: rest, fvs, h => by
    simp only [allVarNames] at h
    cases hr : allVarNames rest with
    | none => rw [hr] at h; cases h
    | some fvs' =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact congrArg (Aiur.Generic.Expr.var v :: ·) (allVarNames_inv hr)
  | .literal _ :: _, _, h | .global _ _ :: _, _, h | .control _ _ :: _, _, h
  | .tuple _ :: _, _, h | .array _ :: _, _, h | .construct _ _ _ _ :: _, _, h
  | .constructAs _ _ _ _ :: _, _, h | .record _ _ :: _, _, h | .update _ _ :: _, _, h
  | .builtin _ _ :: _, _, h | .call _ _ _ :: _, _, h | .repeat _ _ :: _, _, h
  | .index _ _ :: _, _, h | .slice _ _ _ :: _, _, h | .member _ _ :: _, _, h
  | .project _ _ :: _, _, h | .store _ :: _, _, h | .load _ :: _, _, h
  | .hint _ _ _ :: _, _, h | .neg _ :: _, _, h | .binary _ _ _ :: _, _, h
  | .letValue _ _ _ :: _, _, h | .matchValue _ _ :: _, _, h => by simp [allVarNames] at h

theorem matchCompactU32_inv {e inner : Expr} (h : matchCompactU32 e = some inner) :
    e = .call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [inner]] := by
  unfold matchCompactU32 at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

theorem pickCtorArm_mem {enumTy nm : String} {fvs : List String} :
    ∀ {arms : List (Pat × Expr)} {binds : AliasMap} {armBody : Expr},
      pickCtorArm enumTy nm fvs arms = some (binds, armBody) →
      ∃ p, (p, armBody) ∈ arms ∧
        ((p = .wildcard ∧ binds = []) ∨
         (∃ pats, p = .construct (.named enumTy []) nm pats ∧
           pats.length = fvs.length ∧ matchCtorPats pats fvs = some binds))
  | [], _, _, h => by simp [pickCtorArm] at h
  | (.construct (.named ty' []) nm' pats, body) :: rest, binds, armBody, h => by
    simp only [pickCtorArm] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, hlen⟩ := hcond
      cases hm : matchCtorPats pats fvs with
      | none => simp [hm] at h
      | some bs =>
        rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, List.mem_cons_self, Or.inr ⟨pats, rfl, hlen, hm⟩⟩
    · obtain ⟨p0, hmem, hcase⟩ := pickCtorArm_mem h
      exact ⟨p0, List.mem_cons_of_mem _ hmem, hcase⟩
  | (.wildcard, body) :: _, binds, armBody, h => by
    simp only [pickCtorArm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.wildcard, List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
  | (.literal _, _) :: rest, _, _, h | (.tuple _, _) :: rest, _, _, h
  | (.array _, _) :: rest, _, _, h | (.repeat _ _, _) :: rest, _, _, h => by
    simp only [pickCtorArm] at h
    obtain ⟨p0, hmem, hcase⟩ := pickCtorArm_mem h
    exact ⟨p0, List.mem_cons_of_mem _ hmem, hcase⟩
  | (.construct (.named _ (_ :: _)) _ _, _) :: _, _, _, h
  | (.construct .field _ _, _) :: _, _, _, h
  | (.construct (.tuple _) _ _, _) :: _, _, _, h | (.construct (.array _ _) _ _, _) :: _, _, _, h
  | (.construct (.ptr _) _ _, _) :: _, _, _, h | (.construct (.param _) _ _, _) :: _, _, _, h
  | (.bind _, _) :: _, _, _, h | (.global _ _, _) :: _, _, _, h | (.load _, _) :: _, _, _, h
  | (.orElse _ _ _, _) :: _, _, _, h | (.record _ _, _) :: _, _, _, h
  | (.constructAs _ _ _ _, _) :: _, _, _, h => by simp [pickCtorArm] at h

theorem matchCtorPats_snd_mem :
    ∀ {pats : List Pat} {fvs : List String} {binds : AliasMap},
      matchCtorPats pats fvs = some binds →
      ∀ q ∈ binds, q.2 ∈ fvs
  | [], [], _, h => by simp [matchCtorPats] at h; subst h; intro _ hm; cases hm
  | .bind v :: ps, fv :: fvs, binds, h => by
    simp only [matchCtorPats] at h
    cases hr : matchCtorPats ps fvs with
    | none => rw [hr] at h; cases h
    | some bs =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (matchCtorPats_snd_mem hr q htl)
  | .wildcard :: ps, _ :: fvs, binds, h => by
    simp only [matchCtorPats] at h
    intro q hq
    exact List.mem_cons_of_mem _ (matchCtorPats_snd_mem h q hq)
  | .bind _ :: _, [], _, h | .wildcard :: _, [], _, h | [], _ :: _, _, h
  | .literal _ :: _, _, _, h | .global _ _ :: _, _, _, h | .load _ :: _, _, _, h
  | .orElse _ _ _ :: _, _, _, h | .tuple _ :: _, _, _, h | .array _ :: _, _, _, h
  | .repeat _ _ :: _, _, _, h | .record _ _ :: _, _, _, h | .construct _ _ _ :: _, _, _, h
  | .constructAs _ _ _ _ :: _, _, _, h => by simp [matchCtorPats] at h

theorem simpExprList_length (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap) (compacts : AliasMap) :
    ∀ xs : List Expr, (simpExprList fuel aliases ctors compacts xs).length = xs.length
  | [] => by rw [simpExprList]
  | _ :: xs => by rw [simpExprList]; exact congrArg Nat.succ (simpExprList_length fuel aliases ctors compacts xs)

theorem simpExpr_call_cases (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap)
    (compacts : AliasMap) (nm : String) (targs : Option (List Lower.Ty)) (xs : List Expr) :
    let xs' := simpExprList fuel aliases ctors compacts xs
    let res := simpExpr fuel aliases ctors compacts (.call nm targs xs)
    (res = .call nm targs xs') ∨
    ((nm = "u32_of_field" ∨ nm = "UInt32::from_field") ∧ targs = some [] ∧
      ((∃ x0 t u, xs = [x0] ∧ simpExpr fuel aliases ctors compacts x0 = .var t ∧
          compacts.lookup t = some u ∧ res = .var u) ∨
       (∃ x0 arg inner, xs = [x0] ∧ simpExpr fuel aliases ctors compacts x0 = arg ∧
          matchCompactU32 arg = some inner ∧ res = inner))) := by
  dsimp only
  rw [simpExpr]
  split
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    obtain ⟨hnm, rfl⟩ := hcond
    cases xs with
    | nil => rw [simpExprList]; exact Or.inl rfl
    | cons x0 rest =>
      cases rest with
      | cons x1 rest2 =>
        rw [simpExprList, simpExprList]
        cases simpExpr fuel aliases ctors compacts x0 <;> exact Or.inl rfl
      | nil =>
        rw [simpExprList, simpExprList]
        cases hx0 : simpExpr fuel aliases ctors compacts x0 with
        | var t =>
          dsimp only
          cases hl : compacts.lookup t with
          | none => exact Or.inl rfl
          | some u => exact Or.inr ⟨hnm, rfl, Or.inl ⟨x0, t, u, rfl, hx0, hl, rfl⟩⟩
        | literal _ | global _ _ | control _ _ | tuple _ | array _ | construct _ _ _ _
        | constructAs _ _ _ _ | record _ _ | update _ _ | builtin _ _ | call _ _ _
        | «repeat» _ _ | index _ _ | slice _ _ _ | member _ _ | project _ _ | store _
        | load _ | hint _ _ _ | neg _ | binary _ _ _ | letValue _ _ _ | matchValue _ _ =>
          dsimp only
          cases hm : matchCompactU32 _ with
          | none => exact Or.inl rfl
          | some inner => exact Or.inr ⟨hnm, rfl, Or.inr ⟨x0, _, inner, rfl, hx0, hm, rfl⟩⟩
  · exact Or.inl rfl

theorem simpExpr_letValue_nonBind (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap)
    (compacts : AliasMap) (p : Pat) (x b : Expr) (hnb : ∀ v, p ≠ .bind v) :
    simpExpr fuel aliases ctors compacts (.letValue p x b) =
      let (a0, c0, m0) := shadowMaps (patBoundVars p) aliases ctors compacts
      .letValue p (simpExpr fuel aliases ctors compacts x) (simpExpr fuel a0 c0 m0 b) := by
  cases p with
  | bind v => exact absurd rfl (hnb v)
  | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
  | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
    rw [simpExpr]

private theorem simpLetPost_var_cases (v : String) (x' b' : Expr) (hp : isPureCtorOrVar x' = true) :
    let res := match b' with
      | .var w => if w == v then x' else .letValue (.bind v) x' b'
      | _ => if !hasFreeVar v b' then b' else .letValue (.bind v) x' b'
    res = .letValue (.bind v) x' b' ∨ (res = x' ∧ b' = .var v) ∨
      (res = b' ∧ isPureCtorOrVar x' = true ∧ hasFreeVar v b' = false) := by
  cases b' with
  | var w =>
    dsimp only
    by_cases hwv : w = v
    · subst hwv; exact Or.inr (Or.inl ⟨by simp, rfl⟩)
    · exact Or.inl (by simp [beq_false_of_ne hwv])
  | literal _ | global _ _ | control _ _ | tuple _ | array _ | construct _ _ _ _
  | constructAs _ _ _ _ | record _ _ | update _ _ | builtin _ _ | call _ _ _
  | «repeat» _ _ | index _ _ | slice _ _ _ | member _ _ | project _ _ | store _
  | load _ | hint _ _ _ | neg _ | binary _ _ _ | letValue _ _ _ | matchValue _ _ =>
    dsimp only
    cases hfv : hasFreeVar v _ with
    | false => exact Or.inr (Or.inr ⟨by simp, hp, rfl⟩)
    | true => exact Or.inl (by simp)

private theorem simpLetPost_ctor_cases (v : String) (x' b' : Expr) :
    let res := if isPureCtorOrVar x' && !hasFreeVar v b' then b'
      else match b' with
        | .var w => if w == v then x' else .letValue (.bind v) x' b'
        | _ => .letValue (.bind v) x' b'
    res = .letValue (.bind v) x' b' ∨ (res = x' ∧ b' = .var v) ∨
      (res = b' ∧ isPureCtorOrVar x' = true ∧ hasFreeVar v b' = false) := by
  dsimp only
  cases hp : isPureCtorOrVar x' with
  | true =>
    cases hfv : hasFreeVar v b' with
    | false => exact Or.inr (Or.inr ⟨by simp, rfl, rfl⟩)
    | true =>
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases b' with
      | var w =>
        dsimp only
        by_cases hwv : w = v
        · subst hwv; exact Or.inr (Or.inl ⟨by simp, rfl⟩)
        · exact Or.inl (by simp [beq_false_of_ne hwv])
      | _ => exact Or.inl rfl
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases b' with
    | var w =>
      dsimp only
      by_cases hwv : w = v
      · subst hwv; exact Or.inr (Or.inl ⟨by simp, rfl⟩)
      · exact Or.inl (by simp [beq_false_of_ne hwv])
    | _ => exact Or.inl rfl

private theorem simpLetPost_other_cases (v : String) (x' b' : Expr) :
    let res := match b' with
      | .var w => if w == v then x' else .letValue (.bind v) x' b'
      | _ => if isPureCtorOrVar x' && !hasFreeVar v b' then b' else .letValue (.bind v) x' b'
    res = .letValue (.bind v) x' b' ∨ (res = x' ∧ b' = .var v) ∨
      (res = b' ∧ isPureCtorOrVar x' = true ∧ hasFreeVar v b' = false) := by
  cases b' with
  | var w =>
    dsimp only
    by_cases hwv : w = v
    · subst hwv; exact Or.inr (Or.inl ⟨by simp, rfl⟩)
    · exact Or.inl (by simp [beq_false_of_ne hwv])
  | literal _ | global _ _ | control _ _ | tuple _ | array _ | construct _ _ _ _
  | constructAs _ _ _ _ | record _ _ | update _ _ | builtin _ _ | call _ _ _
  | «repeat» _ _ | index _ _ | slice _ _ _ | member _ _ | project _ _ | store _
  | load _ | hint _ _ _ | neg _ | binary _ _ _ | letValue _ _ _ | matchValue _ _ =>
    dsimp only
    cases hp : isPureCtorOrVar x' with
    | true =>
      cases hfv : hasFreeVar v _ with
      | false => exact Or.inr (Or.inr ⟨by simp, rfl, rfl⟩)
      | true => exact Or.inl (by simp)
    | false => exact Or.inl (by simp)

/-- Unified characterization of `simpExpr` on `.letValue (.bind v) x b`. -/
theorem simpExpr_letValue_bind_cases (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap)
    (compacts : AliasMap) (v : String) (x b : Expr) :
    let x' := simpExpr fuel aliases ctors compacts x
    let (a0, c0, m0) := shadowMaps [v] aliases ctors compacts
    let res := simpExpr fuel aliases ctors compacts (.letValue (.bind v) x b)
    (∃ y, x' = .var y ∧ hasBoundVar y b = false ∧
      res = simpExpr fuel ((v, y) :: aliases.filter (fun q => q.1 != v)) ctors compacts b) ∨
    (∃ ctors1 compacts1,
      (ctors1 = c0 ∨ ∃ ty nm args fvs, x' = .construct ty (some []) nm args ∧
        allVarNames args = some fvs ∧ v ∉ fvs ∧ ctors1 = (v, (ty, nm, fvs)) :: c0) ∧
      (compacts1 = m0 ∨ ∃ u, matchCompactU32 x' = some (.var u) ∧ u ≠ v ∧ compacts1 = (v, u) :: m0) ∧
      let b' := simpExpr fuel a0 ctors1 compacts1 b
      (res = .letValue (.bind v) x' b' ∨
       (res = x' ∧ b' = .var v) ∨
       (res = b' ∧ isPureCtorOrVar x' = true ∧ hasFreeVar v b' = false))) := by
  dsimp only
  rw [simpExpr]
  simp only [patBoundVars]
  cases hx' : simpExpr fuel aliases ctors compacts x with
  | var y =>
    dsimp only
    cases hbv : hasBoundVar y b with
    | false =>
      exact Or.inl ⟨y, rfl, hbv, by simp⟩
    | true =>
      refine Or.inr ⟨(shadowMaps [v] aliases ctors compacts).2.1,
        (shadowMaps [v] aliases ctors compacts).2.2, Or.inl rfl, Or.inl rfl, ?_⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact simpLetPost_var_cases v (.var y) _ rfl
  | construct ty targs nm args =>
    dsimp only
    let ctors1 := match targs, allVarNames args with
      | some [], some fvs =>
        if !fvs.contains v then (v, (ty, nm, fvs)) :: (shadowMaps [v] aliases ctors compacts).2.1
        else (shadowMaps [v] aliases ctors compacts).2.1
      | _, _ => (shadowMaps [v] aliases ctors compacts).2.1
    refine Or.inr ⟨ctors1, (shadowMaps [v] aliases ctors compacts).2.2, ?_, Or.inl rfl, ?_⟩
    · dsimp only [ctors1]
      cases targs with
      | none => exact Or.inl rfl
      | some ts =>
        cases ts with
        | cons _ _ => exact Or.inl rfl
        | nil =>
          cases hav : allVarNames args with
          | none => exact Or.inl rfl
          | some fvs =>
            dsimp only
            by_cases hmem : v ∈ fvs
            · simp [hmem]
            · refine Or.inr ⟨ty, nm, args, fvs, rfl, hav, hmem, ?_⟩; simp [hmem]
    · exact simpLetPost_ctor_cases v (.construct ty targs nm args) _
  | literal _ | global _ _ | control _ _ | tuple _ | array _ | constructAs _ _ _ _
  | record _ _ | update _ _ | builtin _ _ | call _ _ _ | «repeat» _ _ | index _ _
  | slice _ _ _ | member _ _ | project _ _ | store _ | load _ | hint _ _ _ | neg _
  | binary _ _ _ | letValue _ _ _ | matchValue _ _ =>
    dsimp only
    rw [← hx']
    let x' := simpExpr fuel aliases ctors compacts x
    let compacts1 := match matchCompactU32 x' with
      | some (.var u) =>
        if u != v then (v, u) :: (shadowMaps [v] aliases ctors compacts).2.2
        else (shadowMaps [v] aliases ctors compacts).2.2
      | _ => (shadowMaps [v] aliases ctors compacts).2.2
    refine Or.inr ⟨(shadowMaps [v] aliases ctors compacts).2.1, compacts1, Or.inl rfl, ?_, ?_⟩
    · dsimp only [compacts1]
      cases hm : matchCompactU32 x' with
      | none => exact Or.inl rfl
      | some inner =>
        cases inner with
        | var u =>
          dsimp only
          by_cases huv : u = v
          · subst huv; simp
          · refine Or.inr ⟨u, rfl, huv, ?_⟩; simp [bne_iff_ne, huv]
        | _ => exact Or.inl rfl
    · exact simpLetPost_other_cases v x' _

/-- Unified characterization of `simpExpr` on `.matchValue scrut arms`. -/
theorem simpExpr_matchValue_cases (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap)
    (compacts : AliasMap) (scrut : Expr) (arms : List (Pat × Expr)) :
    let scrut' := simpExpr fuel aliases ctors compacts scrut
    let res := simpExpr fuel aliases ctors compacts (.matchValue scrut arms)
    (res = .matchValue scrut' (simpArms fuel aliases ctors compacts arms)) ∨
    (∃ fuel' enumTy nm fvs binds armBody,
      fuel = fuel' + 1 ∧
      ((∃ v, scrut' = .var v ∧ ctors.lookup v = some (enumTy, nm, fvs)) ∨
       (∃ args, scrut' = .construct enumTy (some []) nm args ∧ allVarNames args = some fvs)) ∧
      pickCtorArm enumTy nm fvs arms = some (binds, armBody) ∧
      Lower.allDistinct (binds.map Prod.fst) = true ∧
      (∀ q ∈ binds, hasBoundVar q.2 armBody = false) ∧
      res = simpExpr fuel' (binds ++ aliases.filter (fun q => !(binds.map Prod.fst).contains q.1))
        ctors compacts armBody) := by
  dsimp only
  cases fuel with
  | zero => rw [simpExpr]; exact Or.inl rfl
  | succ fuel' =>
    rw [simpExpr]
    dsimp only
    generalize hsc : simpExpr (fuel' + 1) aliases ctors compacts scrut = scrut'
    split
    · next enumTy nm fvs hkn =>
      have hsrc : (∃ v, scrut' = .var v ∧ ctors.lookup v = some (enumTy, nm, fvs)) ∨
          (∃ args, scrut' = .construct enumTy (some []) nm args ∧ allVarNames args = some fvs) := by
        cases scrut' with
        | var v => exact Or.inl ⟨v, rfl, hkn⟩
        | construct ty targs nm' args =>
          cases targs with
          | none => cases hkn
          | some ts =>
            cases ts with
            | cons _ _ => cases hkn
            | nil =>
              cases hav : allVarNames args with
              | none => simp [hav] at hkn
              | some fvs0 =>
                simp only [hav, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkn
                obtain ⟨rfl, rfl, rfl⟩ := hkn
                exact Or.inr ⟨args, rfl, hav⟩
        | _ => cases hkn
      cases hp : pickCtorArm enumTy nm fvs arms with
      | none => exact Or.inl rfl
      | some pb =>
        rcases pb with ⟨binds, armBody⟩
        dsimp only
        cases hcond : (Lower.allDistinct (binds.map Prod.fst) &&
            binds.all fun q => !hasBoundVar q.2 armBody) with
        | false => exact Or.inl rfl
        | true =>
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcond
          exact Or.inr ⟨fuel', enumTy, nm, fvs, binds, armBody, rfl, hsrc, hp, hcond.1, hcond.2, rfl⟩
    · exact Or.inl rfl

/-! ### Part 8B: Syntactic Preservation under `simpExpr` (`hasBoundVar`, `NoLetShadow`, `ExprNoPrefixGe`, `allLitsLt`, `noInlinableCalls`, `literalsBounded`, `noInlinableInBoundedCalls`) -/

private theorem hasBoundVarArms_of_mem {v : String} {p : Pat} {b : Expr} {arms : List (Pat × Expr)}
    (hmem : (p, b) ∈ arms) (hb : hasBoundVar v b = true) : hasBoundVarArms v arms = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    simp only [hasBoundVarArms, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl (Or.inr hb)
    · exact Or.inr (ih htl)

mutual

/-- `simpExpr` never introduces any new bound variables! -/
theorem hasBoundVar_simpExpr_sub (v : String) :
    ∀ (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap) (compacts : AliasMap) (e : Expr),
      hasBoundVar v (simpExpr fuel aliases ctors compacts e) = true → hasBoundVar v e = true
  | _, _, _, _, .literal _, h | _, _, _, _, .var _, h | _, _, _, _, .global _ _, h
  | _, _, _, _, .control _ _, h => by simp [simpExpr, hasBoundVar] at h
  | fuel, a, c, m, .tuple xs, h | fuel, a, c, m, .array xs, h
  | fuel, a, c, m, .construct _ _ _ xs, h | fuel, a, c, m, .constructAs _ _ _ xs, h
  | fuel, a, c, m, .record _ xs, h | fuel, a, c, m, .update _ xs, h
  | fuel, a, c, m, .builtin _ xs, h => by
    rw [simpExpr] at h; exact hasBoundVarList_simpExpr_sub v fuel a c m xs h
  | fuel, a, c, m, .repeat x _, h | fuel, a, c, m, .index x _, h | fuel, a, c, m, .slice x _ _, h
  | fuel, a, c, m, .member x _, h | fuel, a, c, m, .project x _, h | fuel, a, c, m, .store x, h
  | fuel, a, c, m, .load x, h | fuel, a, c, m, .hint _ x _, h | fuel, a, c, m, .neg x, h => by
    rw [simpExpr] at h; exact hasBoundVar_simpExpr_sub v fuel a c m x h
  | fuel, a, c, m, .binary _ l r, h => by
    simp only [simpExpr, hasBoundVar, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasBoundVar_simpExpr_sub v fuel a c m l h1)
    · exact Or.inr (hasBoundVar_simpExpr_sub v fuel a c m r h2)
  | fuel, a, c, m, .call nm targs xs, h => by
    rcases simpExpr_call_cases fuel a c m nm targs xs with hres | ⟨_, _, ⟨x0, t, u, _, _, _, hres⟩ | ⟨x0, arg, inner, rfl, hx0, hmc, hres⟩⟩
    · rw [hres] at h; exact hasBoundVarList_simpExpr_sub v fuel a c m xs h
    · rw [hres] at h; simp [hasBoundVar] at h
    · rw [hres] at h
      have harg : hasBoundVar v (simpExpr fuel a c m x0) = true := by
        rw [hx0, matchCompactU32_inv hmc]; simp [hasBoundVar, hasBoundVarList, h]
      simpa [hasBoundVar, hasBoundVarList] using hasBoundVar_simpExpr_sub v fuel a c m x0 harg
  | fuel, a, c, m, .letValue p x b, h => by
    cases p with
    | bind nm =>
      rcases simpExpr_letValue_bind_cases fuel a c m nm x b with
        ⟨y, _, _, hres⟩ | ⟨c1, m1, _, _, hres | ⟨hres, _⟩ | ⟨hres, _, _⟩⟩
      · rw [hres] at h
        exact by simp [hasBoundVar, hasBoundVar_simpExpr_sub v fuel _ c m b h]
      · rw [hres] at h
        simp only [hasBoundVar, Bool.or_eq_true] at h ⊢
        rcases h with (h0 | h1) | h2
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr (hasBoundVar_simpExpr_sub v fuel a c m x h1))
        · exact Or.inr (hasBoundVar_simpExpr_sub v fuel _ c1 m1 b h2)
      · rw [hres] at h
        exact by simp [hasBoundVar, hasBoundVar_simpExpr_sub v fuel a c m x h]
      · rw [hres] at h
        exact by simp [hasBoundVar, hasBoundVar_simpExpr_sub v fuel _ c1 m1 b h]
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)] at h
      simp only [hasBoundVar, Bool.or_eq_true] at h ⊢
      rcases h with (h0 | h1) | h2
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr (hasBoundVar_simpExpr_sub v fuel a c m x h1))
      · exact Or.inr (hasBoundVar_simpExpr_sub v fuel _ _ _ b h2)
  | fuel, a, c, m, .matchValue s arms, h => by
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', enumTy, nm, fvs, binds, armBody, rfl, _, hpick, _, _, hres⟩
    · rw [hres] at h
      simp only [hasBoundVar, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl (hasBoundVar_simpExpr_sub v fuel a c m s h1)
      · exact Or.inr (hasBoundVarArms_simpExpr_sub v fuel a c m arms h2)
    · rw [hres] at h
      obtain ⟨p, hmem, _⟩ := pickCtorArm_mem hpick
      have hb := hasBoundVar_simpExpr_sub v fuel' _ c m armBody h
      exact by simp [hasBoundVar, hasBoundVarArms_of_mem hmem hb]
termination_by fuel _ _ _ e _ => (fuel, sizeOf e)
decreasing_by
  all_goals try simp_wf
  all_goals try subst_vars
  all_goals try simp only [List.cons.sizeOf_spec]
  all_goals omega

theorem hasBoundVarList_simpExpr_sub (v : String) :
    ∀ (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap) (compacts : AliasMap) (xs : List Expr),
      hasBoundVarList v (simpExprList fuel aliases ctors compacts xs) = true → hasBoundVarList v xs = true
  | _, _, _, _, [], h => by simp [simpExprList, hasBoundVarList] at h
  | fuel, a, c, m, x :: xs, h => by
    simp only [simpExprList, hasBoundVarList, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasBoundVar_simpExpr_sub v fuel a c m x h1)
    · exact Or.inr (hasBoundVarList_simpExpr_sub v fuel a c m xs h2)
termination_by fuel _ _ _ xs _ => (fuel, sizeOf xs)

theorem hasBoundVarArms_simpExpr_sub (v : String) :
    ∀ (fuel : Nat) (aliases : AliasMap) (ctors : CtorMap) (compacts : AliasMap) (arms : List (Pat × Expr)),
      hasBoundVarArms v (simpArms fuel aliases ctors compacts arms) = true → hasBoundVarArms v arms = true
  | _, _, _, _, [], h => by simp [simpArms, hasBoundVarArms] at h
  | fuel, a, c, m, (p, b) :: rest, h => by
    simp only [simpArms, hasBoundVarArms, Bool.or_eq_true] at h ⊢
    rcases h with (h0 | h1) | h2
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr (hasBoundVar_simpExpr_sub v fuel _ _ _ b h1))
    · exact Or.inr (hasBoundVarArms_simpExpr_sub v fuel a c m rest h2)
termination_by fuel _ _ _ arms _ => (fuel, sizeOf arms)

end

mutual

/-- `simpExpr` preserves `NoLetShadow` unconditionally! -/
theorem noLetShadow_simpExpr :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {scope : List String} {e : Expr},
      NoLetShadow scope e → NoLetShadow scope (simpExpr fuel a c m e)
  | _, _, _, _, _, .literal _, _ | _, _, _, _, _, .var _, _ | _, _, _, _, _, .global _ _, _
  | _, _, _, _, _, .control _ _, _ => by rw [simpExpr]; trivial
  | fuel, a, c, m, _, .tuple xs, h | fuel, a, c, m, _, .array xs, h
  | fuel, a, c, m, _, .construct _ _ _ xs, h | fuel, a, c, m, _, .constructAs _ _ _ xs, h
  | fuel, a, c, m, _, .record _ xs, h | fuel, a, c, m, _, .update _ xs, h
  | fuel, a, c, m, _, .builtin _ xs, h => by
    rw [simpExpr]; exact noLetShadowList_simpExprList fuel a c m h
  | fuel, a, c, m, _, .repeat x _, h | fuel, a, c, m, _, .index x _, h | fuel, a, c, m, _, .slice x _ _, h
  | fuel, a, c, m, _, .member x _, h | fuel, a, c, m, _, .project x _, h | fuel, a, c, m, _, .store x, h
  | fuel, a, c, m, _, .load x, h | fuel, a, c, m, _, .hint _ x _, h | fuel, a, c, m, _, .neg x, h => by
    rw [simpExpr]; exact noLetShadow_simpExpr fuel a c m (e := x) h
  | fuel, a, c, m, _, .binary _ l r, ⟨hdisj, hl, hr⟩ => by
    simp only [simpExpr, NoLetShadow]
    refine ⟨fun v hv => ?_, noLetShadow_simpExpr fuel a c m hl, noLetShadow_simpExpr fuel a c m hr⟩
    cases hrb : hasBoundVar v (simpExpr fuel a c m r) with
    | false => rfl
    | true =>
      have := hasBoundVar_simpExpr_sub v fuel a c m r hrb
      rw [hdisj v (hasBoundVar_simpExpr_sub v fuel a c m l hv)] at this; cases this
  | fuel, a, c, m, _, .call nm targs xs, h => by
    rcases simpExpr_call_cases fuel a c m nm targs xs with
      hres | ⟨_, _, ⟨_, _, _, _, _, _, hres⟩ | ⟨x0, arg, inner, rfl, hx0, hmc, hres⟩⟩
    · rw [hres]; exact noLetShadowList_simpExprList fuel a c m h
    · rw [hres]; trivial
    · rw [hres]
      have hx0' := noLetShadow_simpExpr fuel a c m h.2.1
      rw [hx0, matchCompactU32_inv hmc] at hx0'
      exact hx0'.2.1.2.1
  | fuel, a, c, m, scope, .letValue p x b, ⟨hp, hdisj, hx, hb⟩ => by
    cases p with
    | bind nm =>
      rcases simpExpr_letValue_bind_cases fuel a c m nm x b with
        ⟨y, _, _, hres⟩ | ⟨c1, m1, _, _, hres | ⟨hres, _⟩ | ⟨hres, _, _⟩⟩
      · rw [hres]
        exact noLetShadow_simpExpr fuel _ c m (noLetShadow_scope_imp (fun v hv => Or.inl (List.mem_cons_of_mem _ hv)) hb)
      · rw [hres]
        refine ⟨hp, fun v hv => ?_, noLetShadow_simpExpr fuel a c m hx, noLetShadow_simpExpr fuel _ c1 m1 hb⟩
        obtain ⟨hnp, hnb⟩ := hdisj v (hasBoundVar_simpExpr_sub v fuel a c m x hv)
        refine ⟨hnp, ?_⟩
        cases hbb : hasBoundVar v (simpExpr fuel _ c1 m1 b) with
        | false => rfl
        | true => rw [hasBoundVar_simpExpr_sub v fuel _ c1 m1 b hbb] at hnb; cases hnb
      · rw [hres]; exact noLetShadow_simpExpr fuel a c m hx
      · rw [hres]
        exact noLetShadow_simpExpr fuel _ c1 m1 (noLetShadow_scope_imp (fun v hv => Or.inl (List.mem_cons_of_mem _ hv)) hb)
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)]
      refine ⟨hp, fun v hv => ?_, noLetShadow_simpExpr fuel a c m hx, noLetShadow_simpExpr fuel _ _ _ hb⟩
      obtain ⟨hnp, hnb⟩ := hdisj v (hasBoundVar_simpExpr_sub v fuel a c m x hv)
      refine ⟨hnp, ?_⟩
      cases hbb : hasBoundVar v (simpExpr fuel _ _ _ b) with
      | false => rfl
      | true => rw [hasBoundVar_simpExpr_sub v fuel _ _ _ b hbb] at hnb; cases hnb
  | fuel, a, c, m, scope, .matchValue s arms, ⟨hs, harms⟩ => by
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', enumTy, nm, fvs, binds, armBody, rfl, _, hpick, _, _, hres⟩
    · rw [hres]
      exact ⟨noLetShadow_simpExpr fuel a c m hs, noLetShadowArms_simpArms fuel a c m harms⟩
    · rw [hres]
      obtain ⟨p, hmem, _⟩ := pickCtorArm_mem hpick
      have ⟨_, hnsB⟩ := noLetShadowArms_mem harms hmem
      exact noLetShadow_simpExpr fuel' _ c m
        (noLetShadow_scope_imp (fun v hv => Or.inl (List.mem_append_right _ hv)) hnsB)
termination_by fuel _ _ _ _ e _ => (fuel, sizeOf e)
decreasing_by
  all_goals try simp_wf
  all_goals try subst_vars
  all_goals try simp only [List.cons.sizeOf_spec]
  all_goals omega

theorem noLetShadowList_simpExprList :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {scope : List String} {xs : List Expr},
      NoLetShadowList scope xs → NoLetShadowList scope (simpExprList fuel a c m xs)
  | _, _, _, _, _, [], _ => by rw [simpExprList]; trivial
  | fuel, a, c, m, _, x :: xs, ⟨hdisj, hx, hxs⟩ => by
    simp only [simpExprList, NoLetShadowList]
    refine ⟨fun v hv => ?_, noLetShadow_simpExpr fuel a c m hx, noLetShadowList_simpExprList fuel a c m hxs⟩
    cases hrb : hasBoundVarList v (simpExprList fuel a c m xs) with
    | false => rfl
    | true =>
      have := hasBoundVarList_simpExpr_sub v fuel a c m xs hrb
      rw [hdisj v (hasBoundVar_simpExpr_sub v fuel a c m x hv)] at this; cases this
termination_by fuel _ _ _ _ xs _ => (fuel, sizeOf xs)

theorem noLetShadowArms_simpArms :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {scope : List String} {arms : List (Pat × Expr)},
      NoLetShadowArms scope arms → NoLetShadowArms scope (simpArms fuel a c m arms)
  | _, _, _, _, _, [], _ => by rw [simpArms]; trivial
  | fuel, a, c, m, _, (p, b) :: rest, ⟨hp, hb, hrest⟩ => by
    simp only [simpArms, NoLetShadowArms]
    exact ⟨hp, noLetShadow_simpExpr fuel _ _ _ hb, noLetShadowArms_simpArms fuel a c m hrest⟩
termination_by fuel _ _ _ _ arms _ => (fuel, sizeOf arms)

end

mutual

/-- `simpExpr` preserves `ExprNoPrefixGe c` when all map targets satisfy `NoPrefixGe c`! -/
theorem exprNoPrefixGe_simpExpr {cnt : Nat} :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {e : Expr},
      (∀ q ∈ a, NoPrefixGe cnt q.2) →
      (∀ q ∈ c, ∀ fv ∈ q.2.2.2, NoPrefixGe cnt fv) →
      (∀ q ∈ m, NoPrefixGe cnt q.2) →
      ExprNoPrefixGe cnt e →
      ExprNoPrefixGe cnt (simpExpr fuel a c m e)
  | _, _, _, _, .literal _, _, _, _, h | _, _, _, _, .global _ _, _, _, _, h
  | _, _, _, _, .control _ _, _, _, _, h => by rw [simpExpr]; exact h
  | _, a, _, _, .var x, ha, _, _, h => by
    simp only [simpExpr]
    refine ⟨fun v hv => ?_, fun _ hbv => by simp [hasBoundVar] at hbv⟩
    simp only [hasFreeVar, beq_iff_eq] at hv; subst hv
    unfold resolveAlias
    cases hl : a.lookup x with
    | none => exact h.1 x (by simp [hasFreeVar])
    | some y => exact ha (x, y) (mem_of_lookup_eq_some hl)
  | fuel, a, c, m, .tuple xs, ha, hc, hm, h | fuel, a, c, m, .array xs, ha, hc, hm, h
  | fuel, a, c, m, .construct _ _ _ xs, ha, hc, hm, h | fuel, a, c, m, .constructAs _ _ _ xs, ha, hc, hm, h
  | fuel, a, c, m, .record _ xs, ha, hc, hm, h | fuel, a, c, m, .update _ xs, ha, hc, hm, h
  | fuel, a, c, m, .builtin _ xs, ha, hc, hm, h => by
    rw [simpExpr]; exact listNoPrefixGe_simpExprList fuel a c m ha hc hm h
  | fuel, a, c, m, .repeat x _, ha, hc, hm, h | fuel, a, c, m, .index x _, ha, hc, hm, h
  | fuel, a, c, m, .slice x _ _, ha, hc, hm, h | fuel, a, c, m, .member x _, ha, hc, hm, h
  | fuel, a, c, m, .project x _, ha, hc, hm, h | fuel, a, c, m, .store x, ha, hc, hm, h
  | fuel, a, c, m, .load x, ha, hc, hm, h | fuel, a, c, m, .hint _ x _, ha, hc, hm, h
  | fuel, a, c, m, .neg x, ha, hc, hm, h => by
    rw [simpExpr]; exact exprNoPrefixGe_simpExpr fuel a c m ha hc hm (e := x) h
  | fuel, a, c, m, .binary _ l r, ha, hc, hm, h => by
    have hl := exprNoPrefixGe_simpExpr fuel a c m ha hc hm (e := l)
      ⟨fun v hv => h.1 v (by simp [hasFreeVar, hv]), fun v hv => h.2 v (by simp [hasBoundVar, hv])⟩
    have hr := exprNoPrefixGe_simpExpr fuel a c m ha hc hm (e := r)
      ⟨fun v hv => h.1 v (by simp [hasFreeVar, hv]), fun v hv => h.2 v (by simp [hasBoundVar, hv])⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · simp only [simpExpr, hasFreeVar, Bool.or_eq_true] at hv
      rcases hv with h1 | h2
      · exact hl.1 v h1
      · exact hr.1 v h2
    · simp only [simpExpr, hasBoundVar, Bool.or_eq_true] at hv
      rcases hv with h1 | h2
      · exact hl.2 v h1
      · exact hr.2 v h2
  | fuel, a, c, m, .call nm targs xs, ha, hc, hm, h => by
    rcases simpExpr_call_cases fuel a c m nm targs xs with
      hres | ⟨_, _, ⟨_, t, u, _, _, hl, hres⟩ | ⟨x0, arg, inner, rfl, hx0, hmc, hres⟩⟩
    · rw [hres]; exact listNoPrefixGe_simpExprList fuel a c m ha hc hm h
    · rw [hres]
      refine ⟨fun v hv => ?_, fun _ hbv => by simp [hasBoundVar] at hbv⟩
      simp only [hasFreeVar, beq_iff_eq] at hv; subst hv
      exact hm (t, u) (mem_of_lookup_eq_some hl)
    · rw [hres]
      have hx0' := exprNoPrefixGe_simpExpr fuel a c m ha hc hm (e := x0)
        ⟨fun v hv => h.1 v (by simp [hasFreeVar, hasFreeVarList, hv]),
         fun v hv => h.2 v (by simp [hasBoundVar, hasBoundVarList, hv])⟩
      rw [hx0, matchCompactU32_inv hmc] at hx0'
      exact ⟨fun v hv => hx0'.1 v (by simp [hasFreeVar, hasFreeVarList, hv]),
             fun v hv => hx0'.2 v (by simp [hasBoundVar, hasBoundVarList, hv])⟩
  | fuel, a, c, m, .letValue p x b, ha, hc, hm, h => by
    have hx' := exprNoPrefixGe_simpExpr fuel a c m ha hc hm (exprNoPrefixGe_letValue_rhs h)
    have hsha : ∀ q ∈ (shadowMaps (patBoundVars p) a c m).1, NoPrefixGe cnt q.2 :=
      fun q hq => ha q (List.mem_filter.mp hq).1
    have hshc : ∀ q ∈ (shadowMaps (patBoundVars p) a c m).2.1, ∀ fv ∈ q.2.2.2, NoPrefixGe cnt fv :=
      fun q hq => hc q (List.mem_filter.mp hq).1
    have hshm : ∀ q ∈ (shadowMaps (patBoundVars p) a c m).2.2, NoPrefixGe cnt q.2 :=
      fun q hq => hm q (List.mem_filter.mp hq).1
    cases p with
    | bind nm =>
      rcases simpExpr_letValue_bind_cases fuel a c m nm x b with
        ⟨y, hy, _, hres⟩ | ⟨c1, m1, hc1, hm1, hres | ⟨hres, _⟩ | ⟨hres, _, _⟩⟩
      · rw [hres]
        have hyNp : NoPrefixGe cnt y := by
          rw [hy] at hx'; exact hx'.1 y (by simp [hasFreeVar])
        refine exprNoPrefixGe_simpExpr fuel _ c m (fun q hq => ?_) hc hm (exprNoPrefixGe_letValue_body h)
        rcases List.mem_cons.mp hq with rfl | htl
        · exact hyNp
        · exact ha q (List.mem_filter.mp htl).1
      · have hc1' : ∀ q ∈ c1, ∀ fv ∈ q.2.2.2, NoPrefixGe cnt fv := by
          rcases hc1 with rfl | ⟨ty, nm', args, fvs, hxeq, hav, hnotFvs, rfl⟩
          · exact hshc
          · intro q hq fv hfv
            rcases List.mem_cons.mp hq with rfl | htl
            · rw [hxeq, allVarNames_inv hav] at hx'
              have hfvFree : hasFreeVar fv (.construct ty (some []) nm' (fvs.map Aiur.Generic.Expr.var)) = true := by
                simp only [hasFreeVar]
                have go : ∀ l : List String, fv ∈ l → hasFreeVarList fv (l.map Aiur.Generic.Expr.var) = true := by
                  intro l hl
                  induction l with
                  | nil => cases hl
                  | cons f0 fs ih =>
                    simp only [List.map_cons, hasFreeVarList, hasFreeVar, Bool.or_eq_true, beq_iff_eq]
                    rcases List.mem_cons.mp hl with rfl | htl
                    · exact Or.inl rfl
                    · exact Or.inr (ih htl)
                exact go fvs hfv
              exact hx'.1 fv hfvFree
            · exact hshc q htl fv hfv
        have hm1' : ∀ q ∈ m1, NoPrefixGe cnt q.2 := by
          rcases hm1 with rfl | ⟨u, hmc, _, rfl⟩
          · exact hshm
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | htl
            · rw [matchCompactU32_inv hmc] at hx'
              exact hx'.1 u (by simp [hasFreeVar, hasFreeVarList])
            · exact hshm q htl
        have hb' := exprNoPrefixGe_simpExpr fuel _ c1 m1 hsha hc1' hm1' (exprNoPrefixGe_letValue_body h)
        dsimp only [shadowMaps, patBoundVars] at hb'
        rw [hres]
        refine ⟨fun v hv => ?_, fun v hv => ?_⟩
        · simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] at hv
          rcases hv with h1 | ⟨_, h2⟩
          · exact hx'.1 v h1
          · exact hb'.1 v h2
        · simp only [hasBoundVar, patBoundVars, List.contains_cons, List.contains_nil, Bool.or_false,
            Bool.or_eq_true, beq_iff_eq] at hv
          rcases hv with (rfl | h1) | h2
          · exact h.2 v (by simp [hasBoundVar, patBoundVars])
          · exact hx'.2 v h1
          · simp only [List.contains_cons, List.contains_nil, Bool.or_false] at hb'
            exact hb'.2 v h2
      · rw [hres]; exact hx'
      · have hc1' : ∀ q ∈ c1, ∀ fv ∈ q.2.2.2, NoPrefixGe cnt fv := by
          rcases hc1 with rfl | ⟨ty, nm', args, fvs, hxeq, hav, hnotFvs, rfl⟩
          · exact hshc
          · intro q hq fv hfv
            rcases List.mem_cons.mp hq with rfl | htl
            · rw [hxeq, allVarNames_inv hav] at hx'
              have hfvFree : hasFreeVar fv (.construct ty (some []) nm' (fvs.map Aiur.Generic.Expr.var)) = true := by
                simp only [hasFreeVar]
                have go : ∀ l : List String, fv ∈ l → hasFreeVarList fv (l.map Aiur.Generic.Expr.var) = true := by
                  intro l hl
                  induction l with
                  | nil => cases hl
                  | cons f0 fs ih =>
                    simp only [List.map_cons, hasFreeVarList, hasFreeVar, Bool.or_eq_true, beq_iff_eq]
                    rcases List.mem_cons.mp hl with rfl | htl
                    · exact Or.inl rfl
                    · exact Or.inr (ih htl)
                exact go fvs hfv
              exact hx'.1 fv hfvFree
            · exact hshc q htl fv hfv
        have hm1' : ∀ q ∈ m1, NoPrefixGe cnt q.2 := by
          rcases hm1 with rfl | ⟨u, hmc, _, rfl⟩
          · exact hshm
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | htl
            · rw [matchCompactU32_inv hmc] at hx'
              exact hx'.1 u (by simp [hasFreeVar, hasFreeVarList])
            · exact hshm q htl
        rw [hres]
        exact exprNoPrefixGe_simpExpr fuel _ c1 m1 hsha hc1' hm1' (exprNoPrefixGe_letValue_body h)
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)]
      have hb' := exprNoPrefixGe_simpExpr fuel _ _ _ hsha hshc hshm (exprNoPrefixGe_letValue_body h)
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] at hv
        rcases hv with h1 | ⟨_, h2⟩
        · exact hx'.1 v h1
        · exact hb'.1 v h2
      · simp only [hasBoundVar, Bool.or_eq_true] at hv
        rcases hv with (h0 | h1) | h2
        · exact h.2 v (by simp only [hasBoundVar, h0, Bool.true_or])
        · exact hx'.2 v h1
        · exact hb'.2 v h2
  | fuel, a, c, m, .matchValue s arms, ha, hc, hm, h => by
    have hs' := exprNoPrefixGe_simpExpr fuel a c m ha hc hm (exprNoPrefixGe_matchValue_scrut h)
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', enumTy, nm, fvs, binds, armBody, rfl, hsrc, hpick, _, _, hres⟩
    · rw [hres]
      have ha' := armsNoPrefixGe_simpArms fuel a c m ha hc hm (armsNoPrefixGe_matchValue h)
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · simp only [hasFreeVar, Bool.or_eq_true] at hv
        rcases hv with h1 | h2
        · exact hs'.1 v h1
        · exact ha'.1 v h2
      · simp only [hasBoundVar, Bool.or_eq_true] at hv
        rcases hv with h1 | h2
        · exact hs'.2 v h1
        · exact ha'.2 v h2
    · rw [hres]
      obtain ⟨p, hmem, hcase⟩ := pickCtorArm_mem hpick
      have hfvsNp : ∀ fv ∈ fvs, NoPrefixGe cnt fv := by
        rcases hsrc with ⟨v, _, hlk⟩ | ⟨args, hscEq, hav⟩
        · exact hc _ (mem_of_lookup_eq_some hlk)
        · rw [hscEq, allVarNames_inv hav] at hs'
          intro fv hfv
          have hfvFree : hasFreeVar fv (.construct enumTy (some []) nm (fvs.map Aiur.Generic.Expr.var)) = true := by
            simp only [hasFreeVar]
            have hmemFvs : fv ∈ fvs := hfv
            clear hs' hscEq hav h hres hpick hcase hfv
            induction fvs with
            | nil => cases hmemFvs
            | cons f0 fs ih =>
              simp only [List.map_cons, hasFreeVarList, hasFreeVar, Bool.or_eq_true, beq_iff_eq]
              rcases List.mem_cons.mp hmemFvs with rfl | htl
              · exact Or.inl rfl
              · exact Or.inr (ih htl)
          exact hs'.1 fv hfvFree
      have ha1 : ∀ q ∈ binds ++ a.filter (fun q => !(binds.map Prod.fst).contains q.1), NoPrefixGe cnt q.2 := by
        intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · rcases hcase with ⟨_, rfl⟩ | ⟨pats, _, _, hmp⟩
          · cases h1
          · exact hfvsNp q.2 (matchCtorPats_snd_mem hmp q h1)
        · exact ha q (List.mem_filter.mp h2).1
      exact exprNoPrefixGe_simpExpr fuel' _ c m ha1 hc hm
        (armsNoPrefixGe_mem (armsNoPrefixGe_matchValue h) hmem)
termination_by fuel _ _ _ e _ _ _ _ => (fuel, sizeOf e)
decreasing_by
  all_goals try simp_wf
  all_goals try subst_vars
  all_goals try simp only [List.cons.sizeOf_spec]
  all_goals omega

theorem listNoPrefixGe_simpExprList {cnt : Nat} :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {xs : List Expr},
      (∀ q ∈ a, NoPrefixGe cnt q.2) →
      (∀ q ∈ c, ∀ fv ∈ q.2.2.2, NoPrefixGe cnt fv) →
      (∀ q ∈ m, NoPrefixGe cnt q.2) →
      ListNoPrefixGe cnt xs →
      ListNoPrefixGe cnt (simpExprList fuel a c m xs)
  | _, _, _, _, [], _, _, _, h => by rw [simpExprList]; exact h
  | fuel, a, c, m, x :: xs, ha, hc, hm, h => by
    have hx := exprNoPrefixGe_simpExpr fuel a c m ha hc hm (e := x)
      ⟨fun v hv => h.1 v (by simp [hasFreeVarList, hv]), fun v hv => h.2 v (by simp [hasBoundVarList, hv])⟩
    have hxs := listNoPrefixGe_simpExprList fuel a c m ha hc hm (xs := xs)
      ⟨fun v hv => h.1 v (by simp [hasFreeVarList, hv]), fun v hv => h.2 v (by simp [hasBoundVarList, hv])⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · simp only [simpExprList, hasFreeVarList, Bool.or_eq_true] at hv
      rcases hv with h1 | h2
      · exact hx.1 v h1
      · exact hxs.1 v h2
    · simp only [simpExprList, hasBoundVarList, Bool.or_eq_true] at hv
      rcases hv with h1 | h2
      · exact hx.2 v h1
      · exact hxs.2 v h2
termination_by fuel _ _ _ xs _ _ _ _ => (fuel, sizeOf xs)

theorem armsNoPrefixGe_simpArms {cnt : Nat} :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {arms : List (Pat × Expr)},
      (∀ q ∈ a, NoPrefixGe cnt q.2) →
      (∀ q ∈ c, ∀ fv ∈ q.2.2.2, NoPrefixGe cnt fv) →
      (∀ q ∈ m, NoPrefixGe cnt q.2) →
      ArmsNoPrefixGe cnt arms →
      ArmsNoPrefixGe cnt (simpArms fuel a c m arms)
  | _, _, _, _, [], _, _, _, h => by rw [simpArms]; exact h
  | fuel, a, c, m, (p, b) :: rest, ha, hc, hm, h => by
    have hsha : ∀ q ∈ (shadowMaps (patBoundVars p) a c m).1, NoPrefixGe cnt q.2 :=
      fun q hq => ha q (List.mem_filter.mp hq).1
    have hshc : ∀ q ∈ (shadowMaps (patBoundVars p) a c m).2.1, ∀ fv ∈ q.2.2.2, NoPrefixGe cnt fv :=
      fun q hq => hc q (List.mem_filter.mp hq).1
    have hshm : ∀ q ∈ (shadowMaps (patBoundVars p) a c m).2.2, NoPrefixGe cnt q.2 :=
      fun q hq => hm q (List.mem_filter.mp hq).1
    have hb := exprNoPrefixGe_simpExpr fuel _ _ _ hsha hshc hshm (exprNoPrefixGe_arm_body h)
    have hr := armsNoPrefixGe_simpArms fuel a c m ha hc hm (armsNoPrefixGe_tail h)
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · simp only [simpArms, hasFreeVarArms, Bool.or_eq_true, Bool.and_eq_true] at hv
      rcases hv with ⟨_, h1⟩ | h2
      · exact hb.1 v h1
      · exact hr.1 v h2
    · simp only [simpArms, hasBoundVarArms, Bool.or_eq_true] at hv
      rcases hv with (h0 | h1) | h2
      · exact h.2 v (by simp only [hasBoundVarArms, h0, Bool.true_or])
      · exact hb.2 v h1
      · exact hr.2 v h2
termination_by fuel _ _ _ arms _ _ _ _ => (fuel, sizeOf arms)

end

private theorem noInlinableInBoundedCalls_mem_arms {arms : List (Pat × Expr)} {p : Pat} {b : Expr}
    (h : noInlinableInBoundedCallsArms arms = true) (hmem : (p, b) ∈ arms) :
    noInlinableInBoundedCalls b = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    simp only [noInlinableInBoundedCallsArms, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h.1
    · exact ih h.2 htl

mutual

theorem allLitsLt_simpExpr {bound : Nat} :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {e : Expr},
      allLitsLt bound e = true → allLitsLt bound (simpExpr fuel a c m e) = true
  | _, _, _, _, .literal _, h => by rw [simpExpr]; exact h
  | _, _, _, _, .var _, _ | _, _, _, _, .global _ _, _ => by rw [simpExpr]; rfl
  | _, _, _, _, .control _ _, h => by rw [simpExpr]; exact h
  | fuel, a, c, m, .tuple xs, h | fuel, a, c, m, .array xs, h
  | fuel, a, c, m, .construct _ _ _ xs, h | fuel, a, c, m, .constructAs _ _ _ xs, h
  | fuel, a, c, m, .record _ xs, h | fuel, a, c, m, .update _ xs, h
  | fuel, a, c, m, .builtin _ xs, h => by rw [simpExpr]; exact allLitsLtList_simpExprList fuel a c m h
  | fuel, a, c, m, .repeat x _, h | fuel, a, c, m, .index x _, h | fuel, a, c, m, .slice x _ _, h
  | fuel, a, c, m, .member x _, h | fuel, a, c, m, .project x _, h | fuel, a, c, m, .store x, h
  | fuel, a, c, m, .load x, h | fuel, a, c, m, .hint _ x _, h | fuel, a, c, m, .neg x, h => by
    rw [simpExpr]; exact allLitsLt_simpExpr fuel a c m (e := x) h
  | fuel, a, c, m, .binary _ l r, h => by
    simp only [simpExpr, allLitsLt, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_simpExpr fuel a c m h.1, allLitsLt_simpExpr fuel a c m h.2⟩
  | fuel, a, c, m, .call nm targs xs, h => by
    rcases simpExpr_call_cases fuel a c m nm targs xs with
      hres | ⟨_, _, ⟨_, _, _, _, _, _, hres⟩ | ⟨x0, arg, inner, rfl, hx0, hmc, hres⟩⟩
    · rw [hres]; exact allLitsLtList_simpExprList fuel a c m h
    · rw [hres]; rfl
    · rw [hres]
      have hx0' := allLitsLt_simpExpr fuel a c m (by simpa [allLitsLt, allLitsLtList] using h)
      rw [hx0, matchCompactU32_inv hmc] at hx0'
      simpa [allLitsLt, allLitsLtList] using hx0'
  | fuel, a, c, m, .letValue p x b, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    cases p with
    | bind nm =>
      rcases simpExpr_letValue_bind_cases fuel a c m nm x b with
        ⟨_, _, _, hres⟩ | ⟨c1, m1, _, _, hres | ⟨hres, _⟩ | ⟨hres, _, _⟩⟩
      · rw [hres]; exact allLitsLt_simpExpr fuel _ c m h.2
      · rw [hres]; simp only [allLitsLt, Bool.and_eq_true]
        exact ⟨allLitsLt_simpExpr fuel a c m h.1, allLitsLt_simpExpr fuel _ c1 m1 h.2⟩
      · rw [hres]; exact allLitsLt_simpExpr fuel a c m h.1
      · rw [hres]; exact allLitsLt_simpExpr fuel _ c1 m1 h.2
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)]
      simp only [allLitsLt, Bool.and_eq_true]
      exact ⟨allLitsLt_simpExpr fuel a c m h.1, allLitsLt_simpExpr fuel _ _ _ h.2⟩
  | fuel, a, c, m, .matchValue s arms, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', _, _, _, _, armBody, rfl, _, hpick, _, _, hres⟩
    · rw [hres]; simp only [allLitsLt, Bool.and_eq_true]
      exact ⟨allLitsLt_simpExpr fuel a c m h.1, allLitsLtArms_simpArms fuel a c m h.2⟩
    · rw [hres]
      obtain ⟨p, hmem, _⟩ := pickCtorArm_mem hpick
      exact allLitsLt_simpExpr fuel' _ c m (allLitsLt_mem_arms h.2 hmem)
termination_by fuel _ _ _ e _ => (fuel, sizeOf e)
decreasing_by
  all_goals try simp_wf
  all_goals try subst_vars
  all_goals try simp only [List.cons.sizeOf_spec]
  all_goals omega

theorem allLitsLtList_simpExprList {bound : Nat} :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {xs : List Expr},
      allLitsLtList bound xs = true → allLitsLtList bound (simpExprList fuel a c m xs) = true
  | _, _, _, _, [], _ => by rw [simpExprList]; rfl
  | fuel, a, c, m, x :: xs, h => by
    simp only [simpExprList, allLitsLtList, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_simpExpr fuel a c m h.1, allLitsLtList_simpExprList fuel a c m h.2⟩
termination_by fuel _ _ _ xs _ => (fuel, sizeOf xs)

theorem allLitsLtArms_simpArms {bound : Nat} :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {arms : List (Pat × Expr)},
      allLitsLtArms bound arms = true → allLitsLtArms bound (simpArms fuel a c m arms) = true
  | _, _, _, _, [], _ => by rw [simpArms]; rfl
  | fuel, a, c, m, (_, b) :: rest, h => by
    simp only [simpArms, allLitsLtArms, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_simpExpr fuel _ _ _ h.1, allLitsLtArms_simpArms fuel a c m h.2⟩
termination_by fuel _ _ _ arms _ => (fuel, sizeOf arms)

end

mutual

theorem noInlinableCalls_simpExpr :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {e : Expr},
      noInlinableCalls e = true → noInlinableCalls (simpExpr fuel a c m e) = true
  | _, _, _, _, .literal _, _ | _, _, _, _, .var _, _ | _, _, _, _, .global _ _, _ => by rw [simpExpr]; rfl
  | _, _, _, _, .control _ _, h => by rw [simpExpr]; exact h
  | fuel, a, c, m, .tuple xs, h | fuel, a, c, m, .array xs, h
  | fuel, a, c, m, .construct _ _ _ xs, h | fuel, a, c, m, .constructAs _ _ _ xs, h
  | fuel, a, c, m, .record _ xs, h | fuel, a, c, m, .update _ xs, h
  | fuel, a, c, m, .builtin _ xs, h => by rw [simpExpr]; exact noInlinableCallsList_simpExprList fuel a c m h
  | fuel, a, c, m, .repeat x _, h | fuel, a, c, m, .index x _, h | fuel, a, c, m, .slice x _ _, h
  | fuel, a, c, m, .member x _, h | fuel, a, c, m, .project x _, h | fuel, a, c, m, .store x, h
  | fuel, a, c, m, .load x, h | fuel, a, c, m, .hint _ x _, h | fuel, a, c, m, .neg x, h => by
    rw [simpExpr]; exact noInlinableCalls_simpExpr fuel a c m (e := x) h
  | fuel, a, c, m, .binary _ l r, h => by
    simp only [simpExpr, noInlinableCalls, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableCalls_simpExpr fuel a c m h.1, noInlinableCalls_simpExpr fuel a c m h.2⟩
  | fuel, a, c, m, .call nm targs xs, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    rcases simpExpr_call_cases fuel a c m nm targs xs with
      hres | ⟨_, _, ⟨_, _, _, _, _, _, hres⟩ | ⟨x0, arg, inner, rfl, hx0, hmc, hres⟩⟩
    · rw [hres]; simp only [noInlinableCalls, Bool.and_eq_true]
      exact ⟨h.1, noInlinableCallsList_simpExprList fuel a c m h.2⟩
    · rw [hres]; rfl
    · rw [hres]
      have hx0' := noInlinableCalls_simpExpr fuel a c m (by simpa [noInlinableCallsList] using h.2)
      rw [hx0, matchCompactU32_inv hmc] at hx0'
      simp only [noInlinableCalls, noInlinableCallsList, Bool.and_eq_true] at hx0'
      exact hx0'.2.1.2.1
  | fuel, a, c, m, .letValue p x b, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    cases p with
    | bind nm =>
      rcases simpExpr_letValue_bind_cases fuel a c m nm x b with
        ⟨_, _, _, hres⟩ | ⟨c1, m1, _, _, hres | ⟨hres, _⟩ | ⟨hres, _, _⟩⟩
      · rw [hres]; exact noInlinableCalls_simpExpr fuel _ c m h.2
      · rw [hres]; simp only [noInlinableCalls, Bool.and_eq_true]
        exact ⟨noInlinableCalls_simpExpr fuel a c m h.1, noInlinableCalls_simpExpr fuel _ c1 m1 h.2⟩
      · rw [hres]; exact noInlinableCalls_simpExpr fuel a c m h.1
      · rw [hres]; exact noInlinableCalls_simpExpr fuel _ c1 m1 h.2
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)]
      simp only [noInlinableCalls, Bool.and_eq_true]
      exact ⟨noInlinableCalls_simpExpr fuel a c m h.1, noInlinableCalls_simpExpr fuel _ _ _ h.2⟩
  | fuel, a, c, m, .matchValue s arms, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', _, _, _, _, armBody, rfl, _, hpick, _, _, hres⟩
    · rw [hres]; simp only [noInlinableCalls, Bool.and_eq_true]
      exact ⟨noInlinableCalls_simpExpr fuel a c m h.1, noInlinableCallsArms_simpArms fuel a c m h.2⟩
    · rw [hres]
      obtain ⟨p, hmem, _⟩ := pickCtorArm_mem hpick
      exact noInlinableCalls_simpExpr fuel' _ c m (noInlinableCalls_mem_arms h.2 hmem)
termination_by fuel _ _ _ e _ => (fuel, sizeOf e)
decreasing_by
  all_goals try simp_wf
  all_goals try subst_vars
  all_goals try simp only [List.cons.sizeOf_spec]
  all_goals omega

theorem noInlinableCallsList_simpExprList :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {xs : List Expr},
      noInlinableCallsList xs = true → noInlinableCallsList (simpExprList fuel a c m xs) = true
  | _, _, _, _, [], _ => by rw [simpExprList]; rfl
  | fuel, a, c, m, x :: xs, h => by
    simp only [simpExprList, noInlinableCallsList, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableCalls_simpExpr fuel a c m h.1, noInlinableCallsList_simpExprList fuel a c m h.2⟩
termination_by fuel _ _ _ xs _ => (fuel, sizeOf xs)

theorem noInlinableCallsArms_simpArms :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {arms : List (Pat × Expr)},
      noInlinableCallsArms arms = true → noInlinableCallsArms (simpArms fuel a c m arms) = true
  | _, _, _, _, [], _ => by rw [simpArms]; rfl
  | fuel, a, c, m, (_, b) :: rest, h => by
    simp only [simpArms, noInlinableCallsArms, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableCalls_simpExpr fuel _ _ _ h.1, noInlinableCallsArms_simpArms fuel a c m h.2⟩
termination_by fuel _ _ _ arms _ => (fuel, sizeOf arms)

end

mutual

theorem literalsBounded_simpExpr :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {e : Expr},
      literalsBounded e = true → literalsBounded (simpExpr fuel a c m e) = true
  | _, _, _, _, .literal _, _ | _, _, _, _, .var _, _ | _, _, _, _, .global _ _, _ => by rw [simpExpr]; rfl
  | _, _, _, _, .control _ _, h => by rw [simpExpr]; exact h
  | fuel, a, c, m, .tuple xs, h | fuel, a, c, m, .array xs, h
  | fuel, a, c, m, .construct _ _ _ xs, h | fuel, a, c, m, .constructAs _ _ _ xs, h
  | fuel, a, c, m, .record _ xs, h | fuel, a, c, m, .update _ xs, h
  | fuel, a, c, m, .builtin _ xs, h => by rw [simpExpr]; exact literalsBoundedList_simpExprList fuel a c m h
  | fuel, a, c, m, .repeat x _, h | fuel, a, c, m, .index x _, h | fuel, a, c, m, .slice x _ _, h
  | fuel, a, c, m, .member x _, h | fuel, a, c, m, .project x _, h | fuel, a, c, m, .store x, h
  | fuel, a, c, m, .load x, h | fuel, a, c, m, .hint _ x _, h | fuel, a, c, m, .neg x, h => by
    rw [simpExpr]; exact literalsBounded_simpExpr fuel a c m (e := x) h
  | fuel, a, c, m, .binary _ l r, h => by
    simp only [simpExpr, literalsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_simpExpr fuel a c m h.1, literalsBounded_simpExpr fuel a c m h.2⟩
  | fuel, a, c, m, .call nm targs xs, h => by
    have hxs' := literalsBoundedList_simpExprList fuel a c m (literalsBounded_call_args h)
    rcases simpExpr_call_cases fuel a c m nm targs xs with
      hres | ⟨_, _, ⟨_, _, _, _, _, _, hres⟩ | ⟨x0, arg, inner, rfl, hx0, hmc, hres⟩⟩
    · rw [hres]
      cases targs with
      | none => exact hxs'
      | some ts =>
        cases ts with
        | cons _ _ => exact hxs'
        | nil =>
          cases xs with
          | nil => rw [simpExprList]; rfl
          | cons x0 rest =>
            cases rest with
            | cons x1 rest2 => rw [simpExprList, simpExprList] at hxs' ⊢; exact hxs'
            | nil =>
              rw [simpExprList, simpExprList]
              simp only [literalsBounded] at h ⊢
              cases h1 : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
              | true =>
                rw [h1] at h
                simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
                exact ⟨allLitsLt_simpExpr fuel a c m h.1, literalsBounded_simpExpr fuel a c m h.2⟩
              | false =>
                rw [h1] at h
                simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases h2 : (nm == "UInt32::from_field") with
                | true =>
                  rw [h2] at h
                  simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
                  exact ⟨allLitsLt_simpExpr fuel a c m h.1, literalsBounded_simpExpr fuel a c m h.2⟩
                | false =>
                  rw [h2] at h
                  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact literalsBounded_simpExpr fuel a c m h
    · rw [hres]; rfl
    · rw [hres]
      have hx0' : literalsBounded (simpExpr fuel a c m x0) = true := by
        simpa [simpExprList, literalsBoundedList] using hxs'
      rw [hx0, matchCompactU32_inv hmc] at hx0'
      simpa [literalsBounded] using hx0'
  | fuel, a, c, m, .letValue p x b, h => by
    simp only [literalsBounded, Bool.and_eq_true] at h
    cases p with
    | bind nm =>
      rcases simpExpr_letValue_bind_cases fuel a c m nm x b with
        ⟨_, _, _, hres⟩ | ⟨c1, m1, _, _, hres | ⟨hres, _⟩ | ⟨hres, _, _⟩⟩
      · rw [hres]; exact literalsBounded_simpExpr fuel _ c m h.2
      · rw [hres]; simp only [literalsBounded, Bool.and_eq_true]
        exact ⟨literalsBounded_simpExpr fuel a c m h.1, literalsBounded_simpExpr fuel _ c1 m1 h.2⟩
      · rw [hres]; exact literalsBounded_simpExpr fuel a c m h.1
      · rw [hres]; exact literalsBounded_simpExpr fuel _ c1 m1 h.2
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)]
      simp only [literalsBounded, Bool.and_eq_true]
      exact ⟨literalsBounded_simpExpr fuel a c m h.1, literalsBounded_simpExpr fuel _ _ _ h.2⟩
  | fuel, a, c, m, .matchValue s arms, h => by
    simp only [literalsBounded, Bool.and_eq_true] at h
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', _, _, _, _, armBody, rfl, _, hpick, _, _, hres⟩
    · rw [hres]; simp only [literalsBounded, Bool.and_eq_true]
      exact ⟨literalsBounded_simpExpr fuel a c m h.1, literalsBoundedArms_simpArms fuel a c m h.2⟩
    · rw [hres]
      obtain ⟨p, hmem, _⟩ := pickCtorArm_mem hpick
      exact literalsBounded_simpExpr fuel' _ c m (literalsBounded_mem_arms h.2 hmem)
termination_by fuel _ _ _ e _ => (fuel, sizeOf e)
decreasing_by
  all_goals try simp_wf
  all_goals try subst_vars
  all_goals try simp only [List.cons.sizeOf_spec]
  all_goals omega

theorem literalsBoundedList_simpExprList :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {xs : List Expr},
      literalsBoundedList xs = true → literalsBoundedList (simpExprList fuel a c m xs) = true
  | _, _, _, _, [], _ => by rw [simpExprList]; rfl
  | fuel, a, c, m, x :: xs, h => by
    simp only [simpExprList, literalsBoundedList, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_simpExpr fuel a c m h.1, literalsBoundedList_simpExprList fuel a c m h.2⟩
termination_by fuel _ _ _ xs _ => (fuel, sizeOf xs)

theorem literalsBoundedArms_simpArms :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {arms : List (Pat × Expr)},
      literalsBoundedArms arms = true → literalsBoundedArms (simpArms fuel a c m arms) = true
  | _, _, _, _, [], _ => by rw [simpArms]; rfl
  | fuel, a, c, m, (_, b) :: rest, h => by
    simp only [simpArms, literalsBoundedArms, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_simpExpr fuel _ _ _ h.1, literalsBoundedArms_simpArms fuel a c m h.2⟩
termination_by fuel _ _ _ arms _ => (fuel, sizeOf arms)

end

mutual

theorem noInlinableInBoundedCalls_simpExpr :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {e : Expr},
      noInlinableInBoundedCalls e = true →
      noInlinableInBoundedCalls (simpExpr fuel a c m e) = true
  | _, _, _, _, .literal _, _ | _, _, _, _, .var _, _ | _, _, _, _, .global _ _, _ => by rw [simpExpr]; rfl
  | _, _, _, _, .control _ _, h => by rw [simpExpr]; exact h
  | fuel, a, c, m, .tuple xs, h | fuel, a, c, m, .array xs, h
  | fuel, a, c, m, .construct _ _ _ xs, h | fuel, a, c, m, .constructAs _ _ _ xs, h
  | fuel, a, c, m, .record _ xs, h | fuel, a, c, m, .update _ xs, h
  | fuel, a, c, m, .builtin _ xs, h => by rw [simpExpr]; exact noInlinableInBoundedCallsList_simpExprList fuel a c m h
  | fuel, a, c, m, .repeat x _, h | fuel, a, c, m, .index x _, h | fuel, a, c, m, .slice x _ _, h
  | fuel, a, c, m, .member x _, h | fuel, a, c, m, .project x _, h | fuel, a, c, m, .store x, h
  | fuel, a, c, m, .load x, h | fuel, a, c, m, .hint _ x _, h | fuel, a, c, m, .neg x, h => by
    rw [simpExpr]; exact noInlinableInBoundedCalls_simpExpr fuel a c m (e := x) h
  | fuel, a, c, m, .binary _ l r, h => by
    simp only [simpExpr, noInlinableInBoundedCalls, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableInBoundedCalls_simpExpr fuel a c m h.1, noInlinableInBoundedCalls_simpExpr fuel a c m h.2⟩
  | fuel, a, c, m, .call nm targs xs, h => by
    have hxs' := noInlinableInBoundedCallsList_simpExprList fuel a c m (noInlinableInBoundedCalls_call_args h)
    rcases simpExpr_call_cases fuel a c m nm targs xs with
      hres | ⟨_, _, ⟨_, _, _, _, _, _, hres⟩ | ⟨x0, arg, inner, rfl, hx0, hmc, hres⟩⟩
    · rw [hres]
      cases targs with
      | none => exact hxs'
      | some ts =>
        cases ts with
        | cons _ _ => exact hxs'
        | nil =>
          cases xs with
          | nil => rw [simpExprList]; rfl
          | cons x0 rest =>
            cases rest with
            | cons x1 rest2 => rw [simpExprList, simpExprList] at hxs' ⊢; exact hxs'
            | nil =>
              rw [simpExprList, simpExprList]
              simp only [noInlinableInBoundedCalls] at h ⊢
              cases h1 : (nm == "u32_of_field" || nm == "Prog::u32_of_field" || nm == "UInt32::from_field") with
              | true =>
                rw [h1] at h; simp only [↓reduceIte] at h ⊢
                exact noInlinableCalls_simpExpr fuel a c m h
              | false =>
                rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                exact noInlinableInBoundedCalls_simpExpr fuel a c m h
    · rw [hres]; rfl
    · rw [hres]
      have hx0' : noInlinableInBoundedCalls (simpExpr fuel a c m x0) = true := by
        simpa [simpExprList, noInlinableInBoundedCallsList] using hxs'
      rw [hx0, matchCompactU32_inv hmc] at hx0'
      simpa [noInlinableInBoundedCalls] using hx0'
  | fuel, a, c, m, .letValue p x b, h => by
    simp only [noInlinableInBoundedCalls, Bool.and_eq_true] at h
    cases p with
    | bind nm =>
      rcases simpExpr_letValue_bind_cases fuel a c m nm x b with
        ⟨_, _, _, hres⟩ | ⟨c1, m1, _, _, hres | ⟨hres, _⟩ | ⟨hres, _, _⟩⟩
      · rw [hres]; exact noInlinableInBoundedCalls_simpExpr fuel _ c m h.2
      · rw [hres]; simp only [noInlinableInBoundedCalls, Bool.and_eq_true]
        exact ⟨noInlinableInBoundedCalls_simpExpr fuel a c m h.1, noInlinableInBoundedCalls_simpExpr fuel _ c1 m1 h.2⟩
      · rw [hres]; exact noInlinableInBoundedCalls_simpExpr fuel a c m h.1
      · rw [hres]; exact noInlinableInBoundedCalls_simpExpr fuel _ c1 m1 h.2
    | wildcard | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)]
      simp only [noInlinableInBoundedCalls, Bool.and_eq_true]
      exact ⟨noInlinableInBoundedCalls_simpExpr fuel a c m h.1, noInlinableInBoundedCalls_simpExpr fuel _ _ _ h.2⟩
  | fuel, a, c, m, .matchValue s arms, h => by
    simp only [noInlinableInBoundedCalls, Bool.and_eq_true] at h
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', _, _, _, _, armBody, rfl, _, hpick, _, _, hres⟩
    · rw [hres]; simp only [noInlinableInBoundedCalls, Bool.and_eq_true]
      exact ⟨noInlinableInBoundedCalls_simpExpr fuel a c m h.1, noInlinableInBoundedCallsArms_simpArms fuel a c m h.2⟩
    · rw [hres]
      obtain ⟨p, hmem, _⟩ := pickCtorArm_mem hpick
      exact noInlinableInBoundedCalls_simpExpr fuel' _ c m (noInlinableInBoundedCalls_mem_arms h.2 hmem)
termination_by fuel _ _ _ e _ => (fuel, sizeOf e)
decreasing_by
  all_goals try simp_wf
  all_goals try subst_vars
  all_goals try simp only [List.cons.sizeOf_spec]
  all_goals omega

theorem noInlinableInBoundedCallsList_simpExprList :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {xs : List Expr},
      noInlinableInBoundedCallsList xs = true →
      noInlinableInBoundedCallsList (simpExprList fuel a c m xs) = true
  | _, _, _, _, [], _ => by rw [simpExprList]; rfl
  | fuel, a, c, m, x :: xs, h => by
    simp only [simpExprList, noInlinableInBoundedCallsList, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableInBoundedCalls_simpExpr fuel a c m h.1, noInlinableInBoundedCallsList_simpExprList fuel a c m h.2⟩
termination_by fuel _ _ _ xs _ => (fuel, sizeOf xs)

theorem noInlinableInBoundedCallsArms_simpArms :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap) {arms : List (Pat × Expr)},
      noInlinableInBoundedCallsArms arms = true →
      noInlinableInBoundedCallsArms (simpArms fuel a c m arms) = true
  | _, _, _, _, [], _ => by rw [simpArms]; rfl
  | fuel, a, c, m, (_, b) :: rest, h => by
    simp only [simpArms, noInlinableInBoundedCallsArms, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableInBoundedCalls_simpExpr fuel _ _ _ h.1, noInlinableInBoundedCallsArms_simpArms fuel a c m h.2⟩
termination_by fuel _ _ _ arms _ => (fuel, sizeOf arms)

end

/-! ### Part 8C: Typing Preservation under `simpExpr` (`hasTy_simpExpr`) -/

/-- Typing invariant on `aliases`, `ctors`, `compacts` during `simpExpr`. -/
def AliasTyInv (aliases : AliasMap) (ΓOrig ΓOpt : TyEnv) (e : Expr) : Prop :=
  (∀ q ∈ aliases, hasBoundVar q.2 e = false) ∧
  (∀ x, hasFreeVar x e = true → ΓOrig.lookup x = ΓOpt.lookup (resolveAlias aliases x))

def AliasTyInvList (aliases : AliasMap) (ΓOrig ΓOpt : TyEnv) (xs : List Expr) : Prop :=
  (∀ q ∈ aliases, hasBoundVarList q.2 xs = false) ∧
  (∀ x, hasFreeVarList x xs = true → ΓOrig.lookup x = ΓOpt.lookup (resolveAlias aliases x))

def AliasTyInvArms (aliases : AliasMap) (ΓOrig ΓOpt : TyEnv) (arms : List (Pat × Expr)) : Prop :=
  (∀ q ∈ aliases, hasBoundVarArms q.2 arms = false) ∧
  (∀ x, hasFreeVarArms x arms = true → ΓOrig.lookup x = ΓOpt.lookup (resolveAlias aliases x))

def CtorTyInv (ctors : CtorMap) (enums : List Aiur.Generic.EnumDecl) (ΓOpt : TyEnv) : Prop :=
  ∀ v en nm fvs, (v, (en, nm, fvs)) ∈ ctors →
    ΓOpt.lookup v = some (.named en []) ∧
    ∃ fts, findCtorFields enums en nm = some fts ∧
      List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts

def CompactTyInv (compacts : AliasMap) (ΓOpt : TyEnv) : Prop :=
  ∀ t u, (t, u) ∈ compacts → ΓOpt.lookup u = some u32Ty

private theorem ctorTyInv_shadow {ctors : CtorMap} {enums : List Aiur.Generic.EnumDecl}
    {ΓOpt Δ : TyEnv} {bs : List String} {a : AliasMap} {m : AliasMap}
    (hc : CtorTyInv ctors enums ΓOpt) (hdom : Δ.map Prod.fst = bs) :
    CtorTyInv (shadowMaps bs a ctors m).2.1 enums (Δ ++ ΓOpt) := by
  intro v en nm fvs hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hfilt
  have hvNot : v ∉ bs := fun hm => by
    have := List.contains_iff_mem.mpr hm; rw [this] at hfilt; cases hfilt.1
  obtain ⟨hvTy, fts, hctor, hall⟩ := hc v en nm fvs hmemOrig
  refine ⟨by rw [lookup_append_of_not_mem_poly (hdom ▸ hvNot)]; exact hvTy, fts, hctor, ?_⟩
  have hnotAll : ∀ fv ∈ fvs, fv ∉ bs := fun fv hfv hm => by
    have h1 := hfilt.2 fv hfv
    have h2 := List.contains_iff_mem.mpr hm
    rw [h2] at h1; cases h1
  clear hfilt hmem hmemOrig hvNot hvTy hctor hc
  induction hall with
  | nil => exact .nil
  | @cons fv ft fvs' fts' hfv _ ih =>
    refine .cons ?_ (ih fun u hu => hnotAll u (List.mem_cons_of_mem _ hu))
    rw [lookup_append_of_not_mem_poly (hdom ▸ hnotAll fv List.mem_cons_self)]
    exact hfv

private theorem compactTyInv_shadow {compacts : AliasMap} {ΓOpt Δ : TyEnv}
    {bs : List String} {a : AliasMap} {c : CtorMap}
    (hm : CompactTyInv compacts ΓOpt) (hdom : Δ.map Prod.fst = bs) :
    CompactTyInv (shadowMaps bs a c compacts).2.2 (Δ ++ ΓOpt) := by
  intro t u hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilt
  have huNot : u ∉ bs := fun h => by
    have := List.contains_iff_mem.mpr h; rw [this] at hfilt; cases hfilt.2
  rw [lookup_append_of_not_mem_poly (hdom ▸ huNot)]
  exact hm t u hmemOrig

private theorem aliasTyInv_shadow {aliases : AliasMap} {ctors : CtorMap} {compacts : AliasMap}
    {ΓOrig ΓOpt Δ : TyEnv} {p : Pat} {b : Expr}
    (hdom : Δ.map Prod.fst = patBoundVars p)
    (hno2 : ∀ q ∈ aliases, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false)
    (hfree : ∀ x, x ∉ patBoundVars p → hasFreeVar x b = true →
      ΓOrig.lookup x = ΓOpt.lookup (resolveAlias aliases x)) :
    AliasTyInv (shadowMaps (patBoundVars p) aliases ctors compacts).1 (Δ ++ ΓOrig) (Δ ++ ΓOpt) b := by
  refine ⟨fun q hq => (hno2 q (List.mem_filter.mp hq).1).2, fun x hfx => ?_⟩
  rw [resolveAlias_shadowMaps (patBoundVars p) aliases ctors compacts (fun q hq => (hno2 q hq).1)]
  by_cases hx : x ∈ patBoundVars p
  · simp only [hx, ↓reduceIte]
    rw [lookup_append_of_mem_poly (hdom ▸ hx), lookup_append_of_mem_poly (hdom ▸ hx)]
  · simp only [hx, ↓reduceIte]
    have hrNot : resolveAlias aliases x ∉ patBoundVars p := by
      unfold resolveAlias
      cases hl : aliases.lookup x with
      | none => exact hx
      | some y => exact (hno2 (x, y) (mem_of_lookup_eq_some hl)).1
    rw [lookup_append_of_not_mem_poly (hdom ▸ hx), lookup_append_of_not_mem_poly (hdom ▸ hrNot)]
    exact hfree x hx hfx

private theorem hasTyList_map_var_inv {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {Γ : TyEnv} :
    ∀ {fvs : List String} {fts : List Lower.Ty},
      HasTyList sigs enums Γ (fvs.map Aiur.Generic.Expr.var) fts →
      List.Forall₂ (fun fv ft => Γ.lookup fv = some ft) fvs fts
  | [], _, .nil => .nil
  | _ :: _, _, .cons (.var hl) tl => .cons hl (hasTyList_map_var_inv tl)

private theorem hasTy_compactU32_inv {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {e inner : Expr} {t : Lower.Ty}
    (hmc : matchCompactU32 e = some inner)
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t) :
    t = .field ∧ HasTy (fnSigsOfExt enums extra fns) enums Γ inner u32Ty := by
  rw [matchCompactU32_inv hmc] at hty
  cases hty with | call hsig1 items1 =>
  cases items1 with | cons hcmp items1' =>
  cases items1'
  rw [show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
      fnSigsOfExt_lib fns rfl] at hsig1
  injection hsig1 with hsig1; cases hsig1
  cases hcmp with | call hsig2 items2 =>
  cases items2 with | cons hinner items2' =>
  cases items2'
  rw [show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
      fnSigsOfExt_lib fns rfl] at hsig2
  injection hsig2 with hsig2; cases hsig2
  exact ⟨rfl, hinner⟩

private theorem patListHasTy_matchCtorPats {enums : List Aiur.Generic.EnumDecl} {ΓOpt : TyEnv} :
    ∀ {pats : List Pat} {fts : List Lower.Ty} {Δ : TyEnv} {fvs : List String} {binds : AliasMap},
      PatListHasTy enums pats fts Δ →
      matchCtorPats pats fvs = some binds →
      List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts →
      Δ.map Prod.fst = binds.map Prod.fst ∧
      (∀ v, (binds.lookup v).isSome →
        ∃ fv, binds.lookup v = some fv ∧ Δ.lookup v = ΓOpt.lookup fv)
  | [], _, _, [], _, .nil, hm, .nil => by
    simp only [matchCtorPats, Option.some.injEq] at hm; subst hm
    exact ⟨rfl, fun _ h => by simp at h⟩
  | .bind v :: ps, ft :: fts, _, fv :: fvs, binds, .cons .bind tl, hm, .cons hfv hrest => by
    simp only [matchCtorPats] at hm
    cases hr : matchCtorPats ps fvs with
    | none => rw [hr] at hm; cases hm
    | some bs =>
      rw [hr] at hm; simp only [Option.map_some, Option.some.injEq] at hm; subst hm
      obtain ⟨hdom, hlook⟩ := patListHasTy_matchCtorPats tl hr hrest
      refine ⟨by simp [hdom], fun x hx => ?_⟩
      by_cases hxv : x = v
      · subst hxv; exact ⟨fv, by simp [List.lookup], by simp [hfv]⟩
      · simp only [List.lookup, beq_false_of_ne hxv] at hx ⊢
        obtain ⟨fv0, hlk, heq⟩ := hlook x hx
        exact ⟨fv0, hlk, by simp [List.lookup, beq_false_of_ne hxv, heq]⟩
  | .wildcard :: ps, ft :: fts, _, fv :: fvs, binds, .cons .wildcard tl, hm, .cons _ hrest => by
    simp only [matchCtorPats] at hm
    obtain ⟨hdom, hlook⟩ := patListHasTy_matchCtorPats tl hm hrest
    exact ⟨by simpa using hdom, hlook⟩
  | .literal _ :: _, _, _, _, _, _, hm, _ | .tuple _ :: _, _, _, _, _, _, hm, _
  | .array _ :: _, _, _, _, _, _, hm, _ | .construct _ _ _ :: _, _, _, _, _, _, hm, _
  | .global _ _ :: _, _, _, _, _, _, hm, _ | .load _ :: _, _, _, _, _, _, hm, _
  | .orElse _ _ _ :: _, _, _, _, _, _, hm, _ | .repeat _ _ :: _, _, _, _, _, _, hm, _
  | .record _ _ :: _, _, _, _, _, _, hm, _ | .constructAs _ _ _ _ :: _, _, _, _, _, _, hm, _ => by
    simp [matchCtorPats] at hm

private theorem hasTy_drop_bind_fnSigs {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {v : String} {tv tb : Lower.Ty} {b : Expr}
    (hb : HasTy sigs enums ((v, tv) :: Γ) b tb) (hnot : hasFreeVar v b = false) :
    HasTy sigs enums Γ b tb := by
  refine hasTy_envAgree hb fun x hx => ?_
  have hne : x ≠ v := by intro heq; subst heq; rw [hnot] at hx; cases hx
  simp [List.lookup, beq_false_of_ne hne]

private theorem not_mem_map_fst_of_lookup_none {α : Type} {z : String} :
    ∀ {xs : List (String × α)}, xs.lookup z = none → z ∉ xs.map Prod.fst
  | [], _, hm => by cases hm
  | (k, _) :: tl, hnone, hm => by
    simp only [List.lookup] at hnone
    by_cases hzk : z = k
    · subst hzk; simp at hnone
    · simp only [beq_false_of_ne hzk] at hnone
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with rfl | htl
      · exact hzk rfl
      · exact not_mem_map_fst_of_lookup_none hnone htl

mutual

/-- Typing preservation for `simpExpr`! -/
theorem hasTy_simpExpr {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
      {ΓOrig ΓOpt : TyEnv} {e : Expr} {t : Lower.Ty},
      AliasTyInv a ΓOrig ΓOpt e →
      CtorTyInv c enums ΓOpt →
      CompactTyInv m ΓOpt →
      HasTy (fnSigsOfExt enums extra fns) enums ΓOrig e t →
      HasTy (fnSigsOfExt enums extra fns) enums ΓOpt (simpExpr fuel a c m e) t
  | _, _, _, _, _, _, _, _, _, _, _, .literal => by rw [simpExpr]; exact .literal
  | _, a, _, _, _, _, .var x, _, ha, _, _, .var hl => by
    simp only [simpExpr]
    exact .var (by rw [← ha.2 x (by simp [hasFreeVar])]; exact hl)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .tuple items => by
    rw [simpExpr]; exact .tuple (hasTyList_simpExprList hSigs fuel a c m ha hc hm items)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .array hlen items => by
    rw [simpExpr]
    exact .array (by rw [simpExprList_length]; exact hlen) (hasTyList_simpExprList hSigs fuel a c m ha hc hm items)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .repeat hx => by
    rw [simpExpr]; exact .repeat (hasTy_simpExpr hSigs fuel a c m ha hc hm hx)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .index hx => by
    rw [simpExpr]; exact .index (hasTy_simpExpr hSigs fuel a c m ha hc hm hx)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .project hx hget => by
    rw [simpExpr]; exact .project (hasTy_simpExpr hSigs fuel a c m ha hc hm hx) hget
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .slice hnot hx => by
    rw [simpExpr]; exact .slice hnot (hasTy_simpExpr hSigs fuel a c m ha hc hm hx)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .construct h1 h2 h3 h4 hctor items => by
    rw [simpExpr]; exact .construct h1 h2 h3 h4 hctor (hasTyList_simpExprList hSigs fuel a c m ha hc hm items)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .builtin items => by
    rw [simpExpr]; exact .builtin (hasTyList_simpExprList hSigs fuel a c m ha hc hm items)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .store hx => by
    rw [simpExpr]; exact .store (hasTy_simpExpr hSigs fuel a c m ha hc hm hx)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .load hx => by
    rw [simpExpr]; exact .load (hasTy_simpExpr hSigs fuel a c m ha hc hm hx)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .hint hfo hx => by
    rw [simpExpr]; exact .hint hfo (hasTy_simpExpr hSigs fuel a c m ha hc hm hx)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .neg hx => by
    rw [simpExpr]; exact .neg (hasTy_simpExpr hSigs fuel a c m ha hc hm hx)
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .binary hl hr => by
    rw [simpExpr]
    exact .binary
      (hasTy_simpExpr hSigs fuel a c m
        ⟨fun q hq => by have := ha.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
         fun x hx => ha.2 x (by simp [hasFreeVar, hx])⟩ hc hm hl)
      (hasTy_simpExpr hSigs fuel a c m
        ⟨fun q hq => by have := ha.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
         fun x hx => ha.2 x (by simp [hasFreeVar, hx])⟩ hc hm hr)
  | fuel, a, c, m, _, _, .call nm (some []) xs, t, ha, hc, hm, .call hsig items => by
    have hxs' := hasTyList_simpExprList hSigs fuel a c m ha hc hm items
    rcases simpExpr_call_cases fuel a c m nm (some []) xs with
      hres | ⟨hnm, _, ⟨x0, tvar, u, rfl, _, hlk, hres⟩ | ⟨x0, arg, inner, rfl, hx0, hmc, hres⟩⟩
    · rw [hres]; exact .call hsig hxs'
    · rw [hres]
      have ht : t = u32Ty := by
        rcases hnm with rfl | rfl
        · rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl] at hsig
          exact (hSigs.1 _ _ hsig).2
        · rw [show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl,
              fnSigsOfExt_lib fns rfl] at hsig
          injection hsig with hsig; cases hsig; rfl
      subst ht
      exact .var (hm tvar u (mem_of_lookup_eq_some hlk))
    · rw [hres]
      have ht : t = u32Ty := by
        rcases hnm with rfl | rfl
        · rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl] at hsig
          exact (hSigs.1 _ _ hsig).2
        · rw [show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl,
              fnSigsOfExt_lib fns rfl] at hsig
          injection hsig with hsig; cases hsig; rfl
      subst ht
      simp only [simpExprList] at hxs'
      cases hxs' with | cons harg _ =>
      rw [hx0] at harg
      exact (hasTy_compactU32_inv hmc harg).2
  | fuel, a, c, m, ΓOrig, ΓOpt, .letValue p x b, tb, ha, hc, hm, .letValue (tx := tx) (Δ := Δ) hx hp hb => by
    have haX : AliasTyInv a ΓOrig ΓOpt x :=
      ⟨fun q hq => by have := ha.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1.2,
       fun z hz => ha.2 z (by simp [hasFreeVar, hz])⟩
    have hx' := hasTy_simpExpr hSigs fuel a c m haX hc hm hx
    have hno2 : ∀ q ∈ a, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false := by
      intro q hq
      have h0 := ha.1 q hq
      simp only [hasBoundVar, Bool.or_eq_false_iff] at h0
      exact ⟨(fun hmem => by have := List.contains_iff_mem.mpr hmem; rw [this] at h0; cases h0.1.1), h0.2⟩
    have hfreeB : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
        ΓOrig.lookup z = ΓOpt.lookup (resolveAlias a z) :=
      fun z hnot hfz => ha.2 z (by simp [hasFreeVar, hnot, hfz])
    have haB0 := aliasTyInv_shadow (ctors := c) (compacts := m) hp.dom_eq hno2 hfreeB
    have hc0 := ctorTyInv_shadow (a := a) (m := m) hc hp.dom_eq
    have hm0 := compactTyInv_shadow (a := a) (c := c) hm hp.dom_eq
    cases p with
    | bind v =>
      cases hp
      rcases simpExpr_letValue_bind_cases fuel a c m v x b with
        ⟨y, hy, hbvY, hres⟩ | ⟨c1, m1, hc1, hm1, hres⟩
      · rw [hres]
        rw [hy] at hx'
        cases hx' with | var hΓy =>
        refine hasTy_simpExpr hSigs fuel _ c m ?_ hc hm hb
        refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | htl
          · exact hbvY
          · exact (hno2 q (List.mem_filter.mp htl).1).2
        · rw [resolveAlias_cons_filter]
          by_cases hzv : z = v
          · subst hzv; simp [hΓy]
          · simp only [hzv, ↓reduceIte, List.cons_append, List.nil_append, List.lookup, beq_false_of_ne hzv]
            exact hfreeB z (by simp [patBoundVars, hzv]) hfz
      · have hc1' : CtorTyInv c1 enums ((v, tx) :: ΓOpt) := by
          rcases hc1 with rfl | ⟨ty, nm, args, fvs, hxeq, hav, hvNot, rfl⟩
          · exact hc0
          · intro w en' nm' fvs' hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, hinfo⟩ := Prod.mk.inj heq
              obtain ⟨rfl, rfl, rfl⟩ := hinfo
              rw [hxeq, allVarNames_inv hav] at hx'
              cases hx' with | construct _ _ _ _ hctor items =>
              refine ⟨by simp [List.lookup], _, hctor, ?_⟩
              have hall := hasTyList_map_var_inv items
              clear items hxeq hav hres hmem heq hctor
              induction hall with
              | nil => exact .nil
              | @cons fv ft fvs1 fts1 hfv _ ih =>
                simp only [List.mem_cons, not_or] at hvNot
                exact .cons (by simp [List.lookup, beq_false_of_ne (Ne.symm hvNot.1), hfv]) (ih hvNot.2)
            · exact hc0 w en' nm' fvs' htl
        have hm1' : CompactTyInv m1 ((v, tx) :: ΓOpt) := by
          rcases hm1 with rfl | ⟨u, hmc, huv, rfl⟩
          · exact hm0
          · intro tvar uvar hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              obtain ⟨_, huTy⟩ := hasTy_compactU32_inv hmc hx'
              cases huTy with | var hΓu =>
              simp [List.lookup, beq_false_of_ne huv, hΓu]
            · exact hm0 tvar uvar htl
        have hb' := hasTy_simpExpr hSigs fuel _ c1 m1 haB0 hc1' hm1' hb
        rcases hres with hres | ⟨hres, hbeq⟩ | ⟨hres, _, hnotFree⟩
        · rw [hres]; exact .letValue hx' .bind hb'
        · rw [hres]
          dsimp only [shadowMaps, patBoundVars] at hb'
          rw [hbeq] at hb'; cases hb' with | var hlv =>
          simp only [List.cons_append, List.nil_append, List.lookup, beq_self_eq_true, Option.some.injEq] at hlv
          subst hlv; exact hx'
        · rw [hres]; exact hasTy_drop_bind_fnSigs hb' hnotFree
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)]
      exact .letValue hx' hp (hasTy_simpExpr hSigs fuel _ _ _ haB0 hc0 hm0 hb)
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | fuel, a, c, m, ΓOrig, ΓOpt, .matchValue s arms, tb, ha, hc, hm, .matchValue (ts := ts) hs harms => by
    have haS : AliasTyInv a ΓOrig ΓOpt s :=
      ⟨fun q hq => by have := ha.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun z hz => ha.2 z (by simp [hasFreeVar, hz])⟩
    have haArms : AliasTyInvArms a ΓOrig ΓOpt arms :=
      ⟨fun q hq => by have := ha.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun z hz => ha.2 z (by simp [hasFreeVar, hz])⟩
    have hs' := hasTy_simpExpr hSigs fuel a c m haS hc hm hs
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', enumTy, nm, fvs, binds, armBody, rfl, hsrc, hpick, _, hbvBinds, hres⟩
    · rw [hres]; exact .matchValue hs' (hasTyArms_simpArms hSigs fuel a c m haArms hc hm harms)
    · rw [hres]
      have hknown : ts = .named enumTy [] ∧
          ∃ fts, findCtorFields enums enumTy nm = some fts ∧
            List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts := by
        rcases hsrc with ⟨v, hscEq, hlk⟩ | ⟨args, hscEq, hav⟩
        · rw [hscEq] at hs'; cases hs' with | var hΓv =>
          obtain ⟨hvTy, fts, hctor, hall⟩ := hc v enumTy nm fvs (mem_of_lookup_eq_some hlk)
          rw [hΓv, Option.some.injEq] at hvTy
          exact ⟨hvTy, fts, hctor, hall⟩
        · rw [hscEq, allVarNames_inv hav] at hs'
          cases hs' with | construct _ _ _ _ hctor items =>
          exact ⟨rfl, _, hctor, hasTyList_map_var_inv items⟩
      obtain ⟨rfl, fts, hctor, hfvTys⟩ := hknown
      obtain ⟨p, hmem, hcase⟩ := pickCtorArm_mem hpick
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have harmFree : ∀ z, z ∉ patBoundVars p → hasFreeVar z armBody = true →
          hasFreeVarArms z arms = true := by
        clear hres hpick hfvTys hs' hs haS ha haArms harms
        intro z hnot hfz
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases hd with ⟨p0, b0⟩
          simp only [hasFreeVarArms, Bool.or_eq_true]
          rcases List.mem_cons.mp hmem with heq | htl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl (by simp [hnot, hfz])
          · exact Or.inr (ih htl)
      have harmBound : ∀ q ∈ a, hasBoundVar q.2 armBody = false := by
        intro q hq
        cases hbb : hasBoundVar q.2 armBody with
        | false => rfl
        | true =>
          have h0 := haArms.1 q hq
          rw [hasBoundVarArms_of_mem hmem hbb] at h0
          cases h0
      rcases hcase with ⟨rfl, rfl⟩ | ⟨pats, rfl, _, hmp⟩
      · cases hp
        refine hasTy_simpExpr hSigs fuel' _ c m ?_ hc hm hb
        refine ⟨fun q hq => harmBound q (List.mem_filter.mp hq).1, fun z hfz => ?_⟩
        rw [resolveAlias_append_filter]; simp only [List.lookup]
        exact haArms.2 z (harmFree z (by simp [patBoundVars]) hfz)
      · cases hp with | construct _ hctor' pitems =>
        rw [hctor] at hctor'; simp only [Option.some.injEq] at hctor'; subst hctor'
        obtain ⟨hdomB, hlookB⟩ := patListHasTy_matchCtorPats pitems hmp hfvTys
        refine hasTy_simpExpr hSigs fuel' _ c m ?_ hc hm hb
        refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
        · rcases List.mem_append.mp hq with h1 | h2
          · exact hbvBinds q h1
          · exact harmBound q (List.mem_filter.mp h2).1
        · rw [resolveAlias_append_filter]
          cases hlb : binds.lookup z with
          | some fv =>
            have hzMem : z ∈ Δ.map Prod.fst := by
              rw [hdomB]; exact List.mem_map.mpr ⟨(z, fv), mem_of_lookup_eq_some hlb, rfl⟩
            obtain ⟨fv', hlb', hΔeq⟩ := hlookB z (by simp [hlb])
            rw [hlb, Option.some.injEq] at hlb'; subst hlb'
            rw [lookup_append_of_mem_poly hzMem, hΔeq]
          | none =>
            have hzNotB : z ∉ binds.map Prod.fst := not_mem_map_fst_of_lookup_none hlb
            have hzNotΔ : z ∉ Δ.map Prod.fst := by rw [hdomB]; exact hzNotB
            have hzNotP : z ∉ patBoundVars (.construct (.named enumTy []) nm pats) := by
              simp only [patBoundVars]; rw [← pitems.dom_eq]; exact hzNotΔ
            rw [lookup_append_of_not_mem_poly hzNotΔ]
            exact haArms.2 z (harmFree z hzNotP hfz)
termination_by fuel _ _ _ _ _ e _ _ _ _ _ => (fuel, sizeOf e)
decreasing_by
  all_goals try simp_wf
  all_goals try subst_vars
  all_goals omega

theorem hasTyList_simpExprList {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
      {ΓOrig ΓOpt : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      AliasTyInvList a ΓOrig ΓOpt xs →
      CtorTyInv c enums ΓOpt →
      CompactTyInv m ΓOpt →
      HasTyList (fnSigsOfExt enums extra fns) enums ΓOrig xs ts →
      HasTyList (fnSigsOfExt enums extra fns) enums ΓOpt (simpExprList fuel a c m xs) ts
  | _, _, _, _, _, _, _, _, _, _, _, .nil => by rw [simpExprList]; exact .nil
  | fuel, a, c, m, _, _, _, _, ha, hc, hm, .cons hd tl => by
    rw [simpExprList]
    exact .cons
      (hasTy_simpExpr hSigs fuel a c m
        ⟨fun q hq => by have := ha.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.1,
         fun x hx => ha.2 x (by simp [hasFreeVarList, hx])⟩ hc hm hd)
      (hasTyList_simpExprList hSigs fuel a c m
        ⟨fun q hq => by have := ha.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.2,
         fun x hx => ha.2 x (by simp [hasFreeVarList, hx])⟩ hc hm tl)
termination_by fuel _ _ _ _ _ xs _ _ _ _ _ => (fuel, sizeOf xs)

theorem hasTyArms_simpArms {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
      {ΓOrig ΓOpt : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      AliasTyInvArms a ΓOrig ΓOpt arms →
      CtorTyInv c enums ΓOpt →
      CompactTyInv m ΓOpt →
      HasTyArms (fnSigsOfExt enums extra fns) enums ΓOrig ts arms tb →
      HasTyArms (fnSigsOfExt enums extra fns) enums ΓOpt ts (simpArms fuel a c m arms) tb
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil => by rw [simpArms]; exact .nil
  | fuel, a, c, m, ΓOrig, ΓOpt, _, _, (p, b) :: rest, ha, hc, hm, .cons hp hb tl => by
    have hno2 : ∀ q ∈ a, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false := by
      intro q hq
      have h0 := ha.1 q hq
      simp only [hasBoundVarArms, Bool.or_eq_false_iff] at h0
      exact ⟨(fun hmem => by have := List.contains_iff_mem.mpr hmem; rw [this] at h0; cases h0.1.1), h0.1.2⟩
    have hfreeB : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
        ΓOrig.lookup z = ΓOpt.lookup (resolveAlias a z) :=
      fun z hnot hfz => ha.2 z (by simp [hasFreeVarArms, hnot, hfz])
    have haB := aliasTyInv_shadow (ctors := c) (compacts := m) hp.dom_eq hno2 hfreeB
    have hc0 := ctorTyInv_shadow (a := a) (m := m) hc hp.dom_eq
    have hm0 := compactTyInv_shadow (a := a) (c := c) hm hp.dom_eq
    have haRest : AliasTyInvArms a ΓOrig ΓOpt rest :=
      ⟨fun q hq => by have := ha.1 q hq; simp only [hasBoundVarArms, Bool.or_eq_false_iff] at this; exact this.2,
       fun z hz => ha.2 z (by simp [hasFreeVarArms, hz])⟩
    rw [simpArms]
    exact .cons hp (hasTy_simpExpr hSigs fuel _ _ _ haB hc0 hm0 hb)
      (hasTyArms_simpArms hSigs fuel a c m haRest hc hm tl)
termination_by fuel _ _ _ _ _ _ _ arms _ _ _ _ => (fuel, sizeOf arms)

end

/-! ### Part 8D: Runtime Invariants, `isPureCtorOrVar`, `selectArm_of_pickCtorArm`, & `evalExpr_simpExpr_backward` -/

section SimpExprEval

variable {F : Type} [Field F] [DecidableEq F]

def AliasLocInv (aliases : AliasMap) (locOrig locOpt : Environment F Nat) (e : Expr) : Prop :=
  (∀ q ∈ aliases, hasBoundVar q.2 e = false) ∧
  (∀ x, hasFreeVar x e = true →
    (locOrig.find? (·.1 == x)).map Prod.snd =
    (locOpt.find? (·.1 == resolveAlias aliases x)).map Prod.snd)

def AliasLocInvList (aliases : AliasMap) (locOrig locOpt : Environment F Nat) (xs : List Expr) : Prop :=
  (∀ q ∈ aliases, hasBoundVarList q.2 xs = false) ∧
  (∀ x, hasFreeVarList x xs = true →
    (locOrig.find? (·.1 == x)).map Prod.snd =
    (locOpt.find? (·.1 == resolveAlias aliases x)).map Prod.snd)

def AliasLocInvArms (aliases : AliasMap) (locOrig locOpt : Environment F Nat) (arms : List (Pat × Expr)) : Prop :=
  (∀ q ∈ aliases, hasBoundVarArms q.2 arms = false) ∧
  (∀ x, hasFreeVarArms x arms = true →
    (locOrig.find? (·.1 == x)).map Prod.snd =
    (locOpt.find? (·.1 == resolveAlias aliases x)).map Prod.snd)

def CtorLocInv (ctors : CtorMap) (locOpt : Environment F Nat) : Prop :=
  ∀ v en nm fvs, (v, (en, nm, fvs)) ∈ ctors →
    ∃ vs, locOpt.find? (·.1 == v) = some (v, .construct (qualifyName en) nm vs) ∧
      List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs

def CompactLocInv (compacts : AliasMap) (locOpt : Environment F Nat) : Prop :=
  ∀ t u, (t, u) ∈ compacts →
    ∃ n w, locOpt.find? (·.1 == u) = some (u, w) ∧ isU32Val n w ∧
      locOpt.find? (·.1 == t) = some (t, .field (n : F))

omit [Field F] [DecidableEq F] in
private theorem ctorLocInv_shadow {ctors : CtorMap} {locOpt bsEnv : Environment F Nat}
    {bs : List String} {a : AliasMap} {m : AliasMap}
    (hc : CtorLocInv ctors locOpt) (hdom : bsEnv.map Prod.fst = bs) :
    CtorLocInv (shadowMaps bs a ctors m).2.1 (bsEnv ++ locOpt) := by
  intro v en nm fvs hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hfilt
  have hvNot : v ∉ bs := fun hm => by
    have := List.contains_iff_mem.mpr hm; rw [this] at hfilt; cases hfilt.1
  obtain ⟨vs, hvLoc, hall⟩ := hc v en nm fvs hmemOrig
  refine ⟨vs, by rw [find?_append_of_not_mem_poly (hdom ▸ hvNot)]; exact hvLoc, ?_⟩
  have hnotAll : ∀ fv ∈ fvs, fv ∉ bs := fun fv hfv hm => by
    have h1 := hfilt.2 fv hfv; have := List.contains_iff_mem.mpr hm; rw [this] at h1; cases h1
  clear hfilt hmem hmemOrig hvLoc hvNot hc
  induction hall with
  | nil => exact .nil
  | @cons fv val fvs1 vs1 hfv _ ih =>
    refine .cons ?_ (ih fun x hx => hnotAll x (List.mem_cons_of_mem _ hx))
    rw [find?_append_of_not_mem_poly (hdom ▸ hnotAll fv List.mem_cons_self)]; exact hfv

omit [DecidableEq F] in
private theorem compactLocInv_shadow {compacts : AliasMap} {locOpt bsEnv : Environment F Nat}
    {bs : List String} {a : AliasMap} {c : CtorMap}
    (hm : CompactLocInv compacts locOpt) (hdom : bsEnv.map Prod.fst = bs) :
    CompactLocInv (shadowMaps bs a c compacts).2.2 (bsEnv ++ locOpt) := by
  intro t u hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilt
  have htNot : t ∉ bs := fun h => by
    have := List.contains_iff_mem.mpr h; rw [this] at hfilt; cases hfilt.1
  have huNot : u ∉ bs := fun h => by
    have := List.contains_iff_mem.mpr h; rw [this] at hfilt; cases hfilt.2
  obtain ⟨n, w, huLoc, hw, htLoc⟩ := hm t u hmemOrig
  exact ⟨n, w, by rw [find?_append_of_not_mem_poly (hdom ▸ huNot)]; exact huLoc, hw,
    by rw [find?_append_of_not_mem_poly (hdom ▸ htNot)]; exact htLoc⟩

omit [Field F] [DecidableEq F] in
private theorem aliasLocInv_shadow {aliases : AliasMap} {ctors : CtorMap} {compacts : AliasMap}
    {locOrig locOpt bsEnv : Environment F Nat} {p : Pat} {b : Expr}
    (hdom : bsEnv.map Prod.fst = patBoundVars p)
    (hno2 : ∀ q ∈ aliases, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false)
    (hfree : ∀ x, x ∉ patBoundVars p → hasFreeVar x b = true →
      (locOrig.find? (·.1 == x)).map Prod.snd = (locOpt.find? (·.1 == resolveAlias aliases x)).map Prod.snd) :
    AliasLocInv (shadowMaps (patBoundVars p) aliases ctors compacts).1 (bsEnv ++ locOrig) (bsEnv ++ locOpt) b := by
  refine ⟨fun q hq => (hno2 q (List.mem_filter.mp hq).1).2, fun x hfx => ?_⟩
  rw [resolveAlias_shadowMaps (patBoundVars p) aliases ctors compacts (fun q hq => (hno2 q hq).1)]
  by_cases hx : x ∈ patBoundVars p
  · simp only [hx, ↓reduceIte]
    rw [find?_append_of_mem_poly (hdom ▸ hx), find?_append_of_mem_poly (hdom ▸ hx)]
  · simp only [hx, ↓reduceIte]
    have hrNot : resolveAlias aliases x ∉ patBoundVars p := by
      unfold resolveAlias
      cases hl : aliases.lookup x with
      | none => exact hx
      | some y => exact (hno2 (x, y) (mem_of_lookup_eq_some hl)).1
    rw [find?_append_of_not_mem_poly (hdom ▸ hx), find?_append_of_not_mem_poly (hdom ▸ hrNot)]
    exact hfree x hx hfx

private theorem evalArgs_pureVarsOrLits {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {ΓOpt : TyEnv} {locOpt : Environment F Nat} {h : Heap F}
    (henv : EnvOk enums h h.length ΓOpt locOpt) :
    ∀ {ys : List Expr} {ts : List Lower.Ty},
      (∀ y ∈ ys, (match y with | .var _ | .literal _ => true | _ => false) = true) →
      HasTyList (fnSigsOfExt enums extra fns) enums ΓOpt ys ts →
      ∃ vs, EvalArgs world [] locOpt (ys.map (qualifyExprF F)) h vs h
  | [], _, _, .nil => ⟨[], .nil⟩
  | y :: rest, ty :: ts', hall, .cons hy hrest => by
    have hyP := hall y List.mem_cons_self
    obtain ⟨vs, evRest⟩ := evalArgs_pureVarsOrLits henv (fun z hz => hall z (List.mem_cons_of_mem _ hz)) hrest
    cases y with
    | var u =>
      cases hy with | var hΓu =>
      obtain ⟨v, hfound, _⟩ := henv u ty hΓu
      exact ⟨v :: vs, .cons (by rw [qualifyExprF_var]; exact .var hfound) evRest⟩
    | literal n =>
      exact ⟨.field (n : F) :: vs, .cons (by rw [qualifyExprF_literal]; exact .literal) evRest⟩
    | _ => simp at hyP

/-- Constructive evaluation for any pure expression accepted by `isPureCtorOrVar`! -/
theorem evalExpr_isPureCtorOrVar {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} (spec : U32WorldSpec world) {ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {x : Expr} {tx : Lower.Ty} (h : Heap F)
    (hpure : isPureCtorOrVar x = true)
    (hty : HasTy (fnSigsOfExt enums extra fns) enums ΓOpt x tx)
    (henv : EnvOk enums h h.length ΓOpt locOpt) :
    ∃ v, EvalExpr world [] locOpt (qualifyExprF F x) h v h := by
  cases x with
  | var u =>
    cases hty with | var hΓu =>
    obtain ⟨v, hfound, _⟩ := henv u tx hΓu
    exact ⟨v, by rw [qualifyExprF_var]; exact .var hfound⟩
  | literal n =>
    exact ⟨.field (n : F), by rw [qualifyExprF_literal]; exact .literal⟩
  | construct en targs nm xs =>
    cases hty with | construct _ _ _ _ _ items =>
    simp only [isPureCtorOrVar, List.all_eq_true] at hpure
    obtain ⟨vs, evArgs⟩ := evalArgs_pureVarsOrLits henv hpure items
    refine ⟨.construct (qualifyName en) nm vs, ?_⟩
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    rw [map_qualifyExprF]
    exact .construct evArgs
  | call nm targs xs =>
    simp only [isPureCtorOrVar] at hpure
    cases hmc : matchCompactU32 (.call nm targs xs) with
    | none => rw [hmc] at hpure; cases hpure
    | some inner =>
      cases inner with
      | var u =>
        obtain ⟨_, huTy⟩ := hasTy_compactU32_inv hmc hty
        cases huTy with | var hΓu =>
        obtain ⟨w, hfound, hokW⟩ := henv u u32Ty hΓu
        obtain ⟨n, hn⟩ := (ValOk_u32 ..).mp hokW
        refine ⟨.field (n : F), ?_⟩
        rw [matchCompactU32_inv hmc, qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_call, qualifyExprF_var,
          show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
          show qualifyName "UInt32::compact" = "UInt32::compact" from rfl]
        refine .call (.cons (.call (.cons (.var hfound) .nil)
            (by simpa [instanceName, Instance.symbol] using spec.compact_mk n w h hn)) .nil)
          (by simpa [instanceName, Instance.symbol] using spec.compact_field_mk (n : F) h)
      | _ => rw [hmc] at hpure; cases hpure
  | global _ _ | control _ _ | tuple _ | array _ | constructAs _ _ _ _ | record _ _
  | update _ _ | builtin _ _ | «repeat» _ _ | index _ _ | slice _ _ _ | member _ _
  | project _ _ | store _ | load _ | hint _ _ _ | neg _ | binary _ _ _ | letValue _ _ _
  | matchValue _ _ => simp [isPureCtorOrVar, matchCompactU32] at hpure

private theorem evalArgs_map_var_inv {world : World F} {loc : Environment F Nat} :
    ∀ {fvs : List String} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs world [] loc ((fvs.map Aiur.Generic.Expr.var).map (qualifyExprF F)) h vs h' →
      h' = h ∧ List.Forall₂ (fun fv val => loc.find? (·.1 == fv) = some (fv, val)) fvs vs
  | [], _, _, _, ev => by cases ev; exact ⟨rfl, .nil⟩
  | fv :: fvs, _, _, _, ev => by
    simp only [List.map_cons, qualifyExprF_var] at ev
    cases ev with | cons evH evT =>
      cases evH with | var hl =>
        obtain ⟨rfl, hall⟩ := evalArgs_map_var_inv evT
        exact ⟨rfl, .cons hl hall⟩

private theorem evalArgs_map_var_mk {world : World F} {loc : Environment F Nat} {h : Heap F} :
    ∀ {fvs : List String} {vs : List (SourceValue F)},
      List.Forall₂ (fun fv val => loc.find? (·.1 == fv) = some (fv, val)) fvs vs →
      EvalArgs world [] loc ((fvs.map Aiur.Generic.Expr.var).map (qualifyExprF F)) h vs h
  | _, _, .nil => .nil
  | _, _, .cons hl tl => by
    simp only [List.map_cons, qualifyExprF_var]
    exact .cons (.var hl) (evalArgs_map_var_mk tl)

private theorem matchListWith_matchCtorPats {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {h : Heap F} {ΓOpt : TyEnv} {locOpt : Environment F Nat} :
    ∀ {pats : List Pat} {fts : List Lower.Ty} {Δ : TyEnv} {fvs : List String}
      {vs : List (SourceValue F)} {binds : AliasMap},
      PatListHasTy enums pats fts Δ →
      matchCtorPats pats fvs = some binds →
      List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs →
      List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts →
      ∃ bs, matchListWith (fun p v => world.matchPattern [] h p v) (pats.map (qualifyPatF F)) vs =
          .ok (some bs) ∧
        bs.map Prod.fst = binds.map Prod.fst ∧
        Δ.map Prod.fst = binds.map Prod.fst ∧
        (∀ v fv, binds.lookup v = some fv →
          (bs.find? (·.1 == v)).map Prod.snd = (locOpt.find? (·.1 == fv)).map Prod.snd ∧
          Δ.lookup v = ΓOpt.lookup fv)
  | [], _, _, [], _, _, .nil, hm, .nil, .nil => by
    simp only [matchCtorPats, Option.some.injEq] at hm; subst hm
    exact ⟨[], by simp [matchListWith, pure, Except.pure], rfl, rfl, fun _ _ h => by cases h⟩
  | .bind v :: ps, ft :: fts, _, fv :: fvs, val :: vs, binds, .cons .bind tl, hm, .cons hloc hlocs, .cons hty htys => by
    simp only [matchCtorPats] at hm
    cases hr : matchCtorPats ps fvs with
    | none => rw [hr] at hm; cases hm
    | some bs0 =>
      rw [hr] at hm; simp only [Option.map_some, Option.some.injEq] at hm; subst hm
      obtain ⟨bs, hml, hdomBs, hdomΔ, hlook⟩ := matchListWith_matchCtorPats (world := world) (h := h) tl hr hlocs htys
      refine ⟨(v, val) :: bs, ?_, by simp [hdomBs], by simp [hdomΔ], fun x fx hlk => ?_⟩
      · simp only [List.map_cons, matchListWith, matchPattern_bind_ok, bind, Except.bind, hml,
          pure, Except.pure, List.cons_append, List.nil_append]
      · by_cases hxv : x = v
        · subst hxv
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk; subst hlk
          exact ⟨by simp [hloc], by simp [hty]⟩
        · simp only [List.lookup, beq_false_of_ne hxv] at hlk ⊢
          obtain ⟨hl1, hl2⟩ := hlook x fx hlk
          exact ⟨by simp [beq_false_of_ne (Ne.symm hxv), hl1],
            by simp only [List.cons_append, List.nil_append, List.lookup, beq_false_of_ne hxv]; exact hl2⟩
  | .wildcard :: ps, ft :: fts, _, fv :: fvs, val :: vs, binds, .cons .wildcard tl, hm, .cons _ hlocs, .cons _ htys => by
    simp only [matchCtorPats] at hm
    obtain ⟨bs, hml, hdomBs, hdomΔ, hlook⟩ := matchListWith_matchCtorPats (world := world) (h := h) tl hm hlocs htys
    refine ⟨bs, ?_, hdomBs, by simpa using hdomΔ, hlook⟩
    have hwild : world.matchPattern [] h (qualifyPatF F .wildcard) val = .ok (some []) := by
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [List.map_cons, matchListWith, hwild, bind, Except.bind, hml, pure, Except.pure, List.nil_append]
  | .literal _ :: _, _, _, _, _, _, _, hm, _, _ | .tuple _ :: _, _, _, _, _, _, _, hm, _, _
  | .array _ :: _, _, _, _, _, _, _, hm, _, _ | .construct _ _ _ :: _, _, _, _, _, _, _, hm, _, _
  | .global _ _ :: _, _, _, _, _, _, _, hm, _, _ | .load _ :: _, _, _, _, _, _, _, hm, _, _
  | .orElse _ _ _ :: _, _, _, _, _, _, _, hm, _, _ | .repeat _ _ :: _, _, _, _, _, _, _, hm, _, _
  | .record _ _ :: _, _, _, _, _, _, _, hm, _, _ | .constructAs _ _ _ _ :: _, _, _, _, _, _, _, hm, _, _ => by
    simp [matchCtorPats] at hm

private theorem selectArm_of_pickCtorArm {world : World F} {fns : List Fn}
    {enums : List Aiur.Generic.EnumDecl} {h : Heap F}
    {ΓOrig ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {enumTy nm : String} {fvs : List String} {vs : List (SourceValue F)} {fts : List Lower.Ty}
    {tb : Lower.Ty}
    (hctor : findCtorFields enums enumTy nm = some fts)
    (hlocs : List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs)
    (htys : List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts) :
    ∀ {arms : List (Pat × Expr)} {binds : AliasMap} {armBody : Expr},
      HasTyArms (fnSigsOfExt enums extra fns) enums ΓOrig (.named enumTy []) arms tb →
      pickCtorArm enumTy nm fvs arms = some (binds, armBody) →
      ∃ p bs Δ, (p, armBody) ∈ arms ∧
        PatHasTy enums p (.named enumTy []) Δ ∧
        HasTy (fnSigsOfExt enums extra fns) enums (Δ ++ ΓOrig) armBody tb ∧
        SourceSemantics.selectArm world [] h (.construct (qualifyName enumTy) nm vs)
            (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some (bs, qualifyExprF F armBody)) ∧
        bs.map Prod.fst = binds.map Prod.fst ∧
        Δ.map Prod.fst = binds.map Prod.fst ∧
        (∀ v fv, binds.lookup v = some fv →
          (bs.find? (·.1 == v)).map Prod.snd = (locOpt.find? (·.1 == fv)).map Prod.snd ∧
          Δ.lookup v = ΓOpt.lookup fv)
  | [], _, _, .nil, hp => by simp [pickCtorArm] at hp
  | (p, b) :: rest, binds, armBody, .cons (Δ := Δ) hpPat hb tl, hpick => by
    have hlenVs : fvs.length = vs.length := hlocs.length_eq
    cases hpPat with
    | wildcard =>
      simp only [pickCtorArm, Option.some.injEq, Prod.mk.injEq] at hpick
      obtain ⟨rfl, rfl⟩ := hpick
      refine ⟨.wildcard, [], [], List.mem_cons_self, .wildcard, hb, ?_, rfl, rfl, fun _ _ h => by cases h⟩
      simp [SourceSemantics.selectArm, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
        World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure]
    | bind => simp [pickCtorArm] at hpick
    | @construct _ ctor' pats fts' _ hne4 hctor' pitems =>
      simp only [pickCtorArm, beq_self_eq_true, Bool.true_and] at hpick
      by_cases hcond : (ctor' == nm && pats.length == fvs.length) = true
      · simp only [hcond, ↓reduceIte] at hpick
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, hplen⟩ := hcond
        cases hmp : matchCtorPats pats fvs with
        | none => simp [hmp] at hpick
        | some bs0 =>
          rw [hmp] at hpick; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpick
          obtain ⟨rfl, rfl⟩ := hpick
          rw [hctor] at hctor'; simp only [Option.some.injEq] at hctor'; subst hctor'
          obtain ⟨bs, hml, hdomBs, hdomΔ, hlook⟩ := matchListWith_matchCtorPats (world := world) (h := h) pitems hmp hlocs htys
          refine ⟨_, bs, Δ, List.mem_cons_self, .construct hne4 hctor pitems, hb, ?_, hdomBs, hdomΔ, hlook⟩
          have hmatch : world.matchPattern [] h (qualifyPatF F (.construct (.named enumTy []) ctor' pats))
              (.construct (qualifyName enumTy) ctor' vs) = .ok (some bs) := by
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern]
            rw [matchPatternWith]
            have hcn : constructorName [] (.named (qualifyName enumTy) []) = qualifyName enumTy := by
              simp [constructorName, Aiur.Generic.Ty.toCore, Instance.symbol]
            have hlenEq : pats.length = vs.length := hplen.trans hlenVs
            simp only [qualifyTy, List.map_nil, hcn, List.length_map, hlenEq, bne_self_eq_false,
              Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
              pure, Except.pure, matchListWith_attach, map_qualifyPatF_eq]
            exact hml
          simp [SourceSemantics.selectArm, hmatch, bind, Except.bind, pure, Except.pure]
      · have hcondF : (ctor' == nm && pats.length == fvs.length) = false := Bool.eq_false_iff.mpr hcond
        rw [hcondF] at hpick; simp only [Bool.false_eq_true, ↓reduceIte] at hpick
        have hnone : world.matchPattern [] h (qualifyPatF F (.construct (.named enumTy []) ctor' pats))
            (.construct (qualifyName enumTy) nm vs) = .ok none := by
          simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern]
          rw [matchPatternWith]
          have hcn : constructorName [] (.named (qualifyName enumTy) []) = qualifyName enumTy := by
            simp [constructorName, Aiur.Generic.Ty.toCore, Instance.symbol]
          have hne : (qualifyName enumTy != qualifyName enumTy || nm != ctor' ||
              (List.map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)) (List.map qualifyPat pats)).length != vs.length) = true := by
            simp only [List.length_map, ← hlenVs]
            by_cases hcn' : ctor' = nm
            · subst hcn'
              have hneLen : pats.length ≠ fvs.length := fun heq => hcond (by simp [heq])
              simp [bne_iff_ne, hneLen]
            · simp [bne_iff_ne, Ne.symm hcn']
          simp only [qualifyTy, List.map_nil, hcn, hne, ↓reduceIte, pure, Except.pure]
        obtain ⟨p0, bs, Δ0, hmem, hp0, hb0, hsel, hdomBs, hdomΔ, hlook⟩ :=
          selectArm_of_pickCtorArm (world := world) (h := h) hctor hlocs htys tl hpick
        refine ⟨p0, bs, Δ0, List.mem_cons_of_mem _ hmem, hp0, hb0, ?_, hdomBs, hdomΔ, hlook⟩
        simp [SourceSemantics.selectArm, hnone, bind, Except.bind, hsel]

private theorem evalExpr_letBind_post_inv {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} (spec : U32WorldSpec world)
    {ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {v : String} {x' b' res : Expr} {tx tb : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (hres : res = .letValue (.bind v) x' b' ∨ (res = x' ∧ b' = .var v) ∨
      (res = b' ∧ isPureCtorOrVar x' = true ∧ hasFreeVar v b' = false))
    (hx' : HasTy (fnSigsOfExt enums extra fns) enums ΓOpt x' tx)
    (hb' : HasTy (fnSigsOfExt enums extra fns) enums ((v, tx) :: ΓOpt) b' tb)
    (henv : EnvOk enums h h.length ΓOpt locOpt)
    (ev : EvalExpr world [] locOpt (qualifyExprF F res) h r h') :
    ∃ vx hm, EvalExpr world [] locOpt (qualifyExprF F x') h vx hm ∧
      EvalExpr world [] ((v, vx) :: locOpt) (qualifyExprF F b') hm r h' := by
  rcases hres with rfl | ⟨rfl, rfl⟩ | ⟨hresEq, hpure, hnotFree⟩
  · exact evalExpr_let_bind_qual_inv ev
  · exact ⟨r, h', ev, by rw [qualifyExprF_var]; exact .var (by simp)⟩
  · rw [hresEq] at ev
    obtain ⟨vx, evX'⟩ := evalExpr_isPureCtorOrVar spec h hpure hx' henv
    have evB' : EvalExpr world [] ((v, vx) :: locOpt) (qualifyExprF F b') h r h' := by
      refine evalExpr_localsAgree hb'.isClean (fun z hz => ?_) ev
      have hne : z ≠ v := by intro heq; subst heq; rw [hnotFree] at hz; cases hz
      simp [beq_false_of_ne (Ne.symm hne)]
    exact ⟨vx, h, evX', evB'⟩

private theorem evalExpr_compactU32_inv {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} (spec : U32WorldSpec world)
    {ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {x' : Expr} {u : String} {tx : Lower.Ty} {h hm : Heap F} {vx : SourceValue F}
    (hmc : matchCompactU32 x' = some (.var u))
    (hx' : HasTy (fnSigsOfExt enums extra fns) enums ΓOpt x' tx)
    (henv : EnvOk enums h h.length ΓOpt locOpt)
    (evX' : EvalExpr world [] locOpt (qualifyExprF F x') h vx hm) :
    ∃ n w, locOpt.find? (·.1 == u) = some (u, w) ∧ isU32Val n w ∧ vx = .field (n : F) := by
  obtain ⟨_, huTy⟩ := hasTy_compactU32_inv hmc hx'
  cases huTy with | var hΓu =>
  rw [matchCompactU32_inv hmc, qualifyExprF_call] at evX'
  simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_call, qualifyExprF_var,
    show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
    show qualifyName "UInt32::compact" = "UInt32::compact" from rfl] at evX'
  obtain ⟨vc, hc1, evCmp, hfnCf⟩ := evalExpr_call1_inv evX'
  obtain ⟨w, hw1, evU, hfnCmp⟩ := evalExpr_call1_inv evCmp
  cases evU with | var hfound =>
  obtain ⟨w0, hfound0, hokW⟩ := henv u u32Ty hΓu
  rw [hfound0, Option.some.injEq, Prod.mk.injEq] at hfound
  obtain ⟨_, rfl⟩ := hfound
  obtain ⟨n, hn⟩ := (ValOk_u32 ..).mp hokW
  obtain ⟨rfl, rfl⟩ := spec.tg.compact n w0 _ vc hc1 hn hfnCmp
  obtain ⟨rfl, _⟩ := spec.tg.compact_field (.field (n : F)) _ vx hm hfnCf
  exact ⟨n, w0, hfound0, hn, rfl⟩

private theorem simpArms_eq_map (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
    (arms : List (Pat × Expr)) :
    simpArms fuel a c m arms =
      arms.map fun arm =>
        let (a0, c0, m0) := shadowMaps (patBoundVars arm.1) a c m
        (arm.1, simpExpr fuel a0 c0 m0 arm.2) := by
  induction arms with
  | nil => rw [simpArms]; rfl
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [simpArms, ih]

mutual

/-- **Stage 6 (`simpExpr`) Backward Soundness:**
Covers copy propagation, known-constructor `matchValue` folding, dead pure `let` elimination,
eta-reduction (`let v := x; v → x`), and `u32_of_field`/`UInt32::from_field` cancellation of
`UInt32::compact_field (UInt32::compact x)`! -/
theorem evalExpr_simpExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
      {ΓOrig ΓOpt : TyEnv} {locOrig locOpt : Environment F Nat}
      {e : Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F},
      AliasTyInv a ΓOrig ΓOpt e →
      AliasLocInv a locOrig locOpt e →
      CtorTyInv c enums ΓOpt →
      CtorLocInv c locOpt →
      CompactTyInv m ΓOpt →
      CompactLocInv m locOpt →
      HasTy (fnSigsOfExt enums extra fns) enums ΓOrig e t →
      EnvOk enums h h.length ΓOpt locOpt →
      EvalExpr world [] locOpt (qualifyExprF F (simpExpr fuel a c m e)) h r h' →
      EvalExpr world [] locOrig (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .literal, _, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact .literal
  | _, a, _, _, _, _, locOrig, locOpt, .var x, _, _, _, r, _, hal, _, _, _, _, .var _, _, ev => by
    simp only [simpExpr, qualifyExprF_var] at ev
    rw [qualifyExprF_var]
    cases ev with | var hl =>
      have heq := hal.2 x (by simp [hasFreeVar])
      rw [hl] at heq
      cases ho : locOrig.find? (·.1 == x) with
      | none => rw [ho] at heq; cases heq
      | some kv =>
        rw [ho] at heq; simp only [Option.map_some, Option.some.injEq] at heq
        rcases kv with ⟨k, v⟩; dsimp only at heq; subst heq
        have hk : k = x := by simpa [beq_iff_eq] using List.find?_some ho
        subst hk; exact .var ho
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .tuple items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgs_simpExprList_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs)
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .array _ items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgs_simpExprList_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs)
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .repeat hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item)
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .index hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hp
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .project hx _, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hp
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .slice _ hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hs
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .construct _ _ _ _ _ items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgs_simpExprList_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs)
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .builtin items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgs_simpExprList_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs) ha
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .store hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item)
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .load hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hl
  | fuel, a, c, m, _, _, _, _, .hint _ x _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .hint _ hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m (e := x) hat hal hct hcl hmt hml hx henv item) ht
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .neg hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hop
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .binary hl hr, henv, ev => by
    have hatL : AliasTyInv a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hat.2 x (by simp [hasFreeVar, hx])⟩
    have halL : AliasLocInv a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hal.2 x (by simp [hasFreeVar, hx])⟩
    have hatR : AliasTyInv a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hat.2 x (by simp [hasFreeVar, hx])⟩
    have halR : AliasLocInv a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hal.2 x (by simp [hasFreeVar, hx])⟩
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      have evL' := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hatL halL hct hcl hmt hml hl henv evL
      have hext := evL'.heap_extends
      have evR' := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hatR halR hct hcl hmt hml hr (henv.mono hext hext.length_le) evR
      exact .binary evL' evR' hop
  | fuel, a, c, m, _, _, _, locOpt, .call nm (some []) xs, t, h, h', r, hat, hal, hct, hcl, hmt, hml,
      .call hsig items, henv, ev => by
    rcases simpExpr_call_cases fuel a c m nm (some []) xs with
      hres | ⟨hnm, _, ⟨x0, tvar, u, hxs, hx0, hlk, hres⟩ | ⟨x0, arg, inner, hxs, hx0, hmc, hres⟩⟩
    · rw [hres, qualifyExprF_call] at ev
      rw [qualifyExprF_call]
      cases ev with | call evs hfn =>
        exact .call (evalArgs_simpExprList_backward hnd hHas hProv hLib spec hWT hSigs
          fuel a c m hat hal hct hcl hmt hml items henv evs) hfn
    · rw [hres, qualifyExprF_var] at ev
      cases ev with | var huFound =>
      obtain ⟨n, w, huLoc, hw, htLoc⟩ := hml tvar u (mem_of_lookup_eq_some hlk)
      rw [huLoc, Option.some.injEq, Prod.mk.injEq] at huFound
      obtain ⟨_, rfl⟩ := huFound
      have evArg' : EvalExpr world [] locOpt (qualifyExprF F (simpExpr fuel a c m x0)) h (.field (n : F)) h := by
        rw [hx0, qualifyExprF_var]; exact .var htLoc
      have evArgs' : EvalArgs world [] locOpt ((simpExprList fuel a c m xs).map (qualifyExprF F)) h [.field (n : F)] h := by
        rw [hxs, simpExprList, simpExprList, List.map_cons, List.map_nil]
        exact .cons evArg' .nil
      have evArgs := evalArgs_simpExprList_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evArgs'
      rw [qualifyExprF_call]
      simp only [Option.map_some, List.map_nil]
      rcases hnm with rfl | rfl
      · refine .call evArgs ?_
        rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl]
        have hlt := isU32Val_lt hw
        simpa [instanceName, Instance.symbol] using
          spec.u32_of_field_mk n w h (lt_trans hlt (by unfold U32.base natLimit; omega)) (by rwa [Nat.mod_eq_of_lt hlt])
      · refine .call evArgs ?_
        rw [show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl]
        simpa [instanceName, Instance.symbol] using spec.from_field_mk n w h hw
    · rw [hres] at ev
      have hxsTy := hasTyList_simpExprList hSigs fuel a c m hat hct hmt items
      rw [hxs, simpExprList] at hxsTy
      cases hxsTy with | cons hargTy _ =>
      rw [hx0] at hargTy
      obtain ⟨_, hinnerTy⟩ := hasTy_compactU32_inv hmc hargTy
      have hokR := evalExpr_valOk hnd hHas hProv hLib spec hWT hinnerTy henv ev
      obtain ⟨n, hrU32⟩ := (ValOk_u32 ..).mp hokR
      have evArg' : EvalExpr world [] locOpt (qualifyExprF F (simpExpr fuel a c m x0)) h (.field (n : F)) h' := by
        rw [hx0, matchCompactU32_inv hmc, qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_call,
          show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
          show qualifyName "UInt32::compact" = "UInt32::compact" from rfl]
        refine .call (.cons (.call (.cons ev .nil)
            (by simpa [instanceName, Instance.symbol] using spec.compact_mk n r h' hrU32)) .nil)
          (by simpa [instanceName, Instance.symbol] using spec.compact_field_mk (n : F) h')
      have evArgs' : EvalArgs world [] locOpt ((simpExprList fuel a c m xs).map (qualifyExprF F)) h [.field (n : F)] h' := by
        rw [hxs, simpExprList, simpExprList, List.map_cons, List.map_nil]
        exact .cons evArg' .nil
      have evArgs := evalArgs_simpExprList_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evArgs'
      rw [qualifyExprF_call]
      simp only [Option.map_some, List.map_nil]
      rcases hnm with rfl | rfl
      · refine .call evArgs ?_
        rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl]
        have hlt := isU32Val_lt hrU32
        simpa [instanceName, Instance.symbol] using
          spec.u32_of_field_mk n r h' (lt_trans hlt (by unfold U32.base natLimit; omega)) (by rwa [Nat.mod_eq_of_lt hlt])
      · refine .call evArgs ?_
        rw [show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl]
        simpa [instanceName, Instance.symbol] using spec.from_field_mk n r h' hrU32
  | fuel, a, c, m, ΓOrig, ΓOpt, locOrig, locOpt, .letValue p x b, tb, h, h', r,
      hat, hal, hct, hcl, hmt, hml, .letValue (tx := tx) (Δ := Δ) hx hp hb, henv, ev => by
    have hatX : AliasTyInv a ΓOrig ΓOpt x :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1.2,
       fun z hz => hat.2 z (by simp [hasFreeVar, hz])⟩
    have halX : AliasLocInv a locOrig locOpt x :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1.2,
       fun z hz => hal.2 z (by simp [hasFreeVar, hz])⟩
    have hx' := hasTy_simpExpr hSigs fuel a c m hatX hct hmt hx
    have hno2 : ∀ q ∈ a, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false := by
      intro q hq
      have h0 := hat.1 q hq
      simp only [hasBoundVar, Bool.or_eq_false_iff] at h0
      exact ⟨(fun hmem => by have := List.contains_iff_mem.mpr hmem; rw [this] at h0; cases h0.1.1), h0.2⟩
    have hfreeBTy : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
        ΓOrig.lookup z = ΓOpt.lookup (resolveAlias a z) :=
      fun z hnot hfz => hat.2 z (by simp [hasFreeVar, hnot, hfz])
    have hfreeBLoc : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
        (locOrig.find? (·.1 == z)).map Prod.snd = (locOpt.find? (·.1 == resolveAlias a z)).map Prod.snd :=
      fun z hnot hfz => hal.2 z (by simp [hasFreeVar, hnot, hfz])
    have hatB0 := aliasTyInv_shadow (ctors := c) (compacts := m) hp.dom_eq hno2 hfreeBTy
    have hct0 := ctorTyInv_shadow (a := a) (m := m) hct hp.dom_eq
    have hmt0 := compactTyInv_shadow (a := a) (c := c) hmt hp.dom_eq
    cases p with
    | bind v =>
      cases hp
      rcases simpExpr_letValue_bind_cases fuel a c m v x b with
        ⟨y, hy, hbvY, hres⟩ | ⟨c1, m1, hc1, hm1, hres⟩
      · rw [hres] at ev
        rw [hy] at hx'
        cases hx' with | var hΓy =>
        obtain ⟨vy, hyLoc, _⟩ := henv y tx hΓy
        have evX' : EvalExpr world [] locOpt (qualifyExprF F (simpExpr fuel a c m x)) h vy h := by
          rw [hy, qualifyExprF_var]; exact .var hyLoc
        have evX := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
          fuel a c m hatX halX hct hcl hmt hml hx henv evX'
        have hatB1 : AliasTyInv ((v, y) :: a.filter fun q => q.1 != v) ((v, tx) :: ΓOrig) ΓOpt b := by
          refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | htl
            · exact hbvY
            · exact (hno2 q (List.mem_filter.mp htl).1).2
          · rw [resolveAlias_cons_filter]
            by_cases hzv : z = v
            · subst hzv; simp [hΓy]
            · simp only [hzv, ↓reduceIte, List.lookup, beq_false_of_ne hzv]
              exact hfreeBTy z (by simp [patBoundVars, hzv]) hfz
        have halB1 : AliasLocInv ((v, y) :: a.filter fun q => q.1 != v) ((v, vy) :: locOrig) locOpt b := by
          refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | htl
            · exact hbvY
            · exact (hno2 q (List.mem_filter.mp htl).1).2
          · rw [resolveAlias_cons_filter]
            by_cases hzv : z = v
            · subst hzv; simp [hyLoc]
            · simp only [hzv, ↓reduceIte, List.find?_cons, beq_false_of_ne (Ne.symm hzv)]
              exact hfreeBLoc z (by simp [patBoundVars, hzv]) hfz
        have evB := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
          fuel _ c m hatB1 halB1 hct hcl hmt hml hb henv ev
        rw [qualifyExprF_letValue]
        exact .letValue evX (matchPattern_bind_ok v vy) evB
      · have hct1 : CtorTyInv c1 enums ((v, tx) :: ΓOpt) := by
          rcases hc1 with rfl | ⟨ty, nm, args, fvs, hxeq, hav, hvNot, rfl⟩
          · exact hct0
          · intro w en' nm' fvs' hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, hinfo⟩ := Prod.mk.inj heq
              obtain ⟨rfl, rfl, rfl⟩ := hinfo
              rw [hxeq, allVarNames_inv hav] at hx'
              cases hx' with | construct _ _ _ _ hctor items =>
              refine ⟨by simp [List.lookup], _, hctor, ?_⟩
              have hall := hasTyList_map_var_inv items
              clear items hxeq hav hres hmem heq hctor
              induction hall with
              | nil => exact .nil
              | @cons fv ft fvs1 fts1 hfv _ ih =>
                simp only [List.mem_cons, not_or] at hvNot
                exact .cons (by simp [List.lookup, beq_false_of_ne (Ne.symm hvNot.1), hfv]) (ih hvNot.2)
            · exact hct0 w en' nm' fvs' htl
        have hmt1 : CompactTyInv m1 ((v, tx) :: ΓOpt) := by
          rcases hm1 with rfl | ⟨u, hmc, huv, rfl⟩
          · exact hmt0
          · intro tvar uvar hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              obtain ⟨_, huTy⟩ := hasTy_compactU32_inv hmc hx'
              cases huTy with | var hΓu =>
              simp [List.lookup, beq_false_of_ne huv, hΓu]
            · exact hmt0 tvar uvar htl
        have hb' := hasTy_simpExpr hSigs fuel _ c1 m1 hatB0 hct1 hmt1 hb
        obtain ⟨vx, hmHeap, evX', evB'⟩ := evalExpr_letBind_post_inv spec hres hx' hb' henv ev
        have hokVx := evalExpr_valOk hnd hHas hProv hLib spec hWT hx' henv evX'
        have hext := evX'.heap_extends
        have henvB : EnvOk enums hmHeap hmHeap.length ((v, tx) :: ΓOpt) ((v, vx) :: locOpt) :=
          envOk_append (.cons ⟨rfl, hokVx⟩ .nil) (henv.mono hext hext.length_le)
        have evX := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
          fuel a c m hatX halX hct hcl hmt hml hx henv evX'
        have halB0 := aliasLocInv_shadow (ctors := c) (compacts := m) (bsEnv := [(v, vx)]) (p := .bind v)
          rfl hno2 hfreeBLoc
        have hcl0 := ctorLocInv_shadow (a := a) (m := m) (bsEnv := [(v, vx)]) hcl rfl
        have hml0 := compactLocInv_shadow (a := a) (c := c) (bsEnv := [(v, vx)]) hml rfl
        have hcl1 : CtorLocInv c1 ((v, vx) :: locOpt) := by
          rcases hc1 with rfl | ⟨ty, nm, args, fvs, hxeq, hav, hvNot, rfl⟩
          · exact hcl0
          · intro w en' nm' fvs' hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, hinfo⟩ := Prod.mk.inj heq
              obtain ⟨rfl, rfl, rfl⟩ := hinfo
              rw [hxeq, allVarNames_inv hav] at evX'
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX'
              rw [map_qualifyExprF] at evX'
              cases evX' with | construct evArgs =>
                obtain ⟨_, hall⟩ := evalArgs_map_var_inv evArgs
                refine ⟨_, by simp [instanceName, Instance.symbol]; rfl, ?_⟩
                have go : ∀ {l1 : List String} {l2 : List (SourceValue F)} {v0 : SourceValue F},
                    w ∉ l1 →
                    List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) l1 l2 →
                    List.Forall₂ (fun fv val => ((w, v0) :: locOpt).find? (·.1 == fv) = some (fv, val)) l1 l2 := by
                  intro l1 l2 v0 hnot hl
                  induction hl with
                  | nil => exact .nil
                  | @cons fv val fvs1 vs1 hfv _ ih =>
                    simp only [List.mem_cons, not_or] at hnot
                    exact .cons (by simp [beq_false_of_ne hnot.1, hfv]) (ih hnot.2)
                exact go hvNot hall
            · exact hcl0 w en' nm' fvs' htl
        have hml1 : CompactLocInv m1 ((v, vx) :: locOpt) := by
          rcases hm1 with rfl | ⟨u, hmc, huv, rfl⟩
          · exact hml0
          · intro tvar uvar hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              obtain ⟨n, w, huLoc, hw, rfl⟩ :=
                evalExpr_compactU32_inv spec hmc hx' henv evX'
              exact ⟨n, w, by simp [beq_false_of_ne (Ne.symm huv), huLoc], hw, by simp⟩
            · exact hml0 tvar uvar htl
        have evB := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
          fuel _ c1 m1 hatB0 halB0 hct1 hcl1 hmt1 hml1 hb henvB evB'
        rw [qualifyExprF_letValue]
        exact .letValue evX (matchPattern_bind_ok v vx) evB
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)] at ev
      rw [qualifyExprF_letValue] at ev ⊢
      cases ev with | letValue evX' hmPat evB' =>
        rename_i val middle bs
        have hokVal := evalExpr_valOk hnd hHas hProv hLib spec hWT hx' henv evX'
        have hext := evX'.heap_extends
        have hbs := patHasTy_matchPattern hp hokVal hmPat
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomBs := matchPattern_names_of_simple hp.isSimple hmPat
        have halB0 := aliasLocInv_shadow (ctors := c) (compacts := m) hdomBs hno2 hfreeBLoc
        have hcl0 := ctorLocInv_shadow (a := a) (m := m) hcl hdomBs
        have hml0 := compactLocInv_shadow (a := a) (c := c) hml hdomBs
        exact .letValue
          (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
            fuel a c m hatX halX hct hcl hmt hml hx henv evX')
          hmPat
          (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
            fuel _ _ _ hatB0 halB0 hct0 hcl0 hmt0 hml0 hb henvB evB')
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | fuel, a, c, m, ΓOrig, ΓOpt, locOrig, locOpt, .matchValue s arms, tb, h, h', r,
      hat, hal, hct, hcl, hmt, hml, .matchValue (ts := ts) hs harms, henv, ev => by
    have hatS : AliasTyInv a ΓOrig ΓOpt s :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun z hz => hat.2 z (by simp [hasFreeVar, hz])⟩
    have halS : AliasLocInv a locOrig locOpt s :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun z hz => hal.2 z (by simp [hasFreeVar, hz])⟩
    have hatArms : AliasTyInvArms a ΓOrig ΓOpt arms :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun z hz => hat.2 z (by simp [hasFreeVar, hz])⟩
    have halArms : AliasLocInvArms a locOrig locOpt arms :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun z hz => hal.2 z (by simp [hasFreeVar, hz])⟩
    have hs' := hasTy_simpExpr hSigs fuel a c m hatS hct hmt hs
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', enumTy, nm, fvs, binds, armBody, rfl, hsrc, hpick, _, hbvBinds, hres⟩
    · rw [hres] at ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with | matchValue evS' hsel evB' =>
        rename_i input middle bindings _
        have hokS := evalExpr_valOk hnd hHas hProv hLib spec hWT hs' henv evS'
        have hext := evS'.heap_extends
        have evS := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
          fuel a c m hatS halS hct hcl hmt hml hs henv evS'
        rw [map_qualifyArmsF, simpArms_eq_map, List.map_map] at hsel
        have hsel' : SourceSemantics.selectArm world [] middle input
            (arms.map fun arm => (qualifyPatF F arm.1,
              qualifyExprF F (let (a0, c0, m0) := shadowMaps (patBoundVars arm.1) a c m; simpExpr fuel a0 c0 m0 arm.2))) =
            .ok (some (bindings, _)) := hsel
        obtain ⟨p, b, hmem, rfl, hmPat, hselOrig⟩ :=
          selectArm_mapBody (fun p b => let (a0, c0, m0) := shadowMaps (patBoundVars p) a c m; simpExpr fuel a0 c0 m0 b) hsel'
        obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
        have hbs := patHasTy_matchPattern hp hokS hmPat
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomBs := matchPattern_names_of_simple hp.isSimple hmPat
        have hno2 : ∀ q ∈ a, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false := by
          intro q hq
          have h0 := hatArms.1 q hq
          clear hselOrig hsel' hsel evB' evS evS' hs' hs hatS halS hat hal harms hatArms halArms hres
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩
            simp only [hasBoundVarArms, Bool.or_eq_false_iff] at h0
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact ⟨(fun hm => by have := List.contains_iff_mem.mpr hm; rw [this] at h0; cases h0.1.1), h0.1.2⟩
            · exact ih htl h0.2
        have harmFree : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
            hasFreeVarArms z arms = true := by
          clear hselOrig hsel' hsel evB' evS evS' hs' hs hatS halS hat hal harms hatArms halArms hres
          intro z hnot hfz
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩
            simp only [hasFreeVarArms, Bool.or_eq_true]
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl (by simp [hnot, hfz])
            · exact Or.inr (ih htl)
        have hatB0 := aliasTyInv_shadow (ctors := c) (compacts := m) hp.dom_eq hno2
          (fun z hnot hfz => hatArms.2 z (harmFree z hnot hfz))
        have halB0 := aliasLocInv_shadow (ctors := c) (compacts := m) hdomBs hno2
          (fun z hnot hfz => halArms.2 z (harmFree z hnot hfz))
        have hct0 := ctorTyInv_shadow (a := a) (m := m) hct hp.dom_eq
        have hcl0 := ctorLocInv_shadow (a := a) (m := m) hcl hdomBs
        have hmt0 := compactTyInv_shadow (a := a) (c := c) hmt hp.dom_eq
        have hml0 := compactLocInv_shadow (a := a) (c := c) hml hdomBs
        rw [← map_qualifyArmsF] at hselOrig
        exact .matchValue evS hselOrig
          (evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
            fuel _ _ _ hatB0 halB0 hct0 hcl0 hmt0 hml0 hb henvB evB')
    · rw [hres] at ev
      have hknown : ts = .named enumTy [] ∧
          ∃ vs fts,
            EvalExpr world [] locOpt (qualifyExprF F (simpExpr (fuel' + 1) a c m s)) h
              (.construct (qualifyName enumTy) nm vs) h ∧
            findCtorFields enums enumTy nm = some fts ∧
            List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs ∧
            List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts := by
        rcases hsrc with ⟨v, hscEq, hlk⟩ | ⟨args, hscEq, hav⟩
        · rw [hscEq] at hs'; cases hs' with | var hΓv =>
          obtain ⟨hvTy, fts, hctor, hfvTys⟩ := hct v enumTy nm fvs (mem_of_lookup_eq_some hlk)
          obtain ⟨vs, hvLoc, hfvLocs⟩ := hcl v enumTy nm fvs (mem_of_lookup_eq_some hlk)
          rw [hΓv, Option.some.injEq] at hvTy
          refine ⟨hvTy, vs, fts, ?_, hctor, hfvLocs, hfvTys⟩
          rw [hscEq, qualifyExprF_var]; exact .var hvLoc
        · rw [hscEq, allVarNames_inv hav] at hs'
          cases hs' with | construct _ _ _ _ hctor items =>
          have hfvTys := hasTyList_map_var_inv items
          have mkVs : ∀ {fvs0 : List String} {fts0 : List Lower.Ty},
              List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs0 fts0 →
              ∃ vs0, List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs0 vs0 := by
            intro fvs0 fts0 hall
            induction hall with
            | nil => exact ⟨[], .nil⟩
            | @cons fv ft fvs1 fts1 hfv _ ih =>
              obtain ⟨val, hfound, _⟩ := henv fv ft hfv
              obtain ⟨vs1, hall1⟩ := ih
              exact ⟨val :: vs1, .cons hfound hall1⟩
          obtain ⟨vs, hfvLocs⟩ := mkVs hfvTys
          refine ⟨rfl, vs, _, ?_, hctor, hfvLocs, hfvTys⟩
          rw [hscEq, allVarNames_inv hav]
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          rw [map_qualifyExprF]
          exact .construct (evalArgs_map_var_mk hfvLocs)
      obtain ⟨rfl, vs, fts, evScrut', hctor, hfvLocs, hfvTys⟩ := hknown
      have evScrut := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        (fuel' + 1) a c m hatS halS hct hcl hmt hml hs henv evScrut'
      obtain ⟨p, bs, Δ, hmem, hpPat, hb, hselOrig, hdomBs, hdomΔ, hlook⟩ :=
        selectArm_of_pickCtorArm (world := world) (h := h) hctor hfvLocs hfvTys harms hpick
      have harmFree : ∀ z, z ∉ patBoundVars p → hasFreeVar z armBody = true →
          hasFreeVarArms z arms = true := by
        clear hselOrig hpick hfvTys hfvLocs evScrut' evScrut hs' hs hatS halS hat hal harms hatArms halArms hres
        intro z hnot hfz
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases hd with ⟨p0, b0⟩
          simp only [hasFreeVarArms, Bool.or_eq_true]
          rcases List.mem_cons.mp hmem with heq | htl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl (by simp [hnot, hfz])
          · exact Or.inr (ih htl)
      have harmBound : ∀ q ∈ a, hasBoundVar q.2 armBody = false := by
        intro q hq
        cases hbb : hasBoundVar q.2 armBody with
        | false => rfl
        | true =>
          have h0 := hatArms.1 q hq
          rw [hasBoundVarArms_of_mem hmem hbb] at h0
          cases h0
      have hnotBindsOfNone : ∀ z, binds.lookup z = none → z ∉ binds.map Prod.fst :=
        fun _ hnone => not_mem_map_fst_of_lookup_none hnone
      have hatB1 : AliasTyInv (binds ++ a.filter fun q => !(binds.map Prod.fst).contains q.1) (Δ ++ ΓOrig) ΓOpt armBody := by
        refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
        · rcases List.mem_append.mp hq with h1 | h2
          · exact hbvBinds q h1
          · exact harmBound q (List.mem_filter.mp h2).1
        · rw [resolveAlias_append_filter]
          cases hlb : binds.lookup z with
          | some fv =>
            have hzMem : z ∈ Δ.map Prod.fst := by
              rw [hdomΔ]; exact List.mem_map.mpr ⟨(z, fv), mem_of_lookup_eq_some hlb, rfl⟩
            rw [lookup_append_of_mem_poly hzMem]
            exact (hlook z fv hlb).2
          | none =>
            have hzNotΔ : z ∉ Δ.map Prod.fst := by rw [hdomΔ]; exact hnotBindsOfNone z hlb
            have hzNotP : z ∉ patBoundVars p := by rw [← hpPat.dom_eq]; exact hzNotΔ
            rw [lookup_append_of_not_mem_poly hzNotΔ]
            exact hatArms.2 z (harmFree z hzNotP hfz)
      have halB1 : AliasLocInv (binds ++ a.filter fun q => !(binds.map Prod.fst).contains q.1) (bs ++ locOrig) locOpt armBody := by
        refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
        · rcases List.mem_append.mp hq with h1 | h2
          · exact hbvBinds q h1
          · exact harmBound q (List.mem_filter.mp h2).1
        · rw [resolveAlias_append_filter]
          cases hlb : binds.lookup z with
          | some fv =>
            have hzMem : z ∈ bs.map Prod.fst := by
              rw [hdomBs]; exact List.mem_map.mpr ⟨(z, fv), mem_of_lookup_eq_some hlb, rfl⟩
            rw [find?_append_of_mem_poly hzMem]
            exact (hlook z fv hlb).1
          | none =>
            have hzNotBs : z ∉ bs.map Prod.fst := by rw [hdomBs]; exact hnotBindsOfNone z hlb
            have hzNotP : z ∉ patBoundVars p := by
              rw [← hpPat.dom_eq, hdomΔ]; exact hnotBindsOfNone z hlb
            rw [find?_append_of_not_mem_poly hzNotBs]
            exact halArms.2 z (harmFree z hzNotP hfz)
      have evArm := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel' _ c m hatB1 halB1 hct hcl hmt hml hb henv ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evScrut hselOrig evArm
termination_by fuel _ _ _ _ _ _ _ e _ _ _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have hlt := List.sizeOf_lt_of_mem ‹(_, _) ∈ _›; simp only [Prod.mk.sizeOf_spec] at hlt; omega)

theorem evalArgs_simpExprList_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
      {ΓOrig ΓOpt : TyEnv} {locOrig locOpt : Environment F Nat}
      {xs : List Expr} {ts : List Lower.Ty} {h h' : Heap F} {vs : List (SourceValue F)},
      AliasTyInvList a ΓOrig ΓOpt xs →
      AliasLocInvList a locOrig locOpt xs →
      CtorTyInv c enums ΓOpt →
      CtorLocInv c locOpt →
      CompactTyInv m ΓOpt →
      CompactLocInv m locOpt →
      HasTyList (fnSigsOfExt enums extra fns) enums ΓOrig xs ts →
      EnvOk enums h h.length ΓOpt locOpt →
      EvalArgs world [] locOpt ((simpExprList fuel a c m xs).map (qualifyExprF F)) h vs h' →
      EvalArgs world [] locOrig (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, ev => by
    rw [simpExprList] at ev; cases ev; exact .nil
  | fuel, a, c, m, _, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .cons hd tl, henv, ev => by
    have hatH : AliasTyInv a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hat.2 x (by simp [hasFreeVarList, hx])⟩
    have halH : AliasLocInv a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hal.2 x (by simp [hasFreeVarList, hx])⟩
    have hatT : AliasTyInvList a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hat.2 x (by simp [hasFreeVarList, hx])⟩
    have halT : AliasLocInvList a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hal.2 x (by simp [hasFreeVarList, hx])⟩
    rw [simpExprList, List.map_cons] at ev
    cases ev with | cons evH evT =>
      have evH' := evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs
        fuel a c m hatH halH hct hcl hmt hml hd henv evH
      have hext := evH'.heap_extends
      exact .cons evH'
        (evalArgs_simpExprList_backward hnd hHas hProv hLib spec hWT hSigs
          fuel a c m hatT halT hct hcl hmt hml tl (henv.mono hext hext.length_le) evT)
termination_by fuel _ _ _ _ _ _ _ xs _ _ _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf xs)

end

/-- Clean top-level specialization of `evalExpr_simpExpr_backward` at empty maps `[] [] []`. -/
theorem evalExpr_simpExpr_empty_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    (fuel : Nat) {Γ : TyEnv} {locals : Environment F Nat} {e : Expr} {t : Lower.Ty}
    {h h' : Heap F} {r : SourceValue F}
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExpr world [] locals (qualifyExprF F (simpExpr fuel [] [] [] e)) h r h') :
    EvalExpr world [] locals (qualifyExprF F e) h r h' :=
  evalExpr_simpExpr_backward hnd hHas hProv hLib spec hWT hSigs fuel [] [] []
    ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
    hty henv ev

end SimpExprEval

end SimpExprProof


end IxCC.AiurBackend.InlineFuseProof
