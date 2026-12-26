import IxCCAiur.PartialEvalSValDefs

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.PartialEvalProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain evalFn_plain_inv)
open IxCC.AiurBackend.TypedLower
  (checkU8Fn checkU16Fn checkU24Fn checkU56Fn subBorrow56Fn split32_24Fn mul56Fn divmod56Fn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse (callsAny callsAnyList callsAnyArms patBoundVars pruneUnreachable)
open IxCC.AiurBackend.PartialEval

section SValOps

variable {F : Type} [Field F] [DecidableEq F]

/-! ### `reifySVal` Backward Soundness (Zero Original-Heap Allocation!) -/

theorem instanceName_nil (nm : String) :
    SourceSemantics.instanceName [] nm (some []) = nm := rfl

omit [DecidableEq F] in
theorem map_qualifyExpr_map_cast (es : List Expr) :
    (es.map qualifyExpr).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) =
      es.map (qualifyExprF F) := by
  simp [List.map_map, Function.comp_def, qualifyExprF]

mutual

theorem evalExprN_reifySVal_backward {wOpt : World F} {d : Nat}
    {locOpt : Environment F Nat} {hOpt1 hOpt2 hOrig : Heap F} :
    ∀ {sv : SVal} {vOrig vOpt : SourceValue F},
      SValDenotes hOpt1 hOrig locOpt sv vOrig →
      EvalExprN wOpt d [] locOpt (qualifyExprF F (reifySVal sv)) hOpt1 vOpt hOpt2 →
      ValEq hOpt2 hOrig hOpt2.length vOpt vOrig
  | .lit n, _, _, ⟨_, rfl⟩, ev => by
    simp only [reifySVal, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev
    rw [ValEq]
  | .subLit a b, _, _, ⟨_, _, rfl⟩, ev => by
    simp only [reifySVal, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | binary evl evr hop =>
      cases evl; cases evr
      simp only [evalBinOp, Except.ok.injEq] at hop
      subst hop; rw [ValEq]
  | .var y, _, _, ⟨vOpt', hf', hv⟩, ev => by
    simp only [reifySVal, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | var hf =>
      rw [hf'] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨_, rfl⟩ := hf; exact hv
  | .tuple svs, _, _, ⟨vs, rfl, hvs⟩, ev => by
    simp only [reifySVal, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | tuple hargs =>
      rw [map_qualifyExpr_map_cast] at hargs
      rw [ValEq]
      exact evalArgsN_reifySValList_backward hvs hargs
  | .array svs, _, _, ⟨vs, rfl, hvs⟩, ev => by
    simp only [reifySVal, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | array hargs =>
      rw [map_qualifyExpr_map_cast] at hargs
      rw [ValEq]
      exact evalArgsN_reifySValList_backward hvs hargs
  | .ctor en c svs, _, _, ⟨vs, rfl, hvs⟩, ev => by
    simp only [reifySVal, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
      Aiur.Generic.Expr.map] at ev
    cases ev with
    | construct hargs =>
      rw [map_qualifyExpr_map_cast] at hargs
      rw [ValEq, instanceName_nil]
      exact ⟨rfl, rfl, evalArgsN_reifySValList_backward hvs hargs⟩
  | .ptr inner, _, _, ⟨t, a, wOrig, rfl, ha, hty, hw⟩, ev => by
    simp only [reifySVal, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | store evInner =>
      have hwEq := evalExprN_reifySVal_backward hw evInner
      rw [ValEq]
      refine ⟨hwEq.type_eq.trans hty, by simp, _, wOrig, by simp, ha, rfl, hty, ?_⟩
      exact ValEq.mono (Heap.Extends.append_right _ _) (Heap.Extends.refl _) (Nat.le_refl _) hwEq

theorem evalArgsN_reifySValList_backward {wOpt : World F} {d : Nat}
    {locOpt : Environment F Nat} {hOpt1 hOpt2 hOrig : Heap F} :
    ∀ {svs : List SVal} {vsOrig vsOpt : List (SourceValue F)},
      SValListDenotes hOpt1 hOrig locOpt svs vsOrig →
      EvalArgsN wOpt d [] locOpt ((reifySValList svs).map (qualifyExprF F)) hOpt1 vsOpt hOpt2 →
      ValEqList hOpt2 hOrig hOpt2.length vsOpt vsOrig
  | [], [], _, _, ev => by
    cases ev; simp [ValEqList]
  | sv :: svs, v :: vs, _, ⟨hd, tl⟩, ev => by
    simp only [reifySValList, List.map_cons] at ev
    cases ev with
    | cons evHd evTl =>
      have hhd := evalExprN_reifySVal_backward hd evHd
      have tlM := SValListDenotes.mono_heaps evHd.heap_extends (Heap.Extends.refl _) tl
      have htl := evalArgsN_reifySValList_backward tlM evTl
      rw [ValEqList]
      exact ⟨hhd.mono_heaps evTl.heap_extends (Heap.Extends.refl _), htl⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => False.elim h

end

/-! ### Static Pattern Matching (`matchPatSVal`, `selectArmSVal`) Soundness -/

theorem constructorName_named_nil (nm : String) :
    SourceSemantics.constructorName [] (.named nm []) = nm := by
  simp [SourceSemantics.constructorName, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]

omit [DecidableEq F] in
theorem subLit_ne_lit (fc : FieldCompatible64 F) {n a b : Nat}
    (hn : n < natLimit) (hab : a < b) (hb : b < natLimit) :
    ((n : F) ≠ (a : F) - (b : F)) := by
  intro heq
  have heq' : ((n + b : Nat) : F) = (a : F) := by
    push_cast
    rw [heq]; ring
  have h1 : n + b < fieldBound64 := by unfold natLimit fieldBound64 at *; omega
  have h2 : a < fieldBound64 := by unfold natLimit fieldBound64 at *; omega
  have := fc.natCast_inj h1 h2 heq'
  omega

omit [Field F] [DecidableEq F] in
theorem matchListWith_attach {B : Type}
    (f : B → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (bs : List B) (vs : List (SourceValue F)) :
    matchListWith (fun pat value => f pat.val value) bs.attach vs =
      matchListWith f bs vs := by
  induction bs generalizing vs with
  | nil => cases vs <;> rfl
  | cons b bs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.attach_cons, matchListWith]
      have hmap :
          matchListWith (fun (pat : {x // x ∈ b :: bs}) value => f pat.val value)
            (bs.attach.map fun x => ⟨x.val, List.mem_cons_of_mem _ x.property⟩) vs =
          matchListWith (fun (pat : {x // x ∈ bs}) value => f pat.val value)
            bs.attach vs := by
        clear ih
        generalize bs.attach = xs
        induction xs generalizing vs with
        | nil => cases vs <;> rfl
        | cons a as iha =>
          cases vs with
          | nil => rfl
          | cons u us => simp only [List.map_cons, matchListWith, iha]
      rw [hmap, ih]

omit [Field F] [DecidableEq F] in
theorem matchListWith_map_attach {A B : Type}
    (f : B → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (g : A → B) (ps : List A) (vs : List (SourceValue F)) :
    matchListWith (fun pat value => f pat.val value) (ps.map g).attach vs =
      matchListWith (fun a value => f (g a) value) ps vs := by
  rw [matchListWith_attach]
  induction ps generalizing vs with
  | nil => cases vs <;> rfl
  | cons p ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs => simp only [List.map_cons, matchListWith, ih]

omit [DecidableEq F] in
theorem map_qualifyPat_map_cast (ps : List Pat) :
    (ps.map qualifyPat).map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)) =
      ps.map (qualifyPatF F) := by
  simp [List.map_map, Function.comp_def, qualifyPatF]

mutual

theorem matchPatSVal_sound (fc : FieldCompatible64 F) (w : World F)
    {hOpt hOrig : Heap F} {locOpt : Environment F Nat} :
    ∀ (p : Pat) (sv : SVal) (vOrig : SourceValue F),
      SValDenotes hOpt hOrig locOpt sv vOrig →
      match matchPatSVal p sv with
      | .matched sbinds =>
          ∃ origBinds, w.matchPattern [] hOrig (qualifyPatF F p) vOrig = .ok (some origBinds) ∧
            BindsDenote hOpt hOrig locOpt sbinds origBinds
      | .noMatch =>
          w.matchPattern [] hOrig (qualifyPatF F p) vOrig = .ok none
      | .unknown => True
  | .wildcard, _, _, _ =>
    ⟨[], by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith], trivial⟩
  | .bind x, sv, vOrig, hsv =>
    ⟨[(x, vOrig)],
      by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith],
      ⟨rfl, hsv, trivial⟩⟩
  | .literal n, .lit m, vOrig, ⟨hm, hv⟩ => by
    subst hv
    unfold matchPatSVal
    by_cases hlt : (n < natLimit && m < natLimit) = true
    · simp only [hlt, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      by_cases heq : (n == m) = true
      · simp only [heq, ↓reduceIte]
        have hnm : n = m := beq_iff_eq.mp heq
        subst hnm
        exact ⟨[], by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
          World.matchPattern, matchPatternWith, Aiur.Pattern.bindings], trivial⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hne : (n : F) ≠ (m : F) := fun h => by
          have := fc.natCast_inj56 hlt.1 hlt.2 h
          rw [this, beq_self_eq_true] at heq; exact heq rfl
        simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
          World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne]
    · simp [hlt]
  | .literal n, .subLit a b, vOrig, ⟨hab, hb, hv⟩ => by
    subst hv
    unfold matchPatSVal
    by_cases hcond : (n < natLimit && a < b && b < natLimit) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hne := subLit_ne_lit fc hcond.1.1 hcond.1.2 hcond.2
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
        World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne]
    · simp [hcond]
  | .literal _, .var _, _, _ => trivial
  | .literal _, .tuple _, vOrig, ⟨_, hv, _⟩
  | .literal _, .array _, vOrig, ⟨_, hv, _⟩
  | .literal _, .ctor _ _ _, vOrig, ⟨_, hv, _⟩
  | .literal _, .ptr _, vOrig, ⟨_, _, _, hv, _, _, _⟩ => by
    subst hv
    simp [matchPatSVal, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
  | .tuple ps, .tuple svs, vOrig, ⟨vs, hv, hvs⟩
  | .tuple ps, .array svs, vOrig, ⟨vs, hv, hvs⟩
  | .array ps, .tuple svs, vOrig, ⟨vs, hv, hvs⟩
  | .array ps, .array svs, vOrig, ⟨vs, hv, hvs⟩ => by
    subst hv
    unfold matchPatSVal
    have hlen : svs.length = vs.length := svalListDenotes_length_eq hvs
    by_cases hpeq : (ps.length == svs.length) = true
    · simp only [hpeq, ↓reduceIte]
      have hplen : ps.length = vs.length := (beq_iff_eq.mp hpeq).trans hlen
      have ih := matchPatListSVal_sound fc w ps svs vs hvs
      cases hm : matchPatListSVal ps svs with
      | matched sbinds =>
        rw [hm] at ih; dsimp only at ih
        obtain ⟨obs, hml, hbd⟩ := ih
        refine ⟨obs, ?_, hbd⟩
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, List.length_map, hplen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [map_qualifyPat_map_cast, matchListWith_map_attach]
        exact hml
      | noMatch =>
        rw [hm] at ih; dsimp only at ih
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, List.length_map, hplen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [map_qualifyPat_map_cast, matchListWith_map_attach]
        exact ih
      | unknown => trivial
    · simp only [hpeq, Bool.false_eq_true, ↓reduceIte]
      have hne : (ps.length != vs.length) = true := by
        rw [← hlen]; simp [bne, hpeq]
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, hne]
  | .tuple _, .var _, _, _ | .array _, .var _, _, _ => trivial
  | .tuple _, .lit _, vOrig, ⟨_, hv⟩ | .tuple _, .subLit _ _, vOrig, ⟨_, _, hv⟩
  | .tuple _, .ctor _ _ _, vOrig, ⟨_, hv, _⟩ | .tuple _, .ptr _, vOrig, ⟨_, _, _, hv, _, _, _⟩
  | .array _, .lit _, vOrig, ⟨_, hv⟩ | .array _, .subLit _ _, vOrig, ⟨_, _, hv⟩
  | .array _, .ctor _ _ _, vOrig, ⟨_, hv, _⟩ | .array _, .ptr _, vOrig, ⟨_, _, _, hv, _, _, _⟩ => by
    subst hv
    simp [matchPatSVal, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      World.matchPattern, matchPatternWith]
  | .construct ty c ps, sv, vOrig, hsv => by
    cases ty with
    | named tyNm targs =>
      cases targs with
      | nil =>
        cases sv with
        | ctor ty' c' svs =>
          rcases hsv with ⟨vs, rfl, hvs⟩
          unfold matchPatSVal
          have hlen := svalListDenotes_length_eq hvs
          by_cases hcond : (qualifyName tyNm == qualifyName ty' && c == c' && ps.length == svs.length) = true
          · simp only [hcond, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨hty, hc⟩, hplen⟩ := hcond
            have hplen' : ps.length = vs.length := hplen.trans hlen
            have ih := matchPatListSVal_sound fc w ps svs vs hvs
            cases hm : matchPatListSVal ps svs with
            | matched sbinds =>
              rw [hm] at ih; dsimp only at ih
              obtain ⟨obs, hml, hbd⟩ := ih
              refine ⟨obs, ?_, hbd⟩
              simp only [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, List.map_nil, constructorName_named_nil,
                List.length_map, hty, hc, hplen', bne_self_eq_false, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
              rw [map_qualifyPat_map_cast, matchListWith_map_attach]
              exact hml
            | noMatch =>
              rw [hm] at ih; dsimp only at ih
              simp only [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, List.map_nil, constructorName_named_nil,
                List.length_map, hty, hc, hplen', bne_self_eq_false, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
              rw [map_qualifyPat_map_cast, matchListWith_map_attach]
              exact ih
            | unknown => trivial
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            have hor : (qualifyName ty' != qualifyName tyNm || c' != c || ps.length != vs.length) = true := by
              rw [← hlen]
              by_cases h1 : qualifyName tyNm = qualifyName ty'
              · by_cases h2 : c = c'
                · by_cases h3 : ps.length = svs.length
                  · simp [h1, h2, h3] at hcond
                  · simp [bne, h3]
                · simp [bne, Ne.symm h2]
              · simp [bne, Ne.symm h1]
            simp [qualifyPatF, qualifyPat, qualifyTy, Aiur.Generic.Pattern.map,
              World.matchPattern, matchPatternWith, constructorName_named_nil, hor]
        | var _ => trivial
        | lit _ =>
          rcases hsv with ⟨_, rfl⟩
          simp [matchPatSVal, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith]
        | subLit _ _ =>
          rcases hsv with ⟨_, _, rfl⟩
          simp [matchPatSVal, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith]
        | tuple _ | array _ =>
          rcases hsv with ⟨_, rfl, _⟩
          simp [matchPatSVal, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith]
        | ptr _ =>
          rcases hsv with ⟨_, _, _, rfl, _, _, _⟩
          simp [matchPatSVal, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith]
      | cons _ _ => simp [matchPatSVal]
    | _ => simp [matchPatSVal]
  | .global _ _, _, _, _ | .orElse _ _ _, _, _, _ | .load _, _, _, _
  | .repeat _ _, _, _, _ | .record _ _, _, _, _ | .constructAs _ _ _ _, _, _, _ => by
    simp [matchPatSVal]
termination_by p _ _ _ => sizeOf p

theorem matchPatListSVal_sound (fc : FieldCompatible64 F) (w : World F)
    {hOpt hOrig : Heap F} {locOpt : Environment F Nat} :
    ∀ (ps : List Pat) (svs : List SVal) (vsOrig : List (SourceValue F)),
      SValListDenotes hOpt hOrig locOpt svs vsOrig →
      match matchPatListSVal ps svs with
      | .matched sbinds =>
          ∃ origBinds,
            matchListWith (fun p value => w.matchPattern [] hOrig (qualifyPatF F p) value)
              ps vsOrig = .ok (some origBinds) ∧
            BindsDenote hOpt hOrig locOpt sbinds origBinds
      | .noMatch =>
          matchListWith (fun p value => w.matchPattern [] hOrig (qualifyPatF F p) value)
            ps vsOrig = .ok none
      | .unknown => True
  | [], [], [], _ =>
    ⟨[], by simp [matchListWith, pure, Except.pure], trivial⟩
  | p :: ps, sv :: svs, v :: vs, ⟨hd, tl⟩ => by
    unfold matchPatListSVal
    have ih1 := matchPatSVal_sound fc w p sv v hd
    cases h1 : matchPatSVal p sv with
    | noMatch =>
      rw [h1] at ih1; dsimp only at ih1 ⊢
      unfold matchListWith; simp [ih1, bind, Except.bind]
    | unknown => trivial
    | matched b1 =>
      rw [h1] at ih1; dsimp only at ih1 ⊢
      obtain ⟨ob1, hm1, hb1⟩ := ih1
      have ih2 := matchPatListSVal_sound fc w ps svs vs tl
      cases h2 : matchPatListSVal ps svs with
      | noMatch =>
        rw [h2] at ih2; dsimp only at ih2 ⊢
        unfold matchListWith; simp [hm1, ih2, bind, Except.bind]
      | unknown => trivial
      | matched b2 =>
        rw [h2] at ih2; dsimp only at ih2 ⊢
        obtain ⟨ob2, hm2, hb2⟩ := ih2
        refine ⟨ob1 ++ ob2, ?_, hb1.append hb2⟩
        unfold matchListWith; simp [hm1, hm2, bind, Except.bind]
  | [], _ :: _, _ :: _, _ => by simp [matchPatListSVal, matchListWith, pure, Except.pure]
  | _ :: _, [], [], _ => by simp [matchPatListSVal, matchListWith, pure, Except.pure]
  | _, [], _ :: _, h | _, _ :: _, [], h => False.elim h
termination_by ps _ _ _ => sizeOf ps

end

theorem selectArmSVal_sound (fc : FieldCompatible64 F) (w : World F)
    {hOpt hOrig : Heap F} {locOpt : Environment F Nat}
    {sv : SVal} {vOrig : SourceValue F} {arms : List (Pat × Expr)}
    {sbinds : SEnv} {armBody : Expr}
    (hsv : SValDenotes hOpt hOrig locOpt sv vOrig)
    (hsel : selectArmSVal sv arms = some (sbinds, armBody)) :
    ∃ origBinds,
      SourceSemantics.selectArm w [] hOrig vOrig
        (arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) =
          .ok (some (origBinds, qualifyExprF F armBody)) ∧
      BindsDenote hOpt hOrig locOpt sbinds origBinds := by
  induction arms with
  | nil => cases hsel
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    unfold selectArmSVal at hsel
    have hm := matchPatSVal_sound fc w p sv vOrig hsv
    cases h1 : matchPatSVal p sv with
    | matched bs =>
      rw [h1] at hsel hm; dsimp only at hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨obs, hmp, hbd⟩ := hm
      refine ⟨obs, ?_, hbd⟩
      simp [SourceSemantics.selectArm, hmp, bind, Except.bind]
    | noMatch =>
      rw [h1] at hsel hm; dsimp only at hm
      obtain ⟨obs, hsel', hbd⟩ := ih hsel
      refine ⟨obs, ?_, hbd⟩
      simp [SourceSemantics.selectArm, hm, hsel', bind, Except.bind]
    | unknown => rw [h1] at hsel; cases hsel

/-! ### `freshPat` Pattern-Matching Lockstep Soundness -/

mutual

theorem matchPattern_binds_inRange_aux {w : World F} {h : Heap F} {lo hi : Nat} :
    ∀ {p : Pat} {v : SourceValue F} {bs : Environment F Nat},
      PatBindsInRange lo hi p →
      w.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) →
      ∀ kv ∈ bs, ∃ n, lo ≤ n ∧ n < hi ∧ kv.1 = peVarName n
  | .bind y, v, bs, ⟨n, hn1, hn2, hy⟩, hm => by
    subst hy
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm
    intro kv hkv; simp only [List.mem_singleton] at hkv; subst hkv
    exact ⟨n, hn1, hn2, rfl⟩
  | .wildcard, _, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro _ hmem; cases hmem
  | .literal x, v, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field y =>
      simp only [Aiur.Pattern.bindings] at hm
      split at hm
      · simp only [Option.some.injEq] at hm; subst hm; intro _ hmem; cases hmem
      · cases hm
    | _ => simp [Aiur.Pattern.bindings] at hm
  | .tuple ps, v, bs, hps, hm | .array ps, v, bs, hps, hm => by
    cases v with
    | tuple vs =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith] at hm
      split at hm
      · cases hm
      · rw [map_qualifyPat_map_cast, matchListWith_map_attach] at hm
        exact matchList_binds_inRange_aux ps vs hps hm
    | _ => simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith] at hm
  | .construct ty c ps, v, bs, hps, hm => by
    cases v with
    | construct en c' vs =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith] at hm
      split at hm
      · cases hm
      · rw [map_qualifyPat_map_cast, matchListWith_map_attach] at hm
        exact matchList_binds_inRange_aux ps vs hps hm
    | _ => simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith] at hm
  | .global _ _, _, _, h, _ | .orElse _ _ _, _, _, h, _ | .load _, _, _, h, _
  | .repeat _ _, _, _, h, _ | .record _ _, _, _, h, _ | .constructAs _ _ _ _, _, _, h, _ =>
    False.elim h

theorem matchList_binds_inRange_aux {w : World F} {h : Heap F} {lo hi : Nat} :
    ∀ (ps : List Pat) (vs : List (SourceValue F)) {bs : Environment F Nat},
      PatListBindsInRange lo hi ps →
      matchListWith (fun p value => w.matchPattern [] h (qualifyPatF F p) value)
        ps vs = .ok (some bs) →
      ∀ kv ∈ bs, ∃ n, lo ≤ n ∧ n < hi ∧ kv.1 = peVarName n
  | [], [], _, _, hm => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; intro _ hmem; cases hmem
  | p :: ps, v :: vs, _, ⟨hp, hps⟩, hm => by
    unfold matchListWith at hm
    cases h1 : w.matchPattern [] h (qualifyPatF F p) v with
    | error e => simp [h1, bind, Except.bind] at hm
    | ok opt1 =>
      simp only [h1, bind, Except.bind] at hm
      cases opt1 with
      | none => simp at hm
      | some b1 =>
        cases h2 : matchListWith (fun p value => w.matchPattern [] h (qualifyPatF F p) value) ps vs with
        | error e => simp [h2] at hm
        | ok opt2 =>
          simp only [h2] at hm
          cases opt2 with
          | none => simp at hm
          | some b2 =>
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
            subst hm
            intro kv hkv
            rcases List.mem_append.mp hkv with hmem1 | hmem2
            · exact matchPattern_binds_inRange_aux hp h1 kv hmem1
            · exact matchList_binds_inRange_aux ps vs hps h2 kv hmem2
  | [], _ :: _, _, _, hm | _ :: _, [], _, _, hm => by
    simp [matchListWith, pure, Except.pure] at hm

end

omit [Field F] [DecidableEq F] in
theorem find?_append_skip_of_binds_inRange {lo hi : Nat} {bs loc : Environment F Nat}
    (hbs : ∀ kv ∈ bs, ∃ n, lo ≤ n ∧ n < hi ∧ kv.1 = peVarName n)
    {y : String} (hy : NotPEGe lo y) :
    (bs ++ loc).find? (·.1 == y) = loc.find? (·.1 == y) := by
  induction bs with
  | nil => rfl
  | cons kv bs ih =>
    simp only [List.cons_append, List.find?]
    obtain ⟨n, hn, _, hkv⟩ := hbs kv List.mem_cons_self
    have hne : (kv.1 == y) = false := by
      cases h : (kv.1 == y) with
      | false => rfl
      | true =>
        have : y = peVarName n := (beq_iff_eq.mp h).symm.trans hkv
        exact absurd this (hy n hn)
    rw [hne]
    exact ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq))

omit [Field F] [DecidableEq F] in
theorem freshPatList_length (ps : List Pat) (st : PEState) :
    (freshPatList ps st).1.1.length = ps.length := by
  induction ps generalizing st with
  | nil => rfl
  | cons q qs ih =>
    rw [freshPatList]
    rcases _ : freshPat q st with ⟨⟨q', b1⟩, st1⟩
    have := ih st1
    rcases _ : freshPatList qs st1 with ⟨⟨qs', b2⟩, st2⟩
    simpa using this

omit [Field F] [DecidableEq F] in
theorem find?_append_of_some {α : Type} {p : α → Bool} {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.cons_append, List.find?] at h ⊢
    cases hpx : p x with
    | true => rw [hpx] at h; exact h
    | false => rw [hpx] at h; exact ih h

-- Matching the alpha-renamed pattern `p'` from `freshPat p st` on `vOpt` mirrors matching `p`
-- on `vOrig` (when `ValEq vOpt vOrig`), and `pBinds` denotes `origBinds` in any `locExt`
-- preserving every binding in `optBinds` within `[st.nextId, st'.nextId)`.
mutual

theorem freshPat_matchPattern_sound {wOpt wOrig : World F} {hOpt hOrig : Heap F}
    (haux : SameAuxWorld wOpt wOrig) :
    ∀ (p : Pat) (st : PEState) (vOpt vOrig : SourceValue F)
      (optRes : Option (Environment F Nat)),
      isSimplePat p = true →
      ValEq hOpt hOrig hOpt.length vOpt vOrig →
      wOpt.matchPattern [] hOpt (qualifyPatF F (freshPat p st).1.1) vOpt = .ok optRes →
      match optRes with
      | none => wOrig.matchPattern [] hOrig (qualifyPatF F p) vOrig = .ok none
      | some optBinds =>
          ∃ origBinds,
            wOrig.matchPattern [] hOrig (qualifyPatF F p) vOrig = .ok (some origBinds) ∧
            (∀ kv ∈ optBinds, ∃ n, st.nextId ≤ n ∧ n < (freshPat p st).2.nextId ∧ kv.1 = peVarName n) ∧
            ∀ (locExt : Environment F Nat),
              (∀ n v, st.nextId ≤ n → n < (freshPat p st).2.nextId →
                optBinds.find? (·.1 == peVarName n) = some (peVarName n, v) →
                locExt.find? (·.1 == peVarName n) = some (peVarName n, v)) →
              BindsDenote hOpt hOrig locExt (freshPat p st).1.2 origBinds
  | .bind x, st, vOpt, vOrig, optRes, _, hv, hm => by
    simp only [freshPat, allocFresh, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    subst hm
    refine ⟨[(x, vOrig)], by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      World.matchPattern, matchPatternWith], ?_, ?_⟩
    · intro kv hkv; simp only [List.mem_singleton] at hkv; subst hkv
      exact ⟨st.nextId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
    · intro locExt hloc
      refine ⟨rfl, ?_, trivial⟩
      refine ⟨vOpt, ?_, hv⟩
      exact hloc st.nextId vOpt (Nat.le_refl _) (Nat.lt_succ_self _) (by simp [List.find?])
  | .wildcard, st, vOpt, vOrig, optRes, _, _, hm => by
    simp only [freshPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      World.matchPattern, matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    subst hm
    exact ⟨[], by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
      World.matchPattern, matchPatternWith], (fun _ h => by cases h), fun _ _ => trivial⟩
  | .literal n, st, vOpt, vOrig, optRes, _, hv, hm => by
    simp only [freshPat] at hm ⊢
    have htr := matchPatternWith_valEq wOpt.constant wOpt.constDepth [] (qualifyPatF F (.literal n))
      vOpt vOrig optRes hv hm
    cases optRes with
    | none =>
      unfold World.matchPattern
      rw [← haux.constant_eq, ← haux.constDepth_eq]; exact htr
    | some optBinds =>
      obtain ⟨origBinds, hmOrig, hEq⟩ := htr
      have hnil : optBinds = [] := by
        cases vOpt with
        | field y =>
          simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
            matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, Except.ok.injEq] at hm
          split at hm
          · simp only [Option.some.injEq] at hm; exact hm.symm
          · cases hm
        | _ => simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, Aiur.Pattern.bindings] at hm
      subst hnil
      have hnil2 : origBinds = [] := by
        cases origBinds with
        | nil => rfl
        | cons _ _ => cases hEq.1
      subst hnil2
      exact ⟨[], by unfold World.matchPattern; rw [← haux.constant_eq, ← haux.constDepth_eq]; exact hmOrig,
        (fun _ h => by cases h), fun _ _ => trivial⟩
  | .tuple ps, st, vOpt, vOrig, optRes, hp, hv, hm
  | .array ps, st, vOpt, vOrig, optRes, hp, hv, hm => by
    unfold freshPat at hm ⊢
    rcases hf : freshPatList ps st with ⟨⟨ps', bs⟩, st'⟩
    rw [hf] at hm; dsimp only at hm ⊢
    cases vOpt with
    | tuple xsOpt =>
      cases vOrig with
      | tuple xsOrig =>
        rw [ValEq] at hv
        have hlenPs : ps'.length = ps.length := by
          have := freshPatList_length ps st
          rw [hf] at this; exact this
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, List.length_map] at hm
        rw [hlenPs] at hm
        split at hm
        · next hne =>
          simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
          have hne' : (ps.length != xsOrig.length) = true := by rw [← hv.length_eq]; exact hne
          simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
            matchPatternWith, hne']
        · next hne =>
          have hne' : ¬ (ps.length != xsOrig.length) = true := by rw [← hv.length_eq]; exact hne
          rw [map_qualifyPat_map_cast, matchListWith_map_attach] at hm
          have ih := freshPatList_matchPattern_sound haux ps st xsOpt xsOrig optRes hp hv
            (by rw [hf]; exact hm)
          rw [hf] at ih; dsimp only at ih
          cases optRes with
          | none =>
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, List.length_map, hne']
            rw [map_qualifyPat_map_cast, matchListWith_map_attach]
            exact ih
          | some optBinds =>
            obtain ⟨origBinds, hmOrig, hrange, hbd⟩ := ih
            refine ⟨origBinds, ?_, hrange, hbd⟩
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, List.length_map, hne']
            rw [map_qualifyPat_map_cast, matchListWith_map_attach]
            exact hmOrig
      | _ => simp [ValEq] at hv
    | field _ =>
      cases vOrig with
      | field _ =>
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]
      | _ => simp [ValEq] at hv
    | construct _ _ _ =>
      cases vOrig with
      | construct _ _ _ =>
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]
      | _ => simp [ValEq] at hv
    | ptr _ _ =>
      cases vOrig with
      | ptr _ _ =>
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]
      | _ => simp [ValEq] at hv
  | .construct ty c ps, st, vOpt, vOrig, optRes, hp, hv, hm => by
    unfold freshPat at hm ⊢
    rcases hf : freshPatList ps st with ⟨⟨ps', bs⟩, st'⟩
    rw [hf] at hm; dsimp only at hm ⊢
    cases vOpt with
    | construct en1 c1 xsOpt =>
      cases vOrig with
      | construct en2 c2 xsOrig =>
        rw [ValEq] at hv
        obtain ⟨rfl, rfl, hxs⟩ := hv
        have hlenPs : ps'.length = ps.length := by
          have := freshPatList_length ps st
          rw [hf] at this; exact this
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, List.length_map] at hm
        rw [hlenPs] at hm
        split at hm
        · next hne =>
          simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
          have hne' : (en1 != constructorName [] (qualifyTy ty) || c1 != c || ps.length != xsOrig.length) = true := by
            rw [← hxs.length_eq]; exact hne
          simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
            matchPatternWith, hne']
        · next hne =>
          have hne' : ¬ (en1 != constructorName [] (qualifyTy ty) || c1 != c || ps.length != xsOrig.length) = true := by
            rw [← hxs.length_eq]; exact hne
          rw [map_qualifyPat_map_cast, matchListWith_map_attach] at hm
          have ih := freshPatList_matchPattern_sound haux ps st xsOpt xsOrig optRes hp hxs
            (by rw [hf]; exact hm)
          rw [hf] at ih; dsimp only at ih
          cases optRes with
          | none =>
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, List.length_map, hne']
            rw [map_qualifyPat_map_cast, matchListWith_map_attach]
            exact ih
          | some optBinds =>
            obtain ⟨origBinds, hmOrig, hrange, hbd⟩ := ih
            refine ⟨origBinds, ?_, hrange, hbd⟩
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, List.length_map, hne']
            rw [map_qualifyPat_map_cast, matchListWith_map_attach]
            exact hmOrig
      | _ => simp [ValEq] at hv
    | field _ =>
      cases vOrig with
      | field _ =>
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]
      | _ => simp [ValEq] at hv
    | tuple _ =>
      cases vOrig with
      | tuple _ =>
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]
      | _ => simp [ValEq] at hv
    | ptr _ _ =>
      cases vOrig with
      | ptr _ _ =>
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]
      | _ => simp [ValEq] at hv
  | .global _ _, _, _, _, _, hp, _, _ | .orElse _ _ _, _, _, _, _, hp, _, _
  | .load _, _, _, _, _, hp, _, _ | .repeat _ _, _, _, _, _, hp, _, _
  | .record _ _, _, _, _, _, hp, _, _ | .constructAs _ _ _ _, _, _, _, _, hp, _, _ => by
    cases hp

theorem freshPatList_matchPattern_sound {wOpt wOrig : World F} {hOpt hOrig : Heap F}
    (haux : SameAuxWorld wOpt wOrig) :
    ∀ (ps : List Pat) (st : PEState) (vsOpt vsOrig : List (SourceValue F))
      (optRes : Option (Environment F Nat)),
      isSimplePatList ps = true →
      ValEqList hOpt hOrig hOpt.length vsOpt vsOrig →
      matchListWith (fun p value => wOpt.matchPattern [] hOpt (qualifyPatF F p) value)
        (freshPatList ps st).1.1 vsOpt = .ok optRes →
      match optRes with
      | none =>
          matchListWith (fun p value => wOrig.matchPattern [] hOrig (qualifyPatF F p) value)
            ps vsOrig = .ok none
      | some optBinds =>
          ∃ origBinds,
            matchListWith (fun p value => wOrig.matchPattern [] hOrig (qualifyPatF F p) value)
              ps vsOrig = .ok (some origBinds) ∧
            (∀ kv ∈ optBinds, ∃ n, st.nextId ≤ n ∧ n < (freshPatList ps st).2.nextId ∧ kv.1 = peVarName n) ∧
            ∀ (locExt : Environment F Nat),
              (∀ n v, st.nextId ≤ n → n < (freshPatList ps st).2.nextId →
                optBinds.find? (·.1 == peVarName n) = some (peVarName n, v) →
                locExt.find? (·.1 == peVarName n) = some (peVarName n, v)) →
              BindsDenote hOpt hOrig locExt (freshPatList ps st).1.2 origBinds
  | [], st, [], [], optRes, _, _, hm => by
    simp only [freshPatList, matchListWith, pure, Except.pure, Except.ok.injEq] at hm
    subst hm
    exact ⟨[], by simp [matchListWith], (fun _ h => by cases h), fun _ _ => trivial⟩
  | p :: ps, st, vOpt :: vsOpt, vOrig :: vsOrig, optRes, hp, hvs, hm => by
    simp only [isSimplePatList, Bool.and_eq_true] at hp
    rw [ValEqList] at hvs
    rw [freshPatList] at hm ⊢
    have hfp1 := freshPat_props p st hp.1
    rcases hf1 : freshPat p st with ⟨⟨p', b1⟩, st1⟩
    rw [hf1] at hfp1 hm; dsimp only at hfp1 hm ⊢
    have hfp2 := freshPatList_props ps st1 hp.2
    rcases hf2 : freshPatList ps st1 with ⟨⟨ps', b2⟩, st2⟩
    rw [hf2] at hfp2 hm; dsimp only at hfp2 hm ⊢
    unfold matchListWith at hm
    cases h1 : wOpt.matchPattern [] hOpt (qualifyPatF F p') vOpt with
    | error e => simp [h1, bind, Except.bind] at hm
    | ok opt1 =>
      simp only [h1, bind, Except.bind] at hm
      cases opt1 with
      | none =>
        simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
        have h1' := freshPat_matchPattern_sound haux p st vOpt vOrig none hp.1 hvs.1 (by rw [hf1]; exact h1)
        unfold matchListWith; simp [h1', bind, Except.bind]
      | some ob1 =>
        have ih1 := freshPat_matchPattern_sound haux p st vOpt vOrig (some ob1) hp.1 hvs.1
          (by rw [hf1]; exact h1)
        rw [hf1] at ih1; dsimp only at ih1
        obtain ⟨orig1, hm1', hr1, hbd1⟩ := ih1
        cases h2 : matchListWith (fun q value => wOpt.matchPattern [] hOpt (qualifyPatF F q) value)
            ps' vsOpt with
        | error e => simp [h2] at hm
        | ok opt2 =>
          simp only [h2] at hm
          cases opt2 with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
            have h2' := freshPatList_matchPattern_sound haux ps st1 vsOpt vsOrig none hp.2 hvs.2
              (by rw [hf2]; exact h2)
            unfold matchListWith; simp [hm1', h2', bind, Except.bind]
          | some ob2 =>
            simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
            have ih2 := freshPatList_matchPattern_sound haux ps st1 vsOpt vsOrig (some ob2) hp.2 hvs.2
              (by rw [hf2]; exact h2)
            rw [hf2] at ih2; dsimp only at ih2
            obtain ⟨orig2, hm2', hr2, hbd2⟩ := ih2
            refine ⟨orig1 ++ orig2, by unfold matchListWith; simp [hm1', hm2', bind, Except.bind], ?_, ?_⟩
            · intro kv hkv
              rcases List.mem_append.mp hkv with hmem1 | hmem2
              · obtain ⟨n, hn1, hn2, hEq⟩ := hr1 kv hmem1
                exact ⟨n, hn1, Nat.lt_of_lt_of_le hn2 hfp2.1, hEq⟩
              · obtain ⟨n, hn1, hn2, hEq⟩ := hr2 kv hmem2
                exact ⟨n, Nat.le_trans hfp1.1 hn1, hn2, hEq⟩
            · intro locExt hloc
              refine (hbd1 locExt ?_).append (hbd2 locExt ?_)
              · intro n v hn1 hn2 hf1'
                exact hloc n v hn1 (Nat.lt_of_lt_of_le hn2 hfp2.1) (find?_append_of_some hf1')
              · intro n v hn1 hn2 hf2'
                apply hloc n v (Nat.le_trans hfp1.1 hn1) hn2
                clear h1 hbd1 hloc
                induction ob1 with
                | nil => exact hf2'
                | cons kv tl ihob =>
                  simp only [List.cons_append, List.find?]
                  obtain ⟨m, _, hm2, hEq⟩ := hr1 kv List.mem_cons_self
                  have hne : (kv.1 == peVarName n) = false := by
                    cases hb : (kv.1 == peVarName n) with
                    | false => rfl
                    | true =>
                      have := peVarName_inj (hEq.symm.trans (beq_iff_eq.mp hb))
                      omega
                  rw [hne]
                  exact ihob (fun q hq => hr1 q (List.mem_cons_of_mem _ hq))
  | [], _, [], _ :: _, _, _, hvs, _ | [], _, _ :: _, [], _, _, hvs, _
  | _ :: _, _, [], _ :: _, _, _, hvs, _ | _ :: _, _, _ :: _, [], _, _, hvs, _ => by
    simp [ValEqList] at hvs
  | [], _, _ :: _, _ :: _, optRes, _, _, hm => by
    simp only [freshPatList, matchListWith, pure, Except.pure, Except.ok.injEq] at hm
    subst hm; rfl
  | p :: ps, st, [], [], optRes, _, _, hm => by
    rw [freshPatList] at hm
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq] at hm
    subst hm; rfl

end

/-! ### Residual ANF Prefix Evaluation (`EvalLetsN`, `wrapLets`, `wrapLetsTail`) -/

/-- Depth-bounded evaluation of a sequence of emitted residual ANF bindings `LetBinds`. -/
inductive EvalLetsN (w : World F) (d : Nat) :
    Environment F Nat → LetBinds → Heap F → Environment F Nat → Heap F → Prop where
  | nil {loc : Environment F Nat} {h : Heap F} :
      EvalLetsN w d loc [] h loc h
  | cons {loc0 loc1 : Environment F Nat} {p : Pat} {rhs : Expr} {rest : LetBinds}
      {h0 hM h1 : Heap F} {v : SourceValue F} {bs : Environment F Nat}
      (evRhs : EvalExprN w d [] loc0 (qualifyExprF F rhs) h0 v hM)
      (hMatch : w.matchPattern [] hM (qualifyPatF F p) v = .ok (some bs))
      (evRest : EvalLetsN w d (bs ++ loc0) rest hM loc1 h1) :
      EvalLetsN w d loc0 ((p, rhs) :: rest) h0 loc1 h1

theorem EvalLetsN.heap_extends {w : World F} {d : Nat}
    {loc0 loc1 : Environment F Nat} {bs : LetBinds} {h0 h1 : Heap F}
    (ev : EvalLetsN w d loc0 bs h0 loc1 h1) : Heap.Extends h0 h1 := by
  induction ev with
  | nil => exact Heap.Extends.refl _
  | cons evRhs _ _ ih => exact evRhs.heap_extends.trans ih

theorem EvalLetsN.append {w : World F} {d : Nat}
    {loc0 loc1 loc2 : Environment F Nat} {b1 b2 : LetBinds} {h0 h1 h2 : Heap F}
    (e1 : EvalLetsN w d loc0 b1 h0 loc1 h1)
    (e2 : EvalLetsN w d loc1 b2 h1 loc2 h2) :
    EvalLetsN w d loc0 (b1 ++ b2) h0 loc2 h2 := by
  induction e1 with
  | nil => exact e2
  | cons evRhs hm _ ih => exact .cons evRhs hm (ih e2)

theorem EvalLetsN.split_append {w : World F} {d : Nat}
    {loc0 loc2 : Environment F Nat} {b1 b2 : LetBinds} {h0 h2 : Heap F}
    (ev : EvalLetsN w d loc0 (b1 ++ b2) h0 loc2 h2) :
    ∃ loc1 h1, EvalLetsN w d loc0 b1 h0 loc1 h1 ∧ EvalLetsN w d loc1 b2 h1 loc2 h2 := by
  induction b1 generalizing loc0 h0 with
  | nil => exact ⟨loc0, h0, .nil, ev⟩
  | cons hd tl ih =>
    cases ev with
    | cons evRhs hm evRest =>
      obtain ⟨loc1, h1, e1, e2⟩ := ih evRest
      exact ⟨loc1, h1, .cons evRhs hm e1, e2⟩

theorem EvalLetsN.preserves_notPEGe {w : World F} {d lo hi : Nat}
    {loc0 loc1 : Environment F Nat} {binds : LetBinds} {h0 h1 : Heap F}
    (hrange : BindsInRange lo hi binds)
    (ev : EvalLetsN w d loc0 binds h0 loc1 h1) :
    ∀ y, NotPEGe lo y → loc1.find? (·.1 == y) = loc0.find? (·.1 == y) := by
  induction ev with
  | nil => intro _ _; rfl
  | cons _ hm _ ih =>
    intro y hy
    have hp := hrange _ List.mem_cons_self
    have hrest : BindsInRange lo hi _ := fun b hb => hrange b (List.mem_cons_of_mem _ hb)
    rw [ih hrest y hy]
    exact find?_append_skip_of_binds_inRange (matchPattern_binds_inRange_aux hp hm) hy

theorem evalExprN_wrapLets_inv {w : World F} {d : Nat}
    {loc0 : Environment F Nat} {binds : LetBinds} {tail : Expr}
    {h0 h2 : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc0 (qualifyExprF F (wrapLets binds tail)) h0 r h2) :
    ∃ loc1 h1,
      EvalLetsN w d loc0 binds h0 loc1 h1 ∧
      EvalExprN w d [] loc1 (qualifyExprF F tail) h1 r h2 := by
  induction binds generalizing loc0 h0 with
  | nil => exact ⟨loc0, h0, .nil, ev⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, rhs⟩
    simp only [wrapLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | letValue evRhs hm evBody =>
      obtain ⟨loc1, h1, evL, evT⟩ := ih evBody
      exact ⟨loc1, h1, .cons evRhs hm evL, evT⟩

theorem evalExprN_wrapLetsTail_inv {w : World F} {d : Nat}
    {loc0 : Environment F Nat} {binds : LetBinds} {tail : Expr}
    {h0 h2 : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc0 (qualifyExprF F (wrapLetsTail binds tail)) h0 r h2) :
    ∃ loc1 h1,
      EvalLetsN w d loc0 binds h0 loc1 h1 ∧
      EvalExprN w d [] loc1 (qualifyExprF F tail) h1 r h2 := by
  unfold wrapLetsTail at ev
  cases hrev : binds.reverse with
  | nil =>
    rw [hrev] at ev; dsimp only at ev
    exact evalExprN_wrapLets_inv ev
  | cons hd revRest =>
    rcases hd with ⟨p, rhs⟩
    rw [hrev] at ev
    cases p with
    | bind y =>
      cases tail with
      | var z =>
        dsimp only at ev
        by_cases hyz : (y == z) = true
        · simp only [hyz, ↓reduceIte] at ev
          have heq : y = z := beq_iff_eq.mp hyz
          subst heq
          have hbinds : binds = revRest.reverse ++ [(.bind y, rhs)] := by
            have := congrArg List.reverse hrev
            simpa using this
          rw [hbinds]
          obtain ⟨locM, hM, evPrefix, evRhs⟩ := evalExprN_wrapLets_inv ev
          refine ⟨(y, r) :: locM, h2, evPrefix.append (.cons (bs := [(y, r)]) evRhs ?_ .nil), ?_⟩
          · simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]
          · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
            exact .var (by simp [List.find?])
        · simp only [hyz, Bool.false_eq_true, ↓reduceIte] at ev
          exact evalExprN_wrapLets_inv ev
      | _ => exact evalExprN_wrapLets_inv ev
    | _ => exact evalExprN_wrapLets_inv ev

end SValOps


end IxCC.AiurBackend.PartialEvalProof
