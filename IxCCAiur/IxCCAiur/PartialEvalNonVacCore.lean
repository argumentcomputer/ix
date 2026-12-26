import IxCCAiur.PartialEvalProof
import IxCCAiur.WorldTransform
import Aiur.Generic.SymbolFacts

set_option autoImplicit false

namespace IxCC.AiurBackend.PartialEvalNonVac

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (WorldHasFn no_evalExit_of_plain)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldBound64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse (callsAny callsAnyList callsAnyArms pruneUnreachable)
open IxCC.AiurBackend.PartialEval
open IxCC.AiurBackend.PartialEvalProof
  (SameAuxWorld WorldHasFns WorldProvidesFn WorldProvidesFns WorldSub
   isProgQName isProgQName_qualified overlayWorld sameAuxWorld_overlayWorld
   qualified_inj find?_eq_of_nodup overlayWorld_hasFns overlayWorld_prepare_nonProg
   isSimplePat isCleanExpr isCleanList isCleanArms
   scopedExpr scopedList scopedArms NotPEGe SEnvNotPEGe SValNotPEGe SValListNotPEGe
   peExpr_syntax_props peExprList_syntax_props selectArmSVal_clean_and_scoped
   freshPat_props freshPat_matchPattern_sound matchPatSVal_sound matchPatSVal_notPEGe_aux
   selectArmSVal_sound lookup_ne_none_of_mem_map_fst map_fst_zip_eq svalListNotPEGe_iff_forall
   ValEq ValEqList valEqList_iff_forall₂ EnvValEq
   evalNeg_valEq evalBinOp_valEq projectValue_valEq sliceValue_valEq memberValue_valEq
   loadValue_valEq builtin_apply_valEq recordHead_order_valEq update_value_valEq
   matchPattern_valEq selectArm_valEq
   SValDenotes SValListDenotes EnvDenotes BindsDenote
   svalListDenotes_length_eq svalListDenotes_getElem?_some
   envDenotes_zip envDenotes_init instanceName_nil map_qualifyExpr_map_cast map_qualifyArms
   evalExprN_reifySVal_backward evalArgsN_reifySValList_backward
   find?_append_skip_of_binds_inRange find?_append_of_some
   EvalLetsN evalExprN_wrapLetsTail_inv evalLetsN_emitResidual_inv
   Arith56WorldSpec isCleanExpr_imp_isPlainExpr notPEGe_of_not_hasPEPrefix
   qualifyName_of_noDoubleColon callsAnyArms_of_mem mem_fns_of_mem_fnMap
   peFn_name peFn_params partialEvalFns_map_name)

/-! ## Section 1: Non-Vacuous Typed World Predicates & Real `Generic.Source` Bridge -/

section TypedWorldPreds0

/-- Core parameter signature of a lowered `Prog` function `f` after qualification. -/
def fnCoreParams (f : Fn) : List (String × Aiur.Ty) :=
  f.params.map fun (n, t) => (n, ((qualifyTy t).subst []).toCore)

/-- Core return type of a lowered `Prog` function `f` after qualification. -/
def fnCoreRet (f : Fn) : Aiur.Ty :=
  ((qualifyTy f.result).subst []).toCore

theorem fnCoreParams_map_fst (f : Fn) :
    (fnCoreParams f).map Prod.fst = f.params.map Prod.fst := by
  simp [fnCoreParams, List.map_map, Function.comp_def]

theorem fnCoreParams_length (f : Fn) :
    (fnCoreParams f).length = f.params.length := by
  simp [fnCoreParams]

theorem fnCoreParams_peFn (cfg : PEConfig) (fnMap : List (String × Fn)) (f : Fn) :
    fnCoreParams (peFn cfg fnMap f) = fnCoreParams f := by
  simp [fnCoreParams, peFn_params]

theorem fnCoreRet_peFn (cfg : PEConfig) (fnMap : List (String × Fn)) (f : Fn) :
    fnCoreRet (peFn cfg fnMap f) = fnCoreRet f := by
  unfold peFn fnCoreRet
  split <;> rfl

end TypedWorldPreds0

/- `ValEq` preserves `Generic.wellFormed` under any enum environment `enums`, even in the
presence of pointers and enum constructors. -/
section WellFormedValEq

variable {F : Type}

mutual

theorem ValEq.wellFormed_eq (enums : String → Option Aiur.EnumDecl)
    {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {v1 v2 : SourceValue F},
      ValEq hOpt hOrig b v1 v2 →
      Generic.wellFormed enums v1 = Generic.wellFormed enums v2
  | .field _, .field _, _ => by simp [Generic.wellFormed]
  | .ptr _ _, .ptr _ _, _ => by simp [Generic.wellFormed]
  | .tuple xs, .tuple ys, h => by
    rw [ValEq] at h
    simp only [Generic.wellFormed, ValEqList.map_wellFormed_eq enums h]
  | .construct en1 c1 xs, .construct en2 c2 ys, h => by
    rw [ValEq] at h
    obtain ⟨rfl, rfl, hxs⟩ := h
    simp only [Generic.wellFormed, ValEqList.map_type_eq hxs,
      ValEqList.map_wellFormed_eq enums hxs]
  | .field _, .tuple _, h | .field _, .construct _ _ _, h | .field _, .ptr _ _, h
  | .tuple _, .field _, h | .tuple _, .construct _ _ _, h | .tuple _, .ptr _ _, h
  | .construct _ _ _, .field _, h | .construct _ _ _, .tuple _, h | .construct _ _ _, .ptr _ _, h
  | .ptr _ _, .field _, h | .ptr _ _, .tuple _, h | .ptr _ _, .construct _ _ _, h => by
    simp [ValEq] at h
termination_by v1 _ _ => sizeOf v1

theorem ValEqList.map_wellFormed_eq (enums : String → Option Aiur.EnumDecl)
    {hOpt hOrig : Heap F} {b : Nat} :
    ∀ {xs ys : List (SourceValue F)},
      ValEqList hOpt hOrig b xs ys →
      xs.map (Generic.wellFormed enums) = ys.map (Generic.wellFormed enums)
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    rw [ValEqList] at h
    simp only [List.map_cons, ValEq.wellFormed_eq enums h.1,
      ValEqList.map_wellFormed_eq enums h.2]
  | [], _ :: _, h | _ :: _, [], h => by
    simp [ValEqList] at h
termination_by xs _ _ => sizeOf xs

end

theorem ValEqList.all_wellFormed_eq (enums : String → Option Aiur.EnumDecl)
    {hOpt hOrig : Heap F} {b : Nat} {xs ys : List (SourceValue F)}
    (h : ValEqList hOpt hOrig b xs ys) :
    (xs.map (Generic.wellFormed enums)).all id = (ys.map (Generic.wellFormed enums)).all id := by
  rw [ValEqList.map_wellFormed_eq enums h]

end WellFormedValEq

section TypedWorldPreds

variable {F : Type} [Field F] [DecidableEq F]

/-- A call symbol `m` is non-bogus if whenever it begins with `'$'` and decodes via
`Instance.ofSymbol m = .ok key`, `key.types` is non-empty (matching every symbol produced
by `SourceSemantics.instanceName` / `Instance.symbol` from non-`$` source identifiers). -/
def NonBogusSymbol (m : String) : Prop :=
  m.toList.head? = some '$' →
  ∀ key, Instance.ofSymbol m = .ok key → key.types ≠ []

theorem nonBogusSymbol_of_head_ne_dollar {m : String} (h : m.toList.head? ≠ some '$') :
    NonBogusSymbol m :=
  fun hdol => absurd hdol h

theorem nonBogusSymbol_qualified (nm : String) : NonBogusSymbol (qualified nm) :=
  nonBogusSymbol_of_head_ne_dollar (by simp [qualified, moduleName])

theorem ofSymbol_of_head_ne_dollar {m : String} (h : m.toList.head? ≠ some '$') :
    Instance.ofSymbol m = .ok ⟨m, []⟩ := by
  unfold Instance.ofSymbol
  cases hl : m.toList with
  | nil => rfl
  | cons c cs =>
    rw [hl] at h
    have hc : c ≠ '$' := by simpa using h
    simp [hc]

theorem nonBogusSymbol_ofSymbol_empty_types {m : String} {key : Instance}
    (hnb : NonBogusSymbol m) (hof : Instance.ofSymbol m = .ok key) (htp : key.types = []) :
    m = key.name := by
  have hne : m.toList.head? ≠ some '$' := fun hdol => hnb hdol key hof htp
  have hsym : Instance.ofSymbol m = .ok ⟨m, []⟩ := ofSymbol_of_head_ne_dollar hne
  rw [hsym, Except.ok.injEq] at hof
  exact congrArg Instance.name hof

theorem nonBogusSymbol_instanceName (types : Types) {nm : String}
    (hnd : nm.toList.head? ≠ some '$') (targs : Option (List Aiur.Generic.Ty)) :
    NonBogusSymbol (instanceName types nm targs) := by
  intro hdol key hof
  unfold instanceName at hdol hof
  set k : Instance := ⟨nm, (targs.getD []).map (Ty.subst types)⟩
  by_cases hemp : k.types = []
  · have hsym : k.symbol = nm := by
      unfold Instance.symbol; rw [hemp]; rfl
    rw [hsym] at hdol
    exact absurd hdol hnd
  · have hinv : Instance.ofSymbol k.symbol = .ok k :=
      Aiur.Generic.Instance.ofSymbol_symbol_of_ne_nil k hemp
    rw [hinv] at hof
    simp only [Except.ok.injEq] at hof
    subst hof
    exact hemp

mutual

/-- No `.call` node inside `e` has a target identifier starting with the reserved `'$'`. -/
def exprNoDollarCalls {α : Type} : Aiur.Generic.Expr α → Bool
  | .literal _ | .var _ | .global _ _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprNoDollarCallsList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => exprNoDollarCalls x
  | .binary _ l r | .letValue _ l r => exprNoDollarCalls l && exprNoDollarCalls r
  | .matchValue s arms => exprNoDollarCalls s && exprNoDollarCallsArms arms
  | .call nm _ xs => (nm.toList.head? != some '$') && exprNoDollarCallsList xs

def exprNoDollarCallsList {α : Type} : List (Aiur.Generic.Expr α) → Bool
  | [] => true
  | x :: xs => exprNoDollarCalls x && exprNoDollarCallsList xs

def exprNoDollarCallsArms {α : Type} :
    List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) → Bool
  | [] => true
  | (_, b) :: arms => exprNoDollarCalls b && exprNoDollarCallsArms arms

end

private theorem exprNoDollarCallsList_of_forall {α : Type} :
    ∀ {xs : List (Aiur.Generic.Expr α)},
      (∀ x ∈ xs, exprNoDollarCalls x = true) → exprNoDollarCallsList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [exprNoDollarCallsList, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self,
      exprNoDollarCallsList_of_forall (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem exprNoDollarCalls_constantExpr {α : Type} :
    ∀ c : Constant α, exprNoDollarCalls (constantExpr c) = true
  | .field _ => by simp [constantExpr, exprNoDollarCalls]
  | .ptr _ a => a.elim
  | .tuple xs => by
    simp only [constantExpr, exprNoDollarCalls]
    refine exprNoDollarCallsList_of_forall fun e he => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    have _ : sizeOf x < sizeOf (Value.tuple xs) := by
      have := List.sizeOf_lt_of_mem hx; simp [Value.tuple.sizeOf_spec]; omega
    exact exprNoDollarCalls_constantExpr x
  | .construct en c xs => by
    simp only [constantExpr, exprNoDollarCalls]
    refine exprNoDollarCallsList_of_forall fun e he => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    have _ : sizeOf x < sizeOf (Value.construct en c xs) := by
      have := List.sizeOf_lt_of_mem hx; simp [Value.construct.sizeOf_spec]; omega
    exact exprNoDollarCalls_constantExpr x
termination_by c => sizeOf c

/-- Every body prepared by `w` only invokes call targets whose source name does not begin with `'$'`. -/
def WorldNoDollarCalls (w : World F) : Prop :=
  ∀ m args types locs body, w.prepare m args = .ok (types, locs, body) → exprNoDollarCalls body = true

omit [Field F] in
/-- Any real `Generic.Source F` whose functions have no literal `$`-prefixed calls satisfies
`WorldNoDollarCalls s.world` (static lookup maps return `constantExpr`, which has no calls). -/
theorem worldNoDollarCalls_of_source (s : Generic.Source F)
    (hfns : ∀ f ∈ s.program.functions, exprNoDollarCalls f.body = true) :
    WorldNoDollarCalls s.world := by
  intro m args types locs body hprep
  simp only [Generic.Source.world, sourceWorld] at hprep
  cases hsf : s.program.sourceFunction? m with
  | none =>
    rw [hsf] at hprep; simp only [bind, Except.bind] at hprep
    cases hlm : lookupMap s.tables m args with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok val =>
      rw [hlm] at hprep; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨_, _, rfl⟩ := hprep
      exact exprNoDollarCalls_constantExpr val
  | some sf =>
    rw [hsf] at hprep; simp only [SourceFunction.prepare] at hprep
    split at hprep
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨_, _, rfl⟩ := hprep
      unfold Program.sourceFunction? at hsf
      cases hof : (Instance.ofSymbol m).toOption with
      | none => simp [hof] at hsf
      | some key =>
        rw [hof] at hsf; simp only [bind, Option.bind] at hsf
        cases hf : s.program.findFunction? key.name with
        | none => rw [hf] at hsf; cases hsf
        | some g =>
          rw [hf] at hsf; simp only at hsf
          cases ha : (arguments g.typeParams key.types).toOption with
          | none => rw [ha] at hsf; cases hsf
          | some ts =>
            rw [ha] at hsf; simp only [pure, Option.some.injEq] at hsf
            rw [← hsf]
            exact hfns g (List.mem_of_find?_eq_some hf)
    · cases hprep

/-- Strip unreachable bogus `$`-encoded 0-type-arg symbols from `w.prepare`. -/
def stripBogus (w : World F) : World F where
  prepare := fun m args =>
    if m.toList.head? = some '$' then
      match (Instance.ofSymbol m).toOption with
      | some key => if key.types.isEmpty then .error (.unknownFunction m) else w.prepare m args
      | none => w.prepare m args
    else w.prepare m args
  typed := w.typed
  constant := w.constant
  constDepth := w.constDepth

omit [Field F] [DecidableEq F] in
theorem sameAuxWorld_stripBogus (w : World F) : SameAuxWorld (stripBogus w) w := ⟨rfl, rfl, rfl⟩

omit [Field F] [DecidableEq F] in
theorem stripBogus_prepare_of_nonBogus (w : World F) {m : String} (hnb : NonBogusSymbol m)
    (args : List (SourceValue F)) :
    (stripBogus w).prepare m args = w.prepare m args := by
  unfold stripBogus; dsimp only
  by_cases hdol : m.toList.head? = some '$'
  · simp only [hdol, ↓reduceIte]
    cases hof : Instance.ofSymbol m with
    | error _ => simp [Except.toOption]
    | ok key =>
      have hne : key.types ≠ [] := hnb hdol key hof
      have hneB : key.types.isEmpty = false := by
        cases h : key.types with
        | nil => exact absurd h hne
        | cons _ _ => rfl
      simp [Except.toOption, hneB]
  · simp [hdol]

omit [Field F] [DecidableEq F] in
theorem stripBogus_prepare_nonBogus {w : World F} {m : String} {args : List (SourceValue F)}
    {res : Types × Environment F Nat × Aiur.Generic.Expr F}
    (hp : (stripBogus w).prepare m args = .ok res) :
    NonBogusSymbol m ∧ w.prepare m args = .ok res := by
  unfold stripBogus at hp; dsimp only at hp
  by_cases hdol : m.toList.head? = some '$'
  · simp only [hdol, ↓reduceIte] at hp
    cases hof : Instance.ofSymbol m with
    | error _ =>
      simp only [hof, Except.toOption] at hp
      exact ⟨fun _ k hk => (by rw [hof] at hk; cases hk), hp⟩
    | ok key =>
      simp only [hof, Except.toOption] at hp
      cases hemp : key.types.isEmpty with
      | true => simp [hemp] at hp
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hp
        refine ⟨fun _ k hk => ?_, hp⟩
        rw [hof, Except.ok.injEq] at hk; subst hk
        intro h0; rw [h0] at hemp; cases hemp
  · simp only [hdol, ↓reduceIte] at hp
    exact ⟨nonBogusSymbol_of_head_ne_dollar hdol, hp⟩

private theorem exprNoDollarCalls_list_mem {α : Type} :
    ∀ {xs : List (Aiur.Generic.Expr α)},
      exprNoDollarCallsList xs = true →
      ∀ {x : Aiur.Generic.Expr α}, x ∈ xs → exprNoDollarCalls x = true
  | [], _, _, hx => by cases hx
  | a :: as, h, x, hx => by
    simp only [exprNoDollarCallsList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hm
    · exact h.1
    · exact exprNoDollarCalls_list_mem h.2 hm

private theorem exprNoDollarCalls_arms_mem {α : Type} :
    ∀ {arms : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)},
      exprNoDollarCallsArms arms = true →
      ∀ {p : Aiur.Generic.Pattern α} {b : Aiur.Generic.Expr α},
        (p, b) ∈ arms → exprNoDollarCalls b = true
  | [], _, _, _, hm => by cases hm
  | (p0, b0) :: rest, h, p, b, hm => by
    simp only [exprNoDollarCallsArms, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with heq | hmem
    · simp only [Prod.mk.injEq] at heq
      rw [heq.2]; exact h.1
    · exact exprNoDollarCalls_arms_mem h.2 hmem

omit [Field F] in
private theorem selectArm_mem_body {w : World F} {types : Types} {h : Heap F} {v : SourceValue F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm w types h v arms = .ok (some (bs, body))) :
    ∃ p, (p, body) ∈ arms := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hs
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hs
    cases hm : w.matchPattern types h p v with
    | error _ => rw [hm] at hs; cases hs
    | ok opt =>
      rw [hm] at hs
      cases opt with
      | some _ =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨_, rfl⟩ := hs
        exact ⟨p, List.mem_cons_self⟩
      | none =>
        obtain ⟨p', hp'⟩ := ih hs
        exact ⟨p', List.mem_cons_of_mem _ hp'⟩

private theorem exprNoDollarCalls_mapM_constsToExpr {α : Type} :
    ∀ {ps : List (Aiur.Generic.Pattern α)} {es : List (Aiur.Generic.Expr α)},
      (∀ p ∈ ps, ∀ e, Consts.toExpr p = .ok e → exprNoDollarCalls e = true) →
      ps.mapM Consts.toExpr = .ok es →
      exprNoDollarCallsList es = true
  | [], es, _, hm => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
    subst hm; rfl
  | p :: ps, es, ih, hm => by
    simp only [List.mapM_cons, bind, Except.bind] at hm
    cases h1 : Consts.toExpr p with
    | error _ => rw [h1] at hm; cases hm
    | ok e =>
      rw [h1] at hm
      cases h2 : ps.mapM Consts.toExpr with
      | error _ => rw [h2] at hm; cases hm
      | ok es' =>
        rw [h2] at hm
        simp only [pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        simp only [exprNoDollarCallsList, Bool.and_eq_true]
        exact ⟨ih p List.mem_cons_self _ h1,
          exprNoDollarCalls_mapM_constsToExpr
            (fun q hq => ih q (List.mem_cons_of_mem _ hq)) h2⟩

private theorem exprNoDollarCalls_constsToExpr {α : Type} :
    ∀ {p : Aiur.Generic.Pattern α} {e : Aiur.Generic.Expr α},
      Consts.toExpr p = .ok e → exprNoDollarCalls e = true
  | .literal _, e, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .global _ _, e, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .wildcard, _, h | .bind _, _, h | .orElse _ _ _, _, h => by
    simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
  | .load p, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases h1 : Consts.toExpr p with
    | error _ => rw [h1] at h; cases h
    | ok e1 =>
      rw [h1] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [exprNoDollarCalls]
      exact exprNoDollarCalls_constsToExpr h1
  | .repeat p n, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases h1 : Consts.toExpr p with
    | error _ => rw [h1] at h; cases h
    | ok e1 =>
      rw [h1] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [exprNoDollarCalls]
      exact exprNoDollarCalls_constsToExpr h1
  | .tuple ps, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases h1 : ps.mapM Consts.toExpr with
    | error _ => rw [h1] at h; cases h
    | ok es =>
      rw [h1] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [exprNoDollarCalls]
      exact exprNoDollarCalls_mapM_constsToExpr (fun q hq _ hqOk => by
        have _ : sizeOf q < sizeOf (Aiur.Generic.Pattern.tuple ps) := by
          have := List.sizeOf_lt_of_mem hq; simp [Aiur.Generic.Pattern.tuple.sizeOf_spec]; omega
        exact exprNoDollarCalls_constsToExpr hqOk) h1
  | .array ps, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases h1 : ps.mapM Consts.toExpr with
    | error _ => rw [h1] at h; cases h
    | ok es =>
      rw [h1] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [exprNoDollarCalls]
      exact exprNoDollarCalls_mapM_constsToExpr (fun q hq _ hqOk => by
        have _ : sizeOf q < sizeOf (Aiur.Generic.Pattern.array ps) := by
          have := List.sizeOf_lt_of_mem hq; simp [Aiur.Generic.Pattern.array.sizeOf_spec]; omega
        exact exprNoDollarCalls_constsToExpr hqOk) h1
  | .record hd ps, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases h1 : ps.mapM Consts.toExpr with
    | error _ => rw [h1] at h; cases h
    | ok es =>
      rw [h1] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [exprNoDollarCalls]
      exact exprNoDollarCalls_mapM_constsToExpr (fun q hq _ hqOk => by
        have _ : sizeOf q < sizeOf (Aiur.Generic.Pattern.record hd ps) := by
          have := List.sizeOf_lt_of_mem hq; simp [Aiur.Generic.Pattern.record.sizeOf_spec]; omega
        exact exprNoDollarCalls_constsToExpr hqOk) h1
  | .constructAs params t c ps, e, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases h1 : ps.mapM Consts.toExpr with
    | error _ => rw [h1] at h; cases h
    | ok es =>
      rw [h1] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [exprNoDollarCalls]
      exact exprNoDollarCalls_mapM_constsToExpr (fun q hq _ hqOk => by
        have _ : sizeOf q < sizeOf (Aiur.Generic.Pattern.constructAs params t c ps) := by
          have := List.sizeOf_lt_of_mem hq; simp [Aiur.Generic.Pattern.constructAs.sizeOf_spec]; omega
        exact exprNoDollarCalls_constsToExpr hqOk) h1
  | .construct t c ps, e, h => by
    cases t with
    | named n ts =>
      simp only [Consts.toExpr, bind, Except.bind] at h
      cases h1 : ps.mapM Consts.toExpr with
      | error _ => rw [h1] at h; cases h
      | ok es =>
        rw [h1] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        simp only [exprNoDollarCalls]
        exact exprNoDollarCalls_mapM_constsToExpr (fun q hq _ hqOk => by
          have _ : sizeOf q < sizeOf (Aiur.Generic.Pattern.construct (.named n ts) c ps) := by
            have := List.sizeOf_lt_of_mem hq; simp [Aiur.Generic.Pattern.construct.sizeOf_spec]; omega
          exact exprNoDollarCalls_constsToExpr hqOk) h1
    | field | tuple _ | array _ _ | ptr _ | param _ =>
      simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
termination_by p _ _ => sizeOf p

mutual

private theorem evalExprN_to_stripBogus {w : World F} (hnd : WorldNoDollarCalls w) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {r : SourceValue F},
      exprNoDollarCalls e = true →
      EvalExprN w d types locals e h r h' →
      EvalExprN (stripBogus w) d types locals e h r h'
  | _, _, _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, _, _, .var hl => .var hl
  | _, _, _, _, _, _, _, _, .global hl hi v =>
    .global hl hi (evalExprN_to_stripBogus hnd (exprNoDollarCalls_constsToExpr hi) v)
  | _, _, _, _, _, _, _, he, .tuple xs =>
    .tuple (evalArgsN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, he, .array xs =>
    .array (evalArgsN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, he, .repeat x => .repeat (evalExprN_to_stripBogus hnd he x)
  | _, _, _, _, _, _, _, he, .index x hp => .index (evalExprN_to_stripBogus hnd he x) hp
  | _, _, _, _, _, _, _, he, .slice x hs => .slice (evalExprN_to_stripBogus hnd he x) hs
  | _, _, _, _, _, _, _, he, .builtin xs ha =>
    .builtin (evalArgsN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs) ha
  | _, _, _, _, _, _, _, he, .update xs hu =>
    .update (evalArgsN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs) hu
  | _, _, _, _, _, _, _, he, .record xs =>
    .record (evalArgsN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, he, .member x hm => .member (evalExprN_to_stripBogus hnd he x) hm
  | _, _, _, _, _, _, _, he, .construct xs =>
    .construct (evalArgsN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, he, .constructAs xs =>
    .constructAs (evalArgsN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, he, .project x hp => .project (evalExprN_to_stripBogus hnd he x) hp
  | _, _, _, _, _, _, _, he, .letValue v hm b => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    exact .letValue (evalExprN_to_stripBogus hnd he.1 v) hm (evalExprN_to_stripBogus hnd he.2 b)
  | _, _, _, _, _, _, _, he, .store v => .store (evalExprN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, he, .load v hl => .load (evalExprN_to_stripBogus hnd he v) hl
  | _, _, _, _, _, _, _, he, .hint k ht => .hint (evalExprN_to_stripBogus hnd he k) ht
  | _, _, _, _, _, _, _, he, .neg v hop => .neg (evalExprN_to_stripBogus hnd he v) hop
  | _, _, _, _, _, _, _, he, .binary l r hop => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    exact .binary (evalExprN_to_stripBogus hnd he.1 l) (evalExprN_to_stripBogus hnd he.2 r) hop
  | _, _, _, _, _, _, _, he, .call hlt xs c => by
    simp only [exprNoDollarCalls, Bool.and_eq_true, bne_iff_ne, ne_eq] at he
    exact .call hlt
      (evalArgsN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he.2 hx) xs)
      (evalFnN_to_stripBogus hnd (nonBogusSymbol_instanceName _ he.1 _) c)
  | _, _, _, _, _, _, _, he, .matchValue v hs b => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    obtain ⟨_, hmem⟩ := selectArm_mem_body hs
    exact .matchValue (evalExprN_to_stripBogus hnd he.1 v)
      (by rw [(sameAuxWorld_stripBogus w).selectArm_eq]; exact hs)
      (evalExprN_to_stripBogus hnd (exprNoDollarCalls_arms_mem he.2 hmem) b)
  | _, _, _, _, _, _, _, he, .block b => .block (evalExprN_to_stripBogus hnd he b)
  | _, _, _, _, _, _, _, he, .blockExit b => .blockExit (evalExitN_to_stripBogus hnd he b)

private theorem evalArgsN_to_stripBogus {w : World F} (hnd : WorldNoDollarCalls w) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      (∀ e ∈ es, exprNoDollarCalls e = true) →
      EvalArgsN w d types locals es h vs h' →
      EvalArgsN (stripBogus w) d types locals es h vs h'
  | _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, hes, .cons hd tl =>
    .cons (evalExprN_to_stripBogus hnd (hes _ List.mem_cons_self) hd)
      (evalArgsN_to_stripBogus hnd (fun e he => hes e (List.mem_cons_of_mem _ he)) tl)

theorem evalFnN_to_stripBogus {w : World F} (hnd : WorldNoDollarCalls w) :
    ∀ {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F},
      NonBogusSymbol nm →
      EvalFnN w d nm args h r h' →
      EvalFnN (stripBogus w) d nm args h r h'
  | _, _, _, _, _, _, hnb, .intro hp b =>
    .intro (by rw [stripBogus_prepare_of_nonBogus w hnb]; exact hp)
      (evalExprN_to_stripBogus hnd (hnd _ _ _ _ _ hp) b)
  | _, _, _, _, _, _, hnb, .returned hp b =>
    .returned (by rw [stripBogus_prepare_of_nonBogus w hnb]; exact hp)
      (evalExitN_to_stripBogus hnd (hnd _ _ _ _ _ hp) b)

private theorem evalExitN_to_stripBogus {w : World F} (hnd : WorldNoDollarCalls w) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      exprNoDollarCalls e = true →
      EvalExitN w d types locals e h t r h' →
      EvalExitN (stripBogus w) d types locals e h t r h'
  | _, _, _, _, _, _, _, _, he, .exit v => .exit (evalExprN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .exitPayload v => .exitPayload (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .fromBlock hd b => .fromBlock hd (evalExitN_to_stripBogus hnd he b)
  | _, _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    .fromGlobal hl hi (evalExitN_to_stripBogus hnd (exprNoDollarCalls_constsToExpr hi) v)
  | _, _, _, _, _, _, _, _, he, .fromTuple xs =>
    .fromTuple (evalArgsExitN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, _, he, .fromArray xs =>
    .fromArray (evalArgsExitN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, _, he, .fromRepeat v => .fromRepeat (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .fromIndex v => .fromIndex (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .fromSlice v => .fromSlice (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .fromBuiltin xs =>
    .fromBuiltin (evalArgsExitN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, _, he, .fromUpdate xs =>
    .fromUpdate (evalArgsExitN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, _, he, .fromRecord xs =>
    .fromRecord (evalArgsExitN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, _, he, .fromMember v => .fromMember (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .fromConstruct xs =>
    .fromConstruct (evalArgsExitN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, _, he, .fromConstructAs xs =>
    .fromConstructAs (evalArgsExitN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he hx) xs)
  | _, _, _, _, _, _, _, _, he, .fromProject v => .fromProject (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .fromLetValue v => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    exact .fromLetValue (evalExitN_to_stripBogus hnd he.1 v)
  | _, _, _, _, _, _, _, _, he, .letBody v hm b => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    exact .letBody (evalExprN_to_stripBogus hnd he.1 v) hm (evalExitN_to_stripBogus hnd he.2 b)
  | _, _, _, _, _, _, _, _, he, .fromStore v => .fromStore (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .fromLoad v => .fromLoad (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .fromHint v => .fromHint (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .fromNeg v => .fromNeg (evalExitN_to_stripBogus hnd he v)
  | _, _, _, _, _, _, _, _, he, .binaryLeft v => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    exact .binaryLeft (evalExitN_to_stripBogus hnd he.1 v)
  | _, _, _, _, _, _, _, _, he, .binaryRight l r => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    exact .binaryRight (evalExprN_to_stripBogus hnd he.1 l) (evalExitN_to_stripBogus hnd he.2 r)
  | _, _, _, _, _, _, _, _, he, .fromCall xs => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    exact .fromCall (evalArgsExitN_to_stripBogus hnd (fun _ hx => exprNoDollarCalls_list_mem he.2 hx) xs)
  | _, _, _, _, _, _, _, _, he, .fromMatchValue v => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    exact .fromMatchValue (evalExitN_to_stripBogus hnd he.1 v)
  | _, _, _, _, _, _, _, _, he, .matchBody v hs b => by
    simp only [exprNoDollarCalls, Bool.and_eq_true] at he
    obtain ⟨_, hmem⟩ := selectArm_mem_body hs
    exact .matchBody (evalExprN_to_stripBogus hnd he.1 v)
      (by rw [(sameAuxWorld_stripBogus w).selectArm_eq]; exact hs)
      (evalExitN_to_stripBogus hnd (exprNoDollarCalls_arms_mem he.2 hmem) b)

private theorem evalArgsExitN_to_stripBogus {w : World F} (hnd : WorldNoDollarCalls w) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      (∀ e ∈ es, exprNoDollarCalls e = true) →
      EvalArgsExitN w d types locals es h t r h' →
      EvalArgsExitN (stripBogus w) d types locals es h t r h'
  | _, _, _, _, _, _, _, _, hes, .head v =>
    .head (evalExitN_to_stripBogus hnd (hes _ List.mem_cons_self) v)
  | _, _, _, _, _, _, _, _, hes, .tail hd tl =>
    .tail (evalExprN_to_stripBogus hnd (hes _ List.mem_cons_self) hd)
      (evalArgsExitN_to_stripBogus hnd (fun e he => hes e (List.mem_cons_of_mem _ he)) tl)

end

/-- Non-vacuous typed replacement for `PartialEvalProof.PrepareSameOnNonProg`:
on non-`Prog::` non-bogus calls `m` (both typed library functions via `SourceFunction.prepare`
and value-dispatched static lookup maps via `lookupMap`), `ValEqList`-related arguments
prepare to the exact same `(types, body)` with `EnvValEq`-related local environments. -/
def PrepareSameOnNonProgTyped (wOpt wOrig : World F) : Prop :=
  ∀ (h1 h2 : Heap F) (b : Nat) (m : String)
    (args1 args2 : List (SourceValue F)) (types : Types) (loc1 : Environment F Nat)
    (body : Aiur.Generic.Expr F),
    isProgQName m = false →
    NonBogusSymbol m →
    ValEqList h1 h2 b args1 args2 →
    wOpt.prepare m args1 = .ok (types, loc1, body) →
    ∃ loc2 : Environment F Nat,
      wOrig.prepare m args2 = .ok (types, loc2, body) ∧
      EnvValEq h1 h2 b loc1 loc2

/-- Non-vacuous typed replacement for `PartialEvalProof.PrepareClosedOnProg`:
any `Prog::` call outside `optFns` prepared in `wOpt` prepares identically in `wOrig` on
`ValEqList`-related arguments with `EnvValEq`-related locals. -/
def PrepareClosedOnProgTyped (wOpt wOrig : World F) (optFns : List Fn) : Prop :=
  ∀ (h1 h2 : Heap F) (b : Nat) (m : String)
    (args1 args2 : List (SourceValue F)) (types : Types) (loc1 : Environment F Nat)
    (body : Aiur.Generic.Expr F),
    isProgQName m = true →
    (∀ f ∈ optFns, qualified f.name ≠ m) →
    ValEqList h1 h2 b args1 args2 →
    wOpt.prepare m args1 = .ok (types, loc1, body) →
    ∃ loc2 : Environment F Nat,
      wOrig.prepare m args2 = .ok (types, loc2, body) ∧
      EnvValEq h1 h2 b loc1 loc2

omit [Field F] in
/-- Core lemma: if two `Generic.Source F` worlds agree on `sourceFunction? m`, `enum?`, and
`lookupMap` for a callable `m`, then `ValEqList`-related arguments prepare identically with
`EnvValEq`-related locals (covering BOTH typed `SourceFunction.prepare` AND value-dispatched
static lookup maps like `U8Byte::check` / `UInt8::raw_xor`). -/
theorem sourceWorld_prepare_valEq {sOpt sOrig : Generic.Source F} {m : String}
    (hfn : sOpt.program.sourceFunction? m = sOrig.program.sourceFunction? m)
    (henum : sOpt.program.enum? = sOrig.program.enum?)
    (hmap : ∀ args : List (SourceValue F), lookupMap sOpt.tables m args = lookupMap sOrig.tables m args)
    {h1 h2 : Heap F} {b : Nat} {args1 args2 : List (SourceValue F)}
    {types : Types} {loc1 : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hargs : ValEqList h1 h2 b args1 args2)
    (hprep : sOpt.world.prepare m args1 = .ok (types, loc1, body)) :
    ∃ loc2 : Environment F Nat,
      sOrig.world.prepare m args2 = .ok (types, loc2, body) ∧
      EnvValEq h1 h2 b loc1 loc2 := by
  simp only [Generic.Source.world, sourceWorld] at hprep ⊢
  rw [← hfn]
  cases hsf : sOpt.program.sourceFunction? m with
  | some sf =>
    rw [hsf] at hprep
    simp only [SourceFunction.prepare] at hprep ⊢
    rw [← henum]
    have hty : args1.map Value.type = args2.map Value.type := ValEqList.map_type_eq hargs
    have hwf : (args1.map (Generic.wellFormed sOpt.program.enum?)).all id =
        (args2.map (Generic.wellFormed sOpt.program.enum?)).all id :=
      ValEqList.all_wellFormed_eq sOpt.program.enum? hargs
    split at hprep
    · rename_i hcond
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      rw [← hty, ← hwf]
      simp only [hcond]
      exact ⟨(sf.params.map Prod.fst).zip args2, rfl, EnvValEq.zip hargs⟩
    · cases hprep
  | none =>
    rw [hsf] at hprep
    simp only [bind, Except.bind] at hprep ⊢
    cases hlm : lookupMap sOpt.tables m args1 with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok val =>
      rw [hlm] at hprep
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      obtain ⟨_, key, _, _, _, hkey, _, _⟩ := Aiur.lookupMap_spec hlm
      have hkeyEq : (key.toValue : SourceValue F) = Value.tuple args1 :=
        Aiur.Value.toConstant_spec hkey
      have htupPf : (Value.tuple args1).pointerFree = true := by
        rw [← hkeyEq]; exact Aiur.Constant.toValue_pointerFree key
      have hargsPf : ∀ a ∈ args1, a.pointerFree = true := by
        intro a ha
        simp only [Value.pointerFree, List.all_eq_true, id_eq, List.mem_map] at htupPf
        exact htupPf a.pointerFree ⟨a, ha, rfl⟩
      have hargsEq : args1 = args2 := ValEqList.eq_of_pointerFree hargsPf hargs
      rw [← hargsEq, ← hmap args1, hlm]
      exact ⟨[], rfl, EnvValEq.nil h1 h2 b⟩

omit [Field F] in
/-- **Constructive Non-Vacuity Theorem (`prepareSameOnNonProgTyped_of_sameSourceNonProg`)**:
any two real `Aiur.Generic.Source F` worlds sharing the same non-`Prog::` functions, enums,
and static lookup maps (with non-generic `Prog::` functions) constructively satisfy
`PrepareSameOnNonProgTyped`. -/
theorem prepareSameOnNonProgTyped_of_sameSourceNonProg {sOpt sOrig : Generic.Source F}
    (hfn : ∀ nm, isProgQName nm = false →
      sOpt.program.findFunction? nm = sOrig.program.findFunction? nm)
    (hngOpt : ∀ f ∈ sOpt.program.functions, isProgQName f.name = true → f.typeParams = [])
    (hngOrig : ∀ f ∈ sOrig.program.functions, isProgQName f.name = true → f.typeParams = [])
    (henum : sOpt.program.enum? = sOrig.program.enum?)
    (hmap : ∀ (m : String) (args : List (SourceValue F)), isProgQName m = false → NonBogusSymbol m →
      lookupMap sOpt.tables m args = lookupMap sOrig.tables m args) :
    PrepareSameOnNonProgTyped sOpt.world sOrig.world := by
  intro h1 h2 b m args1 args2 types loc1 body hnp hnb hargs hprep
  have hsfEq : sOpt.program.sourceFunction? m = sOrig.program.sourceFunction? m := by
    unfold Program.sourceFunction?
    cases hof : Instance.ofSymbol m with
    | error _ => simp [Except.toOption]
    | ok key =>
      simp only [Except.toOption, bind, Option.bind]
      cases hkp : isProgQName key.name with
      | false => rw [hfn key.name hkp]
      | true =>
        have hdol : m.toList.head? = some '$' := by
          by_contra hne
          have hsym : Instance.ofSymbol m = .ok ⟨m, []⟩ := by
            unfold Instance.ofSymbol
            cases hl : m.toList with
            | nil => rfl
            | cons c cs =>
              rw [hl] at hne
              have hc : c ≠ '$' := by simpa using hne
              simp [hc]
          rw [hsym, Except.ok.injEq] at hof
          subst hof
          rw [hnp] at hkp; cases hkp
        have hneTypes : key.types ≠ [] := hnb hdol key hof
        have hlenNe : (0 != key.types.length) = true := by
          have hpos : 0 < key.types.length := List.length_pos_of_ne_nil hneTypes
          simp [Nat.ne_of_lt hpos]
        have hNone : ∀ (p : Generic.Program F),
            (∀ f ∈ p.functions, isProgQName f.name = true → f.typeParams = []) →
            (p.findFunction? key.name >>= fun g =>
              (arguments g.typeParams key.types).toOption >>= fun ts =>
                some ({ types := ts, params := g.params.map fun (n, t) => (n, (t.subst ts).toCore), body := g.body } : SourceFunction F)) = none := by
          intro p hng
          cases hf : p.findFunction? key.name with
          | none => rfl
          | some g =>
            have hmem : g ∈ p.functions := List.mem_of_find?_eq_some hf
            have hnm : g.name = key.name := by simpa using List.find?_some hf
            have htp : g.typeParams = [] := hng g hmem (by rw [hnm]; exact hkp)
            have harg : (arguments g.typeParams key.types).toOption = none := by
              simp [arguments, htp, hlenNe, throw, throwThe, MonadExceptOf.throw, Except.toOption]
            simp [harg]
        exact (hNone sOpt.program hngOpt).trans (hNone sOrig.program hngOrig).symm
  exact sourceWorld_prepare_valEq hsfEq henum (fun a => hmap m a hnp hnb) hargs hprep

omit [Field F] in
/-- Convenience specialization of `prepareSameOnNonProgTyped_of_sameSourceNonProg` when
both sources share identical static tables `sOpt.tables = sOrig.tables`. -/
theorem prepareSameOnNonProgTyped_of_sameTables {sOpt sOrig : Generic.Source F}
    (hfn : ∀ nm, isProgQName nm = false →
      sOpt.program.findFunction? nm = sOrig.program.findFunction? nm)
    (hngOpt : ∀ f ∈ sOpt.program.functions, isProgQName f.name = true → f.typeParams = [])
    (hngOrig : ∀ f ∈ sOrig.program.functions, isProgQName f.name = true → f.typeParams = [])
    (henum : sOpt.program.enum? = sOrig.program.enum?)
    (htables : sOpt.tables = sOrig.tables) :
    PrepareSameOnNonProgTyped sOpt.world sOrig.world :=
  prepareSameOnNonProgTyped_of_sameSourceNonProg hfn hngOpt hngOrig henum
    (fun _ _ _ _ => by rw [htables])

omit [Field F] in
/-- Constructive `PrepareClosedOnProgTyped` for any two real `Generic.Source F` worlds that
agree on `Prog::` callables outside `optFns` (in particular, vacuously satisfied when all
`Prog::` functions in `sOpt` belong to `optFns` and no `Prog::` maps exist). -/
theorem prepareClosedOnProgTyped_of_sameSource {sOpt sOrig : Generic.Source F} {optFns : List Fn}
    (hfn : ∀ m, isProgQName m = true → (∀ f ∈ optFns, qualified f.name ≠ m) →
      sOpt.program.sourceFunction? m = sOrig.program.sourceFunction? m)
    (henum : sOpt.program.enum? = sOrig.program.enum?)
    (hmap : ∀ (m : String) (args : List (SourceValue F)), isProgQName m = true → (∀ f ∈ optFns, qualified f.name ≠ m) →
      lookupMap sOpt.tables m args = lookupMap sOrig.tables m args) :
    PrepareClosedOnProgTyped sOpt.world sOrig.world optFns := by
  intro h1 h2 b m args1 args2 types loc1 body hp hnot hargs hprep
  exact sourceWorld_prepare_valEq (hfn m hp hnot) henum (fun a => hmap m a hp hnot) hargs hprep

/-- Typed inversion of `world.prepare` matching `SourceFunction.prepare` parameter type and
`Generic.wellFormed` checks verbatim. -/
def WorldHasFnTyped (enums : String → Option Aiur.EnumDecl) (world : World F) (nm : String)
    (params : List (String × Aiur.Ty)) (body : Aiur.Generic.Expr F) : Prop :=
  ∀ args types locals expr,
    world.prepare nm args = .ok (types, locals, expr) →
    types = [] ∧
    args.map Value.type = params.map Prod.snd ∧
    (∀ a ∈ args, Generic.wellFormed enums a = true) ∧
    locals = (params.map Prod.fst).zip args ∧
    expr = body

/-- Every function in `fns` satisfies `WorldHasFnTyped` in `world` under `Prog::<name>`. -/
def WorldHasFnsTyped (enums : String → Option Aiur.EnumDecl) (world : World F) (fns : List Fn) :
    Prop :=
  ∀ f ∈ fns, WorldHasFnTyped enums world (qualified f.name) (fnCoreParams f) (qualifyExprF F f.body)

omit [Field F] [DecidableEq F] in
theorem WorldHasFnTyped.toWorldHasFn {enums : String → Option Aiur.EnumDecl} {world : World F}
    {nm : String} {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (h : WorldHasFnTyped enums world nm params body) :
    WorldHasFn world nm (params.map Prod.fst) body := by
  intro args types locals expr hprep
  obtain ⟨rfl, hty, _, rfl, rfl⟩ := h args types locals expr hprep
  have hlen : args.length = (params.map Prod.fst).length := by
    have := congrArg List.length hty
    simpa using this
  exact ⟨rfl, hlen, rfl, rfl⟩

omit [DecidableEq F] in
theorem WorldHasFnsTyped.toWorldHasFns {enums : String → Option Aiur.EnumDecl} {world : World F}
    {fns : List Fn} (h : WorldHasFnsTyped enums world fns) : WorldHasFns world fns := by
  intro f hf
  have hf' := (h f hf).toWorldHasFn
  rwa [fnCoreParams_map_fst] at hf'

omit [Field F] in
/-- Any non-generic function in a real `Generic.Source F` satisfies `WorldHasFnTyped` on
`s.world` (for arbitrary parameter types, including enums). -/
theorem worldHasFnTyped_of_findFunction (s : Generic.Source F) {nm : String}
    {f : Generic.Function F} (hnoDollar : nm.toList.head? ≠ some '$')
    (hfind : s.program.findFunction? nm = some f) (htp : f.typeParams = []) :
    WorldHasFnTyped s.program.enum? s.world nm
      (f.params.map fun (n, t) => (n, (t.subst []).toCore)) f.body := by
  intro args types locals expr hprep
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs =>
      rw [hl] at hnoDollar
      have hc : c ≠ '$' := by simpa using hnoDollar
      simp [hc]
  have hsf : s.program.sourceFunction? nm =
      some { types := [], params := f.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := f.body } := by
    unfold Program.sourceFunction?
    rw [hsym]
    simp [Except.toOption, hfind, arguments, htp, pure, Except.pure, bind, Except.bind]
  simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
  split at hprep
  · rename_i hcond
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    refine ⟨rfl, hcond.1.symm, ?_, rfl, rfl⟩
    intro a ha
    have hall := List.all_eq_true.mp hcond.2
    exact hall (Generic.wellFormed s.program.enum? a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · cases hprep

/-- Typed constructive function availability matching `SourceFunction.prepare` parameter
type checks, reusing `InlineFuseProof.WorldProvidesFnTyped`. -/
def WorldProvidesFnsTyped (world : World F) (fns : List Fn) : Prop :=
  ∀ f ∈ fns, InlineFuseProof.WorldProvidesFnTyped world (qualified f.name)
    (fnCoreParams f) (qualifyExprF F f.body)

/-- Constructive `WorldProvidesFnsTyped` for any real `Generic.Source F` whose `Prog::`
functions are non-generic with enum-free core parameter types, delegating directly to
`InlineFuseProof.worldProvidesFnTyped_of_findFunction`. -/
theorem worldProvidesFnsTyped_of_source (s : Generic.Source F) (fns : List Fn)
    (hmem : ∀ f ∈ fns, ∃ g : Generic.Function F,
      s.program.findFunction? (qualified f.name) = some g ∧
      g.typeParams = [] ∧
      g.params = (f.params.map fun (n, t) => (n, qualifyTy t)) ∧
      g.body = qualifyExprF F f.body ∧
      ∀ p ∈ g.params, InlineFuseProof.isEnumFreeCoreTy (p.2.subst []).toCore = true) :
    WorldProvidesFnsTyped s.world fns := by
  intro f hf
  obtain ⟨g, hfind, htp, hparams, hbody, hef⟩ := hmem f hf
  have hnoDollar : (qualified f.name).toList.head? ≠ some '$' := by
    simp [qualified, moduleName]
  have hprov := InlineFuseProof.worldProvidesFnTyped_of_findFunction s hnoDollar hfind htp hef
  have hparEq : (g.params.map fun (n, t) => (n, (t.subst []).toCore)) = fnCoreParams f := by
    rw [hparams]
    simp [fnCoreParams, List.map_map, Function.comp_def]
  rw [hparEq, hbody] at hprov
  exact hprov

/-! ### Depth-Preserving `WorldSub` Lifting & Typed Overlay World -/

mutual

theorem evalExprN_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {r : SourceValue F},
      EvalExprN w1 d types locals e h r h' → EvalExprN w2 d types locals e h r h'
  | _, _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, _, .var hl => .var hl
  | _, _, _, _, _, _, _, .global hl hi v =>
    .global (by rw [← hsub.aux.constant_eq]; exact hl) hi (evalExprN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .tuple xs => .tuple (evalArgsN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .array xs => .array (evalArgsN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .repeat x => .repeat (evalExprN_of_worldSub hsub x)
  | _, _, _, _, _, _, _, .index x hp => .index (evalExprN_of_worldSub hsub x) hp
  | _, _, _, _, _, _, _, .slice x hs => .slice (evalExprN_of_worldSub hsub x) hs
  | _, _, _, _, _, _, _, .builtin xs ha => .builtin (evalArgsN_of_worldSub hsub xs) ha
  | _, _, _, _, _, _, _, .update xs hu => .update (evalArgsN_of_worldSub hsub xs) hu
  | _, _, _, _, _, _, _, .record xs => .record (evalArgsN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .member x hm => .member (evalExprN_of_worldSub hsub x) hm
  | _, _, _, _, _, _, _, .construct xs => .construct (evalArgsN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .constructAs xs => .constructAs (evalArgsN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, .project x hp => .project (evalExprN_of_worldSub hsub x) hp
  | _, _, _, _, _, _, _, .letValue v hm b =>
    .letValue (evalExprN_of_worldSub hsub v) (by rw [← hsub.aux.matchPattern_eq]; exact hm)
      (evalExprN_of_worldSub hsub b)
  | _, _, _, _, _, _, _, .store v => .store (evalExprN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, .load v hl => .load (evalExprN_of_worldSub hsub v) hl
  | _, _, _, _, _, _, _, .hint k ht =>
    .hint (evalExprN_of_worldSub hsub k) (by rw [← hsub.aux.typed_eq]; exact ht)
  | _, _, _, _, _, _, _, .neg v hop => .neg (evalExprN_of_worldSub hsub v) hop
  | _, _, _, _, _, _, _, .binary l r hop =>
    .binary (evalExprN_of_worldSub hsub l) (evalExprN_of_worldSub hsub r) hop
  | _, _, _, _, _, _, _, .call hlt xs c =>
    .call hlt (evalArgsN_of_worldSub hsub xs) (evalFnN_of_worldSub hsub c)
  | _, _, _, _, _, _, _, .matchValue v hs b =>
    .matchValue (evalExprN_of_worldSub hsub v) (by rw [← hsub.aux.selectArm_eq]; exact hs)
      (evalExprN_of_worldSub hsub b)
  | _, _, _, _, _, _, _, .block b => .block (evalExprN_of_worldSub hsub b)
  | _, _, _, _, _, _, _, .blockExit b => .blockExit (evalExitN_of_worldSub hsub b)

theorem evalArgsN_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN w1 d types locals es h vs h' → EvalArgsN w2 d types locals es h vs h'
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, .cons hd tl =>
    .cons (evalExprN_of_worldSub hsub hd) (evalArgsN_of_worldSub hsub tl)

theorem evalFnN_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F},
      EvalFnN w1 d nm args h r h' → EvalFnN w2 d nm args h r h'
  | _, _, _, _, _, _, .intro hp b =>
    .intro (hsub.prepare_sub _ _ _ hp) (evalExprN_of_worldSub hsub b)
  | _, _, _, _, _, _, .returned hp b =>
    .returned (hsub.prepare_sub _ _ _ hp) (evalExitN_of_worldSub hsub b)

theorem evalExitN_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalExitN w1 d types locals e h t r h' → EvalExitN w2 d types locals e h t r h'
  | _, _, _, _, _, _, _, _, .exit v => .exit (evalExprN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .exitPayload v => .exitPayload (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromBlock hd b => .fromBlock hd (evalExitN_of_worldSub hsub b)
  | _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    .fromGlobal (by rw [← hsub.aux.constant_eq]; exact hl) hi (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromTuple xs => .fromTuple (evalArgsExitN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, _, .fromArray xs => .fromArray (evalArgsExitN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, _, .fromRepeat v => .fromRepeat (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromIndex v => .fromIndex (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromSlice v => .fromSlice (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromBuiltin xs => .fromBuiltin (evalArgsExitN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, _, .fromUpdate xs => .fromUpdate (evalArgsExitN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, _, .fromRecord xs => .fromRecord (evalArgsExitN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, _, .fromMember v => .fromMember (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromConstruct xs => .fromConstruct (evalArgsExitN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, _, .fromConstructAs xs => .fromConstructAs (evalArgsExitN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, _, .fromProject v => .fromProject (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromLetValue v => .fromLetValue (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .letBody v hm b =>
    .letBody (evalExprN_of_worldSub hsub v) (by rw [← hsub.aux.matchPattern_eq]; exact hm)
      (evalExitN_of_worldSub hsub b)
  | _, _, _, _, _, _, _, _, .fromStore v => .fromStore (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromLoad v => .fromLoad (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromHint v => .fromHint (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .fromNeg v => .fromNeg (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .binaryLeft v => .binaryLeft (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .binaryRight l r =>
    .binaryRight (evalExprN_of_worldSub hsub l) (evalExitN_of_worldSub hsub r)
  | _, _, _, _, _, _, _, _, .fromCall xs => .fromCall (evalArgsExitN_of_worldSub hsub xs)
  | _, _, _, _, _, _, _, _, .fromMatchValue v => .fromMatchValue (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .matchBody v hs b =>
    .matchBody (evalExprN_of_worldSub hsub v) (by rw [← hsub.aux.selectArm_eq]; exact hs)
      (evalExitN_of_worldSub hsub b)

theorem evalArgsExitN_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      EvalArgsExitN w1 d types locals es h t r h' → EvalArgsExitN w2 d types locals es h t r h'
  | _, _, _, _, _, _, _, _, .head v => .head (evalExitN_of_worldSub hsub v)
  | _, _, _, _, _, _, _, _, .tail hd tl =>
    .tail (evalExprN_of_worldSub hsub hd) (evalArgsExitN_of_worldSub hsub tl)

end

omit [DecidableEq F] in
theorem overlayWorld_providesFns (base : World F) {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup) : WorldProvidesFns (overlayWorld base fns) fns := by
  intro f hf args hlen
  unfold overlayWorld; dsimp only
  rw [find?_eq_of_nodup hnd hf]
  simp only [List.length_map] at hlen
  simp [hlen]

omit [DecidableEq F] in
theorem overlayWorld_prepare_other (base : World F) {fns : List Fn} {nm : String}
    (hnot : ∀ f ∈ fns, qualified f.name ≠ nm) (args : List (SourceValue F)) :
    (overlayWorld base fns).prepare nm args = base.prepare nm args := by
  unfold overlayWorld; dsimp only
  have hnone : fns.find? (fun f => qualified f.name == nm) = none := by
    rw [List.find?_eq_none]
    intro f hf hbeq
    exact hnot f hf (beq_iff_eq.mp hbeq)
  rw [hnone]

omit [DecidableEq F] in
theorem worldSub_overlayWorld {w : World F} {fns : List Fn} (hHas : WorldHasFns w fns) :
    WorldSub w (overlayWorld w fns) := by
  refine ⟨(sameAuxWorld_overlayWorld w fns).symm, ?_⟩
  intro nm args res hprep
  unfold overlayWorld; dsimp only
  cases hfind : fns.find? (fun f => qualified f.name == nm) with
  | none => exact hprep
  | some f =>
    have hfmem : f ∈ fns := List.mem_of_find?_eq_some hfind
    have hmeq : qualified f.name = nm :=
      beq_iff_eq.mp (List.find?_some (p := fun (g : Fn) => qualified g.name == nm) hfind)
    subst hmeq
    rcases res with ⟨types, locals, body⟩
    obtain ⟨rfl, hlen, rfl, rfl⟩ := hHas f hfmem args types locals body hprep
    simp only [List.length_map] at hlen
    simp [hlen]

/-- Typed overlay world preserving parameter type and `Generic.wellFormed` checks on `fns`,
used to lift pruned executions into `partialEvalFns` while maintaining `WorldHasFnsTyped`. -/
def overlayWorldTyped (enums : String → Option Aiur.EnumDecl) (base : World F) (fns : List Fn) :
    World F where
  prepare := fun nm args =>
    match fns.find? (fun f => qualified f.name == nm) with
    | some f =>
      if args.map Value.type = (fnCoreParams f).map Prod.snd ∧
         (args.map (Generic.wellFormed enums)).all id = true then
        .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body)
      else
        .error (.malformedValue (.tuple (args.map Value.type)))
    | none => base.prepare nm args
  typed := base.typed
  constant := base.constant
  constDepth := base.constDepth

omit [DecidableEq F] in
theorem sameAuxWorld_overlayWorldTyped (enums : String → Option Aiur.EnumDecl)
    (base : World F) (fns : List Fn) :
    SameAuxWorld (overlayWorldTyped enums base fns) base := ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem overlayWorldTyped_hasFns (enums : String → Option Aiur.EnumDecl)
    (base : World F) {fns : List Fn} (hnd : (fns.map (·.name)).Nodup) :
    WorldHasFnsTyped enums (overlayWorldTyped enums base fns) fns := by
  intro f hf args types locals body hprep
  unfold overlayWorldTyped at hprep; dsimp only at hprep
  rw [find?_eq_of_nodup hnd hf] at hprep
  dsimp only at hprep
  split at hprep
  · rename_i hcond
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    obtain ⟨rfl, rfl, rfl⟩ := hprep
    refine ⟨rfl, hcond.1, ?_, ?_, rfl⟩
    · intro a ha
      exact (List.all_eq_true.mp hcond.2) _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    · rw [fnCoreParams_map_fst]
  · cases hprep

omit [DecidableEq F] in
theorem overlayWorldTyped_prepare_other (enums : String → Option Aiur.EnumDecl)
    (base : World F) {fns : List Fn} {nm : String}
    (hnot : ∀ f ∈ fns, qualified f.name ≠ nm) (args : List (SourceValue F)) :
    (overlayWorldTyped enums base fns).prepare nm args = base.prepare nm args := by
  unfold overlayWorldTyped; dsimp only
  have hnone : fns.find? (fun f => qualified f.name == nm) = none := by
    rw [List.find?_eq_none]
    intro f hf hbeq
    exact hnot f hf (beq_iff_eq.mp hbeq)
  rw [hnone]

omit [DecidableEq F] in
theorem overlayWorldTyped_prepare_nonProg (enums : String → Option Aiur.EnumDecl)
    (base : World F) (fns : List Fn) {nm : String}
    (hnp : isProgQName nm = false) (args : List (SourceValue F)) :
    (overlayWorldTyped enums base fns).prepare nm args = base.prepare nm args :=
  overlayWorldTyped_prepare_other enums base (fun f _ heq => by
    rw [← heq, isProgQName_qualified] at hnp; cases hnp) args

/-- Exact-depth lift from a pruned world `wPruned` into `overlayWorldTyped enums wPruned fns`. -/
theorem pruneUnreachable_overlayTyped_backward_N
    {enums : String → Option Aiur.EnumDecl} {wPruned : World F}
    {roots : List String} {fns : List Fn}
    (hPrunedHas : WorldHasFnsTyped enums wPruned (pruneUnreachable roots fns))
    (hOnlyPruned : ∀ f ∈ fns, f ∉ pruneUnreachable roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN wPruned d nm args h r h') :
    EvalFnN (overlayWorldTyped enums wPruned fns) d nm args h r h' := by
  apply evalFnN_of_worldSub _ ev
  refine ⟨(sameAuxWorld_overlayWorldTyped enums wPruned fns).symm, ?_⟩
  intro m a res hprep
  unfold overlayWorldTyped; dsimp only
  cases hfind : fns.find? (fun f => qualified f.name == m) with
  | none => exact hprep
  | some f =>
    have hfmem : f ∈ fns := List.mem_of_find?_eq_some hfind
    have hmeq : qualified f.name = m :=
      beq_iff_eq.mp (List.find?_some (p := fun (g : Fn) => qualified g.name == m) hfind)
    subst hmeq
    by_cases hkept : f ∈ pruneUnreachable roots fns
    · rcases res with ⟨types, locals, body⟩
      obtain ⟨rfl, hty, hwf, rfl, rfl⟩ := hPrunedHas f hkept a types locals body hprep
      have hall : (a.map (Generic.wellFormed enums)).all id = true := by
        rw [List.all_eq_true]
        intro b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        exact hwf x hx
      rw [fnCoreParams_map_fst]
      simp [hty, hall]
    · exact absurd hprep (hOnlyPruned f hfmem hkept a res)

end TypedWorldPreds


end IxCC.AiurBackend.PartialEvalNonVac
