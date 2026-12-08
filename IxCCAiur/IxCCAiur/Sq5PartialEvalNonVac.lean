import IxCCAiur.PartialEvalProof
import IxCCAiur.InlineFuseProof
import Aiur.Generic.SymbolFacts

/-! # Non-Vacuous Typed & Depth-Tracked Backward Simulation for `IxCCAiur.PartialEval` (`S5-07`)

Closes Square 5 finding `S5-07`: `PartialEvalProof.PrepareSameOnNonProg` and
`PartialEvalProof.WorldProvidesFns` are universally `False` on every real
`Aiur.Generic.Source F`, because they ignore both `SourceFunction.prepare` parameter type
checking and value-dispatched static lookup maps (`lookupMap`, e.g. `U8Byte::check`,
`UInt8::raw_xor`).

This satellite module provides:
1. **Non-vacuous typed world predicates** (`PrepareSameOnNonProgTyped`,
   `PrepareClosedOnProgTyped`, `WorldHasFnsTyped`, `WorldProvidesFnsTyped` reusing
   `InlineFuseProof.WorldProvidesFnTyped`), together with constructive derivations
   `prepareSameOnNonProgTyped_of_sameSourceNonProg` and `worldProvidesFnsTyped_of_source`
   for any real `Aiur.Generic.Source F` worlds.
2. **Exact-depth typed lowering** (`CoreHasTy`, `ProgCoreWellTyped`, `LibCoreSpec`,
   `evalExprN_overlay_to_typed`, `evalFnN_overlay_to_typed`) lowering unchecked overlay
   derivations back to real typed `Source.world` derivations at identical call depth `d`.
3. **Explicit depth-tracked backward simulation**:
   - `partialEvalExpr_backward_typed_N` (explicit `EvalExprN` depth tracking)
   - `partialEvalFns_backward_typed_N` and `partialEvalFns_backward_typed`
   - `partialEvalFnsPruned_backward_typed_N` and `partialEvalFnsPruned_backward_typed`
   - `partialEval_entry_backward_typed_N` and `partialEval_entry_backward_typed`
4. **Concrete Goldilocks non-vacuity witness** (`partialEval_nonvacuous_goldilocks`):
   real `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` containing BOTH the real 256-row
   static lookup map `U8Byte::check` AND the real typed library function `UInt8::to_field`
   AND `Prog::` functions non-trivially simplified by `PartialEval`, constructively
   inhabiting `PrepareSameOnNonProgTyped` + `WorldProvidesFnsTyped` and instantiating
   `partialEvalFns_backward_typed_N` (while also proving the legacy predicates `False` on
   the exact same `Source`).

Strictly zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`,
zero `bv_decide`, zero `partial`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.Sq5PartialEvalNonVac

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

/-! ## Section 2: Core-Type Soundness & Exact-Depth `overlayWorld` → Typed `wOrig` Lowering -/

section CoreTyping

variable {F : Type} [Field F] [DecidableEq F]

abbrev CoreTyEnv := List (String × Aiur.Ty)
abbrev CoreFnSigs := String → Option (List Aiur.Ty × Aiur.Ty)

/-- A runtime value has core type `t` and is `Generic.wellFormed` under `enums`. -/
def ValCoreOk (enums : String → Option Aiur.EnumDecl) (v : SourceValue F) (t : Aiur.Ty) : Prop :=
  v.type = t ∧ Generic.wellFormed enums v = true

/-- Every binding in `Γ` resolves in `loc` to a `ValCoreOk` value. -/
def EnvCoreOk (enums : String → Option Aiur.EnumDecl) (Γ : CoreTyEnv) (loc : Environment F Nat) :
    Prop :=
  ∀ x t, Γ.lookup x = some t → ∃ v, loc.find? (·.1 == x) = some (x, v) ∧ ValCoreOk enums v t

/-- Every allocated heap cell is `Generic.wellFormed` under `enums`. -/
def HeapWellFormed (enums : String → Option Aiur.EnumDecl) (h : Heap F) : Prop :=
  ∀ v ∈ h, Generic.wellFormed enums v = true

/-- World hint-typing check `w.typed` implies `ValCoreOk` on the lifted constant value. -/
def WorldTypedCoreOk (enums : String → Option Aiur.EnumDecl) (w : World F) : Prop :=
  ∀ (t : Aiur.Ty) (c : Constant F), w.typed t c = true → ValCoreOk enums c.toValue t

omit [Field F] [DecidableEq F] in
private theorem wellFormed_toValue (enums : String → Option Aiur.EnumDecl) :
    ∀ (v : Constant F),
      Generic.wellFormed enums (v.toValue : SourceValue F) = Generic.wellFormed enums v
  | .field _ => by simp [Constant.toValue, Value.mapAddress, Generic.wellFormed]
  | .ptr _ a => a.elim
  | .tuple xs => by
    simp only [Constant.toValue, Value.mapAddress, Generic.wellFormed, List.map_map]
    congr 1
    exact List.map_congr_left fun x hx => by
      have _ : sizeOf x < sizeOf (Value.tuple xs) := by
        have := List.sizeOf_lt_of_mem hx; simp [Value.tuple.sizeOf_spec]; omega
      exact wellFormed_toValue enums x
  | .construct en c xs => by
    simp only [Constant.toValue, Value.mapAddress, Generic.wellFormed, List.map_map]
    have htyEq : xs.map (Value.type ∘ Value.mapAddress (Empty.elim : Empty → Nat)) =
        xs.map Value.type :=
      List.map_congr_left fun x _ => by simp [Value.type_mapAddress]
    have hwfEq : xs.map (Generic.wellFormed enums ∘ Value.mapAddress (Empty.elim : Empty → Nat)) =
        xs.map (Generic.wellFormed enums) :=
      List.map_congr_left fun x hx => by
        have _ : sizeOf x < sizeOf (Value.construct en c xs) := by
          have := List.sizeOf_lt_of_mem hx; simp [Value.construct.sizeOf_spec]; omega
        exact wellFormed_toValue enums x
    rw [htyEq, hwfEq]
termination_by v => sizeOf v

omit [Field F] in
/-- Every real `Generic.Source F` satisfies `WorldTypedCoreOk s.program.enum? s.world`. -/
theorem worldTypedCoreOk_of_source (s : Generic.Source F) :
    WorldTypedCoreOk s.program.enum? s.world := by
  intro t c ht
  simp only [Generic.Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
    decide_eq_true_eq] at ht
  refine ⟨?_, ?_⟩
  · simpa [Constant.toValue, Value.type_mapAddress] using ht.1
  · rw [wellFormed_toValue s.program.enum? c]; exact ht.2

omit [Field F] [DecidableEq F] in
theorem valCoreOk_zip_env {enums : String → Option Aiur.EnumDecl}
    {params : List (String × Aiur.Ty)} {args : List (SourceValue F)}
    (hargs : List.Forall₂ (ValCoreOk enums) args (params.map Prod.snd)) :
    EnvCoreOk enums params ((params.map Prod.fst).zip args) := by
  intro x t hl
  induction params generalizing args with
  | nil => simp [List.lookup] at hl
  | cons p ps ih =>
    cases args with
    | nil => cases hargs
    | cons a as =>
      rcases p with ⟨k, pt⟩
      cases hargs with
      | cons hhd htl =>
        simp only [List.lookup, List.map_cons, List.zip_cons_cons, List.find?_cons] at hl ⊢
        by_cases hkx : x = k
        · subst hkx
          simp only [beq_self_eq_true, Option.some.injEq] at hl ⊢
          subst hl
          exact ⟨a, rfl, hhd⟩
        · have hne1 : (x == k) = false := beq_false_of_ne hkx
          have hne2 : (k == x) = false := beq_false_of_ne (Ne.symm hkx)
          rw [hne1] at hl
          rw [hne2]
          exact ih htl hl

omit [Field F] [DecidableEq F] in
theorem valCoreOk_list_of_type_wf {enums : String → Option Aiur.EnumDecl}
    {ts : List Aiur.Ty} {args : List (SourceValue F)}
    (hty : args.map Value.type = ts)
    (hwf : ∀ a ∈ args, Generic.wellFormed enums a = true) :
    List.Forall₂ (ValCoreOk enums) args ts := by
  induction args generalizing ts with
  | nil => cases ts with | nil => exact .nil | cons _ _ => simp at hty
  | cons a as ih =>
    cases ts with
    | nil => simp at hty
    | cons t ts' =>
      simp only [List.map_cons, List.cons.injEq] at hty
      exact .cons ⟨hty.1, hwf a List.mem_cons_self⟩
        (ih hty.2 fun x hx => hwf x (List.mem_cons_of_mem _ hx))

omit [Field F] [DecidableEq F] in
theorem valCoreOk_list_map_type {enums : String → Option Aiur.EnumDecl}
    {args : List (SourceValue F)} {ts : List Aiur.Ty}
    (h : List.Forall₂ (ValCoreOk enums) args ts) :
    args.map Value.type = ts := by
  induction h with
  | nil => rfl
  | cons hhd _ ih => simp [hhd.1, ih]

omit [Field F] [DecidableEq F] in
theorem valCoreOk_list_all_wf {enums : String → Option Aiur.EnumDecl}
    {args : List (SourceValue F)} {ts : List Aiur.Ty}
    (h : List.Forall₂ (ValCoreOk enums) args ts) :
    (args.map (Generic.wellFormed enums)).all id = true := by
  induction h with
  | nil => rfl
  | cons hhd _ ih => simp [hhd.2, ih]

omit [Field F] [DecidableEq F] in
theorem envCoreOk_append {enums : String → Option Aiur.EnumDecl}
    {Δ Γ : CoreTyEnv} {bs loc : Environment F Nat}
    (hb : List.Forall₂ (fun p q => p.1 = q.1 ∧ ValCoreOk enums q.2 p.2) Δ bs)
    (hΓ : EnvCoreOk enums Γ loc) :
    EnvCoreOk enums (Δ ++ Γ) (bs ++ loc) := by
  intro x t hl
  induction hb with
  | nil => exact hΓ x t hl
  | @cons p q ps qs hhd _ ih =>
    rcases p with ⟨k1, t1⟩; rcases q with ⟨k2, v2⟩
    obtain ⟨rfl, hok⟩ := hhd
    simp only [List.cons_append, List.lookup, List.find?_cons] at hl ⊢
    by_cases hkx : x = k1
    · subst hkx
      simp only [beq_self_eq_true, Option.some.injEq] at hl ⊢
      subst hl
      exact ⟨v2, rfl, hok⟩
    · rw [beq_false_of_ne hkx] at hl
      rw [beq_false_of_ne (Ne.symm hkx)]
      exact ih hl

mutual

/-- Core-type judgement for simple patterns produced by `Lower`/`TypedLower`. -/
inductive PatCoreTy (enums : String → Option Aiur.EnumDecl) :
    Pat → Aiur.Ty → CoreTyEnv → Prop where
  | literal (n : Nat) : PatCoreTy enums (.literal n) .field []
  | wildcard (t : Aiur.Ty) : PatCoreTy enums .wildcard t []
  | bind (x : String) (t : Aiur.Ty) : PatCoreTy enums (.bind x) t [(x, t)]
  | tuple {ps : List Pat} {ts : List Aiur.Ty} {Δ : CoreTyEnv}
      (hps : PatCoreTyList enums ps ts Δ) :
      PatCoreTy enums (.tuple ps) (.tuple ts) Δ
  | array {ps : List Pat} {ts : List Aiur.Ty} {Δ : CoreTyEnv}
      (hps : PatCoreTyList enums ps ts Δ) :
      PatCoreTy enums (.array ps) (.tuple ts) Δ
  | construct {ty : Lower.Ty} {en c : String} {ps : List Pat}
      {decl : Aiur.EnumDecl} {ctor : Aiur.ConstructorDecl} {Δ : CoreTyEnv}
      (hty : ((qualifyTy ty).subst []).toCore = .enum en)
      (hen : enums en = some decl)
      (hctor : decl.constructors.find? (·.name == c) = some ctor)
      (hps : PatCoreTyList enums ps ctor.fields Δ) :
      PatCoreTy enums (.construct ty c ps) (.enum en) Δ

inductive PatCoreTyList (enums : String → Option Aiur.EnumDecl) :
    List Pat → List Aiur.Ty → CoreTyEnv → Prop where
  | nil : PatCoreTyList enums [] [] []
  | cons {p : Pat} {ps : List Pat} {t : Aiur.Ty} {ts : List Aiur.Ty} {Δ1 Δ2 : CoreTyEnv}
      (hd : PatCoreTy enums p t Δ1)
      (tl : PatCoreTyList enums ps ts Δ2) :
      PatCoreTyList enums (p :: ps) (t :: ts) (Δ1 ++ Δ2)

end

mutual

/-- Lightweight core-type judgement for lowered `Prog` expressions, sufficient to guarantee
exact `Value.type` and `Generic.wellFormed` preservation at every specialized and residual
call boundary without any 32-bit range-check overhead. -/
inductive CoreHasTy (sigs : CoreFnSigs) (enums : String → Option Aiur.EnumDecl) :
    CoreTyEnv → Expr → Aiur.Ty → Prop where
  | literal {Γ : CoreTyEnv} {n : Nat} : CoreHasTy sigs enums Γ (.literal n) .field
  | var {Γ : CoreTyEnv} {x : String} {t : Aiur.Ty} (hl : Γ.lookup x = some t) :
      CoreHasTy sigs enums Γ (.var x) t
  | tuple {Γ : CoreTyEnv} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.tuple xs) (.tuple ts)
  | array {Γ : CoreTyEnv} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.array xs) (.tuple ts)
  | «repeat» {Γ : CoreTyEnv} {x : Expr} {t : Aiur.Ty} {n : Nat}
      (hx : CoreHasTy sigs enums Γ x t) :
      CoreHasTy sigs enums Γ (.repeat x n) (.tuple (List.replicate n t))
  | index {Γ : CoreTyEnv} {x : Expr} {ts : List Aiur.Ty} {i : Nat} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x (.tuple ts)) (hi : ts[i]? = some t) :
      CoreHasTy sigs enums Γ (.index x i) t
  | project {Γ : CoreTyEnv} {x : Expr} {ts : List Aiur.Ty} {i : Nat} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x (.tuple ts)) (hi : ts[i]? = some t) :
      CoreHasTy sigs enums Γ (.project x i) t
  | slice {Γ : CoreTyEnv} {x : Expr} {ts : List Aiur.Ty} {s : Nat} {stop : Option Nat}
      (hx : CoreHasTy sigs enums Γ x (.tuple ts)) :
      CoreHasTy sigs enums Γ (.slice x s stop) (.tuple ((ts.drop s).take (stop.getD ts.length - s)))
  | construct {Γ : CoreTyEnv} {en c : String} {targs : Option (List Lower.Ty)} {xs : List Expr}
      {decl : Aiur.EnumDecl} {ctor : Aiur.ConstructorDecl}
      (hen : enums (instanceName [] (qualifyName en) (targs.map (List.map qualifyTy))) = some decl)
      (hctor : decl.constructors.find? (·.name == c) = some ctor)
      (hxs : CoreHasTyList sigs enums Γ xs ctor.fields) :
      CoreHasTy sigs enums Γ (.construct en targs c xs)
        (.enum (instanceName [] (qualifyName en) (targs.map (List.map qualifyTy))))
  | store {Γ : CoreTyEnv} {x : Expr} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x t) :
      CoreHasTy sigs enums Γ (.store x) (.ptr t)
  | load {Γ : CoreTyEnv} {x : Expr} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x (.ptr t)) :
      CoreHasTy sigs enums Γ (.load x) t
  | hint {Γ : CoreTyEnv} {ty : Lower.Ty} {k : Expr} {tk : Aiur.Ty} {ch : String}
      (hk : CoreHasTy sigs enums Γ k tk) :
      CoreHasTy sigs enums Γ (.hint ty k ch) ((qualifyTy ty).subst []).toCore
  | neg {Γ : CoreTyEnv} {x : Expr}
      (hx : CoreHasTy sigs enums Γ x .field) :
      CoreHasTy sigs enums Γ (.neg x) .field
  | binary {Γ : CoreTyEnv} {op : BinOp} {l r : Expr}
      (hl : CoreHasTy sigs enums Γ l .field) (hr : CoreHasTy sigs enums Γ r .field) :
      CoreHasTy sigs enums Γ (.binary op l r) .field
  | builtinAssertEq {Γ : CoreTyEnv} {a : Assertion} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.builtin (.assertEq a) xs) (.tuple [])
  | builtinDebug {Γ : CoreTyEnv} {l : String} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.builtin (.debug l) xs) (.tuple [])
  | builtinAscribe {Γ : CoreTyEnv} {ty : Lower.Ty} {x : Expr} {t : Aiur.Ty}
      (hx : CoreHasTy sigs enums Γ x t) :
      CoreHasTy sigs enums Γ (.builtin (.ascribe ty) [x]) t
  | builtinPtrEq {Γ : CoreTyEnv} {xs : List Expr} {ts : List Aiur.Ty}
      (hxs : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTy sigs enums Γ (.builtin .ptrEq xs) .field
  | letValue {Γ : CoreTyEnv} {p : Pat} {rhs body : Expr} {tr tb : Aiur.Ty} {Δ : CoreTyEnv}
      (hrhs : CoreHasTy sigs enums Γ rhs tr)
      (hp : PatCoreTy enums p tr Δ)
      (hbody : CoreHasTy sigs enums (Δ ++ Γ) body tb) :
      CoreHasTy sigs enums Γ (.letValue p rhs body) tb
  | matchValue {Γ : CoreTyEnv} {scrut : Expr} {arms : List (Pat × Expr)} {ts tb : Aiur.Ty}
      (hscrut : CoreHasTy sigs enums Γ scrut ts)
      (harms : CoreHasTyArms sigs enums Γ ts arms tb) :
      CoreHasTy sigs enums Γ (.matchValue scrut arms) tb
  | call {Γ : CoreTyEnv} {nm : String} {targs : Option (List Lower.Ty)} {xs : List Expr}
      {ptys : List Aiur.Ty} {rty : Aiur.Ty}
      (hsig : sigs (instanceName [] (qualifyName nm) (targs.map (List.map qualifyTy))) =
        some (ptys, rty))
      (hxs : CoreHasTyList sigs enums Γ xs ptys) :
      CoreHasTy sigs enums Γ (.call nm targs xs) rty

inductive CoreHasTyList (sigs : CoreFnSigs) (enums : String → Option Aiur.EnumDecl) :
    CoreTyEnv → List Expr → List Aiur.Ty → Prop where
  | nil {Γ : CoreTyEnv} : CoreHasTyList sigs enums Γ [] []
  | cons {Γ : CoreTyEnv} {x : Expr} {xs : List Expr} {t : Aiur.Ty} {ts : List Aiur.Ty}
      (hd : CoreHasTy sigs enums Γ x t) (tl : CoreHasTyList sigs enums Γ xs ts) :
      CoreHasTyList sigs enums Γ (x :: xs) (t :: ts)

inductive CoreHasTyArms (sigs : CoreFnSigs) (enums : String → Option Aiur.EnumDecl) :
    CoreTyEnv → Aiur.Ty → List (Pat × Expr) → Aiur.Ty → Prop where
  | nil {Γ : CoreTyEnv} {ts tb : Aiur.Ty} : CoreHasTyArms sigs enums Γ ts [] tb
  | cons {Γ : CoreTyEnv} {p : Pat} {b : Expr} {rest : List (Pat × Expr)}
      {ts tb : Aiur.Ty} {Δ : CoreTyEnv}
      (hp : PatCoreTy enums p ts Δ)
      (hb : CoreHasTy sigs enums (Δ ++ Γ) b tb)
      (tl : CoreHasTyArms sigs enums Γ ts rest tb) :
      CoreHasTyArms sigs enums Γ ts ((p, b) :: rest) tb

end

/-- Every function in `fns` is core-well-typed with signature registered in `sigs`. -/
structure ProgCoreWellTyped (sigs : CoreFnSigs) (enums : String → Option Aiur.EnumDecl)
    (fns : List Fn) : Prop where
  sigs_fns : ∀ f ∈ fns,
    sigs (qualified f.name) = some ((fnCoreParams f).map Prod.snd, fnCoreRet f)
  bodies_typed : ∀ f ∈ fns,
    CoreHasTy sigs enums (fnCoreParams f) f.body (fnCoreRet f)

/-- External (non-`fns`) call specification: library functions and static lookup maps do not
call back into `fns` (so `overlayWorld` evaluations lower to `wOrig` at exact depth `d`) and
preserve core value types and heap well-formedness. -/
structure LibCoreSpec (wOrig : World F) (fns : List Fn) (sigs : CoreFnSigs)
    (enums : String → Option Aiur.EnumDecl) : Prop where
  sigs_nonBogus : ∀ nm ptys rty, sigs nm = some (ptys, rty) → NonBogusSymbol nm
  selfContained : ∀ d nm args h1 r h2,
    NonBogusSymbol nm →
    (∀ f ∈ fns, qualified f.name ≠ nm) →
    EvalFnN (overlayWorld wOrig fns) d nm args h1 r h2 →
    EvalFnN wOrig d nm args h1 r h2
  typed : ∀ d nm ptys rty args h1 r h2,
    (∀ f ∈ fns, qualified f.name ≠ nm) →
    sigs nm = some (ptys, rty) →
    List.Forall₂ (ValCoreOk enums) args ptys →
    HeapWellFormed enums h1 →
    EvalFnN wOrig d nm args h1 r h2 →
    ValCoreOk enums r rty ∧ HeapWellFormed enums h2

private theorem forall₂_append_local {α β : Type} {R : α → β → Prop} :
    ∀ {xs1 xs2 : List α} {ys1 ys2 : List β},
      List.Forall₂ R xs1 ys1 → List.Forall₂ R xs2 ys2 →
      List.Forall₂ R (xs1 ++ xs2) (ys1 ++ ys2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 t1, h2 => .cons h1 (forall₂_append_local t1 h2)

mutual

theorem patCoreTy_matchPattern {enums : String → Option Aiur.EnumDecl} {w : World F}
    {h : Heap F} :
    ∀ {p : Pat} {t : Aiur.Ty} {Δ : CoreTyEnv} {v : SourceValue F} {bs : Environment F Nat},
      PatCoreTy enums p t Δ →
      ValCoreOk enums v t →
      w.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ ValCoreOk enums b.2 a.2) Δ bs
  | .literal _, _, _, v, bs, .literal _, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field x =>
      simp only [Aiur.Pattern.bindings] at hm
      split at hm
      · simp only [Option.some.injEq] at hm; subst hm; exact .nil
      · cases hm
    | _ => simp [Aiur.Pattern.bindings] at hm
  | .wildcard, _, _, _, bs, .wildcard _, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; exact .nil
  | .bind x, _, _, v, bs, .bind _ _, hv, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; exact .cons ⟨rfl, hv⟩ .nil
  | .tuple ps, _, _, v, bs, .tuple (ts := ts) hps, hv, hm => by
    cases v with
    | tuple vs =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · cases hm
      · have hvList : List.Forall₂ (ValCoreOk enums) vs ts := by
          rcases hv with ⟨hty, hwf⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwf
          exact valCoreOk_list_of_type_wf hty (fun x hx => hwf _ ⟨x, hx, rfl⟩)
        exact patCoreTyList_matchList hps hvList hm
    | _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | .array ps, _, _, v, bs, .array (ts := ts) hps, hv, hm => by
    cases v with
    | tuple vs =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · cases hm
      · have hvList : List.Forall₂ (ValCoreOk enums) vs ts := by
          rcases hv with ⟨hty, hwf⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwf
          exact valCoreOk_list_of_type_wf hty (fun x hx => hwf _ ⟨x, hx, rfl⟩)
        exact patCoreTyList_matchList hps hvList hm
    | _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | .construct ty c ps, _, _, v, bs, .construct (en := en) (ctor := ctor) hty hen hctor hps, hv, hm => by
    cases v with
    | construct name ctor' vs =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, bind, Except.bind, pure, Except.pure] at hm
      split at hm
      · cases hm
      · rename_i hne
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hne
        obtain ⟨⟨hnm, hceq⟩, _⟩ := hne
        have hcn : constructorName [] (qualifyTy ty) = en := by
          unfold constructorName; rw [hty]
        rw [hcn] at hnm
        subst hnm; rw [hceq] at hv
        rcases hv with ⟨_, hwf⟩
        simp only [Generic.wellFormed, hen, bind, Option.bind, hctor, Bool.and_eq_true,
          decide_eq_true_eq, List.all_eq_true, id_eq, List.mem_map] at hwf
        have hvList : List.Forall₂ (ValCoreOk enums) vs ctor.fields :=
          valCoreOk_list_of_type_wf hwf.1 (fun x hx => hwf.2 _ ⟨x, hx, rfl⟩)
        exact patCoreTyList_matchList hps hvList hm
    | _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm

theorem patCoreTyList_matchList {enums : String → Option Aiur.EnumDecl} {w : World F}
    {h : Heap F} :
    ∀ {ps : List Pat} {ts : List Aiur.Ty} {Δ : CoreTyEnv}
      {vs : List (SourceValue F)} {bs : Environment F Nat},
      PatCoreTyList enums ps ts Δ →
      List.Forall₂ (ValCoreOk enums) vs ts →
      matchListWith
        (fun pat val => matchPatternWith w.constant w.constDepth [] h pat.val val)
        ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast)).attach vs = .ok (some bs) →
      List.Forall₂ (fun a b => a.1 = b.1 ∧ ValCoreOk enums b.2 a.2) Δ bs
  | [], [], [], [], bs, .nil, .nil, hm => by
    change Except.ok (some []) = Except.ok (some bs) at hm
    simp only [Except.ok.injEq, Option.some.injEq] at hm
    subst hm; exact .nil
  | p :: ps, t :: ts, _, v :: vs, bs, .cons hd tl, .cons hv hvs, hm => by
    rw [List.map_cons, List.map_cons, List.attach_cons] at hm
    simp only [matchListWith, bind, Except.bind] at hm
    have hpEq : (Aiur.Generic.Pattern.map Nat.cast (qualifyPat p)) = qualifyPatF F p := rfl
    rw [hpEq] at hm
    cases hm1 : matchPatternWith w.constant w.constDepth [] h (qualifyPatF F p) v with
    | error _ => rw [hm1] at hm; cases hm
    | ok opt1 =>
      rw [hm1] at hm
      cases opt1 with
      | none => simp [pure, Except.pure] at hm
      | some bs1 =>
        simp only at hm
        have hmlEq :
            matchListWith
              (fun (pat : { x // x ∈ qualifyPatF F p :: (ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast) })
                   val => matchPatternWith w.constant w.constDepth [] h pat.val val)
              (List.map (fun x => ⟨x.val, List.mem_cons_of_mem _ x.property⟩)
                ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast)).attach) vs =
            matchListWith
              (fun pat val => matchPatternWith w.constant w.constDepth [] h pat.val val)
              ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast)).attach vs := by
          clear hm hm1 hd tl hv hvs
          generalize ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map (Nat.cast (R := F)))).attach = qs
          induction qs generalizing vs with
          | nil => cases vs <;> rfl
          | cons q qs ih =>
            cases vs with
            | nil => rfl
            | cons v' vs' =>
              simp only [List.map_cons, matchListWith, ih]
        rw [hmlEq] at hm
        cases hm2 : matchListWith
            (fun pat val => matchPatternWith w.constant w.constDepth [] h pat.val val)
            ((ps.map qualifyPat).map (Aiur.Generic.Pattern.map Nat.cast)).attach vs with
        | error _ => rw [hm2] at hm; cases hm
        | ok opt2 =>
          rw [hm2] at hm
          cases opt2 with
          | none => simp [pure, Except.pure] at hm
          | some bs2 =>
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
            subst hm
            have h1 := patCoreTy_matchPattern hd hv hm1
            have h2 := patCoreTyList_matchList tl hvs hm2
            exact forall₂_append_local h1 h2

end

private theorem selectArm_core_inv {w : World F} {h : Heap F} {v : SourceValue F}
    {arms : List (Pat × Expr)} {bs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm w [] h v
      (arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) = .ok (some (bs, body))) :
    ∃ p b, (p, b) ∈ arms ∧ body = qualifyExprF F b ∧
      w.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hs
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hs
    cases hm : w.matchPattern [] h (qualifyPatF F p) v with
    | error _ => rw [hm] at hs; cases hs
    | ok opt =>
      rw [hm] at hs
      cases opt with
      | some bs' =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨p, b, List.mem_cons_self, rfl, hm⟩
      | none =>
        obtain ⟨p', b', hmem, rfl, hm'⟩ := ih hs
        exact ⟨p', b', List.mem_cons_of_mem _ hmem, rfl, hm'⟩

omit [Field F] [DecidableEq F] in
private theorem coreHasTyArms_mem {sigs : CoreFnSigs} {enums : String → Option Aiur.EnumDecl}
    {Γ : CoreTyEnv} {ts tb : Aiur.Ty} :
    ∀ {arms : List (Pat × Expr)} {p : Pat} {b : Expr},
      CoreHasTyArms sigs enums Γ ts arms tb → (p, b) ∈ arms →
      ∃ Δ, PatCoreTy enums p ts Δ ∧ CoreHasTy sigs enums (Δ ++ Γ) b tb
  | _, _, _, .nil, hmem => by cases hmem
  | _, _, _, .cons hp hb tl, hmem => by
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨_, hp, hb⟩
    · exact coreHasTyArms_mem tl htl

mutual

theorem CoreHasTy.isPlain {sigs : CoreFnSigs} {enums : String → Option Aiur.EnumDecl} :
    ∀ {Γ : CoreTyEnv} {e : Expr} {t : Aiur.Ty},
      CoreHasTy sigs enums Γ e t → isPlainExpr e = true
  | _, _, _, .literal | _, _, _, .var _ => rfl
  | _, _, _, .tuple hxs | _, _, _, .array hxs | _, _, _, .construct _ _ hxs
  | _, _, _, .builtinAssertEq hxs | _, _, _, .builtinDebug hxs | _, _, _, .builtinPtrEq hxs
  | _, _, _, .call _ hxs => hxs.isPlain
  | _, _, _, .builtinAscribe hx => by simp [isPlainExpr, isPlainList, hx.isPlain]
  | _, _, _, .repeat hx | _, _, _, .index hx _ | _, _, _, .project hx _ | _, _, _, .slice hx
  | _, _, _, .store hx | _, _, _, .load hx | _, _, _, .hint hx | _, _, _, .neg hx => hx.isPlain
  | _, _, _, .binary hl hr => by simp [isPlainExpr, hl.isPlain, hr.isPlain]
  | _, _, _, .letValue hrhs _ hbody => by simp [isPlainExpr, hrhs.isPlain, hbody.isPlain]
  | _, _, _, .matchValue hscrut harms => by simp [isPlainExpr, hscrut.isPlain, harms.isPlain]

theorem CoreHasTyList.isPlain {sigs : CoreFnSigs} {enums : String → Option Aiur.EnumDecl} :
    ∀ {Γ : CoreTyEnv} {xs : List Expr} {ts : List Aiur.Ty},
      CoreHasTyList sigs enums Γ xs ts → isPlainList xs = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons hd tl => by simp [isPlainList, hd.isPlain, tl.isPlain]

theorem CoreHasTyArms.isPlain {sigs : CoreFnSigs} {enums : String → Option Aiur.EnumDecl} :
    ∀ {Γ : CoreTyEnv} {ts : Aiur.Ty} {arms : List (Pat × Expr)} {tb : Aiur.Ty},
      CoreHasTyArms sigs enums Γ ts arms tb → isPlainArms arms = true
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ hb tl => by simp [isPlainArms, hb.isPlain, tl.isPlain]

end

mutual

private theorem evalExprN_overlay_to_typed_aux {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn} {d : Nat}
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {ptys : List Aiur.Ty} {rty : Aiur.Ty}
      {args : List (SourceValue F)} {h1 h2 : Heap F} {r : SourceValue F},
      d' < d →
      sigs nm = some (ptys, rty) →
      List.Forall₂ (ValCoreOk enums) args ptys →
      HeapWellFormed enums h1 →
      EvalFnN (overlayWorld wOrig fns) d' nm args h1 r h2 →
      EvalFnN wOrig d' nm args h1 r h2 ∧ ValCoreOk enums r rty ∧ HeapWellFormed enums h2) :
    ∀ {Γ : CoreTyEnv} {loc : Environment F Nat} {e : Expr} {t : Aiur.Ty}
      {h1 h2 : Heap F} {r : SourceValue F},
      CoreHasTy sigs enums Γ e t →
      EnvCoreOk enums Γ loc →
      HeapWellFormed enums h1 →
      EvalExprN (overlayWorld wOrig fns) d [] loc (qualifyExprF F e) h1 r h2 →
      EvalExprN wOrig d [] loc (qualifyExprF F e) h1 r h2 ∧
        ValCoreOk enums r t ∧ HeapWellFormed enums h2
  | _, _, _, _, _, _, _, .literal, _, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev
    exact ⟨.literal, ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf⟩
  | _, _, _, _, _, _, _, .var hl, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | var hfound =>
      obtain ⟨v, hfound', hv⟩ := henv _ _ hl
      rw [hfound] at hfound'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hfound'
      subst hfound'
      exact ⟨.var hfound, hv, hwf⟩
  | _, _, _, _, _, _, _, .tuple hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | tuple evArgs =>
      obtain ⟨evArgs', hvs, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      refine ⟨.tuple evArgs', ⟨?_, ?_⟩, hwf'⟩
      · simp [Value.type, valCoreOk_list_map_type hvs]
      · simp [Generic.wellFormed, valCoreOk_list_all_wf hvs]
  | _, _, _, _, _, _, _, .array hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | array evArgs =>
      obtain ⟨evArgs', hvs, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      refine ⟨.array evArgs', ⟨?_, ?_⟩, hwf'⟩
      · simp [Value.type, valCoreOk_list_map_type hvs]
      · simp [Generic.wellFormed, valCoreOk_list_all_wf hvs]
  | _, _, _, _, _, _, _, .repeat (n := n) hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | «repeat» evX =>
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      refine ⟨.repeat evX', ⟨?_, ?_⟩, hwf'⟩
      · simp [Value.type, hv.1]
      · simp [Generic.wellFormed, hv.2]
  | _, _, _, t, _, _, _, .index (i := i) hx hi, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index evX hp =>
      rename_i vVal
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      cases vVal with
      | tuple vs =>
        have hp0 := hp
        simp only [projectValue] at hp
        cases hget : vs[i]? with
        | none => simp [hget] at hp
        | some vi =>
          simp only [hget, pure, Except.pure, Except.ok.injEq] at hp
          subst hp
          rcases hv with ⟨hty, hwfV⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          have htyI : vi.type = t := by
            have h1 := congrArg (·[i]?) hty
            rw [List.getElem?_map, hget, hi] at h1
            simpa using h1
          have hwfI : Generic.wellFormed enums vi = true := by
            simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwfV
            exact hwfV _ ⟨vi, List.mem_of_getElem? hget, rfl⟩
          exact ⟨.index evX' hp0, ⟨htyI, hwfI⟩, hwf'⟩
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hp
  | _, _, _, t, _, _, _, .project (i := i) hx hi, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | project evX hp =>
      rename_i vVal
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      cases vVal with
      | tuple vs =>
        have hp0 := hp
        simp only [projectValue] at hp
        cases hget : vs[i]? with
        | none => simp [hget] at hp
        | some vi =>
          simp only [hget, pure, Except.pure, Except.ok.injEq] at hp
          subst hp
          rcases hv with ⟨hty, hwfV⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          have htyI : vi.type = t := by
            have h1 := congrArg (·[i]?) hty
            rw [List.getElem?_map, hget, hi] at h1
            simpa using h1
          have hwfI : Generic.wellFormed enums vi = true := by
            simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwfV
            exact hwfV _ ⟨vi, List.mem_of_getElem? hget, rfl⟩
          exact ⟨.project evX' hp0, ⟨htyI, hwfI⟩, hwf'⟩
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hp
  | _, _, _, _, _, _, _, .slice (ts := ts) (s := s) (stop := stop) hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice evX hs =>
      rename_i vVal
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      cases vVal with
      | tuple vs =>
        have hs0 := hs
        simp only [sliceValue, bind, Except.bind, pure, Except.pure] at hs
        split at hs
        · cases hs
        · simp only [Except.ok.injEq] at hs
          subst hs
          rcases hv with ⟨hty, hwfV⟩
          simp only [Value.type, Aiur.Ty.tuple.injEq] at hty
          have hlen : vs.length = ts.length := by
            have := congrArg List.length hty; simpa using this
          refine ⟨.slice evX' hs0, ⟨?_, ?_⟩, hwf'⟩
          · simp only [Value.type, List.map_take, List.map_drop, hty, hlen]
          · simp only [Generic.wellFormed, List.all_eq_true, id_eq, List.mem_map] at hwfV ⊢
            rintro _ ⟨x, hxMem, rfl⟩
            exact hwfV _ ⟨x, List.mem_of_mem_drop (List.mem_of_mem_take hxMem), rfl⟩
      | field _ | ptr _ _ | construct _ _ _ => simp [sliceValue] at hs
  | _, _, _, _, _, _, _, .construct hen hctor hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | construct evArgs =>
      obtain ⟨evArgs', hvs, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      refine ⟨.construct evArgs', ⟨by simp [Value.type], ?_⟩, hwf'⟩
      simp [Generic.wellFormed, hen, hctor, valCoreOk_list_map_type hvs, valCoreOk_list_all_wf hvs]
  | _, _, _, _, _, _, _, .store hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store evX =>
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      refine ⟨.store evX', ⟨by simp [Value.type, hv.1], by simp [Generic.wellFormed]⟩, ?_⟩
      intro v hvMem
      rcases List.mem_append.mp hvMem with h1 | h2
      · exact hwf' v h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hv.2
  | _, _, _, _, _, h2, _, .load hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load evX hl =>
      rename_i pVal
      obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      cases pVal with
      | ptr target addr =>
        have hl0 := hl
        rcases hv with ⟨htyP, _⟩
        simp only [Value.type, Aiur.Ty.ptr.injEq] at htyP
        subst htyP
        simp only [loadValue] at hl
        cases ha : h2[addr]? with
        | none => simp [ha] at hl
        | some cell =>
          rw [ha] at hl
          simp only [bind, Except.bind] at hl
          split at hl
          · cases hl
          · rename_i hne
            simp only [pure, Except.pure, Except.ok.injEq] at hl
            subst hl
            have htyEq : cell.type = target := Classical.not_not.mp hne
            exact ⟨.load evX' hl0, ⟨htyEq, hwf' cell (List.mem_of_getElem? ha)⟩, hwf'⟩
      | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hl
  | _, _, _, _, _, _, _, .hint hk, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | hint evK ht =>
      obtain ⟨evK', _, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hk henv hwf evK
      exact ⟨.hint evK' ht, hTyped _ _ ht, hwf'⟩
  | _, _, _, _, _, _, _, .neg hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg evX hop =>
      rename_i inVal
      obtain ⟨evX', _, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
      have hop0 := hop
      cases inVal with
      | field x =>
        simp only [evalNeg, Except.ok.injEq] at hop; subst hop
        exact ⟨.neg evX' hop0, ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf'⟩
      | tuple _ | ptr _ _ | construct _ _ _ => simp [evalNeg] at hop
  | _, _, _, _, _, _, _, .binary (op := op) hl hr, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary evL evR hop =>
      rename_i xVal _ yVal
      obtain ⟨evL', _, hwfM⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hl henv hwf evL
      obtain ⟨evR', _, hwf2⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hr henv hwfM evR
      have hop0 := hop
      cases xVal with
      | field a =>
        cases yVal with
        | field b =>
          cases op with
          | add | sub | mul =>
            simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
            exact ⟨.binary evL' evR' hop0,
              ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf2⟩
          | div =>
            simp only [evalBinOp] at hop
            split at hop
            · cases hop
            · simp only [Except.ok.injEq] at hop; subst hop
              exact ⟨.binary evL' evR' hop0,
                ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf2⟩
        | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hop
      | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hop
  | _, _, _, _, _, _, _, .builtinAssertEq hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | builtin evArgs ha =>
      rename_i vsVal
      obtain ⟨evArgs', _, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      have ha0 := ha
      cases vsVal with
      | cons v1 rest =>
        cases rest with
        | cons v2 rest2 =>
          cases rest2 with
          | nil =>
            dsimp only at ha
            simp only [Builtin.apply, evalAssertEq] at ha
            split at ha
            · split at ha
              · simp only [Except.ok.injEq] at ha; subst ha
                exact ⟨.builtin evArgs' ha0,
                  ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf'⟩
              · cases ha
            · cases ha
          | cons _ _ => dsimp only at ha; simp [Builtin.apply] at ha
        | nil => dsimp only at ha; simp [Builtin.apply] at ha
      | nil => dsimp only at ha; simp [Builtin.apply] at ha
  | _, _, _, _, _, _, _, .builtinDebug hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | builtin evArgs ha =>
      obtain ⟨evArgs', _, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      have ha0 := ha
      dsimp only at ha
      simp only [Builtin.apply, Except.ok.injEq] at ha; subst ha
      exact ⟨.builtin evArgs' ha0,
        ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf'⟩
  | _, _, _, _, _, _, _, .builtinAscribe hx, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | builtin evArgs ha =>
      cases evArgs with
      | cons evX evNil =>
        cases evNil
        obtain ⟨evX', hv, hwf'⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hx henv hwf evX
        have ha0 := ha
        dsimp only at ha
        simp only [Builtin.apply, Except.ok.injEq] at ha; subst ha
        exact ⟨.builtin (.cons evX' .nil) ha0, hv, hwf'⟩
  | _, _, _, _, _, _, _, .builtinPtrEq hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | builtin evArgs ha =>
      rename_i vsVal
      obtain ⟨evArgs', _, hwf'⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      have ha0 := ha
      cases vsVal with
      | nil => simp [Builtin.ptrEqEval] at ha
      | cons v1 rest =>
        cases rest with
        | nil => simp [Builtin.ptrEqEval] at ha
        | cons v2 rest2 =>
          cases rest2 with
          | cons _ _ => simp [Builtin.ptrEqEval] at ha
          | nil =>
            cases v1 with
            | ptr _ _ =>
              cases v2 with
              | ptr _ _ =>
                simp only [Builtin.ptrEqEval] at ha
                rcases ha with ⟨_, _, _, eqb, rfl, _⟩
                exact ⟨.builtin evArgs' ha0,
                  ⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf'⟩
              | field _ | tuple _ | construct _ _ _ => simp [Builtin.ptrEqEval] at ha
            | field _ | tuple _ | construct _ _ _ => simp [Builtin.ptrEqEval] at ha
  | _, _, _, _, _, _, _, .letValue hrhs hp hbody, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evRhs hm evBody =>
      obtain ⟨evRhs', hvRhs, hwfM⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hrhs henv hwf evRhs
      have hbs := patCoreTy_matchPattern hp hvRhs hm
      obtain ⟨evBody', hvBody, hwf2⟩ :=
        evalExprN_overlay_to_typed_aux hTyped hcall hbody (envCoreOk_append hbs henv) hwfM evBody
      exact ⟨.letValue evRhs' hm evBody', hvBody, hwf2⟩
  | _, _, _, _, _, _, _, .matchValue hscrut harms, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyArms] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      obtain ⟨evS', hvS, hwfM⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hscrut henv hwf evS
      have hsel' := (sameAuxWorld_overlayWorld wOrig fns).selectArm_eq [] _ _ _ ▸ hsel
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_core_inv hsel'
      obtain ⟨Δ, hp, hb⟩ := coreHasTyArms_mem harms hmem
      have hbs := patCoreTy_matchPattern hp hvS hm
      obtain ⟨evB', hvB, hwf2⟩ :=
        evalExprN_overlay_to_typed_aux hTyped hcall hb (envCoreOk_append hbs henv) hwfM evB
      exact ⟨.matchValue evS' hsel' evB', hvB, hwf2⟩
  | _, _, _, _, _, _, _, .call hsig hxs, henv, hwf, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExpr_map_cast] at ev ⊢
    cases ev with
    | call hlt evArgs evFn =>
      obtain ⟨evArgs', hvs, hwfM⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall hxs henv hwf evArgs
      obtain ⟨evFn', hvR, hwf2⟩ := hcall hlt hsig hvs hwfM evFn
      exact ⟨.call hlt evArgs' evFn', hvR, hwf2⟩
termination_by _ _ e _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_overlay_to_typed_aux {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn} {d : Nat}
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {ptys : List Aiur.Ty} {rty : Aiur.Ty}
      {args : List (SourceValue F)} {h1 h2 : Heap F} {r : SourceValue F},
      d' < d →
      sigs nm = some (ptys, rty) →
      List.Forall₂ (ValCoreOk enums) args ptys →
      HeapWellFormed enums h1 →
      EvalFnN (overlayWorld wOrig fns) d' nm args h1 r h2 →
      EvalFnN wOrig d' nm args h1 r h2 ∧ ValCoreOk enums r rty ∧ HeapWellFormed enums h2) :
    ∀ {Γ : CoreTyEnv} {loc : Environment F Nat} {xs : List Expr} {ts : List Aiur.Ty}
      {h1 h2 : Heap F} {vs : List (SourceValue F)},
      CoreHasTyList sigs enums Γ xs ts →
      EnvCoreOk enums Γ loc →
      HeapWellFormed enums h1 →
      EvalArgsN (overlayWorld wOrig fns) d [] loc (xs.map (qualifyExprF F)) h1 vs h2 →
      EvalArgsN wOrig d [] loc (xs.map (qualifyExprF F)) h1 vs h2 ∧
        List.Forall₂ (ValCoreOk enums) vs ts ∧ HeapWellFormed enums h2
  | _, _, _, _, _, _, _, .nil, _, hwf, ev => by
    cases ev; exact ⟨.nil, .nil, hwf⟩
  | _, _, _, _, _, _, _, .cons hd tl, henv, hwf, ev => by
    cases ev with
    | cons evHd evTl =>
      obtain ⟨evHd', hvHd, hwfM⟩ := evalExprN_overlay_to_typed_aux hTyped hcall hd henv hwf evHd
      obtain ⟨evTl', hvTl, hwf2⟩ := evalArgsN_overlay_to_typed_aux hTyped hcall tl henv hwfM evTl
      exact ⟨.cons evHd' evTl', .cons hvHd hvTl, hwf2⟩
termination_by _ _ xs _ _ _ _ _ _ _ _ => sizeOf xs

end

/-- Exact-depth lowering from `overlayWorld wOrig fns` back to the real typed world `wOrig`
for any function call registered in `sigs` (with `WorldProvidesFnsTyped wOrig fns`). -/
theorem evalFnN_overlay_to_typed {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn}
    (hNodup : (fns.map (·.name)).Nodup)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns) :
    ∀ (d : Nat) {nm : String} {ptys : List Aiur.Ty} {rty : Aiur.Ty}
      {args : List (SourceValue F)} {h1 h2 : Heap F} {r : SourceValue F},
      sigs nm = some (ptys, rty) →
      List.Forall₂ (ValCoreOk enums) args ptys →
      HeapWellFormed enums h1 →
      EvalFnN (overlayWorld wOrig fns) d nm args h1 r h2 →
      EvalFnN wOrig d nm args h1 r h2 ∧ ValCoreOk enums r rty ∧ HeapWellFormed enums h2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro nm ptys rty args h1 h2 r hsig hargs hwf ev
    by_cases hmem : ∃ f ∈ fns, qualified f.name = nm
    · obtain ⟨f, hf, rfl⟩ := hmem
      have hsigF := hWT.sigs_fns f hf
      rw [hsig] at hsigF
      simp only [Option.some.injEq, Prod.mk.injEq] at hsigF
      obtain ⟨rfl, rfl⟩ := hsigF
      have hhas := overlayWorld_hasFns wOrig hNodup f hf
      have hplain : isPlainExpr (qualifyExprF F f.body) = true := by
        rw [isPlainExpr_qualifyExprF]; exact (hWT.bodies_typed f hf).isPlain
      obtain ⟨_, evBody⟩ := Backward.evalFnN_plain_inv hhas hplain ev
      have htyArgs : args.map Value.type = (fnCoreParams f).map Prod.snd :=
        valCoreOk_list_map_type hargs
      have hprepOrig := hOrigProv f hf args htyArgs
      rw [fnCoreParams_map_fst] at hprepOrig
      have henv := valCoreOk_zip_env hargs
      rw [fnCoreParams_map_fst] at henv
      obtain ⟨evBodyOrig, hvR, hwf2⟩ :=
        evalExprN_overlay_to_typed_aux hTyped (fun hlt hs ha hw e => ih _ hlt hs ha hw e)
          (hWT.bodies_typed f hf) henv hwf evBody
      exact ⟨.intro hprepOrig evBodyOrig, hvR, hwf2⟩
    · have hnot : ∀ f ∈ fns, qualified f.name ≠ nm := fun f hf heq => hmem ⟨f, hf, heq⟩
      have evOrig := hLib.selfContained d nm args h1 r h2 (hLib.sigs_nonBogus nm ptys rty hsig) hnot ev
      obtain ⟨hvR, hwf2⟩ := hLib.typed d nm ptys rty args h1 r h2 hnot hsig hargs hwf evOrig
      exact ⟨evOrig, hvR, hwf2⟩

/-- Exact-depth expression lowering from `overlayWorld wOrig fns` back to the real typed
world `wOrig`. -/
theorem evalExprN_overlay_to_typed {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn}
    (hNodup : (fns.map (·.name)).Nodup)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    {d : Nat} {Γ : CoreTyEnv} {loc : Environment F Nat} {e : Expr} {t : Aiur.Ty}
    {h1 h2 : Heap F} {r : SourceValue F}
    (hty : CoreHasTy sigs enums Γ e t)
    (henv : EnvCoreOk enums Γ loc)
    (hwf : HeapWellFormed enums h1)
    (ev : EvalExprN (overlayWorld wOrig fns) d [] loc (qualifyExprF F e) h1 r h2) :
    EvalExprN wOrig d [] loc (qualifyExprF F e) h1 r h2 ∧
      ValCoreOk enums r t ∧ HeapWellFormed enums h2 :=
  evalExprN_overlay_to_typed_aux hTyped
    (fun _ hs ha hw e => evalFnN_overlay_to_typed hNodup hOrigProv hTyped hLib hWT _ hs ha hw e)
    hty henv hwf ev

/-- Unbounded `EvalFn` lowering from `overlayWorld wOrig fns` back to the real typed world `wOrig`. -/
theorem evalFn_overlay_to_typed {wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {fns : List Fn}
    (hNodup : (fns.map (·.name)).Nodup)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    {nm : String} {ptys : List Aiur.Ty} {rty : Aiur.Ty}
    {args : List (SourceValue F)} {h1 h2 : Heap F} {r : SourceValue F}
    (hsig : sigs nm = some (ptys, rty))
    (hargs : List.Forall₂ (ValCoreOk enums) args ptys)
    (hwf : HeapWellFormed enums h1)
    (ev : EvalFn (overlayWorld wOrig fns) nm args h1 r h2) :
    EvalFn wOrig nm args h1 r h2 ∧ ValCoreOk enums r rty ∧ HeapWellFormed enums h2 := by
  obtain ⟨d, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  obtain ⟨evOrigN, hvR, hwf2⟩ :=
    evalFnN_overlay_to_typed hNodup hOrigProv hTyped hLib hWT d hsig hargs hwf evN
  exact ⟨evOrigN.toEvalFn, hvR, hwf2⟩

end CoreTyping

/-! ## Section 3: Depth-Tracked `Arith56WorldSpecN` & Depth-Tracked `ValEq` Transfer -/

section DepthTrackedTransfer

variable {F : Type} [Field F] [DecidableEq F]

/-- Depth-bounded demand-guarded specification of the 9 pure arithmetic helpers folded by
`PartialEval.tryFoldHelperCall`. -/
structure Arith56WorldSpecN (fns : List Fn) (w : World F) (arithD : Nat) : Prop where
  check_u8 :
    (∃ f ∈ fns, callsAny ["check_u8"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < 256 →
      EvalFnN w arithD (qualifyName "check_u8") [.field (k : F)] h (.tuple []) h
  check_u16 :
    (∃ f ∈ fns, callsAny ["check_u16"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < 65536 →
      EvalFnN w arithD (qualifyName "check_u16") [.field (k : F)] h (.tuple []) h
  check_u24 :
    (∃ f ∈ fns, callsAny ["check_u24"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < 16777216 →
      EvalFnN w arithD (qualifyName "check_u24") [.field (k : F)] h (.tuple []) h
  check_u56 :
    (∃ f ∈ fns, callsAny ["check_u56"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < natLimit →
      EvalFnN w arithD (qualifyName "check_u56") [.field (k : F)] h (.tuple []) h
  sub_borrow_56 :
    (∃ f ∈ fns, callsAny ["sub_borrow_56"] f.body = true) →
    ∀ (a b : Nat) (h : Heap F), a < natLimit → b < natLimit →
      EvalFnN w arithD (qualifyName "sub_borrow_56") [.field (a : F), .field (b : F)] h
        (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h
  split_32_24 :
    (∃ f ∈ fns, callsAny ["split_32_24"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < natLimit →
      EvalFnN w arithD (qualifyName "split_32_24") [.field (k : F)] h
        (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h
  mul_56 :
    (∃ f ∈ fns, callsAny ["mul_56"] f.body = true) →
    ∀ (a b : Nat) (h : Heap F), a < natLimit → b < natLimit → a * b < natLimit →
      EvalFnN w arithD (qualifyName "mul_56") [.field (a : F), .field (b : F)] h
        (.field ((a * b : Nat) : F)) h
  divmod_56 :
    (∃ f ∈ fns, callsAny ["divmod_56"] f.body = true) →
    ∀ (a b : Nat) (h : Heap F), a < natLimit → 0 < b → b < natLimit →
      EvalFnN w arithD (qualifyName "divmod_56") [.field (a : F), .field (b : F)] h
        (.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]) h
  fields_is_zero :
    (∃ f ∈ fns, callsAny ["Fields::is_zero"] f.body = true) →
    ∀ (k : Nat) (h : Heap F), k < natLimit →
      EvalFnN w arithD (qualifyName "Fields::is_zero") [.field (k : F)] h
        (.field ((if k == 0 then 1 else 0 : Nat) : F)) h

theorem Arith56WorldSpecN.lift_worldSub {fns : List Fn} {w1 w2 : World F} {arithD : Nat}
    (hsub : WorldSub w1 w2) (h : Arith56WorldSpecN fns w1 arithD) :
    Arith56WorldSpecN fns w2 arithD where
  check_u8 hc k hp hk := evalFnN_of_worldSub hsub (h.check_u8 hc k hp hk)
  check_u16 hc k hp hk := evalFnN_of_worldSub hsub (h.check_u16 hc k hp hk)
  check_u24 hc k hp hk := evalFnN_of_worldSub hsub (h.check_u24 hc k hp hk)
  check_u56 hc k hp hk := evalFnN_of_worldSub hsub (h.check_u56 hc k hp hk)
  sub_borrow_56 hc a b hp ha hb := evalFnN_of_worldSub hsub (h.sub_borrow_56 hc a b hp ha hb)
  split_32_24 hc k hp hk := evalFnN_of_worldSub hsub (h.split_32_24 hc k hp hk)
  mul_56 hc a b hp ha hb hm := evalFnN_of_worldSub hsub (h.mul_56 hc a b hp ha hb hm)
  divmod_56 hc a b hp ha hb1 hb2 := evalFnN_of_worldSub hsub (h.divmod_56 hc a b hp ha hb1 hb2)
  fields_is_zero hc k hp hk := evalFnN_of_worldSub hsub (h.fields_is_zero hc k hp hk)

theorem Arith56WorldSpec.lift_worldSub {fns : List Fn} {w1 w2 : World F}
    (hsub : WorldSub w1 w2) (h : Arith56WorldSpec fns w1) :
    Arith56WorldSpec fns w2 where
  check_u8 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.check_u8 hc k hp hk)
  check_u16 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.check_u16 hc k hp hk)
  check_u24 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.check_u24 hc k hp hk)
  check_u56 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.check_u56 hc k hp hk)
  sub_borrow_56 hc a b hp ha hb := PartialEvalProof.evalFn_of_worldSub hsub (h.sub_borrow_56 hc a b hp ha hb)
  split_32_24 hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.split_32_24 hc k hp hk)
  mul_56 hc a b hp ha hb hm := PartialEvalProof.evalFn_of_worldSub hsub (h.mul_56 hc a b hp ha hb hm)
  divmod_56 hc a b hp ha hb1 hb2 := PartialEvalProof.evalFn_of_worldSub hsub (h.divmod_56 hc a b hp ha hb1 hb2)
  fields_is_zero hc k hp hk := PartialEvalProof.evalFn_of_worldSub hsub (h.fields_is_zero hc k hp hk)

/-- Depth-tracked soundness of `PartialEval.tryFoldHelperCall`. -/
theorem tryFoldHelperCall_sound_N {fns : List Fn} {wOrig : World F} {arithD : Nat}
    (hspec : Arith56WorldSpecN fns wOrig arithD)
    {hOpt hOrig : Heap F} {locOpt : Environment F Nat}
    {nm : String} {svArgs : List SVal} {vsOrig : List (SourceValue F)} {svRes : SVal}
    (hcalled : ∃ f ∈ fns, callsAny [nm] f.body = true)
    (hargs : SValListDenotes hOpt hOrig locOpt svArgs vsOrig)
    (hfold : tryFoldHelperCall nm svArgs = some svRes) :
    ∃ vRes,
      EvalFnN wOrig arithD (qualifyName nm) vsOrig hOrig vRes hOrig ∧
      SValDenotes hOpt hOrig locOpt svRes vRes := by
  unfold tryFoldHelperCall at hfold
  split at hfold
  · -- check_u8
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil => rcases hargs.1 with ⟨_, rfl⟩; exact ⟨.tuple [], hspec.check_u8 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- check_u16
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil => rcases hargs.1 with ⟨_, rfl⟩; exact ⟨.tuple [], hspec.check_u16 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- check_u24
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil => rcases hargs.1 with ⟨_, rfl⟩; exact ⟨.tuple [], hspec.check_u24 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- check_u56
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil => rcases hargs.1 with ⟨_, rfl⟩; exact ⟨.tuple [], hspec.check_u56 hcalled k hOrig hk, ⟨[], rfl, trivial⟩⟩
    · cases hfold
  · -- sub_borrow_56
    rename_i a b; split at hfold
    · next hcond =>
      simp only [Option.some.injEq] at hfold; subst hfold
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | nil => exact False.elim hargs.2
        | cons v2 vs2 =>
          cases vs2 with
          | cons _ _ => exact False.elim hargs.2.2
          | nil =>
            rcases hargs.1 with ⟨_, rfl⟩; rcases hargs.2.1 with ⟨_, rfl⟩
            refine ⟨_, hspec.sub_borrow_56 hcalled a b hOrig hcond.1 hcond.2, ⟨_, rfl, ?_, ?_, trivial⟩⟩
            · exact ⟨by omega, rfl⟩
            · split <;> exact ⟨by unfold natLimit; omega, rfl⟩
    · cases hfold
  · -- split_32_24
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          refine ⟨_, hspec.split_32_24 hcalled k hOrig hk, ⟨_, rfl, ?_, ?_, trivial⟩⟩
          · exact ⟨by unfold natLimit at hk ⊢; omega, rfl⟩
          · exact ⟨by unfold natLimit at hk ⊢; omega, rfl⟩
    · cases hfold
  · -- mul_56
    rename_i a b; split at hfold
    · next hcond =>
      simp only [Option.some.injEq] at hfold; subst hfold
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | nil => exact False.elim hargs.2
        | cons v2 vs2 =>
          cases vs2 with
          | cons _ _ => exact False.elim hargs.2.2
          | nil =>
            rcases hargs.1 with ⟨_, rfl⟩; rcases hargs.2.1 with ⟨_, rfl⟩
            exact ⟨_, hspec.mul_56 hcalled a b hOrig hcond.1.1 hcond.1.2 hcond.2, ⟨hcond.2, rfl⟩⟩
    · cases hfold
  · -- divmod_56
    rename_i a b; split at hfold
    · next hcond =>
      simp only [Option.some.injEq] at hfold; subst hfold
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | nil => exact False.elim hargs.2
        | cons v2 vs2 =>
          cases vs2 with
          | cons _ _ => exact False.elim hargs.2.2
          | nil =>
            rcases hargs.1 with ⟨_, rfl⟩; rcases hargs.2.1 with ⟨_, rfl⟩
            refine ⟨_, hspec.divmod_56 hcalled a b hOrig hcond.1.1 hcond.1.2 hcond.2,
              ⟨_, rfl, ?_, ?_, trivial⟩⟩
            · exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self a b) hcond.1.1, rfl⟩
            · exact ⟨Nat.lt_trans (Nat.mod_lt a hcond.1.2) hcond.2, rfl⟩
    · cases hfold
  · -- Fields::is_zero
    rename_i k; split at hfold
    · next hk =>
      simp only [Option.some.injEq] at hfold; subst hfold
      cases vsOrig with
      | nil => exact False.elim hargs
      | cons v1 vs1 =>
        cases vs1 with
        | cons _ _ => exact False.elim hargs.2
        | nil =>
          rcases hargs.1 with ⟨_, rfl⟩
          refine ⟨_, hspec.fields_is_zero hcalled k hOrig hk, ?_⟩
          by_cases hkz : (k == 0) = true <;> simp [SValDenotes, hkz, natLimit]
    · cases hfold
  · cases hfold

private theorem forall₂_replicate_local {α β : Type} {R : α → β → Prop} {a : α} {b : β}
    (h : R a b) : ∀ n, List.Forall₂ R (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons h (forall₂_replicate_local h n)

/-! ### Explicit-Depth `EvalExprN` / `EvalExitN` Transfer Under `ValEq` -/

mutual

theorem evalExprN_valEq_transfer_N {wOpt wOrig : World F} {d dOut : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < dOut ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {e : Aiur.Generic.Expr F}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalExprN wOpt d types locOpt e hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalExprN wOrig dOut types locOrig e hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, .literal =>
    ⟨_, _, .literal, by rw [ValEq]⟩
  | _, _, _, _, _, _, _, _, henv, .var hl =>
    let ⟨vOrig, hlOrig, hv⟩ := henv.find?_some hl
    ⟨vOrig, _, .var hlOrig, hv⟩
  | _, _, _, _, _, _, _, _, _, .global hl hi v =>
    let ⟨rOrig, hOrig2, ev', hr⟩ :=
      evalExprN_valEq_transfer_N haux hcall (EnvValEq.nil _ _ _) v
    ⟨rOrig, hOrig2, .global (by rw [← haux.constant_eq]; exact hl) hi ev', hr⟩
  | _, _, _, _, _, _, _, _, henv, .tuple xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    ⟨.tuple vsOrig, hOrig2, .tuple ev', by rw [ValEq]; exact hvs⟩
  | _, _, _, _, _, _, _, _, henv, .array xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    ⟨.tuple vsOrig, hOrig2, .array ev', by rw [ValEq]; exact hvs⟩
  | _, _, _, _, _, _, _, _, henv, .repeat x => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    refine ⟨.tuple (List.replicate _ vOrig), hOrig2, .repeat ev', ?_⟩
    rw [ValEq, valEqList_iff_forall₂]
    exact forall₂_replicate_local hv _
  | _, _, _, _, _, _, _, _, henv, .index x hp => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
    exact ⟨rOrig, hOrig2, .index ev' hp', hr⟩
  | _, _, _, _, _, _, _, _, henv, .slice x hs => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    obtain ⟨rOrig, hs', hr⟩ := sliceValue_valEq hv hs
    exact ⟨rOrig, hOrig2, .slice ev' hs', hr⟩
  | _, _, _, _, _, _, _, _, henv, .builtin xs ha => by
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    obtain ⟨rOrig, ha', hr⟩ := builtin_apply_valEq hvs ha
    exact ⟨rOrig, hOrig2, .builtin ev' ha', hr⟩
  | _, _, _, _, _, _, _, _, henv, .update xs hu => by
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    obtain ⟨rOrig, hu', hr⟩ := update_value_valEq hvs hu
    exact ⟨rOrig, hOrig2, .update ev' hu', hr⟩
  | _, _, _, _, _, _, _, _, henv, .record xs => by
    obtain ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    refine ⟨_, hOrig2, .record ev', ?_⟩
    rw [ValEq]
    exact ⟨rfl, rfl, recordHead_order_valEq _ hvs (by simp [ValEq, ValEqList])⟩
  | _, _, _, _, _, _, _, _, henv, .member x hm => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    obtain ⟨rOrig, hm', hr⟩ := memberValue_valEq hv hm
    exact ⟨rOrig, hOrig2, .member ev' hm', hr⟩
  | _, _, _, _, _, _, _, _, henv, .construct xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    ⟨_, hOrig2, .construct ev', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, _, _, _, _, _, _, henv, .constructAs xs =>
    let ⟨vsOrig, hOrig2, ev', hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    ⟨_, hOrig2, .constructAs ev', by rw [ValEq]; exact ⟨rfl, rfl, hvs⟩⟩
  | _, _, _, _, _, _, _, _, henv, .project x hp => by
    obtain ⟨vOrig, hOrig2, ev', hv⟩ := evalExprN_valEq_transfer_N haux hcall henv x
    obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hv hp
    exact ⟨rOrig, hOrig2, .project ev' hp', hr⟩
  | _, _, _, _, _, _, _, _, henv, .letValue v hm body => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨bOrig, hmOrig, hb⟩ := matchPattern_valEq haux hin hm
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExprN_valEq_transfer_N haux hcall (hb.append henvM) body
    exact ⟨rOrig, hOrig2, .letValue evV hmOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, henv, .store v => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    refine ⟨.ptr inOrig.type hOrigM.length, hOrigM ++ [inOrig], .store evV, ?_⟩
    rw [ValEq]
    refine ⟨hin.type_eq, by simp, _, inOrig, by simp, by simp, rfl, rfl, ?_⟩
    exact ValEq.mono (Heap.Extends.append_right _ _) (Heap.Extends.append_right _ _) (Nat.le_refl _) hin
  | _, _, _, _, _, _, _, _, henv, .load v hl => by
    obtain ⟨pOrig, hOrig2, evV, hp⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨rOrig, hlOrig, hr⟩ := loadValue_valEq hp hl
    exact ⟨rOrig, hOrig2, .load evV hlOrig, hr⟩
  | _, _, _, _, _, _, _, _, henv, .hint k ht => by
    obtain ⟨_, hOrig2, evK, _⟩ := evalExprN_valEq_transfer_N haux hcall henv k
    exact ⟨_, hOrig2, .hint evK (by rw [← haux.typed_eq]; exact ht),
      ValEq.refl_of_pointerFree (Constant.toValue_pointerFree _)⟩
  | _, _, _, _, _, _, _, _, henv, .neg v hop => by
    obtain ⟨inOrig, hOrig2, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨hop', hr⟩ := evalNeg_valEq hin hop
    exact ⟨_, hOrig2, .neg evV hop', hr⟩
  | _, _, _, _, _, _, _, _, henv, .binary l r hop => by
    obtain ⟨xOrig, hOrigM, evL, hx⟩ := evalExprN_valEq_transfer_N haux hcall henv l
    have henvM := henv.mono l.heap_extends evL.heap_extends l.heap_extends.length_le
    obtain ⟨yOrig, hOrig2, evR, hy⟩ := evalExprN_valEq_transfer_N haux hcall henvM r
    have hx2 := hx.mono_heaps r.heap_extends evR.heap_extends
    obtain ⟨hop', hr⟩ := evalBinOp_valEq hx2 hy hop
    exact ⟨_, hOrig2, .binary evL evR hop', hr⟩
  | _, _, _, _, _, _, _, _, henv, .call hlt xs cal => by
    obtain ⟨vsOrig, hOrigM, evArgs, hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henv xs
    obtain ⟨dSub, rOrig, hOrig2, hltOut, evCal, hr⟩ := hcall hlt hvs cal
    exact ⟨rOrig, hOrig2, .call hltOut evArgs evCal, hr⟩
  | _, _, _, _, _, _, _, _, henv, .matchValue v hs br => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨bOrig, hsOrig, hb⟩ := selectArm_valEq haux hin hs
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExprN_valEq_transfer_N haux hcall (hb.append henvM) br
    exact ⟨rOrig, hOrig2, .matchValue evV hsOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, henv, .block b =>
    let ⟨rOrig, hOrig2, evB, hr⟩ := evalExprN_valEq_transfer_N haux hcall henv b
    ⟨rOrig, hOrig2, .block evB, hr⟩
  | _, _, _, _, _, _, _, _, henv, .blockExit b =>
    let ⟨rOrig, hOrig2, evB, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv b
    ⟨rOrig, hOrig2, .blockExit evB, hr⟩

theorem evalArgsN_valEq_transfer_N {wOpt wOrig : World F} {d dOut : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < dOut ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {vsOpt : List (SourceValue F)},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalArgsN wOpt d types locOpt es hOpt1 vsOpt hOpt2 →
      ∃ vsOrig hOrig2,
        EvalArgsN wOrig dOut types locOrig es hOrig1 vsOrig hOrig2 ∧
        ValEqList hOpt2 hOrig2 hOpt2.length vsOpt vsOrig
  | _, _, _, _, _, _, _, _, _, .nil =>
    ⟨[], _, .nil, by simp [ValEqList]⟩
  | _, _, _, _, _, _, _, _, henv, .cons hd tl => by
    obtain ⟨vOrig, hOrigM, evHd, hv⟩ := evalExprN_valEq_transfer_N haux hcall henv hd
    have henvM := henv.mono hd.heap_extends evHd.heap_extends hd.heap_extends.length_le
    obtain ⟨vsOrig, hOrig2, evTl, hvs⟩ := evalArgsN_valEq_transfer_N haux hcall henvM tl
    have hv2 := hv.mono_heaps tl.heap_extends evTl.heap_extends
    exact ⟨vOrig :: vsOrig, hOrig2, .cons evHd evTl, by rw [ValEqList]; exact ⟨hv2, hvs⟩⟩

theorem evalExitN_valEq_transfer_N {wOpt wOrig : World F} {d dOut : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < dOut ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {e : Aiur.Generic.Expr F}
      {hOpt1 hOpt2 hOrig1 : Heap F} {t : ExitTarget} {rOpt : SourceValue F},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalExitN wOpt d types locOpt e hOpt1 t rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalExitN wOrig dOut types locOrig e hOrig1 t rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, henv, .exit v =>
    let ⟨r, h, ev, hr⟩ := evalExprN_valEq_transfer_N haux hcall henv v; ⟨r, h, .exit ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .exitPayload v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .exitPayload ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromBlock hd b =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv b; ⟨r, h, .fromBlock hd ev, hr⟩
  | _, _, _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall (EnvValEq.nil _ _ _) v
    ⟨r, h, .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromTuple xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromTuple ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromArray xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromArray ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromRepeat v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromRepeat ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromIndex v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromIndex ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromSlice v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromSlice ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromBuiltin xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromBuiltin ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromUpdate xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromUpdate ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromRecord xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromRecord ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromMember v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromMember ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromConstruct xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromConstruct ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromConstructAs xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromConstructAs ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromProject v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromProject ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromLetValue v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromLetValue ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .letBody v hm b => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨bOrig, hmOrig, hb⟩ := matchPattern_valEq haux hin hm
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExitN_valEq_transfer_N haux hcall (hb.append henvM) b
    exact ⟨rOrig, hOrig2, .letBody evV hmOrig evB, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromStore v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromStore ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromLoad v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromLoad ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromHint v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromHint ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromNeg v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromNeg ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .binaryLeft v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .binaryLeft ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .binaryRight l r => by
    obtain ⟨_, hOrigM, evL, _⟩ := evalExprN_valEq_transfer_N haux hcall henv l
    have henvM := henv.mono l.heap_extends evL.heap_extends l.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evR, hr⟩ := evalExitN_valEq_transfer_N haux hcall henvM r
    exact ⟨rOrig, hOrig2, .binaryRight evL evR, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromCall xs =>
    let ⟨r, h, ev, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henv xs; ⟨r, h, .fromCall ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .fromMatchValue v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .fromMatchValue ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .matchBody v hs b => by
    obtain ⟨inOrig, hOrigM, evV, hin⟩ := evalExprN_valEq_transfer_N haux hcall henv v
    obtain ⟨bOrig, hsOrig, hb⟩ := selectArm_valEq haux hin hs
    have henvM := henv.mono v.heap_extends evV.heap_extends v.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evB, hr⟩ := evalExitN_valEq_transfer_N haux hcall (hb.append henvM) b
    exact ⟨rOrig, hOrig2, .matchBody evV hsOrig evB, hr⟩

theorem evalArgsExitN_valEq_transfer_N {wOpt wOrig : World F} {d dOut : Nat}
    (haux : SameAuxWorld wOpt wOrig)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < dOut ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ {types : Types} {locOpt locOrig : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {t : ExitTarget} {rOpt : SourceValue F},
      EnvValEq hOpt1 hOrig1 hOpt1.length locOpt locOrig →
      EvalArgsExitN wOpt d types locOpt es hOpt1 t rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalArgsExitN wOrig dOut types locOrig es hOrig1 t rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, _, _, _, _, _, henv, .head v =>
    let ⟨r, h, ev, hr⟩ := evalExitN_valEq_transfer_N haux hcall henv v; ⟨r, h, .head ev, hr⟩
  | _, _, _, _, _, _, _, _, _, henv, .tail hd tl => by
    obtain ⟨_, hOrigM, evHd, _⟩ := evalExprN_valEq_transfer_N haux hcall henv hd
    have henvM := henv.mono hd.heap_extends evHd.heap_extends hd.heap_extends.length_le
    obtain ⟨rOrig, hOrig2, evTl, hr⟩ := evalArgsExitN_valEq_transfer_N haux hcall henvM tl
    exact ⟨rOrig, hOrig2, .tail evHd evTl, hr⟩

end

end DepthTrackedTransfer

/-! ## Section 4: Explicit Depth-Tracked Expression Backward Simulation (`partialEvalExpr_backward_typed_N`) -/

section DepthTrackedExprSim

variable {F : Type} [Field F] [DecidableEq F]

/-- Base call depth in `wOrig` for an expression evaluated at call depth `d` in `wOpt`,
leaving headroom for any subcall at depth `< d` and any folded `Arith56` helper of depth `arithD`. -/
def peBaseDepth (maxSpecDepth arithD d : Nat) : Nat :=
  (maxSpecDepth + 1) * d + arithD + 1

/-- Output call depth in `wOrig` for a function call evaluated at call depth `d` in `wOpt`,
accounting for up to `maxSpecDepth` nested specialized calls per `peFn` body. -/
def peOutDepth (maxSpecDepth arithD d : Nat) : Nat :=
  peBaseDepth maxSpecDepth arithD d + maxSpecDepth

theorem arithD_lt_peBaseDepth (maxSpecDepth arithD d : Nat) :
    arithD < peBaseDepth maxSpecDepth arithD d := by
  unfold peBaseDepth; omega

theorem peOutDepth_lt_peBaseDepth {maxSpecDepth arithD d' d : Nat} (hlt : d' < d) :
    peOutDepth maxSpecDepth arithD d' < peBaseDepth maxSpecDepth arithD d := by
  unfold peOutDepth peBaseDepth
  have hmul : (maxSpecDepth + 1) * (d' + 1) ≤ (maxSpecDepth + 1) * d :=
    Nat.mul_le_mul_left (maxSpecDepth + 1) hlt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

theorem peOutDepth_lt_peOutDepth {maxSpecDepth arithD d' d : Nat} (hlt : d' < d) :
    peOutDepth maxSpecDepth arithD d' < peOutDepth maxSpecDepth arithD d :=
  Nat.lt_of_lt_of_le (peOutDepth_lt_peBaseDepth hlt) (Nat.le_add_right _ _)

set_option maxHeartbeats 2400000 in
mutual

/-- Depth-tracked expression-level backward simulation into `wOrig` (used with
`wOrig := overlayWorld wReal fns` before lowering via `evalExprN_overlay_to_typed`).
Every recursive specialization of depth `fuel` adds exactly `+1` to the explicit output
`EvalExprN` depth, yielding `EvalExprN wOrig (baseD + fuel)`. -/
theorem peExpr_backward_N (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {d baseD arithD : Nat}
    (harithLt : arithD < baseD)
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (harith : Arith56WorldSpecN fns wOrig arithD)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < baseD ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ (fuel : Nat) (curFn : Option String) (dynFns : List String)
      (senv : SEnv) (e : Expr) (st : PEState)
      {locOpt locOpt' locOrig : Environment F Nat} {hOpt1 hOpt2 hOrig1 : Heap F},
      isCleanExpr e = true →
      scopedExpr (senv.map Prod.fst) e = true →
      (∀ nm, callsAny [nm] e = true → ∃ f ∈ fns, callsAny [nm] f.body = true) →
      SEnvNotPEGe st.nextId senv →
      EnvDenotes hOpt1 hOrig1 locOpt senv locOrig →
      EvalLetsN wOpt d locOpt
        (peExpr cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv e st).1.1
        hOpt1 locOpt' hOpt2 →
      ∃ vOrig hOrig2,
        EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F e) hOrig1 vOrig hOrig2 ∧
        SValDenotes hOpt2 hOrig2 locOpt'
          (peExpr cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv e st).1.2 vOrig
  | _, _, _, _, .literal n, st, _, _, _, _, _, _, _, _, _, _, _, ev => by
    rw [peExpr] at ev ⊢
    by_cases hlt : n < natLimit
    · simp only [hlt, ↓reduceIte] at ev ⊢; cases ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact ⟨.field (n : F), _, .literal, ⟨hlt, rfl⟩⟩
    · simp only [hlt, ↓reduceIte] at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      cases evBs; simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs
      exact ⟨.field (n : F), _, .literal, ⟨.field (n : F), hfind, by rw [ValEq]⟩⟩
  | _, _, _, senv, .var x, st, _, _, _, _, _, _, _, hsc, _, _, henv, ev => by
    rw [peExpr] at ev ⊢
    cases hl : senv.lookup x with
    | none => exact absurd hl (lookup_ne_none_of_mem_map_fst (List.contains_iff_mem.mp hsc))
    | some sv =>
      rw [hl] at ev; dsimp only at ev ⊢; cases ev
      obtain ⟨vOrig, hfindOrig, hsv⟩ := henv x sv hl
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact ⟨vOrig, _, .var hfindOrig, hsv⟩
  | _, _, _, _, .global _ _, _, _, _, _, _, _, _, hc, _, _, _, _, _ => by cases hc
  | _, _, _, _, .control _ _, _, _, _, _, _, _, _, hc, _, _, _, _, _ => by cases hc
  | fuel, cur, dyn, senv, .tuple xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; rw [map_qualifyExpr_map_cast]
    exact ⟨.tuple vsOrig, hOrig2, .tuple evArgs, ⟨vsOrig, rfl, hvs⟩⟩
  | fuel, cur, dyn, senv, .array xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; rw [map_qualifyExpr_map_cast]
    exact ⟨.tuple vsOrig, hOrig2, .array evArgs, ⟨vsOrig, rfl, hvs⟩⟩
  | fuel, cur, dyn, senv, .construct en targs c xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    cases targs with
    | some ts =>
      cases ts with
      | nil =>
        dsimp only at ev ⊢
        obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
          peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
        rw [h1] at hvs; dsimp only at hvs
        simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, Aiur.Generic.Expr.map]
        rw [map_qualifyExpr_map_cast]
        exact ⟨_, hOrig2, .construct evArgs, ⟨vsOrig, by rw [instanceName_nil], hvs⟩⟩
      | cons t ts =>
        dsimp only at ev ⊢
        obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
        obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
          peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
        rw [h1] at hvs; dsimp only at hvs
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
        rw [map_qualifyExpr_map_cast] at evRhs ⊢
        cases evRhs with
        | construct hargs =>
          have hveq := evalArgsN_reifySValList_backward hvs hargs
          exact ⟨_, hOrig2, .construct evArgs, ⟨_, hfind, by rw [ValEq]; exact ⟨rfl, rfl, hveq⟩⟩⟩
    | none =>
      dsimp only at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
        peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hvs; dsimp only at hvs
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      rw [map_qualifyExpr_map_cast] at evRhs ⊢
      cases evRhs with
      | construct hargs =>
        have hveq := evalArgsN_reifySValList_backward hvs hargs
        exact ⟨_, hOrig2, .construct evArgs, ⟨_, hfind, by rw [ValEq]; exact ⟨rfl, rfl, hveq⟩⟩⟩
  | fuel, cur, dyn, senv, .constructAs ps ty c xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    rw [map_qualifyExpr_map_cast] at evRhs ⊢
    cases evRhs with
    | constructAs hargs =>
      have hveq := evalArgsN_reifySValList_backward hvs hargs
      exact ⟨_, hOrig2, .constructAs evArgs, ⟨_, hfind, by rw [ValEq]; exact ⟨rfl, rfl, hveq⟩⟩⟩
  | fuel, cur, dyn, senv, .record hd xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    rw [map_qualifyExpr_map_cast] at evRhs ⊢
    cases evRhs with
    | record hargs =>
      have hveq := evalArgsN_reifySValList_backward hvs hargs
      exact ⟨_, hOrig2, .record evArgs,
        ⟨_, hfind, by rw [ValEq]; exact ⟨rfl, rfl, recordHead_order_valEq _ hveq (by simp [ValEq, ValEqList])⟩⟩⟩
  | fuel, cur, dyn, senv, .update ps xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
      peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hvs; dsimp only at hvs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    rw [map_qualifyExpr_map_cast] at evRhs ⊢
    cases evRhs with
    | update hargs hu =>
      have hveq := evalArgsN_reifySValList_backward hvs hargs
      obtain ⟨rOrig, hu', hr⟩ := update_value_valEq hveq hu
      exact ⟨rOrig, hOrig2, .update evArgs hu', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .repeat x n, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
      peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hsv; dsimp only at hsv
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    cases evRhs with
    | «repeat» evRe =>
      have hveq := evalExprN_reifySVal_backward hsv evRe
      exact ⟨.tuple (List.replicate n vOrig), hOrig2, .repeat evX,
        ⟨_, hfind, by rw [ValEq, valEqList_iff_forall₂]; exact forall₂_replicate_local hveq n⟩⟩
  | fuel, cur, dyn, senv, .slice x s t, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
      peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hsv; dsimp only at hsv
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    cases evRhs with
    | slice evRe hs =>
      have hveq := evalExprN_reifySVal_backward hsv evRe
      obtain ⟨rOrig, hs', hr⟩ := sliceValue_valEq hveq hs
      exact ⟨rOrig, hOrig2, .slice evX hs', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .member x fld, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
      peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hsv; dsimp only at hsv
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    cases evRhs with
    | member evRe hm =>
      have hveq := evalExprN_reifySVal_backward hsv evRe
      obtain ⟨rOrig, hm', hr⟩ := memberValue_valEq hveq hm
      exact ⟨rOrig, hOrig2, .member evX hm', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .store x, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    cases hds : cfg.deferStore with
    | true =>
      rw [hds] at ev; simp only [↓reduceIte] at ev ⊢
      obtain ⟨vOrig, hOrigM, evX, hsv⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      refine ⟨.ptr vOrig.type hOrigM.length, hOrigM ++ [vOrig], .store evX, ?_⟩
      exact ⟨vOrig.type, hOrigM.length, vOrig, rfl, by simp, rfl,
        hsv.mono_heaps (Heap.Extends.refl _) (Heap.Extends.append_right _ _)⟩
    | false =>
      rw [hds] at ev; simp only [Bool.false_eq_true, ↓reduceIte] at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vOrig, hOrigM, evX, hsv⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | store evRe =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        refine ⟨.ptr vOrig.type hOrigM.length, hOrigM ++ [vOrig], .store evX, _, hfind, ?_⟩
        rw [ValEq]
        refine ⟨hveq.type_eq, by simp, _, vOrig, by simp, by simp, rfl, rfl, ?_⟩
        exact ValEq.mono (Heap.Extends.append_right _ _) (Heap.Extends.append_right _ _) (Nat.le_refl _) hveq
  | fuel, cur, dyn, senv, .load x, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    cases sv with
    | ptr inner =>
      dsimp only at ev ⊢
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
      rw [h1] at hsv; dsimp only at hsv
      rcases hsv with ⟨t, a, wOrig, rfl, ha, hty, hw⟩
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact ⟨wOrig, hOrig2, .load evX (by simp [loadValue, ha, hty]), hw⟩
    | lit _ | subLit _ _ | var _ | tuple _ | array _ | ctor _ _ _ =>
      dsimp only at ev ⊢
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | load evRe hl =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        obtain ⟨rOrig, hl', hr⟩ := loadValue_valEq hveq hl
        exact ⟨rOrig, hOrig2, .load evX hl', ⟨_, hfind, hr⟩⟩
  | fuel, cur, dyn, senv, .project x i, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    have hres : EvalLetsN wOpt d locOpt (emitResidual bs (.project (reifySVal sv) i) st1).1.1 hOpt1 locOpt' hOpt2 →
        ∃ vOrig hOrig2,
          EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F (.project x i)) hOrig1 vOrig hOrig2 ∧
          SValDenotes hOpt2 hOrig2 locOpt' (emitResidual bs (.project (reifySVal sv) i) st1).1.2 vOrig := by
      intro evF
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv evF
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | project evRe hp =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hveq hp
        exact ⟨rOrig, hOrig2, .project evX hp', ⟨_, hfind, hr⟩⟩
    cases sv with
    | tuple svs | array svs =>
      dsimp only at ev ⊢
      cases hi : svs[i]? with
      | some svi =>
        rw [hi] at ev; dsimp only at ev ⊢
        obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
          peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
        rw [h1] at hsv; dsimp only at hsv
        rcases hsv with ⟨vs, rfl, hvs⟩
        obtain ⟨vi, hvi, hviDen⟩ := svalListDenotes_getElem?_some hvs hi
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact ⟨vi, hOrig2, .project evX (by simp [projectValue, hvi]), hviDen⟩
      | none => rw [hi] at ev; dsimp only at ev ⊢; exact hres ev
    | lit _ | subLit _ _ | var _ | ctor _ _ _ | ptr _ => dsimp only at ev ⊢; exact hres ev
  | fuel, cur, dyn, senv, .index x i, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    have hres : EvalLetsN wOpt d locOpt (emitResidual bs (.index (reifySVal sv) i) st1).1.1 hOpt1 locOpt' hOpt2 →
        ∃ vOrig hOrig2,
          EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F (.index x i)) hOrig1 vOrig hOrig2 ∧
          SValDenotes hOpt2 hOrig2 locOpt' (emitResidual bs (.index (reifySVal sv) i) st1).1.2 vOrig := by
      intro evF
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv evF
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | index evRe hp =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        obtain ⟨rOrig, hp', hr⟩ := projectValue_valEq hveq hp
        exact ⟨rOrig, hOrig2, .index evX hp', ⟨_, hfind, hr⟩⟩
    cases sv with
    | tuple svs | array svs =>
      dsimp only at ev ⊢
      cases hi : svs[i]? with
      | some svi =>
        rw [hi] at ev; dsimp only at ev ⊢
        obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
          peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
        rw [h1] at hsv; dsimp only at hsv
        rcases hsv with ⟨vs, rfl, hvs⟩
        obtain ⟨vi, hvi, hviDen⟩ := svalListDenotes_getElem?_some hvs hi
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact ⟨vi, hOrig2, .index evX (by simp [projectValue, hvi]), hviDen⟩
      | none => rw [hi] at ev; dsimp only at ev ⊢; exact hres ev
    | lit _ | subLit _ _ | var _ | ctor _ _ _ | ptr _ => dsimp only at ev ⊢; exact hres ev
  | fuel, cur, dyn, senv, .hint ty k ch, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv k st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv ev
    obtain ⟨vOrig, hOrig2, evK, hsv⟩ :=
      peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv k st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
    rw [h1] at hsv; dsimp only at hsv
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
    cases evRhs with
    | hint evRe ht =>
      exact ⟨_, hOrig2, .hint evK (by rw [← haux.typed_eq]; exact ht),
        ⟨_, hfind, ValEq.refl_of_pointerFree (Constant.toValue_pointerFree _)⟩⟩
  | fuel, cur, dyn, senv, .neg x, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨bs, sv⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    have hres : EvalLetsN wOpt d locOpt (emitResidual bs (.neg (reifySVal sv)) st1).1.1 hOpt1 locOpt' hOpt2 →
        ∃ vOrig hOrig2,
          EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F (.neg x)) hOrig1 vOrig hOrig2 ∧
          SValDenotes hOpt2 hOrig2 locOpt' (emitResidual bs (.neg (reifySVal sv)) st1).1.2 vOrig := by
      intro evF
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv evF
      obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hsv; dsimp only at hsv
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | neg evRe hop =>
        have hveq := evalExprN_reifySVal_backward hsv evRe
        obtain ⟨hop', hr⟩ := evalNeg_valEq hveq hop
        exact ⟨_, hOrig2, .neg evX hop', ⟨_, hfind, hr⟩⟩
    cases sv with
    | lit n =>
      cases n with
      | zero =>
        obtain ⟨vOrig, hOrig2, evX, hsv⟩ :=
          peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv x st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
        rw [h1] at hsv; dsimp only at hsv
        rcases hsv with ⟨h0, rfl⟩
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact ⟨.field ((0 : Nat) : F), hOrig2, .neg evX (by simp [evalNeg]), ⟨h0, rfl⟩⟩
      | succ m => exact hres ev
    | subLit _ _ | var _ | tuple _ | array _ | ctor _ _ _ | ptr _ => dsimp only at ev ⊢; exact hres ev
  | fuel, cur, dyn, senv, .binary op l r, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    simp only [isCleanExpr, scopedExpr, Bool.and_eq_true] at hc hsc
    have hcallsL : ∀ nm, callsAny [nm] l = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hcallsR : ∀ nm, callsAny [nm] r = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hfnCleanMap : ∀ p ∈ fns.map fun f => (f.name, f), isCleanExpr p.2.body = true :=
      fun p hp => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hp; hfnClean p.2 hmem
    have hfnScopedMap : ∀ p ∈ fns.map fun f => (f.name, f), scopedExpr (p.2.params.map Prod.fst) p.2.body = true :=
      fun p hp => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hp; hfnScoped p.2 hmem
    rw [peExpr] at ev ⊢
    have hsyn1 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv l st hc.1 hsc.1 hsenv
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv l st with ⟨⟨b1, sv1⟩, st1⟩
    rw [h1] at hsyn1 ev ⊢; dsimp only at hsyn1 ev ⊢
    have hsyn2 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv r st1 hc.2 hsc.2 (hsenv.mono hsyn1.1)
    rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv r st1 with ⟨⟨b2, sv2⟩, st2⟩
    rw [h2] at hsyn2 ev ⊢; dsimp only at hsyn2 ev ⊢
    have hboth : ∀ {locM2 : Environment F Nat} {hOptM2 : Heap F},
        EvalLetsN wOpt d locOpt (b1 ++ b2) hOpt1 locM2 hOptM2 →
        ∃ vL hOrigM vR hOrig2,
          EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F l) hOrig1 vL hOrigM ∧
          EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F r) hOrigM vR hOrig2 ∧
          SValDenotes hOptM2 hOrig2 locM2 sv1 vL ∧
          SValDenotes hOptM2 hOrig2 locM2 sv2 vR := by
      intro locM2 hOptM2 evBoth
      obtain ⟨locM1, hOptM1, evB1, evB2⟩ := evBoth.split_append
      obtain ⟨vL, hOrigM, evL, hsv1⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv l st hc.1 hsc.1 hcallsL hsenv henv (by rw [h1]; exact evB1)
      rw [h1] at hsv1; dsimp only at hsv1
      have henvM := EnvDenotes.lift evB1.heap_extends evL.heap_extends
        (evB1.preserves_notPEGe hsyn1.2.1) hsenv henv
      obtain ⟨vR, hOrig2, evR, hsv2⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv r st1 hc.2 hsc.2 hcallsR (hsenv.mono hsyn1.1) henvM (by rw [h2]; exact evB2)
      rw [h2] at hsv2; dsimp only at hsv2
      have hsv1' := SValDenotes.lift evB2.heap_extends evR.heap_extends
        (evB2.preserves_notPEGe hsyn2.2.1) hsyn1.2.2 hsv1
      exact ⟨vL, hOrigM, vR, hOrig2, evL, evR, hsv1', hsv2⟩
    have hfallback :
        EvalLetsN wOpt d locOpt (emitResidual (b1 ++ b2) (.binary op (reifySVal sv1) (reifySVal sv2)) st2).1.1
          hOpt1 locOpt' hOpt2 →
        ∃ vOrig hOrig2,
          EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F (.binary op l r)) hOrig1 vOrig hOrig2 ∧
          SValDenotes hOpt2 hOrig2 locOpt'
            (emitResidual (b1 ++ b2) (.binary op (reifySVal sv1) (reifySVal sv2)) st2).1.2 vOrig := by
      intro evF
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv evF
      obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, hsv1, hsv2⟩ := hboth evBs
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      cases evRhs with
      | binary evRe1 evRe2 hop =>
        have hveq1 := evalExprN_reifySVal_backward hsv1 evRe1
        have hsv2' := hsv2.mono_heaps evRe1.heap_extends (Heap.Extends.refl _)
        have hveq2 := evalExprN_reifySVal_backward hsv2' evRe2
        have hveq1' := hveq1.mono_heaps evRe2.heap_extends (Heap.Extends.refl _)
        obtain ⟨hop', hr⟩ := evalBinOp_valEq hveq1' hveq2 hop
        exact ⟨_, hOrig2, .binary evL evR hop', ⟨_, hfind, hr⟩⟩
    cases op with
    | add =>
      cases sv1 with
      | lit a =>
        cases sv2 with
        | lit b =>
          dsimp only at ev ⊢
          by_cases hcond : (a < natLimit && b < natLimit && a + b < natLimit) = true
          · simp only [hcond, ↓reduceIte] at ev ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := hboth ev
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
            exact ⟨.field ((a + b : Nat) : F), hOrig2,
              .binary evL evR (by simp [evalBinOp, Nat.cast_add]), ⟨hcond.2, rfl⟩⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev ⊢; exact hfallback ev
        | _ => exact hfallback ev
      | _ => exact hfallback ev
    | sub =>
      cases sv1 with
      | lit a =>
        cases sv2 with
        | lit b =>
          dsimp only at ev ⊢
          by_cases hcond : (a < natLimit && b < natLimit) = true
          · simp only [hcond, ↓reduceIte] at ev ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            by_cases hle : b ≤ a
            · simp only [hle, ↓reduceIte] at ev ⊢
              obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := hboth ev
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              exact ⟨.field ((a - b : Nat) : F), hOrig2,
                .binary evL evR (by simp [evalBinOp, Nat.cast_sub hle]), ⟨by omega, rfl⟩⟩
            · simp only [hle, ↓reduceIte] at ev ⊢
              obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := hboth ev
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
              exact ⟨.field ((a : F) - (b : F)), hOrig2,
                .binary evL evR (by simp [evalBinOp]), ⟨by omega, hcond.2, rfl⟩⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev ⊢; exact hfallback ev
        | _ => exact hfallback ev
      | _ => exact hfallback ev
    | mul =>
      cases sv1 with
      | lit a =>
        cases sv2 with
        | lit b =>
          dsimp only at ev ⊢
          by_cases hcond : (a < natLimit && b < natLimit && a * b < natLimit) = true
          · simp only [hcond, ↓reduceIte] at ev ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨vL, hOrigM, vR, hOrig2, evL, evR, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := hboth ev
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
            exact ⟨.field ((a * b : Nat) : F), hOrig2,
              .binary evL evR (by simp [evalBinOp, Nat.cast_mul]), ⟨hcond.2, rfl⟩⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev ⊢; exact hfallback ev
        | _ => exact hfallback ev
      | _ => exact hfallback ev
    | div => exact hfallback ev
  | fuel, cur, dyn, senv, .builtin op xs, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bs, svs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    have hfallback :
        EvalLetsN wOpt d locOpt (emitResidual bs (.builtin op (reifySValList svs)) st1).1.1 hOpt1 locOpt' hOpt2 →
        ∃ vOrig hOrig2,
          EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F (.builtin op xs)) hOrig1 vOrig hOrig2 ∧
          SValDenotes hOpt2 hOrig2 locOpt' (emitResidual bs (.builtin op (reifySValList svs)) st1).1.2 vOrig := by
      intro evF
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv evF
      obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
        peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hvs; dsimp only at hvs
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      rw [map_qualifyExpr_map_cast] at evRhs ⊢
      cases evRhs with
      | builtin hargs ha =>
        have hveq := evalArgsN_reifySValList_backward hvs hargs
        obtain ⟨rOrig, ha', hr⟩ := builtin_apply_valEq hveq ha
        exact ⟨rOrig, hOrig2, .builtin evArgs ha', ⟨_, hfind, hr⟩⟩
    cases op with
    | assertEq msg =>
      cases svs with
      | cons sv1 rest1 =>
        cases sv1 with
        | lit a =>
          cases rest1 with
          | cons sv2 rest2 =>
            cases sv2 with
            | lit b =>
              cases rest2 with
              | nil =>
                dsimp only at ev ⊢
                by_cases hcond : (a == b && a < natLimit) = true
                · simp only [hcond, ↓reduceIte] at ev ⊢
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                  obtain ⟨rfl, _⟩ := hcond
                  obtain ⟨vsOrig, hOrig2, evArgs, hvs⟩ :=
                    peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
                      fuel cur dyn senv xs st hc hsc hcalls hsenv henv (by rw [h1]; exact ev)
                  rw [h1] at hvs; dsimp only at hvs
                  cases vsOrig with
                  | nil => exact False.elim hvs
                  | cons v1 vs1 =>
                    cases vs1 with
                    | nil => exact False.elim hvs.2
                    | cons v2 vs2 =>
                      cases vs2 with
                      | cons _ _ => exact False.elim hvs.2.2
                      | nil =>
                        rcases hvs.1 with ⟨_, rfl⟩; rcases hvs.2.1 with ⟨_, rfl⟩
                        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                        rw [map_qualifyExpr_map_cast]
                        exact ⟨.tuple [], hOrig2,
                          .builtin evArgs (by simp [Builtin.apply, evalAssertEq, Value.pointerFree]),
                          ⟨[], rfl, trivial⟩⟩
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev ⊢; exact hfallback ev
              | cons _ _ => exact hfallback ev
            | _ => exact hfallback ev
          | nil => exact hfallback ev
        | _ => exact hfallback ev
      | nil => exact hfallback ev
    | _ => exact hfallback ev
  | fuel, cur, dyn, senv, .letValue p rhs body, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    simp only [isCleanExpr, scopedExpr, Bool.and_eq_true] at hc hsc
    have hcallsRhs : ∀ nm, callsAny [nm] rhs = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hcallsBody : ∀ nm, callsAny [nm] body = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
    have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
    rw [peExpr] at ev ⊢
    have hsyn1 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv rhs st hc.1.2 hsc.1 hsenv
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv rhs st with ⟨⟨bRhs, svRhs⟩, st1⟩
    rw [h1] at hsyn1 ev ⊢; dsimp only at hsyn1 ev ⊢
    cases hm : matchPatSVal p svRhs with
    | matched sbinds =>
      rw [hm] at ev; dsimp only at ev ⊢
      rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn (sbinds ++ senv) body st1 with ⟨⟨bBody, svBody⟩, st2⟩
      dsimp only at ev ⊢
      obtain ⟨locM, hOptM, evRhs, evBody⟩ := ev.split_append
      obtain ⟨vRhs, hOrigM, evOrigRhs, hsvRhs⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv rhs st hc.1.2 hsc.1 hcallsRhs hsenv henv (by rw [h1]; exact evRhs)
      rw [h1] at hsvRhs; dsimp only at hsvRhs
      have hms := matchPatSVal_sound fc wOrig p svRhs vRhs hsvRhs
      rw [hm] at hms; dsimp only at hms
      obtain ⟨origBinds, hmOrig, hbd⟩ := hms
      have henvM := EnvDenotes.lift evRhs.heap_extends evOrigRhs.heap_extends
        (evRhs.preserves_notPEGe hsyn1.2.1) hsenv henv
      have ⟨hnb, hnames⟩ := matchPatSVal_notPEGe_aux p svRhs sbinds hsyn1.2.2 hm
      have hscB : scopedExpr ((sbinds ++ senv).map Prod.fst) body = true := by
        rw [List.map_append, hnames]; exact hsc.2
      obtain ⟨vBody, hOrig2, evOrigBody, hsvBody⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn (sbinds ++ senv) body st1 hc.2 hscB hcallsBody
          (hnb.append (hsenv.mono hsyn1.1)) (hbd.extend_env henvM) evBody
      rw [h2] at hsvBody; dsimp only at hsvBody
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      exact ⟨vBody, hOrig2, .letValue evOrigRhs hmOrig evOrigBody, hsvBody⟩
    | noMatch | unknown =>
      rw [hm] at ev; dsimp only at ev ⊢
      have hfp := freshPat_props p st1 hc.1.1
      rcases hf : freshPat p st1 with ⟨⟨p', pBinds⟩, st2⟩
      rw [hf] at hfp; dsimp only at hfp ev ⊢
      rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn (pBinds ++ senv) body st2 with ⟨⟨bBody, svBody⟩, st3⟩
      dsimp only at ev ⊢
      obtain ⟨locM1, hOptM1, evPre, evBody⟩ := ev.split_append
      obtain ⟨locM, hOptM, evRhs, evPat⟩ := evPre.split_append
      cases evPat with
      | cons evReify hmOpt evNil =>
        rename_i _ vOpt optBinds
        cases evNil
        obtain ⟨vRhs, hOrigM, evOrigRhs, hsvRhs⟩ :=
          peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv rhs st hc.1.2 hsc.1 hcallsRhs hsenv henv (by rw [h1]; exact evRhs)
        rw [h1] at hsvRhs; dsimp only at hsvRhs
        have hveq := evalExprN_reifySVal_backward hsvRhs evReify
        have hfm := freshPat_matchPattern_sound haux p st1 vOpt vRhs (some optBinds) hc.1.1 hveq hmOpt
        rw [hf] at hfm; dsimp only at hfm
        obtain ⟨origBinds, hmOrig, hrange, hbd_fn⟩ := hfm
        have hbd := hbd_fn (optBinds ++ locM) (fun _ _ _ _ hf' => find?_append_of_some hf')
        have hpres : ∀ y, NotPEGe st.nextId y →
            (optBinds ++ locM).find? (·.1 == y) = locOpt.find? (·.1 == y) := fun y hy => by
          rw [find?_append_skip_of_binds_inRange hrange (hy.mono hsyn1.1)]
          exact evRhs.preserves_notPEGe hsyn1.2.1 y hy
        have henvM := EnvDenotes.lift (evRhs.heap_extends.trans evReify.heap_extends)
          evOrigRhs.heap_extends hpres hsenv henv
        have hscB : scopedExpr ((pBinds ++ senv).map Prod.fst) body = true := by
          rw [List.map_append, hfp.2.2.2]; exact hsc.2
        rw [hf] at evBody; dsimp only at evBody
        obtain ⟨vBody, hOrig2, evOrigBody, hsvBody⟩ :=
          peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn (pBinds ++ senv) body st2 hc.2 hscB hcallsBody
            (hfp.2.2.1.append (hsenv.mono (Nat.le_trans hsyn1.1 hfp.1)))
            (hbd.extend_env henvM) evBody
        rw [h2] at hsvBody; dsimp only at hsvBody
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
        exact ⟨vBody, hOrig2, .letValue evOrigRhs hmOrig evOrigBody, hsvBody⟩
  | fuel, cur, dyn, senv, .matchValue scrut arms, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    simp only [isCleanExpr, scopedExpr, Bool.and_eq_true] at hc hsc
    have hcallsS : ∀ nm, callsAny [nm] scrut = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hcallsA : ∀ nm, callsAnyArms [nm] arms = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAny, h])
    have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
    have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
    rw [peExpr.eq_def] at ev ⊢; dsimp only at ev ⊢
    have hsyn1 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv scrut st hc.1 hsc.1 hsenv
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv scrut st with ⟨⟨bScrut, svScrut⟩, st1⟩
    rw [h1] at hsyn1 ev ⊢; dsimp only at hsyn1 ev ⊢
    cases hsel : selectArmSVal svScrut arms with
    | some pair =>
      rcases pair with ⟨sbinds, armBody⟩
      rw [hsel] at ev; dsimp only at ev ⊢
      have _ : sizeOf armBody < sizeOf arms := PartialEval.selectArmSVal_sizeOf hsel
      rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn (sbinds ++ senv) armBody st1 with ⟨⟨bArm, svArm⟩, st2⟩
      dsimp only at ev ⊢
      obtain ⟨locM, hOptM, evScrut, evArm⟩ := ev.split_append
      obtain ⟨vScrut, hOrigM, evOrigScrut, hsvScrut⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv scrut st hc.1 hsc.1 hcallsS hsenv henv (by rw [h1]; exact evScrut)
      rw [h1] at hsvScrut; dsimp only at hsvScrut
      obtain ⟨origBinds, hselOrig, hbd⟩ := selectArmSVal_sound fc wOrig hsvScrut hsel
      have ⟨hcArm, hnb, hscArm⟩ := selectArmSVal_clean_and_scoped hsyn1.2.2 hc.2 hsc.2 hsel
      have hscArm' : scopedExpr ((sbinds ++ senv).map Prod.fst) armBody = true := by
        rw [List.map_append]; exact hscArm
      obtain ⟨pArm, hmemArm⟩ := PartialEval.selectArmSVal_mem hsel
      have hcallsArm : ∀ nm, callsAny [nm] armBody = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
        fun nm h => hcallsA nm (callsAnyArms_of_mem hmemArm h)
      have henvM := EnvDenotes.lift evScrut.heap_extends evOrigScrut.heap_extends
        (evScrut.preserves_notPEGe hsyn1.2.1) hsenv henv
      obtain ⟨vArm, hOrig2, evOrigArm, hsvArm⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn (sbinds ++ senv) armBody st1 hcArm hscArm' hcallsArm
          (hnb.append (hsenv.mono hsyn1.1)) (hbd.extend_env henvM) evArm
      rw [h2] at hsvArm; dsimp only at hsvArm
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; rw [map_qualifyArms]
      exact ⟨vArm, hOrig2, .matchValue evOrigScrut hselOrig evOrigArm, hsvArm⟩
    | none =>
      rw [hsel] at ev; dsimp only at ev ⊢
      obtain ⟨locM, hM, rOpt, evScrut, evMatch, hfind⟩ := evalLetsN_emitResidual_inv ev
      obtain ⟨vScrut, hOrigM, evOrigScrut, hsvScrut⟩ :=
        peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv scrut st hc.1 hsc.1 hcallsS hsenv henv (by rw [h1]; exact evScrut)
      rw [h1] at hsvScrut; dsimp only at hsvScrut
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evMatch ⊢
      rw [map_qualifyArms] at evMatch ⊢
      cases evMatch with
      | matchValue evReify hselOpt evArmOpt =>
        have hveqScrut := evalExprN_reifySVal_backward hsvScrut evReify
        have henvM := EnvDenotes.lift (evScrut.heap_extends.trans evReify.heap_extends)
          evOrigScrut.heap_extends (evScrut.preserves_notPEGe hsyn1.2.1) hsenv henv
        obtain ⟨origBinds, armBodyOrig, rOrig, hOrig2, hselOrig, evOrigArm, hrEq⟩ :=
          peArms_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur _ senv arms st1 hc.2 hsc.2 hcallsA (hsenv.mono hsyn1.1) henvM
            hveqScrut hselOpt evArmOpt
        exact ⟨rOrig, hOrig2, .matchValue evOrigScrut hselOrig evOrigArm, ⟨_, hfind, hrEq⟩⟩
  | fuel, cur, dyn, senv, .call nm targs xs, st, locOpt, locOpt', locOrig, hOpt1, hOpt2, hOrig1, hc, hsc, hcalls, hsenv, henv, ev => by
    have hcallsXs : ∀ m, callsAnyList [m] xs = true → ∃ f ∈ fns, callsAny [m] f.body = true :=
      fun m h => hcalls m (by simp [callsAny, h])
    rw [peExpr] at ev ⊢
    rcases h1 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st with ⟨⟨bArgs, svArgs⟩, st1⟩
    rw [h1] at ev ⊢; dsimp only at ev ⊢
    have hargs : ∀ {locM hOptM},
        EvalLetsN wOpt d locOpt bArgs hOpt1 locM hOptM →
        ∃ vsOrig hOrigM,
          EvalArgsN wOrig (baseD + fuel) [] locOrig (xs.map (qualifyExprF F)) hOrig1 vsOrig hOrigM ∧
          SValListDenotes hOptM hOrigM locM svArgs vsOrig := by
      intro locM hOptM evBs
      obtain ⟨vsOrig, hOrigM, evOrigArgs, hvs⟩ :=
        peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
          fuel cur dyn senv xs st hc hsc hcallsXs hsenv henv (by rw [h1]; exact evBs)
      rw [h1] at hvs; dsimp only at hvs
      exact ⟨vsOrig, hOrigM, evOrigArgs, hvs⟩
    have hfallback :
        EvalLetsN wOpt d locOpt (emitResidual bArgs (.call nm targs (reifySValList svArgs)) st1).1.1 hOpt1 locOpt' hOpt2 →
        ∃ vOrig hOrig2,
          EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F (.call nm targs xs)) hOrig1 vOrig hOrig2 ∧
          SValDenotes hOpt2 hOrig2 locOpt' (emitResidual bArgs (.call nm targs (reifySValList svArgs)) st1).1.2 vOrig := by
      intro evF
      obtain ⟨locM, hM, rOpt, evBs, evRhs, hfind⟩ := evalLetsN_emitResidual_inv evF
      obtain ⟨vsOrig, hOrigM, evOrigArgs, hvs⟩ := hargs evBs
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRhs ⊢
      rw [map_qualifyExpr_map_cast] at evRhs ⊢
      cases evRhs with
      | call hlt hargsOpt hfnOpt =>
        have hveqArgs := evalArgsN_reifySValList_backward hvs hargsOpt
        obtain ⟨dSub, rOrig, hOrig2, hltSub, evFnOrig, hrEq⟩ := hcall hlt hveqArgs hfnOpt
        exact ⟨rOrig, hOrig2, .call (Nat.lt_of_lt_of_le hltSub (Nat.le_add_right _ _)) evOrigArgs evFnOrig,
          ⟨_, hfind, hrEq⟩⟩
    cases targs with
    | none => exact hfallback ev
    | some ts =>
      cases ts with
      | cons t ts => exact hfallback ev
      | nil =>
        dsimp only at ev ⊢
        cases hfold : tryFoldHelperCall nm svArgs with
        | some svRes =>
          rw [hfold] at ev; dsimp only at ev ⊢
          obtain ⟨vsOrig, hOrig2, evOrigArgs, hvs⟩ := hargs ev
          have hcalled : ∃ f ∈ fns, callsAny [nm] f.body = true := hcalls nm (by simp [callsAny])
          obtain ⟨vRes, evFnOrig, hsvRes⟩ := tryFoldHelperCall_sound_N harith hcalled hvs hfold
          simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, Aiur.Generic.Expr.map]
          rw [map_qualifyExpr_map_cast]
          exact ⟨vRes, hOrig2,
            .call (Nat.lt_of_lt_of_le harithLt (Nat.le_add_right _ _)) evOrigArgs
              (by simpa [instanceName_nil] using evFnOrig),
            hsvRes⟩
        | none =>
          rw [hfold] at ev; dsimp only at ev ⊢
          cases fuel with
          | zero => exact hfallback ev
          | succ fuel' =>
            dsimp only at ev ⊢
            cases hcal : lookupEligibleCallee cfg (fns.map fun f => (f.name, f)) dyn nm svArgs st1.specSteps with
            | none => rw [hcal] at ev; dsimp only at ev ⊢; exact hfallback ev
            | some callee =>
              rw [hcal] at ev; dsimp only at ev ⊢
              have hspec := PartialEval.lookupEligibleCallee_spec hcal
              have hcalleeMem : callee ∈ fns := (mem_fns_of_mem_fnMap hspec.1).1
              have hcalleeArity : callee.params.length = svArgs.length := hspec.2.2
              have hcalleeNm : callee.name = nm := (mem_fns_of_mem_fnMap hspec.1).2
              have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
                fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
              have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
                fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
              have hsyn1 := peExprList_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
                (fuel' + 1) cur dyn senv xs st hc hsc hsenv
              rw [h1] at hsyn1; dsimp only at hsyn1
              let st2 : PEState := { st1 with specSteps := st1.specSteps - 1 }
              let calleeSEnv : SEnv := (callee.params.map Prod.fst).zip svArgs
              rcases h2 : peExpr cfg (fns.map fun f => (f.name, f)) fuel' (some nm) dyn calleeSEnv callee.body st2 with
                ⟨⟨bCal, svRes⟩, st3⟩
              dsimp only [st2, calleeSEnv] at h2
              rw [h2] at ev ⊢; dsimp only at ev ⊢
              obtain ⟨locM, hOptM, evArgs, evCal⟩ := ev.split_append
              obtain ⟨vsOrig, hOrigM, evOrigArgs, hvs⟩ := hargs evArgs
              have hscCal : scopedExpr (calleeSEnv.map Prod.fst) callee.body = true := by
                dsimp only [calleeSEnv]; rw [map_fst_zip_eq (by simp [hcalleeArity])]
                exact hfnScoped callee hcalleeMem
              have hcalSEnv : SEnvNotPEGe st2.nextId calleeSEnv := by
                intro q hq
                exact svalListNotPEGe_iff_forall.mp hsyn1.2.2 q.2 (List.of_mem_zip hq).2
              have hcallsCal : ∀ m, callsAny [m] callee.body = true → ∃ f ∈ fns, callsAny [m] f.body = true :=
                fun m h => ⟨callee, hcalleeMem, h⟩
              obtain ⟨vRes, hOrig2, evCalBody, hsvRes⟩ :=
                peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
                  fuel' (some nm) dyn calleeSEnv callee.body st2
                  (hfnClean callee hcalleeMem) hscCal hcallsCal hcalSEnv
                  (envDenotes_zip hvs) (by dsimp only [st2, calleeSEnv]; rw [h2]; exact evCal)
              dsimp only [st2, calleeSEnv] at hsvRes; rw [h2] at hsvRes; dsimp only at hsvRes
              have hlenOrig : vsOrig.length = (callee.params.map Prod.fst).length := by
                rw [List.length_map, ← svalListDenotes_length_eq hvs, hcalleeArity]
              have hprep := hOrigProv callee hcalleeMem vsOrig hlenOrig
              have hqnm : qualifyName nm = qualified callee.name := by
                rw [← hcalleeNm]; exact qualifyName_of_noDoubleColon (hNoColon callee hcalleeMem)
              have evFnOrig : EvalFnN wOrig (baseD + fuel') (qualifyName nm) vsOrig hOrigM vRes hOrig2 := by
                rw [hqnm]; exact EvalFnN.intro hprep evCalBody
              simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, Aiur.Generic.Expr.map]
              rw [map_qualifyExpr_map_cast]
              exact ⟨vRes, hOrig2,
                .call (Nat.lt_succ_self (baseD + fuel')) evOrigArgs
                  (by simpa [instanceName_nil] using evFnOrig),
                hsvRes⟩
termination_by fuel _ _ _ e _ _ _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf e)

theorem peExprList_backward_N (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {d baseD arithD : Nat}
    (harithLt : arithD < baseD)
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (harith : Arith56WorldSpecN fns wOrig arithD)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < baseD ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ (fuel : Nat) (curFn : Option String) (dynFns : List String)
      (senv : SEnv) (xs : List Expr) (st : PEState)
      {locOpt locOpt' locOrig : Environment F Nat} {hOpt1 hOpt2 hOrig1 : Heap F},
      isCleanList xs = true →
      scopedList (senv.map Prod.fst) xs = true →
      (∀ nm, callsAnyList [nm] xs = true → ∃ f ∈ fns, callsAny [nm] f.body = true) →
      SEnvNotPEGe st.nextId senv →
      EnvDenotes hOpt1 hOrig1 locOpt senv locOrig →
      EvalLetsN wOpt d locOpt
        (peExprList cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv xs st).1.1
        hOpt1 locOpt' hOpt2 →
      ∃ vsOrig hOrig2,
        EvalArgsN wOrig (baseD + fuel) [] locOrig (xs.map (qualifyExprF F)) hOrig1 vsOrig hOrig2 ∧
        SValListDenotes hOpt2 hOrig2 locOpt'
          (peExprList cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv xs st).1.2 vsOrig
  | _, _, _, _, [], st, _, _, _, _, _, _, _, _, _, _, _, ev => by
    rw [peExprList] at ev ⊢; cases ev; exact ⟨[], _, .nil, trivial⟩
  | fuel, cur, dyn, senv, x :: xs, st, _, _, _, _, _, _, hc, hsc, hcalls, hsenv, henv, ev => by
    simp only [isCleanList, scopedList, Bool.and_eq_true] at hc hsc
    have hcallsX : ∀ nm, callsAny [nm] x = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAnyList, h])
    have hcallsXs : ∀ nm, callsAnyList [nm] xs = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAnyList, h])
    have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
    have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
    rw [peExprList] at ev ⊢
    have hsyn1 := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv x st hc.1 hsc.1 hsenv
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv x st with ⟨⟨b1, sv1⟩, st1⟩
    rw [h1] at hsyn1 ev ⊢; dsimp only at hsyn1 ev ⊢
    have hsyn2 := peExprList_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn senv xs st1 hc.2 hsc.2 (hsenv.mono hsyn1.1)
    rcases h2 : peExprList cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv xs st1 with ⟨⟨b2, svs⟩, st2⟩
    rw [h2] at hsyn2 ev ⊢; dsimp only at hsyn2 ev ⊢
    obtain ⟨locM, hOptM, evB1, evB2⟩ := ev.split_append
    obtain ⟨vOrig, hOrigM, evX, hsv1⟩ :=
      peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv x st hc.1 hsc.1 hcallsX hsenv henv (by rw [h1]; exact evB1)
    rw [h1] at hsv1; dsimp only at hsv1
    have henvM := EnvDenotes.lift evB1.heap_extends evX.heap_extends
      (evB1.preserves_notPEGe hsyn1.2.1) hsenv henv
    obtain ⟨vsOrig, hOrig2, evXs, hvs⟩ :=
      peExprList_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
        fuel cur dyn senv xs st1 hc.2 hsc.2 hcallsXs (hsenv.mono hsyn1.1) henvM (by rw [h2]; exact evB2)
    rw [h2] at hvs; dsimp only at hvs
    have hsv1' := SValDenotes.lift evB2.heap_extends evXs.heap_extends
      (evB2.preserves_notPEGe hsyn2.2.1) hsyn1.2.2 hsv1
    exact ⟨vOrig :: vsOrig, hOrig2, .cons evX evXs, ⟨hsv1', hvs⟩⟩
termination_by fuel _ _ _ xs _ _ _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf xs)

theorem peArms_backward_N (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {d baseD arithD : Nat}
    (harithLt : arithD < baseD)
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (harith : Arith56WorldSpecN fns wOrig arithD)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < baseD ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig) :
    ∀ (fuel : Nat) (curFn : Option String) (dynFns : List String)
      (senv : SEnv) (arms : List (Pat × Expr)) (st : PEState)
      {locOpt locOrig : Environment F Nat} {hOpt1 hOpt2 hOrig1 : Heap F}
      {vOpt vOrig rOpt : SourceValue F} {optBinds : Environment F Nat}
      {armBodyOpt : Aiur.Generic.Expr F},
      isCleanArms arms = true →
      scopedArms (senv.map Prod.fst) arms = true →
      (∀ nm, callsAnyArms [nm] arms = true → ∃ f ∈ fns, callsAny [nm] f.body = true) →
      SEnvNotPEGe st.nextId senv →
      EnvDenotes hOpt1 hOrig1 locOpt senv locOrig →
      ValEq hOpt1 hOrig1 hOpt1.length vOpt vOrig →
      SourceSemantics.selectArm wOpt [] hOpt1 vOpt
        ((peArms cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv arms st).1.map
          fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) = .ok (some (optBinds, armBodyOpt)) →
      EvalExprN wOpt d [] (optBinds ++ locOpt) armBodyOpt hOpt1 rOpt hOpt2 →
      ∃ origBinds armBodyOrig rOrig hOrig2,
        SourceSemantics.selectArm wOrig [] hOrig1 vOrig
          (arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) =
          .ok (some (origBinds, armBodyOrig)) ∧
        EvalExprN wOrig (baseD + fuel) [] (origBinds ++ locOrig) armBodyOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig
  | _, _, _, _, [], st, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsel, _ => by
    rw [peArms] at hsel; simp [SourceSemantics.selectArm] at hsel
  | fuel, cur, dyn, senv, (p, b) :: rest, st, locOpt, locOrig, hOpt1, hOpt2, hOrig1, vOpt, vOrig, rOpt, optBinds, armBodyOpt,
      hc, hsc, hcalls, hsenv, henv, hv, hsel, evArm => by
    simp only [isCleanArms, scopedArms, Bool.and_eq_true] at hc hsc
    have hcallsB : ∀ nm, callsAny [nm] b = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAnyArms, h])
    have hcallsRest : ∀ nm, callsAnyArms [nm] rest = true → ∃ f ∈ fns, callsAny [nm] f.body = true :=
      fun nm h => hcalls nm (by simp [callsAnyArms, h])
    have hfnCleanMap : ∀ q ∈ fns.map fun f => (f.name, f), isCleanExpr q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnClean q.2 hmem
    have hfnScopedMap : ∀ q ∈ fns.map fun f => (f.name, f), scopedExpr (q.2.params.map Prod.fst) q.2.body = true :=
      fun q hq => let ⟨hmem, _⟩ := mem_fns_of_mem_fnMap hq; hfnScoped q.2 hmem
    rw [peArms] at hsel
    have hfp := freshPat_props p st hc.1.1
    rcases hf : freshPat p st with ⟨⟨p', pBinds⟩, st1⟩
    rw [hf] at hfp hsel; dsimp only at hfp hsel
    have hscB : scopedExpr ((pBinds ++ senv).map Prod.fst) b = true := by
      rw [List.map_append, hfp.2.2.2]; exact hsc.1
    have hsynB := peExpr_syntax_props cfg (fns.map fun f => (f.name, f)) hfnCleanMap hfnScopedMap
      fuel cur dyn (pBinds ++ senv) b st1 hc.1.2 hscB (hfp.2.2.1.append (hsenv.mono hfp.1))
    rcases h1 : peExpr cfg (fns.map fun f => (f.name, f)) fuel cur dyn (pBinds ++ senv) b st1 with ⟨⟨bArm, svArm⟩, st2⟩
    rw [h1] at hsynB hsel; dsimp only at hsynB hsel
    rcases h2 : peArms cfg (fns.map fun f => (f.name, f)) fuel cur dyn senv rest st2 with ⟨rest', st3⟩
    rw [h2] at hsel; dsimp only at hsel
    simp only [List.map_cons, SourceSemantics.selectArm] at hsel ⊢
    cases hm : wOpt.matchPattern [] hOpt1 (qualifyPatF F p') vOpt with
    | error e => simp [hm, bind, Except.bind] at hsel
    | ok optM =>
      simp only [hm, bind, Except.bind] at hsel
      cases optM with
      | some ob1 =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        have hfm := freshPat_matchPattern_sound haux p st vOpt vOrig (some ob1) hc.1.1 hv (by rw [hf]; exact hm)
        rw [hf] at hfm; dsimp only at hfm
        obtain ⟨origBinds, hmOrig, hrange, hbd_fn⟩ := hfm
        have hbd := hbd_fn (ob1 ++ locOpt) (fun _ _ _ _ hf' => find?_append_of_some hf')
        have henvExt := EnvDenotes.lift (Heap.Extends.refl _) (Heap.Extends.refl _)
          (fun y hy => find?_append_skip_of_binds_inRange hrange hy) hsenv henv
        obtain ⟨loc2, hOptM, evLets, evReify⟩ := evalExprN_wrapLetsTail_inv evArm
        obtain ⟨rOrig, hOrig2, evOrigB, hsvArm⟩ :=
          peExpr_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn (pBinds ++ senv) b st1 hc.1.2 hscB hcallsB
            (hfp.2.2.1.append (hsenv.mono hfp.1)) (hbd.extend_env henvExt) (by rw [h1]; exact evLets)
        rw [h1] at hsvArm; dsimp only at hsvArm
        have hrEq := evalExprN_reifySVal_backward hsvArm evReify
        exact ⟨origBinds, qualifyExprF F b, rOrig, hOrig2,
          by simp [hmOrig, bind, Except.bind], evOrigB, hrEq⟩
      | none =>
        have hmOrig := freshPat_matchPattern_sound haux p st vOpt vOrig none hc.1.1 hv (by rw [hf]; exact hm)
        obtain ⟨origBinds, armBodyOrig, rOrig, hOrig2, hselRest, evOrigArm, hrEq⟩ :=
          peArms_backward_N fc cfg fns harithLt haux hfnClean hfnScoped hNoColon hOrigProv harith hcall
            fuel cur dyn senv rest st2 hc.2 hsc.2 hcallsRest
            (hsenv.mono (Nat.le_trans hfp.1 hsynB.1)) henv hv (by rw [h2]; exact hsel) evArm
        exact ⟨origBinds, armBodyOrig, rOrig, hOrig2,
          by simp [hmOrig, hselRest, bind, Except.bind], evOrigArm, hrEq⟩
termination_by fuel _ _ _ arms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (fuel, sizeOf arms)

end

/-- **Explicit Depth-Tracked Typed Expression Backward Simulation (`partialEvalExpr_backward_typed_N`)**:
for any real typed world `wOrig` satisfying `WorldProvidesFnsTyped`, `WorldTypedCoreOk`,
`ProgCoreWellTyped`, and `LibCoreSpec`, partially evaluating an expression `e` at depth `d`
and fuel `fuel` simulates back to an explicit `EvalExprN wOrig (baseD + fuel)` derivation. -/
theorem partialEvalExpr_backward_typed_N
    (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {d baseD arithD : Nat}
    (harithLt : arithD < baseD)
    (hNodup : (fns.map (·.name)).Nodup)
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    (harith : Arith56WorldSpecN fns wOrig arithD)
    (hcall : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList hOpt1 hOrig1 hOpt1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt hOpt1 rOpt hOpt2 →
      ∃ dSub rOrig hOrig2,
        dSub < baseD ∧
        EvalFnN wOrig dSub nm vsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig)
    (fuel : Nat) (curFn : Option String) (dynFns : List String)
    (senv : SEnv) (e : Expr) (st : PEState)
    {Γ : CoreTyEnv} {t : Aiur.Ty}
    {locOpt locOpt' locOrig : Environment F Nat} {hOpt1 hOpt2 hOrig1 : Heap F}
    (hc : isCleanExpr e = true)
    (hsc : scopedExpr (senv.map Prod.fst) e = true)
    (hcalls : ∀ nm, callsAny [nm] e = true → ∃ f ∈ fns, callsAny [nm] f.body = true)
    (hsenv : SEnvNotPEGe st.nextId senv)
    (henv : EnvDenotes hOpt1 hOrig1 locOpt senv locOrig)
    (hty : CoreHasTy sigs enums Γ e t)
    (henvTy : EnvCoreOk enums Γ locOrig)
    (hwf : HeapWellFormed enums hOrig1)
    (ev : EvalLetsN wOpt d locOpt
      (peExpr cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv e st).1.1
      hOpt1 locOpt' hOpt2) :
    ∃ vOrig hOrig2,
      EvalExprN wOrig (baseD + fuel) [] locOrig (qualifyExprF F e) hOrig1 vOrig hOrig2 ∧
      ValCoreOk enums vOrig t ∧
      HeapWellFormed enums hOrig2 ∧
      SValDenotes hOpt2 hOrig2 locOpt'
        (peExpr cfg (fns.map fun f => (f.name, f)) fuel curFn dynFns senv e st).1.2 vOrig := by
  have hsub : WorldSub wOrig (overlayWorld wOrig fns) := worldSub_overlayWorld hOrigHas
  have hauxOv : SameAuxWorld wOpt (overlayWorld wOrig fns) :=
    haux.trans (sameAuxWorld_overlayWorld wOrig fns).symm
  have hprovOv : WorldProvidesFns (overlayWorld wOrig fns) fns :=
    overlayWorld_providesFns wOrig hNodup
  have harithOv : Arith56WorldSpecN fns (overlayWorld wOrig fns) arithD :=
    harith.lift_worldSub hsub
  have hcallOv : ∀ {d' : Nat} {nm : String} {vsOpt vsOrig : List (SourceValue F)}
      {ha1 ha2 hb1 : Heap F} {rOpt : SourceValue F},
      d' < d →
      ValEqList ha1 hb1 ha1.length vsOpt vsOrig →
      EvalFnN wOpt d' nm vsOpt ha1 rOpt ha2 →
      ∃ dSub rOrig hb2,
        dSub < baseD ∧
        EvalFnN (overlayWorld wOrig fns) dSub nm vsOrig hb1 rOrig hb2 ∧
        ValEq ha2 hb2 ha2.length rOpt rOrig := by
    intro d' nm vsOpt vsOrig ha1 ha2 hb1 rOpt hlt hvs hev
    obtain ⟨dSub, rOrig, hb2, hltSub, evOrig, hrEq⟩ := hcall hlt hvs hev
    exact ⟨dSub, rOrig, hb2, hltSub, evalFnN_of_worldSub hsub evOrig, hrEq⟩
  obtain ⟨vOrig, hOrig2, evOv, hsv⟩ :=
    peExpr_backward_N fc cfg fns harithLt hauxOv hfnClean hfnScoped hNoColon hprovOv harithOv hcallOv
      fuel curFn dynFns senv e st hc hsc hcalls hsenv henv ev
  obtain ⟨evTyped, hvTy, hwf2⟩ :=
    evalExprN_overlay_to_typed hNodup hOrigProv hTyped hLib hWT hty henvTy hwf evOv
  exact ⟨vOrig, hOrig2, evTyped, hvTy, hwf2, hsv⟩

end DepthTrackedExprSim

/-! ## Section 5: Function-Level & Pruned Typed Backward Simulation Theorems -/

section TopLevelTyped

variable {F : Type} [Field F] [DecidableEq F]

/-- Depth-tracked backward simulation into `overlayWorld wOrig fns` using the non-vacuous
`PrepareSameOnNonProgTyped` and `PrepareClosedOnProgTyped` predicates. -/
theorem partialEvalFns_overlay_backward_N (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {arithD : Nat}
    (hNodup : (fns.map (·.name)).Nodup)
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hNoDollarOpt : WorldNoDollarCalls wOpt)
    (hOptHas : WorldHasFns wOpt (partialEvalFns cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hNonProg : PrepareSameOnNonProgTyped wOpt wOrig)
    (hClosed : PrepareClosedOnProgTyped wOpt wOrig (partialEvalFns cfg fns))
    (harith : Arith56WorldSpecN fns wOrig arithD) :
    ∀ (d : Nat) {nm : String} {argsOpt argsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      NonBogusSymbol nm →
      ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig →
      EvalFnN wOpt d nm argsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFnN (overlayWorld wOrig fns) (peOutDepth cfg.maxSpecDepth arithD d)
          nm argsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
  have hsub : WorldSub wOrig (overlayWorld wOrig fns) := worldSub_overlayWorld hOrigHas
  have hauxOv : SameAuxWorld (stripBogus wOpt) (overlayWorld wOrig fns) :=
    (sameAuxWorld_stripBogus wOpt).trans (haux.trans (sameAuxWorld_overlayWorld wOrig fns).symm)
  have hOptHasS : WorldHasFns (stripBogus wOpt) (partialEvalFns cfg fns) := by
    intro f hf args types locs body hp
    exact hOptHas f hf args types locs body (stripBogus_prepare_nonBogus hp).2
  have hprovOv : WorldProvidesFns (overlayWorld wOrig fns) fns :=
    overlayWorld_providesFns wOrig hNodup
  have harithOv : Arith56WorldSpecN fns (overlayWorld wOrig fns) arithD :=
    harith.lift_worldSub hsub
  have hCore : ∀ (d : Nat) {nm : String} {argsOpt argsOrig : List (SourceValue F)}
      {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F},
      ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig →
      EvalFnN (stripBogus wOpt) d nm argsOpt hOpt1 rOpt hOpt2 →
      ∃ rOrig hOrig2,
        EvalFnN (overlayWorld wOrig fns) (peOutDepth cfg.maxSpecDepth arithD d)
          nm argsOrig hOrig1 rOrig hOrig2 ∧
        ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro nm argsOpt argsOrig hOpt1 hOpt2 hOrig1 rOpt hargs ev
      set baseD := peBaseDepth cfg.maxSpecDepth arithD d
      have harithLt : arithD < baseD := arithD_lt_peBaseDepth cfg.maxSpecDepth arithD d
      have hcallBase : ∀ {d' : Nat} {m : String} {vsOpt vsOrig : List (SourceValue F)}
          {ha1 ha2 hb1 : Heap F} {ro : SourceValue F},
          d' < d →
          ValEqList ha1 hb1 ha1.length vsOpt vsOrig →
          EvalFnN (stripBogus wOpt) d' m vsOpt ha1 ro ha2 →
          ∃ dSub rOrig hb2,
            dSub < baseD ∧
            EvalFnN (overlayWorld wOrig fns) dSub m vsOrig hb1 rOrig hb2 ∧
            ValEq ha2 hb2 ha2.length ro rOrig := by
        intro d' m vsOpt vsOrig ha1 ha2 hb1 ro hlt hvs hev
        obtain ⟨rOrig, hb2, evOrig, hrEq⟩ := ih d' hlt hvs hev
        exact ⟨peOutDepth cfg.maxSpecDepth arithD d', rOrig, hb2,
          peOutDepth_lt_peBaseDepth hlt, evOrig, hrEq⟩
      have hcallOut : ∀ {d' : Nat} {m : String} {vsOpt vsOrig : List (SourceValue F)}
          {ha1 ha2 hb1 : Heap F} {ro : SourceValue F},
          d' < d →
          ValEqList ha1 hb1 ha1.length vsOpt vsOrig →
          EvalFnN (stripBogus wOpt) d' m vsOpt ha1 ro ha2 →
          ∃ dSub rOrig hb2,
            dSub < peOutDepth cfg.maxSpecDepth arithD d ∧
            EvalFnN (overlayWorld wOrig fns) dSub m vsOrig hb1 rOrig hb2 ∧
            ValEq ha2 hb2 ha2.length ro rOrig := by
        intro d' m vsOpt vsOrig ha1 ha2 hb1 ro hlt hvs hev
        obtain ⟨dSub, rOrig, hb2, hltB, evOrig, hrEq⟩ := hcallBase hlt hvs hev
        exact ⟨dSub, rOrig, hb2, Nat.lt_of_lt_of_le hltB (Nat.le_add_right _ _), evOrig, hrEq⟩
      by_cases hmem : ∃ f ∈ fns, qualified f.name = nm
      · obtain ⟨f, hf, rfl⟩ := hmem
        let fnMap := fns.map fun g => (g.name, g)
        have hfOptMem : peFn cfg fnMap f ∈ partialEvalFns cfg fns :=
          List.mem_map.mpr ⟨f, hf, rfl⟩
        have hfnHas : WorldHasFn (stripBogus wOpt) (qualified f.name) (f.params.map Prod.fst)
            (qualifyExprF F (peFn cfg fnMap f).body) := by
          have := hOptHasS (peFn cfg fnMap f) hfOptMem
          rwa [peFn_name, peFn_params] at this
        have hplainFns : ∀ g ∈ fns, isPlainExpr g.body = true :=
          fun g hg => isCleanExpr_imp_isPlainExpr g.body (hfnClean g hg)
        have hplainOpt : isPlainExpr (qualifyExprF F (peFn cfg fnMap f).body) = true := by
          rw [isPlainExpr_qualifyExprF]
          exact PartialEval.isPlainExpr_partialEvalFns cfg hplainFns (peFn cfg fnMap f) hfOptMem
        obtain ⟨hlenOpt, evBody⟩ := Backward.evalFnN_plain_inv hfnHas hplainOpt ev
        have hlenOrig : argsOrig.length = (f.params.map Prod.fst).length := by
          rw [← hargs.length_eq, hlenOpt]
        have hprepOrig := hprovOv f hf argsOrig hlenOrig
        unfold peFn at evBody
        by_cases hskip : (!f.typeParams.isEmpty || cfg.noSpecFns.contains f.name ||
            (f.params.map Prod.fst).any hasPEPrefix) = true
        · simp only [hskip, ↓reduceIte] at evBody
          have henvEq := EnvValEq.zip (ks := f.params.map Prod.fst) hargs
          obtain ⟨rOrig, hOrig2, evOrigBody, hrEq⟩ :=
            evalExprN_valEq_transfer_N hauxOv hcallOut henvEq evBody
          exact ⟨rOrig, hOrig2, EvalFnN.intro hprepOrig evOrigBody, hrEq⟩
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at evBody
          have hnoPref : ∀ p ∈ f.params.map Prod.fst, hasPEPrefix p = false := by
            intro p hp
            cases hpf : hasPEPrefix p with
            | false => rfl
            | true =>
              have hany : (f.params.map Prod.fst).any hasPEPrefix = true :=
                List.any_eq_true.mpr ⟨p, hp, hpf⟩
              simp [hany] at hskip
          let initSEnv : SEnv := f.params.map fun (p, _) => (p, SVal.var p)
          have hinitSEnv_eq : initSEnv = (f.params.map Prod.fst).map fun p => (p, SVal.var p) := by
            simp [initSEnv, List.map_map, Function.comp_def]
          have hinitMapFst : initSEnv.map Prod.fst = f.params.map Prod.fst := by
            rw [hinitSEnv_eq, List.map_map]; simp [Function.comp_def]
          have hinitNotPE : SEnvNotPEGe 0 initSEnv := by
            intro q hq; rw [hinitSEnv_eq] at hq
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
            exact notPEGe_of_not_hasPEPrefix (hnoPref p hp)
          have hinitDen : EnvDenotes hOpt1 hOrig1 ((f.params.map Prod.fst).zip argsOpt)
              initSEnv ((f.params.map Prod.fst).zip argsOrig) := by
            rw [hinitSEnv_eq]; exact envDenotes_init hargs hlenOpt.symm
          have hscF : scopedExpr (initSEnv.map Prod.fst) f.body = true := by
            rw [hinitMapFst]; exact hfnScoped f hf
          have hcallsF : ∀ m, callsAny [m] f.body = true → ∃ g ∈ fns, callsAny [m] g.body = true :=
            fun m h => ⟨f, hf, h⟩
          rcases hpe : peExpr cfg fnMap cfg.maxSpecDepth (some f.name) [] initSEnv f.body
              { nextId := 0, specSteps := cfg.maxSpecSteps } with ⟨⟨binds, sv⟩, stEnd⟩
          rw [hpe] at evBody; dsimp only at evBody
          obtain ⟨loc1, hOptM, evLets, evReify⟩ := evalExprN_wrapLetsTail_inv evBody
          obtain ⟨rOrig, hOrig2, evOrigBody, hsv⟩ :=
            peExpr_backward_N fc cfg fns harithLt hauxOv hfnClean hfnScoped hNoColon hprovOv
              harithOv hcallBase cfg.maxSpecDepth (some f.name) [] initSEnv f.body
              { nextId := 0, specSteps := cfg.maxSpecSteps }
              (hfnClean f hf) hscF hcallsF hinitNotPE hinitDen (by rw [hpe]; exact evLets)
          rw [hpe] at hsv; dsimp only at hsv
          have hrEq := evalExprN_reifySVal_backward hsv evReify
          exact ⟨rOrig, hOrig2, EvalFnN.intro hprepOrig evOrigBody, hrEq⟩
      · have hnotFns : ∀ g ∈ fns, qualified g.name ≠ nm := fun g hg heq => hmem ⟨g, hg, heq⟩
        have hnotOpt : ∀ g ∈ partialEvalFns cfg fns, qualified g.name ≠ nm := by
          intro g hg heq
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
          rw [peFn_name] at heq
          exact hnotFns f hf heq
        have hprepOv : ∀ types loc1 body,
            (stripBogus wOpt).prepare nm argsOpt = .ok (types, loc1, body) →
            ∃ loc2 : Environment F Nat,
              (overlayWorld wOrig fns).prepare nm argsOrig = .ok (types, loc2, body) ∧
              EnvValEq hOpt1 hOrig1 hOpt1.length loc1 loc2 := by
          intro types loc1 body hp
          obtain ⟨hnb, hpOrig⟩ := stripBogus_prepare_nonBogus hp
          rw [overlayWorld_prepare_other wOrig hnotFns]
          cases hnp : isProgQName nm with
          | false => exact hNonProg hOpt1 hOrig1 hOpt1.length nm argsOpt argsOrig types loc1 body hnp hnb hargs hpOrig
          | true => exact hClosed hOpt1 hOrig1 hOpt1.length nm argsOpt argsOrig types loc1 body hnp hnotOpt hargs hpOrig
        cases ev with
        | intro prep bodyEv =>
          obtain ⟨loc2, prepOrig, hlocEq⟩ := hprepOv _ _ _ prep
          obtain ⟨rOrig, hOrig2, evOrig, hrEq⟩ :=
            evalExprN_valEq_transfer_N hauxOv hcallOut hlocEq bodyEv
          exact ⟨rOrig, hOrig2, EvalFnN.intro prepOrig evOrig, hrEq⟩
        | returned prep exitEv =>
          obtain ⟨loc2, prepOrig, hlocEq⟩ := hprepOv _ _ _ prep
          obtain ⟨rOrig, hOrig2, evOrig, hrEq⟩ :=
            evalExitN_valEq_transfer_N hauxOv hcallOut hlocEq exitEv
          exact ⟨rOrig, hOrig2, EvalFnN.returned prepOrig evOrig, hrEq⟩
  intro d nm argsOpt argsOrig hOpt1 hOpt2 hOrig1 rOpt hnb hargs ev
  exact hCore d hargs (evalFnN_to_stripBogus hNoDollarOpt hnb ev)

/-- **Explicit Depth-Tracked Typed Backward Simulation for `partialEvalFns`
(`partialEvalFns_backward_typed_N`)**: non-vacuous on every real `Aiur.Generic.Source F`
(supporting both typed `SourceFunction.prepare` and value-dispatched static lookup maps). -/
theorem partialEvalFns_backward_typed_N (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {arithD : Nat}
    (hNodup : (fns.map (·.name)).Nodup)
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hNoDollarOpt : WorldNoDollarCalls wOpt)
    (hOptHas : WorldHasFnsTyped enums wOpt (partialEvalFns cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hNonProg : PrepareSameOnNonProgTyped wOpt wOrig)
    (hClosed : PrepareClosedOnProgTyped wOpt wOrig (partialEvalFns cfg fns))
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    (harith : Arith56WorldSpecN fns wOrig arithD)
    {d : Nat} {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F}
    (hnb : NonBogusSymbol nm)
    (hargs : ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig)
    (hwf : HeapWellFormed enums hOrig1)
    (ev : EvalFnN wOpt d nm argsOpt hOpt1 rOpt hOpt2) :
    ∃ rOrig hOrig2,
      EvalFnN wOrig (peOutDepth cfg.maxSpecDepth arithD d) nm argsOrig hOrig1 rOrig hOrig2 ∧
      ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
  obtain ⟨rOrig, hOrig2, evOv, hrEq⟩ :=
    partialEvalFns_overlay_backward_N fc cfg fns hNodup haux hfnClean hfnScoped hNoColon
      hNoDollarOpt hOptHas.toWorldHasFns hOrigHas hNonProg hClosed harith d hnb hargs ev
  by_cases hmem : ∃ f ∈ fns, qualified f.name = nm
  · obtain ⟨f, hf, rfl⟩ := hmem
    have hfOptMem : peFn cfg (fns.map fun g => (g.name, g)) f ∈ partialEvalFns cfg fns :=
      List.mem_map.mpr ⟨f, hf, rfl⟩
    have hOptF := hOptHas (peFn cfg (fns.map fun g => (g.name, g)) f) hfOptMem
    rw [peFn_name, fnCoreParams_peFn] at hOptF
    have hprepOpt : ∃ types locs body, wOpt.prepare (qualified f.name) argsOpt = .ok (types, locs, body) := by
      cases ev with
      | intro hp _ => exact ⟨_, _, _, hp⟩
      | returned hp _ => exact ⟨_, _, _, hp⟩
    obtain ⟨_, _, _, hprep⟩ := hprepOpt
    obtain ⟨_, htyOpt, hwfOpt, _, _⟩ := hOptF _ _ _ _ hprep
    have htyOrig : argsOrig.map Value.type = (fnCoreParams f).map Prod.snd := by
      rw [← ValEqList.map_type_eq hargs, htyOpt]
    have hwfOrig : ∀ a ∈ argsOrig, Generic.wellFormed enums a = true := by
      have hallOpt : (argsOpt.map (Generic.wellFormed enums)).all id = true := by
        rw [List.all_eq_true]; intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; exact hwfOpt a ha
      have hallOrig : (argsOrig.map (Generic.wellFormed enums)).all id = true := by
        rw [← ValEqList.all_wellFormed_eq enums hargs]; exact hallOpt
      intro a ha
      exact (List.all_eq_true.mp hallOrig) _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hargsOk : List.Forall₂ (ValCoreOk enums) argsOrig ((fnCoreParams f).map Prod.snd) :=
      valCoreOk_list_of_type_wf htyOrig hwfOrig
    obtain ⟨evOrig, _, _⟩ :=
      evalFnN_overlay_to_typed hNodup hOrigProv hTyped hLib hWT
        (peOutDepth cfg.maxSpecDepth arithD d) (hWT.sigs_fns f hf) hargsOk hwf evOv
    exact ⟨rOrig, hOrig2, evOrig, hrEq⟩
  · have hnot : ∀ f ∈ fns, qualified f.name ≠ nm := fun f hf heq => hmem ⟨f, hf, heq⟩
    exact ⟨rOrig, hOrig2, hLib.selfContained _ nm argsOrig hOrig1 rOrig hOrig2 hnb hnot evOv, hrEq⟩

/-- **Unbounded Typed Backward Simulation for `partialEvalFns` (`partialEvalFns_backward_typed`)**:
accepts the existing `PartialEvalProof.Arith56WorldSpec fns wOrig` directly by composing
`PartialEvalProof.peExpr_backward` (into `overlayWorld wOrig fns`) with `evalFn_overlay_to_typed`. -/
theorem partialEvalFns_backward_typed (fc : FieldCompatible64 F) (cfg : PEConfig) (fns : List Fn)
    {wOpt wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl}
    (hNodup : (fns.map (·.name)).Nodup)
    (haux : SameAuxWorld wOpt wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hNoDollarOpt : WorldNoDollarCalls wOpt)
    (hOptHas : WorldHasFnsTyped enums wOpt (partialEvalFns cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hNonProg : PrepareSameOnNonProgTyped wOpt wOrig)
    (hClosed : PrepareClosedOnProgTyped wOpt wOrig (partialEvalFns cfg fns))
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    (harith : Arith56WorldSpec fns wOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F}
    (hnb : NonBogusSymbol nm)
    (hargs : ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig)
    (hwf : HeapWellFormed enums hOrig1)
    (ev : EvalFn wOpt nm argsOpt hOpt1 rOpt hOpt2) :
    ∃ rOrig hOrig2,
      EvalFn wOrig nm argsOrig hOrig1 rOrig hOrig2 ∧
      ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
  have hsub : WorldSub wOrig (overlayWorld wOrig fns) := worldSub_overlayWorld hOrigHas
  have hauxOv : SameAuxWorld (stripBogus wOpt) (overlayWorld wOrig fns) :=
    (sameAuxWorld_stripBogus wOpt).trans (haux.trans (sameAuxWorld_overlayWorld wOrig fns).symm)
  have hOptHasS : WorldHasFns (stripBogus wOpt) (partialEvalFns cfg fns) := by
    intro f hf args types locs body hp
    exact hOptHas.toWorldHasFns f hf args types locs body (stripBogus_prepare_nonBogus hp).2
  have hprovOv : WorldProvidesFns (overlayWorld wOrig fns) fns :=
    overlayWorld_providesFns wOrig hNodup
  have harithOv : Arith56WorldSpec fns (overlayWorld wOrig fns) :=
    Arith56WorldSpec.lift_worldSub hsub harith
  have hOvSim : ∀ (d : Nat) {m : String} {vsOpt vsOrig : List (SourceValue F)}
      {ha1 ha2 hb1 : Heap F} {ro : SourceValue F},
      ValEqList ha1 hb1 ha1.length vsOpt vsOrig →
      EvalFnN (stripBogus wOpt) d m vsOpt ha1 ro ha2 →
      ∃ rOrig hb2,
        EvalFn (overlayWorld wOrig fns) m vsOrig hb1 rOrig hb2 ∧
        ValEq ha2 hb2 ha2.length ro rOrig := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro m vsOpt vsOrig ha1 ha2 hb1 ro hvs hev
      have hcall : ∀ {d' : Nat} {m' : String} {a1 a2 : List (SourceValue F)}
          {h1 h2 h3 : Heap F} {r0 : SourceValue F},
          d' < d →
          ValEqList h1 h3 h1.length a1 a2 →
          EvalFnN (stripBogus wOpt) d' m' a1 h1 r0 h2 →
          ∃ rOrig h4,
            EvalFn (overlayWorld wOrig fns) m' a2 h3 rOrig h4 ∧
            ValEq h2 h4 h2.length r0 rOrig := fun hlt hv e => ih _ hlt hv e
      by_cases hmem : ∃ f ∈ fns, qualified f.name = m
      · obtain ⟨f, hf, rfl⟩ := hmem
        exact PartialEvalProof.peFn_backward fc cfg fns hauxOv hfnClean hfnScoped hNoColon
          hOptHasS hprovOv harithOv hcall hf hvs hev
      · have hnotFns : ∀ g ∈ fns, qualified g.name ≠ m := fun g hg heq => hmem ⟨g, hg, heq⟩
        have hnotOpt : ∀ g ∈ partialEvalFns cfg fns, qualified g.name ≠ m := by
          intro g hg heq; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
          rw [peFn_name] at heq; exact hnotFns f hf heq
        have hprepOv : ∀ types loc1 body,
            (stripBogus wOpt).prepare m vsOpt = .ok (types, loc1, body) →
            ∃ loc2 : Environment F Nat,
              (overlayWorld wOrig fns).prepare m vsOrig = .ok (types, loc2, body) ∧
              EnvValEq ha1 hb1 ha1.length loc1 loc2 := by
          intro types loc1 body hp
          obtain ⟨hnbM, hpOrig⟩ := stripBogus_prepare_nonBogus hp
          rw [overlayWorld_prepare_other wOrig hnotFns]
          cases hnp : isProgQName m with
          | false => exact hNonProg ha1 hb1 ha1.length m vsOpt vsOrig types loc1 body hnp hnbM hvs hpOrig
          | true => exact hClosed ha1 hb1 ha1.length m vsOpt vsOrig types loc1 body hnp hnotOpt hvs hpOrig
        cases hev with
        | intro prep bodyEv =>
          obtain ⟨loc2, prepOrig, hlocEq⟩ := hprepOv _ _ _ prep
          obtain ⟨rOrig, hb2, evOrig, hrEq⟩ :=
            PartialEvalProof.evalExprN_valEq_transfer hauxOv hcall hlocEq bodyEv
          exact ⟨rOrig, hb2, EvalFn.intro prepOrig evOrig, hrEq⟩
        | returned prep exitEv =>
          obtain ⟨loc2, prepOrig, hlocEq⟩ := hprepOv _ _ _ prep
          obtain ⟨rOrig, hb2, evOrig, hrEq⟩ :=
            PartialEvalProof.evalExitN_valEq_transfer hauxOv hcall hlocEq exitEv
          exact ⟨rOrig, hb2, EvalFn.returned prepOrig evOrig, hrEq⟩
  obtain ⟨d, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  obtain ⟨rOrig, hOrig2, evOv, hrEq⟩ := hOvSim d hargs (evalFnN_to_stripBogus hNoDollarOpt hnb evN)
  by_cases hmem : ∃ f ∈ fns, qualified f.name = nm
  · obtain ⟨f, hf, rfl⟩ := hmem
    have hfOptMem : peFn cfg (fns.map fun g => (g.name, g)) f ∈ partialEvalFns cfg fns :=
      List.mem_map.mpr ⟨f, hf, rfl⟩
    have hOptF := hOptHas (peFn cfg (fns.map fun g => (g.name, g)) f) hfOptMem
    rw [peFn_name, fnCoreParams_peFn] at hOptF
    have hprepOpt : ∃ types locs body, wOpt.prepare (qualified f.name) argsOpt = .ok (types, locs, body) := by
      cases ev with
      | intro hp _ => exact ⟨_, _, _, hp⟩
      | returned hp _ => exact ⟨_, _, _, hp⟩
    obtain ⟨_, _, _, hprep⟩ := hprepOpt
    obtain ⟨_, htyOpt, hwfOpt, _, _⟩ := hOptF _ _ _ _ hprep
    have htyOrig : argsOrig.map Value.type = (fnCoreParams f).map Prod.snd := by
      rw [← ValEqList.map_type_eq hargs, htyOpt]
    have hwfOrig : ∀ a ∈ argsOrig, Generic.wellFormed enums a = true := by
      have hallOpt : (argsOpt.map (Generic.wellFormed enums)).all id = true := by
        rw [List.all_eq_true]; intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb; exact hwfOpt a ha
      have hallOrig : (argsOrig.map (Generic.wellFormed enums)).all id = true := by
        rw [← ValEqList.all_wellFormed_eq enums hargs]; exact hallOpt
      intro a ha
      exact (List.all_eq_true.mp hallOrig) _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    obtain ⟨evOrig, _, _⟩ :=
      evalFn_overlay_to_typed hNodup hOrigProv hTyped hLib hWT
        (hWT.sigs_fns f hf) (valCoreOk_list_of_type_wf htyOrig hwfOrig) hwf evOv
    exact ⟨rOrig, hOrig2, evOrig, hrEq⟩
  · have hnot : ∀ f ∈ fns, qualified f.name ≠ nm := fun f hf heq => hmem ⟨f, hf, heq⟩
    obtain ⟨dOv, evOvN⟩ := Backward.EvalFnN.ofEvalFn evOv
    exact ⟨rOrig, hOrig2, (hLib.selfContained dOv nm argsOrig hOrig1 rOrig hOrig2 hnb hnot evOvN).toEvalFn, hrEq⟩

/-- **Explicit Depth-Tracked Typed Backward Simulation for `partialEvalFnsPruned`
(`partialEvalFnsPruned_backward_typed_N`)**. -/
theorem partialEvalFnsPruned_backward_typed_N (fc : FieldCompatible64 F) (cfg : PEConfig)
    (roots : List String) (fns : List Fn)
    {wPruned wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {arithD : Nat}
    (hNodup : (fns.map (·.name)).Nodup)
    (haux : SameAuxWorld wPruned wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hNoDollarPruned : WorldNoDollarCalls wPruned)
    (hNoDollarOptFns : ∀ f ∈ partialEvalFns cfg fns, exprNoDollarCalls (qualifyExprF F f.body) = true)
    (hPrunedHas : WorldHasFnsTyped enums wPruned (partialEvalFnsPruned cfg roots fns))
    (hOnlyKept : ∀ f ∈ partialEvalFns cfg fns, f ∉ partialEvalFnsPruned cfg roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hNonProg : PrepareSameOnNonProgTyped wPruned wOrig)
    (hClosed : PrepareClosedOnProgTyped wPruned wOrig (partialEvalFnsPruned cfg roots fns))
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    (harith : Arith56WorldSpecN fns wOrig arithD)
    {d : Nat} {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F}
    (hnb : NonBogusSymbol nm)
    (hargs : ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig)
    (hwf : HeapWellFormed enums hOrig1)
    (ev : EvalFnN wPruned d nm argsOpt hOpt1 rOpt hOpt2) :
    ∃ rOrig hOrig2,
      EvalFnN wOrig (peOutDepth cfg.maxSpecDepth arithD d) nm argsOrig hOrig1 rOrig hOrig2 ∧
      ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
  unfold partialEvalFnsPruned at hPrunedHas hOnlyKept hClosed
  cases hprune : cfg.prune with
  | false =>
    simp only [hprune, Bool.false_eq_true, ↓reduceIte] at hPrunedHas hClosed
    exact partialEvalFns_backward_typed_N fc cfg fns hNodup haux hfnClean hfnScoped hNoColon
      hNoDollarPruned hPrunedHas hOrigHas hOrigProv hTyped hNonProg hClosed hLib hWT harith
      hnb hargs hwf ev
  | true =>
    simp only [hprune, ↓reduceIte] at hPrunedHas hOnlyKept hClosed
    let optFns := partialEvalFns cfg fns
    let wOverlay := overlayWorldTyped enums wPruned optFns
    have evOverlay : EvalFnN wOverlay d nm argsOpt hOpt1 rOpt hOpt2 :=
      pruneUnreachable_overlayTyped_backward_N hPrunedHas hOnlyKept ev
    have hNodupOpt : (optFns.map (·.name)).Nodup := by
      dsimp only [optFns]; rw [partialEvalFns_map_name]; exact hNodup
    have hauxOverlay : SameAuxWorld wOverlay wOrig :=
      (sameAuxWorld_overlayWorldTyped enums wPruned optFns).trans haux
    have hHasOverlay : WorldHasFnsTyped enums wOverlay optFns :=
      overlayWorldTyped_hasFns enums wPruned hNodupOpt
    have hNoDollarOverlay : WorldNoDollarCalls wOverlay := by
      intro m args types locs body hp
      unfold wOverlay overlayWorldTyped at hp; dsimp only at hp
      cases hf : optFns.find? (fun f => qualified f.name == m) with
      | none => rw [hf] at hp; exact hNoDollarPruned m args types locs body hp
      | some f =>
        rw [hf] at hp; dsimp only at hp
        split at hp
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨_, _, rfl⟩ := hp
          exact hNoDollarOptFns f (List.mem_of_find?_eq_some hf)
        · cases hp
    have hNonProgOverlay : PrepareSameOnNonProgTyped wOverlay wOrig := by
      intro h1 h2 b m a1 a2 types loc1 body hnp hnbM ha hp
      rw [overlayWorldTyped_prepare_nonProg enums wPruned optFns hnp] at hp
      exact hNonProg h1 h2 b m a1 a2 types loc1 body hnp hnbM ha hp
    have hClosedOverlay : PrepareClosedOnProgTyped wOverlay wOrig optFns := by
      intro h1 h2 b m a1 a2 types loc1 body hp hnotOpt ha hprep
      rw [overlayWorldTyped_prepare_other enums wPruned hnotOpt] at hprep
      have hnotPruned : ∀ f ∈ pruneUnreachable roots optFns, qualified f.name ≠ m :=
        fun f hf => hnotOpt f (List.mem_filter.mp hf).1
      exact hClosed h1 h2 b m a1 a2 types loc1 body hp hnotPruned ha hprep
    exact partialEvalFns_backward_typed_N fc cfg fns hNodup hauxOverlay hfnClean hfnScoped hNoColon
      hNoDollarOverlay hHasOverlay hOrigHas hOrigProv hTyped hNonProgOverlay hClosedOverlay
      hLib hWT harith hnb hargs hwf evOverlay

/-- **Unbounded Typed Backward Simulation for `partialEvalFnsPruned`
(`partialEvalFnsPruned_backward_typed`)**. -/
theorem partialEvalFnsPruned_backward_typed (fc : FieldCompatible64 F) (cfg : PEConfig)
    (roots : List String) (fns : List Fn)
    {wPruned wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl}
    (hNodup : (fns.map (·.name)).Nodup)
    (haux : SameAuxWorld wPruned wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hNoDollarPruned : WorldNoDollarCalls wPruned)
    (hNoDollarOptFns : ∀ f ∈ partialEvalFns cfg fns, exprNoDollarCalls (qualifyExprF F f.body) = true)
    (hPrunedHas : WorldHasFnsTyped enums wPruned (partialEvalFnsPruned cfg roots fns))
    (hOnlyKept : ∀ f ∈ partialEvalFns cfg fns, f ∉ partialEvalFnsPruned cfg roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hNonProg : PrepareSameOnNonProgTyped wPruned wOrig)
    (hClosed : PrepareClosedOnProgTyped wPruned wOrig (partialEvalFnsPruned cfg roots fns))
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    (harith : Arith56WorldSpec fns wOrig)
    {nm : String} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt1 hOpt2 hOrig1 : Heap F} {rOpt : SourceValue F}
    (hnb : NonBogusSymbol nm)
    (hargs : ValEqList hOpt1 hOrig1 hOpt1.length argsOpt argsOrig)
    (hwf : HeapWellFormed enums hOrig1)
    (ev : EvalFn wPruned nm argsOpt hOpt1 rOpt hOpt2) :
    ∃ rOrig hOrig2,
      EvalFn wOrig nm argsOrig hOrig1 rOrig hOrig2 ∧
      ValEq hOpt2 hOrig2 hOpt2.length rOpt rOrig := by
  unfold partialEvalFnsPruned at hPrunedHas hOnlyKept hClosed
  cases hprune : cfg.prune with
  | false =>
    simp only [hprune, Bool.false_eq_true, ↓reduceIte] at hPrunedHas hClosed
    exact partialEvalFns_backward_typed fc cfg fns hNodup haux hfnClean hfnScoped hNoColon
      hNoDollarPruned hPrunedHas hOrigHas hOrigProv hTyped hNonProg hClosed hLib hWT harith
      hnb hargs hwf ev
  | true =>
    simp only [hprune, ↓reduceIte] at hPrunedHas hOnlyKept hClosed
    let optFns := partialEvalFns cfg fns
    let wOverlay := overlayWorldTyped enums wPruned optFns
    obtain ⟨d, evN⟩ := Backward.EvalFnN.ofEvalFn ev
    have evOverlay : EvalFn wOverlay nm argsOpt hOpt1 rOpt hOpt2 :=
      (pruneUnreachable_overlayTyped_backward_N hPrunedHas hOnlyKept evN).toEvalFn
    have hNodupOpt : (optFns.map (·.name)).Nodup := by
      dsimp only [optFns]; rw [partialEvalFns_map_name]; exact hNodup
    have hauxOverlay : SameAuxWorld wOverlay wOrig :=
      (sameAuxWorld_overlayWorldTyped enums wPruned optFns).trans haux
    have hHasOverlay : WorldHasFnsTyped enums wOverlay optFns :=
      overlayWorldTyped_hasFns enums wPruned hNodupOpt
    have hNoDollarOverlay : WorldNoDollarCalls wOverlay := by
      intro m args types locs body hp
      unfold wOverlay overlayWorldTyped at hp; dsimp only at hp
      cases hf : optFns.find? (fun f => qualified f.name == m) with
      | none => rw [hf] at hp; exact hNoDollarPruned m args types locs body hp
      | some f =>
        rw [hf] at hp; dsimp only at hp
        split at hp
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨_, _, rfl⟩ := hp
          exact hNoDollarOptFns f (List.mem_of_find?_eq_some hf)
        · cases hp
    have hNonProgOverlay : PrepareSameOnNonProgTyped wOverlay wOrig := by
      intro h1 h2 b m a1 a2 types loc1 body hnp hnbM ha hp
      rw [overlayWorldTyped_prepare_nonProg enums wPruned optFns hnp] at hp
      exact hNonProg h1 h2 b m a1 a2 types loc1 body hnp hnbM ha hp
    have hClosedOverlay : PrepareClosedOnProgTyped wOverlay wOrig optFns := by
      intro h1 h2 b m a1 a2 types loc1 body hp hnotOpt ha hprep
      rw [overlayWorldTyped_prepare_other enums wPruned hnotOpt] at hprep
      have hnotPruned : ∀ f ∈ pruneUnreachable roots optFns, qualified f.name ≠ m :=
        fun f hf => hnotOpt f (List.mem_filter.mp hf).1
      exact hClosed h1 h2 b m a1 a2 types loc1 body hp hnotPruned ha hprep
    exact partialEvalFns_backward_typed fc cfg fns hNodup hauxOverlay hfnClean hfnScoped hNoColon
      hNoDollarOverlay hHasOverlay hOrigHas hOrigProv hTyped hNonProgOverlay hClosedOverlay
      hLib hWT harith hnb hargs hwf evOverlay

/-- Depth-tracked entrypoint specialization for pointer-free entry arguments & results,
starting from empty heap `[]` (automatically discharging `NonBogusSymbol (qualified entry)`
and `HeapWellFormed enums []`). -/
theorem partialEval_entry_backward_typed_N (fc : FieldCompatible64 F) (cfg : PEConfig)
    (roots : List String) (fns : List Fn)
    {wPruned wOrig : World F} {sigs : CoreFnSigs}
    {enums : String → Option Aiur.EnumDecl} {arithD : Nat}
    (hNodup : (fns.map (·.name)).Nodup)
    (haux : SameAuxWorld wPruned wOrig)
    (hfnClean : ∀ f ∈ fns, isCleanExpr f.body = true)
    (hfnScoped : ∀ f ∈ fns, scopedExpr (f.params.map Prod.fst) f.body = true)
    (hNoColon : ∀ f ∈ fns, hasDoubleColon f.name.toList = false)
    (hNoDollarPruned : WorldNoDollarCalls wPruned)
    (hNoDollarOptFns : ∀ f ∈ partialEvalFns cfg fns, exprNoDollarCalls (qualifyExprF F f.body) = true)
    (hPrunedHas : WorldHasFnsTyped enums wPruned (partialEvalFnsPruned cfg roots fns))
    (hOnlyKept : ∀ f ∈ partialEvalFns cfg fns, f ∉ partialEvalFnsPruned cfg roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFnsTyped wOrig fns)
    (hTyped : WorldTypedCoreOk enums wOrig)
    (hNonProg : PrepareSameOnNonProgTyped wPruned wOrig)
    (hClosed : PrepareClosedOnProgTyped wPruned wOrig (partialEvalFnsPruned cfg roots fns))
    (hLib : LibCoreSpec wOrig fns sigs enums)
    (hWT : ProgCoreWellTyped sigs enums fns)
    (harith : Arith56WorldSpecN fns wOrig arithD)
    {d : Nat} {entry : String} {args : List (SourceValue F)} {r : SourceValue F} {hOpt' : Heap F}
    (hargsPf : ∀ a ∈ args, a.pointerFree = true)
    (hrPf : r.pointerFree = true)
    (ev : EvalFnN wPruned d (qualified entry) args [] r hOpt') :
    ∃ hOrig', EvalFnN wOrig (peOutDepth cfg.maxSpecDepth arithD d) (qualified entry) args [] r hOrig' := by
  have hargsEq : ValEqList ([] : Heap F) ([] : Heap F) ([] : Heap F).length args args :=
    ValEqList.refl_of_pointerFree hargsPf
  obtain ⟨rOrig, hOrig', evOrig, hrEq⟩ :=
    partialEvalFnsPruned_backward_typed_N fc cfg roots fns hNodup haux hfnClean hfnScoped hNoColon
      hNoDollarPruned hNoDollarOptFns hPrunedHas hOnlyKept hOrigHas hOrigProv hTyped hNonProg
      hClosed hLib hWT harith (nonBogusSymbol_qualified entry) hargsEq (fun _ h => by cases h) ev
  have hrId : r = rOrig := ValEq.eq_of_pointerFree hrPf hrEq
  subst hrId
  exact ⟨hOrig', evOrig⟩

end TopLevelTyped

/-! ## Section 6: Concrete Goldilocks Non-Vacuity Witness & Axiom Audit -/

section GoldilocksWitness

abbrev GoldilocksF := Aiur.Library.U32.Goldilocks.F

/-- Real 256-row `U8Byte::byte_inputs` table over Goldilocks. -/
def witnessByteInputs : Aiur.Table GoldilocksF :=
  { name := "U8Byte::byte_inputs"
    rowType := .tuple [.field]
    rows := (List.range 256).map fun (b : Nat) => .tuple [.field (b : GoldilocksF)] }

/-- Real 256-row `U8Byte::byte_units` table over Goldilocks. -/
def witnessByteUnits : Aiur.Table GoldilocksF :=
  { name := "U8Byte::byte_units"
    rowType := .tuple []
    rows := (List.range 256).map fun _ => .tuple [] }

/-- Real static lookup map `U8Byte::check(x : Field) -> ()`. -/
def witnessU8ByteMap : Aiur.MapDecl :=
  { name := "U8Byte::check"
    params := [("x", .field)]
    result := .tuple []
    input := "U8Byte::byte_inputs"
    output := "U8Byte::byte_units" }

/-- Checked static table program containing the real 256-row `U8Byte::check` lookup map. -/
def witnessTables : Aiur.Program GoldilocksF :=
  { functions := []
    enums := []
    tables := [witnessByteInputs, witnessByteUnits]
    maps := [witnessU8ByteMap] }

private theorem witness_forIn_ok {α ε : Type} (xs : List α) (f : α → Except ε Unit)
    (h : ∀ x ∈ xs, f x = .ok ()) :
    forIn xs PUnit.unit (fun x _ => do f x; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.forIn_cons]
    simp only [ha, bind, Except.bind, pure, Except.pure]
    exact has

private theorem witness_fst_mem_zipIdx {α : Type} {xs : List α} {p : α × Nat}
    (h : p ∈ xs.zipIdx) : p.1 ∈ xs := by
  have h1 := List.mem_iff_getElem.mp h
  obtain ⟨i, hi, hpi⟩ := h1
  rw [List.length_zipIdx] at hi
  rw [List.getElem_zipIdx] at hpi
  rw [← hpi]
  exact List.getElem_mem hi

private theorem witness_checkTable_of_parts {F : Type} (p : Aiur.Program F) (t : Aiur.Table F)
    (h1 : (t.rowType.checkNames p.enums).mapError Aiur.CheckError.invalidDeclarations = .ok ())
    (h2 : Aiur.requirePointerFree p.enums s!"table '{t.name}'" t.rowType = .ok ())
    (hrows : ∀ row ∈ t.rows, ∀ idx : Nat, Aiur.checkTableRow p t (row, idx) = .ok ()) :
    Aiur.checkTable p t = .ok () := by
  unfold Aiur.checkTable
  have hfor := witness_forIn_ok t.rows.zipIdx (Aiur.checkTableRow p t) fun e he =>
    hrows e.1 (witness_fst_mem_zipIdx he) e.2
  simp only [bind, Except.bind, pure, Except.pure] at hfor ⊢
  simp only [h1, h2, hfor]

private theorem witness_checkMap_of_parts {F : Type} [DecidableEq F] (p : Aiur.Program F)
    (m : Aiur.MapDecl) (inTab outTab : Aiur.Table F)
    (hfp : ∀ param ∈ m.params,
      (param.2.checkNames p.enums).mapError Aiur.CheckError.invalidDeclarations = .ok ())
    (hres : (m.result.checkNames p.enums).mapError Aiur.CheckError.invalidDeclarations = .ok ())
    (hpfIn : Aiur.requirePointerFree p.enums s!"map '{m.name}' inputs"
      (.tuple (m.params.map Prod.snd)) = .ok ())
    (hpfOut : Aiur.requirePointerFree p.enums s!"map '{m.name}' result" m.result = .ok ())
    (hdup : Aiur.findDuplicate (m.params.map Prod.fst) [] = none)
    (hfindIn : p.findTable? m.input = some inTab)
    (hfindOut : p.findTable? m.output = some outTab)
    (hreqIn : Aiur.requireType m.name (.tuple (m.params.map Prod.snd)) inTab.rowType = .ok ())
    (hreqOut : Aiur.requireType m.name m.result outTab.rowType = .ok ())
    (hlen : inTab.rows.length = outTab.rows.length)
    (hnd : Aiur.tableRowsNodup inTab.rows = true) :
    Aiur.checkMap p m = .ok () := by
  unfold Aiur.checkMap
  have hfor := witness_forIn_ok m.params
    (fun param => (param.2.checkNames p.enums).mapError Aiur.CheckError.invalidDeclarations) hfp
  simp only [bind, Except.bind, pure, Except.pure] at hfor ⊢
  simp only [hfor, hres, hpfIn, hpfOut, hdup, hfindIn, hfindOut, hreqIn, hreqOut, hlen, hnd,
    bne_self_eq_false, Bool.false_eq_true, Bool.not_true, ↓reduceIte]

private theorem witness_typecheck_of_parts {F : Type} [DecidableEq F] (p : Aiur.Program F)
    (hdecls : (Aiur.checkDeclarations p.enums).mapError Aiur.CheckError.invalidDeclarations = .ok ())
    (hMnames : Aiur.findDuplicate (p.functions.map (·.name) ++ p.maps.map (·.name)) [] = none)
    (hTnames : Aiur.findDuplicate (p.tables.map (·.name)) [] = none)
    (htabs : ∀ t ∈ p.tables, Aiur.checkTable p t = .ok ())
    (hmaps : ∀ m ∈ p.maps, Aiur.checkMap p m = .ok ())
    (hfns : ∀ f ∈ p.functions, Aiur.checkFunction p f = .ok ()) :
    Aiur.typecheck p = .ok () := by
  unfold Aiur.typecheck Aiur.checkTables
  have hforT := witness_forIn_ok p.tables (Aiur.checkTable p) htabs
  have hforM := witness_forIn_ok p.maps (Aiur.checkMap p) hmaps
  have hforF := witness_forIn_ok p.functions (Aiur.checkFunction p) hfns
  simp only [bind, Except.bind, pure, Except.pure] at hforT hforM hforF ⊢
  simp only [hdecls, hMnames, hTnames, hforT, hforM, hforF]

/-- Symbolic kernel proof that `Aiur.typecheck witnessTables = .ok ()` over Goldilocks
(zero `native_decide`, zero 256-row kernel expansion). -/
theorem witnessTables_typecheck : Aiur.typecheck witnessTables = .ok () := by
  have hcnF : Aiur.Ty.checkNames [] .field = .ok () := by simp [Aiur.Ty.checkNames]
  have hcnT0 : Aiur.Ty.checkNames [] (.tuple []) = .ok () := by
    simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]
  have hcnT1 : Aiur.Ty.checkNames [] (.tuple [.field]) = .ok () := by
    simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]
  have hpfT0 : Aiur.Ty.pointerFree [] (.tuple []) = true := by
    simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
      Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, hcnT0,
      List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]
  have hpfT1 : Aiur.Ty.pointerFree [] (.tuple [.field]) = true := by
    simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
      Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, hcnT1,
      List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]
  have hnodupIn : witnessByteInputs.rows.Nodup := by
    unfold witnessByteInputs
    refine List.Nodup.map_on
      (f := fun b : Nat => (Value.tuple [.field (b : GoldilocksF)] : Constant GoldilocksF))
      ?_ List.nodup_range
    intro a ha b hb heq
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at heq
    exact fieldCompatible64_goldilocks.natCast_inj
      (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) heq
  have hdecls : (Aiur.checkDeclarations witnessTables.enums).mapError
      Aiur.CheckError.invalidDeclarations = .ok () := by
    simp [witnessTables, Aiur.checkDeclarations, Aiur.duplicateName, Except.mapError,
      forIn, bind, Except.bind, pure, Except.pure]
  have hTnames : Aiur.findDuplicate (witnessTables.tables.map (·.name)) [] = none := by
    show Aiur.findDuplicate ["U8Byte::byte_inputs", "U8Byte::byte_units"] [] = none; decide
  have hMnames : Aiur.findDuplicate (witnessTables.functions.map (·.name) ++
      witnessTables.maps.map (·.name)) [] = none := by
    show Aiur.findDuplicate ["U8Byte::check"] [] = none; decide
  refine witness_typecheck_of_parts witnessTables hdecls hMnames hTnames ?_ ?_ (fun _ h => by cases h)
  · intro t ht
    simp only [witnessTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine witness_checkTable_of_parts witnessTables witnessByteInputs ?_ ?_ ?_
      · show (Aiur.Ty.checkNames [] (.tuple [.field])).mapError _ = .ok ()
        rw [hcnT1]; rfl
      · show Aiur.requirePointerFree [] _ (.tuple [.field]) = .ok ()
        simp [Aiur.requirePointerFree, hpfT1]
      · intro row hm idx
        simp only [witnessByteInputs, List.mem_map] at hm
        obtain ⟨_, _, he1⟩ := hm
        have hty : row.type = .tuple [.field] := by rw [← he1]; simp [Value.type]
        have hwf : row.wellFormed [] = true := by rw [← he1]; simp [Value.wellFormed]
        have hrt : witnessByteInputs.rowType = .tuple [.field] := rfl
        have henum : witnessTables.enums = [] := rfl
        simp [Aiur.checkTableRow, hrt, henum, hty, hwf]
    · refine witness_checkTable_of_parts witnessTables witnessByteUnits ?_ ?_ ?_
      · show (Aiur.Ty.checkNames [] (.tuple [])).mapError _ = .ok ()
        rw [hcnT0]; rfl
      · show Aiur.requirePointerFree [] _ (.tuple []) = .ok ()
        simp [Aiur.requirePointerFree, hpfT0]
      · intro row hm idx
        simp only [witnessByteUnits, List.mem_map] at hm
        obtain ⟨_, _, he1⟩ := hm
        have hty : row.type = .tuple [] := by rw [← he1]; simp [Value.type]
        have hwf : row.wellFormed [] = true := by rw [← he1]; simp [Value.wellFormed]
        have hrt : witnessByteUnits.rowType = .tuple [] := rfl
        have henum : witnessTables.enums = [] := rfl
        simp [Aiur.checkTableRow, hrt, henum, hty, hwf]
  · intro m hm
    simp only [witnessTables, List.mem_singleton] at hm; subst hm
    refine witness_checkMap_of_parts witnessTables witnessU8ByteMap witnessByteInputs witnessByteUnits
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [witnessU8ByteMap, List.mem_singleton] at hp; subst hp
      show (Aiur.Ty.checkNames [] .field).mapError _ = .ok ()
      rw [hcnF]; rfl
    · show (Aiur.Ty.checkNames [] (.tuple [])).mapError _ = .ok ()
      rw [hcnT0]; rfl
    · show Aiur.requirePointerFree [] _ (.tuple [.field]) = .ok ()
      simp [Aiur.requirePointerFree, hpfT1]
    · show Aiur.requirePointerFree [] _ (.tuple []) = .ok ()
      simp [Aiur.requirePointerFree, hpfT0]
    · show Aiur.findDuplicate ["x"] [] = none; decide
    · simp only [Aiur.Program.findTable?, witnessTables, witnessU8ByteMap, List.find?_cons]
      have h : (witnessByteInputs.name == "U8Byte::byte_inputs") = true := rfl
      simp only [h]
    · simp only [Aiur.Program.findTable?, witnessTables, witnessU8ByteMap, List.find?_cons]
      have h1 : (witnessByteInputs.name == "U8Byte::byte_units") = false := rfl
      have h2 : (witnessByteUnits.name == "U8Byte::byte_units") = true := rfl
      simp only [h1, h2]
    · show Aiur.requireType _ (.tuple [.field]) (.tuple [.field]) = .ok ()
      simp [Aiur.requireType]
    · show Aiur.requireType _ (.tuple []) (.tuple []) = .ok ()
      simp [Aiur.requireType]
    · have h1 : witnessByteInputs.rows.length = 256 := by
        simp only [witnessByteInputs, List.length_map, List.length_range]
      have h2 : witnessByteUnits.rows.length = 256 := by
        simp only [witnessByteUnits, List.length_map, List.length_range]
      rw [h1, h2]
    · rw [Aiur.tableRowsNodup_eq]; exact decide_eq_true hnodupIn

/-- Real typed library function `UInt8::to_field(byte : Field) -> Field { byte }`. -/
def witnessLibToField : Aiur.Generic.Function GoldilocksF :=
  { name := "UInt8::to_field"
    params := [("byte", .field)]
    result := .field
    body := .var "byte"
    isInline := true }

/-- `Prog::helper(x : Field) -> Field { x + 10 }`: eligible for specialization by `PartialEval`. -/
def witnessHelperFn : Fn :=
  { name := "helper"
    params := [("x", .field)]
    result := .field
    body := .binary .add (.var "x") (.literal 10)
    isInline := true }

/-- `Prog::main(a : Field) -> Field`: calls the real static lookup map `U8Byte::check(a)`,
the real typed library function `UInt8::to_field(a)`, and `helper(3) + y` (which `PartialEval`
specializes and constant-folds to `13 + y`). -/
def witnessMainFn : Fn :=
  { name := "main"
    params := [("a", .field)]
    result := .field
    body :=
      .letValue .wildcard (.call "U8Byte::check" (some []) [.var "a"])
        (.letValue (.bind "y") (.call "UInt8::to_field" (some []) [.var "a"])
          (.binary .add (.call "helper" (some []) [.literal 3]) (.var "y")))
    isInline := false }

def witnessFns : List Fn := [witnessHelperFn, witnessMainFn]
def witnessCfg : PEConfig :=
  { maxSpecDepth := 2, maxSpecSteps := 8, noSpecFns := [], prune := false }

private def mkWitnessSourceProg (fs : List Fn) : Aiur.Generic.Program GoldilocksF :=
  { functions := witnessLibToField :: fs.map fun f =>
      { name := qualified f.name
        params := f.params.map fun (n, t) => (n, qualifyTy t)
        result := qualifyTy f.result
        body := qualifyExprF GoldilocksF f.body
        isInline := f.isInline } }

/-- Real original `Aiur.Generic.Source GoldilocksF` with `U8Byte::check` + `UInt8::to_field` + `Prog::*`. -/
def witnessOrigSource : Generic.Source GoldilocksF :=
  ⟨mkWitnessSourceProg witnessFns, witnessTables, witnessTables_typecheck⟩

/-- Real partially evaluated `Aiur.Generic.Source GoldilocksF` sharing `U8Byte::check` + `UInt8::to_field`. -/
def witnessOptSource : Generic.Source GoldilocksF :=
  ⟨mkWitnessSourceProg (partialEvalFns witnessCfg witnessFns), witnessTables, witnessTables_typecheck⟩

/-- Exact partially evaluated body of `Prog::main`: `helper(3)` is specialized and folded to `13`. -/
def witnessMainOptBody : Expr :=
  .letValue (.bind "_p0") (.call "U8Byte::check" (some []) [.var "a"])
    (.letValue (.bind "_p1") (.call "UInt8::to_field" (some []) [.var "a"])
      (.binary .add (.literal 13) (.var "_p1")))

private theorem mkWitnessSourceProg_enum? (fs : List Fn) :
    (mkWitnessSourceProg fs).enum? = (fun _ => none) := by
  funext nm
  unfold Generic.Program.enum?
  cases Instance.ofSymbol nm with
  | error _ => rfl
  | ok key =>
    simp [bind, Except.bind, resolveEnum, Generic.Program.findEnum?, Generic.Program.nominals,
      mkWitnessSourceProg, throw, throwThe, MonadExceptOf.throw, Except.toOption]

private theorem witness_sameAuxWorld (fs1 fs2 : List Fn)
    (t : Aiur.Program GoldilocksF) (hc : Aiur.typecheck t = .ok ()) :
    SameAuxWorld
      (Generic.Source.world ⟨mkWitnessSourceProg fs1, t, hc⟩)
      (Generic.Source.world ⟨mkWitnessSourceProg fs2, t, hc⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · funext ty v
    simp [Generic.Source.world, sourceWorld, mkWitnessSourceProg_enum?]
  · funext nm ty
    simp [Generic.Source.world, sourceWorld, elaborateConst, Consts.lookup,
      mkWitnessSourceProg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [Generic.Source.world, sourceWorld, mkWitnessSourceProg]

private theorem sourceFunction?_of_findFunction_plain {p : Generic.Program GoldilocksF}
    {m : String} {g : Generic.Function GoldilocksF}
    (hnoD : m.toList.head? ≠ some '$')
    (hfind : p.findFunction? m = some g)
    (htp : g.typeParams = []) :
    p.sourceFunction? m =
      some { types := [], params := g.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := g.body } := by
  unfold Program.sourceFunction?
  rw [ofSymbol_of_head_ne_dollar hnoD]
  simp only [Except.toOption, bind, Option.bind, hfind, htp, arguments,
    List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    pure, Except.pure, Except.bind, List.zip_nil_right]

private theorem peVarName_0 : peVarName 0 = "_p0" := by
  simp only [peVarName]; rw [Lower.natDigits]; decide

private theorem peVarName_1 : peVarName 1 = "_p1" := by
  simp only [peVarName]; rw [Lower.natDigits]; decide

theorem witnessHelper_opt_body :
    (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).body =
      witnessHelperFn.body := by
  simp [peFn, witnessCfg, witnessFns, witnessHelperFn, witnessMainFn, hasPEPrefix,
    peExpr, emitResidual, allocFresh, peVarName, reifySVal, wrapLetsTail, wrapLets,
    natLimit, List.lookup]

theorem witnessMain_opt_body :
    (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).body =
      witnessMainOptBody := by
  simp [peFn, witnessCfg, witnessFns, witnessHelperFn, witnessMainFn, witnessMainOptBody,
    hasPEPrefix, peExpr, peExprList, tryFoldHelperCall, lookupEligibleCallee,
    SVal.hasStatic, InlineFuse.exprNodes, matchPatSVal, emitResidual, allocFresh,
    peVarName_0, peVarName_1, reifySVal, reifySValList, wrapLetsTail, wrapLets,
    natLimit, List.lookup]

/-- Confirm `PartialEval` genuinely simplifies `Prog::main` (specializing & folding `helper(3)` → `13`). -/
theorem witnessMain_simplified :
    (partialEvalFns witnessCfg witnessFns)[1]? ≠ some witnessMainFn := by
  intro h
  have hb := congrArg (Option.map Aiur.Generic.Function.body) h
  simp only [partialEvalFns, witnessFns, List.map, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq] at hb
  have hbody : (peFn witnessCfg [(witnessHelperFn.name, witnessHelperFn),
      (witnessMainFn.name, witnessMainFn)] witnessMainFn).body = witnessMainOptBody :=
    witnessMain_opt_body
  rw [hbody] at hb
  simp [witnessMainOptBody, witnessMainFn] at hb

/-- Core signature table for our Goldilocks witness program. -/
def witnessSigs : CoreFnSigs
  | "U8Byte::check" => some ([.field], .tuple [])
  | "UInt8::to_field" => some ([.field], .field)
  | "Prog::helper" => some ([.field], .field)
  | "Prog::main" => some ([.field], .field)
  | _ => none

/-- Constructive `PrepareSameOnNonProgTyped` on our real Goldilocks `Source` pair via
`prepareSameOnNonProgTyped_of_sameTables`. -/
theorem witness_prepareSameOnNonProgTyped :
    PrepareSameOnNonProgTyped witnessOptSource.world witnessOrigSource.world := by
  refine prepareSameOnNonProgTyped_of_sameTables ?_ ?_ ?_ rfl rfl
  · intro nm hnp
    unfold Generic.Program.findFunction?
    simp only [witnessOptSource, witnessOrigSource, mkWitnessSourceProg, witnessFns,
      partialEvalFns, List.map, peFn_name, qualified, moduleName, List.find?_cons]
    by_cases hlib : (witnessLibToField.name == nm) = true
    · simp [hlib]
    · simp only [hlib]
      have hne1 : ("Prog::helper" == nm) = false := by
        cases h : ("Prog::helper" == nm) with
        | false => rfl
        | true =>
          have heq : "Prog::helper" = nm := beq_iff_eq.mp h
          subst heq; simp [isProgQName] at hnp
      have hne2 : ("Prog::main" == nm) = false := by
        cases h : ("Prog::main" == nm) with
        | false => rfl
        | true =>
          have heq : "Prog::main" = nm := beq_iff_eq.mp h
          subst heq; simp [isProgQName] at hnp
      simp [witnessHelperFn, witnessMainFn, hne1, hne2]
  · intro f hf _
    simp only [witnessOptSource, mkWitnessSourceProg, witnessFns, partialEvalFns,
      List.mem_cons, List.map, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl
  · intro f hf _
    simp only [witnessOrigSource, mkWitnessSourceProg, witnessFns,
      List.mem_cons, List.map, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl

/-- Constructive `PrepareClosedOnProgTyped` on our real Goldilocks `Source` pair. -/
theorem witness_prepareClosedOnProgTyped :
    PrepareClosedOnProgTyped witnessOptSource.world witnessOrigSource.world
      (partialEvalFns witnessCfg witnessFns) := by
  refine prepareClosedOnProgTyped_of_sameSource ?_ rfl (fun _ _ _ _ => rfl)
  intro m hp hnot
  have hneH : (qualified witnessHelperFn.name == m) = false := by
    refine beq_false_of_ne ?_
    intro h
    exact hnot (peFn witnessCfg (witnessFns.map fun f => (f.name, f)) witnessHelperFn)
      (by simp [partialEvalFns, witnessFns]) (by rw [peFn_name]; exact h)
  have hneM : (qualified witnessMainFn.name == m) = false := by
    refine beq_false_of_ne ?_
    intro h
    exact hnot (peFn witnessCfg (witnessFns.map fun f => (f.name, f)) witnessMainFn)
      (by simp [partialEvalFns, witnessFns]) (by rw [peFn_name]; exact h)
  have hnoDol : m.toList.head? ≠ some '$' := by
    intro hd
    unfold isProgQName at hp
    cases hl : m.toList with
    | nil => rw [hl] at hd; cases hd
    | cons c cs =>
      rw [hl] at hd hp
      simp only [List.head?_cons, Option.some.injEq] at hd; subst hd
      simp [List.take] at hp
  have hsym : Instance.ofSymbol m = .ok ⟨m, []⟩ := ofSymbol_of_head_ne_dollar hnoDol
  have hneLib : ("UInt8::to_field" == m) = false := by
    cases h : ("UInt8::to_field" == m) with
    | false => rfl
    | true => rw [← beq_iff_eq.mp h] at hp; simp [isProgQName] at hp
  unfold Program.sourceFunction?
  rw [hsym]
  simp only [Except.toOption, bind, Option.bind, Generic.Program.findFunction?,
    witnessOptSource, witnessOrigSource, mkWitnessSourceProg, witnessFns, partialEvalFns,
    List.map, peFn_name, witnessLibToField, List.find?_cons, hneLib, hneH, hneM, List.find?_nil]

/-- Constructive `WorldProvidesFnsTyped` on our real Goldilocks `Source` via
`worldProvidesFnsTyped_of_source` (reusing `InlineFuseProof.worldProvidesFnTyped_of_findFunction`). -/
theorem witness_worldProvidesFnsTyped :
    WorldProvidesFnsTyped witnessOrigSource.world witnessFns := by
  refine worldProvidesFnsTyped_of_source witnessOrigSource witnessFns ?_
  intro f hf
  simp only [witnessFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · refine ⟨{ name := qualified witnessHelperFn.name
              params := witnessHelperFn.params.map fun (n, t) => (n, qualifyTy t)
              result := qualifyTy witnessHelperFn.result
              body := qualifyExprF GoldilocksF witnessHelperFn.body
              isInline := witnessHelperFn.isInline }, ?_, rfl, rfl, rfl, ?_⟩
    · simp [Generic.Program.findFunction?, witnessOrigSource, mkWitnessSourceProg,
        witnessLibToField, witnessFns, witnessHelperFn, qualified, moduleName]
    · intro p hp
      simp only [witnessHelperFn, List.map, List.mem_singleton] at hp; subst hp
      simp [qualifyTy, Ty.toCore, InlineFuseProof.isEnumFreeCoreTy]
  · refine ⟨{ name := qualified witnessMainFn.name
              params := witnessMainFn.params.map fun (n, t) => (n, qualifyTy t)
              result := qualifyTy witnessMainFn.result
              body := qualifyExprF GoldilocksF witnessMainFn.body
              isInline := witnessMainFn.isInline }, ?_, rfl, rfl, rfl, ?_⟩
    · simp [Generic.Program.findFunction?, witnessOrigSource, mkWitnessSourceProg,
        witnessLibToField, witnessFns, witnessHelperFn, witnessMainFn, qualified, moduleName]
    · intro p hp
      simp only [witnessMainFn, List.map, List.mem_singleton] at hp; subst hp
      simp [qualifyTy, Ty.toCore, InlineFuseProof.isEnumFreeCoreTy]

/-- Constructive `WorldHasFnsTyped` on `witnessOptSource.world`. -/
theorem witness_worldHasFnsTyped :
    WorldHasFnsTyped witnessOptSource.program.enum? witnessOptSource.world
      (partialEvalFns witnessCfg witnessFns) := by
  intro f hf
  simp only [partialEvalFns, witnessFns, List.map, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · have hfind : witnessOptSource.program.findFunction?
        (qualified (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).name) =
        some { name := qualified (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).name
               params := (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).params.map
                 fun (n, t) => (n, qualifyTy t)
               result := qualifyTy (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).result
               body := qualifyExprF GoldilocksF
                 (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).body
               isInline := (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).isInline } := by
      simp [Generic.Program.findFunction?, witnessOptSource, mkWitnessSourceProg,
        witnessLibToField, witnessFns, partialEvalFns, peFn_name, witnessHelperFn,
        qualified, moduleName]
    have hnoD : (qualified (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).name).toList.head? ≠ some '$' := by
      simp [qualified, moduleName]
    have hhas := worldHasFnTyped_of_findFunction witnessOptSource hnoD hfind rfl
    have hpEq : (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).params =
        [("x", .field)] := by rw [peFn_params]; rfl
    have hcp : fnCoreParams (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn) =
        [("x", .field)] := by
      rw [fnCoreParams_peFn]; simp [fnCoreParams, witnessHelperFn, qualifyTy, Ty.toCore]
    change WorldHasFnTyped witnessOptSource.program.enum? witnessOptSource.world
      (qualified (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).name)
      (fnCoreParams (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn))
      (qualifyExprF GoldilocksF (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).body)
    rw [hcp]
    simpa [hpEq, qualifyTy, Ty.subst, Ty.toCore] using hhas
  · have hfind : witnessOptSource.program.findFunction?
        (qualified (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).name) =
        some { name := qualified (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).name
               params := (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).params.map
                 fun (n, t) => (n, qualifyTy t)
               result := qualifyTy (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).result
               body := qualifyExprF GoldilocksF
                 (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).body
               isInline := (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).isInline } := by
      simp [Generic.Program.findFunction?, witnessOptSource, mkWitnessSourceProg,
        witnessLibToField, witnessFns, partialEvalFns, peFn_name, witnessHelperFn, witnessMainFn,
        qualified, moduleName]
    have hnoD : (qualified (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).name).toList.head? ≠ some '$' := by
      simp [qualified, moduleName]
    have hhas := worldHasFnTyped_of_findFunction witnessOptSource hnoD hfind rfl
    have hpEq : (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).params =
        [("a", .field)] := by rw [peFn_params]; rfl
    have hcp : fnCoreParams (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn) =
        [("a", .field)] := by
      rw [fnCoreParams_peFn]; simp [fnCoreParams, witnessMainFn, qualifyTy, Ty.toCore]
    change WorldHasFnTyped witnessOptSource.program.enum? witnessOptSource.world
      (qualified (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).name)
      (fnCoreParams (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn))
      (qualifyExprF GoldilocksF (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).body)
    rw [hcp]
    simpa [hpEq, qualifyTy, Ty.subst, Ty.toCore] using hhas

/-- Constructive `WorldHasFns` on `witnessOrigSource.world`. -/
theorem witness_worldHasFnsOrig : WorldHasFns witnessOrigSource.world witnessFns := by
  have hT : WorldHasFnsTyped witnessOrigSource.program.enum? witnessOrigSource.world witnessFns := by
    intro f hf
    simp only [witnessFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · have hfind : witnessOrigSource.program.findFunction? (qualified witnessHelperFn.name) =
          some { name := qualified witnessHelperFn.name
                 params := witnessHelperFn.params.map fun (n, t) => (n, qualifyTy t)
                 result := qualifyTy witnessHelperFn.result
                 body := qualifyExprF GoldilocksF witnessHelperFn.body
                 isInline := witnessHelperFn.isInline } := by
        simp [Generic.Program.findFunction?, witnessOrigSource, mkWitnessSourceProg,
          witnessLibToField, witnessFns, witnessHelperFn, qualified, moduleName]
      simpa [fnCoreParams, witnessHelperFn, qualifyTy, Ty.subst, Ty.toCore] using
        worldHasFnTyped_of_findFunction witnessOrigSource (by simp [qualified, moduleName]) hfind rfl
    · have hfind : witnessOrigSource.program.findFunction? (qualified witnessMainFn.name) =
          some { name := qualified witnessMainFn.name
                 params := witnessMainFn.params.map fun (n, t) => (n, qualifyTy t)
                 result := qualifyTy witnessMainFn.result
                 body := qualifyExprF GoldilocksF witnessMainFn.body
                 isInline := witnessMainFn.isInline } := by
        simp [Generic.Program.findFunction?, witnessOrigSource, mkWitnessSourceProg,
          witnessLibToField, witnessFns, witnessHelperFn, witnessMainFn, qualified, moduleName]
      simpa [fnCoreParams, witnessMainFn, qualifyTy, Ty.subst, Ty.toCore] using
        worldHasFnTyped_of_findFunction witnessOrigSource (by simp [qualified, moduleName]) hfind rfl
  exact hT.toWorldHasFns

theorem witness_worldNoDollarCalls : WorldNoDollarCalls witnessOptSource.world := by
  refine worldNoDollarCalls_of_source witnessOptSource ?_
  intro f hf
  simp only [witnessOptSource, mkWitnessSourceProg, witnessFns, partialEvalFns,
    List.mem_cons, List.map, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · rfl
  · change exprNoDollarCalls (qualifyExprF GoldilocksF
      (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessHelperFn).body) = true
    rw [witnessHelper_opt_body]
    simp [witnessHelperFn, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, exprNoDollarCalls]
  · change exprNoDollarCalls (qualifyExprF GoldilocksF
      (peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn).body) = true
    rw [witnessMain_opt_body]
    simp [witnessMainOptBody, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      exprNoDollarCalls, exprNoDollarCallsList, qualifyName, hasDoubleColon]

theorem witness_progCoreWellTyped :
    ProgCoreWellTyped witnessSigs witnessOrigSource.program.enum? witnessFns where
  sigs_fns := by
    intro f hf
    simp only [witnessFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;>
      simp [witnessSigs, qualified, moduleName, fnCoreParams, fnCoreRet,
        witnessHelperFn, witnessMainFn, qualifyTy, Ty.toCore]
  bodies_typed := by
    intro f hf
    simp only [witnessFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · simp only [fnCoreRet, witnessHelperFn, qualifyTy, Ty.subst, Ty.toCore]
      exact .binary
        (.var (by simp [fnCoreParams, qualifyTy, Ty.toCore]))
        .literal
    · have hChk : instanceName [] (qualifyName "U8Byte::check")
          (Option.map (List.map qualifyTy) (some [])) = "U8Byte::check" := by decide
      have hToF : instanceName [] (qualifyName "UInt8::to_field")
          (Option.map (List.map qualifyTy) (some [])) = "UInt8::to_field" := by decide
      have hHlp : instanceName [] (qualifyName "helper")
          (Option.map (List.map qualifyTy) (some [])) = "Prog::helper" := by decide
      simp only [fnCoreRet, witnessMainFn, qualifyTy, Ty.subst, Ty.toCore]
      exact .letValue
        (.call (by rw [hChk]; rfl)
          (.cons (.var (by simp [fnCoreParams, qualifyTy, Ty.toCore])) .nil))
        (.wildcard (.tuple []))
        (.letValue
          (.call (by rw [hToF]; rfl)
            (.cons (.var (by simp [fnCoreParams, qualifyTy, Ty.toCore])) .nil))
          (.bind "y" .field)
          (.binary
            (.call (by rw [hHlp]; rfl) (.cons .literal .nil))
            (.var (by simp))))

private theorem constantExpr_unit :
    constantExpr (Value.tuple [] : Constant GoldilocksF) = .tuple [] := by
  simp [constantExpr]

theorem witness_libCoreSpec :
    LibCoreSpec witnessOrigSource.world witnessFns witnessSigs witnessOrigSource.program.enum? where
  sigs_nonBogus := by
    intro nm ptys rty hsig
    unfold witnessSigs at hsig
    split at hsig
    · exact nonBogusSymbol_of_head_ne_dollar (by decide)
    · exact nonBogusSymbol_of_head_ne_dollar (by decide)
    · exact nonBogusSymbol_of_head_ne_dollar (by decide)
    · exact nonBogusSymbol_of_head_ne_dollar (by decide)
    · cases hsig
  selfContained := by
    intro d nm args h1 r h2 hnb hnot ev
    have hprepEq : ∀ res, (overlayWorld witnessOrigSource.world witnessFns).prepare nm args = .ok res →
        witnessOrigSource.world.prepare nm args = .ok res := by
      intro res hp; rwa [overlayWorld_prepare_other witnessOrigSource.world hnot] at hp
    have hbodyCase : ∀ types locs body, witnessOrigSource.world.prepare nm args = .ok (types, locs, body) →
        body = .tuple [] ∨ body = .var "byte" := by
      intro types locs body hp
      simp only [Generic.Source.world, sourceWorld] at hp
      cases hsf : witnessOrigSource.program.sourceFunction? nm with
      | none =>
        rw [hsf] at hp; simp only [bind, Except.bind, witnessOrigSource] at hp
        cases hlm : lookupMap witnessTables nm args with
        | error _ => rw [hlm] at hp; cases hp
        | ok val =>
          rw [hlm] at hp; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨_, _, rfl⟩ := hp
          obtain ⟨map, _, hfm, _, _, _, hrow, _⟩ := Aiur.lookupMap_spec hlm
          simp only [Aiur.Program.findMap?, witnessTables, List.find?_cons, List.find?_nil] at hfm
          split at hfm
          · simp only [Option.some.injEq] at hfm; subst hfm
            simp only [Aiur.Program.mapRows, witnessTables, Aiur.Program.findTable?,
              witnessU8ByteMap, witnessByteInputs, witnessByteUnits, List.find?_cons] at hrow
            have hmemOut : val ∈ ((List.range 256).map fun _ => (Value.tuple [] : Constant GoldilocksF)) :=
              (List.of_mem_zip hrow).2
            simp only [List.mem_map] at hmemOut
            obtain ⟨_, _, rfl⟩ := hmemOut
            exact Or.inl constantExpr_unit
          · cases hfm
      | some sf =>
        rw [hsf] at hp; simp only [SourceFunction.prepare] at hp
        split at hp
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨_, _, rfl⟩ := hp
          unfold Program.sourceFunction? at hsf
          cases hof : Instance.ofSymbol nm with
          | error _ => simp [hof, Except.toOption] at hsf
          | ok key =>
            rw [hof] at hsf; simp only [Except.toOption, bind, Option.bind] at hsf
            cases hf : witnessOrigSource.program.findFunction? key.name with
            | none => rw [hf] at hsf; cases hsf
            | some g =>
              rw [hf] at hsf; simp only at hsf
              cases ha : arguments g.typeParams key.types with
              | error _ => simp [ha] at hsf
              | ok ts =>
                simp only [ha, pure, Option.some.injEq] at hsf
                have hmemFn := List.mem_of_find?_eq_some hf
                simp only [witnessOrigSource, mkWitnessSourceProg, witnessFns,
                  List.mem_cons, List.map, List.not_mem_nil, or_false] at hmemFn
                rcases hmemFn with rfl | rfl | rfl
                · rw [← hsf]; exact Or.inr rfl
                · have htp : key.types = [] := by
                    cases kt : key.types with
                    | nil => rfl
                    | cons _ _ =>
                      rw [kt] at ha
                      simp [arguments, throw, throwThe, MonadExceptOf.throw] at ha
                  have hnmEq : nm = key.name := nonBogusSymbol_ofSymbol_empty_types hnb hof htp
                  have hkeyNm : qualified witnessHelperFn.name = key.name := by
                    have hsome := List.find?_some hf
                    simpa [witnessHelperFn, qualified, moduleName] using hsome
                  exact absurd (hkeyNm.trans hnmEq.symm)
                    (hnot witnessHelperFn (by simp [witnessFns]))
                · have htp : key.types = [] := by
                    cases kt : key.types with
                    | nil => rfl
                    | cons _ _ =>
                      rw [kt] at ha
                      simp [arguments, throw, throwThe, MonadExceptOf.throw] at ha
                  have hnmEq : nm = key.name := nonBogusSymbol_ofSymbol_empty_types hnb hof htp
                  have hkeyNm : qualified witnessMainFn.name = key.name := by
                    have hsome := List.find?_some hf
                    simpa [witnessMainFn, qualified, moduleName] using hsome
                  exact absurd (hkeyNm.trans hnmEq.symm)
                    (hnot witnessMainFn (by simp [witnessFns]))
        · cases hp
    cases ev with
    | intro hp b =>
      have hp' := hprepEq _ hp
      rcases hbodyCase _ _ _ hp' with rfl | rfl
      · cases b with | tuple evA => cases evA; exact .intro hp' (.tuple .nil)
      · cases b with | var hl => exact .intro hp' (.var hl)
    | returned hp b =>
      have hp' := hprepEq _ hp
      rcases hbodyCase _ _ _ hp' with rfl | rfl
      · cases b with | fromTuple evA => cases evA
      · cases b
  typed := by
    intro d nm ptys rty args h1 r h2 hnot hsig hargs hwf ev
    unfold witnessSigs at hsig
    split at hsig
    · -- U8Byte::check
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      cases ev with
      | intro hp b =>
        simp only [Generic.Source.world, sourceWorld] at hp
        have hsfNone : witnessOrigSource.program.sourceFunction? "U8Byte::check" = none := by
          unfold Program.sourceFunction?
          have hsym : Instance.ofSymbol "U8Byte::check" = .ok ⟨"U8Byte::check", []⟩ :=
            ofSymbol_of_head_ne_dollar (by decide)
          rw [hsym]
          simp [Except.toOption, Generic.Program.findFunction?, witnessOrigSource,
            mkWitnessSourceProg, witnessLibToField, witnessFns, witnessHelperFn, witnessMainFn,
            qualified, moduleName]
        rw [hsfNone] at hp; simp only [bind, Except.bind, witnessOrigSource] at hp
        cases hlm : lookupMap witnessTables "U8Byte::check" args with
        | error _ => rw [hlm] at hp; cases hp
        | ok val =>
          rw [hlm] at hp; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp
          obtain ⟨map, _, hfm, _, _, _, hrow, _⟩ := Aiur.lookupMap_spec hlm
          simp only [Aiur.Program.findMap?, witnessTables, List.find?_cons, List.find?_nil] at hfm
          split at hfm
          · simp only [Option.some.injEq] at hfm; subst hfm
            simp only [Aiur.Program.mapRows, witnessTables, Aiur.Program.findTable?,
              witnessU8ByteMap, witnessByteInputs, witnessByteUnits, List.find?_cons] at hrow
            have hmemOut := (List.of_mem_zip hrow).2
            simp only [List.mem_map] at hmemOut
            obtain ⟨_, _, rfl⟩ := hmemOut
            rw [constantExpr_unit] at b
            cases b with | tuple evA => cases evA; exact ⟨⟨by simp [Value.type], by simp [Generic.wellFormed]⟩, hwf⟩
          · cases hfm
      | returned hp b =>
        simp only [Generic.Source.world, sourceWorld] at hp
        have hsfNone : witnessOrigSource.program.sourceFunction? "U8Byte::check" = none := by
          unfold Program.sourceFunction?
          have hsym : Instance.ofSymbol "U8Byte::check" = .ok ⟨"U8Byte::check", []⟩ :=
            ofSymbol_of_head_ne_dollar (by decide)
          rw [hsym]
          simp [Except.toOption, Generic.Program.findFunction?, witnessOrigSource,
            mkWitnessSourceProg, witnessLibToField, witnessFns, witnessHelperFn, witnessMainFn,
            qualified, moduleName]
        rw [hsfNone] at hp; simp only [bind, Except.bind, witnessOrigSource] at hp
        cases hlm : lookupMap witnessTables "U8Byte::check" args with
        | error _ => rw [hlm] at hp; cases hp
        | ok val =>
          rw [hlm] at hp; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp
          obtain ⟨map, _, hfm, _, _, _, hrow, _⟩ := Aiur.lookupMap_spec hlm
          simp only [Aiur.Program.findMap?, witnessTables, List.find?_cons, List.find?_nil] at hfm
          split at hfm
          · simp only [Option.some.injEq] at hfm; subst hfm
            simp only [Aiur.Program.mapRows, witnessTables, Aiur.Program.findTable?,
              witnessU8ByteMap, witnessByteInputs, witnessByteUnits, List.find?_cons] at hrow
            have hmemOut := (List.of_mem_zip hrow).2
            simp only [List.mem_map] at hmemOut
            obtain ⟨_, _, rfl⟩ := hmemOut
            rw [constantExpr_unit] at b
            cases b with | fromTuple evA => cases evA
          · cases hfm
    · -- UInt8::to_field
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      have hsf : witnessOrigSource.program.sourceFunction? "UInt8::to_field" =
          some { types := [], params := [("byte", .field)], body := .var "byte" } := by
        have hfind : witnessOrigSource.program.findFunction? "UInt8::to_field" = some witnessLibToField := by
          simp [Generic.Program.findFunction?, witnessOrigSource, mkWitnessSourceProg, witnessLibToField]
        simpa [witnessLibToField, Ty.subst, Ty.toCore] using
          sourceFunction?_of_findFunction_plain (by decide) hfind rfl
      cases ev with
      | intro hp b =>
        simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare] at hp
        split at hp
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp
          cases hargs with
          | cons ha hnil =>
            cases hnil
            cases b with
            | var hl =>
              simp only [List.map, List.zip_cons_cons, List.find?_cons, beq_self_eq_true,
                Option.some.injEq, Prod.mk.injEq, true_and] at hl
              subst hl
              exact ⟨ha, hwf⟩
        · cases hp
      | returned hp b =>
        simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare] at hp
        split at hp
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl, rfl⟩ := hp; cases b
        · cases hp
    · -- Prog::helper (impossible by hnot)
      exact absurd rfl (hnot witnessHelperFn (by simp [witnessFns]))
    · -- Prog::main (impossible by hnot)
      exact absurd rfl (hnot witnessMainFn (by simp [witnessFns]))
    · cases hsig

private theorem witness_not_callsAny (nm : String)
    (h1 : callsAny [nm] witnessHelperFn.body = false)
    (h2 : callsAny [nm] witnessMainFn.body = false) :
    ¬ ∃ f ∈ witnessFns, callsAny [nm] f.body = true := by
  rintro ⟨f, hf, hc⟩
  simp only [witnessFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · rw [h1] at hc; cases hc
  · rw [h2] at hc; cases hc

theorem witness_arith56 :
    Arith56WorldSpecN witnessFns witnessOrigSource.world 0 where
  check_u8 h := absurd h (witness_not_callsAny "check_u8" (by decide) (by decide))
  check_u16 h := absurd h (witness_not_callsAny "check_u16" (by decide) (by decide))
  check_u24 h := absurd h (witness_not_callsAny "check_u24" (by decide) (by decide))
  check_u56 h := absurd h (witness_not_callsAny "check_u56" (by decide) (by decide))
  sub_borrow_56 h := absurd h (witness_not_callsAny "sub_borrow_56" (by decide) (by decide))
  split_32_24 h := absurd h (witness_not_callsAny "split_32_24" (by decide) (by decide))
  mul_56 h := absurd h (witness_not_callsAny "mul_56" (by decide) (by decide))
  divmod_56 h := absurd h (witness_not_callsAny "divmod_56" (by decide) (by decide))
  fields_is_zero h := absurd h (witness_not_callsAny "Fields::is_zero" (by decide) (by decide))

private theorem witness_lookupMap_check_5 :
    lookupMap witnessTables "U8Byte::check"
      ([.field (5 : GoldilocksF)] : List (SourceValue GoldilocksF)) = .ok (.tuple []) := by
  have hmemMap : witnessU8ByteMap ∈ witnessTables.maps := by simp [witnessTables]
  have hrow : (⟨[.field (5 : GoldilocksF)], .tuple []⟩ : Aiur.MapEntry GoldilocksF) ∈
      witnessTables.mapEntries witnessU8ByteMap := by
    rw [Aiur.mapEntry_mem_iff]
    simp only [Aiur.Program.mapRows, witnessTables, Aiur.Program.findTable?,
      witnessU8ByteMap, witnessByteInputs, witnessByteUnits, List.find?_cons]
    have hmemZip :
        ((Value.tuple [.field ((5 : Nat) : GoldilocksF)] : Constant GoldilocksF),
         (Value.tuple [] : Constant GoldilocksF)) ∈
          List.zip
            ((List.range 256).map fun (b : Nat) => (Value.tuple [.field (b : GoldilocksF)] : Constant GoldilocksF))
            ((List.range 256).map fun _ => (Value.tuple [] : Constant GoldilocksF)) := by
      rw [List.mem_iff_getElem]
      refine ⟨5, ?_, ?_⟩
      · simp only [List.length_zip, List.length_map, List.length_range]; omega
      · simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    exact hmemZip
  have h := Aiur.lookupMap_of_entry (A := Nat) witnessTables_typecheck hmemMap hrow
  simpa [witnessU8ByteMap, Aiur.Constant.toValue, Aiur.Value.mapAddress] using h

private theorem witness_opt_sourceFunction_check :
    witnessOptSource.program.sourceFunction? "U8Byte::check" = none := by
  unfold Program.sourceFunction?
  have hsym : Instance.ofSymbol "U8Byte::check" = .ok ⟨"U8Byte::check", []⟩ :=
    ofSymbol_of_head_ne_dollar (by decide)
  rw [hsym]
  simp [Except.toOption, Generic.Program.findFunction?, witnessOptSource,
    mkWitnessSourceProg, witnessLibToField, witnessFns, partialEvalFns, peFn_name,
    witnessHelperFn, witnessMainFn, qualified, moduleName]

private theorem witness_opt_prepare_check_5 :
    witnessOptSource.world.prepare "U8Byte::check" [.field (5 : GoldilocksF)] =
      .ok ([], [], .tuple []) := by
  rw [Generic.Source.world, sourceWorld]
  dsimp only
  rw [witness_opt_sourceFunction_check]
  simp only [witnessOptSource, bind, Except.bind, witness_lookupMap_check_5, pure, Except.pure]
  exact congrArg (fun e => Except.ok ([], [], e)) constantExpr_unit

private theorem witness_opt_prepare_toField_5 :
    witnessOptSource.world.prepare "UInt8::to_field" [.field (5 : GoldilocksF)] =
      .ok ([], [("byte", .field (5 : GoldilocksF))], .var "byte") := by
  have hsf : witnessOptSource.program.sourceFunction? "UInt8::to_field" =
      some { types := [], params := [("byte", .field)], body := .var "byte" } := by
    have hfind : witnessOptSource.program.findFunction? "UInt8::to_field" = some witnessLibToField := by
      simp [Generic.Program.findFunction?, witnessOptSource, mkWitnessSourceProg, witnessLibToField]
    simpa [witnessLibToField, Ty.subst, Ty.toCore] using
      sourceFunction?_of_findFunction_plain (by decide) hfind rfl
  simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare]
  simp [Value.type, Generic.wellFormed]

private theorem witness_opt_prepare_main_5 :
    witnessOptSource.world.prepare (qualified "main") [.field (5 : GoldilocksF)] =
      .ok ([], [("a", .field (5 : GoldilocksF))], qualifyExprF GoldilocksF witnessMainOptBody) := by
  have hsf : witnessOptSource.program.sourceFunction? (qualified "main") =
      some { types := [], params := [("a", .field)],
             body := qualifyExprF GoldilocksF witnessMainOptBody } := by
    let optMain : Fn := peFn witnessCfg (witnessFns.map fun g => (g.name, g)) witnessMainFn
    have hfind : witnessOptSource.program.findFunction? (qualified "main") =
        some { name := qualified "main"
               params := [("a", qualifyTy .field)]
               result := qualifyTy .field
               body := qualifyExprF GoldilocksF witnessMainOptBody
               isInline := false } := by
      have hp : optMain.params = [("a", .field)] := by rw [peFn_params]; rfl
      have hres : optMain.result = .field := by
        dsimp only [optMain]; unfold peFn; simp [witnessCfg, witnessMainFn, hasPEPrefix]
      have hinl : optMain.isInline = false := by
        dsimp only [optMain]; unfold peFn; simp [witnessCfg, witnessMainFn, hasPEPrefix]
      have hnm : qualified optMain.name = qualified "main" := by
        dsimp only [optMain]; rw [peFn_name]; rfl
      have hbd : optMain.body = witnessMainOptBody := witnessMain_opt_body
      have hfind0 : witnessOptSource.program.findFunction? (qualified "main") =
          some { name := qualified optMain.name
                 params := optMain.params.map fun (n, t) => (n, qualifyTy t)
                 result := qualifyTy optMain.result
                 body := qualifyExprF GoldilocksF optMain.body
                 isInline := optMain.isInline } := by
        simp [optMain, Generic.Program.findFunction?, witnessOptSource, mkWitnessSourceProg,
          witnessFns, partialEvalFns, peFn_name, witnessLibToField, witnessHelperFn, witnessMainFn,
          qualified, moduleName]
      rw [hfind0, hnm, hp, hres, hbd, hinl]
      rfl
    simpa [qualifyTy, Ty.subst, Ty.toCore] using
      sourceFunction?_of_findFunction_plain (by decide) hfind rfl
  simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare]
  simp [Value.type, Generic.wellFormed]

/-- Concrete execution of the partially evaluated Goldilocks program on input `5`, producing `18`
(`U8Byte::check(5)` succeeds via the 256-row static lookup table, `UInt8::to_field(5) = 5`, and
specialized/folded `13 + 5 = 18`). -/
theorem witness_eval_opt_main_5 :
    EvalFnN witnessOptSource.world 1 (qualified "main") [.field (5 : GoldilocksF)] []
      (.field (18 : GoldilocksF)) [] := by
  have evCheck : EvalFnN witnessOptSource.world 0 "U8Byte::check" [.field (5 : GoldilocksF)] []
      (.tuple []) [] :=
    .intro witness_opt_prepare_check_5 (.tuple .nil)
  have evToField : EvalFnN witnessOptSource.world 0 "UInt8::to_field" [.field (5 : GoldilocksF)] []
      (.field (5 : GoldilocksF)) [] :=
    .intro witness_opt_prepare_toField_5 (.var (by simp))
  have hmatchP0 :
      witnessOptSource.world.matchPattern [] [] (qualifyPatF GoldilocksF (.bind "_p0")) (.tuple []) =
        .ok (some [("_p0", .tuple [])]) := by
    simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, Generic.Source.world, sourceWorld,
      World.matchPattern, matchPatternWith, pure, Except.pure]
  have hmatchP1 :
      witnessOptSource.world.matchPattern [] [] (qualifyPatF GoldilocksF (.bind "_p1"))
        (.field (5 : GoldilocksF)) =
        .ok (some [("_p1", .field (5 : GoldilocksF))]) := by
    simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, Generic.Source.world, sourceWorld,
      World.matchPattern, matchPatternWith, pure, Except.pure]
  have evAdd :
      EvalExprN witnessOptSource.world 1 []
        ([("_p1", .field (5 : GoldilocksF))] ++ ([("_p0", .tuple [])] ++ [("a", .field (5 : GoldilocksF))]))
        (qualifyExprF GoldilocksF (.binary .add (.literal 13) (.var "_p1")))
        [] (.field (18 : GoldilocksF)) [] := by
    have hsum : (13 : GoldilocksF) + (5 : GoldilocksF) = (18 : GoldilocksF) := by
      norm_num
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    refine .binary .literal (.var (value := .field (5 : GoldilocksF)) (by simp)) ?_
    simp [evalBinOp, hsum]
  have evCallToField :
      EvalExprN witnessOptSource.world 1 []
        ([("_p0", .tuple [])] ++ [("a", .field (5 : GoldilocksF))])
        (qualifyExprF GoldilocksF (.call "UInt8::to_field" (some []) [.var "a"]))
        [] (.field (5 : GoldilocksF)) [] := by
    have hinst : instanceName [] (qualifyName "UInt8::to_field")
        (Option.map (List.map qualifyTy) (some [])) = "UInt8::to_field" := by decide
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    exact .call (d' := 0) (by omega)
      (.cons (.var (value := .field (5 : GoldilocksF)) (by simp)) .nil)
      (by rw [hinst]; exact evToField)
  have evCallCheck :
      EvalExprN witnessOptSource.world 1 []
        [("a", .field (5 : GoldilocksF))]
        (qualifyExprF GoldilocksF (.call "U8Byte::check" (some []) [.var "a"]))
        [] (.tuple []) [] := by
    have hinst : instanceName [] (qualifyName "U8Byte::check")
        (Option.map (List.map qualifyTy) (some [])) = "U8Byte::check" := by decide
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    exact .call (d' := 0) (by omega)
      (.cons (.var (value := .field (5 : GoldilocksF)) (by simp)) .nil)
      (by rw [hinst]; exact evCheck)
  have hbodyUnfold :
      qualifyExprF GoldilocksF witnessMainOptBody =
        .letValue (qualifyPatF GoldilocksF (.bind "_p0"))
          (qualifyExprF GoldilocksF (.call "U8Byte::check" (some []) [.var "a"]))
          (.letValue (qualifyPatF GoldilocksF (.bind "_p1"))
            (qualifyExprF GoldilocksF (.call "UInt8::to_field" (some []) [.var "a"]))
            (qualifyExprF GoldilocksF (.binary .add (.literal 13) (.var "_p1")))) := by
    simp only [witnessMainOptBody, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]; rfl
  exact .intro witness_opt_prepare_main_5
    (by rw [hbodyUnfold]; exact .letValue evCallCheck hmatchP0 (.letValue evCallToField hmatchP1 evAdd))

/-- **Vacuity Proof 1 (S5-07)**: Legacy `PartialEvalProof.PrepareSameOnNonProg` is provably
`False` on this real Goldilocks `Source` pair — even on the exact same parameter type `.field`
— because static lookup map `U8Byte::check` accepts `5` (`< 256`) and rejects `300` (`≥ 256`). -/
theorem legacy_prepareSameOnNonProg_false_on_goldilocks :
    ¬ PartialEvalProof.PrepareSameOnNonProg witnessOptSource.world witnessOrigSource.world := by
  intro hLegacy
  have hnp : isProgQName "U8Byte::check" = false := by decide
  obtain ⟨pnames, _, hOrigPrep⟩ :=
    hLegacy "U8Byte::check" [.field (5 : GoldilocksF)] [.field (300 : GoldilocksF)]
      [] [] (.tuple []) hnp rfl witness_opt_prepare_check_5
  simp only [Generic.Source.world, sourceWorld] at hOrigPrep
  have hsfNone : witnessOrigSource.program.sourceFunction? "U8Byte::check" = none := by
    unfold Program.sourceFunction?
    have hsym : Instance.ofSymbol "U8Byte::check" = .ok ⟨"U8Byte::check", []⟩ :=
      ofSymbol_of_head_ne_dollar (by decide)
    rw [hsym]
    simp [Except.toOption, Generic.Program.findFunction?, witnessOrigSource,
      mkWitnessSourceProg, witnessLibToField, witnessFns, witnessHelperFn, witnessMainFn,
      qualified, moduleName]
  rw [hsfNone] at hOrigPrep; simp only [bind, Except.bind, witnessOrigSource] at hOrigPrep
  cases hlm : lookupMap witnessTables "U8Byte::check"
      ([.field (300 : GoldilocksF)] : List (SourceValue GoldilocksF)) with
  | error _ => rw [hlm] at hOrigPrep; cases hOrigPrep
  | ok val =>
    obtain ⟨map, key, hfm, _, _, hkey, hrow, _⟩ := Aiur.lookupMap_spec hlm
    simp only [Aiur.Program.findMap?, witnessTables, List.find?_cons, List.find?_nil] at hfm
    split at hfm
    · simp only [Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, witnessTables, Aiur.Program.findTable?,
        witnessU8ByteMap, witnessByteInputs, witnessByteUnits, List.find?_cons] at hrow
      have hmemIn : key ∈ (List.range 256).map
          (fun (b : Nat) => (Value.tuple [.field (b : GoldilocksF)] : Constant GoldilocksF)) :=
        (List.of_mem_zip hrow).1
      simp only [List.mem_map, List.mem_range] at hmemIn
      obtain ⟨b, hb, rfl⟩ := hmemIn
      have hbEq : (b : GoldilocksF) = (300 : GoldilocksF) := by
        simp only [Value.toConstant?, List.mapM, List.mapM.loop, bind, Option.bind,
          Functor.map, Option.map, pure, List.reverse_cons, List.reverse_nil, List.nil_append,
          Option.some.injEq, Value.tuple.injEq, List.cons.injEq, Value.field.injEq,
          and_true] at hkey
        exact hkey.symm
      have hlt1 : b < fieldBound64 := by unfold fieldBound64; omega
      have hlt2 : 300 < fieldBound64 := by unfold fieldBound64; omega
      have hnatEq : b = 300 := fieldCompatible64_goldilocks.natCast_inj hlt1 hlt2 hbEq
      omega
    · cases hfm

/-- **Vacuity Proof 2 (S5-07)**: Legacy `PartialEvalProof.WorldProvidesFns` is ALSO provably
`False` on this real Goldilocks `Source` because `SourceFunction.prepare` checks parameter types
(`Value.type (.tuple []) = .tuple [] ≠ .field`). -/
theorem legacy_worldProvidesFns_false_on_goldilocks :
    ¬ PartialEvalProof.WorldProvidesFns witnessOrigSource.world witnessFns := by
  intro hLegacy
  have hMain := hLegacy witnessMainFn (by simp [witnessFns]) [.tuple []] rfl
  simp only [Generic.Source.world, sourceWorld] at hMain
  have hsf : witnessOrigSource.program.sourceFunction? (qualified witnessMainFn.name) =
      some { types := [], params := [("a", .field)],
             body := qualifyExprF GoldilocksF witnessMainFn.body } := by
    have hfind : witnessOrigSource.program.findFunction? (qualified witnessMainFn.name) =
        some { name := qualified witnessMainFn.name
               params := witnessMainFn.params.map fun (n, t) => (n, qualifyTy t)
               result := qualifyTy witnessMainFn.result
               body := qualifyExprF GoldilocksF witnessMainFn.body
               isInline := witnessMainFn.isInline } := by
      simp [Generic.Program.findFunction?, witnessOrigSource, mkWitnessSourceProg,
        witnessLibToField, witnessFns, witnessHelperFn, witnessMainFn, qualified, moduleName]
    simpa [witnessMainFn, qualifyTy, Ty.subst, Ty.toCore] using
      sourceFunction?_of_findFunction_plain (by decide) hfind rfl
  rw [hsf] at hMain
  simp [SourceFunction.prepare, Value.type, Generic.wellFormed] at hMain

/-- **Concrete Compile-Time Goldilocks Non-Vacuity Witness (`partialEval_nonvacuous_goldilocks`)**:
constructively instantiates `partialEvalFns_backward_typed_N` on a REAL
`Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` containing BOTH:
- the real 256-row static lookup map `U8Byte::check`,
- the real typed library function `UInt8::to_field`, and
- `Prog::helper` + `Prog::main` genuinely simplified by `PartialEval`,

proving:
1. `PartialEval` genuinely modifies `Prog::main` (`helper(3) ↦ 13`),
2. `PrepareSameOnNonProgTyped` and `WorldProvidesFnsTyped` are constructively inhabited,
3. Both legacy predicates (`PrepareSameOnNonProg` and `WorldProvidesFns`) are provably `False`
   on this exact Goldilocks `Source` pair, and
4. Executing the optimized `Prog::main(5) = 18` lifts backward via `partialEvalFns_backward_typed_N`
   to an explicit depth-tracked execution `EvalFnN witnessOrigSource.world (peOutDepth witnessCfg.maxSpecDepth 0 1) (qualified "main") [.field 5] [] (.field 18) hOrig2`! -/
theorem partialEval_nonvacuous_goldilocks :
    (partialEvalFns witnessCfg witnessFns)[1]? ≠ some witnessMainFn ∧
    PrepareSameOnNonProgTyped witnessOptSource.world witnessOrigSource.world ∧
    WorldProvidesFnsTyped witnessOrigSource.world witnessFns ∧
    ¬ PartialEvalProof.PrepareSameOnNonProg witnessOptSource.world witnessOrigSource.world ∧
    ¬ PartialEvalProof.WorldProvidesFns witnessOrigSource.world witnessFns ∧
    ∃ hOrig2,
      EvalFnN witnessOrigSource.world (peOutDepth witnessCfg.maxSpecDepth 0 1)
        (qualified "main") [.field (5 : GoldilocksF)] [] (.field (18 : GoldilocksF)) hOrig2 := by
  have hNodup : (witnessFns.map (·.name)).Nodup := by decide
  have haux : SameAuxWorld witnessOptSource.world witnessOrigSource.world :=
    witness_sameAuxWorld (partialEvalFns witnessCfg witnessFns) witnessFns
      witnessTables witnessTables_typecheck
  have henumEq : witnessOptSource.program.enum? = witnessOrigSource.program.enum? :=
    (mkWitnessSourceProg_enum? _).trans (mkWitnessSourceProg_enum? _).symm
  have hOptHasOrigEnum :
      WorldHasFnsTyped witnessOrigSource.program.enum? witnessOptSource.world
        (partialEvalFns witnessCfg witnessFns) :=
    henumEq ▸ witness_worldHasFnsTyped
  have hfnClean : ∀ f ∈ witnessFns, isCleanExpr f.body = true := by
    intro f hf
    simp only [witnessFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have hfnScoped : ∀ f ∈ witnessFns, scopedExpr (f.params.map Prod.fst) f.body = true := by
    intro f hf
    simp only [witnessFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have hNoColon : ∀ f ∈ witnessFns, hasDoubleColon f.name.toList = false := by
    intro f hf
    simp only [witnessFns, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  have hTyped : WorldTypedCoreOk witnessOrigSource.program.enum? witnessOrigSource.world :=
    worldTypedCoreOk_of_source witnessOrigSource
  have hargsEq : ValEqList ([] : Heap GoldilocksF) ([] : Heap GoldilocksF)
      ([] : Heap GoldilocksF).length [.field (5 : GoldilocksF)] [.field (5 : GoldilocksF)] :=
    ValEqList.refl_of_pointerFree (by simp [Value.pointerFree])
  obtain ⟨rOrig, hOrig2, evOrig, hrEq⟩ :=
    partialEvalFns_backward_typed_N fieldCompatible64_goldilocks witnessCfg witnessFns
      hNodup haux hfnClean hfnScoped hNoColon
      witness_worldNoDollarCalls hOptHasOrigEnum witness_worldHasFnsOrig
      witness_worldProvidesFnsTyped hTyped
      witness_prepareSameOnNonProgTyped witness_prepareClosedOnProgTyped
      witness_libCoreSpec witness_progCoreWellTyped witness_arith56
      (nonBogusSymbol_qualified "main") hargsEq (fun _ h => by cases h) witness_eval_opt_main_5
  have hrId : (.field (18 : GoldilocksF) : SourceValue GoldilocksF) = rOrig :=
    ValEq.eq_of_pointerFree (by simp [Value.pointerFree]) hrEq
  subst hrId
  exact ⟨witnessMain_simplified,
    witness_prepareSameOnNonProgTyped,
    witness_worldProvidesFnsTyped,
    legacy_prepareSameOnNonProg_false_on_goldilocks,
    legacy_worldProvidesFns_false_on_goldilocks,
    ⟨hOrig2, evOrig⟩⟩

end GoldilocksWitness

/-! ## Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'IxCC.AiurBackend.Sq5PartialEvalNonVac.prepareSameOnNonProgTyped_of_sameSourceNonProg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepareSameOnNonProgTyped_of_sameSourceNonProg

/-- info: 'IxCC.AiurBackend.Sq5PartialEvalNonVac.worldProvidesFnsTyped_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms worldProvidesFnsTyped_of_source

/-- info: 'IxCC.AiurBackend.Sq5PartialEvalNonVac.partialEvalExpr_backward_typed_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalExpr_backward_typed_N

/-- info: 'IxCC.AiurBackend.Sq5PartialEvalNonVac.partialEvalFns_backward_typed_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalFns_backward_typed_N

/-- info: 'IxCC.AiurBackend.Sq5PartialEvalNonVac.partialEvalFns_backward_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalFns_backward_typed

/-- info: 'IxCC.AiurBackend.Sq5PartialEvalNonVac.partialEvalFnsPruned_backward_typed_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalFnsPruned_backward_typed_N

/-- info: 'IxCC.AiurBackend.Sq5PartialEvalNonVac.partialEvalFnsPruned_backward_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalFnsPruned_backward_typed

/-- info: 'IxCC.AiurBackend.Sq5PartialEvalNonVac.partialEval_entry_backward_typed_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEval_entry_backward_typed_N

/-- info: 'IxCC.AiurBackend.Sq5PartialEvalNonVac.partialEval_nonvacuous_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEval_nonvacuous_goldilocks

end IxCC.AiurBackend.Sq5PartialEvalNonVac
