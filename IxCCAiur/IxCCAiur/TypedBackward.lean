import IxCCAiur.TypedBackwardCore
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false

/-! # Typed Backward Simulation Main Proofs (`IxCCAiur.TypedBackward`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedBackward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env
  evalArgs lookupJ projVal boolVal evalRhs evalCall bindAll primResult natArgs)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk ArgOk ArgsOk ParamsOk
  PrimOk RhsOk CodeOk AltsOk OptOk Checked)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified objName bytesName objQName bytesQName
   objTy bytesTy funName entryName jpFunName localName entryParamName ctorNameOf
   allDistinct objCtorNames mk natE erasedE bytesE strE pN pC callE vE litE letE seqE
   matchE addE subE assertion trapE wordE qualifyName qualifyTy qualifyExpr qualifyPat
   qualifyExprF qualifyPatF isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   AllLocalLt qualifyName_obj ctorEntry?_sound ctorEntry?_complete ctorNameOf_inj_of_nodup
   localName_inj entryParamName_inj qualifyName_funName qualifyName_jpFunName qualifyName_entryName
   qualifyName_u64_from_field qualifyName_u64_to_field qualifyName_u64_and qualifyName_u64_or
   qualifyName_u64_xor)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.World
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs VR_N_inv VR_E_inv VR_S_inv VR_ctor_inv
   EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_construct_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_ptrEq_inv evalExprN_binary_inv evalArgsN_append_inv
   eval_bytesE eval_projE EvalCapArgs find?_eq_of_evalCapArgs eval_capNames
   firstPerKey_nil_find?)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets

open private isPeepholeU32Name_slowFunName tryFuseCall_eq_none_of_clean bindTVm_poly collectJpCaptures_poly isCleanNoU32_callE isPeepholeU32Name_funName mem_of_lookup_eq_some argIsW64Var_eq_false tFreshLocal_step_inv boolPairExpr_spec tTrapE_ok_inv filterMapM_pure_stateT bindTVm_mem markRep_step_inv forIn_markRep_step_inv tFreshJp_step_inv tFreshLocals_step_inv tEmitLifted_step_inv selectArm_append_inv_t matchListWith_replicate_wildcard_t matchListWith_projPats_gen smallLitNat?_eq_some selectArm_ctorArms_miss_t selectArm_ctorArms_ctor_t repOf_eq_enum_inv rhsOk_ctor_data_inv rhsOk_ctor_enum_inv paramsOk_eq_map ctorInfo?_of_ctorEntry? boolEnum?_sound boolNames_sound from IxCCAiur.TypedBackwardCore

section TypedEnvsDec

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Backward Simulation of `coerceE`, `tArgRaw`, `tArgE`, `tArgEs`, `wrapBool` -/

private theorem repOf_eq_data_valid {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {d : Nat} (h : repOf P cert feat s = .data d) :
    validData P cert d = true := by
  cases s with
  | data d' =>
    simp only [repOf] at h
    by_cases hv : validData P cert d' = true
    · simp only [hv, ↓reduceIte, Rep.data.injEq] at h
      exact h ▸ hv
    · simp [hv] at h
  | natLt b =>
    simp only [repOf] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | «enum» _ =>
    simp only [repOf] at h
    split at h <;> cases h
  | word w => cases w <;> cases h
  | _ => cases h

/-- Certified backward simulation for the demanded recursive data coercion helpers
`Prog::coerce_d<d>_to_obj` and `Prog::coerce_obj_to_d<d>`, proved simultaneously by
strong induction on `EvalExprN` call depth `dDepth` (supporting arbitrary recursive
and mutually recursive inductive types with zero depth cap). -/
private theorem eval_dataCoerce_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    (hdemDC : lp.demand.needDataCoerce = true) :
    ∀ (dDepth : Nat),
      (∀ (d : Nat) (w r : SourceValue F) (h h' : Heap F) (v : Fir.Val),
        validData P cert d = true →
        TVR P cert (scanFeatures P) h (.data d) v w →
        EvalFnN world dDepth (Lower.qualified (dataToObjFnName d)) [w] h r h' →
        TVR P cert (scanFeatures P) h' .obj v r ∧ Heap.Extends h h') ∧
      (∀ (d : Nat) (w r : SourceValue F) (h h' : Heap F) (v : Fir.Val),
        validData P cert d = true →
        TVR P cert (scanFeatures P) h .obj v w →
        CoerceTargetOk P cert (scanFeatures P) (.data d) v →
        EvalFnN world dDepth (Lower.qualified (objToDataFnName d)) [w] h r h' →
        TVR P cert (scanFeatures P) h' (.data d) v r ∧ Heap.Extends h h') := by
  intro dDepth
  induction dDepth using Nat.strongRecOn with
  | _ dDepth ih =>
    let cx : TCx := { P, cert, feat := scanFeatures P, sched }
    -- One-level field helper: `dataToObjFieldExpr`
    have hFieldToObj :
        ∀ (fr : Rep) (raw : Lower.Expr) (loc' : Environment F Nat)
          (hA hMid : Heap F) (wObj : SourceValue F) (v1 : Fir.Val),
          isNatCoreRep fr = true →
          (∀ d', fr = .data d' → validData P cert d' = true) →
          EvalExprN world dDepth [] loc' (qualifyExprF F (dataToObjFieldExpr cx fr raw)) hA wObj hMid →
          (∀ w1 hm1, EvalExprN world dDepth [] loc' (qualifyExprF F raw) hA w1 hm1 →
            TVR P cert (scanFeatures P) hm1 fr v1 w1 ∧ Heap.Extends hA hm1) →
          TVR P cert (scanFeatures P) hMid .obj v1 wObj ∧ Heap.Extends hA hMid := by
      intro fr raw loc' hA hMid wObj v1 hcore hvData evF hraw
      cases fr with
      | irr =>
        simp only [dataToObjFieldExpr, seqE, erasedE, mk, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyName_obj, Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
          List.map] at evF
        obtain ⟨w0, hm, evR, evEr⟩ := evalExprN_let_wildcard_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        obtain ⟨rfl, rfl⟩ := TVR_irr_inv htvr
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evEr
        cases hargs
        exact ⟨.obj .erased, ext1⟩
      | nat b =>
        simp only [dataToObjFieldExpr, natE, mk, qualifyExprF, qualifyExpr, qualifyName_obj,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
        cases hargs with | cons evR htl =>
        cases htl
        obtain ⟨htvr, ext1⟩ := hraw _ hMid evR
        obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv htvr
        exact ⟨.obj (.nat hn), ext1⟩
      | w8 =>
        simp only [dataToObjFieldExpr, natE, mk, qualifyExprF, qualifyExpr, qualifyName_obj,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
        cases hargs with | cons evR htl =>
        cases htl
        obtain ⟨htvr, ext1⟩ := hraw _ hMid evR
        obtain ⟨n, hn8, rfl, rfl⟩ := TVR_w8_inv htvr
        exact ⟨.obj (.nat (lt_trans hn8 (by decide))), ext1⟩
      | w16 =>
        simp only [dataToObjFieldExpr, natE, mk, qualifyExprF, qualifyExpr, qualifyName_obj,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
        cases hargs with | cons evR htl =>
        cases htl
        obtain ⟨htvr, ext1⟩ := hraw _ hMid evR
        obtain ⟨n, hn16, rfl, rfl⟩ := TVR_w16_inv htvr
        exact ⟨.obj (.nat (lt_trans hn16 (by decide))), ext1⟩
      | w32 | w64 => exact absurd hcore (by decide)
      | «enum» ind =>
        simp only [dataToObjFieldExpr, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        obtain ⟨_, c, idx, entry, _, _, hget, hkey, har, rfl, rfl⟩ := TVR_enum_inv htvr
        have hselInv : ∀ (ls : List CtorKey) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
            SourceSemantics.selectArm world [] hm (.construct (enumQName ind) (ctorNameOf idx c.key) [])
              ((ls.filterMap fun k =>
                (cx.ctorEntry? k).map fun (idx', entry') =>
                  (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx' entry'.key) [],
                    mk (ctorNameOf idx' entry'.key) [])).map
                fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
            bs = [] ∧ body = qualifyExprF F (mk (ctorNameOf idx c.key) []) := by
          intro ls; induction ls with
          | nil => intro _ _ hs; cases hs
          | cons k kt ihk =>
            intro bs body hs
            simp only [List.filterMap_cons] at hs
            cases hce : cx.ctorEntry? k with
            | none => simp only [hce, Option.map_none] at hs; exact ihk bs body hs
            | some ie =>
              rcases ie with ⟨idx', entry'⟩
              simp only [hce, Option.map_some, List.map_cons, SourceSemantics.selectArm,
                qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte,
                bne_self_eq_false, Bool.false_or, List.length_nil, Bool.or_false,
                bind, Except.bind, pure, Except.pure] at hs
              by_cases hnm : ctorNameOf idx c.key = ctorNameOf idx' entry'.key
              · have hbf : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = false :=
                  bne_eq_false_iff_eq.mpr hnm
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hs
                obtain ⟨rfl, rfl⟩ := hs
                exact ⟨rfl, by rw [← hnm]⟩
              · have hbt : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = true :=
                  bne_iff_ne.mpr hnm
                simp only [hbt, ↓reduceIte] at hs
                exact ihk bs body hs
        have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
            List.map
              ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
                fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
            List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
        rw [List.map_map, hmap'] at hsel
        obtain ⟨rfl, rfl⟩ := hselInv ((cx.cert.enum? ind).getD []) _ _ hsel
        simp only [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
          Aiur.Generic.Expr.map, List.map_nil] at evB
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
        cases hargs
        exact ⟨.obj (.ctor hget hkey (by simp [har]) .nil), ext1⟩
      | data d' =>
        simp only [dataToObjFieldExpr, callE, qualifyExprF, qualifyExpr, qualifyName_dataToObjFnName,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨d'Depth, w0, hm, hlt, evR, evCal⟩ := evalExprN_call1_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        obtain ⟨htvrObj, ext2⟩ := (ih d'Depth hlt).1 d' w0 wObj hm hMid v1 (hvData d' rfl) htvr evCal
        exact ⟨htvrObj, ext1.trans ext2⟩
      | obj =>
        simp only [dataToObjFieldExpr] at evF
        exact hraw wObj hMid evF
    -- One-level field helper: `objToDataFieldExpr`
    have hFieldToData :
        ∀ (fr : Rep) (raw : Lower.Expr) (loc' : Environment F Nat)
          (hA hMid : Heap F) (wOut : SourceValue F) (v1 : Fir.Val),
          isNatCoreRep fr = true →
          (∀ d', fr = .data d' → validData P cert d' = true) →
          CoerceTargetOk P cert (scanFeatures P) fr v1 →
          EvalExprN world dDepth [] loc' (qualifyExprF F (objToDataFieldExpr cx fr raw)) hA wOut hMid →
          (∀ w1 hm1, EvalExprN world dDepth [] loc' (qualifyExprF F raw) hA w1 hm1 →
            TVR P cert (scanFeatures P) hm1 .obj v1 w1 ∧ Heap.Extends hA hm1) →
          TVR P cert (scanFeatures P) hMid fr v1 wOut ∧ Heap.Extends hA hMid := by
      intro fr raw loc' hA hMid wOut v1 hcore hvData htok evF hraw
      cases fr with
      | irr =>
        simp only [objToDataFieldExpr, matchE, pC, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
          objTy, qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "E" || 0 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "E" || 0 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hcf0
            cases args with
            | cons _ _ => simp at hlen0
            | nil =>
              simp [matchListWith] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              have hvEq := VR_E_inv hvr
              subst hvEq
              obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv evB
              exact ⟨.irr, ext1⟩
      | nat b =>
        simp only [objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
          List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
            rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
            simp [matchListWith, matchPatternWith] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨n, hn, rfl, rfl⟩ := VR_N_inv hvr
            obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨_, rfl⟩ := hl
            exact ⟨.nat (htok.nat_bound hn), ext1⟩
      | w8 =>
        simp only [objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
          List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
            rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
            simp [matchListWith, matchPatternWith] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨n, _, rfl, rfl⟩ := VR_N_inv hvr
            obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨_, rfl⟩ := hl
            exact ⟨.w8 htok.w8_bound, ext1⟩
      | w16 =>
        simp only [objToDataFieldExpr, matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat,
          qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
          List.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        cases w0 with
        | field _ | tuple _ | ptr _ _ =>
          simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
            pure, Except.pure] at hsel
        | construct en cn args =>
          simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
            constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
            ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
          by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
          · simp [hcond] at hsel
          · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
              Bool.eq_false_iff.mpr hcond
            rw [hcf0] at hsel
            simp only [Bool.false_eq_true, ↓reduceIte] at hsel
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
            obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
            rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
            simp [matchListWith, matchPatternWith] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨n, _, rfl, rfl⟩ := VR_N_inv hvr
            obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hl
            obtain ⟨_, rfl⟩ := hl
            exact ⟨.w16 htok.w16_bound, ext1⟩
      | w32 | w64 => exact absurd hcore (by decide)
      | «enum» ind =>
        obtain ⟨ks, _, hE, _, _⟩ := htok.enum_inv
        simp only [objToDataFieldExpr, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evF
        obtain ⟨w0, hm, bs, body, evR, hsel, evB⟩ := evalExprN_match_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        have hvr := TVR_obj_inv htvr
        have hselInv : ∀ (ls : List CtorKey) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
            (∀ k ∈ ls, k ∈ ks) →
            SourceSemantics.selectArm world [] hm w0
              ((ls.filterMap fun k =>
                (cx.ctorEntry? k).map fun (idx', entry') =>
                  (pC (ctorNameOf idx' entry'.key) [],
                    Aiur.Generic.Expr.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) [])).map
                fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
            ∃ k idx' entry', k ∈ ks ∧ P.ctors[idx']? = some entry' ∧ entry'.key = k ∧
              w0 = .construct objQName (ctorNameOf idx' entry'.key) [] ∧
              bs = [] ∧
              body = qualifyExprF F (.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) []) := by
          intro ls; induction ls with
          | nil => intro _ _ _ hs; cases hs
          | cons k kt ihk =>
            intro bs body hsub hs
            simp only [List.filterMap_cons] at hs
            cases hce : cx.ctorEntry? k with
            | none =>
              simp only [hce, Option.map_none] at hs
              exact ihk bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
            | some ie =>
              rcases ie with ⟨idx', entry'⟩
              simp only [hce, Option.map_some, List.map_cons] at hs
              cases w0 with
              | field _ | tuple _ | ptr _ _ =>
                simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                  qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                  bind, Except.bind, pure, Except.pure] at hs
                exact ihk bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
              | construct en cn args =>
                simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                  qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                  constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                  List.isEmpty_nil, ↓reduceIte, List.length_nil, bind, Except.bind, pure,
                  Except.pure] at hs
                by_cases hcond : (en != objQName || cn != ctorNameOf idx' entry'.key || 0 != args.length) = true
                · simp only [hcond, ↓reduceIte] at hs
                  exact ihk bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
                · have hcf0 : (en != objQName || cn != ctorNameOf idx' entry'.key || 0 != args.length) = false :=
                    Bool.eq_false_iff.mpr hcond
                  rw [hcf0] at hs
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                  obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hcf0
                  cases args with
                  | cons _ _ => simp at hlen0
                  | nil =>
                    simp [matchListWith] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                    exact ⟨k, idx', entry', hsub k List.mem_cons_self, hget', hkey', rfl, rfl, rfl⟩
        have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
            List.map
              ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
                fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
            List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
        rw [List.map_map, hmap'] at hsel
        have hgetD : (cx.cert.enum? ind).getD [] = ks := by simp [cx, hE]
        rw [hgetD] at hsel
        obtain ⟨k, idx', entry', hkMem, hget', hkey', rfl, rfl, rfl⟩ :=
          hselInv ks _ _ (fun _ hx => hx) hsel
        obtain ⟨c, fs, rfl, hckey, hflen, hvrs⟩ := VR_ctor_inv hnd hget' hvr
        cases hvrs
        simp only [qualifyExprF, qualifyExpr, qualifyName_enumName, Option.map_some,
          Aiur.Generic.Expr.map, List.map_nil] at evB
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
        cases hargs
        have har0 : entry'.arity = 0 := by simpa using hflen.symm
        have hkeyEq : entry'.key = c.key := hckey.symm
        refine ⟨?_, ext1⟩
        rw [hkeyEq]
        exact .enumVal hE (by rw [← hkeyEq, hkey']; exact hkMem) hget' hkeyEq har0
      | data d' =>
        simp only [objToDataFieldExpr, callE, qualifyExprF, qualifyExpr, qualifyName_objToDataFnName,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at evF
        obtain ⟨d'Depth, w0, hm, hlt, evR, evCal⟩ := evalExprN_call1_inv evF
        obtain ⟨htvr, ext1⟩ := hraw w0 hm evR
        obtain ⟨htvrD, ext2⟩ :=
          (ih d'Depth hlt).2 d' w0 wOut hm hMid v1 (hvData d' rfl) htvr htok evCal
        exact ⟨htvrD, ext1.trans ext2⟩
      | obj =>
        simp only [objToDataFieldExpr] at evF
        exact hraw wOut hMid evF
    constructor
    · -- Part 1: `coerce_d<d>_to_obj`
      intro d w r h h' v hv htvr evFn
      have ⟨node, hscrutEq, hnode⟩ : ∃ node,
          (∀ w0 hm, EvalExprN world dDepth [] [("x", w)]
            (qualifyExprF F (if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.load (vE "x") else vE "x"))
            h w0 hm → w0 = node ∧ hm = h) ∧
          TVRDataNode P cert (scanFeatures P) h d v node := by
        rcases TVR_data_unbox htvr with ⟨hnp, hnd0⟩ | ⟨hp, addr, nd0, rfl, hatA, hnd0⟩
        · refine ⟨w, fun w0 hm evX => ?_, hnd0⟩
          dsimp only [cx] at evX
          simp only [hnp, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF, qualifyExpr,
            Aiur.Generic.Expr.map] at evX
          obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
          exact ⟨hlx.2.symm, rfl⟩
        · refine ⟨nd0, fun w0 hm evX => ?_, hnd0⟩
          dsimp only [cx] at evX
          simp only [hp, ↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX
          obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evX
          obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evV
          simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
          obtain ⟨_, rfl⟩ := hlx
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hndEq⟩ := hnd0
          have htyEq : nd0.type = .enum (dataQName d) := by rw [hndEq]; simp only [Value.type]
          simp [loadValue, hatA, htyEq] at hload
          exact ⟨hload.symm, rfl⟩
      obtain ⟨D, c, fl, idx, entry, fs, ws, hD, hcMem, hget, hkey, hflen, _, hfields, rfl, rfl⟩ :=
        hnode
      obtain ⟨_, evBody⟩ := evalFnN_plain_inv (lw.hasDataToObj hdemDC hD hv)
        (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_dataToObjFn cx d D) evFn
      simp only [List.zip_cons_cons, List.zip_nil_right] at evBody
      simp only [dataToObjFn, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evBody
      obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv evBody
      obtain ⟨rfl, hhm⟩ := hscrutEq w0 hm evX
      subst hm
      -- Invert `selectArm` over `D.ctors.filterMap`
      have harmsInv : ∀ (cs : List (CtorKey × List Shape)) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
          (∀ x ∈ cs, x ∈ D.ctors) →
          SourceSemantics.selectArm world [] h (.construct (dataQName d) (ctorNameOf idx c.key) ws)
            ((cs.filterMap fun (k, fl') =>
              (cx.ctorEntry? k).map fun (idx', entry') =>
                let nm := ctorNameOf idx' entry'.key
                let fvars := (List.range fl'.length).map localName
                let fieldExprs := (fl'.zip fvars).map fun (sh, fv) =>
                  let fr := cx.rep sh
                  let raw : Lower.Expr :=
                    if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.load (vE fv) else vE fv
                  Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)
                (Aiur.Generic.Pattern.construct (.named (dataName d) []) nm (fvars.map .bind),
                  mk nm fieldExprs)).map
              fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
          let fvars := (List.range fl.length).map localName
          let fes := (fl.zip fvars).map fun (sh, fv) =>
            let fr := cx.rep sh
            let raw : Lower.Expr :=
              if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.load (vE fv) else vE fv
            Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)
          bs = fvars.zip ws ∧ body = qualifyExprF F (mk (ctorNameOf idx c.key) fes) := by
        intro cs; induction cs with
        | nil => intro _ _ _ hs; cases hs
        | cons cf ct ihc =>
          intro bs body hsub hs
          rcases cf with ⟨k, fl'⟩
          simp only [List.filterMap_cons] at hs
          cases hce : cx.ctorEntry? k with
          | none =>
            simp only [hce, Option.map_none] at hs
            exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.map_some, List.map_cons] at hs
            set fvs := (List.range fl'.length).map localName
            have hpatMap :
                List.map (Aiur.Generic.Pattern.map Nat.cast)
                  (List.map qualifyPat (fvs.map Aiur.Generic.Pattern.bind)) =
                fvs.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F) := by
              induction fvs with
              | nil => rfl
              | cons _ _ _ => simp [qualifyPat, Aiur.Generic.Pattern.map]
            simp only [SourceSemantics.selectArm, qualifyPatF, qualifyPat, qualifyTy,
              qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
              List.map_nil, List.isEmpty_nil, ↓reduceIte, bne_self_eq_false, Bool.false_or,
              hpatMap, List.length_map, bind, Except.bind, pure, Except.pure] at hs
            by_cases hcond : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key || fvs.length != ws.length) = true
            · simp only [hcond, ↓reduceIte] at hs
              exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
            · have hcf0 : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key || fvs.length != ws.length) = false :=
                Bool.eq_false_iff.mpr hcond
              rw [hcf0] at hs
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
              obtain ⟨hnmEq, hlenEq⟩ := hcf0
              rw [matchListWith_attach_eq_t, matchListWith_binds fvs ws hlenEq.symm] at hs
              obtain ⟨rfl, rfl⟩ := hs
              obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
              have hnmEq' : ctorNameOf idx entry.key = ctorNameOf idx' entry'.key := by
                rwa [hkey]
              obtain ⟨rfl, hentryEq⟩ := ctorNameOf_inj_of_nodup hnd hget hget' hnmEq'
              subst hentryEq
              have hkEq : k = c.key := hkey'.symm.trans hkey
              subst hkEq
              have hflEq : fl' = fl := hwf d D hD c.key fl' fl (hsub (c.key, fl') List.mem_cons_self) hcMem
              subst hflEq
              exact ⟨rfl, by rw [hkey]⟩
      have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
          List.map
            ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
              fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
          List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
      rw [List.map_map, hmap'] at hsel
      obtain ⟨rfl, rfl⟩ := harmsInv D.ctors _ _ (fun _ hx => hx) hsel
      simp only [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
        Aiur.Generic.Expr.map, List.map_map] at evB
      obtain ⟨ps, hargsEv, rfl⟩ := evalExprN_construct_inv evB
      set fvars := (List.range fl.length).map localName
      have hwsLen : ws.length = fl.length := by
        have ⟨h1, h2⟩ := hfields.length_eq; omega
      have hfvNd : fvars.Nodup :=
        List.Nodup.map (fun _ _ heq => localName_inj heq) List.nodup_range
      have hcapWs : EvalCapArgs (fvars.zip ws ++ [("x", w)]) fvars ws :=
        EvalCapArgs.of_zip_nodup hfvNd (by simp [fvars, hwsLen])
      -- Evaluate field list back to `VRs`
      have hfieldEv :
          ∀ (fl' : List Shape) (fvs' : List String) (fs' : List Fir.Val) (ws' : List (SourceValue F))
            (loc' : Environment F Nat) (hA hB : Heap F) (ps' : List (SourceValue F)),
            (∀ sh ∈ fl', sh ∈ fl) →
            TVRDataFields P cert (scanFeatures P) hA d fl' fs' ws' →
            EvalCapArgs loc' fvs' ws' →
            EvalArgsN world dDepth [] loc'
              (((fl'.zip fvs').map fun (sh, fv) =>
                let fr := cx.rep sh
                let raw : Lower.Expr :=
                  if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.load (vE fv) else vE fv
                Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)).map (qualifyExprF F)) hA ps' hB →
            VRs P objQName bytesQName hB fs' ps' ∧ Heap.Extends hA hB := by
        intro fl'; induction fl' with
        | nil =>
          intro fvs' fs' ws' loc' hA hB ps' _ hdf hcap hargs
          cases hdf
          cases fvs' with
          | nil => cases hargs; exact ⟨.nil, Heap.Extends.refl _⟩
          | cons _ _ => exact False.elim hcap
        | cons sh sht ihf =>
          intro fvs' fs' ws' loc' hA hB ps' hsub hdf hcap hargs
          cases fvs' with
          | nil => cases hdf <;> exact False.elim hcap
          | cons fv fvt =>
            cases hcap_eq : ws' with
            | nil => rw [hcap_eq] at hdf; cases hdf
            | cons wRaw wRest =>
              rw [hcap_eq] at hdf hcap
              obtain ⟨hlocFv, hcapRest⟩ := hcap
              simp only [List.zip_cons_cons, List.map_cons] at hargs
              cases hargs with
              | cons evSt evRest =>
                rename_i p1 hMid psRest
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSt
                obtain ⟨wObj, hPre, evObj, rfl, rfl⟩ := evalExprN_store_inv evSt
                have hcoreSh : isNatCoreRep (cx.rep sh) = true :=
                  datasNatCoreReps_field hdatas hD hcMem (hsub sh List.mem_cons_self)
                have hvDataSh : ∀ d', cx.rep sh = .data d' → validData P cert d' = true :=
                  fun d' hrep => repOf_eq_data_valid hrep
                cases hdf with
                | consInline hnp htvr1 hdfRest =>
                  rename_i v1 vsRest
                  obtain ⟨htvrObj, extObj⟩ :=
                    hFieldToObj (cx.rep sh) _ loc' hA hPre wObj v1 hcoreSh hvDataSh evObj
                      (fun w1 hm1 evRaw => by
                        dsimp only [cx, TCx.rep] at evRaw
                        simp only [hnp, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF,
                          qualifyExpr, Aiur.Generic.Expr.map] at evRaw
                        obtain ⟨hl', rfl⟩ := evalExprN_var_inv evRaw
                        rw [hlocFv, Option.some.injEq, Prod.mk.injEq] at hl'
                        obtain ⟨_, rfl⟩ := hl'
                        exact ⟨htvr1, Heap.Extends.refl _⟩)
                  have hvr1 := TVR_obj_inv htvrObj
                  have extSt : Heap.Extends hA (hPre ++ [wObj]) :=
                    extObj.trans (Heap.Extends.append_right hPre [wObj])
                  obtain ⟨hvrsRest, extRest⟩ :=
                    ihf fvt vsRest wRest loc' (hPre ++ [wObj]) hB psRest
                      (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                      (hdfRest.extend extSt) hcapRest evRest
                  have htype : wObj.type = .enum objQName := hvr1.type_eq
                  have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
                  rw [htype]
                  exact ⟨.cons hatAddr (hvr1.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest,
                    extSt.trans extRest⟩
                | consPtr hp hatA htvr1 hdfRest =>
                  rename_i v1 vsRest addr1 wDeref
                  obtain ⟨htvrObj, extObj⟩ :=
                    hFieldToObj (cx.rep sh) _ loc' hA hPre wObj v1 hcoreSh hvDataSh evObj
                      (fun w1 hm1 evRaw => by
                        dsimp only [cx, TCx.rep] at evRaw
                        simp only [hp, ↓reduceIte, vE, qualifyExprF, qualifyExpr,
                          Aiur.Generic.Expr.map] at evRaw
                        obtain ⟨vp, evVar, hload⟩ := evalExprN_load_inv evRaw
                        obtain ⟨hl', rfl⟩ := evalExprN_var_inv evVar
                        rw [hlocFv, Option.some.injEq, Prod.mk.injEq] at hl'
                        obtain ⟨_, rfl⟩ := hl'
                        simp [loadValue, hatA] at hload
                        subst hload
                        exact ⟨htvr1, Heap.Extends.refl _⟩)
                  have hvr1 := TVR_obj_inv htvrObj
                  have extSt : Heap.Extends hA (hPre ++ [wObj]) :=
                    extObj.trans (Heap.Extends.append_right hPre [wObj])
                  obtain ⟨hvrsRest, extRest⟩ :=
                    ihf fvt vsRest wRest loc' (hPre ++ [wObj]) hB psRest
                      (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                      (hdfRest.extend extSt) hcapRest evRest
                  have htype : wObj.type = .enum objQName := hvr1.type_eq
                  have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
                  rw [htype]
                  exact ⟨.cons hatAddr (hvr1.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest,
                    extSt.trans extRest⟩
      have hargsEv' : EvalArgsN world dDepth []
          (fvars.zip ws ++ [("x", w)])
          (((fl.zip fvars).map fun (sh, fv) =>
            let fr := cx.rep sh
            let raw : Lower.Expr :=
              if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.load (vE fv) else vE fv
            Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)).map (qualifyExprF F)) h ps h' := by
        simpa only [List.map_map, qualifyExprF, Function.comp_def] using hargsEv
      obtain ⟨hvrs, ext2⟩ :=
        hfieldEv fl fvars fs ws _ h h' ps (fun _ hx => hx) hfields hcapWs hargsEv'
      exact ⟨.obj (.ctor hget hkey hflen hvrs), ext2⟩
    · -- Part 2: `coerce_obj_to_d<d>`
      intro d w r h h' v hv htvr htok evFn
      have hvr := TVR_obj_inv htvr
      obtain ⟨D, c', fl', fs', hD, hmemD', hvalsOk', hvEq⟩ := htok.data_inv
      obtain ⟨_, evBody⟩ := evalFnN_plain_inv (lw.hasObjToData hdemDC hD hv)
        (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_objToDataFn cx d D) evFn
      simp only [List.zip_cons_cons, List.zip_nil_right] at evBody
      simp only [objToDataFn, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evBody
      obtain ⟨w0, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv evBody
      obtain ⟨hlx, hhm⟩ := evalExprN_var_inv evX
      subst hm
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, rfl⟩ := hlx
      -- Invert `selectArm` over `D.ctors.filterMap`
      have harmsInv : ∀ (cs : List (CtorKey × List Shape)) (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
          (∀ x ∈ cs, x ∈ D.ctors) →
          SourceSemantics.selectArm world [] h w
            ((cs.filterMap fun (k, fl0) =>
              (cx.ctorEntry? k).map fun (idx', entry') =>
                let nm := ctorNameOf idx' entry'.key
                let fvars := (List.range fl0.length).map localName
                let fieldExprs := (fl0.zip fvars).map fun (sh, fv) =>
                  let fr := cx.rep sh
                  let typed : Lower.Expr := objToDataFieldExpr cx fr (.load (vE fv))
                  if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store typed else typed
                let node : Lower.Expr := Aiur.Generic.Expr.construct (dataName d) (some []) nm fieldExprs
                (pC nm (fvars.map .bind),
                  if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node)).map
              fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
          ∃ k fl0 idx' entry' ps,
            (k, fl0) ∈ D.ctors ∧ P.ctors[idx']? = some entry' ∧ entry'.key = k ∧
            w = .construct objQName (ctorNameOf idx' entry'.key) ps ∧
            ps.length = fl0.length ∧
            bs = ((List.range fl0.length).map localName).zip ps ∧
            body = qualifyExprF F (
              let node : Lower.Expr := .construct (dataName d) (some []) (ctorNameOf idx' entry'.key)
                ((fl0.zip ((List.range fl0.length).map localName)).map fun (sh, fv) =>
                  let fr := cx.rep sh
                  let typed : Lower.Expr := objToDataFieldExpr cx fr (.load (vE fv))
                  if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store typed else typed)
              if dataIsPtr cx.P cx.cert cx.feat d then Aiur.Generic.Expr.store node else node) := by
        intro cs; induction cs with
        | nil => intro _ _ _ hs; cases hs
        | cons cf ct ihc =>
          intro bs body hsub hs
          rcases cf with ⟨k, fl0⟩
          simp only [List.filterMap_cons] at hs
          cases hce : cx.ctorEntry? k with
          | none =>
            simp only [hce, Option.map_none] at hs
            exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.map_some, List.map_cons] at hs
            set fvs := (List.range fl0.length).map localName
            have hpatMap :
                List.map (Aiur.Generic.Pattern.map Nat.cast)
                  (List.map qualifyPat (fvs.map Aiur.Generic.Pattern.bind)) =
                fvs.map (Aiur.Generic.Pattern.bind : String → Aiur.Generic.Pattern F) := by
              induction fvs with
              | nil => rfl
              | cons _ _ _ => simp [qualifyPat, Aiur.Generic.Pattern.map]
            cases w with
            | field _ | tuple _ | ptr _ _ =>
              simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                bind, Except.bind, pure, Except.pure] at hs
              exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
            | construct en cn ps =>
              simp only [SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat, qualifyTy, objTy,
                qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith,
                constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                List.isEmpty_nil, ↓reduceIte, hpatMap, List.length_map,
                bind, Except.bind, pure, Except.pure] at hs
              by_cases hcond : (en != objQName || cn != ctorNameOf idx' entry'.key || fvs.length != ps.length) = true
              · simp only [hcond, ↓reduceIte] at hs
                exact ihc bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
              · have hcf0 : (en != objQName || cn != ctorNameOf idx' entry'.key || fvs.length != ps.length) = false :=
                  Bool.eq_false_iff.mpr hcond
                rw [hcf0] at hs
                simp only [Bool.false_eq_true, ↓reduceIte] at hs
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                obtain ⟨⟨rfl, rfl⟩, hlenEq⟩ := hcf0
                rw [matchListWith_attach_eq_t, matchListWith_binds fvs ps hlenEq.symm] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                exact ⟨k, fl0, idx', entry', ps, hsub (k, fl0) List.mem_cons_self, hget', hkey',
                  rfl, by simpa [fvs] using hlenEq.symm, rfl, rfl⟩
      have hmap' : ∀ (l : List (Lower.Pat × Lower.Expr)),
          List.map
            ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
              fun a => (qualifyPat a.1, qualifyExpr a.2)) l =
          List.map (fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) l := fun _ => rfl
      rw [List.map_map, hmap'] at hsel
      obtain ⟨k, fl, idx, entry, ps, hmemD, hget, hkey, hwEq, hpsLen, rfl, rfl⟩ :=
        harmsInv D.ctors _ _ (fun _ hx => hx) hsel
      subst hwEq
      obtain ⟨c, fs, hvEq2, hckey, hflen, hvrs⟩ := VR_ctor_inv hnd hget hvr
      subst hvEq2
      obtain ⟨hcEq, hfsEq⟩ := Fir.Val.ctor.inj hvEq
      subst c'; subst fs'
      have hck : c.key = k := hckey.trans hkey
      have hflEq : fl' = fl := hwf d D hD c.key fl' fl hmemD' (hck ▸ hmemD)
      subst fl'
      set fvars := (List.range fl.length).map localName
      have ⟨hPre, wsOut, hargsEv', hwrap⟩ : ∃ hPre wsOut,
          EvalArgsN world dDepth []
            (fvars.zip ps ++ [("x", .construct objQName (ctorNameOf idx entry.key) ps)])
            (((fl.zip fvars).map fun (sh, fv) =>
              let fr := cx.rep sh
              let typed : Lower.Expr := objToDataFieldExpr cx fr (.load (vE fv))
              if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store typed else typed).map (qualifyExprF F))
            h wsOut hPre ∧
          ((dataIsPtr P cert (scanFeatures P) d = false ∧ h' = hPre ∧
              r = .construct (dataQName d) (ctorNameOf idx entry.key) wsOut) ∨
           (dataIsPtr P cert (scanFeatures P) d = true ∧
              h' = hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) wsOut] ∧
              r = .ptr (.enum (dataQName d)) hPre.length)) := by
        cases hptr : dataIsPtr P cert (scanFeatures P) d with
        | false =>
          dsimp only [cx] at evB
          simp only [hptr, Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr,
            qualifyName_dataName, Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evB
          obtain ⟨wsOut, hargsEv, rfl⟩ := evalExprN_construct_inv evB
          exact ⟨h', wsOut, by simpa only [fvars, List.map_map, qualifyExprF, Function.comp_def] using hargsEv,
            Or.inl ⟨rfl, rfl, rfl⟩⟩
        | true =>
          dsimp only [cx] at evB
          simp only [hptr, ↓reduceIte, qualifyExprF, qualifyExpr, qualifyName_dataName,
            Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evB
          obtain ⟨wNode, hPre, evNode, rfl, rfl⟩ := evalExprN_store_inv evB
          obtain ⟨wsOut, hargsEv, rfl⟩ := evalExprN_construct_inv evNode
          exact ⟨hPre, wsOut, by simpa only [fvars, List.map_map, qualifyExprF, Function.comp_def] using hargsEv,
            Or.inr ⟨rfl, rfl, by simp only [Value.type]⟩⟩
      have hfvNd : fvars.Nodup :=
        List.Nodup.map (fun _ _ heq => localName_inj heq) List.nodup_range
      have hcapPs : EvalCapArgs (fvars.zip ps ++ [("x", .construct objQName (ctorNameOf idx entry.key) ps)]) fvars ps :=
        EvalCapArgs.of_zip_nodup hfvNd (by simp [fvars, hpsLen])
      -- Evaluate field list back to `TVRDataFields`
      have hfieldEv :
          ∀ (fl0 : List Shape) (fvs' : List String) (fs0 : List Fir.Val) (ps0 : List (SourceValue F))
            (loc' : Environment F Nat) (hA hB : Heap F) (ws0 : List (SourceValue F)),
            (∀ sh ∈ fl0, sh ∈ fl) →
            VRs P objQName bytesQName hA fs0 ps0 →
            Fir.Shape.ValsOk cert dummyEnc fl0 fs0 →
            EvalCapArgs loc' fvs' ps0 →
            EvalArgsN world dDepth [] loc'
              (((fl0.zip fvs').map fun (sh, fv) =>
                let fr := cx.rep sh
                let typed : Lower.Expr := objToDataFieldExpr cx fr (.load (vE fv))
                if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store typed else typed).map (qualifyExprF F))
              hA ws0 hB →
            TVRDataFields P cert (scanFeatures P) hB d fl0 fs0 ws0 ∧ Heap.Extends hA hB := by
        intro fl0; induction fl0 with
        | nil =>
          intro fvs' fs0 ps0 loc' hA hB ws0 _ hvrs0 hvok hcap hargs
          cases hvok; cases hvrs0
          cases fvs' with
          | nil => cases hargs; exact ⟨.nil, Heap.Extends.refl _⟩
          | cons _ _ => exact False.elim hcap
        | cons sh sht ihf =>
          intro fvs' fs0 ps0 loc' hA hB ws0 hsub hvrs0 hvok hcap hargs
          cases hvok with | @cons _ v1 _ vsRest hv1 hvRest =>
          cases hvrs0 with | @cons _ _ addr1 wObj1 psRest hatA hvr1 hvrsRest =>
          cases fvs' with
          | nil => exact False.elim hcap
          | cons fv fvt =>
            obtain ⟨hlocFv, hcapRest⟩ := hcap
            simp only [List.zip_cons_cons, List.map_cons] at hargs
            cases hargs with
            | cons ev1 evRest =>
              rename_i wOut1 hMid wsRest
              have hcoreSh : isNatCoreRep (cx.rep sh) = true :=
                datasNatCoreReps_field hdatas hD (hck ▸ hmemD) (hsub sh List.mem_cons_self)
              have hvDataSh : ∀ d', cx.rep sh = .data d' → validData P cert d' = true :=
                fun d' hrep => repOf_eq_data_valid hrep
              have hloadCb : ∀ w1 hm1,
                  EvalExprN world dDepth [] loc' (qualifyExprF F (.load (vE fv))) hA w1 hm1 →
                  TVR P cert (scanFeatures P) hm1 .obj v1 w1 ∧ Heap.Extends hA hm1 := by
                intro w1 hm1 evLd
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evLd
                obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evLd
                obtain ⟨hl', rfl⟩ := evalExprN_var_inv evV
                rw [hlocFv, Option.some.injEq, Prod.mk.injEq] at hl'
                obtain ⟨_, rfl⟩ := hl'
                have htyEq : wObj1.type = .enum objQName := hvr1.type_eq
                simp [loadValue, hatA, htyEq] at hload
                subst hload
                exact ⟨.obj hvr1, Heap.Extends.refl _⟩
              cases hp : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) with
              | false =>
                dsimp only [cx, TCx.rep] at ev1
                simp only [hp, Bool.false_eq_true, ↓reduceIte] at ev1
                obtain ⟨htvr1, ext1'⟩ :=
                  hFieldToData (cx.rep sh) (.load (vE fv)) loc' hA hMid wOut1 v1 hcoreSh hvDataSh
                    (CoerceTargetOk.of_valOk hv1) ev1 hloadCb
                obtain ⟨hdfRest, extRest⟩ :=
                  ihf fvt vsRest psRest loc' hMid hB wsRest
                    (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                    (hvrsRest.extend ext1') hvRest hcapRest evRest
                exact ⟨.consInline hp (htvr1.extend extRest) hdfRest, ext1'.trans extRest⟩
              | true =>
                dsimp only [cx, TCx.rep] at ev1
                simp only [hp, ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1
                obtain ⟨wTyped, hPre, evTy, rfl, rfl⟩ := evalExprN_store_inv ev1
                obtain ⟨htvr1, ext1'⟩ :=
                  hFieldToData (cx.rep sh) (.load (vE fv)) loc' hA hPre wTyped v1 hcoreSh hvDataSh
                    (CoerceTargetOk.of_valOk hv1) evTy hloadCb
                have extSt : Heap.Extends hA (hPre ++ [wTyped]) :=
                  ext1'.trans (Heap.Extends.append_right hPre [wTyped])
                obtain ⟨hdfRest, extRest⟩ :=
                  ihf fvt vsRest psRest loc' (hPre ++ [wTyped]) hB wsRest
                    (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                    (hvrsRest.extend extSt) hvRest hcapRest evRest
                have hatAddr : hB[hPre.length]? = some wTyped := extRest.getElem?_eq (by simp)
                exact ⟨.consPtr hp hatAddr
                  (htvr1.extend ((Heap.Extends.append_right hPre [wTyped]).trans extRest)) hdfRest,
                  extSt.trans extRest⟩
      obtain ⟨hdf, ext2⟩ :=
        hfieldEv fl fvars fs ps _ h hPre wsOut (fun _ hx => hx) hvrs hvalsOk' hcapPs hargsEv'
      have hflLen : fl.length = entry.arity := by
        have := hvrs.length_eq; omega
      rcases hwrap with ⟨hnp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩
      · refine ⟨?_, ext2⟩
        rw [hkey, ← hck]
        exact .dataVal hnp hD (hck ▸ hmemD) hget (hkey.trans hck.symm) hflen hflLen hdf
      · have extSt : Heap.Extends hPre (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) wsOut]) :=
          Heap.Extends.append_right hPre _
        have hat : (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) wsOut])[hPre.length]? =
            some (.construct (dataQName d) (ctorNameOf idx entry.key) wsOut) := by simp
        refine ⟨?_, ext2.trans extSt⟩
        exact .dataPtrVal hp (by rw [hck, ← hkey]; exact hat) hD (hck ▸ hmemD)
          hget (hkey.trans hck.symm) hflen hflLen (hdf.extend extSt)

theorem eval_coerceE_ext {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (_hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fromR toR : Rep} {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hco : coerceE { P, cert, feat := scanFeatures P, sched } fromR toR e st = .ok (res, st'))
    (hcf : isNatCoreRep fromR = true) (hct : isNatCoreRep toR = true)
    (hdem : DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      Heap.Extends hm h' →
      ∃ v, Q v ∧ TVR P cert (scanFeatures P) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → CoerceTargetOk P cert (scanFeatures P) toR v) :
    ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' toR v r ∧ Heap.Extends h h' := by
  let cx : TCx := { P, cert, feat := scanFeatures P, sched }
  unfold coerceE at hco
  by_cases heq : (fromR == toR) = true
  · simp only [heq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco
    have hfrEq : fromR = toR := beq_iff_eq.mp heq
    subst hfrEq
    exact he r h' ev (Heap.Extends.refl h')
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hco
    -- Abstract private helpers `tLift`, `tFreshLocal`, `tMark` inside `coerceEAux 0`.
    have go : ∀ (fromR toR : Rep)
        {fL : {α : Type} → Except String α → TLowerM α}
        {fF : TLowerM String} {fM : (Demand → Demand) → TLowerM Unit},
        (match fromR, toR with
        | .nat a, .nat b => (if a ≤ b then pure e else pure e : TLowerM Lower.Expr)
        | .w8, .nat _ | .w8, .w16 => pure e
        | .w16, .nat _ => pure e
        | .nat a, .w8 =>
          if a ≤ 256 then pure e
          else do
            fM fun d => { d with needCheckU56 := true }
            let tmp ← fF
            return letE tmp e (seqE (callE "check_u8" [vE tmp]) (vE tmp))
        | .nat a, .w16 =>
          if a ≤ 65536 then pure e
          else do
            fM fun d => { d with needCheckU16 := true }
            let tmp ← fF
            return letE tmp e (seqE (callE "check_u16" [vE tmp]) (vE tmp))
        | .nat _, .w32 | .w8, .w32 | .w16, .w32 => do
          fM fun d => { d with needU32OfField := true }
          return callE "u32_of_field" [e]
        | .w32, .nat _ | .w32, .w8 | .w32, .w16 =>
          pure (callE "UInt32::compact_field" [callE "UInt32::compact" [e]])
        | .nat _, .w64 | .w8, .w64 | .w16, .w64 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::from_field" [e]
        | .w64, .nat _ | .w64, .w8 | .w64, .w16 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::to_field" [e]
        | .w32, .w64 => do
          fM fun d => { d with needU64Bitwise := true }
          return callE "UInt64::from_field" [callE "UInt32::compact_field" [callE "UInt32::compact" [e]]]
        | .w64, .w32 => do
          fM fun d => { d with needU64Bitwise := true }
          let tmp ← fF
          return letE tmp e <| callE "UInt32::from_bytes"
            [.array [.index (vE tmp) 0, .index (vE tmp) 1, .index (vE tmp) 2, .index (vE tmp) 3]]
        | .irr, .obj => do fM fun d => { d with needObj := true }; return seqE e erasedE
        | .nat _, .obj | .w8, .obj | .w16, .obj => do
          fM fun d => { d with needObj := true }; return natE e
        | .w32, .obj => do
          fM fun d => { d with needObj := true }
          return natE (callE "UInt32::compact_field" [callE "UInt32::compact" [e]])
        | .w64, .obj => do
          fM fun d => { d with needObj := true, needU64Bitwise := true }
          return natE (callE "UInt64::to_field" [e])
        | .enum ind, .obj => do
          fM fun d => { d with needObj := true }
          let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
          let arms ← ks.mapM fun k => do
            let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce enum: missing ctor")
            let nm := ctorNameOf idx entry.key
            return (Aiur.Generic.Pattern.construct (.named (enumName ind) []) nm [], mk nm [])
          return matchE e arms
        | .data d, .obj =>
          if validData cx.P cx.cert d then do
            fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || datasHasW32 cx }
            return callE (dataToObjFnName d) [e]
          else fL (throw s!"coerce: invalid data {d}")
        | .obj, .irr => do
          fM fun d => { d with needObj := true }; return matchE e [(pC "E" [], .tuple [])]
        | .obj, .nat _ | .obj, .w8 | .obj, .w16 => do
          fM fun d => { d with needObj := true }
          let tmp ← fF; return matchE e [(pN (.bind tmp), vE tmp)]
        | .obj, .w32 => do
          fM fun d => { d with needObj := true, needU32OfField := true }
          let tmp ← fF; return matchE e [(pN (.bind tmp), callE "u32_of_field" [vE tmp])]
        | .obj, .w64 => do
          fM fun d => { d with needObj := true, needU64Bitwise := true }
          let tmp ← fF; return matchE e [(pN (.bind tmp), callE "UInt64::from_field" [vE tmp])]
        | .obj, .enum ind => do
          fM fun d => { d with needObj := true }
          let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
          let arms ← ks.mapM fun k => do
            let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce obj→enum: missing ctor")
            let nm := ctorNameOf idx entry.key
            return (pC nm [], Aiur.Generic.Expr.construct (enumName ind) (some []) nm [])
          return matchE e arms
        | .obj, .data d =>
          if validData cx.P cx.cert d then do
            fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || datasHasW32 cx }
            return callE (objToDataFnName d) [e]
          else fL (throw s!"coerce: invalid data {d}")
        | _, _ => fL (throw s!"unsupported coercion from {reprStr fromR} to {reprStr toR}")) st = .ok (res, st') →
        (∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error err => .error err) →
        (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
        (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
        isNatCoreRep fromR = true →
        isNatCoreRep toR = true →
        (∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
          Heap.Extends hm h' →
          ∃ v, Q v ∧ TVR P cert (scanFeatures P) hm fromR v w0 ∧ Heap.Extends h hm) →
        (∀ v, Q v → CoerceTargetOk P cert (scanFeatures P) toR v) →
        ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' toR v r ∧ Heap.Extends h h' := by
        intro fromR toR fL fF fM h0 hfL hfF hfM hcf hct he hTarget
        cases fromR <;> cases toR
        all_goals try exact absurd hcf (by decide)
        all_goals try exact absurd hct (by decide)
        all_goals try (simp [hfL, throw, throwThe, MonadExceptOf.throw] at h0; done)
        · -- .irr, .obj
          simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [seqE, erasedE, mk, qualifyExprF, qualifyExpr, qualifyPat, qualifyName_obj,
            Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, evE, evEr⟩ := evalExprN_let_wildcard_inv ev
          obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evEr.heap_extends
          obtain ⟨rfl, rfl⟩ := TVR_irr_inv htvr
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evEr
          cases hargs
          exact ⟨.erased, hvQ, .obj .erased, ext1⟩
        · -- .nat a, .nat b
          rename_i a b
          have hres : res = e := by
            by_cases hab : a ≤ b <;>
              (simp only [hab, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at h0; exact h0.1.symm)
          subst hres
          obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev (Heap.Extends.refl h')
          obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv htvr
          exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext⟩
        · -- .nat a, .w8
          rename_i a
          by_cases ha : a ≤ 256
          · simp only [ha, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev (Heap.Extends.refl h')
            obtain ⟨n, hsm, _, rfl, rfl⟩ := TVR_nat_inv htvr
            exact ⟨.lit (.nat n), hvQ, .w8 (by omega), ext⟩
          · simp only [ha, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
              hfM, hfF, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyName_check_u8, Option.map_some, Aiur.Generic.Expr.map,
              Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, evE, evBody⟩ := evalExprN_let_bind_inv ev
            obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evBody.heap_extends
            obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv htvr
            obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evBody
            obtain ⟨_, v1, hm1, _, ev1, hcal⟩ := evalExprN_call1_inv evChk
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            have hneed56 : lp.demand.needCheckU56 = true := hdem.needCheckU56 rfl
            have hneNone : lp.tier ≠ .none :=
              tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneed56])
            obtain ⟨_, rfl, b, hb, hbEq⟩ :=
              eval_check_u8 (lw.byteCheck hneNone) (lw.hasCheckU8 (Or.inl hneed56)) hcal.toEvalFn
            have hnb : n = b := fc.natCast_inj56 hn (by unfold natLimit; omega) (Value.field.inj hbEq)
            subst hnb
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            exact ⟨.lit (.nat n), hvQ, .w8 (by omega), ext1⟩
        · -- .nat a, .w16
          rename_i a
          by_cases ha : a ≤ 65536
          · simp only [ha, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev (Heap.Extends.refl h')
            obtain ⟨n, hsm, _, rfl, rfl⟩ := TVR_nat_inv htvr
            exact ⟨.lit (.nat n), hvQ, .w16 (by omega), ext⟩
          · simp only [ha, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
              hfM, hfF, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyName_check_u16, Option.map_some, Aiur.Generic.Expr.map,
              Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨w0, hm, evE, evBody⟩ := evalExprN_let_bind_inv ev
            obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evBody.heap_extends
            obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv htvr
            obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evBody
            obtain ⟨_, v1, hm1, _, ev1, hcal⟩ := evalExprN_call1_inv evChk
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv ev1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            have hneed16 : lp.demand.needCheckU16 = true := hdem.needCheckU16 rfl
            have hneNone : lp.tier ≠ .none :=
              tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneed16])
            obtain ⟨_, rfl, b, hb, hbEq⟩ :=
              eval_check_u16 (lw.byteCheck hneNone) (lw.hasCheckU16 hneed16) hcal.toEvalFn
            have hnb : n = b := fc.natCast_inj56 hn (by unfold natLimit; omega) (Value.field.inj hbEq)
            subst hnb
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            exact ⟨.lit (.nat n), hvQ, .w16 (by omega), ext1⟩
        · -- .nat a, .obj
          simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [natE, mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
          cases hargs with | cons evE htl =>
          cases htl
          obtain ⟨v, hvQ, htvr, ext1⟩ := he _ h' evE (Heap.Extends.refl h')
          obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv htvr
          exact ⟨.lit (.nat n), hvQ, .obj (.nat hn), ext1⟩
        · -- .w8, .nat b
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev (Heap.Extends.refl h')
          obtain ⟨n, hn8, rfl, rfl⟩ := TVR_w8_inv htvr
          exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound (lt_trans hn8 (by decide))), ext⟩
        · -- .w8, .w16
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev (Heap.Extends.refl h')
          obtain ⟨n, hn8, rfl, rfl⟩ := TVR_w8_inv htvr
          exact ⟨.lit (.nat n), hvQ, .w16 (by omega), ext⟩
        · -- .w8, .obj
          simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [natE, mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
          cases hargs with | cons evE htl =>
          cases htl
          obtain ⟨v, hvQ, htvr, ext1⟩ := he _ h' evE (Heap.Extends.refl h')
          obtain ⟨n, hn8, rfl, rfl⟩ := TVR_w8_inv htvr
          exact ⟨.lit (.nat n), hvQ, .obj (.nat (lt_trans hn8 (by decide))), ext1⟩
        · -- .w16, .nat b
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          obtain ⟨v, hvQ, htvr, ext⟩ := he r h' ev (Heap.Extends.refl h')
          obtain ⟨n, hn16, rfl, rfl⟩ := TVR_w16_inv htvr
          exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound (lt_trans hn16 (by decide))), ext⟩
        · -- .w16, .obj
          simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [natE, mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
            Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
          cases hargs with | cons evE htl =>
          cases htl
          obtain ⟨v, hvQ, htvr, ext1⟩ := he _ h' evE (Heap.Extends.refl h')
          obtain ⟨n, hn16, rfl, rfl⟩ := TVR_w16_inv htvr
          exact ⟨.lit (.nat n), hvQ, .obj (.nat (lt_trans hn16 (by decide))), ext1⟩
        · -- .enum ind, .obj
          rename_i ind
          obtain ⟨s1, _, _, h0⟩ := tMark_step_inv h0 hfM
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          cases hE : cx.cert.enum? ind with
          | none => simp [hE, hfL, throw, throwThe, MonadExceptOf.throw] at h0
          | some ks =>
            simp only [hE] at h0
            obtain ⟨arms, s2, hmap, h0⟩ := tBind_step_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
            obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evB.heap_extends
            obtain ⟨ks', c, idx, entry, hE', hmem', hget, hkey, har, rfl, rfl⟩ := TVR_enum_inv htvr
            have hselInv : ∀ (ls : List CtorKey) (sA sB : TState) (as_ : List (Lower.Pat × Lower.Expr))
                (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
                (ls.mapM (m := TLowerM) fun k =>
                  match cx.ctorEntry? k with
                  | some (idx', entry') =>
                    StateT.pure (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx' entry'.key) [],
                      mk (ctorNameOf idx' entry'.key) [])
                  | _ => fL (Except.error "coerce enum: missing ctor")) sA = .ok (as_, sB) →
                SourceSemantics.selectArm world [] hm (.construct (enumQName ind) (ctorNameOf idx c.key) [])
                  (as_.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
                bs = [] ∧ body = qualifyExprF F (mk (ctorNameOf idx c.key) []) := by
              intro ls; induction ls with
              | nil =>
                intro sA sB as_ bs body hm0 hs
                simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hm0
                obtain ⟨rfl, rfl⟩ := hm0; cases hs
              | cons k kt ihk =>
                intro sA sB as_ bs body hm0 hs
                rw [List.mapM_cons] at hm0
                obtain ⟨arm1, sa, h1, hm0⟩ := tBind_step_inv hm0
                obtain ⟨at_, sb, htl, hm0⟩ := tBind_step_inv hm0
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
                obtain ⟨rfl, rfl⟩ := hm0
                cases hce : cx.ctorEntry? k with
                | none => simp [hce, hfL] at h1
                | some ie =>
                  rcases ie with ⟨idx', entry'⟩
                  simp only [hce, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                  obtain ⟨rfl, rfl⟩ := h1
                  simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                    qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                    List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, bne_self_eq_false,
                    Bool.false_or, Bool.or_false, bind, Except.bind, pure, Except.pure] at hs
                  by_cases hnm : ctorNameOf idx c.key = ctorNameOf idx' entry'.key
                  · have hbf : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = false :=
                      by simp [hnm]
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    exact ⟨rfl, by rw [hnm]⟩
                  · have hbt : (ctorNameOf idx c.key != ctorNameOf idx' entry'.key) = true :=
                      bne_iff_ne.mpr hnm
                    simp only [hbt, ↓reduceIte] at hs
                    exact ihk sA sb at_ bs body htl hs
            have hmap' : List.map
                ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
                  fun a => (qualifyPat a.1, qualifyExpr a.2)) arms =
                arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2) := rfl
            rw [List.map_map, hmap'] at hsel
            obtain ⟨rfl, rfl⟩ := hselInv ks s1 s2 arms _ _ hmap hsel
            simp only [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
              Aiur.Generic.Expr.map, List.map_nil] at evB
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
            cases hargs
            exact ⟨.ctor c [], hvQ, .obj (.ctor hget hkey (by simp [har]) .nil), ext1⟩
        · -- .data d, .obj
          rename_i d
          by_cases hv : validData cx.P cx.cert d = true
          · simp only [hv, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.bind,
              Except.pure, hfM, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            have hdemDC : lp.demand.needDataCoerce = true := hdem.needDataCoerce rfl
            simp only [callE, qualifyExprF, qualifyExpr, qualifyName_dataToObjFnName,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨d', w0, hm, _, evE, evCal⟩ := evalExprN_call1_inv ev
            obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evCal.heap_extends
            obtain ⟨htvrObj, ext2⟩ :=
              (eval_dataCoerce_sound_N lw hwf hnd hdatas hdemDC d').1 d w0 r hm h' v hv htvr evCal
            exact ⟨v, hvQ, htvrObj, ext1.trans ext2⟩
          · have hvf : validData cx.P cx.cert d = false := Bool.eq_false_iff.mpr hv
            simp [hvf, hfL, throw, throwThe, MonadExceptOf.throw] at h0
        · -- .obj, .irr
          simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [matchE, pC, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
            qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evB.heap_extends
          have hvr := TVR_obj_inv htvr
          cases w0 with
          | field _ | tuple _ | ptr _ _ =>
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
              pure, Except.pure] at hsel
          | construct en cn args =>
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
              ↓reduceIte, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
            by_cases hcond : (en != objQName || cn != "E" || 0 != args.length) = true
            · simp [hcond] at hsel
            · have hcf0 : (en != objQName || cn != "E" || 0 != args.length) = false :=
                Bool.eq_false_iff.mpr hcond
              rw [hcf0] at hsel
              simp only [Bool.false_eq_true, ↓reduceIte] at hsel
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
              obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hcf0
              cases args with
              | cons _ _ => simp at hlen0
              | nil =>
                simp [matchListWith] at hsel
                obtain ⟨rfl, rfl⟩ := hsel
                have hvEq := VR_E_inv hvr
                subst hvEq
                obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv evB
                exact ⟨.erased, hvQ, .irr, ext1⟩
        · -- .obj, .nat b
          simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
            qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evB.heap_extends
          have hvr := TVR_obj_inv htvr
          cases w0 with
          | field _ | tuple _ | ptr _ _ =>
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
              pure, Except.pure] at hsel
          | construct en cn args =>
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
              ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
            by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
            · simp [hcond] at hsel
            · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
                Bool.eq_false_iff.mpr hcond
              rw [hcf0] at hsel
              simp only [Bool.false_eq_true, ↓reduceIte] at hsel
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
              obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
              rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
              simp [matchListWith, matchPatternWith] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨n, hn, rfl, rfl⟩ := VR_N_inv hvr
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
              simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
                Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              exact ⟨.lit (.nat n), hvQ, .nat ((hTarget _ hvQ).nat_bound hn), ext1⟩
        · -- .obj, .w8
          simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
            qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evB.heap_extends
          have hvr := TVR_obj_inv htvr
          cases w0 with
          | field _ | tuple _ | ptr _ _ =>
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
              pure, Except.pure] at hsel
          | construct en cn args =>
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
              ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
            by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
            · simp [hcond] at hsel
            · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
                Bool.eq_false_iff.mpr hcond
              rw [hcf0] at hsel
              simp only [Bool.false_eq_true, ↓reduceIte] at hsel
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
              obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
              rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
              simp [matchListWith, matchPatternWith] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨n, _, rfl, rfl⟩ := VR_N_inv hvr
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
              simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
                Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              exact ⟨.lit (.nat n), hvQ, .w8 ((hTarget _ hvQ).w8_bound), ext1⟩
        · -- .obj, .w16
          simp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hfM, hfF,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          simp only [matchE, pN, vE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, objTy,
            qualifyName_obj, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
          obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
          obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evB.heap_extends
          have hvr := TVR_obj_inv htvr
          cases w0 with
          | field _ | tuple _ | ptr _ _ =>
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, bind, Except.bind,
              pure, Except.pure] at hsel
          | construct en cn args =>
            simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
              constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil, List.isEmpty_nil,
              ↓reduceIte, List.length_cons, List.length_nil, bind, Except.bind, pure, Except.pure] at hsel
            by_cases hcond : (en != objQName || cn != "N" || 1 != args.length) = true
            · simp [hcond] at hsel
            · have hcf0 : (en != objQName || cn != "N" || 1 != args.length) = false :=
                Bool.eq_false_iff.mpr hcond
              rw [hcf0] at hsel
              simp only [Bool.false_eq_true, ↓reduceIte] at hsel
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
              obtain ⟨⟨rfl, rfl⟩, hlen1⟩ := hcf0
              rcases args with _ | ⟨x, _ | _⟩ <;> try (simp at hlen1)
              simp [matchListWith, matchPatternWith] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨n, _, rfl, rfl⟩ := VR_N_inv hvr
              obtain ⟨hl, rfl⟩ := evalExprN_var_inv evB
              simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
                Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨_, rfl⟩ := hl
              exact ⟨.lit (.nat n), hvQ, .w16 ((hTarget _ hvQ).w16_bound), ext1⟩
        · -- .obj, .enum ind
          rename_i ind
          obtain ⟨s1, _, _, h0⟩ := tMark_step_inv h0 hfM
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          cases hE : cx.cert.enum? ind with
          | none => simp [hE, hfL, throw, throwThe, MonadExceptOf.throw] at h0
          | some ks =>
            simp only [hE] at h0
            obtain ⟨arms, s2, hmap, h0⟩ := tBind_step_inv h0
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
            obtain ⟨w0, hm, bs, body, evE, hsel, evB⟩ := evalExprN_match_inv ev
            obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evB.heap_extends
            have hvr := TVR_obj_inv htvr
            have hselInv : ∀ (ls : List CtorKey) (sA sB : TState) (as_ : List (Lower.Pat × Lower.Expr))
                (bs : Environment F Nat) (body : Aiur.Generic.Expr F),
                (∀ k ∈ ls, k ∈ ks) →
                (ls.mapM (m := TLowerM) fun k =>
                  match cx.ctorEntry? k with
                  | some (idx', entry') =>
                    StateT.pure (pC (ctorNameOf idx' entry'.key) [],
                      Aiur.Generic.Expr.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) [])
                  | _ => fL (Except.error "coerce obj→enum: missing ctor")) sA = .ok (as_, sB) →
                SourceSemantics.selectArm world [] hm w0
                  (as_.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
                ∃ k idx' entry', k ∈ ks ∧ P.ctors[idx']? = some entry' ∧ entry'.key = k ∧
                  w0 = .construct objQName (ctorNameOf idx' entry'.key) [] ∧
                  bs = [] ∧
                  body = qualifyExprF F (.construct (enumName ind) (some []) (ctorNameOf idx' entry'.key) []) := by
              intro ls; induction ls with
              | nil =>
                intro sA sB as_ bs body _ hm0 hs
                simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hm0
                obtain ⟨rfl, rfl⟩ := hm0; cases hs
              | cons k kt ihk =>
                intro sA sB as_ bs body hsub hm0 hs
                rw [List.mapM_cons] at hm0
                obtain ⟨arm1, sa, h1, hm0⟩ := tBind_step_inv hm0
                obtain ⟨at_, sb, htl, hm0⟩ := tBind_step_inv hm0
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
                obtain ⟨rfl, rfl⟩ := hm0
                cases hce : cx.ctorEntry? k with
                | none => simp [hce, hfL] at h1
                | some ie =>
                  rcases ie with ⟨idx', entry'⟩
                  simp only [hce, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                  obtain ⟨rfl, rfl⟩ := h1
                  cases w0 with
                  | field _ | tuple _ | ptr _ _ =>
                    simp only [List.map_cons, SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat,
                      qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, bind, Except.bind, pure, Except.pure] at hs
                    exact ihk sA sb at_ bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) htl hs
                  | construct en cn args =>
                    simp only [List.map_cons, SourceSemantics.selectArm, pC, qualifyPatF, qualifyPat,
                      qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
                      matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                      List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil,
                      bind, Except.bind, pure, Except.pure] at hs
                    by_cases hcond : (en != objQName || cn != ctorNameOf idx' entry'.key || 0 != args.length) = true
                    · simp only [hcond, ↓reduceIte] at hs
                      exact ihk sA sb at_ bs body (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) htl hs
                    · have hcf0 : (en != objQName || cn != ctorNameOf idx' entry'.key || 0 != args.length) = false :=
                        Bool.eq_false_iff.mpr hcond
                      rw [hcf0] at hs
                      simp only [Bool.false_eq_true, ↓reduceIte] at hs
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                      obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hcf0
                      cases args with
                      | cons _ _ => simp at hlen0
                      | nil =>
                        simp [matchListWith] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
                        exact ⟨k, idx', entry', hsub k List.mem_cons_self, hget', hkey', rfl, rfl, rfl⟩
            have hmap' : List.map
                ((fun a => (Aiur.Generic.Pattern.map Nat.cast a.1, Aiur.Generic.Expr.map Nat.cast a.2)) ∘
                  fun a => (qualifyPat a.1, qualifyExpr a.2)) arms =
                arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2) := rfl
            rw [List.map_map, hmap'] at hsel
            obtain ⟨k, idx', entry', hkMem, hget', hkey', rfl, rfl, rfl⟩ :=
              hselInv ks s1 s2 arms _ _ (fun _ hx => hx) hmap hsel
            obtain ⟨c, fs, rfl, hckey, hflen, hvrs⟩ := VR_ctor_inv hnd hget' hvr
            cases hvrs
            simp only [qualifyExprF, qualifyExpr, qualifyName_enumName, Option.map_some,
              Aiur.Generic.Expr.map, List.map_nil] at evB
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evB
            cases hargs
            have har0 : entry'.arity = 0 := by simpa using hflen.symm
            have hkeyEq : entry'.key = c.key := hckey.symm
            refine ⟨.ctor c [], hvQ, ?_, ext1⟩
            rw [hkeyEq]
            exact .enumVal hE (by rw [← hkeyEq, hkey']; exact hkMem) hget' hkeyEq har0
        · -- .obj, .data d
          rename_i d
          by_cases hv : validData cx.P cx.cert d = true
          · simp only [hv, ↓reduceIte, bind, StateT.bind, pure, StateT.pure, Except.bind,
              Except.pure, hfM, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            have hdemDC : lp.demand.needDataCoerce = true := hdem.needDataCoerce rfl
            simp only [callE, qualifyExprF, qualifyExpr, qualifyName_objToDataFnName,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨d', w0, hm, _, evE, evCal⟩ := evalExprN_call1_inv ev
            obtain ⟨v, hvQ, htvr, ext1⟩ := he w0 hm evE evCal.heap_extends
            obtain ⟨htvrD, ext2⟩ :=
              (eval_dataCoerce_sound_N lw hwf hnd hdatas hdemDC d').2 d w0 r hm h' v hv htvr
                (hTarget v hvQ) evCal
            exact ⟨v, hvQ, htvrD, ext1.trans ext2⟩
          · have hvf : validData cx.P cx.cert d = false := Bool.eq_false_iff.mpr hv
            simp [hvf, hfL, throw, throwThe, MonadExceptOf.throw] at h0
    exact go fromR toR hco (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hcf hct he hTarget

theorem eval_coerceE {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fromR toR : Rep} {e : Lower.Expr} {st st' : TState} {res : Lower.Expr}
    {dDepth : Nat} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {Q : Fir.Val → Prop}
    (hco : coerceE { P, cert, feat := scanFeatures P, sched } fromR toR e st = .ok (res, st'))
    (hcf : isNatCoreRep fromR = true) (hct : isNatCoreRep toR = true)
    (hdem : DemandLe st'.demand lp.demand)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (he : ∀ w0 hm, EvalExprN world dDepth [] locals (qualifyExprF F e) h w0 hm →
      ∃ v, Q v ∧ TVR P cert (scanFeatures P) hm fromR v w0 ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Q v → CoerceTargetOk P cert (scanFeatures P) toR v) :
    ∃ v, Q v ∧ TVR P cert (scanFeatures P) h' toR v r ∧ Heap.Extends h h' :=
  eval_coerceE_ext fc lw hwf hkeys hnd hdatas hco hcf hct hdem ev (fun w0 hm evE _ => he w0 hm evE) hTarget

theorem eval_tArgRaw {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap}
    {a : Arg} {st st' : TState} {e : Lower.Expr} {r : Rep}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : tArgRaw { P, cert, feat := scanFeatures P, sched } vm a st = .ok ((e, r), st'))
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h') :
    ∃ v, a.eval ρ = some v ∧ TVR P cert (scanFeatures P) h' r v w ∧ Heap.Extends h h' := by
  cases a with
  | var x =>
    unfold tArgRaw at ha
    cases hl : vm.lookup x with
    | none => simp only [hl] at ha; exact False.elim (tLift_throw_elim ha (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨hloc, rfl⟩ := evalExprN_var_inv ev
      obtain ⟨v, hρ, htvr⟩ := henv.rel x nx rx w hl hloc
      exact ⟨v, hρ, htvr, Heap.Extends.refl _⟩
  | lit l =>
    cases l with
    | nat n =>
      unfold tArgRaw at ha
      by_cases hn : n < natLimit
      · simp only [hn, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.lit (.nat n), rfl, .nat (Nat.lt_min.mpr ⟨Nat.lt_succ_self _, hn⟩), Heap.Extends.refl _⟩
      · simp only [hn, ↓reduceIte] at ha; exact False.elim (tLift_throw_elim ha (fun _ _ => rfl))
    | str s =>
      unfold tArgRaw at ha
      obtain ⟨s1, _, _, ha⟩ := tMark_step_inv ha (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      simp only [strE, mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
      cases hargs with | cons evB htl =>
      cases htl
      obtain ⟨hb, ext⟩ := eval_bytesE evB
      exact ⟨.lit (.str s), rfl, .obj (.str hb), ext⟩
  | erased =>
    unfold tArgRaw at ha
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨rfl, rfl⟩ := evalExprN_tuple0_inv ev
    exact ⟨.erased, rfl, .irr, Heap.Extends.refl _⟩

theorem eval_tArgE {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg} {target : Rep}
    {st st' : TState} {e : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a target st = .ok (e, st'))
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (htCore : isNatCoreRep target = true)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F e) h w h')
    (hTarget : ∀ v, a.eval ρ = some v → CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, a.eval ρ = some v ∧ TVR P cert (scanFeatures P) h' target v w ∧ Heap.Extends h h' := by
  unfold tArgE at ha
  have hNotW64 : target ≠ .w64 := by intro h; subst h; cases htCore
  have ha' : (tArgRaw { P, cert, feat := scanFeatures P, sched } vm a >>=
      fun (ea, ra) => coerceE { P, cert, feat := scanFeatures P, sched } ra target ea) st = .ok (e, st') := by
    cases a with
    | var _ | erased => exact ha
    | lit l =>
      cases l with
      | str _ => exact ha
      | nat _ =>
        cases target with
        | w64 => exact False.elim (hNotW64 rfl)
        | irr | nat _ | w8 | w16 | w32 | «enum» _ | data _ | obj => exact ha
  obtain ⟨⟨ea, ra⟩, s1, hraw, hco⟩ := tBind_step_inv ha'
  have hraCore : isNatCoreRep ra = true := (tArgRaw_spec hraw).2.2 hvmCore
  exact eval_coerceE fc lw hwf hkeys hnd hdatas hco hraCore htCore hdem ev
    (fun w0 hm ev0 => eval_tArgRaw hraw henv ev0) hTarget

/-- Backward evaluation of a sequence of typed arguments `(as.zip paramReps).mapM tArgE`
checked against `ArgsOk fsh as σs`. -/
theorem eval_tArgEs {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (hEnvOk : Fir.Shape.EnvOk cert dummyEnc fsh ρ) :
    ∀ {as : List Arg} {σs : List Shape} {st st' : TState} {argEs : List Lower.Expr}
      {h h' : Heap F} {ws : List (SourceValue F)},
      Fir.Shape.ArgsOk fsh as σs →
      (∀ σ ∈ σs, isNatCoreRep (repOf P cert (scanFeatures P) σ) = true) →
      ((as.zip (σs.map fun σ => repOf P cert (scanFeatures P) σ)).mapM (m := TLowerM)
        fun (a, pr) => tArgE { P, cert, feat := scanFeatures P, sched } vm a pr) st = .ok (argEs, st') →
      DemandLe st'.demand lp.demand →
      TEnvRel P cert (scanFeatures P) h fsh vm ρ locals →
      EvalArgsN world dDepth [] locals (argEs.map (qualifyExprF F)) h ws h' →
      ∃ vs, evalArgs ρ as = some vs ∧
        Fir.Shape.ValsOk cert dummyEnc σs vs ∧
        TVRs P cert (scanFeatures P) h' (σs.map fun σ => repOf P cert (scanFeatures P) σ) vs ws ∧
        Heap.Extends h h' := by
  intro as
  induction as with
  | nil =>
    intro σs st st' argEs h h' ws hargs _ hmap _ _ ev
    cases hargs
    simp only [List.map_nil, List.zip_nil_left, List.mapM, List.mapM.loop, pure, StateT.pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    cases ev
    exact ⟨[], rfl, .nil, .nil, Heap.Extends.refl _⟩
  | cons a at_ ih =>
    intro σs st st' argEs h h' ws hargs hcore hmap hdem henv ev
    cases hargs with
    | cons ha htl =>
      rename_i σ σt
      simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons] at hmap
      obtain ⟨e1, s1, h1, hmap⟩ := tBind_step_inv hmap
      obtain ⟨et, s2, h2, hmap⟩ := tBind_step_inv hmap
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      have hle2 : TStateLe s1 s2 := by
        have aux : ∀ (l0 : List (Arg × Rep)) (x0 x1 : TState) (es0 : List Lower.Expr),
            (l0.mapM (m := TLowerM) fun (a0, pr0) =>
              tArgE { P, cert, feat := scanFeatures P, sched } vm a0 pr0) x0 = .ok (es0, x1) →
            TStateLe x0 x1 := by
          intro l0; induction l0 with
          | nil =>
            intro x0 x1 es0 hm'; simp only [List.mapM, List.mapM.loop, pure, StateT.pure,
              Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
            obtain ⟨_, rfl⟩ := hm'; exact TStateLe.refl _
          | cons hd0 tl0 ih0 =>
            intro x0 x1 es0 hm'; rw [List.mapM_cons] at hm'
            obtain ⟨_, xa, hxa, hm'⟩ := tBind_step_inv hm'
            obtain ⟨_, xb, hxb, hm'⟩ := tBind_step_inv hm'
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
            obtain ⟨_, rfl⟩ := hm'
            exact (tArgE_spec hxa).1.trans (ih0 xa xb _ hxb)
        exact aux _ s1 s2 et h2
      simp only [List.map_cons] at ev
      cases ev with
      | cons ev1 evRest =>
        rename_i w1 hm1 wt
        obtain ⟨v1, hv1, htvr1, ext1⟩ :=
          eval_tArgE fc lw hwf hkeys hnd hdatas h1 hvmCore (hcore σ List.mem_cons_self)
            (hle2.demand.trans hdem) henv ev1
            (fun v hv => CoerceTargetOk.of_valOk (Fir.Proof.Shape.argSound hEnvOk ha hv))
        have hvok1 := Fir.Proof.Shape.argSound hEnvOk ha hv1
        obtain ⟨vst, hvst, hvokRest, htvrsRest, ext2⟩ :=
          ih htl (fun σ' hσ' => hcore σ' (List.mem_cons_of_mem _ hσ')) h2 hdem (henv.extend ext1) evRest
        refine ⟨v1 :: vst, ?_, .cons hvok1 hvokRest, .cons (htvr1.extend ext2) htvrsRest, ext1.trans ext2⟩
        rw [Fir.evalArgs_cons, hv1, hvst]; rfl

/-- Backward simulation of `TypedLower.wrapBool` for `.enum ind` and `.obj` targets. -/
theorem eval_wrapBool {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} (hkeys : (P.ctors.map (·.key)).Nodup)
    {dDepth : Nat} {locals : Environment F Nat} {condExpr res : Lower.Expr}
    {target : Rep} {st st' : TState} {h h' : Heap F} {r : SourceValue F} {b : Bool}
    {fL : {α : Type} → Except String α → TLowerM α}
    {fM : (Demand → Demand) → TLowerM Unit}
    (hw : (let cx : TCx := { P, cert, feat := scanFeatures P, sched }
           match target with
           | .enum ind =>
             match cx.boolEnum? with
             | some (bind, tt, ff) =>
               if bind == ind then
                 pure (matchE condExpr
                   [(.literal 0, .construct (enumName ind) (some []) ff []),
                    (.wildcard, .construct (enumName ind) (some []) tt [])])
               else fL (throw "wrapBool: enum mismatch")
             | none => fL (throw "wrapBool: Bool enum missing")
           | .obj => do
             fM fun d => { d with needObj := true }
             let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames
               | fL (throw "wrapBool: Bool pins missing")
             pure (matchE condExpr [(.literal 0, mk ff []), (.wildcard, mk tt [])])
           | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr target}")) st = .ok (res, st'))
    (hfL : ∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error err => .error err)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hcond : ∀ v hm, EvalExprN world dDepth [] locals (qualifyExprF F condExpr) h v hm →
      v = .field (if b then (1 : F) else 0) ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Fir.boolVal P b = some v → CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, Fir.boolVal P b = some v ∧ TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  set cx : TCx := { P, cert, feat := scanFeatures P, sched }
  cases target with
  | «enum» ind =>
    cases hbe : cx.boolEnum? with
    | none => simp [hbe, hfL, throw, throwThe, MonadExceptOf.throw] at hw
    | some p =>
      rcases p with ⟨bind_, ttNm, ffNm⟩
      simp only [hbe] at hw
      by_cases hbi : (bind_ == ind) = true
      · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hbiEq : bind_ = ind := beq_iff_eq.mp hbi
        subst hbiEq
        obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hetAr, hefAr, rfl, rfl⟩ :=
          boolEnum?_sound hbe
        dsimp only [cx] at htt hff
        obtain ⟨vc, hm, evC, hbr⟩ := evalExprN_match_lit_wild_inv ev
        obtain ⟨rfl, ext1⟩ := hcond vc hm evC
        cases b with
        | false =>
          rcases hbr with ⟨_, evF⟩ | ⟨hne, _⟩
          · simp only [qualifyExprF, qualifyExpr, qualifyName_enumName, Option.map_some,
              Aiur.Generic.Expr.map, List.map_nil] at evF
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
            cases hargs
            obtain ⟨cf, hcfInfo, hcfKey, _⟩ := ctorInfo?_of_ctorEntry? hkeys hcf
            have hbv : Fir.boolVal P false = some (.ctor cf []) := by
              simp [Fir.boolVal, hff, hcfInfo]
            obtain ⟨ks, c', hE, hmem, hcEq⟩ := (hTarget _ hbv).enum_inv
            cases hcEq
            obtain ⟨hgetF, hkeyF⟩ := ctorEntry?_sound hcf
            refine ⟨.ctor cf [], hbv, ?_, ext1⟩
            rw [hkeyF, ← hcfKey]
            exact .enumVal hE hmem hgetF (hkeyF.trans hcfKey.symm) hefAr
          · exact False.elim (hne (by simp))
        | true =>
          rcases hbr with ⟨heq, _⟩ | ⟨_, evT⟩
          · exact False.elim ((one_ne_zero (α := F)) (by simpa using Value.field.inj heq))
          · simp only [qualifyExprF, qualifyExpr, qualifyName_enumName, Option.map_some,
              Aiur.Generic.Expr.map, List.map_nil] at evT
            obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evT
            cases hargs
            obtain ⟨ct, hctInfo, hctKey, _⟩ := ctorInfo?_of_ctorEntry? hkeys hct
            have hbv : Fir.boolVal P true = some (.ctor ct []) := by
              simp [Fir.boolVal, htt, hctInfo]
            obtain ⟨ks, c', hE, hmem, hcEq⟩ := (hTarget _ hbv).enum_inv
            cases hcEq
            obtain ⟨hgetT, hkeyT⟩ := ctorEntry?_sound hct
            refine ⟨.ctor ct [], hbv, ?_, ext1⟩
            rw [hkeyT, ← hctKey]
            exact .enumVal hE hmem hgetT (hkeyT.trans hctKey.symm) hetAr
      · simp [hbi, hfL, throw, throwThe, MonadExceptOf.throw] at hw
  | obj =>
    obtain ⟨s1, _, _, hw⟩ := tMark_step_inv hw hfM
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    cases hbn : (Lower.Cx.mk cx.P).boolNames with
    | none => simp [hbn, hfL, throw, throwThe, MonadExceptOf.throw] at hw
    | some p =>
      rcases p with ⟨ttNm, ffNm⟩
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hetAr, hefAr, rfl, rfl⟩ :=
        boolNames_sound hbn
      dsimp only [cx] at htt hff
      obtain ⟨vc, hm, evC, hbr⟩ := evalExprN_match_lit_wild_inv ev
      obtain ⟨rfl, ext1⟩ := hcond vc hm evC
      cases b with
      | false =>
        rcases hbr with ⟨_, evF⟩ | ⟨hne, _⟩
        · simp only [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
            Aiur.Generic.Expr.map, List.map_nil] at evF
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evF
          cases hargs
          obtain ⟨cf, hcfInfo, hcfKey, _⟩ := ctorInfo?_of_ctorEntry? hkeys hcf
          have hbv : Fir.boolVal P false = some (.ctor cf []) := by
            simp [Fir.boolVal, hff, hcfInfo]
          obtain ⟨hgetF, hkeyF⟩ := ctorEntry?_sound hcf
          refine ⟨.ctor cf [], hbv, ?_, ext1⟩
          rw [hkeyF, ← hcfKey]
          exact .obj (.ctor hgetF (hkeyF.trans hcfKey.symm) (by simp [hefAr]) .nil)
        · exact False.elim (hne (by simp))
      | true =>
        rcases hbr with ⟨heq, _⟩ | ⟨_, evT⟩
        · exact False.elim ((one_ne_zero (α := F)) (by simpa using Value.field.inj heq))
        · simp only [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
            Aiur.Generic.Expr.map, List.map_nil] at evT
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv evT
          cases hargs
          obtain ⟨ct, hctInfo, hctKey, _⟩ := ctorInfo?_of_ctorEntry? hkeys hct
          have hbv : Fir.boolVal P true = some (.ctor ct []) := by
            simp [Fir.boolVal, htt, hctInfo]
          obtain ⟨hgetT, hkeyT⟩ := ctorEntry?_sound hct
          refine ⟨.ctor ct [], hbv, ?_, ext1⟩
          rw [hkeyT, ← hctKey]
          exact .obj (.ctor hgetT (hkeyT.trans hctKey.symm) (by simp [hetAr]) .nil)
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
    simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw

/-- Backward simulation of `TypedLower.boolPairExpr` for `.enum ind` and `.obj` targets. -/
theorem eval_boolPairExpr {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} (hkeys : (P.ctors.map (·.key)).Nodup)
    {dDepth : Nat} {locals : Environment F Nat} {ttE ffE : Lower.Expr}
    {target : Rep} {st st' : TState} {h h' : Heap F} {r : SourceValue F} {b : Bool}
    (hb : boolPairExpr { P, cert, feat := scanFeatures P, sched } target st = .ok ((ttE, ffE), st'))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (if b then ttE else ffE)) h r h')
    (hTarget : ∀ v, Fir.boolVal P b = some v → CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, Fir.boolVal P b = some v ∧ TVR P cert (scanFeatures P) h' target v r ∧ h' = h := by
  set cx : TCx := { P, cert, feat := scanFeatures P, sched }
  unfold boolPairExpr at hb
  cases target with
  | «enum» ind =>
    cases hbe : cx.boolEnum? with
    | none =>
      simp only [hbe] at hb
      exact False.elim (tLift_throw_elim hb (fun _ _ => rfl))
    | some p =>
      rcases p with ⟨bind_, ttNm, ffNm⟩
      simp only [hbe] at hb
      by_cases hbi : (bind_ == ind) = true
      · simp only [hbi, ↓reduceIte, pure, StateT.pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at hb
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
        have hbiEq : bind_ = ind := beq_iff_eq.mp hbi
        subst hbiEq
        obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hetAr, hefAr, rfl, rfl⟩ :=
          boolEnum?_sound hbe
        dsimp only [cx] at htt hff
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr,
            qualifyName_enumName, Option.map_some, Aiur.Generic.Expr.map, List.map_nil] at ev
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
          cases hargs
          obtain ⟨cf, hcfInfo, hcfKey, _⟩ := ctorInfo?_of_ctorEntry? hkeys hcf
          have hbv : Fir.boolVal P false = some (.ctor cf []) := by
            simp [Fir.boolVal, hff, hcfInfo]
          obtain ⟨ks, c', hE, hmem, hcEq⟩ := (hTarget _ hbv).enum_inv
          cases hcEq
          obtain ⟨hgetF, hkeyF⟩ := ctorEntry?_sound hcf
          refine ⟨.ctor cf [], hbv, ?_, rfl⟩
          rw [hkeyF, ← hcfKey]
          exact .enumVal hE hmem hgetF (hkeyF.trans hcfKey.symm) hefAr
        | true =>
          simp only [↓reduceIte, qualifyExprF, qualifyExpr, qualifyName_enumName,
            Option.map_some, Aiur.Generic.Expr.map, List.map_nil] at ev
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
          cases hargs
          obtain ⟨ct, hctInfo, hctKey, _⟩ := ctorInfo?_of_ctorEntry? hkeys hct
          have hbv : Fir.boolVal P true = some (.ctor ct []) := by
            simp [Fir.boolVal, htt, hctInfo]
          obtain ⟨ks, c', hE, hmem, hcEq⟩ := (hTarget _ hbv).enum_inv
          cases hcEq
          obtain ⟨hgetT, hkeyT⟩ := ctorEntry?_sound hct
          refine ⟨.ctor ct [], hbv, ?_, rfl⟩
          rw [hkeyT, ← hctKey]
          exact .enumVal hE hmem hgetT (hkeyT.trans hctKey.symm) hetAr
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hb
        exact False.elim (tLift_throw_elim hb (fun _ _ => rfl))
  | obj =>
    obtain ⟨s1, _, _, hb⟩ := tMark_step_inv hb (fun _ _ => rfl)
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    cases hbn : (Lower.Cx.mk cx.P).boolNames with
    | none =>
      simp only [hbn] at hb
      exact False.elim (tLift_throw_elim hb (fun _ _ => rfl))
    | some p =>
      rcases p with ⟨ttNm, ffNm⟩
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
      obtain ⟨tt, ff, it, et, if_, ef, htt, hff, hct, hcf, hetAr, hefAr, rfl, rfl⟩ :=
        boolNames_sound hbn
      dsimp only [cx] at htt hff
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mk, qualifyExprF, qualifyExpr,
          qualifyName_obj, Option.map_some, Aiur.Generic.Expr.map, List.map_nil] at ev
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
        cases hargs
        obtain ⟨cf, hcfInfo, hcfKey, _⟩ := ctorInfo?_of_ctorEntry? hkeys hcf
        have hbv : Fir.boolVal P false = some (.ctor cf []) := by
          simp [Fir.boolVal, hff, hcfInfo]
        obtain ⟨hgetF, hkeyF⟩ := ctorEntry?_sound hcf
        refine ⟨.ctor cf [], hbv, ?_, rfl⟩
        rw [hkeyF, ← hcfKey]
        exact .obj (.ctor hgetF (hkeyF.trans hcfKey.symm) (by simp [hefAr]) .nil)
      | true =>
        simp only [↓reduceIte, mk, qualifyExprF, qualifyExpr, qualifyName_obj,
          Option.map_some, Aiur.Generic.Expr.map, List.map_nil] at ev
        obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
        cases hargs
        obtain ⟨ct, hctInfo, hctKey, _⟩ := ctorInfo?_of_ctorEntry? hkeys hct
        have hbv : Fir.boolVal P true = some (.ctor ct []) := by
          simp [Fir.boolVal, htt, hctInfo]
        obtain ⟨hgetT, hkeyT⟩ := ctorEntry?_sound hct
        refine ⟨.ctor ct [], hbv, ?_, rfl⟩
        rw [hkeyT, ← hctKey]
        exact .obj (.ctor hgetT (hkeyT.trans hctKey.symm) (by simp [hetAr]) .nil)
  | irr | nat _ | w8 | w16 | w32 | w64 | data _ =>
    dsimp only at hb
    exact False.elim (tLift_throw_elim hb (fun _ _ => rfl))

/-! ### Backward Simulation of `tPrimE`, `stepDownNat`, `tRhsE`, and `tCaseE` -/

omit [DecidableEq F] in
private theorem TVR_nat_fieldBound {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {r : Rep} {n : Nat} {w : SourceValue F}
    (hcore : isNatCoreRep r = true)
    (htvr : TVR P cert feat h r (.lit (.nat n)) w) : n < r.fieldBound := by
  cases htvr with
  | nat hlt => exact hlt
  | w8 hlt => exact hlt
  | w16 hlt => exact hlt
  | obj hvr =>
    cases hvr with | nat hlt => exact hlt
  | w32 _ | w64 _ => simp [isNatCoreRep] at hcore

private theorem eval_tArgRaw_to_nat {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st1 s1 st2 s2 : TState} {ea xa : Lower.Expr} {ra : Rep}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (hraw : tArgRaw { P, cert, feat := scanFeatures P, sched } vm a st1 = .ok ((ea, ra), s1))
    (hco : coerceE { P, cert, feat := scanFeatures P, sched } ra (.nat natLimit) ea st2 = .ok (xa, s2))
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (hdem : DemandLe s2.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F xa) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < ra.fieldBound ∧ n < natLimit ∧
      w = .field (n : F) ∧ Heap.Extends h h' := by
  have hraCore : isNatCoreRep ra = true := (tArgRaw_spec hraw).2.2 hvmCore
  obtain ⟨v, ⟨haEv, hfb⟩, htvr, ext⟩ :=
    eval_coerceE fc lw hwf hkeys hnd hdatas hco hraCore rfl hdem ev
      (Q := fun v => a.eval ρ = some v ∧ ∀ n, v = .lit (.nat n) → n < ra.fieldBound)
      (fun w0 hm ev0 => by
        obtain ⟨v0, hv0, htvr0, ext0⟩ := eval_tArgRaw hraw henv ev0
        exact ⟨v0, ⟨hv0, fun n hn => TVR_nat_fieldBound hraCore (hn ▸ htvr0)⟩, htvr0, ext0⟩)
      (fun _ _ => Or.inr (Or.inl rfl))
  obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv htvr
  exact ⟨n, haEv, hfb n rfl, hn, rfl, ext⟩

private theorem eval_tArgE_to_nat {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a : Arg}
    {st st' : TState} {xa : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {w : SourceValue F}
    (ha : tArgE { P, cert, feat := scanFeatures P, sched } vm a (.nat natLimit) st = .ok (xa, st'))
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F xa) h w h') :
    ∃ n, a.eval ρ = some (.lit (.nat n)) ∧ n < natLimit ∧ w = .field (n : F) ∧ Heap.Extends h h' := by
  obtain ⟨v, haEv, htvr, ext⟩ :=
    eval_tArgE fc lw hwf hkeys hnd hdatas ha hvmCore rfl hdem henv ev
      (fun _ _ => Or.inr (Or.inl rfl))
  obtain ⟨n, _, hn, rfl, rfl⟩ := TVR_nat_inv htvr
  exact ⟨n, haEv, hn, rfl, ext⟩

private theorem eval_tPrimE_divmod {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {a b : Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr} {isMod : Bool}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (htCore : isNatCoreRep target = true)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hDivMod : tDivModE isMod { P, cert, feat := scanFeatures P, sched } vm a b target st = .ok (res, st'))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v →
      CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  set cx : TCx := { P, cert, feat := scanFeatures P, sched }
  unfold tDivModE at hDivMod
  obtain ⟨⟨ea, ra⟩, s1, hrawA, h0a⟩ := tBind_step_inv hDivMod
  dsimp only at h0a
  obtain ⟨xa, s2, hcoA, h0⟩ := tBind_step_inv h0a
  have hle12 : TStateLe st s2 := (tArgRaw_spec hrawA).1.trans (coerceE_spec hcoA).1
  have hDyn :
      ∀ (fM : (Demand → Demand) → TLowerM Unit) (fF : TLowerM String)
        (pickDm : Rep → String) (outBound : Nat),
      (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
      (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
      (∀ rb, pickDm rb = "divmod_56" ∨
        (pickDm rb = "divmod_u8" ∧ ra.fieldBound ≤ 256 ∧ rb.fieldBound ≤ 256) ∨
        (pickDm rb = "divmod_small_56" ∧ rb.fieldBound ≤ 256)) →
      (outBound = natLimit ∨ (outBound = 256 ∧ ra.fieldBound ≤ 256)) →
      (do let (eb, rb) ← tArgRaw cx vm b
          let xb ← coerceE cx rb (.nat natLimit) eb
          fM fun d => { d with needDivMod56 := true, needMul56 := true, needCheckU56 := true,
                               needCheckU24 := true, needSubBorrow56 := true }
          let tx ← fF
          let ty ← fF
          let res := letE tx xa <| letE ty xb <|
            matchE (vE ty)
              [(.literal 0, if isMod then vE tx else litE 0),
               (.wildcard, .project (callE (pickDm rb) [vE tx, vE ty]) (if isMod then 1 else 0))]
          coerceE cx (.nat outBound) target res) s2 = .ok (res, st') →
      ∃ v, evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v ∧
        TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
    intro fM fF pickDm outBound hfM hfF hPick hOut hd0
    obtain ⟨⟨eb, rb⟩, s3, hrawB, hd0⟩ := tBind_step_inv hd0
    dsimp only at hd0
    obtain ⟨xb, s4, hcoB, hd0⟩ := tBind_step_inv hd0
    obtain ⟨s5, hle5, hdem5, hd0⟩ := tMark_step_inv hd0 hfM
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨tx, s6, htx, hd0⟩ := tBind_step_inv hd0
    rw [hfF] at htx; simp only [Except.ok.injEq, Prod.mk.injEq] at htx
    obtain ⟨rfl, rfl⟩ := htx
    obtain ⟨ty, s7, hty, hco⟩ := tBind_step_inv hd0
    rw [hfF] at hty; simp only [Except.ok.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    have hle34 : TStateLe s2 s4 := (tArgRaw_spec hrawB).1.trans (coerceE_spec hcoB).1
    have hleCo := (coerceE_spec hco).1
    have hle67 : TStateLe s5 { s5 with nextLocal := s5.nextLocal + 1 + 1 } :=
      ⟨by dsimp only; omega, Nat.le_refl _, rfl, DemandLe.refl _⟩
    have hdemS5 : DemandLe s5.demand lp.demand := (hle67.trans hleCo).demand.trans hdem
    have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
    have hdemS2 : DemandLe s2.demand lp.demand := hle34.demand.trans hdemS4
    have hfreshTx : localName s5.nextLocal ∉ vm.map (fun p => p.2.1) :=
      hlocVm.not_mem ((hle12.trans hle34).trans hle5).nextLocal
    have htxNeTy : localName (s5.nextLocal + 1) ≠ localName s5.nextLocal := fun heq => by
      have := localName_inj heq; omega
    have htxNeTyB : (localName (s5.nextLocal + 1) == localName s5.nextLocal) = false :=
      beq_false_of_ne htxNeTy
    refine eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
      (Q := fun v => evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, b]) = .ok v)
      (fun w0 hm evBody => ?_) hTarget
    simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map] at evBody
    obtain ⟨wx, hm1, evXa, evK1⟩ := evalExprN_let_bind_inv evBody
    obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
      eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evXa
    obtain ⟨wy, hm2, evXb, evK2⟩ := evalExprN_let_bind_inv evK1
    have henv1 := (henv.extend ext1).cons_unused (nm := localName s5.nextLocal) (w := .field (n1 : F)) hfreshTx
    obtain ⟨n2, hbEv, hfb2, hn2, rfl, ext2⟩ :=
      eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 henv1 evXb
    obtain ⟨vy, hm3, evY, hbr⟩ := evalExprN_match_lit_wild_inv evK2
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evY
    obtain ⟨hly, rfl⟩ := evalExprN_var_inv evY
    simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly
    obtain ⟨_, rfl⟩ := hly
    have hneedDm : lp.demand.needDivMod56 = true := hdemS5.needDivMod56 (by rw [hdem5])
    have hneedMul : lp.demand.needMul56 = true := hdemS5.needMul56 (by rw [hdem5])
    have hneedU56 : lp.demand.needCheckU56 = true := hdemS5.needCheckU56 (by rw [hdem5])
    have hneedU24 : lp.demand.needCheckU24 = true := hdemS5.needCheckU24 (by rw [hdem5])
    have hneedSub : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hdem5])
    have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedDm])
    have hn1Out : n1 < min outBound natLimit := by
      rcases hOut with rfl | ⟨rfl, hra⟩ <;> omega
    rcases hbr with ⟨hn2zF, evZero⟩ | ⟨hn2nzF, evNz⟩
    · have hn2z : n2 = 0 := fc.natCast_inj56 hn2 (by unfold natLimit; omega) (by simpa using Value.field.inj hn2zF)
      subst hn2z
      cases isMod with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, litE, qualifyExprF, qualifyExpr,
          Aiur.Generic.Expr.map] at evZero
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evZero
        have h0Lt : 0 < min outBound natLimit := by
          rcases hOut with rfl | ⟨rfl, _⟩ <;> (unfold natLimit; omega)
        refine ⟨.lit (.nat 0), ?_, .nat h0Lt, ext1.trans ext2⟩
        simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs]
      | true =>
        simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evZero
        obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evZero
        simp only [List.find?_cons, htxNeTyB, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
        obtain ⟨_, rfl⟩ := hlx
        refine ⟨.lit (.nat n1), ?_, .nat hn1Out, ext1.trans ext2⟩
        simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs]
    · simp only [callE, vE, qualifyExprF, qualifyExpr, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at evNz
      obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evNz
      obtain ⟨_, vx', vy', _, hm2, _, evVx, evVy, hcal⟩ := evalExprN_call2_inv evCall
      obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evVx
      simp only [List.find?_cons, htxNeTyB, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, rfl⟩ := hlx
      obtain ⟨hly', rfl⟩ := evalExprN_var_inv evVy
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hly'
      obtain ⟨_, rfl⟩ := hly'
      have hdmRes : hm = hm2 ∧ 0 < n2 ∧
          Value.tuple vt = .tuple [.field ((n1 / n2 : Nat) : F), .field ((n1 % n2 : Nat) : F)] := by
        rcases hPick rb with h56 | ⟨hu8, hra256, hrb256⟩ | ⟨hsm, hrb256⟩
        · rw [h56, qualifyName_divmod_56] at hcal
          exact eval_divmod_56 fc (lw.byteCheck hneNone) (lw.hasSplit32_24 hneedMul)
            (lw.hasCheckU24 (Or.inl hneedU24)) (lw.hasCheckU56 (Or.inl hneedU56))
            (lw.hasSubBorrow56 hneedSub) (lw.hasMul56 hneedMul) (lw.hasDivMod56 hneedDm)
            hn1 hn2 hcal.toEvalFn
        · rw [hu8, qualifyName_divmod_u8] at hcal
          exact eval_divmod_u8 fc (lw.byteCheck hneNone) (lw.hasDivModU8 hneedDm)
            (lt_trans hn1 (by unfold natLimit fieldBound64; omega)) (by omega) hcal.toEvalFn
        · rw [hsm, qualifyName_divmod_small_56] at hcal
          exact eval_divmod_small_56 fc (lw.byteCheck hneNone) (lw.hasCheckU56 (Or.inl hneedU56))
            (lw.hasDivModSmall56 hneedDm) hn1 (by omega) hcal.toEvalFn
      obtain ⟨rfl, hn2Pos, hvtEq⟩ := hdmRes
      have hvt := Value.tuple.inj hvtEq; subst hvt
      have hdivOut : n1 / n2 < min outBound natLimit := lt_of_le_of_lt (Nat.div_le_self n1 n2) hn1Out
      have hmodOut : n1 % n2 < min outBound natLimit := lt_of_le_of_lt (Nat.mod_le n1 n2) hn1Out
      cases isMod with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero,
          Option.some.injEq] at hproj
        subst hproj
        refine ⟨.lit (.nat (n1 / n2)), ?_, .nat hdivOut, ext1.trans ext2⟩
        simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, Nat.ne_of_gt hn2Pos]
      | true =>
        simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq] at hproj
        subst hproj
        refine ⟨.lit (.nat (n1 % n2)), ?_, .nat hmodOut, ext1.trans ext2⟩
        simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, Nat.ne_of_gt hn2Pos]
  cases b with
  | lit l =>
    cases l with
    | nat k =>
      dsimp only at h0
      split at h0
      · rename_i hkr
        have hkGe1 : 1 ≤ k := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hkr; exact hkr.1
        have hkLt : k < natLimit := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hkr; exact hkr.2
        split at h0
        · rename_i hk1
          have hkEq1 : k = 1 := beq_iff_eq.mp hk1
          subst hkEq1
          cases isMod with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h0
            have hdemS2 : DemandLe s2.demand lp.demand := (coerceE_spec h0).1.demand.trans hdem
            refine eval_coerceE fc lw hwf hkeys hnd hdatas h0 rfl htCore hdem ev
              (Q := fun v => evalRhs P ρ (.prim .natDiv [a, .lit (.nat 1)]) = .ok v)
              (fun w0 hm evXa => ?_) hTarget
            obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evXa
            refine ⟨.lit (.nat n1), ?_, .nat (Nat.lt_min.mpr ⟨hfb1, hn1⟩), ext1⟩
            simp only [evalRhs, evalArgs, haEv]
            simp [Arg.eval, primResult, natArgs]
          | true =>
            simp only [↓reduceIte] at h0
            have hdemS2 : DemandLe s2.demand lp.demand := (coerceE_spec h0).1.demand.trans hdem
            refine eval_coerceE fc lw hwf hkeys hnd hdatas h0 rfl htCore hdem ev
              (Q := fun v => evalRhs P ρ (.prim .natMod [a, .lit (.nat 1)]) = .ok v)
              (fun w0 hm evSeq => ?_) hTarget
            simp only [seqE, litE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
              Aiur.Generic.Pattern.map] at evSeq
            obtain ⟨_, _, evXa, ev0⟩ := evalExprN_let_wildcard_inv evSeq
            obtain ⟨n1, haEv, _, _, _, ext1⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evXa
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
            refine ⟨.lit (.nat 0), ?_, .nat (by unfold natLimit; omega), ext1⟩
            simp only [evalRhs, evalArgs, haEv]
            simp [Arg.eval, primResult, natArgs, Nat.mod_one]
        · split at h0
          · rename_i hu8
            have hra256 : ra.fieldBound ≤ 256 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8; exact hu8.1.2
            have hk256 : k ≤ 256 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8; exact hu8.2
            obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv h0 (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
            have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
            have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
            have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedDm])
            refine eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
              (Q := fun v => evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, .lit (.nat k)]) = .ok v)
              (fun w0 hm evBody => ?_) hTarget
            simp only [callE, litE, qualifyExprF, qualifyExpr, qualifyName_divmod_u8, Option.map_some,
              Aiur.Generic.Expr.map, List.map] at evBody
            obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evBody
            obtain ⟨_, vx', vk', _, _, _, evXa, evK, hcal⟩ := evalExprN_call2_inv evCall
            obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evXa
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evK
            obtain ⟨rfl, _, hvtEq⟩ := eval_divmod_u8 fc (lw.byteCheck hneNone) (lw.hasDivModU8 hneedDm)
              (lt_trans hn1 (by unfold natLimit fieldBound64; omega)) hk256 hcal.toEvalFn
            have hvt := Value.tuple.inj hvtEq; subst hvt
            have hkNe0 : k ≠ 0 := by omega
            cases isMod with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hproj
              subst hproj
              have hdivLt : n1 / k < min 256 natLimit := by
                have := Nat.div_le_self n1 k; unfold natLimit; omega
              refine ⟨.lit (.nat (n1 / k)), ?_, .nat hdivLt, ext1⟩
              simp only [evalRhs, evalArgs, haEv]
              simp [Arg.eval, primResult, natArgs, hkNe0]
            | true =>
              simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
              subst hproj
              have hmodLt : n1 % k < min (min k 256) natLimit := by
                have := Nat.mod_lt n1 (by omega : 0 < k); unfold natLimit; omega
              refine ⟨.lit (.nat (n1 % k)), ?_, .nat hmodLt, ext1⟩
              simp only [evalRhs, evalArgs, haEv]
              simp [Arg.eval, primResult, natArgs, hkNe0]
          · split at h0
            · rename_i hk256eq
              have hkEq256 : k = 256 := beq_iff_eq.mp hk256eq
              subst hkEq256
              obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv h0 (fun _ _ => rfl)
                (fun _ => by constructor <;> first | exact id | (intro _; rfl))
              have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
              have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
              have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
              have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedDm])
              refine eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
                (Q := fun v => evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, .lit (.nat 256)]) = .ok v)
                (fun w0 hm evBody => ?_) hTarget
              simp only [callE, qualifyExprF, qualifyExpr, qualifyName_divmod_256_56, Option.map_some,
                Aiur.Generic.Expr.map, List.map] at evBody
              obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evBody
              obtain ⟨_, vx', _, _, evXa, hcal⟩ := evalExprN_call1_inv evCall
              obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
                eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evXa
              obtain ⟨rfl, hvtEq⟩ := eval_divmod_256_56 fc (lw.byteCheck hneNone)
                (lw.hasDivMod256_56 hneedDm) hn1 hcal.toEvalFn
              have hvt := Value.tuple.inj hvtEq; subst hvt
              cases isMod with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hproj
                subst hproj
                have hdivLt : n1 / 256 < min natLimit natLimit := by
                  have := Nat.div_le_self n1 256; omega
                refine ⟨.lit (.nat (n1 / 256)), ?_, .nat hdivLt, ext1⟩
                simp only [evalRhs, evalArgs, haEv]
                simp [Arg.eval, primResult, natArgs]
              | true =>
                simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
                subst hproj
                have hmodLt : n1 % 256 < min 256 natLimit := by unfold natLimit; omega
                refine ⟨.lit (.nat (n1 % 256)), ?_, .nat hmodLt, ext1⟩
                simp only [evalRhs, evalArgs, haEv]
                simp [Arg.eval, primResult, natArgs]
            · split at h0
              · rename_i hk255
                obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv h0 (fun _ _ => rfl)
                  (fun _ => by constructor <;> first | exact id | (intro _; rfl))
                have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
                have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
                have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
                have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
                have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedDm])
                refine eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
                  (Q := fun v => evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, .lit (.nat k)]) = .ok v)
                  (fun w0 hm evBody => ?_) hTarget
                simp only [callE, litE, qualifyExprF, qualifyExpr, qualifyName_divmod_small_56, Option.map_some,
                  Aiur.Generic.Expr.map, List.map] at evBody
                obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evBody
                obtain ⟨_, vx', vk', _, _, _, evXa, evK, hcal⟩ := evalExprN_call2_inv evCall
                obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
                  eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evXa
                obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evK
                obtain ⟨rfl, _, hvtEq⟩ := eval_divmod_small_56 fc (lw.byteCheck hneNone)
                  (lw.hasCheckU56 (Or.inl hneedU56)) (lw.hasDivModSmall56 hneedDm) hn1 hk255 hcal.toEvalFn
                have hvt := Value.tuple.inj hvtEq; subst hvt
                have hkNe0 : k ≠ 0 := by omega
                cases isMod with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hproj
                  subst hproj
                  have hdivLt : n1 / k < min natLimit natLimit := by
                    have := Nat.div_le_self n1 k; omega
                  refine ⟨.lit (.nat (n1 / k)), ?_, .nat hdivLt, ext1⟩
                  simp only [evalRhs, evalArgs, haEv]
                  simp [Arg.eval, primResult, natArgs, hkNe0]
                | true =>
                  simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
                  subst hproj
                  have hmodLt : n1 % k < min k natLimit := by
                    have := Nat.mod_lt n1 (by omega : 0 < k); omega
                  refine ⟨.lit (.nat (n1 % k)), ?_, .nat hmodLt, ext1⟩
                  simp only [evalRhs, evalArgs, haEv]
                  simp [Arg.eval, primResult, natArgs, hkNe0]
              · obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv h0 (fun _ _ => rfl)
                  (fun _ => by constructor <;> first | exact id | (intro _; rfl))
                have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
                have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
                have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
                have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
                have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
                have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
                have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
                have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedDm])
                refine eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
                  (Q := fun v => evalRhs P ρ (.prim (if isMod then .natMod else .natDiv) [a, .lit (.nat k)]) = .ok v)
                  (fun w0 hm evBody => ?_) hTarget
                simp only [callE, litE, qualifyExprF, qualifyExpr, qualifyName_divmod_56, Option.map_some,
                  Aiur.Generic.Expr.map, List.map] at evBody
                obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evBody
                obtain ⟨_, vx', vk', _, _, _, evXa, evK, hcal⟩ := evalExprN_call2_inv evCall
                obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
                  eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evXa
                obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evK
                obtain ⟨rfl, _, hvtEq⟩ :=
                  eval_divmod_56 fc (lw.byteCheck hneNone) (lw.hasSplit32_24 hneedMul)
                    (lw.hasCheckU24 (Or.inl hneedU24)) (lw.hasCheckU56 (Or.inl hneedU56))
                    (lw.hasSubBorrow56 hneedSub) (lw.hasMul56 hneedMul) (lw.hasDivMod56 hneedDm)
                    hn1 hkLt hcal.toEvalFn
                have hvt := Value.tuple.inj hvtEq; subst hvt
                have hkNe0 : k ≠ 0 := by omega
                cases isMod with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at hproj
                  subst hproj
                  have hdivLt : n1 / k < min natLimit natLimit := by
                    have := Nat.div_le_self n1 k; omega
                  refine ⟨.lit (.nat (n1 / k)), ?_, .nat hdivLt, ext1⟩
                  simp only [evalRhs, evalArgs, haEv]
                  simp [Arg.eval, primResult, natArgs, hkNe0]
                | true =>
                  simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
                  subst hproj
                  have hmodLt : n1 % k < min natLimit natLimit := by
                    have := Nat.mod_le n1 k; omega
                  refine ⟨.lit (.nat (n1 % k)), ?_, .nat hmodLt, ext1⟩
                  simp only [evalRhs, evalArgs, haEv]
                  simp [Arg.eval, primResult, natArgs, hkNe0]
      · exact hDyn _ _ (fun _ => "divmod_56") natLimit (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => Or.inl rfl) (Or.inl rfl) h0
    | str _ =>
      exact hDyn _ _
        (fun rb => if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then "divmod_u8"
          else if rb.isFieldNat && rb.fieldBound ≤ 256 then "divmod_small_56" else "divmod_56")
        (if ra.isFieldNat && ra.fieldBound ≤ 256 then 256 else natLimit)
        (fun _ _ => rfl) (fun _ => rfl)
        (fun rb => by
          split
          · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact Or.inr (Or.inl ⟨rfl, h1.1.2, h1.2⟩)
          · split
            · rename_i h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
              exact Or.inr (Or.inr ⟨rfl, h2.2⟩)
            · exact Or.inl rfl)
        (by split
            · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
              exact Or.inr ⟨rfl, h1.2⟩
            · exact Or.inl rfl)
        h0
  | var _ | erased =>
    exact hDyn _ _
      (fun rb => if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then "divmod_u8"
        else if rb.isFieldNat && rb.fieldBound ≤ 256 then "divmod_small_56" else "divmod_56")
      (if ra.isFieldNat && ra.fieldBound ≤ 256 then 256 else natLimit)
      (fun _ _ => rfl) (fun _ => rfl)
      (fun rb => by
        split
        · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          exact Or.inr (Or.inl ⟨rfl, h1.1.2, h1.2⟩)
        · split
          · rename_i h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            exact Or.inr (Or.inr ⟨rfl, h2.2⟩)
          · exact Or.inl rfl)
      (by split
          · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact Or.inr ⟨rfl, h1.2⟩
          · exact Or.inl rfl)
      h0

private theorem eval_tPrimE_bitwise {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {op : Prim} {a b : Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hop : op = .natLand ∨ op = .natLor ∨ op = .natXor)
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (htCore : isNatCoreRep target = true)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    {fM : (Demand → Demand) → TLowerM Unit}
    (h0 : (let cx : TCx := { P, cert, feat := scanFeatures P, sched }
           do let (ea, ra) ← tArgRaw cx vm a
              let (eb, rb) ← tArgRaw cx vm b
              let xa ← coerceE cx ra (.nat natLimit) ea
              let xb ← coerceE cx rb (.nat natLimit) eb
              fM fun d => { d with needU64Bitwise := true }
              if ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256 then
                let u8Op := match op with
                  | .natLand => "UInt8::raw_and" | .natLor => "UInt8::raw_or" | _ => "UInt8::raw_xor"
                let res := callE "UInt8::to_field" [callE u8Op [xa, xb]]
                coerceE cx (.nat 256) target res
              else
                let u64Op := match op with
                  | .natLand => "UInt64::and" | .natLor => "UInt64::or" | _ => "UInt64::xor"
                let res := callE "UInt64::to_field" [callE u64Op [wordE xa, wordE xb]]
                coerceE cx (.nat natLimit) target res) st = .ok (res, st'))
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, evalRhs P ρ (.prim op [a, b]) = .ok v →
      CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, evalRhs P ρ (.prim op [a, b]) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  obtain ⟨⟨ea, ra⟩, s1, hrawA, h0⟩ := tBind_step_inv h0
  dsimp only at h0
  obtain ⟨⟨eb, rb⟩, s2, hrawB, h0⟩ := tBind_step_inv h0
  dsimp only at h0
  obtain ⟨xa, s3, hcoA, h0⟩ := tBind_step_inv h0
  obtain ⟨xb, s4, hcoB, h0⟩ := tBind_step_inv h0
  obtain ⟨s5, hle5, hdem5, h0⟩ := tMark_step_inv h0 hfM
    (fun _ => by constructor <;> first | exact id | (intro _; rfl))
  by_cases hu8 : (ra.isFieldNat && rb.isFieldNat && ra.fieldBound ≤ 256 && rb.fieldBound ≤ 256) = true
  · simp only [hu8, ↓reduceIte] at h0
    have hra256 : ra.fieldBound ≤ 256 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8; exact hu8.1.2
    have hrb256 : rb.fieldBound ≤ 256 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8; exact hu8.2
    have hleCo := (coerceE_spec h0).1
    have hdemS5 : DemandLe s5.demand lp.demand := hleCo.demand.trans hdem
    have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
    have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
    have hneedU64 : lp.demand.needU64Bitwise = true := hdemS5.needU64Bitwise (by rw [hdem5])
    have hu32 : TypedWorld.U32LibraryContracts world :=
      lw.u32Lib (tier_eq_u64_of_needU64Bitwise lw.lowered hneedU64)
    refine eval_coerceE fc lw hwf hkeys hnd hdatas h0 rfl htCore hdem ev
      (Q := fun v => evalRhs P ρ (.prim op [a, b]) = .ok v)
      (fun w0 hm evBody => ?_) hTarget
    simp only [callE, qualifyExprF, qualifyExpr, qualifyName_u8_to_field,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at evBody
    obtain ⟨_, wRes, _, _, evOp, hToF⟩ := evalExprN_call1_inv evBody
    obtain ⟨rfl, rfl⟩ := hu32.u8_to_field _ _ _ _ hToF.toEvalFn
    rcases hop with rfl | rfl | rfl
    · simp only [qualifyName_u8_raw_and] at evOp
      obtain ⟨_, va, vb, _, _, _, evA, evB, hAnd⟩ := evalExprN_call2_inv evOp
      obtain ⟨n1, haEv, hfb1, _, rfl, ext1⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evA
      obtain ⟨n2, hbEv, hfb2, _, rfl, ext2⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evB
      obtain ⟨rfl, rfl⟩ := hu32.u8_raw_and n1 n2 _ _ _ (by omega) (by omega) hAnd.toEvalFn
      have hlt : n1 &&& n2 < 256 := TypedWorld.land_lt_256 (by omega) (by omega)
      exact ⟨.lit (.nat (n1 &&& n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
        .nat (by unfold natLimit; omega), ext1.trans ext2⟩
    · simp only [qualifyName_u8_raw_or] at evOp
      obtain ⟨_, va, vb, _, _, _, evA, evB, hOr⟩ := evalExprN_call2_inv evOp
      obtain ⟨n1, haEv, hfb1, _, rfl, ext1⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evA
      obtain ⟨n2, hbEv, hfb2, _, rfl, ext2⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evB
      obtain ⟨rfl, rfl⟩ := hu32.u8_raw_or n1 n2 _ _ _ (by omega) (by omega) hOr.toEvalFn
      have hlt : n1 ||| n2 < 256 := TypedWorld.lor_lt_256 (by omega) (by omega)
      exact ⟨.lit (.nat (n1 ||| n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
        .nat (by unfold natLimit; omega), ext1.trans ext2⟩
    · simp only [qualifyName_u8_raw_xor] at evOp
      obtain ⟨_, va, vb, _, _, _, evA, evB, hXor⟩ := evalExprN_call2_inv evOp
      obtain ⟨n1, haEv, hfb1, _, rfl, ext1⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evA
      obtain ⟨n2, hbEv, hfb2, _, rfl, ext2⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evB
      obtain ⟨rfl, rfl⟩ := hu32.u8_raw_xor n1 n2 _ _ _ (by omega) (by omega) hXor.toEvalFn
      have hlt : n1 ^^^ n2 < 256 := U8Facts.xor_lt_256 (by omega) (by omega)
      exact ⟨.lit (.nat (n1 ^^^ n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
        .nat (by unfold natLimit; omega), ext1.trans ext2⟩
  · simp only [hu8, Bool.false_eq_true, ↓reduceIte] at h0
    have hleCo := (coerceE_spec h0).1
    have hdemS5 : DemandLe s5.demand lp.demand := hleCo.demand.trans hdem
    have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
    have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
    have hneedU64 : lp.demand.needU64Bitwise = true := hdemS5.needU64Bitwise (by rw [hdem5])
    have hu64 : U64Contracts world := lw.u64 (tier_eq_u64_of_needU64Bitwise lw.lowered hneedU64)
    refine eval_coerceE fc lw hwf hkeys hnd hdatas h0 rfl htCore hdem ev
      (Q := fun v => evalRhs P ρ (.prim op [a, b]) = .ok v)
      (fun w0 hm evBody => ?_) hTarget
    simp only [callE, wordE, qualifyExprF, qualifyExpr, qualifyName_u64_to_field,
      qualifyName_u64_from_field, Option.map_some, Aiur.Generic.Expr.map, List.map] at evBody
    obtain ⟨_, wRes, hPre, _, evOp, hToF⟩ := evalExprN_call1_inv evBody
    rcases hop with rfl | rfl | rfl
    · simp only [qualifyName_u64_and] at evOp
      obtain ⟨_, wa, wb, hm1, hm2, _, evWa, evWb, hAnd⟩ := evalExprN_call2_inv evOp
      obtain ⟨_, v1, hm1', _, ev1, hFrom1⟩ := evalExprN_call1_inv evWa
      obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv ev1
      obtain ⟨n1', hn1', hEq1, hu1, rfl⟩ := hu64.from_field _ _ _ _ hFrom1.toEvalFn
      have h1eq : n1 = n1' := fc.natCast_inj56 hn1 hn1' (Value.field.inj hEq1)
      subst h1eq
      obtain ⟨_, v2, hm2', _, ev2, hFrom2⟩ := evalExprN_call1_inv evWb
      obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) ev2
      obtain ⟨n2', hn2', hEq2, hu2, rfl⟩ := hu64.from_field _ _ _ _ hFrom2.toEvalFn
      have h2eq : n2 = n2' := fc.natCast_inj56 hn2 hn2' (Value.field.inj hEq2)
      subst h2eq
      obtain ⟨huRes, rfl⟩ := hu64.and n1 n2 wa wb _ _ _ hu1 hu2 hAnd.toEvalFn
      obtain ⟨hltRes, rfl, rfl⟩ := hu64.to_field (n1 &&& n2) wRes _ _ _ huRes hToF.toEvalFn
      exact ⟨.lit (.nat (n1 &&& n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
        .nat (Nat.lt_min.mpr ⟨hltRes, hltRes⟩), ext1.trans ext2⟩
    · simp only [qualifyName_u64_or] at evOp
      obtain ⟨_, wa, wb, hm1, hm2, _, evWa, evWb, hOr⟩ := evalExprN_call2_inv evOp
      obtain ⟨_, v1, hm1', _, ev1, hFrom1⟩ := evalExprN_call1_inv evWa
      obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv ev1
      obtain ⟨n1', hn1', hEq1, hu1, rfl⟩ := hu64.from_field _ _ _ _ hFrom1.toEvalFn
      have h1eq : n1 = n1' := fc.natCast_inj56 hn1 hn1' (Value.field.inj hEq1)
      subst h1eq
      obtain ⟨_, v2, hm2', _, ev2, hFrom2⟩ := evalExprN_call1_inv evWb
      obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) ev2
      obtain ⟨n2', hn2', hEq2, hu2, rfl⟩ := hu64.from_field _ _ _ _ hFrom2.toEvalFn
      have h2eq : n2 = n2' := fc.natCast_inj56 hn2 hn2' (Value.field.inj hEq2)
      subst h2eq
      obtain ⟨huRes, rfl⟩ := hu64.or n1 n2 wa wb _ _ _ hu1 hu2 hOr.toEvalFn
      obtain ⟨hltRes, rfl, rfl⟩ := hu64.to_field (n1 ||| n2) wRes _ _ _ huRes hToF.toEvalFn
      exact ⟨.lit (.nat (n1 ||| n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
        .nat (Nat.lt_min.mpr ⟨hltRes, hltRes⟩), ext1.trans ext2⟩
    · simp only [qualifyName_u64_xor] at evOp
      obtain ⟨_, wa, wb, hm1, hm2, _, evWa, evWb, hXor⟩ := evalExprN_call2_inv evOp
      obtain ⟨_, v1, hm1', _, ev1, hFrom1⟩ := evalExprN_call1_inv evWa
      obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv ev1
      obtain ⟨n1', hn1', hEq1, hu1, rfl⟩ := hu64.from_field _ _ _ _ hFrom1.toEvalFn
      have h1eq : n1 = n1' := fc.natCast_inj56 hn1 hn1' (Value.field.inj hEq1)
      subst h1eq
      obtain ⟨_, v2, hm2', _, ev2, hFrom2⟩ := evalExprN_call1_inv evWb
      obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) ev2
      obtain ⟨n2', hn2', hEq2, hu2, rfl⟩ := hu64.from_field _ _ _ _ hFrom2.toEvalFn
      have h2eq : n2 = n2' := fc.natCast_inj56 hn2 hn2' (Value.field.inj hEq2)
      subst h2eq
      obtain ⟨huRes, rfl⟩ := hu64.xor n1 n2 wa wb _ _ _ hu1 hu2 hXor.toEvalFn
      obtain ⟨hltRes, rfl, rfl⟩ := hu64.to_field (n1 ^^^ n2) wRes _ _ _ huRes hToF.toEvalFn
      exact ⟨.lit (.nat (n1 ^^^ n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
        .nat (Nat.lt_min.mpr ⟨hltRes, hltRes⟩), ext1.trans ext2⟩

private theorem eval_wrapBool_poly {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} (hkeys : (P.ctors.map (·.key)).Nodup)
    {dDepth : Nat} {locals : Environment F Nat} {condExpr res : Lower.Expr}
    {target : Rep} {st st' : TState} {h h' : Heap F} {r : SourceValue F} {b : Bool}
    {fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr}
    {fL : {α : Type} → Except String α → TLowerM α}
    {fM : (Demand → Demand) → TLowerM Unit}
    (hw : fW { P, cert, feat := scanFeatures P, sched } condExpr target st = .ok (res, st'))
    (hdef : ∀ cx ce tgt s, fW cx ce tgt s =
      (match tgt with
       | .enum ind =>
         match cx.boolEnum? with
         | some (bind, tt, ff) =>
           if bind == ind then
             pure (matchE ce
               [(.literal 0, .construct (enumName ind) (some []) ff []),
                (.wildcard, .construct (enumName ind) (some []) tt [])])
           else fL (throw "wrapBool: enum mismatch")
         | none => fL (throw "wrapBool: Bool enum missing")
       | .obj => do
         fM fun d => { d with needObj := true }
         let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames
           | fL (throw "wrapBool: Bool pins missing")
         pure (matchE ce [(.literal 0, mk ff []), (.wildcard, mk tt [])])
       | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr tgt}")) s)
    (hfL : ∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error err => .error err)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hcond : ∀ v hm, EvalExprN world dDepth [] locals (qualifyExprF F condExpr) h v hm →
      v = .field (if b then (1 : F) else 0) ∧ Heap.Extends h hm)
    (hTarget : ∀ v, Fir.boolVal P b = some v → CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, Fir.boolVal P b = some v ∧ TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  rw [hdef] at hw
  exact eval_wrapBool hkeys hw hfL hfM ev hcond hTarget

private theorem wrapBool_stateLe_poly {cx : TCx} {ce res : Lower.Expr} {target : Rep}
    {st st' : TState}
    {fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr}
    {fL : {α : Type} → Except String α → TLowerM α}
    {fM : (Demand → Demand) → TLowerM Unit}
    (hw : fW cx ce target st = .ok (res, st'))
    (hdef : ∀ cx ce tgt s, fW cx ce tgt s =
      (match tgt with
       | .enum ind =>
         match cx.boolEnum? with
         | some (bind, tt, ff) =>
           if bind == ind then
             pure (matchE ce
               [(.literal 0, .construct (enumName ind) (some []) ff []),
                (.wildcard, .construct (enumName ind) (some []) tt [])])
           else fL (throw "wrapBool: enum mismatch")
         | none => fL (throw "wrapBool: Bool enum missing")
       | .obj => do
         fM fun d => { d with needObj := true }
         let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames
           | fL (throw "wrapBool: Bool pins missing")
         pure (matchE ce [(.literal 0, mk ff []), (.wildcard, mk tt [])])
       | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr tgt}")) s)
    (hfL : ∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error err => .error err)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) :
    TStateLe st st' := by
  rw [hdef] at hw
  cases target with
  | «enum» ind =>
    cases hbe : cx.boolEnum? with
    | none => simp [hbe, hfL, throw, throwThe, MonadExceptOf.throw] at hw
    | some p =>
      simp only [hbe] at hw; split at hw
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨_, rfl⟩ := hw; exact TStateLe.refl _
      · simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw
  | obj =>
    obtain ⟨sM, hleM, _, hw⟩ := tMark_step_inv hw hfM
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    cases hbn : (Lower.Cx.mk cx.P).boolNames with
    | none => simp [hbn, hfL, throw, throwThe, MonadExceptOf.throw] at hw
    | some p =>
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨_, rfl⟩ := hw; exact hleM
  | _ => simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw

private theorem wrapBool_scrutinee_eval_poly {world : World F} {dDepth : Nat}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    {cx : TCx} {ce res : Lower.Expr} {target : Rep} {st st' : TState}
    {fW : TCx → Lower.Expr → Rep → TLowerM Lower.Expr}
    {fL : {α : Type} → Except String α → TLowerM α}
    {fM : (Demand → Demand) → TLowerM Unit}
    (hw : fW cx ce target st = .ok (res, st'))
    (hdef : ∀ cx ce tgt s, fW cx ce tgt s =
      (match tgt with
       | .enum ind =>
         match cx.boolEnum? with
         | some (bind, tt, ff) =>
           if bind == ind then
             pure (matchE ce
               [(.literal 0, .construct (enumName ind) (some []) ff []),
                (.wildcard, .construct (enumName ind) (some []) tt [])])
           else fL (throw "wrapBool: enum mismatch")
         | none => fL (throw "wrapBool: Bool enum missing")
       | .obj => do
         fM fun d => { d with needObj := true }
         let some (tt, ff) := (Lower.Cx.mk cx.P).boolNames
           | fL (throw "wrapBool: Bool pins missing")
         pure (matchE ce [(.literal 0, mk ff []), (.wildcard, mk tt [])])
       | _ => fL (throw s!"wrapBool: unexpected target rep {reprStr tgt}")) s)
    (hfL : ∀ {α} (x : Except String α) s, fL x s = match x with | .ok a => .ok (a, s) | .error err => .error err)
    (hfM : ∀ u s, fM u s = .ok ((), { s with demand := u s.demand }))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ v hm, EvalExprN world dDepth [] locals (qualifyExprF F ce) h v hm := by
  rw [hdef] at hw
  cases target with
  | «enum» ind =>
    cases hbe : cx.boolEnum? with
    | none => simp [hbe, hfL, throw, throwThe, MonadExceptOf.throw] at hw
    | some p =>
      simp only [hbe] at hw; split at hw
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        obtain ⟨v0, hm0, ev0, _⟩ := evalExprN_match_lit_wild_inv ev
        exact ⟨v0, hm0, ev0⟩
      · simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw
  | obj =>
    obtain ⟨_, _, _, hw⟩ := tMark_step_inv hw hfM
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    cases hbn : (Lower.Cx.mk cx.P).boolNames with
    | none => simp [hbn, hfL, throw, throwThe, MonadExceptOf.throw] at hw
    | some p =>
      simp only [hbn, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      obtain ⟨v0, hm0, ev0, _⟩ := evalExprN_match_lit_wild_inv ev
      exact ⟨v0, hm0, ev0⟩
  | _ => simp [hfL, throw, throwThe, MonadExceptOf.throw] at hw

private theorem eval_constSubMatch_poly {world : World F} {d : Nat} {locals : Environment F Nat}
    (fc : FieldCompatible64 F) {fCS : Lower.Expr → Nat → Lower.Expr}
    {tmp : String} {n k : Nat} {h h' : Heap F} {r : SourceValue F}
    (hn : n < natLimit) (hk : k < natLimit)
    (hloc : locals.find? (·.1 == tmp) = some (tmp, .field (n : F)))
    (ev : EvalExprN world d [] locals (qualifyExprF F (fCS (vE tmp) k)) h r h')
    (hdef : ∀ xE m, fCS xE m = constSubMatchE xE m) :
    r = .field ((n - k : Nat) : F) ∧ h' = h := by
  rw [hdef] at ev
  exact evalExprN_constSubMatch fc hn hk hloc ev

private theorem eval_subBorrowFnName {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hneNone : lp.tier ≠ .none) (hneedSub : lp.demand.needSubBorrow56 = true)
    {ra rb : Rep} {n1 n2 : Nat} {d : Nat} {r : SourceValue F} {h h' : Heap F}
    (hfb : (n1 < ra.fieldBound ∧ n2 < rb.fieldBound) ∨ (n1 < rb.fieldBound ∧ n2 < ra.fieldBound))
    (hn1 : n1 < natLimit) (hn2 : n2 < natLimit)
    (hcal : EvalFnN world d (qualifyName (subBorrowFnName ra rb))
      [.field (n1 : F), .field (n2 : F)] h r h') :
    h' = h ∧
    r = .tuple [.field ((n1 - n2 : Nat) : F), .field (if n2 ≤ n1 then (1 : F) else 0)] := by
  unfold subBorrowFnName at hcal
  split at hcal
  · rename_i hu8
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu8
    rw [qualifyName_sub_borrow_u8] at hcal
    exact eval_sub_borrow_u8 fc (lw.byteCheck hneNone) (lw.hasSubBorrowU8 hneedSub)
      (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hcal.toEvalFn
  · split at hcal
    · rename_i hu16
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu16
      rw [qualifyName_sub_borrow_u16] at hcal
      exact eval_sub_borrow_u16 fc (lw.byteCheck hneNone) (lw.hasSubBorrowU16 hneedSub)
        (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
        (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hcal.toEvalFn
    · split at hcal
      · rename_i hu32
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu32
        rw [qualifyName_sub_borrow_u32] at hcal
        exact eval_sub_borrow_u32 fc (lw.byteCheck hneNone) (lw.hasSubBorrowU32 hneedSub)
          (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
          (by rcases hfb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) hcal.toEvalFn
      · rw [qualifyName_sub_borrow_56] at hcal
        exact eval_sub_borrow_56 fc (lw.byteCheck hneNone) (lw.hasSubBorrow56 hneedSub)
          hn1 hn2 hcal.toEvalFn

/-- Backward simulation of `TypedLower.tPrimE` for all 16 non-word `Nat` primitives. -/
theorem eval_tPrimE {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {op : Prim} {as : List Arg} {target : Rep}
    {st st' : TState} {res : Lower.Expr}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hnoW : op.isWord = false)
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (htCore : isNatCoreRep target = true)
    (hprim : tPrimE { P, cert, feat := scanFeatures P, sched } vm op as target st = .ok (res, st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : ∀ v, evalRhs P ρ (.prim op as) = .ok v →
      CoerceTargetOk P cert (scanFeatures P) target v) :
    ∃ v, evalRhs P ρ (.prim op as) = .ok v ∧
      TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
  set cx : TCx := { P, cert, feat := scanFeatures P, sched }
  cases op with
  | word _ _ => simp [Lam.Prim.isWord] at hnoW
  | arr _ =>
    unfold tPrimE at hprim
    dsimp only at hprim
    exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natPred =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, s1, hraw, hprim⟩ := tBind_step_inv hprim
      dsimp only at hprim
      obtain ⟨xa, s2, hco1, hprim⟩ := tBind_step_inv hprim
      obtain ⟨tmp, s3, htmp, hco2⟩ := tBind_step_inv hprim
      have htmpEq : tmp = localName s2.nextLocal ∧ s3 = { s2 with nextLocal := s2.nextLocal + 1 } := by
        have hstep : ∀ (fF : TLowerM String), fF s2 = .ok (tmp, s3) →
            (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
            tmp = localName s2.nextLocal ∧ s3 = { s2 with nextLocal := s2.nextLocal + 1 } := by
          intro fF hf hdef; rw [hdef] at hf; simp only [Except.ok.injEq, Prod.mk.injEq] at hf
          exact ⟨hf.1.symm, hf.2.symm⟩
        exact hstep _ htmp (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := htmpEq
      have hdemS2 : DemandLe s2.demand lp.demand := (coerceE_spec hco2).1.demand.trans hdem
      refine eval_coerceE fc lw hwf hkeys hnd hdatas hco2 rfl htCore hdem ev
        (Q := fun v => evalRhs P ρ (.prim .natPred [a]) = .ok v)
        (fun w0 hm evBody => ?_) hTarget
      simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map] at evBody
      obtain ⟨wa, hm1, evXa, evMatch⟩ := evalExprN_let_bind_inv evBody
      obtain ⟨n, haEv, hfb, hn, rfl, ext1⟩ :=
        eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hraw hco1 hvmCore hdemS2 henv evXa
      obtain ⟨vn, hm2, evV, hbr⟩ := evalExprN_match_lit_wild_inv evMatch
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
      obtain ⟨hl, rfl⟩ := evalExprN_var_inv evV
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨_, rfl⟩ := hl
      rcases hbr with ⟨hn0F, ev0⟩ | ⟨hnNeF, evSub⟩
      · have hn0 : n = 0 := fc.natCast_inj56 hn (by unfold natLimit; omega) (by simpa using Value.field.inj hn0F)
        subst hn0
        simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0
        refine ⟨.lit (.nat 0), by simp [evalRhs, evalArgs, haEv, primResult, natArgs],
          .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), ext1⟩
      · have hnPos : 0 < n := by
          by_contra hle; have hn0 : n = 0 := by omega
          exact hnNeF (by simp [hn0])
        simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
        obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨hll, rfl⟩ := evalExprN_var_inv evL
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hll
        obtain ⟨_, rfl⟩ := hll
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
        simp only [evalBinOp, Except.ok.injEq] at hsub
        rw [← hsub, ← Nat.cast_sub hnPos]
        refine ⟨.lit (.nat (n - 1)), by simp [evalRhs, evalArgs, haEv, primResult, natArgs],
          .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), ext1⟩
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natAdd =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
      dsimp only at hprim
      obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv hprim
      dsimp only at hprim
      obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
      by_cases hfast : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound + rb.fieldBound ≤ natLimit)) = true
      · simp only [hfast, ↓reduceIte] at hprim
        have hsumBound : ra.fieldBound + rb.fieldBound ≤ natLimit := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.2
        have hdemS4 : DemandLe s4.demand lp.demand := (coerceE_spec hprim).1.demand.trans hdem
        have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
        refine eval_coerceE fc lw hwf hkeys hnd hdatas hprim rfl htCore hdem ev
          (Q := fun v => evalRhs P ρ (.prim .natAdd [a, b]) = .ok v)
          (fun w0 hm evAdd => ?_) hTarget
        simp only [addE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evAdd
        obtain ⟨vl, vr, hm1, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
        obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evL
        obtain ⟨n2, hbEv, hfb2, hn2, rfl, ext2⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evR
        simp only [evalBinOp, Except.ok.injEq] at hadd
        rw [← hadd, ← Nat.cast_add]
        have hltSum : n1 + n2 < ra.fieldBound + rb.fieldBound := Nat.add_lt_add hfb1 hfb2
        refine ⟨.lit (.nat (n1 + n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
          .nat (Nat.lt_min.mpr ⟨hltSum, Nat.lt_of_lt_of_le hltSum hsumBound⟩), ext1.trans ext2⟩
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hprim
        have hArgLit : ∀ {k : Nat} {x : Arg} {n : Nat},
            isLitNat k x = true → x.eval ρ = some (.lit (.nat n)) → n = k := by
          intro k x n hlit hev
          cases x with
          | var _ | erased => simp [isLitNat] at hlit
          | lit l =>
            cases l with
            | str _ => simp [isLitNat] at hlit
            | nat m =>
              simp only [isLitNat, beq_iff_eq] at hlit
              simp only [Arg.eval] at hev
              injection hev with h1
              injection h1 with h2
              injection h2 with h3
              exact h3.symm.trans hlit
        by_cases hlit0 : (isLitNat 0 a || isLitNat 0 b) = true
        · simp only [hlit0, ↓reduceIte] at hprim
          have hdemS4 : DemandLe s4.demand lp.demand := (coerceE_spec hprim).1.demand.trans hdem
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
          refine eval_coerceE fc lw hwf hkeys hnd hdatas hprim rfl htCore hdem ev
            (Q := fun v => evalRhs P ρ (.prim .natAdd [a, b]) = .ok v)
            (fun w0 hm evAdd => ?_) hTarget
          simp only [addE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evAdd
          obtain ⟨vl, vr, hm1, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
          obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
            eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evL
          obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
            eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evR
          simp only [evalBinOp, Except.ok.injEq] at hadd
          rw [← hadd, ← Nat.cast_add]
          have hsumLt : n1 + n2 < natLimit := by
            simp only [Bool.or_eq_true] at hlit0
            rcases hlit0 with h0 | h0
            · have := hArgLit h0 haEv; omega
            · have := hArgLit h0 hbEv; omega
          exact ⟨.lit (.nat (n1 + n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
            .nat (Nat.lt_min.mpr ⟨hsumLt, hsumLt⟩), ext1.trans ext2⟩
        · simp only [hlit0, Bool.false_eq_true, ↓reduceIte] at hprim
          by_cases hlit1 : (isLitNat 1 a || isLitNat 1 b) = true
          · simp only [hlit1, ↓reduceIte] at hprim
            obtain ⟨tmp, s5, htmp, hco2⟩ := tBind_step_inv hprim
            have htmpEq : tmp = localName s4.nextLocal ∧ s5 = { s4 with nextLocal := s4.nextLocal + 1 } := by
              have hstep : ∀ (fF : TLowerM String), fF s4 = .ok (tmp, s5) →
                  (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
                  tmp = localName s4.nextLocal ∧ s5 = { s4 with nextLocal := s4.nextLocal + 1 } := by
                intro fF hf hdef; rw [hdef] at hf; simp only [Except.ok.injEq, Prod.mk.injEq] at hf
                exact ⟨hf.1.symm, hf.2.symm⟩
              exact hstep _ htmp (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := htmpEq
            have hle45 : TStateLe s4 { s4 with nextLocal := s4.nextLocal + 1 } :=
              ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩
            have hdemS4 : DemandLe s4.demand lp.demand := (hle45.trans (coerceE_spec hco2).1).demand.trans hdem
            have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
            refine eval_coerceE fc lw hwf hkeys hnd hdatas hco2 rfl htCore hdem ev
              (Q := fun v => evalRhs P ρ (.prim .natAdd [a, b]) = .ok v)
              (fun w0 hm evBody => ?_) hTarget
            simp only [letE, addE, seqE, subE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at evBody
            obtain ⟨wSum, hm1, evAdd, evSeq⟩ := evalExprN_let_bind_inv evBody
            obtain ⟨vl, vr, hm0, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
            obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evL
            obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evR
            simp only [evalBinOp, Except.ok.injEq] at hadd
            obtain ⟨_, hm2, evDiv, evRet⟩ := evalExprN_let_wildcard_inv evSeq
            obtain ⟨vOne, vDiff, hmDiv, evOne, evDiff, hdiv⟩ := evalExprN_binary_inv evDiv
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evOne
            obtain ⟨vT, vLim, hmSub, evT, evLim, hsub⟩ := evalExprN_binary_inv evDiff
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evT
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evLim
            rw [← hadd] at hsub
            simp only [evalBinOp, Except.ok.injEq] at hsub
            rw [← hsub] at hdiv
            simp only [evalBinOp] at hdiv
            have hne0 : (n1 : F) + (n2 : F) - (natLimit : F) ≠ 0 := by
              intro h0; simp [h0] at hdiv
            have hsumLe : n1 + n2 ≤ natLimit := by
              simp only [Bool.or_eq_true] at hlit1
              rcases hlit1 with h1 | h1
              · have := hArgLit h1 haEv; omega
              · have := hArgLit h1 hbEv; omega
            have hsumLt : n1 + n2 < natLimit := by
              by_cases heq : n1 + n2 = natLimit
              · exfalso; apply hne0
                rw [← Nat.cast_add, heq, sub_self]
              · omega
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            rw [← hadd, ← Nat.cast_add]
            exact ⟨.lit (.nat (n1 + n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
              .nat (Nat.lt_min.mpr ⟨hsumLt, hsumLt⟩), ext1.trans ext2⟩
          · simp only [hlit1, Bool.false_eq_true, ↓reduceIte] at hprim
            obtain ⟨s5, hle5, hdem5, hprim⟩ := tMark_step_inv hprim (fun _ _ => rfl)
              (fun _ => by constructor <;> first | exact id | (intro _; rfl))
            obtain ⟨tmp, s6, htmp, hco2⟩ := tBind_step_inv hprim
            have htmpEq : tmp = localName s5.nextLocal ∧ s6 = { s5 with nextLocal := s5.nextLocal + 1 } := by
              have hstep : ∀ (fF : TLowerM String), fF s5 = .ok (tmp, s6) →
                  (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
                  tmp = localName s5.nextLocal ∧ s6 = { s5 with nextLocal := s5.nextLocal + 1 } := by
                intro fF hf hdef; rw [hdef] at hf; simp only [Except.ok.injEq, Prod.mk.injEq] at hf
                exact ⟨hf.1.symm, hf.2.symm⟩
              exact hstep _ htmp (fun _ => rfl)
            obtain ⟨rfl, rfl⟩ := htmpEq
            have hle56 : TStateLe s5 { s5 with nextLocal := s5.nextLocal + 1 } :=
              ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩
            have hdemS5 : DemandLe s5.demand lp.demand := (hle56.trans (coerceE_spec hco2).1).demand.trans hdem
            have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
            have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
            have hneed56 : lp.demand.needCheckU56 = true := hdemS5.needCheckU56 (by rw [hdem5])
            have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneed56])
            refine eval_coerceE fc lw hwf hkeys hnd hdatas hco2 rfl htCore hdem ev
              (Q := fun v => evalRhs P ρ (.prim .natAdd [a, b]) = .ok v)
              (fun w0 hm evBody => ?_) hTarget
            simp only [letE, addE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyName_check_u56, Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
              List.map] at evBody
            obtain ⟨wSum, hm1, evAdd, evSeq⟩ := evalExprN_let_bind_inv evBody
            obtain ⟨vl, vr, hm0, evL, evR, hadd⟩ := evalExprN_binary_inv evAdd
            obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evL
            obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evR
            simp only [evalBinOp, Except.ok.injEq] at hadd
            obtain ⟨_, hm2, evChk, evRet⟩ := evalExprN_let_wildcard_inv evSeq
            obtain ⟨_, vChk, _, _, evV1, hcal⟩ := evalExprN_call1_inv evChk
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evV1
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl1
            obtain ⟨_, rfl⟩ := hl1
            obtain ⟨_, rfl, m, hmLt, hmEq⟩ :=
              eval_check_u56 (lw.byteCheck hneNone) (lw.hasCheckU56 (Or.inl hneed56)) hcal.toEvalFn
            have hsumEq : n1 + n2 = m := by
              apply fc.natCast_inj
              · unfold fieldBound64 natLimit at *; omega
              · unfold fieldBound64 natLimit at *; omega
              · rw [Nat.cast_add]
                exact Value.field.inj (hadd.trans hmEq)
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evRet
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            rw [hmEq, ← hsumEq]
            have hsumLt : n1 + n2 < natLimit := hsumEq ▸ hmLt
            exact ⟨.lit (.nat (n1 + n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
              .nat (Nat.lt_min.mpr ⟨hsumLt, hsumLt⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natSub =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
      dsimp only at hprim
      obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv hprim
      have hsubSlow :
          (do let (eb, rb) ← tArgRaw cx vm b
              let xb ← coerceE cx rb (.nat natLimit) eb
              let _ ← (fun s => .ok ((), { s with demand := { s.demand with needSubBorrow56 := true } }) : TLowerM Unit)
              let sbName := subBorrowFnName ra rb
              coerceE cx (.nat ra.fieldBound) target (.project (callE sbName [xa, xb]) 0)) s2 = .ok (res, st') →
          ∃ v, evalRhs P ρ (.prim .natSub [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro hslow
        obtain ⟨⟨eb, rb⟩, s3, hrawB, hslow⟩ := tBind_step_inv hslow
        dsimp only at hslow
        obtain ⟨xb, s4, hcoB, hslow⟩ := tBind_step_inv hslow
        obtain ⟨_, s5, hmk, hco2⟩ := tBind_step_inv hslow
        simp only [Except.ok.injEq, Prod.mk.injEq] at hmk
        obtain ⟨_, rfl⟩ := hmk
        have hdemS5 : DemandLe { s4 with demand := { s4.demand with needSubBorrow56 := true } }.demand lp.demand :=
          (coerceE_spec hco2).1.demand.trans hdem
        have hdemS4 : DemandLe s4.demand lp.demand :=
          (by constructor <;> first | exact id | (intro _; rfl) : DemandLe s4.demand _).trans hdemS5
        have hdemS2 : DemandLe s2.demand lp.demand :=
          ((tArgRaw_spec hrawB).1.trans (coerceE_spec hcoB).1).demand.trans hdemS4
        have hneedSub : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 rfl
        have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedSub])
        refine eval_coerceE fc lw hwf hkeys hnd hdatas hco2 rfl htCore hdem ev
          (Q := fun v => evalRhs P ρ (.prim .natSub [a, b]) = .ok v)
          (fun w0 hm evBody => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr, Option.map_some,
          Aiur.Generic.Expr.map, List.map] at evBody
        obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evBody
        obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evCall
        obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evA
        obtain ⟨n2, hbEv, hfb2, hn2, rfl, ext2⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evB
        obtain ⟨rfl, hvtEq⟩ :=
          eval_subBorrowFnName fc lw hneNone hneedSub (Or.inl ⟨hfb1, hfb2⟩) hn1 hn2 hcal
        have hvt := Value.tuple.inj hvtEq; subst hvt
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hproj
        subst hproj
        exact ⟨.lit (.nat (n1 - n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
          .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), ext1.trans ext2⟩
      have hsubSlowPoly : ∀ (fM : (Demand → Demand) → TLowerM Unit),
          (do let (eb, rb) ← tArgRaw cx vm b
              let xb ← coerceE cx rb (.nat natLimit) eb
              fM fun d => { d with needSubBorrow56 := true }
              let sbName := subBorrowFnName ra rb
              coerceE cx (.nat ra.fieldBound) target (.project (callE sbName [xa, xb]) 0)) s2 = .ok (res, st') →
          (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
          ∃ v, evalRhs P ρ (.prim .natSub [a, b]) = .ok v ∧
            TVR P cert (scanFeatures P) h' target v r ∧ Heap.Extends h h' := by
        intro fM hs hfM
        apply hsubSlow
        have hEq : fM (fun d => { d with needSubBorrow56 := true }) =
            (fun s => .ok ((), { s with demand := { s.demand with needSubBorrow56 := true } }) : TLowerM Unit) := by
          funext s; exact hfM _ s
        rwa [hEq] at hs
      cases b with
      | lit l =>
        cases l with
        | nat k =>
          cases k with
          | zero =>
            have hdemS2 : DemandLe s2.demand lp.demand := (coerceE_spec hprim).1.demand.trans hdem
            refine eval_coerceE fc lw hwf hkeys hnd hdatas hprim rfl htCore hdem ev
              (Q := fun v => evalRhs P ρ (.prim .natSub [a, .lit (.nat 0)]) = .ok v)
              (fun w0 hm evXa => ?_) hTarget
            obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evXa
            exact ⟨.lit (.nat n1),
              by simp only [evalRhs, evalArgs, haEv]; simp [Arg.eval, primResult, natArgs],
              .nat (Nat.lt_min.mpr ⟨hfb1, hn1⟩), ext1⟩
          | succ k' =>
            by_cases hle4 : k' + 1 ≤ 4
            · simp only [hle4, ↓reduceIte] at hprim
              obtain ⟨tmp, s3, htmp, hco2⟩ := tBind_step_inv hprim
              have htmpEq : tmp = localName s2.nextLocal ∧ s3 = { s2 with nextLocal := s2.nextLocal + 1 } := by
                have hstep : ∀ (fF : TLowerM String), fF s2 = .ok (tmp, s3) →
                    (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
                    tmp = localName s2.nextLocal ∧ s3 = { s2 with nextLocal := s2.nextLocal + 1 } := by
                  intro fF hf hdef; rw [hdef] at hf; simp only [Except.ok.injEq, Prod.mk.injEq] at hf
                  exact ⟨hf.1.symm, hf.2.symm⟩
                exact hstep _ htmp (fun _ => rfl)
              obtain ⟨rfl, rfl⟩ := htmpEq
              have hdemS2 : DemandLe s2.demand lp.demand := (coerceE_spec hco2).1.demand.trans hdem
              refine eval_coerceE fc lw hwf hkeys hnd hdatas hco2 rfl htCore hdem ev
                (Q := fun v => evalRhs P ρ (.prim .natSub [a, .lit (.nat (k' + 1))]) = .ok v)
                (fun w0 hm evBody => ?_) hTarget
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at evBody
              obtain ⟨wa, hm1, evXa, evCS⟩ := evalExprN_let_bind_inv evBody
              obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
                eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evXa
              obtain ⟨rfl, rfl⟩ :=
                eval_constSubMatch_poly fc hn1 (by unfold natLimit; omega)
                  (by simp : ((localName s2.nextLocal, Value.field (n1 : F)) :: locals).find? (·.1 == localName s2.nextLocal) = _)
                  evCS (fun _ _ => rfl)
              exact ⟨.lit (.nat (n1 - (k' + 1))),
                by simp only [evalRhs, evalArgs, haEv]; simp [Arg.eval, primResult, natArgs],
                .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), ext1⟩
            · simp only [hle4, ↓reduceIte] at hprim
              exact hsubSlowPoly _ hprim (fun _ _ => rfl)
        | str _ => exact hsubSlowPoly _ hprim (fun _ _ => rfl)
      | var _ | erased => exact hsubSlowPoly _ hprim (fun _ _ => rfl)
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natMul =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
      dsimp only at hprim
      obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv hprim
      dsimp only at hprim
      obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
      by_cases hfast : (ra.isFieldNat && rb.isFieldNat && decide (ra.fieldBound * rb.fieldBound ≤ natLimit)) = true
      · simp only [hfast, ↓reduceIte] at hprim
        have hmulBound : ra.fieldBound * rb.fieldBound ≤ natLimit := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.2
        have hdemS4 : DemandLe s4.demand lp.demand := (coerceE_spec hprim).1.demand.trans hdem
        have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
        refine eval_coerceE fc lw hwf hkeys hnd hdatas hprim rfl htCore hdem ev
          (Q := fun v => evalRhs P ρ (.prim .natMul [a, b]) = .ok v)
          (fun w0 hm evMul => ?_) hTarget
        simp only [mulE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evMul
        obtain ⟨vl, vr, hm1, evL, evR, hmul⟩ := evalExprN_binary_inv evMul
        obtain ⟨n1, haEv, hfb1, hn1, rfl, ext1⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evL
        obtain ⟨n2, hbEv, hfb2, hn2, rfl, ext2⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evR
        simp only [evalBinOp, Except.ok.injEq] at hmul
        rw [← hmul, ← Nat.cast_mul]
        have hltProd : n1 * n2 < ra.fieldBound * rb.fieldBound :=
          Fir.Proof.Shape.mul_lt_mul_of_lt hfb1 hfb2
        refine ⟨.lit (.nat (n1 * n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
          .nat (Nat.lt_min.mpr ⟨hltProd, Nat.lt_of_lt_of_le hltProd hmulBound⟩), ext1.trans ext2⟩
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hprim
        obtain ⟨s5, hle5, hdem5, hco2⟩ := tMark_step_inv hprim (fun _ _ => rfl)
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        have hdemS5 : DemandLe s5.demand lp.demand := (coerceE_spec hco2).1.demand.trans hdem
        have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
        have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
        have hneedMul : lp.demand.needMul56 = true := hdemS5.needMul56 (by rw [hdem5])
        have hneedU56 : lp.demand.needCheckU56 = true := hdemS5.needCheckU56 (by rw [hdem5])
        have hneedU24 : lp.demand.needCheckU24 = true := hdemS5.needCheckU24 (by rw [hdem5])
        have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedMul])
        refine eval_coerceE fc lw hwf hkeys hnd hdatas hco2 rfl htCore hdem ev
          (Q := fun v => evalRhs P ρ (.prim .natMul [a, b]) = .ok v)
          (fun w0 hm evBody => ?_) hTarget
        simp only [callE, qualifyExprF, qualifyExpr, qualifyName_mul_56, Option.map_some,
          Aiur.Generic.Expr.map, List.map] at evBody
        obtain ⟨_, va, vb, hm1, hm2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evBody
        obtain ⟨n1, haEv, _, hn1, rfl, ext1⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evA
        obtain ⟨n2, hbEv, _, hn2, rfl, ext2⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend ext1) evB
        obtain ⟨rfl, hprodLt, rfl⟩ :=
          eval_mul_56 fc (lw.byteCheck hneNone) (lw.hasSplit32_24 hneedMul)
            (lw.hasCheckU24 (Or.inl hneedU24)) (lw.hasCheckU56 (Or.inl hneedU56))
            (lw.hasMul56 hneedMul) hn1 hn2 hcal.toEvalFn
        exact ⟨.lit (.nat (n1 * n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
          .nat (Nat.lt_min.mpr ⟨hprodLt, hprodLt⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natDiv =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact eval_tPrimE_divmod (isMod := false) fc lw hwf hkeys hnd hdatas hvmCore hlocVm htCore
        hdem henv hprim ev hTarget
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natMod =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact eval_tPrimE_divmod (isMod := true) fc lw hwf hkeys hnd hdatas hvmCore hlocVm htCore
        hdem henv hprim ev hTarget
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natPow =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, h1, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, h2, hprim⟩ := tBind_step_inv hprim
      obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv hprim (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec h2).1.demand.trans hdemS2
      have hneedPow : lp.demand.needPow56 = true := hdemS3.needPow56 (by rw [hdem3])
      have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
      have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
      have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
      have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
      have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
      have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedDm])
      refine eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
        (Q := fun v => evalRhs P ρ (.prim .natPow [a, b]) = .ok v)
        (fun w0 hm evBody => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr, qualifyName_pow_56, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at evBody
      obtain ⟨_, va, vb, _, _, _, evA, evB, hcal⟩ := evalExprN_call2_inv evBody
      obtain ⟨n1, haEv, hn1, rfl, ext1⟩ := eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h1 hvmCore hdemS1 henv evA
      obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ :=
        eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h2 hvmCore hdemS2 (henv.extend ext1) evB
      obtain ⟨rfl, hlt, rfl⟩ :=
        eval_pow_56 fc (lw.byteCheck hneNone) (lw.hasSplit32_24 hneedMul)
          (lw.hasCheckU24 (Or.inl hneedU24)) (lw.hasCheckU56 (Or.inl hneedU56))
          (lw.hasSubBorrow56 hneedSub) (lw.hasMul56 hneedMul) (lw.hasDivMod56 hneedDm)
          (lw.hasPow56Loop hneedPow) (lw.hasPow56 hneedPow) hn1 hn2 hcal.toEvalFn
      exact ⟨.lit (.nat (n1 ^ n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
        .nat (Nat.lt_min.mpr ⟨hlt, hlt⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natGcd =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, h1, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, h2, hprim⟩ := tBind_step_inv hprim
      obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv hprim (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec h2).1.demand.trans hdemS2
      have hneedGcd : lp.demand.needGcd56 = true := hdemS3.needGcd56 (by rw [hdem3])
      have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
      have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
      have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
      have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
      have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
      have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedDm])
      refine eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
        (Q := fun v => evalRhs P ρ (.prim .natGcd [a, b]) = .ok v)
        (fun w0 hm evBody => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr, qualifyName_gcd_56, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at evBody
      obtain ⟨_, va, vb, _, _, _, evA, evB, hcal⟩ := evalExprN_call2_inv evBody
      obtain ⟨n1, haEv, hn1, rfl, ext1⟩ := eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h1 hvmCore hdemS1 henv evA
      obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ :=
        eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h2 hvmCore hdemS2 (henv.extend ext1) evB
      obtain ⟨rfl, hlt, rfl⟩ :=
        eval_gcd_56 fc (lw.byteCheck hneNone) (lw.hasSplit32_24 hneedMul)
          (lw.hasCheckU24 (Or.inl hneedU24)) (lw.hasCheckU56 (Or.inl hneedU56))
          (lw.hasSubBorrow56 hneedSub) (lw.hasMul56 hneedMul) (lw.hasDivMod56 hneedDm)
          (lw.hasGcd56 hneedGcd) hn1 hn2 hcal.toEvalFn
      exact ⟨.lit (.nat (Nat.gcd n1 n2)), by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs],
        .nat (Nat.lt_min.mpr ⟨hlt, hlt⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natShl =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, h1, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, h2, hprim⟩ := tBind_step_inv hprim
      obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv hprim (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec h2).1.demand.trans hdemS2
      have hneedShl : lp.demand.needShl56 = true := hdemS3.needShl56 (by rw [hdem3])
      have hneedPow : lp.demand.needPow56 = true := hdemS3.needPow56 (by rw [hdem3])
      have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
      have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
      have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
      have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
      have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
      have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedDm])
      refine eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
        (Q := fun v => evalRhs P ρ (.prim .natShl [a, b]) = .ok v)
        (fun w0 hm evBody => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr, qualifyName_shl_56, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at evBody
      obtain ⟨_, va, vb, _, _, _, evA, evB, hcal⟩ := evalExprN_call2_inv evBody
      obtain ⟨n1, haEv, hn1, rfl, ext1⟩ := eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h1 hvmCore hdemS1 henv evA
      obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ :=
        eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h2 hvmCore hdemS2 (henv.extend ext1) evB
      obtain ⟨rfl, hlt, rfl⟩ :=
        eval_shl_56 fc (lw.byteCheck hneNone) (lw.hasSplit32_24 hneedMul)
          (lw.hasCheckU24 (Or.inl hneedU24)) (lw.hasCheckU56 (Or.inl hneedU56))
          (lw.hasSubBorrow56 hneedSub) (lw.hasMul56 hneedMul) (lw.hasDivMod56 hneedDm)
          (lw.hasPow56Loop hneedPow) (lw.hasPow56 hneedPow) (lw.hasShl56 hneedShl)
          hn1 hn2 hcal.toEvalFn
      exact ⟨.lit (.nat (Nat.shiftLeft n1 n2)),
        by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, Nat.shiftLeft_eq],
        .nat (Nat.lt_min.mpr ⟨hlt, hlt⟩), ext1.trans ext2⟩
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natShr =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · obtain ⟨xa, s1, h1, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, h2, hprim⟩ := tBind_step_inv hprim
      obtain ⟨s3, hle3, hdem3, hco⟩ := tMark_step_inv hprim (fun _ _ => rfl)
        (fun _ => by constructor <;> first | exact id | (intro _; rfl))
      have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
      have hdemS2 : DemandLe s2.demand lp.demand := hle3.demand.trans hdemS3
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec h2).1.demand.trans hdemS2
      have hneedShr : lp.demand.needShr56 = true := hdemS3.needShr56 (by rw [hdem3])
      have hneedPow : lp.demand.needPow56 = true := hdemS3.needPow56 (by rw [hdem3])
      have hneedDm : lp.demand.needDivMod56 = true := hdemS3.needDivMod56 (by rw [hdem3])
      have hneedMul : lp.demand.needMul56 = true := hdemS3.needMul56 (by rw [hdem3])
      have hneedU56 : lp.demand.needCheckU56 = true := hdemS3.needCheckU56 (by rw [hdem3])
      have hneedU24 : lp.demand.needCheckU24 = true := hdemS3.needCheckU24 (by rw [hdem3])
      have hneedSub : lp.demand.needSubBorrow56 = true := hdemS3.needSubBorrow56 (by rw [hdem3])
      have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedDm])
      refine eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
        (Q := fun v => evalRhs P ρ (.prim .natShr [a, b]) = .ok v)
        (fun w0 hm evBody => ?_) hTarget
      simp only [callE, qualifyExprF, qualifyExpr, qualifyName_shr_56, Option.map_some,
        Aiur.Generic.Expr.map, List.map] at evBody
      obtain ⟨_, va, vb, _, _, _, evA, evB, hcal⟩ := evalExprN_call2_inv evBody
      obtain ⟨n1, haEv, hn1, rfl, ext1⟩ := eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h1 hvmCore hdemS1 henv evA
      obtain ⟨n2, hbEv, hn2, rfl, ext2⟩ :=
        eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h2 hvmCore hdemS2 (henv.extend ext1) evB
      obtain ⟨rfl, hlt, rfl⟩ :=
        eval_shr_56 fc (lw.byteCheck hneNone) (lw.hasSplit32_24 hneedMul)
          (lw.hasCheckU24 (Or.inl hneedU24)) (lw.hasCheckU56 (Or.inl hneedU56))
          (lw.hasSubBorrow56 hneedSub) (lw.hasMul56 hneedMul) (lw.hasDivMod56 hneedDm)
          (lw.hasPow56Loop hneedPow) (lw.hasPow56 hneedPow) (lw.hasShr56 hneedShr)
          hn1 hn2 hcal.toEvalFn
      refine ⟨.lit (.nat (Nat.shiftRight n1 n2)), ?_,
        .nat (Nat.lt_min.mpr ⟨hlt, hlt⟩), ext1.trans ext2⟩
      simp only [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, Option.map_some, Lam.Prim.sem,
        Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Sem.Result.ok.injEq, Fir.Val.lit.injEq,
        Lit.nat.injEq]
      change (if n1.log2 < n2 then 0 else n1 / 2 ^ n2) = n1 >>> n2
      rw [Nat.shiftRight_eq_div_pow]
      split
      · rename_i hlog
        cases n1 with
        | zero => simp
        | succ m =>
          exact (Nat.div_eq_of_lt ((Nat.log2_lt (by omega)).mp hlog)).symm
      · rfl
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natBeq =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · have hw64 : (argIsW64Var vm a || argIsW64Var vm b) = false := by
        simp [argIsW64Var_eq_false hvmCore]
      simp only [hw64, Bool.false_eq_true, ↓reduceIte] at hprim
      obtain ⟨xa, s1, h1, hprim⟩ := tBind_step_inv hprim
      obtain ⟨xb, s2, h2, hwrap⟩ := tBind_step_inv hprim
      have hleWrap : TStateLe s2 st' :=
        wrapBool_stateLe_poly hwrap (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      have hdemS2 : DemandLe s2.demand lp.demand := hleWrap.demand.trans hdem
      have hdemS1 : DemandLe s1.demand lp.demand := (tArgE_spec h2).1.demand.trans hdemS2
      have hcondExist : ∃ n1 n2, a.eval ρ = some (.lit (.nat n1)) ∧ b.eval ρ = some (.lit (.nat n2)) ∧
          ∀ v hm, EvalExprN world dDepth [] locals
            (qualifyExprF F (matchE (subE xa xb) [(.literal 0, litE 1), (.wildcard, litE 0)])) h v hm →
            v = .field (if (n1 == n2) then (1 : F) else 0) ∧ Heap.Extends h hm := by
        obtain ⟨v0, hm0, ev0⟩ :=
          wrapBool_scrutinee_eval_poly hwrap (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ev
        obtain ⟨vs0, hms0, evSub0, _⟩ := evalExprN_match_lit_wild_inv ev0
        simp only [subE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub0
        obtain ⟨_, _, _, evA0, evB0, _⟩ := evalExprN_binary_inv evSub0
        obtain ⟨n1, haEv, hn1, _, ext10⟩ := eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h1 hvmCore hdemS1 henv evA0
        obtain ⟨n2, hbEv, hn2, _, _⟩ := eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h2 hvmCore hdemS2 (henv.extend ext10) evB0
        refine ⟨n1, n2, haEv, hbEv, fun v hm evC => ?_⟩
        obtain ⟨vs, hms, evSub, hbr⟩ := evalExprN_match_lit_wild_inv evC
        simp only [subE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
        obtain ⟨vl, vr, hm1, evA, evB, hsub⟩ := evalExprN_binary_inv evSub
        obtain ⟨n1', haEv', hn1', rfl, ext1⟩ := eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h1 hvmCore hdemS1 henv evA
        obtain ⟨n2', hbEv', hn2', rfl, ext2⟩ := eval_tArgE_to_nat fc lw hwf hkeys hnd hdatas h2 hvmCore hdemS2 (henv.extend ext1) evB
        rw [haEv, Option.some.injEq] at haEv'; cases haEv'
        rw [hbEv, Option.some.injEq] at hbEv'; cases hbEv'
        simp only [evalBinOp, Except.ok.injEq] at hsub
        rcases hbr with ⟨h0, ev1⟩ | ⟨hne, ev0'⟩
        · have heqF : (n1 : F) = (n2 : F) := sub_eq_zero.mp (by simpa using Value.field.inj (hsub.trans h0))
          have heqN : n1 = n2 := fc.natCast_inj56 hn1 hn2 heqF
          subst heqN
          simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
          exact ⟨by simp, ext1.trans ext2⟩
        · have hneN : n1 ≠ n2 := fun hEq => by
            subst hEq; exact hne (by simp [← hsub])
          simp only [litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0'
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev0'
          have hbf : (n1 == n2) = false := beq_false_of_ne hneN
          exact ⟨by simp [hbf], ext1.trans ext2⟩
      obtain ⟨n1, n2, haEv, hbEv, hcond⟩ := hcondExist
      obtain ⟨v, hbv, htvr, ext⟩ :=
        eval_wrapBool_poly hkeys hwrap (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          ev hcond (fun v hv => hTarget v (by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hv, Sem.Result.ofOption]))
      exact ⟨v, by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hbv, Sem.Result.ofOption], htvr, ext⟩
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natBle =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · have hw64 : (argIsW64Var vm a || argIsW64Var vm b) = false := by
        simp [argIsW64Var_eq_false hvmCore]
      simp only [hw64, Bool.false_eq_true, ↓reduceIte] at hprim
      cases hkb : smallLitNat? 3 b with
      | some k =>
        simp only [hkb] at hprim
        obtain ⟨rfl, hk3⟩ := smallLitNat?_eq_some hkb
        obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
        dsimp only at hprim
        obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv hprim
        obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv hprim
        dsimp only at hprim
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprim
        obtain ⟨rfl, rfl⟩ := hprim
        have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_spec hbp).1.demand.trans hdem
        obtain ⟨_, _, evX, hcont⟩ :=
          evalExprN_constCmpExpr fc (by unfold natLimit; omega) ev
        obtain ⟨n1, haEv, _, hn1, rfl, extA⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evX
        have evBool := hcont n1 hn1 rfl
        have hltEq : decide (n1 < k + 1) = decide (n1 ≤ k) := by simp only [Nat.lt_succ_iff]
        rw [hltEq] at evBool
        have hbEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
        obtain ⟨v, hbv, htvr, rfl⟩ := eval_boolPairExpr hkeys hbp evBool
          (fun v hv => hTarget v (by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hv, Sem.Result.ofOption]))
        exact ⟨v, by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hbv, Sem.Result.ofOption], htvr, extA⟩
      | none =>
        simp only [hkb] at hprim
        cases hka : smallLitNat? 3 a with
        | some k =>
          simp only [hka] at hprim
          obtain ⟨rfl, hk3⟩ := smallLitNat?_eq_some hka
          obtain ⟨⟨eb, rb⟩, s1, hrawB, hprim⟩ := tBind_step_inv hprim
          dsimp only at hprim
          obtain ⟨xb, s2, hcoB, hprim⟩ := tBind_step_inv hprim
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv hprim
          dsimp only at hprim
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprim
          obtain ⟨rfl, rfl⟩ := hprim
          have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_spec hbp).1.demand.trans hdem
          obtain ⟨_, _, evX, hcont⟩ :=
            evalExprN_constCmpExpr fc (by unfold natLimit; omega) ev
          obtain ⟨n2, hbEv, _, hn2, rfl, extB⟩ :=
            eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS2 henv evX
          have evBool := hcont n2 hn2 rfl
          have hflip : (if decide (n2 < k) then ffE else ttE) = (if decide (k ≤ n2) then ttE else ffE) := by
            by_cases hle : k ≤ n2
            · have hnot : ¬ n2 < k := by omega
              simp [hle, hnot]
            · have hlt : n2 < k := by omega
              simp [hle, hlt]
          rw [hflip] at evBool
          have haEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
          obtain ⟨v, hbv, htvr, rfl⟩ := eval_boolPairExpr hkeys hbp evBool
            (fun v hv => hTarget v (by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hv, Sem.Result.ofOption]))
          exact ⟨v, by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hbv, Sem.Result.ofOption], htvr, extB⟩
        | none =>
          simp only [hka] at hprim
          obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
          dsimp only at hprim
          obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv hprim
          dsimp only at hprim
          obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv hprim
          obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
          obtain ⟨s5, hle5, hdem5, hwrap⟩ := tMark_step_inv hprim (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          have hleWrap : TStateLe s5 st' :=
            wrapBool_stateLe_poly hwrap (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          have hdemS5 : DemandLe s5.demand lp.demand := hleWrap.demand.trans hdem
          have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
          have hneedSub : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hdem5])
          have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedSub])
          set sbName := subBorrowFnName ra rb
          have hcondExist : ∃ n1 n2, a.eval ρ = some (.lit (.nat n1)) ∧ b.eval ρ = some (.lit (.nat n2)) ∧
              ∀ v hm, EvalExprN world dDepth [] locals
                (qualifyExprF F (.project (callE sbName [xb, xa]) 1)) h v hm →
                v = .field (if decide (n1 ≤ n2) then (1 : F) else 0) ∧ Heap.Extends h hm := by
            obtain ⟨v0, hm0, ev0⟩ :=
              wrapBool_scrutinee_eval_poly hwrap (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ev
            simp only [callE, qualifyExprF, qualifyExpr, Option.map_some,
              Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨_, evCall0, _⟩ := evalExprN_project_inv ev0
            obtain ⟨_, _, _, _, _, _, evB0, evA0, _⟩ := evalExprN_call2_inv evCall0
            obtain ⟨n2, hbEv, _, hn2, _, extB0⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 henv evB0
            obtain ⟨n1, haEv, _, hn1, _, _⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 (henv.extend extB0) evA0
            refine ⟨n1, n2, haEv, hbEv, fun v hm evC => ?_⟩
            simp only [callE, qualifyExprF, qualifyExpr, Option.map_some,
              Aiur.Generic.Expr.map, List.map] at evC
            obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evC
            obtain ⟨_, vb, va, _, hm2, _, evB, evA, hcal⟩ := evalExprN_call2_inv evCall
            obtain ⟨n2', hbEv', hfb2, hn2', rfl, extB⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 henv evB
            obtain ⟨n1', haEv', hfb1, hn1', rfl, extA⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 (henv.extend extB) evA
            rw [haEv, Option.some.injEq] at haEv'; cases haEv'
            rw [hbEv, Option.some.injEq] at hbEv'; cases hbEv'
            obtain ⟨rfl, hvtEq⟩ :=
              eval_subBorrowFnName fc lw hneNone hneedSub (Or.inr ⟨hfb2, hfb1⟩) hn2' hn1' hcal
            have hvt := Value.tuple.inj hvtEq; subst hvt
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
            subst hproj
            exact ⟨by by_cases hle : n1 ≤ n2 <;> simp [hle], extB.trans extA⟩
          obtain ⟨n1, n2, haEv, hbEv, hcond⟩ := hcondExist
          obtain ⟨v, hbv, htvr, ext⟩ :=
            eval_wrapBool_poly hkeys hwrap (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              ev hcond (fun v hv => hTarget v (by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hv, Sem.Result.ofOption]))
          exact ⟨v, by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hbv, Sem.Result.ofOption], htvr, ext⟩
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natBlt =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · have hw64 : (argIsW64Var vm a || argIsW64Var vm b) = false := by
        simp [argIsW64Var_eq_false hvmCore]
      simp only [hw64, Bool.false_eq_true, ↓reduceIte] at hprim
      cases hkb : smallLitNat? 4 b with
      | some k =>
        simp only [hkb] at hprim
        obtain ⟨rfl, hk4⟩ := smallLitNat?_eq_some hkb
        obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
        dsimp only at hprim
        obtain ⟨xa, s2, hcoA, hprim⟩ := tBind_step_inv hprim
        obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv hprim
        dsimp only at hprim
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprim
        obtain ⟨rfl, rfl⟩ := hprim
        have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_spec hbp).1.demand.trans hdem
        obtain ⟨_, _, evX, hcont⟩ :=
          evalExprN_constCmpExpr fc (by unfold natLimit; omega) ev
        obtain ⟨n1, haEv, _, hn1, rfl, extA⟩ :=
          eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS2 henv evX
        have evBool := hcont n1 hn1 rfl
        have hbEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
        obtain ⟨v, hbv, htvr, rfl⟩ := eval_boolPairExpr hkeys hbp evBool
          (fun v hv => hTarget v (by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hv, Sem.Result.ofOption]))
        exact ⟨v, by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hbv, Sem.Result.ofOption], htvr, extA⟩
      | none =>
        simp only [hkb] at hprim
        cases hka : smallLitNat? 3 a with
        | some k =>
          simp only [hka] at hprim
          obtain ⟨rfl, hk3⟩ := smallLitNat?_eq_some hka
          obtain ⟨⟨eb, rb⟩, s1, hrawB, hprim⟩ := tBind_step_inv hprim
          dsimp only at hprim
          obtain ⟨xb, s2, hcoB, hprim⟩ := tBind_step_inv hprim
          obtain ⟨⟨ttE, ffE⟩, s3, hbp, hprim⟩ := tBind_step_inv hprim
          dsimp only at hprim
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprim
          obtain ⟨rfl, rfl⟩ := hprim
          have hdemS2 : DemandLe s2.demand lp.demand := (boolPairExpr_spec hbp).1.demand.trans hdem
          obtain ⟨_, _, evX, hcont⟩ :=
            evalExprN_constCmpExpr fc (by unfold natLimit; omega) ev
          obtain ⟨n2, hbEv, _, hn2, rfl, extB⟩ :=
            eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS2 henv evX
          have evBool := hcont n2 hn2 rfl
          have hflip :
              (if decide (n2 < k + 1) then ffE else ttE) = (if decide (k < n2) then ttE else ffE) := by
            by_cases hlt : k < n2
            · have hnot : ¬ n2 < k + 1 := by omega
              simp [hlt, hnot]
            · have hle : n2 < k + 1 := by omega
              simp [hlt, hle]
          rw [hflip] at evBool
          have haEv : (Arg.lit (.nat k)).eval ρ = some (.lit (.nat k)) := rfl
          obtain ⟨v, hbv, htvr, rfl⟩ := eval_boolPairExpr hkeys hbp evBool
            (fun v hv => hTarget v (by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hv, Sem.Result.ofOption]))
          exact ⟨v, by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hbv, Sem.Result.ofOption], htvr, extB⟩
        | none =>
          simp only [hka] at hprim
          obtain ⟨⟨ea, ra⟩, s1, hrawA, hprim⟩ := tBind_step_inv hprim
          dsimp only at hprim
          obtain ⟨⟨eb, rb⟩, s2, hrawB, hprim⟩ := tBind_step_inv hprim
          dsimp only at hprim
          obtain ⟨xa, s3, hcoA, hprim⟩ := tBind_step_inv hprim
          obtain ⟨xb, s4, hcoB, hprim⟩ := tBind_step_inv hprim
          obtain ⟨s5, hle5, hdem5, hwrap⟩ := tMark_step_inv hprim (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          have hleWrap : TStateLe s5 st' :=
            wrapBool_stateLe_poly hwrap (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          have hdemS5 : DemandLe s5.demand lp.demand := hleWrap.demand.trans hdem
          have hdemS4 : DemandLe s4.demand lp.demand := hle5.demand.trans hdemS5
          have hdemS3 : DemandLe s3.demand lp.demand := (coerceE_spec hcoB).1.demand.trans hdemS4
          have hneedSub : lp.demand.needSubBorrow56 = true := hdemS5.needSubBorrow56 (by rw [hdem5])
          have hneNone : lp.tier ≠ .none := tier_ne_none_of_usesRangeCheck lw.lowered (by simp [hneedSub])
          set sbName := subBorrowFnName ra rb
          have hcondExist : ∃ n1 n2, a.eval ρ = some (.lit (.nat n1)) ∧ b.eval ρ = some (.lit (.nat n2)) ∧
              ∀ v hm, EvalExprN world dDepth [] locals
                (qualifyExprF F (subE (litE 1) (.project (callE sbName [xa, xb]) 1))) h v hm →
                v = .field (if decide (n1 < n2) then (1 : F) else 0) ∧ Heap.Extends h hm := by
            obtain ⟨v0, hm0, ev0⟩ :=
              wrapBool_scrutinee_eval_poly hwrap (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ev
            simp only [subE, litE, callE, qualifyExprF, qualifyExpr,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev0
            obtain ⟨_, _, _, ev10, evPr0, _⟩ := evalExprN_binary_inv ev0
            obtain ⟨_, rfl⟩ := evalExprN_literal_inv ev10
            obtain ⟨_, evCall0, _⟩ := evalExprN_project_inv evPr0
            obtain ⟨_, _, _, _, _, _, evA0, evB0, _⟩ := evalExprN_call2_inv evCall0
            obtain ⟨n1, haEv, _, hn1, _, extA0⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evA0
            obtain ⟨n2, hbEv, _, hn2, _, _⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend extA0) evB0
            refine ⟨n1, n2, haEv, hbEv, fun v hm evC => ?_⟩
            simp only [subE, litE, callE, qualifyExprF, qualifyExpr,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at evC
            obtain ⟨v1, vge, _, ev1, evPr, hsub⟩ := evalExprN_binary_inv evC
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev1
            obtain ⟨vt, evCall, hproj⟩ := evalExprN_project_inv evPr
            obtain ⟨_, va, vb, _, hm2, _, evA, evB, hcal⟩ := evalExprN_call2_inv evCall
            obtain ⟨n1', haEv', hfb1, hn1', rfl, extA⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawA hcoA hvmCore hdemS3 henv evA
            obtain ⟨n2', hbEv', hfb2, hn2', rfl, extB⟩ :=
              eval_tArgRaw_to_nat fc lw hwf hkeys hnd hdatas hrawB hcoB hvmCore hdemS4 (henv.extend extA) evB
            rw [haEv, Option.some.injEq] at haEv'; cases haEv'
            rw [hbEv, Option.some.injEq] at hbEv'; cases hbEv'
            obtain ⟨rfl, hvtEq⟩ :=
              eval_subBorrowFnName fc lw hneNone hneedSub (Or.inl ⟨hfb1, hfb2⟩) hn1' hn2' hcal
            have hvt := Value.tuple.inj hvtEq; subst hvt
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hproj
            subst hproj
            simp only [evalBinOp, Except.ok.injEq] at hsub
            rw [← hsub]
            refine ⟨?_, extA.trans extB⟩
            by_cases hlt : n1 < n2
            · have hnot : ¬ (n2 ≤ n1) := by omega
              simp [hlt, hnot]
            · have hge : n2 ≤ n1 := by omega
              simp [hlt, hge]
          obtain ⟨n1, n2, haEv, hbEv, hcond⟩ := hcondExist
          obtain ⟨v, hbv, htvr, ext⟩ :=
            eval_wrapBool_poly hkeys hwrap (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              ev hcond (fun v hv => hTarget v (by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hv, Sem.Result.ofOption]))
          exact ⟨v, by simp [evalRhs, evalArgs, haEv, hbEv, primResult, natArgs, hbv, Sem.Result.ofOption], htvr, ext⟩
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natLand =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact eval_tPrimE_bitwise fc lw hwf hkeys hnd hdatas (Or.inl rfl) hvmCore htCore
        hdem henv hprim (fun _ _ => rfl) ev hTarget
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natLor =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact eval_tPrimE_bitwise fc lw hwf hkeys hnd hdatas (Or.inr (Or.inl rfl)) hvmCore htCore
        hdem henv hprim (fun _ _ => rfl) ev hTarget
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
  | natXor =>
    unfold tPrimE at hprim
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only at hprim
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))
    · exact eval_tPrimE_bitwise fc lw hwf hkeys hnd hdatas (Or.inr (Or.inr rfl)) hvmCore htCore
        hdem henv hprim (fun _ _ => rfl) ev hTarget
    · exact False.elim (tLift_throw_elim hprim (fun _ _ => rfl))

/-- Backward simulation of `TypedLower.stepDownNat` (countdown predecessor fast path),
producing `n < natLimit`, `TVR` for `n - 1`, and the `OffsRel` witness for the returned `off?`. -/
private theorem eval_stepDownNat_poly {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fS : TCx → OffMap → Var → String → Rep → Rep → TLowerM (Lower.Expr × Option (String × Nat))}
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {offs : OffMap}
    {x : Var} {nx : String} {rx target : Rep} {n : Nat}
    {st st' : TState} {res : Lower.Expr} {off? : Option (String × Nat)}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hsd : fS { P, cert, feat := scanFeatures P, sched } offs x nx rx target st = .ok ((res, off?), st'))
    (hdef : ∀ cx offs x nx rx target s, fS cx offs x nx rx target s =
      (match offs.lookup x with
       | some (baseNm, d) =>
         if d < 256 then do
           let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE baseNm) (litE (d + 1)))
           let off? := match target with | .nat _ => some (baseNm, d + 1) | _ => none
           pure (e, off?)
         else do
           let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE nx) (litE 1))
           let off? := match target with | .nat _ => some (nx, 1) | _ => none
           pure (e, off?)
       | none => do
         let e ← coerceE cx (.nat rx.fieldBound) target (subE (vE nx) (litE 1))
         let off? := match target with | .nat _ => some (nx, 1) | _ => none
         pure (e, off?)) s)
    (hlook : vm.lookup x = some (nx, rx))
    (hrxFn : rx.isFieldNat = true)
    (hEnvOk : Fir.Shape.EnvOk cert dummyEnc fsh ρ)
    (htCore : isNatCoreRep target = true)
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hoffs : OffsRel ρ locals offs)
    (hρx : ρ.get? x = some (.lit (.nat n))) (hpos : 0 < n)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h')
    (hTarget : CoerceTargetOk P cert (scanFeatures P) target (.lit (.nat (n - 1)))) :
    n < natLimit ∧
    TVR P cert (scanFeatures P) h' target (.lit (.nat (n - 1))) r ∧
    Heap.Extends h h' ∧
    (∀ baseNm d, off? = some (baseNm, d) →
      (baseNm = nx ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
      ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
        (n - 1) + d < natLimit ∧ w = .field (((n - 1) + d : Nat) : F)) := by
  rw [hdef] at hsd
  have hrepX : repOf P cert (scanFeatures P) (fsh.var x) = rx := (henv.rep_eq x nx rx hlook).symm
  have hvokX : Fir.Shape.ValOk cert dummyEnc (fsh.var x) (.lit (.nat n)) := hEnvOk x (.lit (.nat n)) hρx
  have hfbOfLim : n < natLimit → n < rx.fieldBound := by
    intro hnLim
    cases rx with
    | nat b => exact valOk_nat_bound hrepX hvokX hnLim
    | w8 =>
      obtain ⟨m, hm, heq⟩ := valOk_w8_bound hrepX hvokX
      cases heq; exact hm
    | w16 =>
      obtain ⟨m, hm, heq⟩ := valOk_w16_bound hrepX hvokX
      cases heq; exact hm
    | irr | w32 | w64 | «enum» _ | data _ | obj => simp [Rep.isFieldNat] at hrxFn
  have hnx : ∀ {e1 : Lower.Expr},
      coerceE { P, cert, feat := scanFeatures P, sched } (.nat rx.fieldBound) target
        (subE (vE nx) (litE 1)) st = .ok (e1, st') →
      EvalExprN world dDepth [] locals (qualifyExprF F e1) h r h' →
      n < natLimit ∧
      TVR P cert (scanFeatures P) h' target (.lit (.nat (n - 1))) r ∧
      Heap.Extends h h' ∧
      (∀ w, locals.find? (·.1 == nx) = some (nx, w) →
        (n - 1) + 1 < natLimit ∧ w = .field (((n - 1) + 1 : Nat) : F)) := by
    intro e1 hco ev1
    obtain ⟨v', ⟨hv'Eq, hnLim⟩, htvr', ext'⟩ :=
      eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev1
        (Q := fun v => v = .lit (.nat (n - 1)) ∧ n < natLimit)
        (fun w0 hm evSub => by
          simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
          obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
          obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evL
          obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
          obtain ⟨v0, hρ0, htvr0⟩ := henv.rel x nx rx vl hlook hloc
          rw [hρx, Option.some.injEq] at hρ0; subst hρ0
          have ⟨hnFb, hnLim, hvlEq⟩ : n < rx.fieldBound ∧ n < natLimit ∧ vl = .field (n : F) := by
            cases htvr0 with
            | nat hlt => exact ⟨hlt, (Nat.lt_min.mp hlt).2, rfl⟩
            | w8 hlt => exact ⟨hlt, lt_trans hlt (by decide), rfl⟩
            | w16 hlt => exact ⟨hlt, lt_trans hlt (by decide), rfl⟩
            | w32 _ | w64 _ | obj _ => simp [Rep.isFieldNat] at hrxFn
          subst hvlEq
          simp only [evalBinOp, Except.ok.injEq] at hsub
          rw [← hsub, ← Nat.cast_sub hpos]
          exact ⟨.lit (.nat (n - 1)), ⟨rfl, hnLim⟩,
            .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), Heap.Extends.refl _⟩)
        (fun _ ⟨heq, _⟩ => heq ▸ hTarget)
    subst hv'Eq
    refine ⟨hnLim, htvr', ext', fun w hloc => ?_⟩
    obtain ⟨v0, hρ0, htvr0⟩ := henv.rel x nx rx w hlook hloc
    rw [hρx, Option.some.injEq] at hρ0; subst hρ0
    have hwEq : w = .field (n : F) := by
      cases htvr0 with
      | nat _ | w8 _ | w16 _ => rfl
      | w32 _ | w64 _ | obj _ => simp [Rep.isFieldNat] at hrxFn
    exact ⟨by omega, by rw [hwEq, Nat.sub_add_cancel hpos]⟩
  cases hl : offs.lookup x with
  | none =>
    simp only [hl] at hsd
    obtain ⟨e1, s1, hco, hsd⟩ := tBind_step_inv hsd
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hsd
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsd
    obtain ⟨hnLim, htvr', ext', hwNx⟩ := hnx hco ev
    refine ⟨hnLim, htvr', ext', fun baseNm d ho => ?_⟩
    cases target <;> simp at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨Or.inl rfl, hwNx⟩
  | some bd =>
    rcases bd with ⟨base0, d0⟩
    simp only [hl] at hsd
    by_cases hlt : d0 < 256
    · simp only [hlt, ↓reduceIte] at hsd
      obtain ⟨e1, s1, hco, hsd⟩ := tBind_step_inv hsd
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hsd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsd
      obtain ⟨n', hρ', hnLim, hbase⟩ := hoffs x base0 d0 hl
      rw [hρx, Option.some.injEq] at hρ'; cases hρ'
      have hnFb : n < rx.fieldBound := hfbOfLim hnLim
      obtain ⟨v', hv'Eq, htvr', ext'⟩ :=
        eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
          (Q := fun v => v = .lit (.nat (n - 1)))
          (fun w0 hm evSub => by
            simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
            obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
            obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evL
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
            obtain ⟨hndLt, rfl⟩ := hbase vl hloc
            simp only [evalBinOp, Except.ok.injEq] at hsub
            rw [← hsub]
            have hle : d0 + 1 ≤ n + d0 := by omega
            rw [← Nat.cast_sub hle]
            have hsubEq : n + d0 - (d0 + 1) = n - 1 := by omega
            rw [hsubEq]
            exact ⟨.lit (.nat (n - 1)), rfl, .nat (Nat.lt_min.mpr ⟨by omega, by omega⟩), Heap.Extends.refl _⟩)
          (fun _ heq => heq ▸ hTarget)
      subst hv'Eq
      refine ⟨hnLim, htvr', ext', fun baseNm d ho => ?_⟩
      cases target <;> simp at ho
      obtain ⟨rfl, rfl⟩ := ho
      refine ⟨Or.inr (List.mem_map.mpr ⟨(x, (base0, d0)), mem_of_lookup_eq_some hl, rfl⟩), fun w hloc => ?_⟩
      obtain ⟨hndLt, hwEq⟩ := hbase w hloc
      have haddEq : n - 1 + (d0 + 1) = n + d0 := by omega
      exact ⟨by omega, by rw [haddEq]; exact hwEq⟩
    · simp only [hlt, ↓reduceIte] at hsd
      obtain ⟨e1, s1, hco, hsd⟩ := tBind_step_inv hsd
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hsd
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsd
      obtain ⟨hnLim, htvr', ext', hwNx⟩ := hnx hco ev
      refine ⟨hnLim, htvr', ext', fun baseNm d ho => ?_⟩
      cases target <;> simp at ho
      obtain ⟨rfl, rfl⟩ := ho
      exact ⟨Or.inl rfl, hwNx⟩

/-- A Fir RHS contains no word primitive. -/
def noWordRhs : Rhs → Bool
  | .prim op _ => !op.isWord
  | _ => true

/-- Evaluating `.load (vE nx)` for a pointer-boxed `.data d` local dereferences cleanly to
its unboxed `D<d>` node (`TVRDataNode`) at the unchanged heap `h`. -/
private theorem evalExprN_load_ptr_data {world : World F} {dDepth : Nat}
    {P : Program} {cert : ShapeCert} {feat : Features}
    {fsh : FunShapes} {vm : TVarMap} {ρ : Env} {locals : Environment F Nat}
    {h h' : Heap F} {x : Var} {nx : String} {d : Nat} {node : SourceValue F}
    (hlook : vm.lookup x = some (nx, .data d))
    (hptr : dataIsPtr P cert feat d = true)
    (henv : TEnvRel P cert feat h fsh vm ρ locals)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F (Aiur.Generic.Expr.load (vE nx))) h node h') :
    h' = h ∧ ∃ v, ρ.get? x = some v ∧ TVRDataNode P cert feat h d v node := by
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv ev
  obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
  obtain ⟨v, hρx, htvr⟩ := henv.rel x nx (.data d) vp hlook hloc
  obtain ⟨addr, nd0, rfl, hatA, hnd0⟩ := TVR_data_ptr_inv hptr htvr
  have htyEq : nd0.type = .enum (dataQName d) := by
    rcases hnd0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    simp only [Value.type]
  simp [loadValue, hatA, htyEq] at hload
  subst hload
  exact ⟨rfl, v, hρx, hnd0⟩

/-- Backward simulation of `TypedLower.tRhsE` for non-call right-hand sides (`.arg`, `.ctor`,
`.proj`, `.prim`), plus `OffsRel` witness for `xOff?`. -/
theorem eval_tRhsE_noncall {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {dDepth : Nat} {fsh : FunShapes} {vm : TVarMap} {nz : List Var} {offs : OffMap}
    {loaded : LoadedMap} {rhs : Rhs} {σ : Shape}
    {st st' : TState} {res : Lower.Expr} {xOff? : Option (String × Nat)}
    {ρ : Env} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hnoW : noWordRhs rhs = true)
    (hRhsOk : Fir.Shape.RhsOk P cert fsh rhs σ)
    (hEnvOk : Fir.Shape.EnvOk cert dummyEnc fsh ρ)
    (hvmCore : ∀ p ∈ vm, isNatCoreRep p.2.2 = true)
    (hlocVm : AllLocalLt st.nextLocal (vm.map fun p => p.2.1))
    (htCore : isNatCoreRep (repOf P cert (scanFeatures P) σ) = true)
    (hrhs : tRhsE { P, cert, feat := scanFeatures P, sched } vm nz offs loaded rhs
      (repOf P cert (scanFeatures P) σ) st = .ok ((res, xOff?), st'))
    (hdem : DemandLe st'.demand lp.demand)
    (henv : TEnvRel P cert (scanFeatures P) h fsh vm ρ locals)
    (hnz : NzRel ρ nz)
    (hoffs : OffsRel ρ locals offs)
    (hloaded : LoadedRel P cert (scanFeatures P) h ρ vm locals loaded)
    (hnotCall : ∀ f as, rhs ≠ .call f as)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ v, evalRhs P ρ rhs = .ok v ∧
      Fir.Shape.ValOk cert dummyEnc σ v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) σ) v r ∧
      Heap.Extends h h' ∧
      (∀ baseNm d, xOff? = some (baseNm, d) →
        (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
        ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
          ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
            n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
  set cx : TCx := { P, cert, feat := scanFeatures P, sched }
  set target := repOf P cert (scanFeatures P) σ
  have hTargetOfRhs : ∀ v, evalRhs P ρ rhs = .ok v → CoerceTargetOk P cert (scanFeatures P) target v :=
    fun v hv => CoerceTargetOk.of_valOk (Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hv)
  cases rhs with
  | call f as => exact False.elim (hnotCall f as rfl)
  | arg a =>
    unfold tRhsE at hrhs
    obtain ⟨e1, s1, ha, hrhs⟩ := tBind_step_inv hrhs
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
    obtain ⟨v, haEv, htvr, ext⟩ :=
      eval_tArgE fc lw hwf hkeys hnd hdatas ha hvmCore htCore hdem henv ev
        (fun v hv => hTargetOfRhs v (by simp [evalRhs, hv, Sem.Result.ofOption]))
    have hEval : evalRhs P ρ (.arg a) = .ok v := by simp [evalRhs, haEv, Sem.Result.ofOption]
    refine ⟨v, hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, htvr, ext, fun baseNm d ho => ?_⟩
    cases a with
    | lit _ | erased => simp at ho
    | var x =>
      cases htg : target with
      | nat b =>
        simp only [htg] at ho
        obtain ⟨n, hρx, hn, hbase⟩ := hoffs x baseNm d ho
        simp only [Arg.eval] at haEv
        rw [hρx, Option.some.injEq] at haEv; subst haEv
        exact ⟨Or.inr (List.mem_map.mpr ⟨(x, (baseNm, d)), mem_of_lookup_eq_some ho, rfl⟩),
          n, rfl, hn, hbase⟩
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj => simp [htg] at ho
  | ctor c as =>
    unfold tRhsE at hrhs
    cases hce : cx.ctorEntry? c.key with
    | none => simp only [hce] at hrhs; exact False.elim (tLift_throw_elim hrhs (fun _ _ => rfl))
    | some ie =>
      rcases ie with ⟨idx, entry⟩
      simp only [hce] at hrhs
      by_cases har : (as.length == entry.arity && c.arity == entry.arity) = true
      · simp only [har, ↓reduceIte] at hrhs
        simp only [Bool.and_eq_true, beq_iff_eq] at har
        obtain ⟨hasLen, hcAr⟩ := har
        obtain ⟨hget, hkey⟩ := ctorEntry?_sound hce
        cases htg : target with
        | «enum» ind =>
          simp only [htg, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
          have ⟨hσEq, _⟩ := repOf_eq_enum_inv htg
          subst hσEq
          obtain ⟨ks, rfl, hE, hcMem⟩ := rhsOk_ctor_enum_inv hRhsOk
          simp only [qualifyExprF, qualifyExpr, qualifyName_enumName, Option.map_some,
            Aiur.Generic.Expr.map, List.map_nil] at ev
          obtain ⟨ws, hargs, rfl⟩ := evalExprN_construct_inv ev
          cases hargs
          have har0 : entry.arity = 0 := by simpa using hasLen.symm
          have hEval : evalRhs P ρ (.ctor c []) = .ok (.ctor c []) := by
            simp [evalRhs, evalArgs, hcAr, har0]
          refine ⟨.ctor c [], hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, ?_,
            Heap.Extends.refl _, fun _ _ ho => by cases ho⟩
          rw [hkey]
          exact .enumVal hE hcMem hget hkey har0
        | data d =>
          simp only [htg] at hrhs
          cases hD : cx.cert.data? d with
          | none =>
            simp only [hD] at hrhs
            obtain ⟨_, _, htr, _⟩ := tBind_step_inv hrhs
            exact False.elim (tLift_throw_elim htr (fun _ _ => rfl))
          | some D =>
            simp only [hD] at hrhs
            cases hfind : D.ctors.find? (·.1 == c.key) with
            | none =>
              simp only [hfind] at hrhs
              obtain ⟨_, _, htr, _⟩ := tBind_step_inv hrhs
              exact False.elim (tLift_throw_elim htr (fun _ _ => rfl))
            | some kfl =>
              rcases kfl with ⟨k', fl⟩
              simp only [hfind] at hrhs
              obtain ⟨fes, sF, hmap, hrhs⟩ := tBind_step_inv hrhs
              simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hrhs
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
              have ⟨hσEq, _⟩ := repOf_eq_data_inv htg
              subst hσEq
              obtain ⟨D', fl', hD', hcMem', hargsOk⟩ := rhsOk_ctor_data_inv hRhsOk
              rw [hD, Option.some.injEq] at hD'; subst hD'
              have hk'Eq : k' = c.key := beq_iff_eq.mp (by simpa using List.find?_some hfind)
              have hflMem : (c.key, fl) ∈ D.ctors := hk'Eq ▸ List.mem_of_find?_eq_some hfind
              have hflEq : fl' = fl := hwf d D hD c.key fl' fl hcMem' hflMem
              rcases hflEq.symm with rfl
              have ⟨hPre, ws, hargsEv, hwrap⟩ : ∃ hPre ws,
                  EvalArgsN world dDepth [] locals (fes.map (qualifyExprF F)) h ws hPre ∧
                  ((dataIsPtr P cert (scanFeatures P) d = false ∧ h' = hPre ∧
                      r = .construct (dataQName d) (ctorNameOf idx entry.key) ws) ∨
                   (dataIsPtr P cert (scanFeatures P) d = true ∧
                      h' = hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws] ∧
                      r = .ptr (.enum (dataQName d)) hPre.length)) := by
                cases hptr : dataIsPtr P cert (scanFeatures P) d with
                | false =>
                  dsimp only [cx] at ev
                  simp only [hptr, Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr,
                    qualifyName_dataName, Option.map_some, Aiur.Generic.Expr.map, List.map_map] at ev
                  obtain ⟨ws, hargsEv, rfl⟩ := evalExprN_construct_inv ev
                  exact ⟨h', ws, hargsEv, Or.inl ⟨rfl, rfl, rfl⟩⟩
                | true =>
                  dsimp only [cx] at ev
                  simp only [hptr, ↓reduceIte, qualifyExprF, qualifyExpr, qualifyName_dataName,
                    Option.map_some, Aiur.Generic.Expr.map, List.map_map] at ev
                  obtain ⟨wNode, hPre, evNode, rfl, rfl⟩ := evalExprN_store_inv ev
                  obtain ⟨ws, hargsEv, rfl⟩ := evalExprN_construct_inv evNode
                  exact ⟨hPre, ws, hargsEv, Or.inr ⟨rfl, rfl, by simp only [Value.type]⟩⟩
              have hfieldEv :
                  ∀ (as' : List Arg) (fl0 : List Shape) (sA sB : TState) (es' : List Lower.Expr)
                    (hA hB : Heap F) (ws' : List (SourceValue F)),
                    (∀ sh ∈ fl0, sh ∈ fl) →
                    Fir.Shape.ArgsOk fsh as' fl0 →
                    ((as'.zip fl0).mapM (m := TLowerM) fun (a0, sh) => do
                      let fr := cx.rep sh
                      let ae ← tArgE cx vm a0 fr
                      pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store ae else ae)) sA =
                      .ok (es', sB) →
                    DemandLe sB.demand lp.demand →
                    TEnvRel P cert (scanFeatures P) hA fsh vm ρ locals →
                    EvalArgsN world dDepth [] locals (es'.map (qualifyExprF F)) hA ws' hB →
                    ∃ vs', evalArgs ρ as' = some vs' ∧
                      TVRDataFields P cert (scanFeatures P) hB d fl0 vs' ws' ∧ Heap.Extends hA hB := by
                intro as'; induction as' with
                | nil =>
                  intro fl0 sA sB es' hA hB ws' _ haOk hm0 _ _ evA
                  cases haOk
                  simp only [List.zip_nil_left, List.mapM, List.mapM.loop, pure, StateT.pure,
                    Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
                  obtain ⟨rfl, rfl⟩ := hm0
                  cases evA
                  exact ⟨[], rfl, .nil, Heap.Extends.refl _⟩
                | cons a0 at_ iha =>
                  intro fl0 sA sB es' hA hB ws' hsub haOk hm0 hdemB henvA evA
                  cases haOk with | @cons _ sh _ sht ha1 haRest =>
                  simp only [List.zip_cons_cons, List.mapM_cons] at hm0
                  obtain ⟨fe1, sMid, hfe1, hm0⟩ := tBind_step_inv hm0
                  obtain ⟨fet, sEnd, hfet, hm0⟩ := tBind_step_inv hm0
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
                  obtain ⟨rfl, rfl⟩ := hm0
                  obtain ⟨ae, sMid', hae, hfe1⟩ := tBind_step_inv hfe1
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfe1
                  obtain ⟨rfl, rfl⟩ := hfe1
                  have hleRest : TStateLe sMid' sEnd := by
                    have aux : ∀ (prs : List (Arg × Shape)) (x0 x1 : TState) (es0 : List Lower.Expr),
                        (prs.mapM (m := TLowerM) fun (a1, sh1) => do
                          let fr := cx.rep sh1
                          let ae1 ← tArgE cx vm a1 fr
                          pure (if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then Aiur.Generic.Expr.store ae1 else ae1)) x0 =
                          .ok (es0, x1) → TStateLe x0 x1 := by
                      intro prs; induction prs with
                      | nil =>
                        intro x0 x1 es0 hm'; simp only [List.mapM, List.mapM.loop, pure, StateT.pure,
                          Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                        obtain ⟨_, rfl⟩ := hm'; exact TStateLe.refl _
                      | cons p0 pt0 ihp0 =>
                        intro x0 x1 es0 hm'; rw [List.mapM_cons] at hm'
                        obtain ⟨_, xa, hxa, hm'⟩ := tBind_step_inv hm'
                        obtain ⟨_, xb, hxb, hm'⟩ := tBind_step_inv hm'
                        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                        obtain ⟨_, rfl⟩ := hm'
                        obtain ⟨_, xa', hae', hxa⟩ := tBind_step_inv hxa
                        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hxa
                        obtain ⟨_, rfl⟩ := hxa
                        exact (tArgE_spec hae').1.trans (ihp0 xa' xb _ hxb)
                    exact aux _ sMid' sEnd fet hfet
                  simp only [List.map_cons] at evA
                  cases evA with | cons ev1 evRest =>
                  rename_i w1 hMid wsRest
                  have hcoreSh : isNatCoreRep (cx.rep sh) = true :=
                    datasNatCoreReps_field hdatas hD hflMem (hsub sh List.mem_cons_self)
                  cases hp : dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) with
                  | false =>
                    dsimp only [cx, TCx.rep] at ev1
                    simp only [hp, Bool.false_eq_true, ↓reduceIte] at ev1
                    obtain ⟨v1, hv1Ev, htvr1, ext1⟩ :=
                      eval_tArgE fc lw hwf hkeys hnd hdatas hae hvmCore hcoreSh
                        (hleRest.demand.trans hdemB) henvA ev1
                        (fun v hv => CoerceTargetOk.of_valOk (Fir.Proof.Shape.argSound hEnvOk ha1 hv))
                    obtain ⟨vsRest, hvsRest, hdfRest, extRest⟩ :=
                      iha sht sMid' sEnd fet hMid hB wsRest
                        (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                        haRest hfet hdemB (henvA.extend ext1) evRest
                    refine ⟨v1 :: vsRest, ?_, .consInline hp (htvr1.extend extRest) hdfRest, ext1.trans extRest⟩
                    rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl
                  | true =>
                    dsimp only [cx, TCx.rep] at ev1
                    simp only [hp, ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev1
                    obtain ⟨wTyped, hPre, evTy, rfl, rfl⟩ := evalExprN_store_inv ev1
                    obtain ⟨v1, hv1Ev, htvr1, ext1⟩ :=
                      eval_tArgE fc lw hwf hkeys hnd hdatas hae hvmCore hcoreSh
                        (hleRest.demand.trans hdemB) henvA evTy
                        (fun v hv => CoerceTargetOk.of_valOk (Fir.Proof.Shape.argSound hEnvOk ha1 hv))
                    have extSt : Heap.Extends hA (hPre ++ [wTyped]) :=
                      ext1.trans (Heap.Extends.append_right hPre [wTyped])
                    obtain ⟨vsRest, hvsRest, hdfRest, extRest⟩ :=
                      iha sht sMid' sEnd fet (hPre ++ [wTyped]) hB wsRest
                        (fun s' hs' => hsub s' (List.mem_cons_of_mem _ hs'))
                        haRest hfet hdemB (henvA.extend extSt) evRest
                    have hatAddr : hB[hPre.length]? = some wTyped := extRest.getElem?_eq (by simp)
                    refine ⟨v1 :: vsRest, ?_,
                      .consPtr hp hatAddr (htvr1.extend ((Heap.Extends.append_right hPre [wTyped]).trans extRest)) hdfRest,
                      extSt.trans extRest⟩
                    rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl
              obtain ⟨vs, hvsEv, hdf, ext⟩ :=
                hfieldEv as fl st sF fes h hPre ws (fun _ hx => hx) hargsOk hmap hdem henv hargsEv
              have ⟨hvsFl, _⟩ := hdf.length_eq
              have hvsLen : vs.length = as.length := by
                have auxLen : ∀ (as0 : List Arg) (vs0 : List Fir.Val), evalArgs ρ as0 = some vs0 → vs0.length = as0.length := by
                  intro as0; induction as0 with
                  | nil => intro vs0 h0; cases h0; rfl
                  | cons a0 at0 iha0 =>
                    intro vs0 h0; simp only [Fir.evalArgs] at h0
                    cases ha0 : a0.eval ρ <;> cases htl : evalArgs ρ at0 <;> simp [ha0, htl] at h0
                    subst h0; simp [iha0 _ htl]
                exact auxLen as vs hvsEv
              have hEval : evalRhs P ρ (.ctor c as) = .ok (.ctor c vs) := by
                simp [evalRhs, hvsEv, hvsLen, hasLen, hcAr]
              rcases hwrap with ⟨hnp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩
              · refine ⟨.ctor c vs, hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, ?_, ext,
                  fun _ _ ho => by cases ho⟩
                rw [hkey]
                exact .dataVal hnp hD hflMem hget hkey (by omega) (by omega) hdf
              · have extSt : Heap.Extends hPre (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws]) :=
                  Heap.Extends.append_right hPre _
                have hat : (hPre ++ [.construct (dataQName d) (ctorNameOf idx entry.key) ws])[hPre.length]? =
                    some (.construct (dataQName d) (ctorNameOf idx entry.key) ws) := by simp
                refine ⟨.ctor c vs, hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, ?_,
                  ext.trans extSt, fun _ _ ho => by cases ho⟩
                exact .dataPtrVal hp (by rw [← hkey]; exact hat) hD hflMem hget hkey
                  (by omega) (by omega) (hdf.extend extSt)
        | irr | nat _ | w8 | w16 | w32 | w64 | obj =>
          simp only [htg] at hrhs
          obtain ⟨sM, hleM, _, hrhs⟩ := tMark_step_inv hrhs (fun _ _ => rfl)
            (fun _ => by constructor <;> first | exact id | (intro _; rfl))
          obtain ⟨argEs, sA, hmap, hrhs⟩ := tBind_step_inv hrhs
          obtain ⟨e1, sCo, hco, hrhs⟩ := tBind_step_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
          have hdemSA : DemandLe sA.demand lp.demand := (coerceE_spec hco).1.demand.trans hdem
          have hObjEv :
              ∀ (as' : List Arg) (s0 s1 : TState) (es' : List Lower.Expr)
                (hA hB : Heap F) (ps : List (SourceValue F)),
                (as'.mapM (m := TLowerM) fun a0 => do
                  pure (Aiur.Generic.Expr.store (← tArgE cx vm a0 .obj))) s0 = .ok (es', s1) →
                DemandLe s1.demand lp.demand →
                TEnvRel P cert (scanFeatures P) hA fsh vm ρ locals →
                EvalArgsN world dDepth [] locals (es'.map (qualifyExprF F)) hA ps hB →
                ∃ vs', evalArgs ρ as' = some vs' ∧
                  VRs P objQName bytesQName hB vs' ps ∧ Heap.Extends hA hB := by
            intro as'; induction as' with
            | nil =>
              intro s0 s1 es' hA hB ps hm0 _ _ evA
              simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, rfl⟩ := hm0; cases evA; exact ⟨[], rfl, .nil, Heap.Extends.refl _⟩
            | cons a0 at_ iha =>
              intro s0 s1 es' hA hB ps hm0 hdem1 henvA evA
              rw [List.mapM_cons] at hm0
              obtain ⟨e1, sMid, h1, hm0⟩ := tBind_step_inv hm0
              obtain ⟨et, sEnd, h2, hm0⟩ := tBind_step_inv hm0
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
              obtain ⟨rfl, rfl⟩ := hm0
              obtain ⟨ae, sMid', hae, h1⟩ := tBind_step_inv h1
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              have hleRest : TStateLe sMid' sEnd := by
                have aux : ∀ (l0 : List Arg) (x0 x1 : TState) (es0 : List Lower.Expr),
                    (l0.mapM (m := TLowerM) fun a1 => do
                      pure (Aiur.Generic.Expr.store (← tArgE cx vm a1 .obj))) x0 = .ok (es0, x1) →
                    TStateLe x0 x1 := by
                  intro l0; induction l0 with
                  | nil =>
                    intro x0 x1 es0 hm'; simp only [List.mapM, List.mapM.loop, pure, StateT.pure,
                      Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                    obtain ⟨_, rfl⟩ := hm'; exact TStateLe.refl _
                  | cons a1 at1 ih1 =>
                    intro x0 x1 es0 hm'; rw [List.mapM_cons] at hm'
                    obtain ⟨_, xa, hxa, hm'⟩ := tBind_step_inv hm'
                    obtain ⟨_, xb, hxb, hm'⟩ := tBind_step_inv hm'
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm'
                    obtain ⟨_, rfl⟩ := hm'
                    obtain ⟨_, xa', hae', hxa⟩ := tBind_step_inv hxa
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hxa
                    obtain ⟨_, rfl⟩ := hxa
                    exact (tArgE_spec hae').1.trans (ih1 xa' xb _ hxb)
                exact aux at_ sMid' sEnd et h2
              simp only [List.map_cons] at evA
              cases evA with | cons evSt evRest =>
              rename_i p1 hMid psRest
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSt
              obtain ⟨wObj, hPre, evObj, rfl, rfl⟩ := evalExprN_store_inv evSt
              obtain ⟨v1, hv1Ev, htvr1, ext1⟩ :=
                eval_tArgE fc lw hwf hkeys hnd hdatas hae hvmCore rfl
                  (hleRest.demand.trans hdem1) henvA evObj (fun _ _ => Or.inl rfl)
              have hvr1 := TVR_obj_inv htvr1
              have extSt : Heap.Extends hA (hPre ++ [wObj]) :=
                ext1.trans (Heap.Extends.append_right hPre [wObj])
              obtain ⟨vsRest, hvsRest, hvrsRest, extRest⟩ :=
                iha sMid' sEnd et (hPre ++ [wObj]) hB psRest h2 hdem1 (henvA.extend extSt) evRest
              have htype : wObj.type = .enum objQName := hvr1.type_eq
              have hatAddr : hB[hPre.length]? = some wObj := extRest.getElem?_eq (by simp)
              refine ⟨v1 :: vsRest, ?_, ?_, extSt.trans extRest⟩
              · rw [Fir.evalArgs_cons, hv1Ev, hvsRest]; rfl
              · rw [htype]
                exact .cons hatAddr (hvr1.extend ((Heap.Extends.append_right hPre [wObj]).trans extRest)) hvrsRest
          obtain ⟨v, hvEval, htvr, ext⟩ :=
            eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl (htg ▸ htCore) hdem ev
              (Q := fun v => evalRhs P ρ (.ctor c as) = .ok v)
              (fun w0 hm evMk => by
                simp only [mk, qualifyExprF, qualifyExpr, qualifyName_obj, Option.map_some,
                  Aiur.Generic.Expr.map, List.map_map] at evMk
                obtain ⟨ps, hargsEv, rfl⟩ := evalExprN_construct_inv evMk
                obtain ⟨vs, hvsEv, hvrs, ext1⟩ := hObjEv as sM sA argEs h hm ps hmap hdemSA henv hargsEv
                have hvsLen : vs.length = as.length := by
                  have auxLen : ∀ (as0 : List Arg) (vs0 : List Fir.Val), evalArgs ρ as0 = some vs0 → vs0.length = as0.length := by
                    intro as0; induction as0 with
                    | nil => intro vs0 h0; cases h0; rfl
                    | cons a0 at0 iha0 =>
                      intro vs0 h0; simp only [Fir.evalArgs] at h0
                      cases ha0 : a0.eval ρ <;> cases htl : evalArgs ρ at0 <;> simp [ha0, htl] at h0
                      subst h0; simp [iha0 _ htl]
                  exact auxLen as vs hvsEv
                have hEval : evalRhs P ρ (.ctor c as) = .ok (.ctor c vs) := by
                  simp [evalRhs, hvsEv, hvsLen, hasLen, hcAr]
                rw [hkey]
                exact ⟨.ctor c vs, hEval, .obj (.ctor hget hkey (by rw [hvsLen, hasLen]) hvrs), ext1⟩)
              (fun v hv => htg ▸ hTargetOfRhs v hv)
          exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, htvr, ext,
            fun _ _ ho => by cases ho⟩
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at hrhs
        obtain ⟨_, _, h1, _⟩ := tBind_step_inv hrhs
        exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
  | proj x c i =>
    unfold tRhsE at hrhs
    cases hlook : vm.lookup x with
    | none => simp only [hlook] at hrhs; exact False.elim (tLift_throw_elim hrhs (fun _ _ => rfl))
    | some nr =>
      rcases nr with ⟨nx, rx⟩
      simp only [hlook] at hrhs
      have hrxCore : isNatCoreRep rx = true := hvmCore (x, nx, rx) (mem_of_lookup_eq_some hlook)
      cases rx with
      | w32 | w64 => simp [isNatCoreRep] at hrxCore
      | irr | «enum» _ =>
        obtain ⟨tr, s1, htr, hrhs⟩ := tBind_step_inv hrhs
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
        have htrp := (tTrapE_ok_inv htr (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl)) (fun _ _ => rfl) (fun _ _ => rfl)).1
        exact False.elim (evalExprN_of_isTrapExpr htrp ev)
      | nat b | w8 | w16 =>
        by_cases hsc : (cx.P.known.natSucc == some c && i == 0) = true
        · simp only [hsc, ↓reduceIte] at hrhs
          simp only [Bool.and_eq_true, beq_iff_eq] at hsc
          obtain ⟨hns, rfl⟩ := hsc
          dsimp only [cx] at hns
          by_cases hnzx : nz.contains x = true
          · simp only [hnzx, ↓reduceIte] at hrhs
            obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
            have hEval : evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
              cases n with
              | zero => omega
              | succ m =>
                simp [evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
            obtain ⟨hnLim, htvr, ext, hoffW⟩ :=
              eval_stepDownNat_poly fc lw hwf hkeys hnd hdatas hrhs (fun _ _ _ _ _ _ _ => rfl)
                hlook rfl hEnvOk htCore hdem henv hoffs hρx hpos ev
                (hTargetOfRhs _ hEval)
            refine ⟨.lit (.nat (n - 1)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
              htvr, ext, fun baseNm d ho => ?_⟩
            obtain ⟨hmemBase, hbase⟩ := hoffW baseNm d ho
            refine ⟨?_, n - 1, rfl, by omega, hbase⟩
            rcases hmemBase with rfl | hmemO
            · exact Or.inl (List.mem_map.mpr ⟨(x, baseNm, _), mem_of_lookup_eq_some hlook, rfl⟩)
            · exact Or.inr hmemO
          · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
            obtain ⟨tr, s1, htr, hrhs⟩ := tBind_step_inv hrhs
            obtain ⟨e1, s2, hco, hrhs⟩ := tBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
            have htrp := (tTrapE_ok_inv htr (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl)) (fun _ _ => rfl) (fun _ _ => rfl)).1
            obtain ⟨v, hvEval, htvr, ext⟩ :=
              eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
                (Q := fun v => evalRhs P ρ (.proj x c 0) = .ok v)
                (fun w0 hm evMatch => by
                  obtain ⟨vx, hm1, evV, hbr⟩ := evalExprN_match_lit_wild_inv evMatch
                  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV
                  obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evV
                  obtain ⟨vxFir, hρx, htvrX⟩ := henv.rel x nx _ vx hlook hloc
                  cases htvrX
                  rename_i n hlt
                  have hnLim : n < natLimit := by
                    first | exact (Nat.lt_min.mp hlt).2 | exact lt_trans hlt (by decide)
                  rcases hbr with ⟨_, evTr⟩ | ⟨hne0, evSub⟩
                  · exact False.elim (evalExprN_of_isTrapExpr htrp evTr)
                  · have hpos : 0 < n := by
                      by_contra hle; have hn0 : n = 0 := by omega
                      exact hne0 (by simp [hn0])
                    simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evSub
                    obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv evSub
                    obtain ⟨hll, rfl⟩ := evalExprN_var_inv evL
                    rw [hloc, Option.some.injEq, Prod.mk.injEq] at hll
                    obtain ⟨_, rfl⟩ := hll
                    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
                    simp only [evalBinOp, Except.ok.injEq] at hsub
                    rw [← hsub, ← Nat.cast_sub hpos]
                    have hEval : evalRhs P ρ (.proj x c 0) = .ok (.lit (.nat (n - 1))) := by
                      cases n with
                      | zero => omega
                      | succ m => simp [evalRhs, hρx, Fir.Val.asCtor, hns, Sem.Result.ofOption]
                    exact ⟨.lit (.nat (n - 1)), hEval,
                      .nat (Nat.lt_min.mpr ⟨by dsimp only [Rep.fieldBound]; omega, by omega⟩), Heap.Extends.refl _⟩)
                hTargetOfRhs
            exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, htvr, ext,
              fun _ _ ho => by cases ho⟩
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hrhs
          obtain ⟨tr, s1, htr, hrhs⟩ := tBind_step_inv hrhs
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
          have htrp := (tTrapE_ok_inv htr (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl)) (fun _ _ => rfl) (fun _ _ => rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
      | data d =>
        cases hD : cx.cert.data? d with
        | none => simp only [hD] at hrhs; exact False.elim (tLift_throw_elim hrhs (fun _ _ => rfl))
        | some D =>
          simp only [hD] at hrhs
          cases hfind : D.ctors.find? (·.1 == c) with
          | none =>
            simp only [hfind] at hrhs
            obtain ⟨tr, s1, htr, hrhs⟩ := tBind_step_inv hrhs
            simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
            have htrp := (tTrapE_ok_inv htr (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl)) (fun _ _ => rfl) (fun _ _ => rfl)).1
            exact False.elim (evalExprN_of_isTrapExpr htrp ev)
          | some kfl =>
            rcases kfl with ⟨k', fl⟩
            simp only [hfind] at hrhs
            cases hce : cx.ctorEntry? c with
            | none =>
              simp only [hce] at hrhs
              obtain ⟨tr, s1, htr, hrhs⟩ := tBind_step_inv hrhs
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
              have htrp := (tTrapE_ok_inv htr (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl)) (fun _ _ => rfl) (fun _ _ => rfl)).1
              exact False.elim (evalExprN_of_isTrapExpr htrp ev)
            | some ie =>
              rcases ie with ⟨idx, entry⟩
              cases hfli : fl[i]? with
              | none =>
                simp only [hce, hfli] at hrhs
                obtain ⟨tr, s1, htr, hrhs⟩ := tBind_step_inv hrhs
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
                have htrp := (tTrapE_ok_inv htr (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl)) (fun _ _ => rfl) (fun _ _ => rfl)).1
                exact False.elim (evalExprN_of_isTrapExpr htrp ev)
              | some sh =>
                simp only [hce, hfli] at hrhs
                obtain ⟨q, sQ, hq, hrhs⟩ := tBind_step_inv hrhs
                obtain ⟨body, sB, hco, hrhs⟩ := tBind_step_inv hrhs
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
                simp only [matchE, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
                  qualifyName_dataName, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
                obtain ⟨wx, hm, bs, armB, evX, hsel, evB⟩ := evalExprN_match_inv ev
                have ⟨hmEq, vxFir, hρx, hnode⟩ : hm = h ∧ ∃ vxFir, ρ.get? x = some vxFir ∧
                    TVRDataNode P cert (scanFeatures P) h d vxFir wx := by
                  cases hptr : dataIsPtr P cert (scanFeatures P) d with
                  | false =>
                    dsimp only [cx] at evX
                    simp only [hptr, Bool.false_eq_true, ↓reduceIte, vE, qualifyExpr,
                      Aiur.Generic.Expr.map] at evX
                    obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evX
                    obtain ⟨vxFir, hρx, htvrX⟩ := henv.rel x nx (.data d) wx hlook hloc
                    exact ⟨rfl, vxFir, hρx, TVR_data_noPtr_inv hptr htvrX⟩
                  | true =>
                    dsimp only [cx] at evX
                    simp only [hptr, ↓reduceIte] at evX
                    cases hll : lookupLoaded loaded x d with
                    | some vx =>
                      simp only [hll, vE, qualifyExpr, Aiur.Generic.Expr.map] at evX
                      obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evX
                      obtain ⟨_, vxFir, nd0, _, _, hρx, hloc0, hnd0⟩ :=
                        hloaded x vx d (lookupLoaded_eq_some hll)
                      rw [hloc0, Option.some.injEq, Prod.mk.injEq] at hloc
                      obtain ⟨_, rfl⟩ := hloc
                      exact ⟨rfl, vxFir, hρx, hnd0⟩
                    | none =>
                      simp only [hll] at evX
                      exact evalExprN_load_ptr_data hlook hptr henv evX
                subst hmEq
                obtain ⟨D', c', fl', idx', entry', fs, ws, hD', hc'Mem, hget', hkey', hflen, hfllen, hfields, rfl, rfl⟩ :=
                  hnode
                rw [hD, Option.some.injEq] at hD'; subst hD'
                have hpatMap :
                    List.map (Aiur.Generic.Pattern.map Nat.cast)
                      (List.map qualifyPat
                        (List.map (fun j => if j = i then (Aiur.Generic.Pattern.bind q : Lower.Pat) else .wildcard)
                          (List.range entry.arity))) =
                    (List.range entry.arity).map fun j =>
                      if 0 + j = i then (Aiur.Generic.Pattern.bind q : Aiur.Generic.Pattern F) else .wildcard := by
                  rw [List.map_map, List.map_map]
                  apply List.map_congr_left
                  intro j _; simp only [Function.comp_def, Nat.zero_add]
                  split <;> simp [qualifyPat, Aiur.Generic.Pattern.map]
                simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                  constructorName, Ty.subst, Ty.toCore, Instance.symbol, List.map_nil,
                  List.isEmpty_nil, ↓reduceIte, hpatMap, List.length_map, List.length_range,
                  bne_self_eq_false, Bool.false_or, bind, Except.bind, pure, Except.pure] at hsel
                by_cases hcond : (ctorNameOf idx' c'.key != ctorNameOf idx entry.key || entry.arity != ws.length) = true
                · simp [hcond] at hsel
                · have hcf0 : (ctorNameOf idx' c'.key != ctorNameOf idx entry.key || entry.arity != ws.length) = false :=
                    Bool.eq_false_iff.mpr hcond
                  rw [hcf0] at hsel
                  simp only [Bool.false_eq_true, ↓reduceIte] at hsel
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcf0
                  obtain ⟨hnmEq, harEq⟩ := hcf0
                  obtain ⟨hget, hkey⟩ := ctorEntry?_sound hce
                  rw [← hkey'] at hnmEq
                  obtain ⟨rfl, hentryEq⟩ := ctorNameOf_inj_of_nodup hnd hget' hget hnmEq
                  subst hentryEq
                  have hk'Eq : k' = c := beq_iff_eq.mp (by simpa using List.find?_some hfind)
                  have hc'c : c'.key = c := hkey'.symm.trans hkey
                  have hflMem : (c, fl) ∈ D.ctors := hk'Eq ▸ List.mem_of_find?_eq_some hfind
                  have hflEq : fl' = fl := hwf d D hD c fl' fl (hc'c ▸ hc'Mem) hflMem
                  subst hflEq
                  rw [matchListWith_attach_eq_t, matchListWith_projPats_gen q entry'.arity 0 i ws harEq.symm] at hsel
                  have hiLt : i < entry'.arity := by
                    have := (List.getElem?_eq_some_iff.mp hfli).1; omega
                  obtain ⟨fi, wRaw, hfsi, hwsi, hfieldRel⟩ := hfields.getElem?_some hfli
                  have hcondI : (0 ≤ i ∧ i < 0 + entry'.arity) := ⟨Nat.zero_le _, by omega⟩
                  rw [ite_eq_left hcondI, Nat.sub_zero, hwsi] at hsel
                  simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  have hEval : evalRhs P ρ (.proj x c i) = .ok fi := by
                    simp [evalRhs, hρx, Fir.Val.asCtor, hc'c, hfsi, Sem.Result.ofOption]
                  have hcoreSh : isNatCoreRep (cx.rep sh) = true :=
                    datasNatCoreReps_field hdatas hD hflMem (List.mem_of_getElem? hfli)
                  obtain ⟨vOut, hvOutEq, htvrOut, extOut⟩ :=
                    eval_coerceE fc lw hwf hkeys hnd hdatas hco hcoreSh htCore hdem evB
                      (Q := fun v => v = fi)
                      (fun w0 hm0 evRaw => by
                        dsimp only [cx, TCx.rep] at evRaw
                        rcases hfieldRel with ⟨hnp, htvrF⟩ | ⟨hp, addr, wDeref, rfl, hatA, htvrF⟩
                        · simp only [hnp, Bool.false_eq_true, ↓reduceIte, vE, qualifyExprF,
                            qualifyExpr, Aiur.Generic.Expr.map] at evRaw
                          obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evRaw
                          simp only [List.cons_append, List.nil_append, List.find?_cons,
                            beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
                          obtain ⟨_, rfl⟩ := hlq
                          exact ⟨fi, rfl, htvrF, Heap.Extends.refl _⟩
                        · simp only [hp, ↓reduceIte, vE, qualifyExprF, qualifyExpr,
                            Aiur.Generic.Expr.map] at evRaw
                          obtain ⟨vp, evV, hload⟩ := evalExprN_load_inv evRaw
                          obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evV
                          simp only [List.cons_append, List.nil_append, List.find?_cons,
                            beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlq
                          obtain ⟨_, rfl⟩ := hlq
                          simp [loadValue, hatA] at hload
                          subst hload
                          exact ⟨fi, rfl, htvrF, Heap.Extends.refl _⟩)
                      (fun _ heq => heq ▸ hTargetOfRhs fi hEval)
                  rcases hvOutEq with rfl
                  exact ⟨vOut, hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval, htvrOut, extOut,
                    fun _ _ ho => by cases ho⟩
      | obj =>
        obtain ⟨s1, _, _, hrhs⟩ := tMark_step_inv hrhs (fun _ _ => rfl)
          (fun _ => by constructor <;> first | exact id | (intro _; rfl))
        obtain ⟨e1, s2, hco, hrhs⟩ := tBind_step_inv hrhs
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
        obtain ⟨v, hvEval, htvr, ext⟩ :=
          eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl htCore hdem ev
            (Q := fun v => evalRhs P ρ (.proj x c i) = .ok v)
            (fun w0 hm evRaw => by
              have hlocEx : ∃ w, locals.find? (·.1 == nx) = some (nx, w) := by
                have aux : ∀ (arms : List (Lower.Pat × Lower.Expr)),
                    EvalExprN world dDepth [] locals
                      (qualifyExprF F (if arms.isEmpty then trapE "projection of a missing field" else matchE (vE nx) arms))
                      h w0 hm →
                    ∃ w, locals.find? (·.1 == nx) = some (nx, w) := by
                  intro arms evA
                  cases hEmp : arms.isEmpty with
                  | true =>
                    simp only [hEmp, ↓reduceIte] at evA
                    exact False.elim (evalExprN_of_isTrapExpr (by simp [isTrapExpr, trapE, seqE]) evA)
                  | false =>
                    simp only [hEmp, Bool.false_eq_true, ↓reduceIte, matchE, vE, qualifyExprF,
                      qualifyExpr, Aiur.Generic.Expr.map] at evA
                    obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv evA
                    obtain ⟨hloc, _⟩ := evalExprN_var_inv evX
                    exact ⟨w, hloc⟩
                exact aux _ evRaw
              obtain ⟨wx, hloc⟩ := hlocEx
              obtain ⟨vxFir, hρx, htvrX⟩ := henv.rel x nx .obj wx hlook hloc
              have hvrX := TVR_obj_inv htvrX
              obtain ⟨v', hprojOk, hvr', ext'⟩ :=
                eval_projE fc.toFieldCompatible hnd hloc hvrX evRaw
              have hEval : evalRhs P ρ (.proj x c i) = .ok v' := by
                simp only [evalRhs, hρx]; exact hprojOk
              exact ⟨v', hEval, .obj hvr', ext'⟩)
            hTargetOfRhs
        exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, htvr, ext,
          fun _ _ ho => by cases ho⟩
  | prim op as =>
    have hopNoW : op.isWord = false := by simpa [noWordRhs] using hnoW
    have hfallback :
        tPrimE cx vm op as target st = .ok (res, st') → xOff? = none →
        ∃ v, evalRhs P ρ (.prim op as) = .ok v ∧
          Fir.Shape.ValOk cert dummyEnc σ v ∧
          TVR P cert (scanFeatures P) h' target v r ∧
          Heap.Extends h h' ∧
          (∀ baseNm d, xOff? = some (baseNm, d) →
            (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
            ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
              ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
                n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
      intro hp hnone
      obtain ⟨v, hvEval, htvr, ext⟩ :=
        eval_tPrimE fc lw hwf hkeys hnd hdatas hopNoW hvmCore hlocVm htCore hp hdem henv ev hTargetOfRhs
      exact ⟨v, hvEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hvEval, htvr, ext,
        fun _ _ ho => by rw [hnone] at ho; cases ho⟩
    -- Unfold `tRhsE` on `.prim op as` and handle countdown fast paths vs `tPrimE` fallback.
    unfold tRhsE at hrhs
    have hfallbackStep : ∀ {t : Rep}, target = t →
        (do pure (← tPrimE cx vm op as t, (none : Option (String × Nat)))) st = .ok ((res, xOff?), st') →
        ∃ v, evalRhs P ρ (.prim op as) = .ok v ∧
          Fir.Shape.ValOk cert dummyEnc σ v ∧
          TVR P cert (scanFeatures P) h' t v r ∧
          Heap.Extends h h' ∧
          (∀ baseNm d, xOff? = some (baseNm, d) →
            (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
            ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
              ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
                n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
      intro t ht hf
      obtain ⟨e1, s1, hp, hf⟩ := tBind_step_inv hf
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hf
      have hres := hfallback (ht ▸ hp) rfl
      exact ht ▸ hres
    have haddFast : ∀ (x : Var) (k b : Nat),
        target = .nat b →
        (∀ v, evalRhs P ρ (.prim .natAdd [Arg.var x, Arg.lit (.nat k)]) = .ok v →
          evalRhs P ρ (.prim op as) = .ok v) →
        (match offs.lookup x with
         | some (baseNm, d) =>
           if k ≤ d then
             if k == d then pure (vE baseNm, some (baseNm, 0))
             else pure (subE (vE baseNm) (litE (d - k)), some (baseNm, d - k))
           else do pure (← tPrimE cx vm op as (.nat b), none)
         | none => do pure (← tPrimE cx vm op as (.nat b), none)) st = .ok ((res, xOff?), st') →
        ∃ v, evalRhs P ρ (.prim op as) = .ok v ∧
          Fir.Shape.ValOk cert dummyEnc σ v ∧
          TVR P cert (scanFeatures P) h' (.nat b) v r ∧
          Heap.Extends h h' ∧
          (∀ baseNm d, xOff? = some (baseNm, d) →
            (baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1)) ∧
            ∃ n, v = .lit (.nat n) ∧ n < natLimit ∧
              ∀ w, locals.find? (·.1 == baseNm) = some (baseNm, w) →
                n + d < natLimit ∧ w = .field ((n + d : Nat) : F)) := by
      intro x k b htg hEqEval hmatch
      cases ho : offs.lookup x with
      | none => rw [ho] at hmatch; exact hfallbackStep htg hmatch
      | some bd =>
        rcases bd with ⟨baseNm, d⟩
        rw [ho] at hmatch
        by_cases hkd : k ≤ d
        · simp only [hkd, ↓reduceIte] at hmatch
          obtain ⟨n, hρx, hn, hbase⟩ := hoffs x baseNm d ho
          have hEvalAdd : evalRhs P ρ (.prim .natAdd [Arg.var x, Arg.lit (.nat k)]) = .ok (.lit (.nat (n + k))) := by
            simp [evalRhs, evalArgs, Arg.eval, hρx, primResult, natArgs]
          have hEval := hEqEval _ hEvalAdd
          have hmemBase : baseNm ∈ offs.map (fun p => p.2.1) :=
            List.mem_map.mpr ⟨(x, (baseNm, d)), mem_of_lookup_eq_some ho, rfl⟩
          by_cases hkdEq : (k == d) = true
          · simp only [hkdEq, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at hmatch
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
            have hkeq : k = d := beq_iff_eq.mp hkdEq
            subst hkeq
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
            obtain ⟨hloc, rfl⟩ := evalExprN_var_inv ev
            obtain ⟨hnkLt, rfl⟩ := hbase r hloc
            have hbound : n + k < min b natLimit := (htg ▸ hTargetOfRhs _ hEval).nat_bound hnkLt
            refine ⟨.lit (.nat (n + k)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
              .nat hbound, Heap.Extends.refl _, fun bm d' ho' => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at ho'
            obtain ⟨rfl, rfl⟩ := ho'
            exact ⟨Or.inr hmemBase, n + k, rfl, hnkLt, fun w hw => by
              obtain ⟨hlt, hwEq⟩ := hbase w hw; exact ⟨by omega, by simpa using hwEq⟩⟩
          · simp only [hkdEq, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
            simp only [subE, vE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
            obtain ⟨vl, vr, _, evL, evR, hsub⟩ := evalExprN_binary_inv ev
            obtain ⟨hloc, rfl⟩ := evalExprN_var_inv evL
            obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evR
            obtain ⟨hndLt, rfl⟩ := hbase vl hloc
            simp only [evalBinOp, Except.ok.injEq] at hsub
            have hleSub : d - k ≤ n + d := by omega
            have hsubN : n + d - (d - k) = n + k := by omega
            have hrEq : r = .field ((n + k : Nat) : F) := by
              rw [← hsub, ← Nat.cast_sub hleSub, hsubN]
            subst hrEq
            have hnkLt : n + k < natLimit := by omega
            have hbound : n + k < min b natLimit := (htg ▸ hTargetOfRhs _ hEval).nat_bound hnkLt
            refine ⟨.lit (.nat (n + k)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
              .nat hbound, Heap.Extends.refl _, fun bm d' ho' => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at ho'
            obtain ⟨rfl, rfl⟩ := ho'
            exact ⟨Or.inr hmemBase, n + k, rfl, hnkLt, fun w hw => by
              obtain ⟨hlt, hwEq⟩ := hbase w hw
              have hsum : n + k + (d - k) = n + d := by omega
              exact ⟨by omega, by rw [hsum]; exact hwEq⟩⟩
        · simp only [hkd, ↓reduceIte] at hmatch
          exact hfallbackStep htg hmatch
    cases op with
    | natPred =>
      cases htg : target with
      | nat b =>
        rcases as with _ | ⟨a0, _ | _⟩
        · exact hfallbackStep htg (by simpa [htg] using hrhs)
        · cases a0 with
          | var x =>
            simp only [htg] at hrhs
            by_cases hnzx : nz.contains x = true
            · simp only [hnzx, ↓reduceIte] at hrhs
              cases hlook : vm.lookup x with
              | none => simp only [hlook] at hrhs; exact hfallbackStep htg hrhs
              | some nr =>
                rcases nr with ⟨nx, rx⟩
                simp only [hlook] at hrhs
                by_cases hfn : rx.isFieldNat = true
                · simp only [hfn, ↓reduceIte] at hrhs
                  obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
                  have hEval : evalRhs P ρ (.prim .natPred [.var x]) = .ok (.lit (.nat (n - 1))) := by
                    simp [evalRhs, evalArgs, Arg.eval, hρx, primResult, natArgs]
                  obtain ⟨hnLim, htvr, ext, hoffW⟩ :=
                    eval_stepDownNat_poly fc lw hwf hkeys hnd hdatas hrhs (fun _ _ _ _ _ _ _ => rfl)
                      hlook hfn hEnvOk (htg ▸ htCore) hdem henv hoffs hρx hpos ev
                      (htg ▸ hTargetOfRhs _ hEval)
                  refine ⟨.lit (.nat (n - 1)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
                    htvr, ext, fun baseNm d ho => ?_⟩
                  obtain ⟨hmemBase, hbase⟩ := hoffW baseNm d ho
                  refine ⟨?_, n - 1, rfl, by omega, hbase⟩
                  rcases hmemBase with rfl | hmemO
                  · exact Or.inl (List.mem_map.mpr ⟨(x, baseNm, rx), mem_of_lookup_eq_some hlook, rfl⟩)
                  · exact Or.inr hmemO
                · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs
                  exact hfallbackStep htg hrhs
            · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
              exact hfallbackStep htg hrhs
          | lit _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
        · exact hfallbackStep htg (by simpa [htg] using hrhs)
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
        exact hfallbackStep htg (by simpa [htg] using hrhs)
    | natSub =>
      cases htg : target with
      | nat b =>
        rcases as with _ | ⟨a0, _ | ⟨b0, _ | _⟩⟩
        · exact hfallbackStep htg (by simpa [htg] using hrhs)
        · exact hfallbackStep htg (by simpa [htg] using hrhs)
        · cases a0 with
          | var x =>
            cases b0 with
            | lit l =>
              cases l with
              | nat k =>
                cases k with
                | succ k' =>
                  cases k' with
                  | zero =>
                    simp only [htg] at hrhs
                    by_cases hnzx : nz.contains x = true
                    · simp only [hnzx, ↓reduceIte] at hrhs
                      cases hlook : vm.lookup x with
                      | none => simp only [hlook] at hrhs; exact hfallbackStep htg hrhs
                      | some nr =>
                        rcases nr with ⟨nx, rx⟩
                        simp only [hlook] at hrhs
                        by_cases hfn : rx.isFieldNat = true
                        · simp only [hfn, ↓reduceIte] at hrhs
                          obtain ⟨n, hρx, hpos⟩ := hnz x (List.contains_iff_mem.mp hnzx)
                          have hEval : evalRhs P ρ (.prim .natSub [.var x, .lit (.nat 1)]) = .ok (.lit (.nat (n - 1))) := by
                            simp [evalRhs, evalArgs, Arg.eval, hρx, primResult, natArgs]
                          obtain ⟨hnLim, htvr, ext, hoffW⟩ :=
                            eval_stepDownNat_poly fc lw hwf hkeys hnd hdatas hrhs (fun _ _ _ _ _ _ _ => rfl)
                              hlook hfn hEnvOk (htg ▸ htCore) hdem henv hoffs hρx hpos ev
                              (htg ▸ hTargetOfRhs _ hEval)
                          refine ⟨.lit (.nat (n - 1)), hEval, Fir.Proof.Shape.rhsSound hwf hEnvOk hRhsOk hEval,
                            htvr, ext, fun baseNm d ho => ?_⟩
                          obtain ⟨hmemBase, hbase⟩ := hoffW baseNm d ho
                          refine ⟨?_, n - 1, rfl, by omega, hbase⟩
                          rcases hmemBase with rfl | hmemO
                          · exact Or.inl (List.mem_map.mpr ⟨(x, baseNm, rx), mem_of_lookup_eq_some hlook, rfl⟩)
                          · exact Or.inr hmemO
                        · simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hrhs
                          exact hfallbackStep htg hrhs
                    · simp only [hnzx, Bool.false_eq_true, ↓reduceIte] at hrhs
                      exact hfallbackStep htg hrhs
                  | succ _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
                | zero => exact hfallbackStep htg (by simpa [htg] using hrhs)
              | str _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
            | var _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
          | lit _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
        · exact hfallbackStep htg (by simpa [htg] using hrhs)
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
        exact hfallbackStep htg (by simpa [htg] using hrhs)
    | natAdd =>
      cases htg : target with
      | nat b =>
        rcases as with _ | ⟨a0, _ | ⟨b0, _ | _⟩⟩
        · exact hfallbackStep htg (by simpa [htg] using hrhs)
        · exact hfallbackStep htg (by simpa [htg] using hrhs)
        · cases a0 with
          | var x =>
            cases b0 with
            | lit l =>
              cases l with
              | nat k =>
                simp only [htg] at hrhs
                exact haddFast x k b htg (fun _ hv => hv) hrhs
              | str _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
            | var _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
          | lit l =>
            cases l with
            | nat k =>
              cases b0 with
              | var x =>
                simp only [htg] at hrhs
                refine haddFast x k b htg (fun v hv => ?_) hrhs
                cases hx : ρ.get? x with
                | none => simp [evalRhs, evalArgs, Arg.eval, hx] at hv
                | some vx =>
                  cases vx with
                  | lit lv =>
                    cases lv with
                    | nat nx =>
                      simp only [evalRhs, evalArgs, Arg.eval, hx, primResult, natArgs, Option.map_some,
                        Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hv ⊢
                      rw [Nat.add_comm]; exact hv
                    | str _ => simp [evalRhs, evalArgs, Arg.eval, hx, primResult, natArgs, Fir.arrResult] at hv
                  | ctor _ _ | erased => simp [evalRhs, evalArgs, Arg.eval, hx, primResult, natArgs, Fir.arrResult] at hv
              | lit _ | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
            | str _ => exact hfallbackStep htg (by simpa [htg] using hrhs)
          | erased => exact hfallbackStep htg (by simpa [htg] using hrhs)
        · exact hfallbackStep htg (by simpa [htg] using hrhs)
      | irr | w8 | w16 | w32 | w64 | «enum» _ | data _ | obj =>
        exact hfallbackStep htg (by simpa [htg] using hrhs)
    | natMul | natDiv | natMod | natPow | natGcd | natShl | natShr
    | natBeq | natBle | natBlt | natLand | natLor | natXor | arr _ =>
      exact hfallbackStep rfl hrhs
    | word _ _ => simp [Lam.Prim.isWord] at hopNoW

/-! ### Arm Selection and Backward Simulation of `tCaseE` -/

private theorem ctorEntry?_eq_of_nodup {P : Program} (hkeys : (P.ctors.map (·.key)).Nodup)
    {idx0 : Nat} {entry0 : Lam.CtorInfo} {k0 : CtorKey}
    (hget0 : P.ctors[idx0]? = some entry0) (hkey0 : entry0.key = k0) :
    Lower.ctorEntry? P k0 = some (idx0, entry0) :=
  hkey0 ▸ ctorEntry?_complete hkeys hget0

private theorem selectArm_enumCase_t {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {h : Heap F}
    (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    {ind : Src.CId} {ks : List CtorKey} {k0 : CtorKey} {idx0 : Nat} {entry0 : Lam.CtorInfo}
    (hk0Mem : k0 ∈ ks) (hget0 : P.ctors[idx0]? = some entry0) (hkey0 : entry0.key = k0) :
    let cx : TCx := { P, cert, feat := scanFeatures P, sched }
    ∀ (xs : List (CtorKey × Lower.Expr)) (sA sB : TState)
      (arms : List (Lower.Pat × Lower.Expr)),
      (xs.filterMapM (m := TLowerM) fun (k, body) => do
        if ks.contains k then
          match cx.ctorEntry? k with
          | some (idx, entry) =>
            pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body))
          | none => pure none
        else pure none) sA = .ok (arms, sB) →
      (∀ bs body,
        SourceSemantics.selectArm world [] h (.construct (enumQName ind) (ctorNameOf idx0 k0) [])
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
        ∃ be, xs.find? (·.1 == k0) = some (k0, be) ∧ bs = [] ∧ body = qualifyExprF F be) ∧
      (SourceSemantics.selectArm world [] h (.construct (enumQName ind) (ctorNameOf idx0 k0) [])
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none →
        xs.find? (·.1 == k0) = none) := by
  intro cx xs sA sB arms hm
  let armFn : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
    if ks.contains k then
      match cx.ctorEntry? k with
      | some (idx, entry) =>
        some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)
      | none => none
    else none
  have hfm : (xs.filterMapM (m := TLowerM) fun (k, body) =>
      if ks.contains k then
        match cx.ctorEntry? k with
        | some (idx, entry) =>
          pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body))
        | none => pure none
      else pure none) sA = .ok (xs.filterMap armFn, sA) := by
    have heqFn : (fun ((k, body) : CtorKey × Lower.Expr) =>
        if ks.contains k then
          match cx.ctorEntry? k with
          | some (idx, entry) =>
            (pure (some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], body)) : TLowerM _)
          | none => pure none
        else pure none) = (fun p => pure (armFn p)) := by
      funext ⟨k, body⟩; dsimp only [armFn]
      split
      · cases cx.ctorEntry? k <;> rfl
      · rfl
    rw [heqFn]; exact filterMapM_pure_stateT armFn xs sA
  rw [hfm, Except.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  clear hfm
  induction xs with
  | nil => exact ⟨(fun _ _ hs => by cases hs), (fun _ => rfl)⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, be⟩
    by_cases hEqK : k = k0
    · subst hEqK
      have hce : cx.ctorEntry? k = some (idx0, entry0) := ctorEntry?_eq_of_nodup hkeys hget0 hkey0
      have hfa : armFn (k, be) = some (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx0 entry0.key) [], be) := by
        simp [armFn, hk0Mem, hce]
      simp only [List.filterMap_cons, hfa]
      constructor
      · intro bs body hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, hkey0, bne_self_eq_false,
          Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨be, by simp, rfl, rfl⟩
      · intro hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, hkey0, bne_self_eq_false,
          Bool.or_self, Bool.false_eq_true, bind, Except.bind, pure, Except.pure] at hs
        cases hs
    · have hneB : (k == k0) = false := beq_false_of_ne hEqK
      cases hfa : armFn (k, be) with
      | none =>
        simp only [List.filterMap_cons, hfa]
        exact ⟨fun bs body hs => by
          obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs
          exact ⟨be', by simp [hneB, hf], rfl, rfl⟩,
          fun hs => by simp [hneB, ih.2 hs]⟩
      | some pa =>
        have hfa0 := hfa
        simp only [armFn] at hfa
        split at hfa
        · cases hce : cx.ctorEntry? k with
          | none => simp [hce] at hfa
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.some.injEq] at hfa
            subst hfa
            obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
            have hnmNe : ctorNameOf idx0 k0 ≠ ctorNameOf idx' entry'.key := fun heq => by
              rw [← hkey0] at heq
              obtain ⟨rfl, hentryEq⟩ := ctorNameOf_inj_of_nodup hnd hget0 hget' heq
              subst hentryEq
              exact hEqK (hkey'.symm.trans hkey0)
            have hnmNeB : (ctorNameOf idx0 k0 != ctorNameOf idx' entry'.key) = true := bne_iff_ne.mpr hnmNe
            simp only [List.filterMap_cons, hfa0]
            constructor
            · intro bs body hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, bne_self_eq_false,
                Bool.false_or, Bool.or_false, hnmNeB, bind, Except.bind, pure, Except.pure] at hs
              obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs
              exact ⟨be', by simp [hneB, hf], rfl, rfl⟩
            · intro hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, bne_self_eq_false,
                Bool.false_or, Bool.or_false, hnmNeB, bind, Except.bind, pure, Except.pure] at hs
              simp [hneB, ih.2 hs]
        · cases hfa

private theorem selectArm_dataCase_t {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {h : Heap F}
    (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    {did : Nat} {D : IxCC.Shape.DataDecl CtorKey} {k0 : CtorKey} {fl0 : List Shape}
    {idx0 : Nat} {entry0 : Lam.CtorInfo} {ws : List (SourceValue F)}
    (hk0Mem : (k0, fl0) ∈ D.ctors) (hget0 : P.ctors[idx0]? = some entry0)
    (hkey0 : entry0.key = k0) (hwsLen : ws.length = entry0.arity) :
    let cx : TCx := { P, cert, feat := scanFeatures P, sched }
    ∀ (xs : List (CtorKey × Lower.Expr)) (sA sB : TState)
      (arms : List (Lower.Pat × Lower.Expr)),
      (xs.filterMapM (m := TLowerM) fun (k, body) => do
        if D.ctors.any (·.1 == k) then
          match cx.ctorEntry? k with
          | some (idx, entry) =>
            pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
              (List.replicate entry.arity .wildcard), body))
          | none => pure none
        else pure none) sA = .ok (arms, sB) →
      (∀ bs body,
        SourceSemantics.selectArm world [] h (.construct (dataQName did) (ctorNameOf idx0 k0) ws)
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
        ∃ be, xs.find? (·.1 == k0) = some (k0, be) ∧ bs = [] ∧ body = qualifyExprF F be) ∧
      (SourceSemantics.selectArm world [] h (.construct (dataQName did) (ctorNameOf idx0 k0) ws)
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none →
        xs.find? (·.1 == k0) = none) := by
  intro cx xs sA sB arms hm
  have hrepWild : ∀ n : Nat,
      List.map (Aiur.Generic.Pattern.map Nat.cast)
        (List.map qualifyPat (List.replicate n (Aiur.Generic.Pattern.wildcard : Lower.Pat))) =
      List.replicate n (Aiur.Generic.Pattern.wildcard : Aiur.Generic.Pattern F) := by
    intro n; induction n with
    | zero => rfl
    | succ _ _ => simp [List.replicate_succ, qualifyPat, Aiur.Generic.Pattern.map]
  let armFn : CtorKey × Lower.Expr → Option (Lower.Pat × Lower.Expr) := fun (k, body) =>
    if D.ctors.any (·.1 == k) then
      match cx.ctorEntry? k with
      | some (idx, entry) =>
        some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
          (List.replicate entry.arity .wildcard), body)
      | none => none
    else none
  have hfm : (xs.filterMapM (m := TLowerM) fun (k, body) =>
      if D.ctors.any (·.1 == k) then
        match cx.ctorEntry? k with
        | some (idx, entry) =>
          pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
            (List.replicate entry.arity .wildcard), body))
        | none => pure none
      else pure none) sA = .ok (xs.filterMap armFn, sA) := by
    have heqFn : (fun ((k, body) : CtorKey × Lower.Expr) =>
        if D.ctors.any (·.1 == k) then
          match cx.ctorEntry? k with
          | some (idx, entry) =>
            (pure (some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx entry.key)
              (List.replicate entry.arity .wildcard), body)) : TLowerM _)
          | none => pure none
        else pure none) = (fun p => pure (armFn p)) := by
      funext ⟨k, body⟩; dsimp only [armFn]
      split
      · cases cx.ctorEntry? k <;> rfl
      · rfl
    rw [heqFn]; exact filterMapM_pure_stateT armFn xs sA
  rw [hfm, Except.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  clear hfm
  induction xs with
  | nil => exact ⟨(fun _ _ hs => by cases hs), (fun _ => rfl)⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, be⟩
    by_cases hEqK : k = k0
    · subst hEqK
      have hany : D.ctors.any (·.1 == k) = true := List.any_eq_true.mpr ⟨(k, fl0), hk0Mem, beq_self_eq_true k⟩
      have hce : cx.ctorEntry? k = some (idx0, entry0) := ctorEntry?_eq_of_nodup hkeys hget0 hkey0
      have hfa : armFn (k, be) = some (Aiur.Generic.Pattern.construct (.named (dataName did) []) (ctorNameOf idx0 entry0.key)
          (List.replicate entry0.arity .wildcard), be) := by
        simp only [armFn, hany, ↓reduceIte, hce]
      simp only [List.filterMap_cons, hfa]
      constructor
      · intro bs body hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
          hkey0, hwsLen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
          bind, Except.bind, pure, Except.pure] at hs
        rw [matchListWith_attach_eq_t, matchListWith_replicate_wildcard_t entry0.arity ws hwsLen] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨be, by simp, rfl, rfl⟩
      · intro hs
        simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
          qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
          List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
          hkey0, hwsLen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
          bind, Except.bind, pure, Except.pure] at hs
        rw [matchListWith_attach_eq_t, matchListWith_replicate_wildcard_t entry0.arity ws hwsLen] at hs
        cases hs
    · have hneB : (k == k0) = false := beq_false_of_ne hEqK
      cases hfa : armFn (k, be) with
      | none =>
        simp only [List.filterMap_cons, hfa]
        exact ⟨fun bs body hs => by
          obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs
          exact ⟨be', by simp [hneB, hf], rfl, rfl⟩,
          fun hs => by simp [hneB, ih.2 hs]⟩
      | some pa =>
        have hfa0 := hfa
        simp only [armFn] at hfa
        split at hfa
        · cases hce : cx.ctorEntry? k with
          | none => simp [hce] at hfa
          | some ie =>
            rcases ie with ⟨idx', entry'⟩
            simp only [hce, Option.some.injEq] at hfa
            subst hfa
            obtain ⟨hget', hkey'⟩ := ctorEntry?_sound hce
            have hnmNe : ctorNameOf idx0 k0 ≠ ctorNameOf idx' entry'.key := fun heq => by
              rw [← hkey0] at heq
              obtain ⟨rfl, hentryEq⟩ := ctorNameOf_inj_of_nodup hnd hget0 hget' heq
              subst hentryEq
              exact hEqK (hkey'.symm.trans hkey0)
            have hnmNeB : (ctorNameOf idx0 k0 != ctorNameOf idx' entry'.key) = true := bne_iff_ne.mpr hnmNe
            simp only [List.filterMap_cons, hfa0]
            constructor
            · intro bs body hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
                bne_self_eq_false, Bool.false_or, hnmNeB, Bool.true_or, bind, Except.bind,
                pure, Except.pure] at hs
              obtain ⟨be', hf, rfl, rfl⟩ := ih.1 bs body hs
              exact ⟨be', by simp [hneB, hf], rfl, rfl⟩
            · intro hs
              simp only [List.map_cons, SourceSemantics.selectArm, qualifyPatF, qualifyPat,
                qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map, World.matchPattern,
                matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
                List.map_nil, List.isEmpty_nil, ↓reduceIte, hrepWild, List.length_replicate,
                bne_self_eq_false, Bool.false_or, hnmNeB, Bool.true_or, bind, Except.bind,
                pure, Except.pure] at hs
              simp [hneB, ih.2 hs]
        · cases hfa

private theorem ite_tlower_inv {c : Bool} {t f : TLowerM Lower.Expr} {s st' : TState} {e : Lower.Expr}
    (h : (if c = true then t else f) s = .ok (e, st')) :
    t s = .ok (e, st') ∨ f s = .ok (e, st') := by
  cases c <;> simp_all

/-- Backward simulation of `TypedLower.tCaseE`: connects an `EvalExprN` derivation of a
specialized typed `case` (on `.nat`/`.w8`/`.w16`, `.enum`, `.data`, `.obj`, `.irr`)
directly to `v.asCtor P.known` and the matched arm (or default) expression. -/
theorem eval_tCaseE {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F}
    (fc : FieldCompatible64 F) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    {dDepth : Nat} {nx : String} {rx retR : Rep}
    {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : TState} {res : Lower.Expr}
    {v : Fir.Val} {w : SourceValue F} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F}
    (hrxCore : isNatCoreRep rx = true)
    (hcase : tCaseE { P, cert, feat := scanFeatures P, sched } nx rx retR altEs dE st = .ok (res, st'))
    (hloc : locals.find? (·.1 == nx) = some (nx, w))
    (htvr : TVRScrut P cert (scanFeatures P) h rx v w)
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ k fs be loc',
      v.asCtor P.known = some (k, fs) ∧
      ((altEs.find? (·.1 == k) = some (k, be)) ∨
       (altEs.find? (·.1 == k) = none ∧ dE = some be)) ∧
      EvalExprN world dDepth [] loc' (qualifyExprF F be) h r h' ∧
      (loc' = locals ∨
        (rx = .obj ∧ ∃ kq n, st.nextLocal ≤ kq ∧ loc' = (localName kq, .field (n : F)) :: locals)) := by
  set cx : TCx := { P, cert, feat := scanFeatures P, sched }
  set firsts := Lower.firstPerKey [] altEs
  unfold tCaseE at hcase
  have hExtract : ∀ {α : Type} {g : TLowerM Lower.Expr} {f : Lower.Expr → TLowerM α}
      {r0 : α} {s' : TState},
      (match dE with
       | some e => (pure e : TLowerM Lower.Expr) >>= f
       | none => g >>= f) st = .ok (r0, s') →
      ∃ fb sFb,
        ((∃ e, dE = some e ∧ fb = e ∧ sFb = st) ∨ (dE = none ∧ g st = .ok (fb, sFb))) ∧
        f fb sFb = .ok (r0, s') := by
    intro α g f r0 s' h0
    cases dE with
    | some e =>
      obtain ⟨fb, sFb, h1, h2⟩ := tBind_step_inv h0
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨hfbEq, hsEq⟩ := h1; subst hfbEq; subst hsEq
      exact ⟨e, st, Or.inl ⟨e, rfl, rfl, rfl⟩, h2⟩
    | none =>
      obtain ⟨fb, sFb, h1, h2⟩ := tBind_step_inv h0
      exact ⟨fb, sFb, Or.inr ⟨rfl, h1⟩, h2⟩
  obtain ⟨fb, sFb, hfbRaw, hcase⟩ := hExtract hcase
  have hfbSpec : TStateLe st sFb ∧
      ((∃ e, dE = some e ∧ fb = e) ∨ (dE = none ∧ isTrapExpr fb)) := by
    rcases hfbRaw with ⟨e, hdEq, hfe, hse⟩ | ⟨hdEq, hfb⟩
    · subst hfe; subst hse; exact ⟨TStateLe.refl _, Or.inl ⟨fb, hdEq, rfl⟩⟩
    · have ⟨htrp, hle, _⟩ := tTrapE_ok_inv hfb (fun _ _ _ => rfl)
        (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
        (fun _ _ => rfl) (fun _ _ => rfl)
      exact ⟨hle, Or.inr ⟨hdEq, htrp⟩⟩
  have hpickSome : ∀ (k : CtorKey) {loc' : Environment F Nat},
      EvalExprN world dDepth [] loc' (qualifyExprF F (((firsts.find? (·.1 == k)).map (·.2)).getD fb)) h r h' →
      (altEs.find? (·.1 == k) = some (k, ((firsts.find? (·.1 == k)).map (·.2)).getD fb)) ∨
      (altEs.find? (·.1 == k) = none ∧ dE = some (((firsts.find? (·.1 == k)).map (·.2)).getD fb)) := by
    intro k loc' evB
    cases hf : altEs.find? (·.1 == k) with
    | some kb =>
      rcases kb with ⟨k', b'⟩
      have hk'Eq : k' = k := beq_iff_eq.mp (by simpa using List.find?_some hf)
      rcases hk'Eq with rfl
      have hff : firsts.find? (·.1 == k') = some (k', b') := by
        dsimp only [firsts]; rw [firstPerKey_nil_find?]; exact hf
      rw [hff]; simp
    | none =>
      have hff : firsts.find? (·.1 == k) = none := by
        dsimp only [firsts]; rw [firstPerKey_nil_find?]; exact hf
      simp only [hff, Option.map_none, Option.getD_none] at evB ⊢
      rcases hfbSpec.2 with ⟨e, rfl, rfl⟩ | ⟨rfl, htrp⟩
      · exact Or.inr ⟨trivial, rfl⟩
      · exact False.elim (evalExprN_of_isTrapExpr htrp evB)
  cases rx with
  | w32 | w64 => simp [isNatCoreRep] at hrxCore
  | irr =>
    have htrp := (tTrapE_ok_inv hcase (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl)) (fun _ _ => rfl) (fun _ _ => rfl)).1
    exact False.elim (evalExprN_of_isTrapExpr htrp ev)
  | nat b | w8 | w16 =>
    obtain ⟨zBody, sZ, hz, hcase⟩ := tBind_step_inv hcase
    obtain ⟨sBody, sS, hs, hcase⟩ := tBind_step_inv hcase
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
    obtain ⟨rfl, rfl⟩ := hcase
    have ⟨n, hnLim, hvEq, hwEq⟩ : ∃ n, n < natLimit ∧ v = .lit (.nat n) ∧ w = .field (n : F) := by
      cases htvr
      rename_i hlt
      first
      | exact ⟨_, (Nat.lt_min.mp hlt).2, rfl, rfl⟩
      | exact ⟨_, lt_trans hlt (by decide), rfl, rfl⟩
    subst hvEq; subst hwEq
    obtain ⟨vx, hm, evX, hbr⟩ := evalExprN_match_lit_wild_inv ev
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX
    obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
    rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
    obtain ⟨_, rfl⟩ := hlx
    rcases hbr with ⟨hn0F, evZ⟩ | ⟨hnNeF, evS⟩
    · have hn0 : n = 0 := fc.natCast_inj56 hnLim (by unfold natLimit; omega) (by simpa using Value.field.inj hn0F)
      subst hn0
      cases hkz : P.known.natZero with
      | none =>
        dsimp only [cx] at hz; simp only [hkz] at hz
        exact False.elim (evalExprN_of_isTrapExpr
          (tTrapE_ok_inv hz (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
            (fun _ _ => rfl) (fun _ _ => rfl)).1 evZ)
      | some kz =>
        dsimp only [cx] at hz
        simp only [hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        exact ⟨kz, [], _, locals, by simp [Fir.Val.asCtor, hkz], hpickSome kz evZ, evZ, Or.inl rfl⟩
    · cases n with
      | zero => exact False.elim (hnNeF (by simp))
      | succ m =>
        cases hks : P.known.natSucc with
        | none =>
          dsimp only [cx] at hs; simp only [hks] at hs
          exact False.elim (evalExprN_of_isTrapExpr
            (tTrapE_ok_inv hs (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
              (fun _ _ => rfl) (fun _ _ => rfl)).1 evS)
        | some ks =>
          dsimp only [cx] at hs
          simp only [hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨ks, [.lit (.nat m)], _, locals, by simp [Fir.Val.asCtor, hks], hpickSome ks evS, evS, Or.inl rfl⟩
  | «enum» ind =>
    cases hE : cx.cert.enum? ind with
    | none => simp only [hE] at hcase; exact False.elim (tLift_throw_elim hcase (fun _ _ => rfl))
    | some ks =>
      simp only [hE] at hcase
      obtain ⟨arms, sA, hmap, hcase⟩ := tBind_step_inv hcase
      rcases ite_tlower_inv hcase with hcase | hcase
      · have htrp := (tTrapE_ok_inv hcase (fun _ _ _ => rfl)
          (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
          (fun _ _ => rfl) (fun _ _ => rfl)).1
        exact False.elim (evalExprN_of_isTrapExpr htrp ev)
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        obtain ⟨ks', c, idx, entry, hE', hcMem, hget, hkey, har, rfl, rfl⟩ := TVR_enum_inv htvr
        rw [hE, Option.some.injEq] at hE'; subst hE'
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
        rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
        obtain ⟨_, rfl⟩ := hlx
        have hmapApp :
            List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
              (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2))
                (arms ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
              (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
          rw [List.map_append, List.map_append]
          congr 1
          · rw [List.map_map]; rfl
          · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
        have hsel := hmapApp ▸ hsel
        obtain ⟨hHit, hMiss⟩ :=
          selectArm_enumCase_t (world := world) (h := hm) hkeys hnd hcMem hget hkey firsts sFb sA arms hmap
        rcases selectArm_append_inv_t hsel with h1 | ⟨h1, h2⟩
        · obtain ⟨be, hff, rfl, rfl⟩ := hHit bs body h1
          rw [firstPerKey_nil_find?] at hff
          exact ⟨c.key, [], be, locals, rfl, Or.inl hff, evB, Or.inl rfl⟩
        · have hffNone := hMiss h1
          rw [firstPerKey_nil_find?] at hffNone
          cases hd : dE with
          | none => rw [hd] at h2; cases h2
          | some de =>
            rw [hd] at h2
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact ⟨c.key, [], de, locals, rfl, Or.inr ⟨hffNone, rfl⟩, evB, Or.inl rfl⟩
  | data did =>
    cases hD : cx.cert.data? did with
    | none => simp only [hD] at hcase; exact False.elim (tLift_throw_elim hcase (fun _ _ => rfl))
    | some D =>
      simp only [hD] at hcase
      obtain ⟨arms, sA, hmap, hcase⟩ := tBind_step_inv hcase
      rcases ite_tlower_inv hcase with hcase | hcase
      · have htrp := (tTrapE_ok_inv hcase (fun _ _ _ => rfl)
          (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
          (fun _ _ => rfl) (fun _ _ => rfl)).1
        exact False.elim (evalExprN_of_isTrapExpr htrp ev)
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        obtain ⟨D', c, fl, idx, entry, fs, ws, hD', hcMem, hget, hkey, hflen, hfllen, hfields, rfl, rfl⟩ :=
          htvr
        rw [hD, Option.some.injEq] at hD'; subst hD'
        have hwsLen : ws.length = entry.arity := by have ⟨h1, h2⟩ := hfields.length_eq; omega
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
        rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
        obtain ⟨_, rfl⟩ := hlx
        have hmapApp :
            List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
              (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2))
                (arms ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
              (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
          rw [List.map_append, List.map_append]
          congr 1
          · rw [List.map_map]; rfl
          · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
        have hsel := hmapApp ▸ hsel
        obtain ⟨hHit, hMiss⟩ :=
          selectArm_dataCase_t (world := world) (h := hm) hkeys hnd hcMem hget hkey hwsLen firsts sFb sA arms hmap
        rcases selectArm_append_inv_t hsel with h1 | ⟨h1, h2⟩
        · obtain ⟨be, hff, rfl, rfl⟩ := hHit bs body h1
          rw [firstPerKey_nil_find?] at hff
          exact ⟨c.key, fs, be, locals, rfl, Or.inl hff, evB, Or.inl rfl⟩
        · have hffNone := hMiss h1
          rw [firstPerKey_nil_find?] at hffNone
          cases hd : dE with
          | none => rw [hd] at h2; cases h2
          | some de =>
            rw [hd] at h2
            simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact ⟨c.key, fs, de, locals, rfl, Or.inr ⟨hffNone, rfl⟩, evB, Or.inl rfl⟩
  | obj =>
    obtain ⟨sM, hleM, _, hcase⟩ := tMark_step_inv hcase (fun _ _ => rfl)
      (fun _ => by constructor <;> first | exact id | (intro _; rfl))
    obtain ⟨erTr, sE, herTr, hcase⟩ := tBind_step_inv hcase
    obtain ⟨stTr, sSt, hstTr, hcase⟩ := tBind_step_inv hcase
    obtain ⟨herTrap, hleE, _⟩ := tTrapE_ok_inv herTr (fun _ _ _ => rfl)
      (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl)) (fun _ _ => rfl) (fun _ _ => rfl)
    obtain ⟨hstTrap, hleSt, _⟩ := tTrapE_ok_inv hstTr (fun _ _ _ => rfl)
      (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl)) (fun _ _ => rfl) (fun _ _ => rfl)
    have hvr := TVR_obj_inv htvr
    set arms := Lower.ctorArms ⟨P⟩ firsts
    set erasedArm : Lower.Pat × Lower.Expr := (pC "E" [], erTr)
    set strArm : Lower.Pat × Lower.Expr := (pC "S" [.wildcard], stTr)
    cases hskip : skipObjNatArm cx.P (Lower.firstPerKey [] altEs) with
    | true =>
      simp only [hskip, ↓reduceIte] at hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
      obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
      rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, rfl⟩ := hlx
      have hmapApp :
          List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
            (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2))
              (arms ++ [erasedArm, strArm] ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
            ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
            (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
        rw [List.map_append, List.map_append, List.map_append, List.map_append]
        congr 1
        · congr 1; rw [List.map_map]; rfl
        · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
      have hsel := hmapApp ▸ hsel
      cases hvr with
      | @nat n _ =>
        dsimp only [cx, skipObjNatArm] at hskip
        cases hkz : P.known.natZero with
        | none => simp [hkz] at hskip
        | some kz =>
          cases hks : P.known.natSucc with
          | none => simp [hkz, hks] at hskip
          | some ks =>
            simp only [hkz, hks, Bool.and_eq_true, Option.isNone_iff_eq_none] at hskip
            obtain ⟨hfindZ, hfindS⟩ := hskip
            rw [firstPerKey_nil_find?] at hfindZ hfindS
            have hmissArms : SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)])
                (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none :=
              selectArm_ctorArms_miss_t Lower.ctorNameOf_ne_N firsts
            have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)])
                ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
              have hNE : ("N" != "E") = true := by decide
              have hNS : ("N" != "S") = true := by decide
              simp only [erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm, pC,
                qualifyPatF, qualifyPat, qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map,
                World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
                Instance.symbol, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
                bne_self_eq_false, Bool.false_or, hNE, hNS, Bool.true_or,
                bind, Except.bind, pure, Except.pure]
            rcases selectArm_append_inv_t hsel with h12 | ⟨_, h3⟩
            · rcases selectArm_append_inv_t h12 with h1 | ⟨_, h2⟩
              · rw [hmissArms] at h1; cases h1
              · rw [hmissMid] at h2; cases h2
            · cases hd : dE with
              | none => rw [hd] at h3; cases h3
              | some de =>
                rw [hd] at h3
                simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3
                obtain ⟨rfl, rfl⟩ := h3
                cases n with
                | zero =>
                  exact ⟨kz, [], de, locals, by simp [Fir.Val.asCtor, hkz], Or.inr ⟨hfindZ, rfl⟩, evB, Or.inl rfl⟩
                | succ m =>
                  exact ⟨ks, [.lit (.nat m)], de, locals, by simp [Fir.Val.asCtor, hks], Or.inr ⟨hfindS, rfl⟩, evB, Or.inl rfl⟩
      | erased =>
        have hmissArms : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none :=
          selectArm_ctorArms_miss_t Lower.ctorNameOf_ne_E firsts
        have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
            ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
            .ok (some ([], qualifyExprF F erTr)) := by
          simp only [erasedArm, List.map_cons, SourceSemantics.selectArm, pC,
            qualifyPatF, qualifyPat, qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
            Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil,
            bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
            bind, Except.bind, pure, Except.pure]
          simp [matchListWith, pure, Except.pure]
        have hsel12 : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
            ((arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
             ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2))) =
            .ok (some ([], qualifyExprF F erTr)) := by
          have aux : ∀ l1 l2 res,
              SourceSemantics.selectArm world [] hm (.construct objQName "E" []) l1 = .ok none →
              SourceSemantics.selectArm world [] hm (.construct objQName "E" []) l2 = res →
              SourceSemantics.selectArm world [] hm (.construct objQName "E" []) (l1 ++ l2) = res := by
            intro l1; induction l1 with
            | nil => intro _ _ _ h2; exact h2
            | cons a1 tl1 ih1 =>
              intro l2 res h1 h2
              simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at h1 ⊢
              cases hm0 : world.matchPattern [] hm a1.1 (.construct objQName "E" []) with
              | error _ => simp [hm0] at h1
              | ok o => cases o with
                | some _ => simp [hm0, pure, Except.pure] at h1
                | none => simp only [hm0] at h1 ⊢; exact ih1 l2 res h1 h2
          exact aux _ _ _ hmissArms hselMid
        rcases selectArm_append_inv_t hsel with h12 | ⟨h12, _⟩
        · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
          obtain ⟨rfl, rfl⟩ := h12
          exact False.elim (evalExprN_of_isTrapExpr herTrap evB)
        · rw [hsel12] at h12; cases h12
      | @str s bw _ =>
        have hmissArms : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none :=
          selectArm_ctorArms_miss_t Lower.ctorNameOf_ne_S firsts
        have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
            ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
            .ok (some ([], qualifyExprF F stTr)) := by
          simp only [erasedArm, strArm, List.map_cons, SourceSemantics.selectArm, pC,
            qualifyPatF, qualifyPat, qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
            Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons,
            List.length_nil, bne_self_eq_false, Bool.false_or, Bool.or_self, Bool.false_eq_true,
            bind, Except.bind, pure, Except.pure]
          have hSE : ("S" != "E") = true := by decide
          simp [hSE, matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
        have hsel12 : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
            ((arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
             ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2))) =
            .ok (some ([], qualifyExprF F stTr)) := by
          have aux : ∀ l1 l2 res,
              SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw]) l1 = .ok none →
              SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw]) l2 = res →
              SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw]) (l1 ++ l2) = res := by
            intro l1; induction l1 with
            | nil => intro _ _ _ h2; exact h2
            | cons a1 tl1 ih1 =>
              intro l2 res h1 h2
              simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at h1 ⊢
              cases hm0 : world.matchPattern [] hm a1.1 (.construct objQName "S" [bw]) with
              | error _ => simp [hm0] at h1
              | ok o => cases o with
                | some _ => simp [hm0, pure, Except.pure] at h1
                | none => simp only [hm0] at h1 ⊢; exact ih1 l2 res h1 h2
          exact aux _ _ _ hmissArms hselMid
        rcases selectArm_append_inv_t hsel with h12 | ⟨h12, _⟩
        · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
          obtain ⟨rfl, rfl⟩ := h12
          exact False.elim (evalExprN_of_isTrapExpr hstTrap evB)
        · rw [hsel12] at h12; cases h12
      | @ctor ci idx entry fs ps hget hkey hflen hvrs =>
        have hpsLen : ps.length = entry.arity := by have := hvrs.length_eq; omega
        have hctorSel := selectArm_ctorArms_ctor_t (world := world) (h := hm) hnd hkeys hget hpsLen firsts
        rw [firstPerKey_nil_find?, hkey] at hctorSel
        have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps)
            ([erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
          have hE : (ctorNameOf idx ci.key != "E") = true := bne_iff_ne.mpr (Lower.ctorNameOf_ne_E idx ci.key)
          have hS : (ctorNameOf idx ci.key != "S") = true := bne_iff_ne.mpr (Lower.ctorNameOf_ne_S idx ci.key)
          simp only [erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm,
            pC, qualifyPatF, qualifyPat, qualifyTy, objTy, qualifyName_obj,
            Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
            Ty.subst, Ty.toCore, Instance.symbol, List.isEmpty_nil, ↓reduceIte, List.length_cons,
            List.length_nil, bne_self_eq_false, Bool.false_or, hE, hS, Bool.true_or,
            bind, Except.bind, pure, Except.pure]
        cases hf : altEs.find? (·.1 == ci.key) with
        | some kb =>
          rcases kb with ⟨k', be⟩
          have hk'Eq : k' = ci.key := beq_iff_eq.mp (by simpa using List.find?_some hf)
          subst hk'Eq
          rw [hf] at hctorSel
          simp only [Option.map_some] at hctorSel
          rcases selectArm_append_inv_t hsel with h12 | ⟨h12, _⟩
          · rcases selectArm_append_inv_t h12 with h1 | ⟨h1, _⟩
            · rw [hctorSel, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              exact ⟨ci.key, fs, be, locals, rfl, Or.inl hf, evB, Or.inl rfl⟩
            · rw [hctorSel] at h1; cases h1
          · exfalso
            have aux : ∀ l1 l2,
                SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps) (l1 ++ l2) = .ok none →
                SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps) l1 = .ok none := by
              intro l1; induction l1 with
              | nil => intro _ _; rfl
              | cons a1 tl1 ih1 =>
                intro l2 h0
                simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at h0 ⊢
                cases hm0 : world.matchPattern [] hm a1.1 (.construct objQName (ctorNameOf idx ci.key) ps) with
                | error _ => simp [hm0] at h0
                | ok o => cases o with
                  | some _ => simp [hm0, pure, Except.pure] at h0
                  | none => simp only [hm0] at h0 ⊢; exact ih1 l2 h0
            have := aux _ _ h12; rw [hctorSel] at this; cases this
        | none =>
          rw [hf] at hctorSel
          simp only [Option.map_none] at hctorSel
          rcases selectArm_append_inv_t hsel with h12 | ⟨_, h3⟩
          · rcases selectArm_append_inv_t h12 with h1 | ⟨_, h2⟩
            · rw [hctorSel] at h1; cases h1
            · rw [hmissMid] at h2; cases h2
          · cases hd : dE with
            | none => rw [hd] at h3; cases h3
            | some de =>
              rw [hd] at h3
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3
              obtain ⟨rfl, rfl⟩ := h3
              exact ⟨ci.key, fs, de, locals, rfl, Or.inr ⟨hf, rfl⟩, evB, Or.inl rfl⟩
    | false =>
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcase
      obtain ⟨q, sQ, hq, hcase⟩ := tBind_step_inv hcase
      have hqEq : q = localName sSt.nextLocal ∧ sQ = { sSt with nextLocal := sSt.nextLocal + 1 } := by
        have hstep : ∀ (fF : TLowerM String), fF sSt = .ok (q, sQ) →
            (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
            q = localName sSt.nextLocal ∧ sQ = { sSt with nextLocal := sSt.nextLocal + 1 } := by
          intro fF hf hdef; rw [hdef] at hf; simp only [Except.ok.injEq, Prod.mk.injEq] at hf
          exact ⟨hf.1.symm, hf.2.symm⟩
        exact hstep _ hq (fun _ => rfl)
      obtain ⟨rfl, rfl⟩ := hqEq
      obtain ⟨zBody, sZ, hz, hcase⟩ := tBind_step_inv hcase
      obtain ⟨sBody, sS, hs, hcase⟩ := tBind_step_inv hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨wx, hm, bs, body, evX, hsel, evB⟩ := evalExprN_match_inv ev
      obtain ⟨hlx, rfl⟩ := evalExprN_var_inv evX
      rw [hloc, Option.some.injEq, Prod.mk.injEq] at hlx
      obtain ⟨_, rfl⟩ := hlx
      set natArm : Lower.Pat × Lower.Expr :=
        (pN (.bind (localName sSt.nextLocal)), matchE (vE (localName sSt.nextLocal)) [(.literal 0, zBody), (.wildcard, sBody)])
      have hmapApp :
          List.map (fun arm => (Aiur.Generic.Pattern.map Nat.cast arm.1, Aiur.Generic.Expr.map Nat.cast arm.2))
            (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2))
              (arms ++ [natArm, erasedArm, strArm] ++ match dE with | some e => [(.wildcard, e)] | none => [])) =
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
            ([natArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
            (match dE with | some e => [(.wildcard, qualifyExprF F e)] | none => []) := by
        rw [List.map_append, List.map_append, List.map_append, List.map_append]
        congr 1
        · congr 1; rw [List.map_map]; rfl
        · cases dE <;> simp [qualifyPat, Aiur.Generic.Pattern.map, qualifyExprF]
      have hsel := hmapApp ▸ hsel
      have hleStM : st.nextLocal ≤ sSt.nextLocal := (((hfbSpec.1.trans hleM).trans hleE).trans hleSt).nextLocal
      cases hvr with
      | @nat n hn =>
        have hmissArms : SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)])
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none :=
          selectArm_ctorArms_miss_t Lower.ctorNameOf_ne_N firsts
        rcases selectArm_append_inv_t hsel with h12 | ⟨h12, _⟩
        · rcases selectArm_append_inv_t h12 with h1 | ⟨_, h2⟩
          · rw [hmissArms] at h1; cases h1
          · simp only [natArm, List.map_cons, SourceSemantics.selectArm, pN, qualifyPatF, qualifyPat,
              qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
              matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
              List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
              bne_self_eq_false, Bool.or_self, Bool.false_eq_true, bind, Except.bind,
              pure, Except.pure] at h2
            simp [matchListWith, matchPatternWith] at h2
            obtain ⟨rfl, rfl⟩ := h2
            obtain ⟨vq, hm1, evQ, hbr⟩ := evalExprN_match_lit_wild_inv evB
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evQ
            obtain ⟨hlq, rfl⟩ := evalExprN_var_inv evQ
            simp only [List.cons_append, List.nil_append, List.find?_cons, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq] at hlq
            obtain ⟨_, rfl⟩ := hlq
            rcases hbr with ⟨hn0F, evZ⟩ | ⟨hnNeF, evS⟩
            · have hn0 : n = 0 := fc.natCast_inj56 hn (by unfold natLimit; omega) (by simpa using Value.field.inj hn0F)
              subst hn0
              cases hkz : P.known.natZero with
              | none =>
                dsimp only [cx] at hz; simp only [hkz] at hz
                exact False.elim (evalExprN_of_isTrapExpr
                  (tTrapE_ok_inv hz (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
                    (fun _ _ => rfl) (fun _ _ => rfl)).1 evZ)
              | some kz =>
                dsimp only [cx] at hz
                simp only [hkz, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hz
                obtain ⟨rfl, rfl⟩ := hz
                simp only [List.cons_append, List.nil_append, Nat.cast_zero] at evZ
                exact ⟨kz, [], _, (localName sSt.nextLocal, .field (0 : F)) :: locals,
                  by simp [Fir.Val.asCtor, hkz], hpickSome kz evZ, evZ, Or.inr ⟨rfl, sSt.nextLocal, 0, hleStM, by simp⟩⟩
            · cases n with
              | zero => exact False.elim (hnNeF (by simp))
              | succ m =>
                cases hks : P.known.natSucc with
                | none =>
                  dsimp only [cx] at hs; simp only [hks] at hs
                  exact False.elim (evalExprN_of_isTrapExpr
                    (tTrapE_ok_inv hs (fun _ _ _ => rfl) (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
                      (fun _ _ => rfl) (fun _ _ => rfl)).1 evS)
                | some ks =>
                  dsimp only [cx] at hs
                  simp only [hks, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
                  obtain ⟨rfl, rfl⟩ := hs
                  simp only [List.cons_append, List.nil_append] at evS
                  exact ⟨ks, [.lit (.nat m)], _, (localName sSt.nextLocal, .field ((m + 1 : Nat) : F)) :: locals,
                    by simp [Fir.Val.asCtor, hks], hpickSome ks evS, evS, Or.inr ⟨rfl, sSt.nextLocal, m + 1, hleStM, by simp⟩⟩
        · exfalso
          have hstep : SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)])
              ([natArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
            have aux : ∀ l1 l2,
                SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)]) (l1 ++ l2) = .ok none →
                SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)]) l1 = .ok none →
                SourceSemantics.selectArm world [] hm (.construct objQName "N" [.field (n : F)]) l2 = .ok none := by
              intro l1; induction l1 with
              | nil => intro _ h0 _; exact h0
              | cons a1 tl1 ih1 =>
                intro l2 h0 h1
                simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at h0 h1
                cases hm0 : world.matchPattern [] hm a1.1 (.construct objQName "N" [.field (n : F)]) with
                | error _ => simp [hm0] at h1
                | ok o => cases o with
                  | some _ => simp [hm0, pure, Except.pure] at h1
                  | none => simp only [hm0] at h0 h1; exact ih1 l2 h0 h1
            exact aux _ _ h12 hmissArms
          simp only [natArm, List.map_cons, SourceSemantics.selectArm, pN, qualifyPatF, qualifyPat,
            qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map, World.matchPattern,
            matchPatternWith, constructorName, Ty.subst, Ty.toCore, Instance.symbol,
            List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons, List.length_nil,
            bne_self_eq_false, Bool.or_self, Bool.false_eq_true, bind, Except.bind,
            pure, Except.pure] at hstep
          simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hstep
      | erased =>
        have hmissArms : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none :=
          selectArm_ctorArms_miss_t Lower.ctorNameOf_ne_E firsts
        have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
            ([natArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
            .ok (some ([], qualifyExprF F erTr)) := by
          simp only [natArm, erasedArm, List.map_cons, SourceSemantics.selectArm, pN, pC,
            qualifyPatF, qualifyPat, qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
            Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons,
            List.length_nil, bne_self_eq_false, Bool.false_or, Bool.or_self, Bool.false_eq_true,
            bind, Except.bind, pure, Except.pure]
          have hEN : ("E" != "N") = true := by decide
          simp [hEN, matchListWith, pure, Except.pure]
        have hsel12 : SourceSemantics.selectArm world [] hm (.construct objQName "E" [])
            ((arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
             ([natArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2))) =
            .ok (some ([], qualifyExprF F erTr)) := by
          have aux : ∀ l1 l2 res,
              SourceSemantics.selectArm world [] hm (.construct objQName "E" []) l1 = .ok none →
              SourceSemantics.selectArm world [] hm (.construct objQName "E" []) l2 = res →
              SourceSemantics.selectArm world [] hm (.construct objQName "E" []) (l1 ++ l2) = res := by
            intro l1; induction l1 with
            | nil => intro _ _ _ h2; exact h2
            | cons a1 tl1 ih1 =>
              intro l2 res h1 h2
              simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at h1 ⊢
              cases hm0 : world.matchPattern [] hm a1.1 (.construct objQName "E" []) with
              | error _ => simp [hm0] at h1
              | ok o => cases o with
                | some _ => simp [hm0, pure, Except.pure] at h1
                | none => simp only [hm0] at h1 ⊢; exact ih1 l2 res h1 h2
          exact aux _ _ _ hmissArms hselMid
        rcases selectArm_append_inv_t hsel with h12 | ⟨h12, _⟩
        · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
          obtain ⟨rfl, rfl⟩ := h12
          exact False.elim (evalExprN_of_isTrapExpr herTrap evB)
        · rw [hsel12] at h12; cases h12
      | @str s bw _ =>
        have hmissArms : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
            (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none :=
          selectArm_ctorArms_miss_t Lower.ctorNameOf_ne_S firsts
        have hselMid : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
            ([natArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
            .ok (some ([], qualifyExprF F stTr)) := by
          simp only [natArm, erasedArm, strArm, List.map_cons, SourceSemantics.selectArm, pN, pC,
            qualifyPatF, qualifyPat, qualifyTy, objTy, qualifyName_obj, Aiur.Generic.Pattern.map,
            World.matchPattern, matchPatternWith, constructorName, Ty.subst, Ty.toCore,
            Instance.symbol, List.map_nil, List.isEmpty_nil, ↓reduceIte, List.length_cons,
            List.length_nil, bne_self_eq_false, Bool.false_or, Bool.or_self, Bool.false_eq_true,
            bind, Except.bind, pure, Except.pure]
          have hSN : ("S" != "N") = true := by decide
          have hSE : ("S" != "E") = true := by decide
          simp [hSN, hSE, matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure]
        have hsel12 : SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw])
            ((arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) ++
             ([natArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2))) =
            .ok (some ([], qualifyExprF F stTr)) := by
          have aux : ∀ l1 l2 res,
              SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw]) l1 = .ok none →
              SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw]) l2 = res →
              SourceSemantics.selectArm world [] hm (.construct objQName "S" [bw]) (l1 ++ l2) = res := by
            intro l1; induction l1 with
            | nil => intro _ _ _ h2; exact h2
            | cons a1 tl1 ih1 =>
              intro l2 res h1 h2
              simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at h1 ⊢
              cases hm0 : world.matchPattern [] hm a1.1 (.construct objQName "S" [bw]) with
              | error _ => simp [hm0] at h1
              | ok o => cases o with
                | some _ => simp [hm0, pure, Except.pure] at h1
                | none => simp only [hm0] at h1 ⊢; exact ih1 l2 res h1 h2
          exact aux _ _ _ hmissArms hselMid
        rcases selectArm_append_inv_t hsel with h12 | ⟨h12, _⟩
        · rw [hsel12, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h12
          obtain ⟨rfl, rfl⟩ := h12
          exact False.elim (evalExprN_of_isTrapExpr hstTrap evB)
        · rw [hsel12] at h12; cases h12
      | @ctor ci idx entry fs ps hget hkey hflen hvrs =>
        have hpsLen : ps.length = entry.arity := by have := hvrs.length_eq; omega
        have hctorSel := selectArm_ctorArms_ctor_t (world := world) (h := hm) hnd hkeys hget hpsLen firsts
        rw [firstPerKey_nil_find?, hkey] at hctorSel
        have hmissMid : SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps)
            ([natArm, erasedArm, strArm].map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok none := by
          have hN : (ctorNameOf idx ci.key != "N") = true := bne_iff_ne.mpr (Lower.ctorNameOf_ne_N idx ci.key)
          have hE : (ctorNameOf idx ci.key != "E") = true := bne_iff_ne.mpr (Lower.ctorNameOf_ne_E idx ci.key)
          have hS : (ctorNameOf idx ci.key != "S") = true := bne_iff_ne.mpr (Lower.ctorNameOf_ne_S idx ci.key)
          simp only [natArm, erasedArm, strArm, List.map_cons, List.map_nil, SourceSemantics.selectArm,
            pN, pC, qualifyPatF, qualifyPat, qualifyTy, objTy, qualifyName_obj,
            Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, constructorName,
            Ty.subst, Ty.toCore, Instance.symbol, List.isEmpty_nil, ↓reduceIte, List.length_cons,
            List.length_nil, bne_self_eq_false, Bool.false_or, hN, hE, hS, Bool.true_or,
            bind, Except.bind, pure, Except.pure]
        cases hf : altEs.find? (·.1 == ci.key) with
        | some kb =>
          rcases kb with ⟨k', be⟩
          have hk'Eq : k' = ci.key := beq_iff_eq.mp (by simpa using List.find?_some hf)
          subst hk'Eq
          rw [hf] at hctorSel
          simp only [Option.map_some] at hctorSel
          rcases selectArm_append_inv_t hsel with h12 | ⟨h12, _⟩
          · rcases selectArm_append_inv_t h12 with h1 | ⟨h1, _⟩
            · rw [hctorSel, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              exact ⟨ci.key, fs, be, locals, rfl, Or.inl hf, evB, Or.inl rfl⟩
            · rw [hctorSel] at h1; cases h1
          · exfalso
            have aux : ∀ l1 l2,
                SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps) (l1 ++ l2) = .ok none →
                SourceSemantics.selectArm world [] hm (.construct objQName (ctorNameOf idx ci.key) ps) l1 = .ok none := by
              intro l1; induction l1 with
              | nil => intro _ _; rfl
              | cons a1 tl1 ih1 =>
                intro l2 h0
                simp only [List.cons_append, SourceSemantics.selectArm, bind, Except.bind] at h0 ⊢
                cases hm0 : world.matchPattern [] hm a1.1 (.construct objQName (ctorNameOf idx ci.key) ps) with
                | error _ => simp [hm0] at h0
                | ok o => cases o with
                  | some _ => simp [hm0, pure, Except.pure] at h0
                  | none => simp only [hm0] at h0 ⊢; exact ih1 l2 h0
            have := aux _ _ h12; rw [hctorSel] at this; cases this
        | none =>
          rw [hf] at hctorSel
          simp only [Option.map_none] at hctorSel
          rcases selectArm_append_inv_t hsel with h12 | ⟨_, h3⟩
          · rcases selectArm_append_inv_t h12 with h1 | ⟨_, h2⟩
            · rw [hctorSel] at h1; cases h1
            · rw [hmissMid] at h2; cases h2
          · cases hd : dE with
            | none => rw [hd] at h3; cases h3
            | some de =>
              rw [hd] at h3
              simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith] at h3
              obtain ⟨rfl, rfl⟩ := h3
              exact ⟨ci.key, fs, de, locals, rfl, Or.inr ⟨hf, rfl⟩, evB, Or.inl rfl⟩

end TypedEnvsDec

/-! ## Section 7: Master Backward Simulation (`eval_tCodeE_sound_N`) -/

section MainTypedProof

variable {F : Type} [Field F] [DecidableEq F]

/-- Discharge `TypedLoweredWorld` purely from `checkTypedWorld` for any `coreProgram`
(since `coreProgram` rules out `usesW32`, hence `lp.tier ≠ .u32`). -/
theorem typedLoweredWorld_of_core (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hcore : coreProgram P cert = true)
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (s : Generic.Source F) (hchk : checkTypedWorld s lp = true) :
    TypedLoweredWorld P cert sched lp s.world :=
  typedLoweredWorld_of_check_noU32 fc hlow
    (tier_ne_u32_of_not_usesW32 hlow (coreProgram_not_usesW32 hcore)) s hchk

/-- Discharge `TypedLoweredWorld` purely from `checkTypedWorld` for any `natCoreProgram`
(since `natCoreProgram` rules out `usesW32`, hence `lp.tier ≠ .u32`). -/
theorem typedLoweredWorld_of_natCore (fc : FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram P cert = true)
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched profileRows = .ok lp)
    (s : Generic.Source F) (hchk : checkTypedWorld s lp = true) :
    TypedLoweredWorld P cert sched lp s.world :=
  typedLoweredWorld_of_core fc (natCoreProgram_coreProgram hnc) hlow s hchk

omit [Field F] [DecidableEq F] in
theorem isCleanNoU32_rewriteExpr {e : Lower.Expr} (hc : isCleanNoU32 e = true) :
    isCleanNoU32 (Peephole.rewriteExpr e) = true := by
  unfold Peephole.rewriteExpr
  rw [lowerByteShifts_eq_self_of_clean [] (isCleanNoU32_fuseExpr [] hc)]
  exact isCleanNoU32_fuseExpr [] hc

theorem evalFnN_rewritten_clean_inv {world : World F} {d : Nat} {name : String}
    {paramNames : List String} {body : Lower.Expr} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hwf : WorldHasFn world name paramNames (qualifyExprF F (Peephole.rewriteExpr body)))
    (hc : isCleanNoU32 body = true)
    (ev : EvalFnN world d name args h r h') :
    args.length = paramNames.length ∧
    EvalExprN world d [] (paramNames.zip args) (qualifyExprF F body) h r h' := by
  have hplain : isPlainExpr (qualifyExprF F (Peephole.rewriteExpr body)) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact isPlainExpr_of_isCleanNoU32 (isCleanNoU32_rewriteExpr hc)
  obtain ⟨hlen, evRew⟩ := evalFnN_plain_inv hwf hplain ev
  exact ⟨hlen, evalExprN_of_rewriteExpr_clean hc evRew⟩

omit [Field F] [DecidableEq F] in
private theorem evalCall_valOk {P : Program} {cert : ShapeCert} (hchk : Checked P cert)
    {f : FunId} {k : Nat} {vs : List Fir.Val} {v : Fir.Val}
    (hsz : f < P.size) (hvs : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hcall : Fir.evalCall P k f vs = .ok v) :
    ValOk cert dummyEnc (cert.fn f).ret v :=
  Fir.Proof.Shape.checkSound P cert hchk f k vs v hsz hvs (by rw [Fir.run_eq]; exact hcall)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_bindTVm {n m : Nat} {vm : TVarMap} {ps : List Var}
    {nrs : List (String × Rep)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hpns : AllLocalLt m (nrs.map Prod.fst))
    (hle : n ≤ m) :
    AllLocalLt m ((bindTVm vm ps nrs).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  rcases bindTVm_mem hp with h1 | ⟨_, _, nr, hnr, rfl⟩
  · exact hvm.mono hle _ (List.mem_map.mpr ⟨p, h1, rfl⟩)
  · exact hpns _ (List.mem_map.mpr ⟨nr, hnr, rfl⟩)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_initOffs {m : Nat} {ps : List Var} {pns : List String} {rs : List Rep}
    (hpns : AllLocalLt m pns) :
    AllLocalLt m
      (((ps.zip (pns.zip rs)).filterMap fun (p, nm, r) =>
          match r with | .nat _ => some (p, (nm, 0)) | _ => none).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  simp only [List.mem_filterMap] at hq
  obtain ⟨⟨p, nm, r⟩, hmem, hcase⟩ := hq
  cases r <;> simp at hcase
  obtain ⟨rfl, rfl⟩ := hcase
  exact hpns _ (List.of_mem_zip (List.of_mem_zip hmem).2).1

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_offs_update {n m : Nat} {vm : TVarMap} {offs : OffMap}
    {x : Var} {xOff? : Option (String × Nat)}
    (hvm : AllLocalLt n (vm.map fun p => p.2.1))
    (hoffs : AllLocalLt n (offs.map fun p => p.2.1))
    (hxOff : ∀ baseNm d, xOff? = some (baseNm, d) →
      baseNm ∈ vm.map (fun p => p.2.1) ∨ baseNm ∈ offs.map (fun p => p.2.1))
    (hle : n ≤ m) :
    AllLocalLt m
      ((match xOff? with
        | some off => (x, off) :: offs.filter (·.1 != x)
        | none => offs.filter (·.1 != x)).map fun (p : Var × String × Nat) => p.2.1) := by
  have hfilt : AllLocalLt m ((offs.filter (·.1 != x)).map fun p => p.2.1) := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    exact hoffs.mono hle _ (List.mem_map.mpr ⟨q, List.mem_of_mem_filter hq, rfl⟩)
  cases xOff? with
  | none => exact hfilt
  | some off =>
    rcases off with ⟨b0, d0⟩
    intro s hs
    simp only [List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | htl
    · rcases hxOff s d0 rfl with hm1 | hm2
      · exact hvm.mono hle _ hm1
      · exact hoffs.mono hle _ hm2
    · exact hfilt s htl

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_loaded_filter {n m : Nat} {loaded : LoadedMap} {x : Var}
    (hld : AllLocalLt n (loaded.map fun p => p.2.1)) (hle : n ≤ m) :
    AllLocalLt m ((loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
  exact hld.mono hle _ (List.mem_map.mpr ⟨q, List.mem_of_mem_filter hq, rfl⟩)

omit [Field F] [DecidableEq F] in
private theorem AllLocalLt_loaded_insert {n k m : Nat} {loaded : LoadedMap} {x : Var} {d : Nat}
    (hld : AllLocalLt n (loaded.map fun p => p.2.1)) (hk : k < m) (hle : n ≤ m) :
    AllLocalLt m (((x, (localName k, d)) :: loaded.filter (·.1 != x)).map fun p => p.2.1) := by
  intro s hs
  simp only [List.map_cons, List.mem_cons] at hs
  rcases hs with rfl | htl
  · exact ⟨k, hk, rfl⟩
  · exact AllLocalLt_loaded_filter hld hle s htl

private theorem eval_capNames_any {world : World F} {d : Nat} {locals : Environment F Nat} :
    ∀ {nms : List String} {capWs : List (SourceValue F)} {h h' : Heap F},
      EvalArgsN world d [] locals (nms.map fun nm => qualifyExprF F (vE nm)) h capWs h' →
      EvalCapArgs locals nms capWs ∧ h' = h
  | [], _, _, _, .nil => ⟨trivial, rfl⟩
  | _ :: _, _, _, _, .cons h1 htl => by
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at h1
    obtain ⟨hlook, rfl⟩ := evalExprN_var_inv h1
    obtain ⟨htlCap, rfl⟩ := eval_capNames_any htl
    exact ⟨⟨hlook, htlCap⟩, rfl⟩

private theorem eval_tCaseE_scrut_loc {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {world : World F} {dDepth : Nat} {nx : String} {rx retR : Rep}
    {altEs : List (CtorKey × Lower.Expr)} {dE : Option Lower.Expr}
    {st st' : TState} {res : Lower.Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hrxCore : isNatCoreRep rx = true)
    (hcase : tCaseE { P, cert, feat := scanFeatures P, sched } nx rx retR altEs dE st = .ok (res, st'))
    (ev : EvalExprN world dDepth [] locals (qualifyExprF F res) h r h') :
    ∃ w, locals.find? (·.1 == nx) = some (nx, w) := by
  unfold tCaseE at hcase
  have hExtract : ∀ {α : Type} {g : TLowerM Lower.Expr} {f : Lower.Expr → TLowerM α}
      {r0 : α} {s' : TState},
      (match dE with
       | some e => (pure e : TLowerM Lower.Expr) >>= f
       | none => g >>= f) st = .ok (r0, s') →
      ∃ fb sFb, f fb sFb = .ok (r0, s') := by
    intro α g f r0 s' h0
    cases dE with
    | some e =>
      obtain ⟨fb, sFb, _, h2⟩ := tBind_step_inv h0
      exact ⟨fb, sFb, h2⟩
    | none =>
      obtain ⟨fb, sFb, _, h2⟩ := tBind_step_inv h0
      exact ⟨fb, sFb, h2⟩
  obtain ⟨fb, sFb, hcase⟩ := hExtract hcase
  cases rx with
  | w32 | w64 => simp [isNatCoreRep] at hrxCore
  | irr =>
    have htrp := (tTrapE_ok_inv hcase (fun _ _ _ => rfl)
      (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
      (fun _ _ => rfl) (fun _ _ => rfl)).1
    exact False.elim (evalExprN_of_isTrapExpr htrp ev)
  | nat _ | w8 | w16 =>
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
    obtain ⟨rfl, rfl⟩ := hcase
    simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
    obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
    exact ⟨w, hlx⟩
  | «enum» ind =>
    cases he : cert.enum? ind with
    | none => simp only [he] at hcase; exact False.elim (tLift_throw_elim hcase (fun _ _ => rfl))
    | some ks =>
      simp only [he] at hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      rcases ite_tlower_inv hcase with hcase | hcase
      · have htrp := (tTrapE_ok_inv hcase (fun _ _ _ => rfl)
          (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
          (fun _ _ => rfl) (fun _ _ => rfl)).1
        exact False.elim (evalExprN_of_isTrapExpr htrp ev)
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
        exact ⟨w, hlx⟩
  | data did =>
    cases hd : cert.data? did with
    | none => simp only [hd] at hcase; exact False.elim (tLift_throw_elim hcase (fun _ _ => rfl))
    | some D =>
      simp only [hd] at hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      rcases ite_tlower_inv hcase with hcase | hcase
      · have htrp := (tTrapE_ok_inv hcase (fun _ _ _ => rfl)
          (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
          (fun _ _ => rfl) (fun _ _ => rfl)).1
        exact False.elim (evalExprN_of_isTrapExpr htrp ev)
      · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
        obtain ⟨rfl, rfl⟩ := hcase
        simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
        obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
        exact ⟨w, hlx⟩
  | obj =>
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
    dsimp only at hcase
    cases hskip : skipObjNatArm P (Lower.firstPerKey [] altEs) with
    | true =>
      simp only [hskip, ↓reduceIte] at hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
      obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
      exact ⟨w, hlx⟩
    | false =>
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      obtain ⟨_, _, _, hcase⟩ := tBind_step_inv hcase
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
      obtain ⟨w, _, _, _, evX, _, _⟩ := evalExprN_match_inv ev
      obtain ⟨hlx, _⟩ := evalExprN_var_inv evX
      exact ⟨w, hlx⟩

omit [Field F] [DecidableEq F] in
private theorem tAltsE_find_sound {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {scrut : Var} {scrutR : Rep} :
    ∀ {alts : List Alt} {st st1 : TState} {altEs : List (CtorKey × Lower.Expr)} {k : CtorKey},
      tAltsE cx fid fsh retR vm jenv nz offs loaded scrut scrutR alts st = .ok (altEs, st1) →
      (∀ p, altEs.find? (·.1 == k) = some p →
        ∃ b stA stB,
          b.size ≤ Code.altsSize alts ∧
          tCodeE cx fid fsh retR vm jenv
            (if scrutR.isFieldNat && cx.P.known.natSucc == some k then
              if nz.contains scrut then nz else scrut :: nz
             else nz)
            offs loaded b stA = .ok (p.2, stB) ∧
          st.nextLocal ≤ stA.nextLocal ∧
          (∀ g ∈ stB.lifted, g ∈ st1.lifted) ∧
          DemandLe stB.demand st1.demand ∧
          (AltsOk cx.P cx.cert fsh alts → CodeOk cx.P cx.cert fsh b) ∧
          (altsNarrowFree cx.P cx.cert fsh alts = true → codeNarrowFree cx.P cx.cert fsh b = true) ∧
          (altsParamsNodup alts = true → codeParamsNodup b = true) ∧
          (altsNoWordPrims alts = true → codeNoWordPrims b = true) ∧
          (altsNatCoreReps cx.P cx.cert cx.feat fsh alts = true →
            codeNatCoreReps cx.P cx.cert cx.feat fsh b = true) ∧
          ∀ kc ρ J d, Fir.evalAlts cx.P kc ρ J k alts d = Fir.eval cx.P kc ρ J b) ∧
      (altEs.find? (·.1 == k) = none →
        ∀ kc ρ J d, Fir.evalAlts cx.P kc ρ J k alts d =
          match d with | some dc => Fir.eval cx.P kc ρ J dc | none => .stuck)
  | [], st, st1, altEs, k, h => by
    simp only [tAltsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hp => by simp at hp, fun _ kc ρ J d => Fir.evalAlts_nil cx.P kc ρ J k d⟩
  | .mk k' b :: rest, st, st1, altEs, k, h => by
    unfold tAltsE at h
    obtain ⟨be, sMid, hb, h⟩ := tBind_step_inv h
    obtain ⟨re, sEnd, hr, h⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hle1 := (tCodeE_spec hb).1
    have hle2 := (tAltsE_spec hr).1
    obtain ⟨ihSome, ihNone⟩ := tAltsE_find_sound (k := k) hr
    constructor
    · intro p hp
      simp only [List.find?_cons] at hp
      by_cases hk : k' = k
      · have hbeq : (k' == k) = true := beq_iff_eq.mpr hk
        simp only [hbeq, Option.some.injEq] at hp
        subst hp
        subst hk
        refine ⟨b, st, sMid, by simp [Code.altsSize], hb, Nat.le_refl _,
          fun g hg => hle2.lifted g hg, hle2.demand,
          fun hok => by cases hok with | cons hbOk _ => exact hbOk,
          fun hnf => by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.1,
          fun hpn => by simp only [altsParamsNodup, Bool.and_eq_true] at hpn; exact hpn.1,
          fun hnw => by simp only [altsNoWordPrims, Bool.and_eq_true] at hnw; exact hnw.1,
          fun hcr => by simp only [altsNatCoreReps, Bool.and_eq_true] at hcr; exact hcr.1,
          fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp⟩
      · have hbeq : (k' == k) = false := beq_false_of_ne hk
        simp only [hbeq] at hp
        obtain ⟨b', stA, stB, hsz, hcode, hleA, hlifB, hdemB, hokB, hnfB, hpnB, hnwB, hcrB, hev⟩ :=
          ihSome p hp
        refine ⟨b', stA, stB, by simp only [Code.altsSize]; omega, hcode,
          Nat.le_trans hle1.nextLocal hleA, hlifB, hdemB,
          fun hok => hokB (by cases hok with | cons _ hrOk => exact hrOk),
          fun hnf => hnfB (by simp only [altsNarrowFree, Bool.and_eq_true] at hnf; exact hnf.2),
          fun hpn => hpnB (by simp only [altsParamsNodup, Bool.and_eq_true] at hpn; exact hpn.2),
          fun hnw => hnwB (by simp only [altsNoWordPrims, Bool.and_eq_true] at hnw; exact hnw.2),
          fun hcr => hcrB (by simp only [altsNatCoreReps, Bool.and_eq_true] at hcr; exact hcr.2),
          fun kc ρ J d => by rw [Fir.evalAlts_cons]; simp only [hk, ↓reduceIte]; exact hev kc ρ J d⟩
    · intro hnone kc ρ J d
      simp only [List.find?_cons] at hnone
      by_cases hk : k' = k
      · have hbeq : (k' == k) = true := beq_iff_eq.mpr hk
        simp [hbeq] at hnone
      · have hbeq : (k' == k) = false := beq_false_of_ne hk
        simp only [hbeq] at hnone
        rw [Fir.evalAlts_cons]
        simp only [hk, ↓reduceIte]
        exact ihNone hnone kc ρ J d

omit [Field F] [DecidableEq F] in
private theorem tOptE_none_inv {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {st st' : TState} {res : Option Lower.Expr}
    (h : tOptE cx fid fsh retR vm jenv nz offs loaded none st = .ok (res, st')) :
    res = none ∧ st' = st := by
  simp only [tOptE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [Field F] [DecidableEq F] in
private theorem tOptE_some_inv {cx : TCx} {fid : FunId} {fsh : FunShapes} {retR : Rep}
    {vm : TVarMap} {jenv : List TJEntry} {nz : List Var} {offs : OffMap} {loaded : LoadedMap}
    {c : Code} {st st' : TState} {res : Option Lower.Expr}
    (h : tOptE cx fid fsh retR vm jenv nz offs loaded (some c) st = .ok (res, st')) :
    ∃ ce, tCodeE cx fid fsh retR vm jenv nz offs loaded c st = .ok (ce, st') ∧ res = some ce := by
  unfold tOptE at h
  obtain ⟨ce, s1, hc, h⟩ := tBind_step_inv h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨ce, hc, rfl⟩

/-- Depth-indexed inductive invariant for typed `Fir.Code` backward simulation, for code that is
narrow-free (`codeNarrowFree`: no branch narrowing after a `Nat` bound test), as the gate
`noNatBoundNarrowing` guarantees for every function body. -/
def TCodeSoundAt (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (world : World F) (H : Heap F) (oB : Option Nat) (d : Nat) : Prop :=
  ∀ (fid : FunId) (fsh : FunShapes) (retR : Rep)
    (vm : TVarMap) (jenv : List TJEntry) (nz : List Var) (offs : OffMap) (loaded : LoadedMap)
    (c : Code) (st st' : TState) (e : Lower.Expr)
    (ρ : Env) (J : List Fir.JEntry) (locals : Environment F Nat)
    (h : Heap F) (r : SourceValue F) (h' : Heap F),
    let feat := scanFeatures P
    Heap.Extends h' H →
    retR = repOf P cert feat fsh.ret →
    isNatCoreRep retR = true →
    CodeOk P cert fsh c →
    codeParamsNodup c = true →
    codeNoWordPrims c = true →
    codeNatCoreReps P cert feat fsh c = true →
    codeNarrowFree P cert fsh c = true →
    (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
    (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, isNatCoreRep pr = true) →
    tCodeE { P, cert, feat, sched } fid fsh retR vm jenv nz offs loaded c st = .ok (e, st') →
    DemandLe st'.demand lp.demand →
    AllLocalLt st.nextLocal (vm.map fun p => p.2.1) →
    AllLocalLt st.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
    AllLocalLt st.nextLocal (offs.map fun p => p.2.1) →
    AllLocalLt st.nextLocal (loaded.map fun p => p.2.1) →
    (∀ g ∈ st'.lifted,
      isCleanNoU32 g.body = true ∧
      WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
        (qualifyExprF F (Peephole.rewriteExpr g.body))) →
    EnvOk cert dummyEnc fsh ρ →
    TEnvRel P cert feat h fsh vm ρ locals →
    TJEnvRel P cert feat world H oB d h fsh jenv J locals →
    NzRel ρ nz →
    OffsRel ρ locals offs →
    LoadedRel P cert feat h ρ vm locals loaded →
    EvalExprN world d [] locals (qualifyExprF F e) h r h' →
    ∃ k v, ClockBound oB d k ∧ Fir.eval P k ρ J c = .ok v ∧
      TVR P cert feat h' retR v r

theorem find?_zip_of_nodup {α : Type} :
    ∀ {ks : List String} {vs : List α} {k : String} {v : α},
      ks.Nodup → (k, v) ∈ ks.zip vs →
      (ks.zip vs).find? (·.1 == k) = some (k, v)
  | [], _, _, _, _, hmem => by cases hmem
  | _ :: _, [], _, _, _, hmem => by cases hmem
  | k0 :: ks, v0 :: vs, k, v, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | htl
    · simp
    · have hne : k0 ≠ k := fun heq => hnd.1 (heq ▸ (List.of_mem_zip htl).1)
      have hb : (k0 == k) = false := beq_false_of_ne hne
      simp only [List.zip_cons_cons, List.find?, hb]
      exact find?_zip_of_nodup hnd.2 htl

omit [DecidableEq F] in
theorem map_qualifyExprF_vE (xs : List String) :
    ((xs.map vE).map qualifyExpr).map (Aiur.Generic.Expr.map (Nat.cast (R := F))) =
      xs.map Aiur.Generic.Expr.var := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, vE, qualifyExpr, Aiur.Generic.Expr.map, ih]

theorem evalArgsN_map_var {world : World F} {d : Nat} {locals : Environment F Nat}
    {h h' : Heap F} :
    ∀ {ks : List String} {ws vals : List (SourceValue F)},
      ks.length = ws.length →
      (∀ p ∈ ks.zip ws, locals.find? (·.1 == p.1) = some p) →
      EvalArgsN world d [] locals (ks.map Aiur.Generic.Expr.var) h vals h' →
      vals = ws ∧ h' = h
  | [], [], vals, _, _, ev => by cases ev; exact ⟨rfl, rfl⟩
  | _ :: _, [], _, hlen, _, _ => by cases hlen
  | [], _ :: _, _, hlen, _, _ => by cases hlen
  | k :: ks, w :: ws, vals, hlen, hloc, ev => by
    cases ev with
    | cons evHead evTail =>
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv evHead
      have hkp : locals.find? (·.1 == k) = some (k, w) := hloc (k, w) (by simp)
      rw [hkp, Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨_, rfl⟩ := hfind
      obtain ⟨rfl, rfl⟩ := evalArgsN_map_var (Nat.succ.inj hlen)
        (fun p hp => hloc p (by simp [hp])) evTail
      exact ⟨rfl, rfl⟩

private theorem eval_ptrEqWrapperBody_sound_with
    (fc : FieldCompatible F) {P : Program} {cert : ShapeCert} {feat : Features}
    {world : World F} {d : Nat}
    {cands : List PtrEqCand} {w : PtrEqWrapSpec} {pfxNames : List String} {p0 p1 : String}
    {pfxVs : List Fir.Val} {v1 v2 : Fir.Val}
    {pfxWs : List (SourceValue F)} {w1 w2 r : SourceValue F} {h h' : Heap F}
    {PClock : Nat → Prop}
    (hchk : Checked P cert) (hnd : (objCtorNames P).Nodup)
    (hwrap : checkWrapSpec P cert feat cands w = true)
    (hReflCall : FirValKeyEq v1 v2 →
      ∃ k ci, PClock k ∧ Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok (.ctor ci []) ∧
        ci.key = w.trueCtor)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (htvr1 : TVR P cert feat h (.data w.dataId) v1 w1)
    (htvr2 : TVR P cert feat h (.data w.dataId) v2 w2)
    (ev : EvalExprN world d [] ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]))
      (qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1)) h r h') :
    (h' = h ∧ ∃ k v, PClock k ∧ Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v ∧
      TVR P cert feat h' (.enum w.retEnumId) v r) ∨
    (∃ d'', d'' < d ∧
      EvalFnN world d'' (qualified (slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h') := by
  unfold ptrEqWrapperBody at ev
  obtain ⟨_, hmid, evPtr, hArm⟩ := evalExprN_match_lit_wild_inv ev
  simp only [qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map, List.map] at evPtr
  obtain ⟨_, _, _, hm, equal, evL, evR, _, _, rfl, hsound⟩ := evalExprN_ptrEq_inv evPtr
  obtain ⟨hloc1, hhm⟩ := evalExprN_var_inv evL
  subst hm
  obtain ⟨hloc2, hhmid⟩ := evalExprN_var_inv evR
  subst hmid
  have hzipEq : (pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]) =
      pfxNames.zip pfxWs ++ [(p0, w1), (p1, w2)] := by
    rw [List.zip_append hpfxWLen]; rfl
  have hfind0 : ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2])).find? (·.1 == p0) = some (p0, w1) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hfind1 : ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2])).find? (·.1 == p1) = some (p1, w2) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  rw [hfind0, Option.some.injEq, Prod.mk.injEq] at hloc1
  obtain ⟨_, hw1Eq⟩ := hloc1
  rw [hfind1, Option.some.injEq, Prod.mk.injEq] at hloc2
  obtain ⟨_, hw2Eq⟩ := hloc2
  rcases hArm with ⟨hv1, evArm1⟩ | ⟨_, evArm2⟩
  · left
    have heqTrue : equal = true := by
      cases equal with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.field.injEq, Nat.cast_one] at hv1
        exact absurd hv1 (zero_ne_one (α := F))
    have hveq : HeapValueEq h w1 w2 := by rw [hw1Eq, hw2Eq]; exact hsound heqTrue
    have hkeq : FirValKeyEq v1 v2 := TVR_heapValueEq_inj fc hnd hchk.wf htvr1 htvr2 hveq
    unfold checkWrapSpec at hwrap
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hwrap
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, henumCheck⟩, hctorCheck⟩ := hwrap
    cases henum : cert.enum? w.retEnumId with
    | none => simp [henum] at henumCheck
    | some ks =>
      simp only [henum, List.contains_iff_mem] at henumCheck
      cases hatIdx : P.ctors[w.trueIdx]? with
      | none => simp [hatIdx] at hctorCheck
      | some entry =>
        simp only [hatIdx, Bool.and_eq_true, beq_iff_eq] at hctorCheck
        obtain ⟨⟨hentryKey, hentryAr⟩, hnmEq⟩ := hctorCheck
        obtain ⟨k, ci, hkP, hcall, hciKey⟩ := hReflCall hkeq
        simp only [qualifyExprF, qualifyExpr, qualifyName_enumName, Option.map_some, List.map_nil,
          Aiur.Generic.Expr.map] at evArm1
        obtain ⟨_, evArgs, rfl⟩ := evalExprN_construct_inv evArm1
        cases evArgs
        refine ⟨rfl, k, .ctor ci [], hkP, hcall, ?_⟩
        rw [hnmEq, ← hciKey]
        exact .enumVal henum (hciKey.symm ▸ henumCheck) hatIdx (hentryKey.trans hciKey.symm) hentryAr
  · right
    simp only [callE, qualifyExprF, qualifyExpr, qualifyName_slowFunName, Option.map_some,
      Aiur.Generic.Expr.map, map_qualifyExprF_vE] at evArm2
    obtain ⟨d'', _, _, hd'', evArgs, evSlow⟩ := evalExprN_call_inv evArm2
    have hallLen : (pfxNames ++ [p0, p1]).length = (pfxWs ++ [w1, w2]).length := by
      simp [hpfxWLen]
    obtain ⟨rfl, rfl⟩ := evalArgsN_map_var hallLen
      (fun p hp => find?_zip_of_nodup hpnsNd hp) evArgs
    exact ⟨d'', hd'', evSlow⟩

/-- **Operational Soundness of `TypedLower.ptrEqWrapperBody`**:
evaluating `ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1` on `pfxWs ++ [w1, w2]`
(with `w1, w2` related by `TVR` to `v1, v2` and `pfxVs.length = w.prefixLen`)
under a certified `checkReflEqProgram` / `checkWrapSpec` either:
* short-circuits on `ptrEq = 1`, proving `h' = h` and `∃ k v, Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v ∧ TVR P cert feat h' (.enum w.retEnumId) v r` via `TVR_heapValueEq_inj` + `evalCall_refl_of_checkReflEq`; OR
* falls through on `ptrEq = 0` to `EvalFnN world d'' (qualified (slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h'` at strictly smaller call depth `d'' < d`. -/
theorem eval_ptrEqWrapperBody_sound
    (fc : FieldCompatible F) {P : Program} {cert : ShapeCert} {feat : Features}
    {world : World F} {d : Nat}
    {cands : List PtrEqCand} {w : PtrEqWrapSpec} {pfxNames : List String} {p0 p1 : String}
    {pfxVs : List Fir.Val} {v1 v2 : Fir.Val}
    {pfxWs : List (SourceValue F)} {w1 w2 r : SourceValue F} {h h' : Heap F}
    (hchk : Checked P cert) (hnd : (objCtorNames P).Nodup)
    (hrefl : checkReflEqProgram P cert cands = true)
    (hwrap : checkWrapSpec P cert feat cands w = true)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxVLen : pfxVs.length = w.prefixLen)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (htvr1 : TVR P cert feat h (.data w.dataId) v1 w1)
    (htvr2 : TVR P cert feat h (.data w.dataId) v2 w2)
    (hvsOk : ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVs ++ [v1, v2]))
    (ev : EvalExprN world d [] ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]))
      (qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1)) h r h') :
    (h' = h ∧ ∃ k v, Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v ∧
      TVR P cert feat h' (.enum w.retEnumId) v r) ∨
    (∃ d'', d'' < d ∧
      EvalFnN world d'' (qualified (slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h') := by
  have hres := eval_ptrEqWrapperBody_sound_with (PClock := fun _ => True) fc hchk hnd hwrap
    (fun hkeq => by
      have hwrap' := hwrap
      unfold checkWrapSpec at hwrap'
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hwrap'
      obtain ⟨⟨⟨⟨⟨cand, hcandMem, ⟨hcandFid, hcandTc⟩, hcandPfx⟩, _⟩, _⟩, _⟩, _⟩ := hwrap'
      have hvsOk' : ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params (pfxVs ++ [v1, v2]) :=
        hcandFid.symm ▸ hvsOk
      obtain ⟨k, ci, hcall, hkci⟩ :=
        evalCall_refl_of_checkReflEq hchk hrefl hcandMem (hpfxVLen.trans hcandPfx.symm) hvsOk' hkeq
      exact ⟨k, ci, trivial, hcandFid ▸ hcall, hkci.trans hcandTc⟩)
    hpnsNd hpfxWLen htvr1 htvr2 ev
  rcases hres with ⟨hh, k, v, _, hcall, htvr⟩ | hfall
  · exact Or.inl ⟨hh, k, v, hcall, htvr⟩
  · exact Or.inr hfall

theorem evalArgs_map_var {world : World F} {locals : Environment F Nat} {h : Heap F} :
    ∀ {ks : List String} {ws : List (SourceValue F)},
      ks.length = ws.length →
      (∀ p ∈ ks.zip ws, locals.find? (·.1 == p.1) = some p) →
      EvalArgs world [] locals (ks.map Aiur.Generic.Expr.var) h ws h
  | [], [], _, _ => .nil
  | _ :: _, [], hlen, _ => by cases hlen
  | [], _ :: _, hlen, _ => by cases hlen
  | k :: ks, w :: ws, hlen, hloc =>
    .cons (.var (hloc (k, w) (by simp)))
      (evalArgs_map_var (Nat.succ.inj hlen) (fun p hp => hloc p (by simp [hp])))

omit [Field F] [DecidableEq F] in
private theorem fuseList_map_vE (env : Peephole.ConstEnv) :
    ∀ xs : List String, Peephole.fuseList env (xs.map vE) = xs.map vE
  | [] => rfl
  | _ :: tl => by simp [Peephole.fuseList, Peephole.fuseExpr, vE, fuseList_map_vE env tl]

omit [Field F] [DecidableEq F] in
/-- `Peephole.rewriteExpr` is the exact identity on `TypedLower.ptrEqWrapperBody`. -/
theorem rewriteExpr_ptrEqWrapperBody (w : PtrEqWrapSpec) (allParams : List String)
    (p0 p1 : String) :
    Peephole.rewriteExpr (ptrEqWrapperBody w allParams p0 p1) =
      ptrEqWrapperBody w allParams p0 p1 := by
  have hclean := isCleanNoU32_ptrEqWrapperBody w allParams p0 p1
  have hfuse : Peephole.fuseExpr [] (ptrEqWrapperBody w allParams p0 p1) =
      ptrEqWrapperBody w allParams p0 p1 := by
    simp only [ptrEqWrapperBody, matchE, callE, vE, Peephole.fuseExpr, Peephole.fuseList,
      Peephole.fuseArms, Peephole.patBoundNames, Peephole.envRemove, List.filter_nil,
      tryFuseCall_eq_none_of_clean (isPeepholeU32Name_slowFunName w.fid), Option.getD_none,
      fuseList_map_vE]
  unfold Peephole.rewriteExpr
  rw [hfuse, lowerByteShifts_eq_self_of_clean [] hclean]

/-- **Forward Operational Simulation of `TypedLower.ptrEqWrapperBody` (`S3-10` #2)**:
given `TVR`-related arguments `(v1, w1)` and `(v2, w2)`, certified reflexivity
`checkReflEqProgram P cert cands = true` + `checkWrapSpec P cert feat cands w = true`,
and a Fir evaluation `Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v`:
* when `w1 = w2` (pointer-equal), `ptrEq` returns `1` and short-circuits directly to `w.trueNm`
  on unchanged heap `h`, and by `TVR_heapValueEq_inj` + `evalCall_refl_of_checkReflEq` +
  `Fir.evalCall` determinism (`Fir.evalCall_mono`), `v` MUST be `.ctor ci []` with
  `ci.key = w.trueCtor`, matching the `ptrEq` fast-path return `w.trueNm`;
* when `w1 ≠ w2`, `ptrEq` returns `0` and delegates directly to `Prog::f<fid>_slow`, so
  forward `EvalFn` of `Prog::f<fid>_slow` (`hSlow`) yields forward `EvalExpr` of `ptrEqWrapperBody`. -/
theorem eval_ptrEqWrapperBody_fwd
    (fc : FieldCompatible F) {P : Program} {cert : ShapeCert} {feat : Features}
    {world : World F}
    {cands : List PtrEqCand} {w : PtrEqWrapSpec} {pfxNames : List String} {p0 p1 : String}
    {pfxVs : List Fir.Val} {v1 v2 v : Fir.Val} {k : Nat}
    {pfxWs : List (SourceValue F)} {w1 w2 : SourceValue F} {h : Heap F}
    (hchk : Checked P cert) (hnd : (objCtorNames P).Nodup)
    (hrefl : checkReflEqProgram P cert cands = true)
    (hwrap : checkWrapSpec P cert feat cands w = true)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxVLen : pfxVs.length = w.prefixLen)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (htvr1 : TVR P cert feat h (.data w.dataId) v1 w1)
    (htvr2 : TVR P cert feat h (.data w.dataId) v2 w2)
    (hvsOk : ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVs ++ [v1, v2]))
    (hcall : Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v)
    (hSlow : w1 ≠ w2 → ∃ r h', Heap.Extends h h' ∧
      EvalFn world (qualified (slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      TVR P cert feat h' (.enum w.retEnumId) v r) :
    ∃ r h', Heap.Extends h h' ∧
      EvalExpr world [] ((pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]))
        (qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1)) h r h' ∧
      TVR P cert feat h' (.enum w.retEnumId) v r := by
  have hwrap' := hwrap
  unfold checkWrapSpec at hwrap'
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hwrap'
  obtain ⟨⟨⟨⟨⟨cand, hcandMem, ⟨hcandFid, hcandTc⟩, hcandPfx⟩, hdip⟩, _⟩, henumCheck⟩, hctorCheck⟩ := hwrap'
  obtain ⟨a1, ha1Lt, rfl⟩ : ∃ a1, a1 < h.length ∧ w1 = .ptr (.enum (dataQName w.dataId)) a1 := by
    cases htvr1 with
    | dataVal hnp => rw [hdip] at hnp; cases hnp
    | dataPtrVal _ hat => exact ⟨_, (List.getElem?_eq_some_iff.mp hat).1, rfl⟩
  obtain ⟨a2, ha2Lt, rfl⟩ : ∃ a2, a2 < h.length ∧ w2 = .ptr (.enum (dataQName w.dataId)) a2 := by
    cases htvr2 with
    | dataVal hnp => rw [hdip] at hnp; cases hnp
    | dataPtrVal _ hat => exact ⟨_, (List.getElem?_eq_some_iff.mp hat).1, rfl⟩
  have hzipEq : (pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]) =
      pfxNames.zip pfxWs ++
        [(p0, Value.ptr (.enum (dataQName w.dataId)) a1), (p1, Value.ptr (.enum (dataQName w.dataId)) a2)] := by
    rw [List.zip_append hpfxWLen]; rfl
  have hfind0 : ((pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2])).find?
      (·.1 == p0) = some (p0, Value.ptr (.enum (dataQName w.dataId)) a1) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hfind1 : ((pfxNames ++ [p0, p1]).zip
      (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2])).find?
      (·.1 == p1) = some (p1, Value.ptr (.enum (dataQName w.dataId)) a2) :=
    find?_zip_of_nodup hpnsNd (by rw [hzipEq]; simp)
  have hbodyEq : qualifyExprF F (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1) =
      .matchValue (.builtin .ptrEq [.var p0, .var p1])
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] := by
    simp only [ptrEqWrapperBody, matchE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
      qualifyName_enumName, qualifyName_slowFunName, Option.map_some, List.map_cons, List.map_nil,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, map_qualifyExprF_vE]
  rw [hbodyEq]
  by_cases ha : a1 = a2
  · subst ha
    have evPtr : EvalExpr world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
        (.builtin .ptrEq [.var p0, .var p1]) h (.field (1 : F)) h :=
      .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil))
        ⟨rfl, ha1Lt, ha1Lt, true, rfl, fun _ => .refl _⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (1 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] =
        .ok (some ([], .construct (enumQName w.retEnumId) (some []) w.trueNm [])) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have evArm1 : EvalExpr world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
        (.construct (enumQName w.retEnumId) (some []) w.trueNm []) h
        (.construct (enumQName w.retEnumId) w.trueNm []) h := by
      simpa [instanceName, Instance.symbol] using
        (SourceSemantics.EvalExpr.construct (world := world) (types := [])
          (locals := (pfxNames ++ [p0, p1]).zip
            (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a1]))
          (name := enumQName w.retEnumId) (args := some []) (ctor := w.trueNm) (before := h) .nil)
    have hkeq : FirValKeyEq v1 v2 := TVR_heapValueEq_inj fc hnd hchk.wf htvr1 htvr2 (.refl _)
    have hvsOk' : ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params (pfxVs ++ [v1, v2]) :=
      hcandFid.symm ▸ hvsOk
    obtain ⟨k', ci, hcallRefl, hciKey⟩ :=
      evalCall_refl_of_checkReflEq hchk hrefl hcandMem (hpfxVLen.trans hcandPfx.symm) hvsOk' hkeq
    have hcallRefl' : Fir.evalCall P k' w.fid (pfxVs ++ [v1, v2]) = .ok (.ctor ci []) :=
      hcandFid ▸ hcallRefl
    have hvEq : v = .ctor ci [] := by
      have heq := (IxCC.Fir.evalCall_mono P w.fid (pfxVs ++ [v1, v2])).eq_of_ne_timeout
        (k := k) (k' := k')
        (by rw [hcall]; intro hto; cases hto)
        (by rw [hcallRefl']; intro hto; cases hto)
      rw [hcall, hcallRefl', Sem.Result.ok.injEq] at heq
      exact heq
    have hciTc : ci.key = w.trueCtor := hciKey.trans hcandTc
    cases henum : cert.enum? w.retEnumId with
    | none => simp [henum] at henumCheck
    | some ks =>
      simp only [henum, List.contains_iff_mem] at henumCheck
      cases hatIdx : P.ctors[w.trueIdx]? with
      | none => simp [hatIdx] at hctorCheck
      | some entry =>
        simp only [hatIdx, Bool.and_eq_true, beq_iff_eq] at hctorCheck
        obtain ⟨⟨hentryKey, hentryAr⟩, hnmEq⟩ := hctorCheck
        refine ⟨.construct (enumQName w.retEnumId) w.trueNm [], h, Heap.Extends.refl h,
          .matchValue evPtr hsel evArm1, ?_⟩
        rw [hvEq, hnmEq, ← hciTc]
        exact .enumVal henum (hciTc.symm ▸ henumCheck) hatIdx (hentryKey.trans hciTc.symm) hentryAr
  · have hneW : (Value.ptr (.enum (dataQName w.dataId)) a1 : SourceValue F) ≠
        Value.ptr (.enum (dataQName w.dataId)) a2 := fun h => ha (Value.ptr.inj h).2
    obtain ⟨r, h', hext, evSlow, htvrR⟩ := hSlow hneW
    have evPtr : EvalExpr world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        (.builtin .ptrEq [.var p0, .var p1]) h (.field (0 : F)) h :=
      .builtin (.cons (.var hfind0) (.cons (.var hfind1) .nil))
        ⟨rfl, ha1Lt, ha2Lt, false, rfl, fun h => by cases h⟩
    have hsel : SourceSemantics.selectArm world [] h (.field (0 : F))
        [ (.literal ((1 : Nat) : F), .construct (enumQName w.retEnumId) (some []) w.trueNm [])
        , (.wildcard, .call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) ] =
        .ok (some ([], .call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var))) := by
      simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
    have hallLen : (pfxNames ++ [p0, p1]).length =
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]).length := by
      simp [hpfxWLen]
    have evArgs : EvalArgs world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        ((pfxNames ++ [p0, p1]).map .var) h
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]) h :=
      evalArgs_map_var hallLen (fun p hp => find?_zip_of_nodup hpnsNd hp)
    have evArm2 : EvalExpr world [] ((pfxNames ++ [p0, p1]).zip
        (pfxWs ++ [Value.ptr (.enum (dataQName w.dataId)) a1, Value.ptr (.enum (dataQName w.dataId)) a2]))
        (.call (qualified (slowFunName w.fid)) (some []) ((pfxNames ++ [p0, p1]).map .var)) h r h' :=
      .call evArgs (by simpa [instanceName, Instance.symbol] using evSlow)
    exact ⟨r, h', hext, .matchValue evPtr hsel evArm2, htvrR⟩

/-- Function-level forward simulation for a `ptrEq`-wrapped function `Prog::f<fid>`
(stripping `Peephole.rewriteExpr` via `rewriteExpr_ptrEqWrapperBody`). -/
theorem evalFn_ptrEqWrapper_fwd
    (fc : FieldCompatible F) {P : Program} {cert : ShapeCert} {feat : Features}
    {world : World F}
    {cands : List PtrEqCand} {w : PtrEqWrapSpec} {pfxNames : List String} {p0 p1 : String}
    {pfxVs : List Fir.Val} {v1 v2 v : Fir.Val} {k : Nat}
    {pfxWs : List (SourceValue F)} {w1 w2 : SourceValue F} {h : Heap F}
    (hchk : Checked P cert) (hnd : (objCtorNames P).Nodup)
    (hrefl : checkReflEqProgram P cert cands = true)
    (hwrap : checkWrapSpec P cert feat cands w = true)
    (hpnsNd : (pfxNames ++ [p0, p1]).Nodup)
    (hpfxVLen : pfxVs.length = w.prefixLen)
    (hpfxWLen : pfxNames.length = pfxWs.length)
    (htvr1 : TVR P cert feat h (.data w.dataId) v1 w1)
    (htvr2 : TVR P cert feat h (.data w.dataId) v2 w2)
    (hvsOk : ValsOk cert dummyEnc (cert.fn w.fid).params (pfxVs ++ [v1, v2]))
    (hcall : Fir.evalCall P k w.fid (pfxVs ++ [v1, v2]) = .ok v)
    (hprep : world.prepare (qualified (funName w.fid)) (pfxWs ++ [w1, w2]) =
      .ok ([], (pfxNames ++ [p0, p1]).zip (pfxWs ++ [w1, w2]),
        qualifyExprF F (Peephole.rewriteExpr (ptrEqWrapperBody w (pfxNames ++ [p0, p1]) p0 p1))))
    (hSlow : w1 ≠ w2 → ∃ r h', Heap.Extends h h' ∧
      EvalFn world (qualified (slowFunName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      TVR P cert feat h' (.enum w.retEnumId) v r) :
    ∃ r h', Heap.Extends h h' ∧
      EvalFn world (qualified (funName w.fid)) (pfxWs ++ [w1, w2]) h r h' ∧
      TVR P cert feat h' (.enum w.retEnumId) v r := by
  rw [rewriteExpr_ptrEqWrapperBody] at hprep
  obtain ⟨r, h', hext, evBody, htvr⟩ :=
    eval_ptrEqWrapperBody_fwd fc hchk hnd hrefl hwrap hpnsNd hpfxVLen hpfxWLen
      htvr1 htvr2 hvsOk hcall hSlow
  exact ⟨r, h', hext, .intro hprep evBody, htvr⟩

/-- Derive `TFunSoundN P cert (scanFeatures P) world H oB d` from `∀ d' < d, TCodeSoundAt ... d'`. -/
theorem tFunSoundN_of_tCodeSound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F} {H : Heap F} {oB : Option Nat}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true)
    (hbud : PtrEqClockBudget P cert sched H oB) {d : Nat}
    (hCode : ∀ d' < d, TCodeSoundAt P cert sched lp world H oB d') :
    TFunSoundN P cert (scanFeatures P) world H oB d := by
  intro d' hd' f fd hfun hsz vs ws h r h' extH' htvrs hvsOk evFn
  have hchk := coreProgram_checked hcore
  obtain ⟨hpsOk, hbodyOk⟩ := hchk.funs f fd hfun
  obtain ⟨hpsNodup, hcodeNd, hcodeNoW, hretCore, hparamCore, hcodeCore⟩ :=
    coreProgram_funInfo hcore hfun hsz
  obtain ⟨baseIdx, stIn, stOut, body, hnl, _, hcode, hdemLp, hbodyClean, hwfMain, hwfLifted⟩ :=
    lw.hasFun hcore hfun hsz
  set feat := scanFeatures P
  set fsh := cert.fn f
  set ps := fd.params.map Prod.fst
  set paramReps := ps.map fun p => repOf P cert feat (fsh.var p)
  set pns := (List.range fd.params.length).map (fun k => localName (baseIdx + k))
  set initOffs : OffMap :=
    (ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
      match r with | .nat _ => some (p, (nm, 0)) | _ => none
  have hpnsLen : ps.length = pns.length := by simp [ps, pns]
  have hpnsNodup : pns.Nodup :=
    List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
  have hvslen : vs.length = fd.params.length := by
    have := htvrs.length_eq
    simp only [paramReps, ps, List.length_map] at this
    omega
  have henv0 : TEnvRel P cert feat h fsh [] .leaf [] :=
    { rep_eq := fun _ _ _ h => (by cases h), rel := fun _ _ _ _ h _ => (by cases h) }
  have henv : TEnvRel P cert feat h fsh (bindTVm [] ps (pns.zip paramReps))
      (Fir.bindAll .leaf ps vs) (pns.zip ws) := by
    simpa using TEnvRel.bindTVm_append hpnsLen hpnsNodup (by simp) (by simp) henv0 htvrs
  have hvmCore : ∀ p ∈ bindTVm [] ps (pns.zip paramReps), isNatCoreRep p.2.2 = true := by
    intro p hp
    rcases bindTVm_mem hp with h1 | ⟨_, _, nr, hnr, rfl⟩
    · cases h1
    · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hnr).2
      rw [← hqEq]; exact hparamCore q hq
  have hpnsLt : AllLocalLt stIn.nextLocal pns := by
    intro s hs
    simp only [pns, List.mem_map, List.mem_range] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    exact ⟨baseIdx + k, by omega, rfl⟩
  have hlocVm : AllLocalLt stIn.nextLocal ((bindTVm [] ps (pns.zip paramReps)).map fun p => p.2.1) := by
    apply AllLocalLt_bindTVm (n := 0) (by intro s hs; cases hs) _ (Nat.zero_le _)
    intro s hs
    obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs
    exact hpnsLt _ (List.of_mem_zip hnr).1
  have hlocJ : AllLocalLt stIn.nextLocal (([] : List TJEntry).flatMap fun je => je.capVars.map Prod.fst) := by
    intro s hs; simp at hs
  have hlocOffs : AllLocalLt stIn.nextLocal (initOffs.map fun p => p.2.1) :=
    AllLocalLt_initOffs hpnsLt
  have hEnvOk : EnvOk cert dummyEnc fsh (Fir.bindAll .leaf ps vs) :=
    Fir.Proof.Shape.envOk_bindAll ps fsh.params vs .leaf (Fir.Proof.Shape.envOk_leaf cert dummyEnc fsh)
      hpsOk hvsOk
  have hoffs : OffsRel (Fir.bindAll .leaf ps vs) (pns.zip ws) initOffs := by
    have h1 := OffsRel.of_initOffs (ρ := .leaf) (base := ([] : Environment F Nat))
      hpsNodup hpnsLen hpnsNodup (by simp) htvrs
    rw [List.nil_append] at h1
    convert h1 using 1
    simp only [initOffs, paramReps]
    congr 1
  have hlocLoaded : AllLocalLt stIn.nextLocal (([] : LoadedMap).map fun p => p.2.1) := by
    intro s hs; simp at hs
  have hnz : NzRel (Fir.bindAll .leaf ps vs) [] := fun _ hx => by cases hx
  have hRunBody : ∀ (dBody : Nat), dBody < d → dBody ≤ d' →
      EvalExprN world dBody [] (pns.zip ws) (qualifyExprF F body) h r h' →
      ∃ k v, ClockBound oB (d' + 1) k ∧ Fir.evalCall P k f vs = .ok v ∧
        TVR P cert feat h' (repOf P cert feat fsh.ret) v r := by
    intro dBody hdBody hdBodyLe evBody
    obtain ⟨k, v, hkBnd, heval, htvr⟩ := hCode dBody hdBody f fsh (repOf P cert feat fsh.ret)
      (bindTVm [] ps (pns.zip paramReps)) [] [] initOffs [] fd.body stIn stOut body
      (Fir.bindAll .leaf ps vs) [] (pns.zip ws) h r h'
      extH' rfl hretCore hbodyOk hcodeNd hcodeNoW hcodeCore (coreProgram_codeNarrowFree hcore hfun hsz)
      hvmCore (fun _ hm => by cases hm)
      hcode hdemLp hlocVm hlocJ hlocOffs hlocLoaded hwfLifted hEnvOk henv .nil hnz hoffs .nil evBody
    refine ⟨k + 1, v, (hkBnd.mono_bound hdBodyLe).succ, ?_, htvr⟩
    rw [Fir.evalCall_of P (k + 1) hfun]
    simp only [Fir.callFun, hvslen, ↓reduceIte, Sem.later]
    exact heval
  rcases hwfMain with hwfDirect | ⟨w, p0, p1, _, hpnsDrop, hwMem, hwFid, hwfWrap, hwfSlow⟩
  · obtain ⟨_, evBody⟩ := evalFnN_rewritten_clean_inv hwfDirect hbodyClean evFn
    exact hRunBody d' hd' (Nat.le_refl d') evBody
  · obtain ⟨_, evWrap⟩ :=
      evalFnN_rewritten_clean_inv hwfWrap (isCleanNoU32_ptrEqWrapperBody w pns p0 p1) evFn
    have hPlanOk := discoverPtrEqPlan_checked P cert feat sched
    unfold checkPtrEqPlan at hPlanOk
    simp only [Bool.and_eq_true, List.all_eq_true] at hPlanOk
    obtain ⟨hrefl, hallWraps⟩ := hPlanOk
    have hwrap : checkWrapSpec P cert feat (discoverPtrEqPlan P cert feat sched).cands w = true :=
      hallWraps w hwMem
    have hwrap' := hwrap
    unfold checkWrapSpec at hwrap'
    simp only [Bool.and_eq_true, hwFid, hfun, beq_iff_eq] at hwrap'
    obtain ⟨⟨⟨⟨_, _⟩, hsigCheck⟩, _⟩, _⟩ := hwrap'
    obtain ⟨hfdLen, hdropCheck⟩ := hsigCheck
    have hpsDropEq : (fd.params.map Prod.fst).drop w.prefixLen = ps.drop w.prefixLen := rfl
    rw [hpsDropEq] at hdropCheck
    cases hpsDrop : ps.drop w.prefixLen with
    | nil => simp [hpsDrop] at hdropCheck
    | cons pa r0 =>
      cases r0 with
      | nil => simp [hpsDrop] at hdropCheck
      | cons pb r1 =>
        cases r1 with
        | cons _ _ => simp [hpsDrop] at hdropCheck
        | nil =>
          simp only [hpsDrop, Bool.and_eq_true, beq_iff_eq] at hdropCheck
          obtain ⟨⟨hrepA, hrepB⟩, hrepRet⟩ := hdropCheck
          have hparamRepsDrop : paramReps.drop w.prefixLen = [.data w.dataId, .data w.dataId] := by
            simp only [paramReps, ← List.map_drop, hpsDrop, List.map_cons, List.map_nil, fsh]
            rw [hrepA, hrepB]
          have htvrsDrop := htvrs.drop w.prefixLen
          rw [hparamRepsDrop] at htvrsDrop
          generalize hvsDrop : vs.drop w.prefixLen = vsD at htvrsDrop
          generalize hwsDrop : ws.drop w.prefixLen = wsD at htvrsDrop
          cases htvrsDrop with
          | cons htvr1 rest1 =>
            cases rest1 with
            | cons htvr2 rest2 =>
              cases rest2
              rename_i v1 w1 v2 w2
              have hpnsSplit : pns.take w.prefixLen ++ [p0, p1] = pns := by
                rw [← hpnsDrop, List.take_append_drop]
              have hvsSplit : vs.take w.prefixLen ++ [v1, v2] = vs := by
                rw [← hvsDrop, List.take_append_drop]
              have hwsSplit : ws.take w.prefixLen ++ [w1, w2] = ws := by
                rw [← hwsDrop, List.take_append_drop]
              have hpfxVLen : (vs.take w.prefixLen).length = w.prefixLen := by
                rw [List.length_take]; omega
              have hwsLen : ws.length = pns.length := by
                have := htvrs.length_eq
                simp only [pns, paramReps, ps, List.length_map] at *
                omega
              have hpfxWLen : (pns.take w.prefixLen).length = (ws.take w.prefixLen).length := by
                simp [List.length_take, hwsLen]
              have hpnsNd' : (pns.take w.prefixLen ++ [p0, p1]).Nodup :=
                hpnsSplit.symm ▸ hpnsNodup
              have hvsOk' : ValsOk cert dummyEnc (cert.fn w.fid).params (vs.take w.prefixLen ++ [v1, v2]) := by
                rw [hwFid, hvsSplit]; exact hvsOk
              have evWrap' : EvalExprN world d' []
                  ((pns.take w.prefixLen ++ [p0, p1]).zip (ws.take w.prefixLen ++ [w1, w2]))
                  (qualifyExprF F (ptrEqWrapperBody w (pns.take w.prefixLen ++ [p0, p1]) p0 p1)) h r h' := by
                rw [hpnsSplit, hwsSplit]; exact evWrap
              have hReflCall : FirValKeyEq v1 v2 →
                  ∃ k ci, ClockBound oB (d' + 1) k ∧
                    Fir.evalCall P k w.fid (vs.take w.prefixLen ++ [v1, v2]) = .ok (.ctor ci []) ∧
                    ci.key = w.trueCtor := by
                intro hkeq
                cases oB with
                | none =>
                  have hwrap'' := hwrap
                  unfold checkWrapSpec at hwrap''
                  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hwrap''
                  obtain ⟨⟨⟨⟨⟨cand, hcandMem, ⟨hcandFid, hcandTc⟩, hcandPfx⟩, _⟩, _⟩, _⟩, _⟩ := hwrap''
                  have hvsOkCand : ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params
                      (vs.take w.prefixLen ++ [v1, v2]) := hcandFid.symm ▸ hvsOk'
                  obtain ⟨k, ci, hcall, hkci⟩ :=
                    evalCall_refl_of_checkReflEq hchk hrefl hcandMem (hpfxVLen.trans hcandPfx.symm)
                      hvsOkCand hkeq
                  exact ⟨k, ci, trivial, hcandFid ▸ hcall, hkci.trans hcandTc⟩
                | some B =>
                  have extH : Heap.Extends h H := evFn.heap_extends.trans extH'
                  obtain ⟨k, ci, hk, hcall, hkey⟩ :=
                    hbud w hwMem (vs.take w.prefixLen) v1 v2 w1 w2 hpfxVLen
                      (htvr1.extend extH) (htvr2.extend extH) hvsOk' hkeq
                  exact ⟨k, ci, ClockBound.of_le_slack hk, hcall, hkey⟩
              have hres := eval_ptrEqWrapperBody_sound_with fc.toFieldCompatible hchk lw.ctors_names_nodup
                hwrap hReflCall hpnsNd' hpfxWLen htvr1 htvr2 evWrap'
              rcases hres with ⟨_, k, v, hkBnd, hcall, htvrRet⟩ | ⟨d'', hd'', evSlow⟩
              · exact ⟨k, v, hkBnd, by rw [← hwFid, ← hvsSplit]; exact hcall,
                  by rw [show repOf P cert feat fsh.ret = .enum w.retEnumId from hrepRet]; exact htvrRet⟩
              · rw [hwsSplit] at evSlow
                obtain ⟨_, evBody⟩ :=
                  evalFnN_rewritten_clean_inv hwfSlow hbodyClean (hwFid ▸ evSlow)
                exact hRunBody d'' (Nat.lt_trans hd'' hd') (Nat.le_of_lt hd'') evBody

/-- **Master Backward Simulation Theorem for `TypedLower.tCodeE`** across all call depths `d`. -/
theorem eval_tCodeE_sound_N {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F} {H : Heap F} {oB : Option Nat}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true)
    (hbud : PtrEqClockBudget P cert sched H oB) :
    ∀ d : Nat, TCodeSoundAt P cert sched lp world H oB d := by
  have hchk := coreProgram_checked hcore
  have hwf := hchk.wf
  have hkeys := lw.ctors_keys_nodup
  have hnd := lw.ctors_names_nodup
  have hdatas := coreProgram_datasNatCoreReps hcore
  set feat := scanFeatures P
  set cx : TCx := { P, cert, feat, sched }
  intro d
  induction d using Nat.strongRecOn with
  | _ d ihD =>
    have hFunSound : TFunSoundN P cert feat world H oB d :=
      tFunSoundN_of_tCodeSound fc lw hcore hbud ihD
    have bySize : ∀ (n : Nat) (c : Code), c.size = n →
        ∀ fid fsh retR vm jenv nz offs loaded st st' e ρ J locals h r h',
          Heap.Extends h' H →
          retR = repOf P cert feat fsh.ret →
          isNatCoreRep retR = true →
          CodeOk P cert fsh c →
          codeParamsNodup c = true →
          codeNoWordPrims c = true →
          codeNatCoreReps P cert feat fsh c = true →
          codeNarrowFree P cert fsh c = true →
          (∀ p ∈ vm, isNatCoreRep p.2.2 = true) →
          (∀ ji ∈ jenv, ∀ pr ∈ ji.paramReps, isNatCoreRep pr = true) →
          tCodeE cx fid fsh retR vm jenv nz offs loaded c st = .ok (e, st') →
          DemandLe st'.demand lp.demand →
          AllLocalLt st.nextLocal (vm.map fun p => p.2.1) →
          AllLocalLt st.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
          AllLocalLt st.nextLocal (offs.map fun p => p.2.1) →
          AllLocalLt st.nextLocal (loaded.map fun p => p.2.1) →
          (∀ g ∈ st'.lifted,
            isCleanNoU32 g.body = true ∧
            WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
              (qualifyExprF F (Peephole.rewriteExpr g.body))) →
          EnvOk cert dummyEnc fsh ρ →
          TEnvRel P cert feat h fsh vm ρ locals →
          TJEnvRel P cert feat world H oB d h fsh jenv J locals →
          NzRel ρ nz →
          OffsRel ρ locals offs →
          LoadedRel P cert feat h ρ vm locals loaded →
          EvalExprN world d [] locals (qualifyExprF F e) h r h' →
          ∃ k v, ClockBound oB d k ∧ Fir.eval P k ρ J c = .ok v ∧
            TVR P cert feat h' retR v r := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ihS =>
        intro c hcsz fid fsh retR vm jenv nz offs loaded st st' e ρ J locals h r h'
          extH hretEq hretCore hCodeOk hcpNd hnoW hcoreCode hnf hvmCore hjCore hcode hdemLp
          hlocVm hlocJ hlocOffs hlocLoaded hLifted hEnvOk henv hjenv hnz hoffs hloaded ev
        cases c with
        | bind x rhs k =>
          cases codeOk_bind_inv_of_narrowFree hCodeOk hnf with
          | intro hrhsOk hkOk =>
            unfold tCodeE at hcode
            obtain ⟨s1, hle1, _, _, hcode⟩ := markRep_step_inv hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            simp only [codeParamsNodup, codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hcpNd hnoW hcoreCode
            have hrxCore : isNatCoreRep (repOf P cert feat (fsh.var x)) = true := hcoreCode.1
            have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
            have hBindCore :
                ∀ (sPre : TState) (loc0 : Environment F Nat) (ld0 : LoadedMap)
                  (re : Lower.Expr) (xOff? : Option (String × Nat)) (s2 s4 : TState) (ke : Lower.Expr),
                  tRhsE cx vm nz offs ld0 rhs (cx.rep (fsh.var x)) sPre = .ok ((re, xOff?), s2) →
                  tCodeE cx fid fsh retR ((x, localName s2.nextLocal, cx.rep (fsh.var x)) :: vm) jenv
                    (nz.filter (· != x))
                    (match xOff? with
                      | some off => (x, off) :: offs.filter (·.1 != x)
                      | none => offs.filter (·.1 != x))
                    (ld0.filter (·.1 != x)) k { s2 with nextLocal := s2.nextLocal + 1 } = .ok (ke, s4) →
                  s4 = st' →
                  AllLocalLt sPre.nextLocal (vm.map fun p => p.2.1) →
                  AllLocalLt sPre.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
                  AllLocalLt sPre.nextLocal (offs.map fun p => p.2.1) →
                  AllLocalLt sPre.nextLocal (ld0.map fun p => p.2.1) →
                  TEnvRel P cert feat h fsh vm ρ loc0 →
                  TJEnvRel P cert feat world H oB d h fsh jenv J loc0 →
                  OffsRel ρ loc0 offs →
                  LoadedRel P cert feat h ρ vm loc0 ld0 →
                  EvalExprN world d [] loc0 (qualifyExprF F (letE (localName s2.nextLocal) re ke)) h r h' →
                  ∃ k' v', ClockBound oB d k' ∧ Fir.eval P k' ρ J (.bind x rhs k) = .ok v' ∧
                    TVR P cert feat h' retR v' r := by
              intro sPre loc0 ld0 re xOff? s2 s4 ke hrhs hk hs4Eq
                hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hjenv0 hoffs0 hloaded0 evLet
              subst hs4Eq
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at evLet
              obtain ⟨w1, hm, evRhs, evK⟩ := evalExprN_let_bind_inv evLet
              have hle2 := (tRhsE_spec hrhs).1
              have hle4 := (tCodeE_spec hk).1
              have hle3 : TStateLe s2 { s2 with nextLocal := s2.nextLocal + 1 } :=
                ⟨Nat.le_succ _, Nat.le_refl _, rfl, DemandLe.refl _⟩
              have hdemS2 : DemandLe s2.demand lp.demand :=
                ((hle3.demand.trans hle4.demand).trans hdemLp)
              have hPreLeS2 : sPre.nextLocal ≤ s2.nextLocal := hle2.nextLocal
              have hfreshVm : localName s2.nextLocal ∉ vm.map (fun p => p.2.1) :=
                (hlocVm0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshJ : localName s2.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                (hlocJ0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshOffs : localName s2.nextLocal ∉ offs.map (fun p => p.2.1) :=
                (hlocOffs0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hfreshLoaded : localName s2.nextLocal ∉ ld0.map (fun p => p.2.1) :=
                (hlocLoaded0.mono hPreLeS2).not_mem (Nat.le_refl _)
              have hvmCore' : ∀ p ∈ ((x, localName s2.nextLocal, repOf P cert feat (fsh.var x)) :: vm),
                  isNatCoreRep p.2.2 = true := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | htl
                · exact hrxCore
                · exact hvmCore p htl
              have hlocVm' : AllLocalLt (s2.nextLocal + 1)
                  (((x, localName s2.nextLocal, repOf P cert feat (fsh.var x)) :: vm).map fun p => p.2.1) := by
                intro s hs
                simp only [List.map_cons, List.mem_cons] at hs
                rcases hs with rfl | htl
                · exact ⟨s2.nextLocal, by omega, rfl⟩
                · exact hlocVm0.mono (by omega) s htl
              have hlocJ' : AllLocalLt (s2.nextLocal + 1)
                  (jenv.flatMap fun je => je.capVars.map Prod.fst) :=
                hlocJ0.mono (by omega)
              have hlocLoaded' : AllLocalLt (s2.nextLocal + 1)
                  ((ld0.filter (·.1 != x)).map fun p => p.2.1) :=
                AllLocalLt_loaded_filter hlocLoaded0 (by omega)
              by_cases hcall : ∃ g as, rhs = .call g as
              · obtain ⟨g, as, rfl⟩ := hcall
                unfold tRhsE at hrhs
                dsimp only [cx] at hrhs
                cases hfun : P.fun? g with
                | none => simp only [hfun] at hrhs; exact False.elim (tLift_throw_elim hrhs (fun _ _ => rfl))
                | some gd =>
                  simp only [hfun] at hrhs
                  by_cases hsz : g < P.size
                  · simp only [hsz, ↓reduceIte] at hrhs
                    by_cases har : (as.length == gd.params.length) = true
                    · simp only [har, ↓reduceIte] at hrhs
                      obtain ⟨argEs, s2a, hmap, hrhs⟩ := tBind_step_inv hrhs
                      obtain ⟨eCo, s2b, hco, hrhs⟩ := tBind_step_inv hrhs
                      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrhs
                      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hrhs
                      obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv dummyEnc hrhsOk
                      obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                      have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
                        paramsOk_eq_map hgParamsOk
                      obtain ⟨_, _, _, hgRetCore, hgParamCore, _⟩ := coreProgram_funInfo hcore hfun hsz
                      have hσsCore : ∀ σ ∈ (cert.fn g).params, isNatCoreRep (repOf P cert feat σ) = true := by
                        intro σ hσ
                        rw [hgParamsEq] at hσ
                        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hσ
                        exact hgParamCore p hp
                      have hmap' : ((as.zip ((cert.fn g).params.map fun σ => repOf P cert feat σ)).mapM
                          (m := TLowerM) fun (a, pr) => tArgE cx vm a pr) sPre = .ok (argEs, s2a) := by
                        have hrepsEq : ((cert.fn g).params.map fun σ => repOf P cert feat σ) =
                            (gd.params.map Prod.fst).map (fun p => cx.rep ((cx.funShapes g).var p)) := by
                          rw [hgParamsEq, List.map_map]; rfl
                        rwa [hrepsEq]
                      have hdemS2a : DemandLe s2a.demand lp.demand :=
                        (coerceE_spec hco).1.demand.trans hdemS2
                      obtain ⟨v1, ⟨vs, hvs, k1, hk1Bnd, hcall1, hv1Ok⟩, htvr1, ext12⟩ :=
                        eval_coerceE_ext fc lw hwf hkeys hnd hdatas hco hgRetCore hrxCore hdemS2 evRhs
                          (Q := fun v => ∃ vs, evalArgs ρ as = some vs ∧
                            ∃ k1, ClockBound oB d k1 ∧ Fir.evalCall P k1 g vs = .ok v ∧
                              ValOk cert dummyEnc (fsh.var x) v)
                          (fun w0 hm0 evCall extHm0Hm => by
                            simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName,
                              Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evCall
                            obtain ⟨d', ws, hm1, hd', hargsEv, hcal⟩ := evalExprN_call_inv evCall
                            have hargsEv' : EvalArgsN world d [] loc0 (argEs.map (qualifyExprF F)) h ws hm1 :=
                              hargsEv
                            obtain ⟨vs, hvs, hvsOk, htvrs, ext1⟩ :=
                              eval_tArgEs fc lw hwf hkeys hnd hdatas hvmCore hEnvOk
                                hArgsOk hσsCore hmap' hdemS2a henv0 hargsEv'
                            have htvrs' : TVRs P cert feat hm1
                                ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p))
                                vs ws := by
                              simpa [feat, hgParamsEq, List.map_map, Function.comp_def] using htvrs
                            have extHm0H : Heap.Extends hm0 H :=
                              (extHm0Hm.trans evK.heap_extends).trans extH
                            obtain ⟨k1, v1, hk1Bnd, hcall1, htvr1⟩ :=
                              hFunSound d' hd' g gd hfun hsz vs ws hm1 w0 hm0 extHm0H htvrs' hvsOk hcal
                            have hv1Ok := hRetImp v1 (evalCall_valOk hchk hsz hvsOk hcall1)
                            exact ⟨v1, ⟨vs, hvs, k1, hk1Bnd.mono_bound hd', hcall1, hv1Ok⟩, htvr1,
                              ext1.trans hcal.heap_extends⟩)
                          (fun _ ⟨_, _, _, _, _, hvOk⟩ => CoerceTargetOk.of_valOk hvOk)
                      have henv' := (henv0.extend ext12).cons_fresh hfreshVm rfl htvr1
                      have hjenv' := (hjenv0.extend ext12).cons_unused (wx := w1) hfreshJ
                      have hnz' := hnz.filter_ne x v1
                      have hoffs' := hoffs0.update (x := x) (nx := localName s2b.nextLocal) (v := v1)
                        (w1 := w1) (xOff? := none) hfreshOffs (fun _ _ h0 => by cases h0)
                      have hloaded' := (hloaded0.extend ext12).filter_bind (x := x) (nx := localName s2b.nextLocal)
                        (rx := repOf P cert feat (fsh.var x)) (v := v1) (w1 := w1) hfreshLoaded
                      have hlocOffs' := AllLocalLt_offs_update (m := s2b.nextLocal + 1) hlocVm0 hlocOffs0
                        (x := x) (xOff? := none) (fun _ _ h0 => by cases h0) (by omega)
                      have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
                      obtain ⟨k2, v2, hk2Bnd, heval2, htvr2⟩ :=
                        ihS k.size hkSize k rfl fid fsh retR _ jenv _ _ _ _ s4 ke
                          (ρ.insert x v1) J ((localName s2b.nextLocal, w1) :: loc0) hm r h'
                          extH hretEq hretCore hkOk hcpNd hnoW.2 hcoreCode.2 (codeNarrowFree_bind hnf) hvmCore' hjCore hk hdemLp
                          hlocVm' hlocJ' hlocOffs' hlocLoaded' hLifted hEnvOk' henv' hjenv' hnz' hoffs' hloaded' evK
                      refine ⟨max k1 k2, v2, hk1Bnd.max hk2Bnd, ?_, htvr2⟩
                      rw [Fir.eval_bindCall, hvs]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
                      rw [FirFacts.evalCall_mono P hcall1 (Nat.le_max_left k1 k2)]
                      simp only [Sem.Result.bind_ok]
                      exact FirFacts.eval_mono P heval2 (Nat.le_max_right k1 k2)
                    · have harf : (as.length == gd.params.length) = false := Bool.eq_false_iff.mpr har
                      simp only [harf, Bool.false_eq_true, ↓reduceIte] at hrhs
                      obtain ⟨_, _, h1, _⟩ := tBind_step_inv hrhs
                      exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
                  · simp only [hsz, ↓reduceIte] at hrhs
                    obtain ⟨_, _, h1, _⟩ := tBind_step_inv hrhs
                    exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
              · have hnotCall : ∀ g as, rhs ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
                have hnoWR : noWordRhs rhs = true := by cases rhs <;> exact hnoW.1
                obtain ⟨v1, hEvalRhs, hv1Ok, htvr1, ext1, hxOff⟩ :=
                  eval_tRhsE_noncall fc lw hwf hkeys hnd hdatas hnoWR hrhsOk hEnvOk hvmCore
                    hlocVm0 hrxCore hrhs hdemS2 henv0 hnz hoffs0 hloaded0 hnotCall evRhs
                have henv' := (henv0.extend ext1).cons_fresh hfreshVm rfl htvr1
                have hjenv' := (hjenv0.extend ext1).cons_unused (wx := w1) hfreshJ
                have hnz' := hnz.filter_ne x v1
                have hoffs' := hoffs0.update (x := x) (nx := localName s2.nextLocal) (v := v1)
                  (w1 := w1) (xOff? := xOff?) hfreshOffs (fun baseNm d0 ho => by
                    obtain ⟨hmem, n0, hvEq, hn0, hbase⟩ := hxOff baseNm d0 ho
                    have hneNx : localName s2.nextLocal ≠ baseNm := by
                      intro heq; subst heq
                      rcases hmem with hm1 | hm2
                      · exact hfreshVm hm1
                      · exact hfreshOffs hm2
                    exact ⟨hneNx, n0, hvEq, hn0, hbase⟩)
                have hloaded' := (hloaded0.extend ext1).filter_bind (x := x) (nx := localName s2.nextLocal)
                  (rx := repOf P cert feat (fsh.var x)) (v := v1) (w1 := w1) hfreshLoaded
                have hlocOffs' := AllLocalLt_offs_update (m := s2.nextLocal + 1) hlocVm0 hlocOffs0
                  (x := x) (xOff? := xOff?) (fun baseNm d0 ho => (hxOff baseNm d0 ho).1) (by omega)
                have hEnvOk' := Fir.Proof.Shape.envOk_insert hEnvOk hv1Ok
                cases xOff? <;>
                  (obtain ⟨k2, v2, hk2Bnd, heval2, htvr2⟩ :=
                    ihS k.size hkSize k rfl fid fsh retR _ jenv _ _ _ _ s4 ke
                      (ρ.insert x v1) J ((localName s2.nextLocal, w1) :: loc0) hm r h'
                      extH hretEq hretCore hkOk hcpNd hnoW.2 hcoreCode.2 (codeNarrowFree_bind hnf) hvmCore' hjCore hk hdemLp
                      hlocVm' hlocJ' hlocOffs' hlocLoaded' hLifted hEnvOk' henv' hjenv' hnz' hoffs' hloaded' evK;
                   refine ⟨k2, v2, hk2Bnd, ?_, htvr2⟩;
                   rw [Fir.eval_bindRhs P k2 ρ J x rhs k hnotCall, hEvalRhs];
                   exact heval2)
            cases hpre : preloadProj? cx vm loaded x rhs k with
            | some znd =>
              rcases znd with ⟨z, nzNm, dZ⟩
              simp only [hpre] at hcode
              obtain ⟨_, hcode⟩ := tFreshLocal_step_inv hcode (fun _ => rfl)
              obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := tBind_step_inv hcode
              obtain ⟨_, hcode⟩ := tFreshLocal_step_inv hcode (fun _ => rfl)
              obtain ⟨ke, s4, hk, hcode⟩ := tBind_step_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨rfl, rfl⟩ := hcode
              simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                Aiur.Generic.Pattern.map] at ev
              obtain ⟨wNode, hm0, evLoad, evInner⟩ := evalExprN_let_bind_inv ev
              obtain ⟨hlookZ, hptrZ⟩ := preloadProj?_some hpre
              obtain ⟨rfl, vz, hρz, hnodeZ⟩ := evalExprN_load_ptr_data hlookZ hptrZ henv
                (by simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
              have hle1Nl : st.nextLocal ≤ s1.nextLocal := hle1.nextLocal
              have hle1Succ : st.nextLocal ≤ s1.nextLocal + 1 := Nat.le_trans hle1Nl (Nat.le_succ _)
              have hfreshVm0 : localName s1.nextLocal ∉ vm.map (fun p => p.2.1) :=
                (hlocVm.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshJ0 : localName s1.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                (hlocJ.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshOffs0 : localName s1.nextLocal ∉ offs.map (fun p => p.2.1) :=
                (hlocOffs.mono hle1Nl).not_mem (Nat.le_refl _)
              have hfreshLoaded0 : localName s1.nextLocal ∉ loaded.map (fun p => p.2.1) :=
                (hlocLoaded.mono hle1Nl).not_mem (Nat.le_refl _)
              exact hBindCore { s1 with nextLocal := s1.nextLocal + 1 }
                ((localName s1.nextLocal, wNode) :: locals)
                ((z, (localName s1.nextLocal, dZ)) :: loaded.filter (·.1 != z))
                re xOff? s2 s4 ke hrhs hk rfl
                (hlocVm.mono hle1Succ) (hlocJ.mono hle1Succ) (hlocOffs.mono hle1Succ)
                (AllLocalLt_loaded_insert hlocLoaded (Nat.lt_succ_self _) hle1Succ)
                (henv.cons_unused hfreshVm0) (hjenv.cons_unused hfreshJ0)
                (hoffs.cons_unused hfreshOffs0)
                (hloaded.insert hlookZ hptrZ hρz hnodeZ hfreshLoaded0)
                (by simpa only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                  Aiur.Generic.Pattern.map] using evInner)
            | none =>
              simp only [hpre] at hcode
              obtain ⟨⟨re, xOff?⟩, s2, hrhs, hcode⟩ := tBind_step_inv hcode
              obtain ⟨_, hcode⟩ := tFreshLocal_step_inv hcode (fun _ => rfl)
              obtain ⟨ke, s4, hk, hcode⟩ := tBind_step_inv hcode
              simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
              obtain ⟨rfl, rfl⟩ := hcode
              exact hBindCore s1 locals loaded re xOff? s2 s4 ke hrhs hk rfl
                (hlocVm.mono hle1.nextLocal) (hlocJ.mono hle1.nextLocal)
                (hlocOffs.mono hle1.nextLocal) (hlocLoaded.mono hle1.nextLocal)
                henv hjenv hoffs hloaded ev
        | jp j ps isRec body k =>
          cases hCodeOk with
          | jp hpsOk hbodyOk hkOk =>
            simp only [codeParamsNodup, codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hcpNd hnoW hcoreCode
            have hpsNodup : ps.Nodup := (Lower.allDistinct_iff_nodup ps).mp hcpNd.1.1
            have hpsCore : ∀ p ∈ ps, isNatCoreRep (repOf P cert feat (fsh.var p)) = true :=
              List.all_eq_true.mp hcoreCode.1.1
            unfold tCodeE at hcode
            obtain ⟨hle1, hcode⟩ := tFreshJp_step_inv hcode (fun _ => rfl)
            obtain ⟨s2, hle2, _, _, hcode⟩ := forIn_markRep_step_inv (g := Prod.snd) hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            obtain ⟨s3, hle3, _, _, hcode⟩ := forIn_markRep_step_inv (g := id) hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            obtain ⟨s4, hle4, _, _, hcode⟩ := markRep_step_inv hcode
              (fun _ => rfl) (fun _ => rfl)
              (fun r _ h1 h2 => by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
            obtain ⟨hle5, hcode⟩ := tFreshLocals_step_inv hcode (fun _ => rfl) (fun _ _ => rfl)
            obtain ⟨bodyExpr, s6, hbody, hcode⟩ := tBind_step_inv hcode
            obtain ⟨hle7, hk⟩ := tEmitLifted_step_inv hcode (fun _ _ => rfl)
            -- Abstract private `collectJpCaptures` and `tBindVm` via polymorphic helpers.
            have hCapSpec : ∀ (fCap : TVarMap → List TJEntry → List Var → JoinId → Bool → Code → Bool → List (String × Rep)),
                (∀ vm jenv ps j isRec body fc,
                  ((fCap vm jenv ps j isRec body fc).map Prod.fst).Nodup ∧
                  ∀ p ∈ fCap vm jenv ps j isRec body fc,
                    p ∈ (vm.map fun (q : Var × String × Rep) => q.2) ++ jenv.flatMap TJEntry.capVars) →
                ∀ (fBV : TVarMap → List Var → List (String × Rep) → TVarMap),
                (∀ vm ps nrs, fBV vm ps nrs = bindTVm vm ps nrs) →
                let capVars := fCap vm jenv ps j isRec body cx.sched.filterJpCaptures
                let jpName := jpFunName fid st.nextJp
                let paramReps := ps.map fun p => cx.rep (fsh.var p)
                let pns := (List.range ps.length).map fun i => localName (s4.nextLocal + i)
                let ji : TJEntry := ⟨j, jpName, capVars, paramReps, retR⟩
                let bodyVm := fBV vm ps (pns.zip paramReps)
                let bodyJenv := if isRec then ji :: jenv else jenv
                let bodyNz := nz.filter fun v => !ps.contains v
                let bodyOffs : OffMap :=
                  (ps.zip (pns.zip paramReps)).filterMap fun (p, nm, r) =>
                    match r with | .nat _ => some (p, (nm, 0)) | _ => none
                let liftedFn : Lower.Fn := {
                  name := jpName
                  params := capVars.map (fun (nm, r) => (nm, cx.aiurTy r)) ++
                    (pns.zip paramReps).map (fun (nm, r) => (nm, cx.aiurTy r))
                  result := cx.aiurTy retR
                  body := bodyExpr
                  isInline := shouldInlineJp cx.sched j isRec body k (cx.sched.forFun fid).splitFastpath
                }
                tCodeE cx fid fsh retR bodyVm bodyJenv bodyNz bodyOffs [] body
                  { s4 with nextLocal := s4.nextLocal + ps.length } = .ok (bodyExpr, s6) →
                tCodeE cx fid fsh retR vm (ji :: jenv) nz offs loaded k
                  { s6 with lifted := s6.lifted ++ [liftedFn] } = .ok (e, st') →
                ∃ kOut vOut, ClockBound oB d kOut ∧ Fir.eval P kOut ρ J (.jp j ps isRec body k) = .ok vOut ∧
                  TVR P cert feat h' retR vOut r := by
              intro fCap hCap fBV hBV capVars jpName paramReps pns ji bodyVm bodyJenv bodyNz bodyOffs
                liftedFn hbody' hk'
              have hbodyVmEq : bodyVm = bindTVm vm ps (pns.zip paramReps) := hBV _ _ _
              obtain ⟨hcapNodup, hcapMem⟩ := hCap vm jenv ps j isRec body cx.sched.filterJpCaptures
              have hlePre : TStateLe st s4 := ((hle1.trans hle2).trans hle3).trans hle4
              have hle6 := (tCodeE_spec hbody').1
              have hle8 := (tCodeE_spec hk').1
              have hdem6 : DemandLe s6.demand lp.demand := (hle7.demand.trans hle8.demand).trans hdemLp
              have hlocCap : AllLocalLt st.nextLocal (capVars.map Prod.fst) := by
                intro s hs
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
                rcases List.mem_append.mp (hcapMem p hp) with h1 | h2
                · obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp h1
                  exact hlocVm _ (List.mem_map.mpr ⟨q, hq, congrArg Prod.fst hqEq⟩)
                · obtain ⟨je, hje, hpe⟩ := List.mem_flatMap.mp h2
                  exact hlocJ _ (List.mem_flatMap.mpr ⟨je, hje, List.mem_map.mpr ⟨p, hpe, rfl⟩⟩)
              have hpnsLen : ps.length = pns.length := by simp [pns]
              have hpnsNodup : pns.Nodup :=
                List.Nodup.map (fun _ _ heq => by have := localName_inj heq; omega) List.nodup_range
              have hpnsLt : AllLocalLt (s4.nextLocal + ps.length) pns := by
                intro s hs
                simp only [pns, List.mem_map, List.mem_range] at hs
                obtain ⟨idx, hidx, rfl⟩ := hs
                exact ⟨s4.nextLocal + idx, by omega, rfl⟩
              have hpnsNotInCap : ∀ p ∈ pns, p ∉ capVars.map Prod.fst := by
                intro p hp hmem
                simp only [pns, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocCap.mono hlePre.nextLocal).not_mem (by omega) hmem
              have hpnsNotInVm : ∀ p ∈ pns, p ∉ vm.map (fun q => q.2.1) := by
                intro p hp hmem
                simp only [pns, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocVm.mono hlePre.nextLocal).not_mem (by omega) hmem
              have hpnsNotInJ : ∀ p ∈ pns, p ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) := by
                intro p hp hmem
                simp only [pns, List.mem_map, List.mem_range] at hp
                obtain ⟨idx, _, rfl⟩ := hp
                exact (hlocJ.mono hlePre.nextLocal).not_mem (by omega) hmem
              have hwfLiftedBody : ∀ g ∈ s6.lifted,
                  isCleanNoU32 g.body = true ∧
                  WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                    (qualifyExprF F (Peephole.rewriteExpr g.body)) := by
                intro g hg
                exact hLifted g (hle8.lifted g (List.mem_append_left _ hg))
              have hwfJpRaw : isCleanNoU32 liftedFn.body = true ∧
                  WorldHasFn world (qualified liftedFn.name) (liftedFn.params.map Prod.fst)
                    (qualifyExprF F (Peephole.rewriteExpr liftedFn.body)) :=
                hLifted liftedFn (hle8.lifted liftedFn (List.mem_append_right _ List.mem_cons_self))
              have hliftedParams : liftedFn.params.map Prod.fst = capVars.map Prod.fst ++ pns := by
                simp only [liftedFn, List.map_append, List.map_map]
                congr 1
                have hlenZip : pns.length = paramReps.length := by simp [pns, paramReps]
                change (pns.zip paramReps).map Prod.fst = pns
                exact List.map_fst_zip (Nat.le_of_eq hlenZip)
              have hbodyClean : isCleanNoU32 bodyExpr = true := hwfJpRaw.1
              have hwfJp : WorldHasFn world (qualified jpName) (capVars.map Prod.fst ++ pns)
                  (qualifyExprF F (Peephole.rewriteExpr bodyExpr)) := by
                simpa [liftedFn, hliftedParams] using hwfJpRaw.2
              have hparamRepsCore : ∀ pr ∈ paramReps, isNatCoreRep pr = true := by
                intro pr hpr
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
                exact hpsCore p hp
              have hbodyVmCore : ∀ p ∈ bodyVm, isNatCoreRep p.2.2 = true := by
                rw [hbodyVmEq]
                intro p hp
                rcases bindTVm_mem hp with h1 | ⟨_, _, nr, hnr, rfl⟩
                · exact hvmCore p h1
                · exact hparamRepsCore nr.2 (List.of_mem_zip hnr).2
              have hjCoreCons : ∀ ji' ∈ (ji :: jenv), ∀ pr ∈ ji'.paramReps, isNatCoreRep pr = true := by
                intro ji' hji'
                rcases List.mem_cons.mp hji' with rfl | htl
                · exact hparamRepsCore
                · exact hjCore ji' htl
              have hjCoreBody : ∀ ji' ∈ bodyJenv, ∀ pr ∈ ji'.paramReps, isNatCoreRep pr = true := by
                dsimp only [bodyJenv]
                cases isRec
                · exact hjCore
                · exact hjCoreCons
              have hlePreNl : st.nextLocal ≤ s4.nextLocal := hlePre.nextLocal
              have hlocVmBody : AllLocalLt (s4.nextLocal + ps.length) (bodyVm.map fun p => p.2.1) := by
                rw [hbodyVmEq]
                apply AllLocalLt_bindTVm hlocVm _ (by omega)
                intro s hs
                obtain ⟨nr, hnr, rfl⟩ := List.mem_map.mp hs
                exact hpnsLt _ (List.of_mem_zip hnr).1
              have hlocJBody : AllLocalLt (s4.nextLocal + ps.length)
                  (bodyJenv.flatMap fun je => je.capVars.map Prod.fst) := by
                dsimp only [bodyJenv]
                cases isRec
                · exact hlocJ.mono (by omega)
                · intro s hs
                  rcases List.mem_append.mp hs with h1 | h2
                  · exact hlocCap.mono (by omega) s h1
                  · exact hlocJ.mono (by omega) s h2
              have hlocOffsBody : AllLocalLt (s4.nextLocal + ps.length) (bodyOffs.map fun p => p.2.1) :=
                AllLocalLt_initOffs hpnsLt
              set je : Fir.JEntry := { id := j, charged := false, env := ρ, params := ps, body := body, isRec := isRec }
              -- Inner strong induction on call depth `m < d` for `jiSound` (handles recursive join points).
              have jiSound : ∀ m < d, ∀ h1, Heap.Extends h h1 →
                  ∀ capWs vs ws r1 h2,
                    Heap.Extends h2 H →
                    EvalCapArgs locals (ji.capVars.map Prod.fst) capWs →
                    TVRs P cert feat h1 ji.paramReps vs ws →
                    ValsOk cert dummyEnc (fsh.join j) vs →
                    EvalFnN world m (qualified ji.fnName) (capWs ++ ws) h1 r1 h2 →
                    ∃ k' v', ClockBound oB m k' ∧
                      Fir.eval P k' (Fir.bindAll ρ ps vs) (je.after J) body = .ok v' ∧
                      TVR P cert feat h2 (repOf P cert feat fsh.ret) v' r1 := by
                intro m
                induction m using Nat.strongRecOn with
                | _ m ihM =>
                  intro hmLt h1 ext1 capWs vs ws r1 h2 ext2H hcapDef htvrs hvsOk evJp
                  obtain ⟨_, evBody⟩ := evalFnN_rewritten_clean_inv hwfJp hbodyClean evJp
                  have hcapLen : capWs.length = (capVars.map Prod.fst).length := hcapDef.length_eq
                  have hzipEq : (capVars.map Prod.fst ++ pns).zip (capWs ++ ws) =
                      (capVars.map Prod.fst).zip capWs ++ pns.zip ws :=
                    List.zip_append (by omega)
                  rw [hzipEq] at evBody
                  have henvCap : TEnvRel P cert feat h1 fsh vm ρ ((capVars.map Prod.fst).zip capWs) :=
                    (henv.extend ext1).of_capZip hcapNodup hcapDef
                  have hpnsDisjBase : ∀ p ∈ pns, p ∉ ((capVars.map Prod.fst).zip capWs).map Prod.fst := by
                    intro p hp hmem
                    rw [List.map_fst_zip (by omega)] at hmem
                    exact hpnsNotInCap p hp hmem
                  have henvBody : TEnvRel P cert feat h1 fsh bodyVm (Fir.bindAll ρ ps vs)
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
                    rw [hbodyVmEq]
                    exact TEnvRel.bindTVm_append hpnsLen hpnsNodup hpnsDisjBase hpnsNotInVm henvCap htvrs
                  have hdisjJExtra : ∀ p ∈ pns.zip ws,
                      p.1 ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                    fun p hp => hpnsNotInJ p.1 (List.of_mem_zip hp).1
                  have hjenvBase : TJEnvRel P cert feat world H oB m h1 fsh jenv J
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) :=
                    (((hjenv.extend ext1).mono_depth (Nat.le_of_lt hmLt)).of_capZip hcapNodup hcapDef).append_right
                      hdisjJExtra
                  have hjenvBody : TJEnvRel P cert feat world H oB m h1 fsh bodyJenv (je.after J)
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) := by
                    dsimp only [bodyJenv]
                    cases hrec : isRec with
                    | false =>
                      simpa [je, Fir.JEntry.after, hrec] using hjenvBase
                    | true =>
                      simp only [je, Fir.JEntry.after, hrec, ↓reduceIte]
                      have hcaRec : CapAgree (ji.capVars.map Prod.fst) locals
                          ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) :=
                        ((CapAgree.refl (capVars.map Prod.fst) locals).of_capZip hcapNodup hcapDef).append_right
                          (fun p hp => hpnsNotInCap p.1 (List.of_mem_zip hp).1)
                      refine .cons rfl (qualifyName_jpFunName fid st.nextJp) hpsOk rfl hretEq hcaRec ?_ hjenvBase
                      intro m' hm' h1' ext1' capWs' vs' ws' r1' h2' ext2H' hcapDef' htvrs' hvsOk' evRec
                      have hres := ihM m' hm' (Nat.lt_trans hm' hmLt) h1' (ext1.trans ext1')
                        capWs' vs' ws' r1' h2' ext2H' hcapDef' htvrs' hvsOk' evRec
                      simpa [je, Fir.JEntry.after, hrec] using hres
                  have hEnvOkBody : EnvOk cert dummyEnc fsh (Fir.bindAll ρ ps vs) :=
                    Fir.Proof.Shape.envOk_bindAll ps (fsh.join j) vs ρ hEnvOk hpsOk hvsOk
                  have hnzBody : NzRel (Fir.bindAll ρ ps vs) bodyNz := hnz.filter_bindAll ps vs
                  have hoffsBody : OffsRel (Fir.bindAll ρ ps vs)
                      ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) bodyOffs :=
                    OffsRel.of_initOffs hpsNodup hpnsLen hpnsNodup hpnsDisjBase htvrs
                  have hlocLoadedBody : AllLocalLt (s4.nextLocal + ps.length) (([] : LoadedMap).map fun p => p.2.1) := by
                    intro s hs; simp at hs
                  obtain ⟨k', v', hkBnd, hevB, htvrB⟩ := ihD m hmLt fid fsh retR bodyVm bodyJenv bodyNz bodyOffs []
                    body _ s6 bodyExpr (Fir.bindAll ρ ps vs) (je.after J)
                    ((capVars.map Prod.fst).zip capWs ++ pns.zip ws) h1 r1 h2
                    ext2H hretEq hretCore hbodyOk hcpNd.1.2 hnoW.1 hcoreCode.1.2 (codeNarrowFree_jp hnf).1 hbodyVmCore hjCoreBody
                    hbody' hdem6 hlocVmBody hlocJBody hlocOffsBody hlocLoadedBody hwfLiftedBody
                    hEnvOkBody henvBody hjenvBody hnzBody hoffsBody .nil evBody
                  exact ⟨k', v', hkBnd, hevB, hretEq ▸ htvrB⟩
              -- Step into continuation `k` with `ji :: jenv` and `je :: J`.
              have hst6Ge : st.nextLocal ≤ s6.nextLocal :=
                Nat.le_trans (Nat.le_trans hlePre.nextLocal (Nat.le_add_right _ _)) hle6.nextLocal
              have hlocVmK : AllLocalLt s6.nextLocal (vm.map fun p => p.2.1) := hlocVm.mono hst6Ge
              have hlocJK : AllLocalLt s6.nextLocal ((ji :: jenv).flatMap fun je => je.capVars.map Prod.fst) := by
                intro s hs
                simp only [List.flatMap_cons, List.mem_append] at hs
                rcases hs with h1 | h2
                · exact hlocCap.mono hst6Ge s h1
                · exact hlocJ.mono hst6Ge s h2
              have hlocOffsK : AllLocalLt s6.nextLocal (offs.map fun p => p.2.1) := hlocOffs.mono hst6Ge
              have hlocLoadedK : AllLocalLt s6.nextLocal (loaded.map fun p => p.2.1) := hlocLoaded.mono hst6Ge
              have hjenvK : TJEnvRel P cert feat world H oB d h fsh (ji :: jenv) (je :: J) locals :=
                .cons rfl (qualifyName_jpFunName fid st.nextJp) hpsOk rfl hretEq
                  (CapAgree.refl _ locals) jiSound hjenv
              have hkSize : k.size < n := by rw [← hcsz]; simp [Code.size]
              obtain ⟨kOut, vOut, hkOutBnd, hevalK, htvrOut⟩ := ihS k.size hkSize k rfl fid fsh retR vm
                (ji :: jenv) nz offs loaded _ st' e ρ (je :: J) locals h r h'
                extH hretEq hretCore hkOk hcpNd.2 hnoW.2 hcoreCode.2 (codeNarrowFree_jp hnf).2 hvmCore hjCoreCons
                hk' hdemLp hlocVmK hlocJK hlocOffsK hlocLoadedK hLifted hEnvOk henv hjenvK hnz hoffs hloaded ev
              exact ⟨kOut, vOut, hkOutBnd, by rw [Fir.eval_jp]; exact hevalK, htvrOut⟩
            exact hCapSpec _ (collectJpCaptures_poly _ _ fun _ _ _ _ _ _ _ => rfl)
              _ (bindTVm_poly _ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl))
              hbody hk
        | jmp j as =>
          cases hCodeOk with
          | jmp hArgsOk =>
            unfold tCodeE at hcode
            cases hf : jenv.find? (·.id == j) with
            | none => simp only [hf] at hcode; exact False.elim (tLift_throw_elim hcode (fun _ _ => rfl))
            | some ji =>
              simp only [hf] at hcode
              by_cases har : (as.length == ji.paramReps.length) = true
              · simp only [har, ↓reduceIte] at hcode
                obtain ⟨argEs, s1, hmap, hcode⟩ := tBind_step_inv hcode
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
                obtain ⟨rfl, rfl⟩ := hcode
                obtain ⟨je, Jrest, localsDef, hlookJ, hqual, hParamsOk, hRepsEq, hCapAgree, hJSound⟩ :=
                  hjenv.find_lookup hf
                have hJoinEq : fsh.join j = je.params.map fsh.var := paramsOk_eq_map hParamsOk
                have hRepsMap : ji.paramReps = (fsh.join j).map fun σ => repOf P cert feat σ := by
                  rw [hRepsEq, hJoinEq, List.map_map]; rfl
                have hσsCore : ∀ σ ∈ fsh.join j, isNatCoreRep (repOf P cert feat σ) = true := by
                  intro σ hσ
                  have hjiMem : ji ∈ jenv := List.mem_of_find?_eq_some hf
                  apply hjCore ji hjiMem
                  rw [hRepsMap]
                  exact List.mem_map.mpr ⟨σ, hσ, rfl⟩
                simp only [callE, qualifyExprF, qualifyExpr, hqual, Option.map_some,
                  Aiur.Generic.Expr.map, List.map_append, List.map_map] at ev
                obtain ⟨d', allWs, hm, hd', hargsEv, hcal⟩ := evalExprN_call_inv ev
                obtain ⟨capWs, argWs, hm1, rfl, hcapEv, hargEv⟩ := evalArgsN_append_inv hargsEv
                have hcapEv' : EvalArgsN world d [] locals
                    ((ji.capVars.map Prod.fst).map fun nm => qualifyExprF F (vE nm)) h capWs hm1 := by
                  simpa [qualifyExprF, List.map_map, Function.comp_def] using hcapEv
                obtain ⟨hcapLoc, hm1Eq⟩ := eval_capNames_any hcapEv'
                rw [hm1Eq] at hargEv
                have hcapDef := evalCapArgs_of_capAgree hCapAgree hcapLoc
                have hmap' : ((as.zip ((fsh.join j).map fun σ => repOf P cert feat σ)).mapM
                    (m := TLowerM) fun (a, pr) => tArgE cx vm a pr) st = .ok (argEs, s1) := by
                  rwa [← hRepsMap]
                have hargEv' : EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h argWs hm := hargEv
                obtain ⟨vs, hvs, hvsOk, htvrs, ext1⟩ :=
                  eval_tArgEs fc lw hwf hkeys hnd hdatas hvmCore hEnvOk
                    hArgsOk hσsCore hmap' hdemLp henv hargEv'
                have htvrs' : TVRs P cert feat hm ji.paramReps vs argWs := by rwa [hRepsMap]
                have hvslen : vs.length = je.params.length := by
                  have h1 := htvrs.length_eq
                  rw [hJoinEq] at h1
                  simp only [List.length_map] at h1
                  omega
                obtain ⟨k1, v1, hk1Bnd, heval1, htvr1⟩ :=
                  hJSound d' hd' hm ext1 capWs vs argWs r h' extH hcapDef htvrs' hvsOk hcal
                refine ⟨k1 + 1, v1, hk1Bnd.succ_of_lt hd', ?_, hretEq ▸ htvr1⟩
                rw [Fir.eval_jmp, hlookJ, hvs]
                simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.jumpTo, hvslen, ↓reduceIte]
                cases je.charged
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact FirFacts.eval_mono P heval1 (Nat.le_succ k1)
                · simp [Sem.later, heval1]
              · have harf : (as.length == ji.paramReps.length) = false := Bool.eq_false_iff.mpr har
                simp only [harf, Bool.false_eq_true, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := tBind_step_inv hcode
                exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
        | case x alts dOpt =>
          cases hCodeOk with
          | case hAltsOk hOptOk =>
            simp only [codeParamsNodup, codeNoWordPrims, codeNatCoreReps, Bool.and_eq_true] at hcpNd hnoW hcoreCode
            unfold tCodeE at hcode
            cases hlook : vm.lookup x with
            | none => simp only [hlook] at hcode; exact False.elim (tLift_throw_elim hcode (fun _ _ => rfl))
            | some nr =>
              rcases nr with ⟨nx, rx⟩
              simp only [hlook] at hcode
              have hrxCore : isNatCoreRep rx = true := hvmCore (x, (nx, rx)) (mem_of_lookup_eq_some hlook)
              have hCaseCore :
                  ∀ (scrutNm : String) (ld0 : LoadedMap) (s0 s1 s2 : TState)
                    (altEs : List (CtorKey × Lower.Expr)) (dE : Option Lower.Expr) (ce : Lower.Expr)
                    (loc0 : Environment F Nat) (wx : SourceValue F) (vx : Fir.Val),
                    tAltsE cx fid fsh retR vm jenv nz offs ld0 x rx alts s0 = .ok (altEs, s1) →
                    tOptE cx fid fsh retR vm jenv nz offs ld0 dOpt s1 = .ok (dE, s2) →
                    tCaseE cx scrutNm rx retR altEs dE s2 = .ok (ce, st') →
                    ρ.get? x = some vx →
                    loc0.find? (·.1 == scrutNm) = some (scrutNm, wx) →
                    TVRScrut P cert feat h rx vx wx →
                    AllLocalLt s0.nextLocal (vm.map fun p => p.2.1) →
                    AllLocalLt s0.nextLocal (jenv.flatMap fun je => je.capVars.map Prod.fst) →
                    AllLocalLt s0.nextLocal (offs.map fun p => p.2.1) →
                    AllLocalLt s0.nextLocal (ld0.map fun p => p.2.1) →
                    TEnvRel P cert feat h fsh vm ρ loc0 →
                    TJEnvRel P cert feat world H oB d h fsh jenv J loc0 →
                    OffsRel ρ loc0 offs →
                    LoadedRel P cert feat h ρ vm loc0 ld0 →
                    EvalExprN world d [] loc0 (qualifyExprF F ce) h r h' →
                    ∃ k' v', ClockBound oB d k' ∧ Fir.eval P k' ρ J (.case x alts dOpt) = .ok v' ∧
                      TVR P cert feat h' retR v' r := by
                intro scrutNm ld0 s0 s1 s2 altEs dE ce loc0 wx vx
                  halts hdOpt hcase hρx hlocx htvrX
                  hlocVm0 hlocJ0 hlocOffs0 hlocLoaded0 henv0 hjenv0 hoffs0 hloaded0 evCase
                have hleAlts := (tAltsE_spec halts).1
                have hleOpt := (tOptE_spec hdOpt).1
                have hleCase := (tCaseE_spec hcase).1
                obtain ⟨ck, fs, be, loc', hasCtor, hbranch, evBe, hlocRel⟩ :=
                  eval_tCaseE fc hkeys hnd hrxCore hcase hlocx htvrX evCase
                have hdemS2 : DemandLe s2.demand lp.demand := hleCase.demand.trans hdemLp
                have hdemS1 : DemandLe s1.demand lp.demand := hleOpt.demand.trans hdemS2
                have hlifS2 : ∀ g ∈ s2.lifted,
                    isCleanNoU32 g.body = true ∧
                    WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                      (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                  fun g hg => hLifted g (hleCase.lifted ▸ hg)
                have hlifS1 : ∀ g ∈ s1.lifted,
                    isCleanNoU32 g.body = true ∧
                    WorldHasFn world (qualified g.name) (g.params.map Prod.fst)
                      (qualifyExprF F (Peephole.rewriteExpr g.body)) :=
                  fun g hg => hlifS2 g (hleOpt.lifted g hg)
                have hLocPres :
                    TEnvRel P cert feat h fsh vm ρ loc' ∧
                    TJEnvRel P cert feat world H oB d h fsh jenv J loc' ∧
                    OffsRel ρ loc' offs ∧
                    LoadedRel P cert feat h ρ vm loc' ld0 := by
                  rcases hlocRel with rfl | ⟨_, kq, nq, hkqGe, rfl⟩
                  · exact ⟨henv0, hjenv0, hoffs0, hloaded0⟩
                  · have hs0LeKq : s0.nextLocal ≤ kq :=
                      Nat.le_trans (hleAlts.trans hleOpt).nextLocal hkqGe
                    exact ⟨henv0.cons_unused (hlocVm0.not_mem hs0LeKq),
                           hjenv0.cons_unused (hlocJ0.not_mem hs0LeKq),
                           hoffs0.cons_unused (hlocOffs0.not_mem hs0LeKq),
                           hloaded0.cons_unused (hlocLoaded0.not_mem hs0LeKq)⟩
                obtain ⟨henv', hjenv', hoffs', hloaded'⟩ := hLocPres
                obtain ⟨hSome, hNone⟩ := tAltsE_find_sound (k := ck) halts
                rcases hbranch with hfindSome | ⟨hfindNone, hdEq⟩
                · obtain ⟨b, stA, stB, hbSz, hbCode, hleA, hlifB, hdemB, hbOk, hbNf, hbNd, hbNoW, hbCore, hevAlts⟩ :=
                    hSome (ck, be) hfindSome
                  have hnzB : NzRel ρ (if rx.isFieldNat && P.known.natSucc == some ck then
                      if nz.contains x then nz else x :: nz else nz) := by
                    by_cases hcond : (rx.isFieldNat && P.known.natSucc == some ck) = true
                    · simp only [hcond, ↓reduceIte]
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      obtain ⟨hfnat, hks⟩ := hcond
                      have hpos : ∃ n, vx = .lit (.nat n) ∧ 0 < n := by
                        cases rx with
                        | nat _ | w8 | w16 =>
                          cases htvrX
                          rename_i n0 _
                          cases n0 with
                          | zero =>
                            simp only [Fir.Val.asCtor] at hasCtor
                            cases hkz : P.known.natZero with
                            | none => simp [hkz] at hasCtor
                            | some kz =>
                              simp only [hkz] at hasCtor
                              cases hasCtor
                              have hnp := coreProgram_natPinsDistinct hcore
                              simp [natPinsDistinct, hkz, hks] at hnp
                          | succ m0 => exact ⟨m0 + 1, rfl, Nat.succ_pos m0⟩
                        | irr | w32 | w64 | «enum» _ | data _ | obj =>
                          simp [Rep.isFieldNat] at hfnat
                      obtain ⟨n0, rfl, hn0Pos⟩ := hpos
                      split
                      · exact hnz
                      · exact hnz.cons hρx hn0Pos
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                      exact hnz
                  have hbLt : b.size < n := by rw [← hcsz]; simp only [Code.size]; omega
                  obtain ⟨k1, v1, hk1Bnd, hevalB, htvr1⟩ := ihS b.size hbLt b rfl fid fsh retR vm jenv _ offs ld0
                    stA stB be ρ J loc' h r h'
                    extH hretEq hretCore (hbOk hAltsOk) (hbNd hcpNd.1) (hbNoW hnoW.1) (hbCore hcoreCode.1)
                    (hbNf (codeNarrowFree_case hnf).1)
                    hvmCore hjCore hbCode (hdemB.trans hdemS1) (hlocVm0.mono hleA) (hlocJ0.mono hleA)
                    (hlocOffs0.mono hleA) (hlocLoaded0.mono hleA) (fun g hg => hlifS1 g (hlifB g hg))
                    hEnvOk henv' hjenv' hnzB hoffs' hloaded' evBe
                  refine ⟨k1, v1, hk1Bnd, ?_, htvr1⟩
                  rw [Fir.eval_case, hρx]
                  simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasCtor]
                  rw [hevAlts k1 ρ J dOpt]
                  exact hevalB
                · cases dOpt with
                  | none =>
                    obtain ⟨hdNone, _⟩ := tOptE_none_inv hdOpt
                    rw [hdNone] at hdEq; cases hdEq
                  | some dc =>
                    obtain ⟨de, hcodeD, hdSome⟩ := tOptE_some_inv hdOpt
                    rw [hdSome, Option.some.injEq] at hdEq
                    subst hdEq
                    cases hOptOk with
                    | present hdcOk =>
                      have hdcLt : dc.size < n := by rw [← hcsz]; simp only [Code.size, Code.optSize]; omega
                      obtain ⟨k1, v1, hk1Bnd, hevalD, htvr1⟩ := ihS dc.size hdcLt dc rfl fid fsh retR vm jenv
                        nz offs ld0 s1 s2 de ρ J loc' h r h'
                        extH hretEq hretCore hdcOk hcpNd.2 hnoW.2 hcoreCode.2 (codeNarrowFree_case hnf).2 hvmCore hjCore hcodeD hdemS2
                        (hlocVm0.mono hleAlts.nextLocal) (hlocJ0.mono hleAlts.nextLocal)
                        (hlocOffs0.mono hleAlts.nextLocal) (hlocLoaded0.mono hleAlts.nextLocal) hlifS2
                        hEnvOk henv' hjenv' hnz hoffs' hloaded' evBe
                      refine ⟨k1, v1, hk1Bnd, ?_, htvr1⟩
                      rw [Fir.eval_case, hρx]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok, hasCtor]
                      rw [hNone hfindNone k1 ρ J (some dc)]
                      exact hevalD
              cases rx with
              | data did =>
                by_cases hptr : dataIsPtr P cert feat did = true
                · dsimp only [cx] at hcode
                  simp only [hptr, ↓reduceIte] at hcode
                  cases hll : lookupLoaded loaded x did with
                  | some vx =>
                    simp only [hll] at hcode
                    obtain ⟨altEs, s1, halts, hcode⟩ := tBind_step_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcase⟩ := tBind_step_inv hcode
                    obtain ⟨_, vxFir, nd0, _, _, hρx, hlocVx, hnd0⟩ :=
                      hloaded x vx did (lookupLoaded_eq_some hll)
                    exact hCaseCore vx loaded st s1 s2 altEs dE e locals nd0 vxFir
                      halts hdOpt hcase hρx hlocVx hnd0
                      hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
                  | none =>
                    simp only [hll] at hcode
                    obtain ⟨_, hcode⟩ := tFreshLocal_step_inv hcode (fun _ => rfl)
                    obtain ⟨altEs, s1, halts, hcode⟩ := tBind_step_inv hcode
                    obtain ⟨dE, s2, hdOpt, hcode⟩ := tBind_step_inv hcode
                    obtain ⟨ce, s3, hcase, hcode⟩ := tBind_step_inv hcode
                    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
                    obtain ⟨rfl, rfl⟩ := hcode
                    simp only [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
                      Aiur.Generic.Pattern.map] at ev
                    obtain ⟨wNode, hm0, evLoad, evCase⟩ := evalExprN_let_bind_inv ev
                    obtain ⟨rfl, vxFir, hρx, hnd0⟩ := evalExprN_load_ptr_data hlook hptr henv
                      (by simpa only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad)
                    have hfreshVm0 : localName st.nextLocal ∉ vm.map (fun p => p.2.1) :=
                      hlocVm.not_mem (Nat.le_refl _)
                    have hfreshJ0 : localName st.nextLocal ∉ jenv.flatMap (fun je => je.capVars.map Prod.fst) :=
                      hlocJ.not_mem (Nat.le_refl _)
                    have hfreshOffs0 : localName st.nextLocal ∉ offs.map (fun p => p.2.1) :=
                      hlocOffs.not_mem (Nat.le_refl _)
                    have hfreshLoaded0 : localName st.nextLocal ∉ loaded.map (fun p => p.2.1) :=
                      hlocLoaded.not_mem (Nat.le_refl _)
                    exact hCaseCore (localName st.nextLocal)
                      ((x, (localName st.nextLocal, did)) :: loaded.filter (·.1 != x))
                      { st with nextLocal := st.nextLocal + 1 } s1 s2 altEs dE ce
                      ((localName st.nextLocal, wNode) :: locals) wNode vxFir
                      halts hdOpt hcase hρx (by simp) hnd0
                      (hlocVm.mono (Nat.le_succ _)) (hlocJ.mono (Nat.le_succ _))
                      (hlocOffs.mono (Nat.le_succ _))
                      (AllLocalLt_loaded_insert hlocLoaded (Nat.lt_succ_self _) (Nat.le_succ _))
                      (henv.cons_unused hfreshVm0) (hjenv.cons_unused hfreshJ0)
                      (hoffs.cons_unused hfreshOffs0)
                      (hloaded.insert hlook hptr hρx hnd0 hfreshLoaded0) evCase
                · have hptrf : dataIsPtr P cert feat did = false := Bool.eq_false_iff.mpr hptr
                  dsimp only [cx] at hcode
                  simp only [hptrf, Bool.false_eq_true, ↓reduceIte] at hcode
                  obtain ⟨altEs, s1, halts, hcode⟩ := tBind_step_inv hcode
                  obtain ⟨dE, s2, hdOpt, hcase⟩ := tBind_step_inv hcode
                  obtain ⟨wx, hlocx⟩ := eval_tCaseE_scrut_loc hrxCore hcase ev
                  obtain ⟨vxFir, hρx, htvrX⟩ := henv.rel x nx (.data did) wx hlook hlocx
                  exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                    halts hdOpt hcase hρx hlocx (TVR_data_noPtr_inv hptrf htvrX)
                    hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
              | irr | nat _ | w8 | w16 | w32 | w64 | «enum» _ | obj =>
                obtain ⟨altEs, s1, halts, hcode⟩ := tBind_step_inv hcode
                obtain ⟨dE, s2, hdOpt, hcase⟩ := tBind_step_inv hcode
                obtain ⟨wx, hlocx⟩ := eval_tCaseE_scrut_loc hrxCore hcase ev
                obtain ⟨vxFir, hρx, htvrX⟩ := henv.rel x nx _ wx hlook hlocx
                exact hCaseCore nx loaded st s1 s2 altEs dE e locals wx vxFir
                  halts hdOpt hcase hρx hlocx htvrX
                  hlocVm hlocJ hlocOffs hlocLoaded henv hjenv hoffs hloaded ev
        | ret a =>
          cases hCodeOk with
          | ret hArgOk =>
            unfold tCodeE at hcode
            obtain ⟨v1, haEv, htvr1, _⟩ :=
              eval_tArgE fc lw hwf hkeys hnd hdatas hcode hvmCore hretCore hdemLp henv ev
                (fun v hv => hretEq ▸ CoerceTargetOk.of_valOk (Fir.Proof.Shape.argSound hEnvOk hArgOk hv))
            exact ⟨0, v1, ClockBound.zero, by simp [Fir.eval_ret, haEv, Sem.Result.ofOption], htvr1⟩
        | tcall g as =>
          cases hCodeOk with
          | tcall hArgsOk hRetLe =>
            unfold tCodeE at hcode
            dsimp only [cx] at hcode
            cases hfun : P.fun? g with
            | none => simp only [hfun] at hcode; exact False.elim (tLift_throw_elim hcode (fun _ _ => rfl))
            | some gd =>
              simp only [hfun] at hcode
              by_cases hsz : g < P.size
              · simp only [hsz, ↓reduceIte] at hcode
                by_cases har : (as.length == gd.params.length) = true
                · simp only [har, ↓reduceIte] at hcode
                  obtain ⟨argEs, s1, hmap, hco⟩ := tBind_step_inv hcode
                  obtain ⟨hgParamsOk, _⟩ := hchk.funs g gd hfun
                  have hgParamsEq : (cert.fn g).params = (gd.params.map Prod.fst).map (cert.fn g).var :=
                    paramsOk_eq_map hgParamsOk
                  obtain ⟨_, _, _, hgRetCore, hgParamCore, _⟩ := coreProgram_funInfo hcore hfun hsz
                  have hσsCore : ∀ σ ∈ (cert.fn g).params, isNatCoreRep (repOf P cert feat σ) = true := by
                    intro σ hσ
                    rw [hgParamsEq] at hσ
                    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hσ
                    exact hgParamCore p hp
                  have hmap' : ((as.zip ((cert.fn g).params.map fun σ => repOf P cert feat σ)).mapM
                      (m := TLowerM) fun (a, pr) => tArgE cx vm a pr) st = .ok (argEs, s1) := by
                    have hrepsEq : ((cert.fn g).params.map fun σ => repOf P cert feat σ) =
                        (gd.params.map Prod.fst).map (fun p => cx.rep ((cx.funShapes g).var p)) := by
                      rw [hgParamsEq, List.map_map]; rfl
                    rwa [hrepsEq]
                  have hdemS1 : DemandLe s1.demand lp.demand := (coerceE_spec hco).1.demand.trans hdemLp
                  obtain ⟨v1, ⟨vs, hvs, k1, hk1Bnd, hcall1, hv1Ok⟩, htvr1, _⟩ :=
                    eval_coerceE_ext fc lw hwf hkeys hnd hdatas hco hgRetCore hretCore hdemLp ev
                      (Q := fun v => ∃ vs, evalArgs ρ as = some vs ∧
                        ∃ k1, ClockBound oB d k1 ∧ Fir.evalCall P k1 g vs = .ok v ∧
                          ValOk cert dummyEnc fsh.ret v)
                      (fun w0 hm0 evCall extHm0H' => by
                        simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName,
                          Option.map_some, Aiur.Generic.Expr.map, List.map_map] at evCall
                        obtain ⟨d', ws, hm1, hd', hargsEv, hcal⟩ := evalExprN_call_inv evCall
                        have hargsEv' : EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h ws hm1 :=
                          hargsEv
                        obtain ⟨vs, hvs, hvsOk, htvrs, ext1⟩ :=
                          eval_tArgEs fc lw hwf hkeys hnd hdatas hvmCore hEnvOk
                            hArgsOk hσsCore hmap' hdemS1 henv hargsEv'
                        have htvrs' : TVRs P cert feat hm1
                            ((gd.params.map Prod.fst).map fun p => repOf P cert feat ((cert.fn g).var p))
                            vs ws := by
                          simpa [feat, hgParamsEq, List.map_map, Function.comp_def] using htvrs
                        obtain ⟨k1, v1, hk1Bnd, hcall1, htvr1⟩ :=
                          hFunSound d' hd' g gd hfun hsz vs ws hm1 w0 hm0 (extHm0H'.trans extH) htvrs' hvsOk hcal
                        have hv1Ok := Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hRetLe
                          (evalCall_valOk hchk hsz hvsOk hcall1)
                        exact ⟨v1, ⟨vs, hvs, k1, hk1Bnd.mono_bound hd', hcall1, hv1Ok⟩, htvr1,
                          ext1.trans hcal.heap_extends⟩)
                      (fun _ ⟨_, _, _, _, _, hvOk⟩ => hretEq ▸ CoerceTargetOk.of_valOk hvOk)
                  refine ⟨k1, v1, hk1Bnd, ?_, htvr1⟩
                  rw [Fir.eval_tcall, hvs]
                  simpa [Sem.Result.ofOption, Fir.run_eq] using hcall1
                · have harf : (as.length == gd.params.length) = false := Bool.eq_false_iff.mpr har
                  simp only [harf, Bool.false_eq_true, ↓reduceIte] at hcode
                  obtain ⟨_, _, h1, _⟩ := tBind_step_inv hcode
                  exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
              · simp only [hsz, ↓reduceIte] at hcode
                obtain ⟨_, _, h1, _⟩ := tBind_step_inv hcode
                exact False.elim (tLift_throw_elim h1 (fun _ _ => rfl))
        | trap =>
          unfold tCodeE at hcode
          have htrp := (tTrapE_ok_inv hcode (fun _ _ _ => rfl)
            (fun fuel _ r => by cases r <;> first | rfl | (cases fuel <;> rfl))
            (fun _ _ => rfl) (fun _ _ => rfl)).1
          exact False.elim (evalExprN_of_isTrapExpr htrp ev)
    intro fid fsh retR vm jenv nz offs loaded c st st' e ρ J locals h r h'
    exact bySize c.size c rfl fid fsh retR vm jenv nz offs loaded st st' e ρ J locals h r h'

end MainTypedProof

/-! ## Section 8: Headline Typed Backward Simulation & End-to-End Circuit Soundness -/

section TypedHeadline

variable {F : Type} [Field F] [DecidableEq F]

/-- **Clock-Bounded Typed Backward Simulation Theorem (Internal Fir Functions, General):**
Given a `PtrEqClockBudget` of `B` on the final heap `h'` (which holds vacuously with `B = 0`
when `wraps = []`), every `EvalFnN` derivation at call depth `d` yields a terminating
`Fir.run P k f vs = .ok v` with `k ≤ d + 1 + B` and `TVR`-related result. -/
theorem typed_backward_sound_bounded {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {d B : Nat}
    (hbud : PtrEqClockBudget P cert sched h' (some B))
    (htvrs : TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v, k ≤ d + 1 + B ∧ Fir.run P k f vs = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v r := by
  obtain ⟨k, v, hkBnd, hcall, htvr⟩ :=
    tFunSoundN_of_tCodeSound fc lw hcore hbud
      (fun d' _ => eval_tCodeE_sound_N fc lw hcore hbud d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' (Heap.Extends.refl h') htvrs hvsOk evN
  exact ⟨k, v, hkBnd, by rw [Fir.run_eq]; exact hcall, htvr⟩

/-- **Unconditional Clock-Bounded Typed Backward Simulation (`ptrEq`-Free Core):**
When `(discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = []`, every `EvalFnN`
derivation at call depth `d` yields a terminating `Fir.run P k f vs = .ok v` with
`k ≤ d + 1`. -/
theorem typed_backward_sound_bounded_noPtrEq {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true)
    (hwraps : (discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = [])
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {d : Nat}
    (htvrs : TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h') :
    ∃ k v, k ≤ d + 1 ∧ Fir.run P k f vs = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v r := by
  obtain ⟨k, v, hk, hrun, htvr⟩ :=
    typed_backward_sound_bounded fc lw hcore hfun hsz
      (ptrEqClockBudget_of_wraps_nil h' hwraps) htvrs hvsOk evN
  exact ⟨k, v, by omega, hrun, htvr⟩

/-- **Full Typed Backward Simulation Theorem (Internal Fir Functions):**
Every `EvalFn` derivation of a typed/unboxed lowered Fir function `Prog::f<f>` (including
peephole rewriting) on `TVRs`-related, shape-valid arguments yields a terminating
`Fir.run P k f vs = .ok v` whose result `v` is `TVR`-related to `r` at `repOf (cert.fn f).ret`.
Depends only on `coreProgram P cert = true` (independent of flat-`Nat` `exportParamsOk`). -/
theorem typed_backward_sound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hcore : coreProgram P cert = true)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (htvrs : TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h r h') :
    ∃ k v, Fir.run P k f vs = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v r := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  have hbud : PtrEqClockBudget P cert sched h' none := trivial
  obtain ⟨k, v, _, hcall, htvr⟩ :=
    tFunSoundN_of_tCodeSound fc lw hcore hbud
      (fun d' _ => eval_tCodeE_sound_N fc lw hcore hbud d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h r h' (Heap.Extends.refl h') htvrs hvsOk evN
  exact ⟨k, v, by rw [Fir.run_eq]; exact hcall, htvr⟩

omit [Field F] [DecidableEq F] in
private theorem isCleanNoU32_entryArgs {cx : TCx}
    (hdatas : datasNatCoreReps cx.P cx.cert cx.feat = true) :
    ∀ {ls : List (Nat × Rep)} {s0 s1 : TState} {es : List Lower.Expr},
      (∀ p ∈ ls, isNatCoreRep p.2 = true) →
      (ls.mapM (m := TLowerM) fun (j, pr) =>
        coerceE cx (.nat natLimit) pr
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) s0 =
        .ok (es, s1) →
      TStateLe s0 s1 ∧ isCleanNoU32List es = true
  | [], s0, s1, es, _, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨TStateLe.refl _, rfl⟩
  | (j, pr) :: tl, s0, s1, es, hcore, h => by
    rw [List.mapM_cons] at h
    obtain ⟨e1, sm, hco, h⟩ := tBind_step_inv h
    obtain ⟨es2, s2, htl, h⟩ := tBind_step_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hle1, hcl1⟩ := coerceE_spec hco
    obtain ⟨hle2, hcl2⟩ := isCleanNoU32_entryArgs hdatas
      (fun p hp => hcore p (List.mem_cons_of_mem _ hp)) htl
    have hchkClean : isCleanNoU32
        (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j))) = true := by
      simp [seqE, callE, vE, isCleanNoU32, isCleanNoU32List, isSimplePat, isPeepholeU32Name]
    exact ⟨hle1.trans hle2, by
      simp [isCleanNoU32List, hcl1 rfl (hcore _ List.mem_cons_self) hdatas hchkClean, hcl2]⟩

private theorem eval_tEntry_args_aux {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hwf : cert.WF) (hkeys : (P.ctors.map (·.key)).Nodup) (hnd : (objCtorNames P).Nodup)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {d : Nat} {locals : Environment F Nat} :
    ∀ {items : List (Nat × Shape)} {st1 st2 : TState} {argEs : List Lower.Expr}
      {h h' : Heap F} {ws : List (SourceValue F)},
      (items ≠ [] → lp.demand.needCheckU56 = true) →
      (∀ p ∈ items, (Shape.natLt natLimit).le p.2 = true ∧
        isNatCoreRep (repOf P cert (scanFeatures P) p.2) = true) →
      ((items.map fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)).mapM (m := TLowerM)
        fun (j, pr) =>
          coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
            (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 =
        .ok (argEs, st2) →
      DemandLe st2.demand lp.demand →
      EvalArgsN world d [] locals (argEs.map (qualifyExprF F)) h ws h' →
      ∃ ns : List Nat,
        (∀ n ∈ ns, n < natLimit) ∧
        List.Forall₂ (fun (p : Nat × Shape) (n : Nat) => locals.find? (·.1 == entryParamName p.1) =
          some (entryParamName p.1, .field (n : F))) items ns ∧
        ValsOk cert dummyEnc (items.map Prod.snd) (ns.map fun n => .lit (.nat n)) ∧
        TVRs P cert (scanFeatures P) h'
          (items.map fun p => repOf P cert (scanFeatures P) p.2)
          (ns.map fun n => .lit (.nat n)) ws ∧
        Heap.Extends h h'
  | [], st1, st2, argEs, h, h', ws, _, _, hmap, _, ev => by
    simp only [List.map_nil, List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    cases ev
    exact ⟨[], by simp, .nil, .nil, .nil, Heap.Extends.refl _⟩
  | (j, σ) :: rest, st1, st2, argEs, h, h', ws, hchk56, hall, hmap, hdem, ev => by
    simp only [List.map_cons] at hmap
    rw [List.mapM_cons] at hmap
    obtain ⟨e1, sm, hco, hmap⟩ := tBind_step_inv hmap
    obtain ⟨esRest, s2, hrest, hmap⟩ := tBind_step_inv hmap
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    simp only [List.map_cons] at ev
    cases ev with
    | cons ev1 evRest =>
      rename_i w1 hm wsRest
      have ⟨hleσ, hcoreσ⟩ := hall (j, σ) List.mem_cons_self
      have h56 : lp.demand.needCheckU56 = true := hchk56 (by simp)
      have hneNone : lp.tier ≠ .none :=
        tier_ne_none_of_usesRangeCheck lw.lowered (by simp [h56])
      have hleRest := (isCleanNoU32_entryArgs hdatas (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact (hall q (List.mem_cons_of_mem _ hq)).2) hrest).1
      have hdemSm : DemandLe sm.demand lp.demand := hleRest.demand.trans hdem
      obtain ⟨v1, ⟨n1, hn1, rfl, hloc1⟩, htvr1, ext1⟩ :=
        eval_coerceE fc lw hwf hkeys hnd hdatas hco rfl hcoreσ hdemSm ev1
          (Q := fun v => ∃ n, n < natLimit ∧ v = .lit (.nat n) ∧
            locals.find? (·.1 == entryParamName j) = some (entryParamName j, .field (n : F)))
          (fun w0 hm0 evSeq => by
            simp only [seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyName_check_u56, Option.map_some, Aiur.Generic.Expr.map,
              Aiur.Generic.Pattern.map, List.map] at evSeq
            obtain ⟨_, _, evCall, evVar2⟩ := evalExprN_let_wildcard_inv evSeq
            obtain ⟨_, vx1, _, _, evVar1, hcal⟩ := evalExprN_call1_inv evCall
            obtain ⟨hl1, rfl⟩ := evalExprN_var_inv evVar1
            obtain ⟨_, rfl, n0, hn0, rfl⟩ :=
              eval_check_u56 (lw.byteCheck hneNone) (lw.hasCheckU56 (Or.inl h56)) hcal.toEvalFn
            obtain ⟨hl2, rfl⟩ := evalExprN_var_inv evVar2
            rw [hl1, Option.some.injEq, Prod.mk.injEq] at hl2
            obtain ⟨_, rfl⟩ := hl2
            exact ⟨.lit (.nat n0), ⟨n0, hn0, rfl, hl1⟩,
              .nat (Nat.lt_min.mpr ⟨hn0, hn0⟩), Heap.Extends.refl _⟩)
          (fun _ ⟨n0, hn0, hvEq, _⟩ => by
            subst hvEq
            exact CoerceTargetOk.of_valOk
              (Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hleσ (.natLt hn0)))
      obtain ⟨nsRest, hnsRest, hlocsRest, hvalsRest, htvrsRest, ext2⟩ :=
        eval_tEntry_args_aux fc lw hwf hkeys hnd hdatas
          (fun _ => h56)
          (fun p hp => hall p (List.mem_cons_of_mem _ hp))
          hrest hdem evRest
      refine ⟨n1 :: nsRest, ?_, .cons hloc1 hlocsRest,
        .cons (Fir.Proof.Shape.leSound dummyEnc cert _ _ _ hleσ (.natLt hn1)) hvalsRest,
        .cons (htvr1.extend ext2) htvrsRest, ext1.trans ext2⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact hn1
      · exact hnsRest x htl

omit [Field F] [DecidableEq F] in
private theorem find?_zip_entryParams {args : List (SourceValue F)} :
    ∀ {k n : Nat} (hk : k < n) (hlen : args.length = n),
      (((List.range n).map entryParamName).zip args).find? (·.1 == entryParamName k) =
        some (entryParamName k, args[k]'(by omega)) := by
  intro k n hk hlen
  have hnd : ((List.range n).map entryParamName).Nodup :=
    List.Nodup.map (fun _ _ heq => entryParamName_inj heq) List.nodup_range
  have hlen1 : ((List.range n).map entryParamName).length = n := by simp
  have hget : (((List.range n).map entryParamName).zip args)[k]? =
      some (entryParamName k, args[k]'(by omega)) := by
    have hkZip : k < (((List.range n).map entryParamName).zip args).length := by
      simp [hlen1, hlen, hk]
    rw [List.getElem?_eq_getElem hkZip]
    simp [List.getElem_zip]
  have hmem := List.mem_of_getElem? hget
  -- Since keys in `zip` are `Nodup`, `find?` returns the unique pair with key `entryParamName k`.
  have aux : ∀ {xs : List String} {ys : List (SourceValue F)} {a : String} {v : SourceValue F},
      xs.Nodup → (a, v) ∈ xs.zip ys → (xs.zip ys).find? (·.1 == a) = some (a, v) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hm; cases hm
    | cons x xt ih =>
      intro ys a v hnd' hm
      cases ys with
      | nil => cases hm
      | cons y yt =>
        rw [List.nodup_cons] at hnd'
        simp only [List.zip_cons_cons, List.mem_cons, List.find?_cons] at hm ⊢
        rcases hm with hEq | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          simp
        · have haMem : a ∈ xt := (List.of_mem_zip htl).1
          have hne : x ≠ a := fun h => hnd'.1 (h ▸ haMem)
          have hneB : (x == a) = false := beq_false_of_ne hne
          rw [hneB]
          exact ih hnd'.2 htl
  exact aux hnd hmem

omit [DecidableEq F] in
private theorem args_eq_map_field_of_forall2 {args : List (SourceValue F)} {σs : List Shape}
    {ns : List Nat} (hlenA : args.length = σs.length)
    (hfa : List.Forall₂ (fun (p : Nat × Shape) (n : Nat) =>
      (((List.range σs.length).map entryParamName).zip args).find? (·.1 == entryParamName p.1) =
        some (entryParamName p.1, .field (n : F)))
      ((List.range σs.length).zip σs) ns) :
    args = ns.map (fun n => .field (n : F)) := by
  have hlenNs : ns.length = σs.length := by
    have h1 := hfa.length_eq
    simp only [List.length_zip, List.length_range, Nat.min_self] at h1
    exact h1.symm
  apply List.ext_getElem (by simp [hlenA, hlenNs])
  intro k hk1 hk2
  have hkLt : k < σs.length := by omega
  have hgetRel : ∀ {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β},
      List.Forall₂ R l1 l2 → ∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i] := by
    intro _ _ _ l1 l2 h; induction h with
    | nil => intro _ h1 _; simp at h1
    | cons hd _ ih => intro i h1 h2; cases i with | zero => exact hd | succ i' => exact ih i' _ _
  have hrel := hgetRel hfa k (by simp [hkLt]) (by omega)
  have hzipGet : ((List.range σs.length).zip σs)[k]'(by simp [hkLt]) = (k, σs[k]'hkLt) := by
    simp
  rw [hzipGet] at hrel
  rw [find?_zip_entryParams hkLt hlenA, Option.some.injEq, Prod.mk.injEq] at hrel
  simpa using hrel.2

/-- **Typed Entrypoint Backward Simulation Theorem (`Prog::main<i>`):**
Every `EvalFn` derivation of an exported typed entry wrapper `Prog::main<i>` on raw `Field`
arguments proves that all arguments are `< 2^56` field casts and yields a terminating
`Fir.run P k f (ns.map (.lit ∘ .nat)) = .ok v` whose result `v` satisfies `TVR` at
the unboxed export return representation `repOf (cert.fn f).ret` (with `lp.exportReps[i]? = some retR`). -/
theorem typed_entry_backward_sound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hnc : natCoreProgram P cert = true)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P cert (scanFeatures P) (cert.fn f).ret) ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v r := by
  have hchk := natCoreProgram_checked hnc
  have hwf := hchk.wf
  have hkeys := lw.ctors_keys_nodup
  have hnd := lw.ctors_names_nodup
  have hdatas := natCoreProgram_datasNatCoreReps hnc
  obtain ⟨fd, st1, st2, argEs, hfun, hsz, hrepGet, hchk56, hmap, hdem2, hwfEnt⟩ := lw.hasEntry hexp
  obtain ⟨_, _, _, _, hparamCore, _⟩ := natCoreProgram_funInfo hnc hfun hsz
  obtain ⟨hpsOk, _⟩ := hchk.funs f fd hfun
  have hparamsEq : (cert.fn f).params = (fd.params.map Prod.fst).map (cert.fn f).var :=
    paramsOk_eq_map hpsOk
  have hcleanArgs : isCleanNoU32List argEs = true :=
    (isCleanNoU32_entryArgs hdatas (fun p hp => by
      obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
      rw [← hqEq]; exact hparamCore q hq) hmap).2
  have hplain : isPlainExpr (qualifyExprF F (callE (funName f) argEs)) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact isPlainExpr_of_isCleanNoU32
      (isCleanNoU32_callE (isPeepholeU32Name_funName f) hcleanArgs)
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  obtain ⟨hlen, evBody⟩ := evalFnN_plain_inv hwfEnt hplain evN
  simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName, Option.map_some,
    Aiur.Generic.Expr.map, List.map_map] at evBody
  obtain ⟨d', ws, hm, _, hargsEv, hcal⟩ := evalExprN_call_inv evBody
  have hargsEv' : EvalArgsN world d [] (((List.range fd.params.length).map entryParamName).zip args)
      (argEs.map (qualifyExprF F)) [] ws hm := hargsEv
  set σs := (fd.params.map Prod.fst).map (cert.fn f).var
  have hlenσs : σs.length = fd.params.length := by simp [σs]
  have hitemsMap :
      (((List.range fd.params.length).zip σs).map fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)) =
      (List.range fd.params.length).zip
        ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) := by
    have hzipMap : ∀ {α β γ : Type} (l1 : List α) (l2 : List β) (g : β → γ),
        (l1.zip l2).map (fun (a, b) => (a, g b)) = l1.zip (l2.map g) := by
      intro _ _ _ l1; induction l1 with
      | nil => intro _ _; rfl
      | cons _ tl ih =>
        intro l2 g; cases l2 with
        | nil => rfl
        | cons _ tl2 => simp [ih]
    rw [hzipMap, List.map_map]; rfl
  have hmap' : ((((List.range fd.params.length).zip σs).map
      fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)).mapM (m := TLowerM)
      fun (j, pr) =>
        coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 =
      .ok (argEs, st2) := by
    rw [hitemsMap]; exact hmap
  have hchk56Items : ((List.range fd.params.length).zip σs) ≠ [] → lp.demand.needCheckU56 = true := by
    intro hne
    apply hchk56
    cases hlen0 : fd.params.length with
    | zero => simp [hlen0] at hne
    | succ _ => omega
  have hallItems : ∀ p ∈ (List.range fd.params.length).zip σs,
      (Shape.natLt natLimit).le p.2 = true ∧
      isNatCoreRep (repOf P cert (scanFeatures P) p.2) = true := by
    intro p hp
    obtain ⟨v, hv, hvEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
    rw [← hvEq]
    exact ⟨natCoreProgram_exportParam_le hnc hexp hfun v hv, hparamCore v hv⟩
  obtain ⟨ns, hns, hlocs, hvalsOk, htvrs, _⟩ :=
    eval_tEntry_args_aux fc lw hwf hkeys hnd hdatas hchk56Items hallItems hmap' hdem2 hargsEv'
  have hlenA : args.length = σs.length := by
    simp only [List.length_map, List.length_range] at hlen
    omega
  have hargsEq : args = ns.map (fun n => .field (n : F)) := by
    have hlocs' : List.Forall₂ (fun (p : Nat × Shape) (n : Nat) =>
        (((List.range σs.length).map entryParamName).zip args).find? (·.1 == entryParamName p.1) =
          some (entryParamName p.1, .field (n : F)))
        ((List.range σs.length).zip σs) ns := by
      rw [hlenσs]; exact hlocs
    exact args_eq_map_field_of_forall2 hlenA hlocs'
  have hmapSnd : ((List.range fd.params.length).zip σs).map Prod.snd = σs :=
    List.map_snd_zip (by simp [hlenσs])
  have hvalsOk' : ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)) := by
    rw [hparamsEq, ← hmapSnd]
    exact hvalsOk
  have htvrs' : TVRs P cert (scanFeatures P) hm
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p))
      (ns.map fun n => .lit (.nat n)) ws := by
    have hmapRep : (((List.range fd.params.length).zip σs).map
        fun p => repOf P cert (scanFeatures P) p.2) =
        (fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p) := by
      have : (((List.range fd.params.length).zip σs).map fun p => repOf P cert (scanFeatures P) p.2) =
          (((List.range fd.params.length).zip σs).map Prod.snd).map (repOf P cert (scanFeatures P)) := by
        rw [List.map_map]; rfl
      rw [this, hmapSnd, List.map_map]; rfl
    rwa [← hmapRep]
  obtain ⟨k, v, hrun, htvr⟩ :=
    typed_backward_sound fc lw (natCoreProgram_coreProgram hnc) hfun hsz htvrs' hvalsOk' hcal.toEvalFn
  exact ⟨ns, k, v, hns, hargsEq, hrun, hrepGet, htvr⟩

/-- **Clock-Bounded Typed Entrypoint Backward Simulation (`Prog::main<i>`, General):**
Given an `EvalFnN` derivation at call depth `d` and a `PtrEqClockBudget` of `B` on the final
heap `h'`, the internal call `Prog::f<f>` runs at depth `d' < d`, so `Fir.run P k f` finishes
within clock `k ≤ d + B`. -/
theorem typed_entry_backward_sound_bounded {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hnc : natCoreProgram P cert = true)
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    {d B : Nat}
    (hbud : PtrEqClockBudget P cert sched h' (some B))
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ d + B ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P cert (scanFeatures P) (cert.fn f).ret) ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v r := by
  have hchk := natCoreProgram_checked hnc
  have hwf := hchk.wf
  have hkeys := lw.ctors_keys_nodup
  have hnd := lw.ctors_names_nodup
  have hdatas := natCoreProgram_datasNatCoreReps hnc
  obtain ⟨fd, st1, st2, argEs, hfun, hsz, hrepGet, hchk56, hmap, hdem2, hwfEnt⟩ := lw.hasEntry hexp
  obtain ⟨_, _, _, _, hparamCore, _⟩ := natCoreProgram_funInfo hnc hfun hsz
  obtain ⟨hpsOk, _⟩ := hchk.funs f fd hfun
  have hparamsEq : (cert.fn f).params = (fd.params.map Prod.fst).map (cert.fn f).var :=
    paramsOk_eq_map hpsOk
  have hcleanArgs : isCleanNoU32List argEs = true :=
    (isCleanNoU32_entryArgs hdatas (fun p hp => by
      obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
      rw [← hqEq]; exact hparamCore q hq) hmap).2
  have hplain : isPlainExpr (qualifyExprF F (callE (funName f) argEs)) = true := by
    rw [isPlainExpr_qualifyExprF]
    exact isPlainExpr_of_isCleanNoU32
      (isCleanNoU32_callE (isPeepholeU32Name_funName f) hcleanArgs)
  obtain ⟨hlen, evBody⟩ := evalFnN_plain_inv hwfEnt hplain evN
  simp only [callE, qualifyExprF, qualifyExpr, qualifyName_funName, Option.map_some,
    Aiur.Generic.Expr.map, List.map_map] at evBody
  obtain ⟨d', ws, hm, hd', hargsEv, hcal⟩ := evalExprN_call_inv evBody
  have hargsEv' : EvalArgsN world d [] (((List.range fd.params.length).map entryParamName).zip args)
      (argEs.map (qualifyExprF F)) [] ws hm := hargsEv
  set σs := (fd.params.map Prod.fst).map (cert.fn f).var
  have hlenσs : σs.length = fd.params.length := by simp [σs]
  have hitemsMap :
      (((List.range fd.params.length).zip σs).map fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)) =
      (List.range fd.params.length).zip
        ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p)) := by
    have hzipMap : ∀ {α β γ : Type} (l1 : List α) (l2 : List β) (g : β → γ),
        (l1.zip l2).map (fun (a, b) => (a, g b)) = l1.zip (l2.map g) := by
      intro _ _ _ l1; induction l1 with
      | nil => intro _ _; rfl
      | cons _ tl ih =>
        intro l2 g; cases l2 with
        | nil => rfl
        | cons _ tl2 => simp [ih]
    rw [hzipMap, List.map_map]; rfl
  have hmap' : ((((List.range fd.params.length).zip σs).map
      fun (j, σ) => (j, repOf P cert (scanFeatures P) σ)).mapM (m := TLowerM)
      fun (j, pr) =>
        coerceE { P, cert, feat := scanFeatures P, sched } (.nat natLimit) pr
          (seqE (callE "check_u56" [vE (entryParamName j)]) (vE (entryParamName j)))) st1 =
      .ok (argEs, st2) := by
    rw [hitemsMap]; exact hmap
  have hchk56Items : ((List.range fd.params.length).zip σs) ≠ [] → lp.demand.needCheckU56 = true := by
    intro hne
    apply hchk56
    cases hlen0 : fd.params.length with
    | zero => simp [hlen0] at hne
    | succ _ => omega
  have hallItems : ∀ p ∈ (List.range fd.params.length).zip σs,
      (Shape.natLt natLimit).le p.2 = true ∧
      isNatCoreRep (repOf P cert (scanFeatures P) p.2) = true := by
    intro p hp
    obtain ⟨v, hv, hvEq⟩ := List.mem_map.mp (List.of_mem_zip hp).2
    rw [← hvEq]
    exact ⟨natCoreProgram_exportParam_le hnc hexp hfun v hv, hparamCore v hv⟩
  obtain ⟨ns, hns, hlocs, hvalsOk, htvrs, _⟩ :=
    eval_tEntry_args_aux fc lw hwf hkeys hnd hdatas hchk56Items hallItems hmap' hdem2 hargsEv'
  have hlenA : args.length = σs.length := by
    simp only [List.length_map, List.length_range] at hlen
    omega
  have hargsEq : args = ns.map (fun n => .field (n : F)) := by
    have hlocs' : List.Forall₂ (fun (p : Nat × Shape) (n : Nat) =>
        (((List.range σs.length).map entryParamName).zip args).find? (·.1 == entryParamName p.1) =
          some (entryParamName p.1, .field (n : F)))
        ((List.range σs.length).zip σs) ns := by
      rw [hlenσs]; exact hlocs
    exact args_eq_map_field_of_forall2 hlenA hlocs'
  have hmapSnd : ((List.range fd.params.length).zip σs).map Prod.snd = σs :=
    List.map_snd_zip (by simp [hlenσs])
  have hvalsOk' : ValsOk cert dummyEnc (cert.fn f).params (ns.map fun n => .lit (.nat n)) := by
    rw [hparamsEq, ← hmapSnd]
    exact hvalsOk
  have htvrs' : TVRs P cert (scanFeatures P) hm
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p))
      (ns.map fun n => .lit (.nat n)) ws := by
    have hmapRep : (((List.range fd.params.length).zip σs).map
        fun p => repOf P cert (scanFeatures P) p.2) =
        (fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn f).var p) := by
      have : (((List.range fd.params.length).zip σs).map fun p => repOf P cert (scanFeatures P) p.2) =
          (((List.range fd.params.length).zip σs).map Prod.snd).map (repOf P cert (scanFeatures P)) := by
        rw [List.map_map]; rfl
      rw [this, hmapSnd, List.map_map]; rfl
    rwa [← hmapRep]
  obtain ⟨k, v, hk, hrun, htvr⟩ :=
    typed_backward_sound_bounded fc lw (natCoreProgram_coreProgram hnc) hfun hsz hbud htvrs' hvalsOk' hcal
  exact ⟨ns, k, v, hns, hargsEq, by omega, hrun, hrepGet, htvr⟩

/-- **Unconditional Clock-Bounded Typed Entrypoint Backward Simulation (`ptrEq`-Free Core):**
When `(discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = []`, an `EvalFnN` derivation
of `Prog::main<i>` at call depth `d` yields `Fir.run P k f ... = .ok v` with `k ≤ d`. -/
theorem typed_entry_backward_sound_bounded_noPtrEq {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P cert sched lp world)
    (hnc : natCoreProgram P cert = true)
    (hwraps : (discoverPtrEqPlan P cert (scanFeatures P) sched).wraps = [])
    {i : Nat} {f : FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    {d : Nat}
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ d ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P cert (scanFeatures P) (cert.fn f).ret) ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn f).ret) v r := by
  obtain ⟨ns, k, v, hns, hargs, hk, hrun, hrep, htvr⟩ :=
    typed_entry_backward_sound_bounded fc lw hnc hexp
      (ptrEqClockBudget_of_wraps_nil h' hwraps) evN
  exact ⟨ns, k, v, hns, hargs, by omega, hrun, hrep, htvr⟩

/-- **End-to-End Certified Typed Circuit Soundness (General `FieldCompatible64 F`):**
Composes `typed_entry_backward_sound` with
`Aiur.Modules.Prepared.depth_grouped_activated_heap_sound`. -/
theorem typed_circuit_sound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : P.exports[i]? = some f)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (checked : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P cert (scanFeatures P) (cert.fn f).ret) ∧
      TVR P cert (scanFeatures P) heap (repOf P cert (scanFeatures P) (cert.fn f).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound compiled physical certified bits plan activated
      selected valid signed rooted outside bound characteristic checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalFn
  obtain ⟨ns, k, v, hns, hargs, hrun, hrepGet, htvr⟩ :=
    typed_entry_backward_sound fc lw hnc hexp hevalFn
  exact ⟨value, heap, ns, k, v, hns, hargs, hrun, hrepGet, htvr, hrep⟩

/-- **End-to-End Certified Typed Circuit Soundness over Goldilocks (`U32.Goldilocks.F`):**
Discharges BOTH `FieldCompatible64` (`fieldCompatible64_goldilocks`) and the depth-pass
characteristic bound (`Depth.goldilocks_characteristic`). -/
theorem typed_circuit_sound_goldilocks {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp : P.exports[i]? = some f)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F) (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P cert (scanFeatures P) (cert.fn f).ret) ∧
      TVR P cert (scanFeatures P) heap (repOf P cert (scanFeatures P) (cert.fn f).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result :=
  typed_circuit_sound fieldCompatible64_goldilocks prepared lw hnc compiled physical certified bits
    plan activated selected hname hexp valid signed rooted outside bound
    Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded

end TypedHeadline

/-! ## Axiom Fences (`S3-5` & `S3-10`) -/

/-- info: 'IxCC.AiurBackend.TypedBackward.ptrEqClockBudget_of_checkReflEq_cands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ptrEqClockBudget_of_checkReflEq_cands

/-- info: 'IxCC.AiurBackend.TypedBackward.ptrEqClockBudget_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ptrEqClockBudget_of_checkReflEq

/-- info: 'IxCC.AiurBackend.TypedBackward.ptrEqClockBudget_of_checkReflEq_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ptrEqClockBudget_of_checkReflEq_simple

/-- info: 'IxCC.AiurBackend.TypedBackward.eval_ptrEqWrapperBody_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_ptrEqWrapperBody_fwd

/-- info: 'IxCC.AiurBackend.TypedBackward.evalFn_ptrEqWrapper_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFn_ptrEqWrapper_fwd

end IxCC.AiurBackend.TypedBackward
