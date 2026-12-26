import IxCCAiur.PartialEvalNonVacDepth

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

/-- info: 'IxCC.AiurBackend.PartialEvalNonVac.prepareSameOnNonProgTyped_of_sameSourceNonProg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prepareSameOnNonProgTyped_of_sameSourceNonProg

/-- info: 'IxCC.AiurBackend.PartialEvalNonVac.worldProvidesFnsTyped_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms worldProvidesFnsTyped_of_source

/-- info: 'IxCC.AiurBackend.PartialEvalNonVac.partialEvalExpr_backward_typed_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalExpr_backward_typed_N

/-- info: 'IxCC.AiurBackend.PartialEvalNonVac.partialEvalFns_backward_typed_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalFns_backward_typed_N

/-- info: 'IxCC.AiurBackend.PartialEvalNonVac.partialEvalFns_backward_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalFns_backward_typed

/-- info: 'IxCC.AiurBackend.PartialEvalNonVac.partialEvalFnsPruned_backward_typed_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalFnsPruned_backward_typed_N

/-- info: 'IxCC.AiurBackend.PartialEvalNonVac.partialEvalFnsPruned_backward_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEvalFnsPruned_backward_typed

/-- info: 'IxCC.AiurBackend.PartialEvalNonVac.partialEval_entry_backward_typed_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEval_entry_backward_typed_N

/-- info: 'IxCC.AiurBackend.PartialEvalNonVac.partialEval_nonvacuous_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partialEval_nonvacuous_goldilocks

end IxCC.AiurBackend.PartialEvalNonVac
