import IxCCAiur.StreamElimRewriteCore
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedTactic false

namespace IxCC.AiurBackend.StreamElimBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon isPlainExpr isPlainList isPlainArms
   isPlainExpr_qualifyExprF vE litE letE matchE callE funName ctorNameOf)
open IxCC.AiurBackend.Gadgets (WorldHasFn FieldCompatible)
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv
   evalExprN_literal_inv evalExprN_var_inv evalExprN_binary_inv
   evalExprN_call_inv evalExprN_let_bind_inv evalExprN_let_wildcard_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_construct_inv)
open IxCC.AiurBackend.TypedRep (Rep dataName dataQName scanFeatures dataIsPtr)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedBackward (TVR)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.BigNatLower (BigNatPlan FastRepEnv BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (BVR BTVR BTVRDataFields firValCtorDepth firValCtorDepthList isUnboundFnName BigLoweredWorld)
open IxCC.AiurBackend.BigNatChainBridge
  (aiurValInlineDepth aiurValListInlineDepth romMaxInlineDepth romValDepthBound
   aiurValInlineDepth_le_romMaxInlineDepth)
open IxCC.AiurBackend.WitnessIO (ByteStreamRel DataByteListRel DataByteListDesc IxVMIOWorld)
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (rewriteCoreTy coreTyNoByteStream rewriteCoreTy_inj StreamValRel ConstantSafeForByteList
   consArmBinds)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.ParamsEntry
open IxCC.AiurBackend.BoundLink (DigestWordsLayout firDigestWords)
open IxCC.AiurBackend.CodecBytesBoundSound
  (StreamInBridge DataByteListLayout FirByteListVal
   BigSlotBridge BigBoundSoundRelativeBelow)


open private matchListWith_map_se matchListWith_attach_se constructorName_named_nil_se qualifyPatF_construct_named_se from IxCCAiur.StreamElimCore
open private qualifyName_eq_qualified_of_noColon_se simpleByteListPatsNe_se consAbsEnvPrefix_se consOptLocals_se consOptHeap_se from IxCCAiur.StreamElimRewriteCore

/-! ## Section 5: Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` -/

section DepthPreservingBackward

variable {F : Type} [Field F] [DecidableEq F]


/-! ### 5.3 ByteList Arm Selection & `wrapConsPat` Backward Inversion -/

private theorem firstNilArm_selectArm_se {d : DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstNilArm d arms = some eNil →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.nilCtor [])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some ([], qualifyExprF F eNil))
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hAll, hNil => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstNilArm at hNil
    cases p with
    | wildcard =>
      simp only [isNilArmPat, ↓reduceIte, Option.some.injEq] at hNil
      subst hNil
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [isNilArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hNil
            subst hNil
            rw [qualifyPatF_construct_named_se]
            simp only [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern,
              matchPatternWith, constructorName_named_nil_se, List.length_map, List.length_nil,
              bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false,
              matchListWith_attach_se, matchListWith_map_se, matchListWith,
              bind, Except.bind, pure, Except.pure]
          | cons p0 ps1 =>
            cases ps1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons p1 ps2 =>
              cases ps2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, _⟩
                simp only [isNilArmPat, Bool.false_eq_true, ↓reduceIte] at hNil
                rw [qualifyPatF_construct_named_se]
                simp [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern, matchPatternWith,
                  constructorName_named_nil_se, pure, Except.pure]
                exact firstNilArm_selectArm_se hNoCol hNeCtor hAllRest hNil
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstConsArm_selectArm_se {d : DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    {v0 v1 : SourceValue F} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.consCtor [v0, v1])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (consArmBinds p0 p1 v0 v1, qualifyExprF F eCons))
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hAll, hCons => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstConsArm at hCons
    cases p with
    | wildcard =>
      simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [matchConsArmPat] at hCons
            rw [qualifyPatF_construct_named_se]
            simp [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern, matchPatternWith,
              constructorName_named_nil_se, pure, Except.pure]
            exact firstConsArm_selectArm_se hNoCol hNeCtor hAllRest hCons
          | cons q0 qs1 =>
            cases qs1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons q1 qs2 =>
              cases qs2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, hq0⟩, hq1⟩, _⟩
                simp only [matchConsArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at hCons
                rcases hCons with ⟨rfl, rfl, rfl⟩
                rw [qualifyPatF_construct_named_se]
                simp only [qualifyName_eq_qualified_of_noColon_se hNoCol, World.matchPattern,
                  matchPatternWith, constructorName_named_nil_se, List.length_map, List.length_cons,
                  List.length_nil, bne_self_eq_false, Bool.or_self,
                  matchListWith_attach_se, matchListWith_map_se]
                cases q0 <;> simp [isSimpleByteListPat] at hq0 <;>
                  (cases q1 <;> simp [isSimpleByteListPat] at hq1 <;>
                    simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
                      matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure])
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstNilArm_safe_ty_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hNilF : findEnumCtorFields prog.enums d.enumName d.nilCtor = some []) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstNilArm d arms = some eNil →
      exprSafeForByteListElim d eNil = true ∧ inferAbsTy? prog d env eNil = some tOut
  | [], _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, eNil, hSafe, hVal, hTy, hNil => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstNilArm at hNil
        split at hNil
        · next hIsNil =>
          injection hNil with heq; subst heq
          have hEnvEq : env' = env := by
            cases p with
            | wildcard => simp [bindPatAbsTy?] at hb; exact hb.symm
            | construct t ctor ps =>
              cases t with
              | named nm args =>
                cases args with
                | nil =>
                  cases ps with
                  | nil =>
                    simp only [isNilArmPat, Bool.and_eq_true, beq_iff_eq] at hIsNil
                    rcases hIsNil with ⟨rfl, rfl⟩
                    simp [bindPatAbsTy?, hNilF, absTyOfLowerList, bindPatListAbsTy?] at hb
                    exact hb.symm
                  | cons _ _ => simp [isNilArmPat] at hIsNil
                | cons _ _ => simp [isNilArmPat] at hIsNil
              | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIsNil
            | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
            | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIsNil
          subst hEnvEq
          exact ⟨hSafe.1, by rw [ht1, ht1Eq.1]⟩
        · cases rest with
          | nil => simp [firstNilArm] at hNil
          | cons a as =>
            exact firstNilArm_safe_ty_se hNilF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hNil

private theorem firstConsArm_safe_ty_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hEnAny : prog.enums.any (·.name == d.enumName) = true)
    (hConsF : findEnumCtorFields prog.enums d.enumName d.consCtor =
      some [.field, .ptr (.named d.enumName [])]) :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstConsArm d arms = some (p0, p1, eCons) →
      isSimpleByteListPat p0 = true ∧ isSimpleByteListPat p1 = true ∧
      simpleByteListPatsNe_se p0 p1 ∧
      exprSafeForByteListElim d eCons = true ∧
      inferAbsTy? prog d (consAbsEnvPrefix_se d p0 p1 ++ env) eCons = some tOut
  | [], _, _, _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, p0, p1, eCons, hSafe, hVal, hTy, hCons => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstConsArm at hCons
        cases hm : matchConsArmPat d p with
        | none =>
          rw [hm] at hCons
          cases rest with
          | nil => simp [firstConsArm] at hCons
          | cons a as =>
            exact firstConsArm_safe_ty_se hEnAny hConsF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hCons
        | some pp =>
          rw [hm] at hCons
          rcases pp with ⟨q0, q1⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCons
          rcases hCons with ⟨rfl, rfl, rfl⟩
          cases p with
          | wildcard =>
            simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp only [bindPatAbsTy?, Option.some.injEq] at hb; subst hb
            exact ⟨rfl, rfl, trivial, hSafe.1, by simpa [consAbsEnvPrefix_se, ht1Eq.1] using ht1⟩
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                cases ps with
                | nil => simp [matchConsArmPat] at hm
                | cons a0 as1 =>
                  cases as1 with
                  | nil => simp [matchConsArmPat] at hm
                  | cons a1 as2 =>
                    cases as2 with
                    | nil =>
                      simp only [matchConsArmPat] at hm
                      split at hm
                      · next hEq =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                        rcases hEq with ⟨rfl, rfl⟩
                        simp only [Option.some.injEq, Prod.mk.injEq] at hm
                        rcases hm with ⟨rfl, rfl⟩
                        have hValP := hVal.1
                        simp only [isValidByteListArmPat, beq_self_eq_true, Bool.and_self,
                          Bool.true_and, Bool.and_eq_true] at hValP
                        rcases hValP with ⟨⟨hs0, hs1⟩, hne01⟩
                        have hAbsF : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
                            [.pf, .ptr (.enum d.enumName)] := by
                          simp [absTyOfLowerList, absTyOfLower, hEnAny]
                        simp only [bindPatAbsTy?, beq_self_eq_true, ↓reduceIte, hConsF, hAbsF,
                          List.length_cons, List.length_nil, bindPatListAbsTy?] at hb
                        have hEnv' : env' = consAbsEnvPrefix_se d a0 a1 ++ env := by
                          unfold consAbsEnvPrefix_se
                          cases a0 <;> simp [isSimpleByteListPat] at hs0 <;>
                            (cases a1 <;> simp [isSimpleByteListPat] at hs1 <;>
                              simp [bindPatAbsTy?] at hb <;> exact hb.symm)
                        have hNeProp : simpleByteListPatsNe_se a0 a1 := by
                          cases a0 with
                          | bind x =>
                            cases a1 with
                            | bind y => simpa [simpleByteListPatsNe_se] using hne01
                            | _ => trivial
                          | _ => trivial
                        rw [hEnv'] at ht1
                        exact ⟨hs0, hs1, hNeProp, hSafe.1, by rw [ht1, ht1Eq.1]⟩
                      · cases hm
                    | cons _ _ => simp [matchConsArmPat] at hm
              | cons _ _ => simp [matchConsArmPat] at hm
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm

private theorem armsMatchByteList_scrutTy_se {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {scrutTy tOut : ByteListAbsTy}
    (hEnSome : (prog.enums.find? (·.name == d.enumName)).isSome = true) :
    ∀ {arms : List (Pat × Expr)},
      armsMatchByteList d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env scrutTy arms = some tOut →
      scrutTy = .enum d.enumName
  | [], hMatch, _, _ => by simp [armsMatchByteList] at hMatch
  | (p, b) :: rest, hMatch, hVal, hTy => by
    simp only [armsMatchByteList, List.any_cons, Bool.or_eq_true] at hMatch
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p scrutTy env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        rcases hMatch with hMent | hRest
        · cases p with
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                have hNmEq : nm = d.enumName := by
                  have hv := hVal.1
                  cases ps with
                  | nil =>
                    simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                    exact hv.1
                  | cons q0 qs1 =>
                    cases qs1 with
                    | nil => simp [isValidByteListArmPat] at hv
                    | cons q1 qs2 =>
                      cases qs2 with
                      | nil =>
                        simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                        exact hv.1.1.1.1
                      | cons _ _ => simp [isValidByteListArmPat] at hv
                subst hNmEq
                cases scrutTy with
                | «enum» en' =>
                  simp only [bindPatAbsTy?] at hb
                  split at hb
                  · next heq => exact congrArg ByteListAbsTy.enum (beq_iff_eq.mp heq).symm
                  · cases hb
                | pf =>
                  simp only [bindPatAbsTy?] at hb
                  cases hfd : prog.enums.find? (·.name == d.enumName) with
                  | none => rw [hfd] at hEnSome; simp at hEnSome
                  | some _ => rw [hfd] at hb; simp at hb
                | tuple _ | ptr _ => simp [bindPatAbsTy?] at hb
              | cons _ _ => simp [isValidByteListArmPat] at hVal
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hVal
          | wildcard => simp [patMentionsEnum] at hMent
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isValidByteListArmPat] at hVal
        · cases rest with
          | nil => simp at hRest
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env scrutTy (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              exact armsMatchByteList_scrutTy_se hEnSome hRest hVal.2 ht2

private theorem varOnlyLoadedIn_firstNilArm_se {d : DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      varOnlyLoadedInArms v arms = true →
      firstNilArm d arms = some eNil →
      varOnlyLoadedIn v eNil = true
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hV, hNil => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstNilArm at hNil
    split at hNil
    · next hIs =>
      injection hNil with hEq; subst hEq
      have hEmpty : p.bindingNames = [] := by
        cases p with
        | wildcard => simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [Aiur.Generic.Pattern.bindingNames]
              | cons _ _ => simp [isNilArmPat] at hIs
            | cons _ _ => simp [isNilArmPat] at hIs
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIs
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIs
      rcases hV.1 with hmem | hok
      · rw [hEmpty] at hmem; simp at hmem
      · exact hok
    · exact varOnlyLoadedIn_firstNilArm_se hV.2 hNil

private theorem varOnlyLoadedIn_firstConsArm_se {d : DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      varOnlyLoadedInArms v arms = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      (p0.bindingNames ++ p1.bindingNames).contains v = true ∨ varOnlyLoadedIn v eCons = true
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hV, hCons => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstConsArm at hCons
    cases hm : matchConsArmPat d p with
    | none =>
      rw [hm] at hCons
      exact varOnlyLoadedIn_firstConsArm_se hV.2 hCons
    | some pp =>
      rw [hm] at hCons
      rcases pp with ⟨q0, q1⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      have hNames : p.bindingNames = q0.bindingNames ++ q1.bindingNames := by
        cases p with
        | wildcard =>
          simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩; simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [matchConsArmPat] at hm
              | cons a0 as1 =>
                cases as1 with
                | nil => simp [matchConsArmPat] at hm
                | cons a1 as2 =>
                  cases as2 with
                  | nil =>
                    simp only [matchConsArmPat] at hm
                    split at hm
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      rcases hm with ⟨rfl, rfl⟩
                      simp [Aiur.Generic.Pattern.bindingNames]
                    · cases hm
                  | cons _ _ => simp [matchConsArmPat] at hm
            | cons _ _ => simp [matchConsArmPat] at hm
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm
      rw [← hNames]
      exact hV.1

omit [DecidableEq F] in
private theorem qualifyExprF_letE_se (q : String) (v b : Expr) :
    qualifyExprF F (letE q v b) =
      .letValue (.bind q) (qualifyExprF F v) (qualifyExprF F b) := by
  simp [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map]

private theorem wrapConsPat_bind_plain_se {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {q0 bNm rNm : String} {body' : Expr}
    {vB res : SourceValue F} {hOpt hOpt' : Heap F}
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat (.bind q0) .wildcard true bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth [] ((q0, vB) :: localsOpt)
      (qualifyExprF F body') hOpt res hOpt' := by
  unfold wrapConsPat at ev
  cases body' with
  | var x =>
    dsimp only at ev
    cases hxq : (x == q0) with
    | true =>
      rw [hxq] at ev
      simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      have hxEq : x = q0 := beq_iff_eq.mp hxq
      subst hxEq
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact EvalExprN.var (by simp [List.find?])
    | false =>
      rw [hxq] at ev; simp only [Bool.false_eq_true, ↓reduceIte] at ev
      rw [qualifyExprF_letE_se] at ev
      obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact evB
  | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
  | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
  | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
  | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
    dsimp only at ev
    rw [qualifyExprF_letE_se] at ev
    obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
    obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
    rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
    exact evB

private theorem wrapConsPat_backward_se {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {p0 p1 : Pat} {useLM : Bool}
    {bNm rNm : String} {body' : Expr} {vB vR res : SourceValue F} {hOpt hOpt' : Heap F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hrZbs : isZbsName rNm = true)
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (hr : localsOpt.find? (·.1 == rNm) = some (rNm, vR))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat p0 p1 useLM bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth []
      (consOptLocals_se p0 p1 useLM vB vR hOpt.length localsOpt)
      (qualifyExprF F body')
      (consOptHeap_se p1 useLM hOpt vR)
      res hOpt' := by
  cases p0 with
  | wildcard =>
    cases p1 with
    | wildcard => exact ev
    | bind q1 =>
      cases useLM with
      | true => exact ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q1 (.store (vE rNm)) body')) hOpt res hOpt' at ev
        dsimp only [consOptLocals_se, consOptHeap_se]
        rw [qualifyExprF_letE_se] at ev
        obtain ⟨vPtr, h1m, evStore, evB⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv evV
        rw [hr] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | bind q0 =>
    cases p1 with
    | wildcard => exact wrapConsPat_bind_plain_se (rNm := rNm) hb ev
    | bind q1 =>
      cases useLM with
      | true => exact wrapConsPat_bind_plain_se (rNm := rNm) hb ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q0 (vE bNm) (letE q1 (.store (vE rNm)) body'))) hOpt res hOpt' at ev
        dsimp only [consOptLocals_se, consOptHeap_se]
        rw [qualifyExprF_letE_se, qualifyExprF_letE_se] at ev
        obtain ⟨v0, h1m, ev0, evRest⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨hfind0, rfl⟩ := evalExprN_var_inv ev0
        rw [hb] at hfind0; injection hfind0 with hp0; injection hp0 with _ hv0Eq; subst hv0Eq
        obtain ⟨vPtr, h2m, evStore, evB⟩ := evalExprN_let_bind_inv evRest
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind1, rfl⟩ := evalExprN_var_inv evV
        have hne0r : q0 ≠ rNm := by
          intro heq; simp only [isSimpleByteListPat] at h0; rw [heq, hrZbs] at h0; cases h0
        simp only [List.find?, beq_eq_false_iff_ne.mpr hne0r] at hfind1
        rw [hr] at hfind1; injection hfind1 with hp1; injection hp1 with _ hv1Eq; subst hv1Eq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
  | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
    simp [isSimpleByteListPat] at h0


end DepthPreservingBackward

end IxCC.AiurBackend.StreamElimBridge
