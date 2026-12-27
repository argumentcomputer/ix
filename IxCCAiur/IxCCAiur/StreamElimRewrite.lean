import IxCCAiur.StreamElimRewriteBasic
import IxCCAiur.StreamElimRewriteConstruct
import IxCCAiur.StreamElimRewriteCall
import IxCCAiur.StreamElimRewriteMatchA
import IxCCAiur.StreamElimRewriteMatchB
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


open private qualified_ne_byteStreamEnum_se from IxCCAiur.StreamElimCore
open private constantSafeForByteList_streamValRel_se namesNodup_iff_nodup_se ty_subst_nil_se exprSafeForByteListElim_plain_se qualifyName_ne_of_safe_se_core qualifyName_eq_qualified_of_noColon_se_core find?_eq_some_of_mem_nodup_se_core StreamBridgeElig_se streamBridgeElig_of_elig_se from IxCCAiur.StreamElimRewriteCore
open private streamEnvRel2_init_params from IxCCAiur.StreamElimRewriteEnv
open private evalExprN_rewriteByteList_index_se evalExprN_rewriteByteList_project_se evalExprN_rewriteByteList_load_se evalExprN_rewriteByteList_binary_se evalExprN_rewriteByteList_builtin_se from IxCCAiur.StreamElimRewriteBasic
open private evalExprN_rewriteByteList_construct_se from IxCCAiur.StreamElimRewriteConstruct
open private evalExprN_rewriteByteList_call_se evalExprN_rewriteByteList_letValue_se evalExprN_rewriteByteList_matchValue_nonBL_se from IxCCAiur.StreamElimRewriteCall
open private evalExprN_rewriteByteList_matchValue_someNil_se from IxCCAiur.StreamElimRewriteMatchA
open private evalExprN_rewriteByteList_matchValue_noneNil_se from IxCCAiur.StreamElimRewriteMatchB

/-! ## Section 5: Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` -/

section DepthPreservingBackward

variable {F : Type} [Field F] [DecidableEq F]


private theorem qualifyName_ne_of_safe_se {d : DataByteListDesc} {nm : String}
    (hne1 : nm ≠ d.enumName) (hne2 : nm ≠ qualified d.enumName)
    (hNoDol : nm.toList.contains '$' = false) :
    qualifyName nm ≠ qualified d.enumName ∧ qualifyName nm ≠ Blake3Spec.byteStreamEnum :=
  qualifyName_ne_of_safe_se_core hne1 hne2 hNoDol

private theorem qualifyName_eq_qualified_of_noColon_se {nm : String}
    (h : hasDoubleColon nm.toList = false) : qualifyName nm = qualified nm :=
  qualifyName_eq_qualified_of_noColon_se_core h

private theorem find?_eq_some_of_mem_nodup_se {α : Type} {key : α → String}
    {xs : List α} (hnd : (xs.map key).Nodup) {x : α} (hmem : x ∈ xs) :
    xs.find? (fun a => key a == key x) = some x :=
  find?_eq_some_of_mem_nodup_se_core hnd hmem

/-- **Exact-depth backward simulation for `rewriteByteListExpr` (`dOrig = dOpt`, `+0` slack):**
every `EvalExprN worldOpt depth` derivation of a zero-copy rewritten expression simulates back to
an `EvalExprN worldOrig depth` derivation of the original expression at the **same depth**,
preserving `StreamValRel`, `ValHasAbsTy2`, and `ShadowHeap`. -/
theorem evalExprN_rewriteByteList_backward_N {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig) :
    ∀ (depth : Nat) (e : Expr)
      (stepped : List (String × String × String))
      (loadMap : List (String × String)) (c : Nat)
      (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
      (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
      (vOpt : SourceValue F) (hOpt' : Heap F),
      exprSafeForByteListElim d e = true →
      exprHintsFieldOnly extSet e = true →
      inferAbsTy? prog d env e = some tOut →
      (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
      StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig →
      ShadowHeap d hOpt hOrig →
      EvalExprN worldOpt depth [] localsOpt
        (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
      ∃ vOrig hOrig',
        EvalExprN worldOrig depth [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧
        Heap.Extends hOrig hOrig' ∧
        StreamValRel d hOpt' hOrig' vOpt vOrig ∧
        ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
        ShadowHeap d hOpt' hOrig' := by
  have hEligFacts : StreamBridgeElig_se prog d := streamBridgeElig_of_elig_se hBridge.elig
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ihDepth =>
    suffices hMain : ∀ (sz : Nat) (e : Expr), sizeOf e ≤ sz →
        ∀ (stepped : List (String × String × String))
          (loadMap : List (String × String)) (c : Nat)
          (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
          (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
          (vOpt : SourceValue F) (hOpt' : Heap F),
        exprSafeForByteListElim d e = true →
        exprHintsFieldOnly extSet e = true →
        inferAbsTy? prog d env e = some tOut →
        (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
        StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig →
        ShadowHeap d hOpt hOrig →
        EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
        ∃ vOrig hOrig',
          EvalExprN worldOrig depth [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧
          Heap.Extends hOrig hOrig' ∧
          StreamValRel d hOpt' hOrig' vOpt vOrig ∧
          ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
          ShadowHeap d hOpt' hOrig' by
      intro e stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt' hS hH hT hL hE hsh ev
      exact hMain (sizeOf e) e (Nat.le_refl _) stepped loadMap c env tOut localsOpt localsOrig
        hOpt hOrig vOpt hOpt' hS hH hT hL hE hsh ev
    intro sz
    induction sz using Nat.strongRecOn with
    | _ sz ihSz =>
      have evalList : ∀ {xs : List Expr} {ts : List ByteListAbsTy}
          {stepped : List (String × String × String)} {loadMap : List (String × String)}
          {c : Nat} {env : List (String × ByteListAbsTy)}
          {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
          {vsOpt : List (SourceValue F)} {hOpt' : Heap F},
          sizeOf xs < sz →
          exprListSafeForByteListElim d xs = true →
          exprListHintsFieldOnly extSet xs = true →
          inferAbsTyList? prog d env xs = some ts →
          (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true) →
          StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig →
          ShadowHeap d hOpt hOrig →
          EvalArgsN worldOpt depth [] localsOpt
            ((rewriteByteListExprList d stepped loadMap c xs).1.map (qualifyExprF F))
            hOpt vsOpt hOpt' →
          ∃ vsOrig hOrig',
            EvalArgsN worldOrig depth [] localsOrig (xs.map (qualifyExprF F)) hOrig vsOrig hOrig' ∧
            Heap.Extends hOpt hOpt' ∧
            Heap.Extends hOrig hOrig' ∧
            List.Forall₂ (StreamValRel d hOpt' hOrig') vsOpt vsOrig ∧
            List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt') ts vsOpt ∧
            ShadowHeap d hOpt' hOrig' := by
        intro xs
        induction xs with
        | nil =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt' _ _ _ hT _ _ hsh evA
          simp only [inferAbsTyList?, Option.some.injEq] at hT; subst hT
          simp only [rewriteByteListExprList, List.map_nil] at evA
          cases evA
          exact ⟨[], hOrig, .nil, Heap.Extends.refl _, Heap.Extends.refl _, .nil, .nil, hsh⟩
        | cons x xs ihL =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt'
            hszL hS hH hT hL hE hsh evA
          simp only [exprListSafeForByteListElim, Bool.and_eq_true] at hS
          simp only [exprListHintsFieldOnly, Bool.and_eq_true] at hH
          simp only [inferAbsTyList?] at hT
          cases ht1 : inferAbsTy? prog d env x with
          | none => rw [ht1] at hT; simp at hT
          | some t1 =>
            rw [ht1] at hT
            cases hts : inferAbsTyList? prog d env xs with
            | none => rw [hts] at hT; simp at hT
            | some ts1 =>
              rw [hts] at hT; dsimp only at hT; simp only [Option.some.injEq] at hT; subst hT
              simp only [rewriteByteListExprList, List.map_cons] at evA
              cases evA with | cons evX evXs =>
              have hSzX : sizeOf x < sz := by simp at hszL; omega
              have hSzXs : sizeOf xs < sz := by simp at hszL; omega
              have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.1
              have hLMxs : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.2
              obtain ⟨vOrig1, hOrig1, evOrig1, extOpt1, extOrig1, hRel1, hTy1, hsh1⟩ :=
                ihSz (sizeOf x) hSzX x (Nat.le_refl _) stepped loadMap c env t1
                  localsOpt localsOrig hOpt hOrig _ _ hS.1 hH.1 ht1 hLMx hE hsh evX
              have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c x).2 :=
                (rewriteByteListExpr_plain d stepped loadMap c x (exprSafeForByteListElim_plain_se hS.1)).2
              obtain ⟨vsOrig1, hOrig2, evOrigRest, extOpt2, extOrig2, hRelRest, hTyRest, hsh2⟩ :=
                ihL hSzXs hS.2 hH.2 hts hLMxs ((hE.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evXs
              exact ⟨vOrig1 :: vsOrig1, hOrig2, .cons evOrig1 evOrigRest,
                extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                .cons (hRel1.mono extOpt2 extOrig2) hRelRest,
                .cons (hTy1.mono extOpt2) hTyRest, hsh2⟩
      intro e hsz stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt'
        hSafe hHints hTy hLM hEnv hsh ev
      cases e with
      | literal n =>
        simp only [inferAbsTy?, Option.some.injEq] at hTy; subst hTy
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.field (n : F), hOrig, .literal, Heap.Extends.refl _, Heap.Extends.refl _,
          .field _, .noD rfl (.field _), hsh⟩
      | var x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        have hLMNone : loadMap.lookup x = none := by
          cases hlk : loadMap.lookup x with
          | none => rfl
          | some _ =>
            have hv := hLM x (by simp [hlk])
            simp [varOnlyLoadedIn] at hv
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
        obtain ⟨vOrig, horig, hr, ht⟩ := hEnv.regular x tOut vOpt (by simpa using hSafe) hLMNone hTy hfind
        exact ⟨vOrig, hOrig, .var horig, Heap.Extends.refl _, Heap.Extends.refl _, hr, ht, hsh⟩
      | tuple xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | tuple evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
            evalList hszXs hSafe hHints hts hLM hEnv hsh evArgs
          refine ⟨.tuple vsOrig, hOrig', .tuple evArgsO, extOpt, extOrig, .tuple hRelA, ?_, hsh'⟩
          split
          · next hall =>
            exact .noD rfl (.tuple (valHasAbsTy2_all_pf hall hTyA))
          · exact .tuple hTyA
      | array xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | array evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
            evalList hszXs hSafe hHints hts hLM hEnv hsh evArgs
          refine ⟨.tuple vsOrig, hOrig', .array evArgsO, extOpt, extOrig, .tuple hRelA, ?_, hsh'⟩
          split
          · next hall =>
            exact .noD rfl (.tuple (valHasAbsTy2_all_pf hall hTyA))
          · exact .tuple hTyA
      | index x i =>
        exact evalExprN_rewriteByteList_index_se ihSz hsz hSafe hHints hTy hLM hEnv hsh ev
      | project x i =>
        exact evalExprN_rewriteByteList_project_se ihSz hsz hSafe hHints hTy hLM hEnv hsh ev
      | store x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          obtain ⟨uOpt, hOpt1, evX, rfl, rfl⟩ := evalExprN_store_inv ev
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨uOrig, hOrig1, evXO, extOpt1, extOrig1, hRelU, hTyU, hsh1⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig uOpt hOpt1 hSafe hHints htx hLM hEnv hsh evX
          have hno : coreTyNoByteStream uOrig.type :=
            hRelU.orig_noByteStream (qualified_ne_byteStreamEnum_se d.enumName)
          have htyEq : uOpt.type = rewriteCoreTy d uOrig.type := hRelU.type_eq
          have hNeBS : uOpt.type ≠ .enum Blake3Spec.byteStreamEnum := by
            rw [htyEq]; exact rewriteCoreTy_ne_byteStreamEnum' d hno
          have extOpt : Heap.Extends hOpt (hOpt1 ++ [uOpt]) := extOpt1.trans (Heap.Extends.snoc _ _)
          have extOrig : Heap.Extends hOrig (hOrig1 ++ [uOrig]) := extOrig1.trans (Heap.Extends.snoc _ _)
          refine ⟨.ptr uOrig.type hOrig1.length, hOrig1 ++ [uOrig], .store evXO, extOpt, extOrig,
            .ptr hno htyEq (by simp) (by simp) rfl rfl
              (hRelU.mono (Heap.Extends.snoc _ _) (Heap.Extends.snoc _ _)),
            .ptr hNeBS (by simp) rfl (hTyU.mono (Heap.Extends.snoc _ _)),
            hsh1.snoc_both (.ofStreamValRel hRelU)⟩
      | load x =>
        exact evalExprN_rewriteByteList_load_se ihSz hsz hSafe hHints hTy hLM hEnv hsh ev
      | hint t k ch =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
        simp only [inferAbsTy?] at hTy
        cases htk : inferAbsTy? prog d env k with
        | none => rw [htk] at hTy; simp at hTy
        | some tk =>
          rw [htk] at hTy
          simp only [hSafe.1, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq] at hTy
          subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | hint evK htyped =>
          have hszK : sizeOf k < sz := by simp at hsz; omega
          obtain ⟨vKOrig, hOrig', evKO, extOpt, extOrig, _, _, hsh'⟩ :=
            ihSz (sizeOf k) hszK k (Nat.le_refl _) stepped loadMap c env tk
              localsOpt localsOrig hOpt hOrig _ _ hSafe.2 hHints.2 htk hLM hEnv hsh evK
          rw [ty_subst_nil_se] at htyped
          obtain ⟨htypedO, hSafeC, hAbsC⟩ := hBridge.hint_typed t _ hSafe.1 hHints.1 htyped
          have hExtNil : Heap.Extends ([] : Heap F) hOpt' := ⟨hOpt', rfl⟩
          refine ⟨_, hOrig', .hint evKO ?_, extOpt, extOrig,
            constantSafeForByteList_streamValRel_se hSafeC, hAbsC.mono hExtNil, hsh'⟩
          rwa [ty_subst_nil_se]
      | neg x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [exprHintsFieldOnly] at hHints
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          cases tx with
          | pf =>
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hTy; subst hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            cases ev with | neg evX hneg =>
            have hszX : sizeOf x < sz := by simp at hsz; omega
            obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, _, hsh'⟩ :=
              ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env .pf
                localsOpt localsOrig hOpt hOrig _ _ hSafe hHints htx hLM hEnv hsh evX
            cases hRelX with
            | field a =>
              simp only [evalNeg, Except.ok.injEq] at hneg; subst hneg
              exact ⟨.field (-a), hOrig', .neg evXO rfl, extOpt, extOrig, .field _,
                .noD rfl (.field _), hsh'⟩
            | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalNeg] at hneg
            | byteList hs _ => cases hs <;> simp [evalNeg] at hneg
          | tuple _ | ptr _ | «enum» _ => simp at hTy
      | binary op l r =>
        exact evalExprN_rewriteByteList_binary_se ihSz hsz hSafe hHints hTy hLM hEnv hsh ev
      | builtin op xs =>
        exact evalExprN_rewriteByteList_builtin_se evalList hsz hSafe hHints hTy hLM hEnv hsh ev
      | construct nm targs ctor xs =>
        exact evalExprN_rewriteByteList_construct_se hBridge hEligFacts ihSz evalList hsz hSafe hHints hTy hLM hEnv hsh ev
      | call nm targs xs =>
        exact evalExprN_rewriteByteList_call_se hBridge hEligFacts ihDepth evalList hsz hSafe hHints hTy hLM hEnv hsh ev
      | letValue pat val body =>
        exact evalExprN_rewriteByteList_letValue_se hBridge ihSz hsz hSafe hHints hTy hLM hEnv hsh ev
      | matchValue scrut arms =>
        cases hBL : armsMatchByteList d arms with
        | false =>
          exact evalExprN_rewriteByteList_matchValue_nonBL_se hBridge ihSz hsz hSafe hHints hTy hLM hEnv hsh ev hBL
        | true =>
          cases hNil : firstNilArm d arms with
          | some eNil =>
            exact evalExprN_rewriteByteList_matchValue_someNil_se hBridge hEligFacts ihSz hsz hSafe hHints hTy hLM hEnv hsh ev hBL hNil
          | none =>
            exact evalExprN_rewriteByteList_matchValue_noneNil_se hBridge hEligFacts ihSz hsz hSafe hHints hTy hLM hEnv hsh ev hBL hNil
      | global _ _ | control _ _ | constructAs _ _ _ _ | record _ _
      | member _ _ | update _ _ | «repeat» _ _ | slice _ _ _ =>
        simp [exprSafeForByteListElim] at hSafe


/-- **Certified whole-program depth-preserving backward soundness of Stage A
(`rewriteByteListProgram_backward_N`, exact `dOrig = dOpt`, `+0` depth slack):**
any `EvalFnN worldOpt depth` derivation of any function `f ∈ prog.functions` on
`StreamValRel`-related, `ValHasAbsTy2`-typed arguments with `ShadowHeap` simulates back to an
`EvalFnN worldOrig depth` derivation of `f` in `worldOrig` at the **same depth `depth`**,
preserving `StreamValRel`, `ValHasAbsTy2`, and `ShadowHeap`. -/
theorem rewriteByteListProgram_backward_N {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed boundNames extSet : List String}
    {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridgeN prog d closed boundNames extSet worldOpt worldOrig)
    {f : Fn} (hf : f ∈ prog.functions)
    {depth : Nat} {argsOpt argsOrig : List (SourceValue F)} {hOpt hOrig : Heap F}
    {rOpt : SourceValue F} {hOpt' : Heap F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy2 d prog.enums closed hOpt)
      (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalFnN worldOpt depth (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFnN worldOrig depth (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' (absTyOfLower prog.enums f.result) rOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  by_cases hBound : f.name ∈ boundNames
  · exact hBridge.bound_call f hf hBound hRelArgs hTyArgs hsh ev
  · have hElig := hBridge.elig
    simp only [canElimByteList, Bool.and_eq_true] at hElig
    have hfAll := List.all_eq_true.mp hElig.2 f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfAll
    have hParamNd : (f.params.map Prod.fst).Nodup := namesNodup_iff_nodup_se.mp hfAll.1.1.1.1.2
    have hBodySafe : exprSafeForByteListElim d f.body = true := hfAll.1.2
    have hBodyTy : inferAbsTy? prog d
        (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
        some (absTyOfLower prog.enums f.result) := hfAll.2
    have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d f).body) = true := by
      rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
      exact (rewriteByteListExpr_plain d [] [] 0 f.body
        (exprSafeForByteListElim_plain_se hBodySafe)).1
    obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt f hf hBound) hPlainBody ev
    have hEnvInit := streamEnvRel2_init_params hParamNd hRelArgs hTyArgs
    obtain ⟨rOrig, hOrig', evBodyO, extOpt, extOrig, hRelRes, hTyRes, hsh'⟩ :=
      evalExprN_rewriteByteList_backward_N hBridge depth f.body [] [] 0
        (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty))
        (absTyOfLower prog.enums f.result)
        ((f.params.map Prod.fst).zip argsOpt)
        ((f.params.map Prod.fst).zip argsOrig)
        hOpt hOrig rOpt hOpt' hBodySafe (hBridge.hintsFieldOnly f hf hBound) hBodyTy
        (fun _ hv => by simp [List.lookup] at hv) hEnvInit hsh evBody
    exact ⟨rOrig, hOrig', .intro (hBridge.progOrig f hf hBound hRelArgs hTyArgs) evBodyO,
      extOpt, extOrig, hRelRes, hTyRes, hsh'⟩

end DepthPreservingBackward


end IxCC.AiurBackend.StreamElimBridge
