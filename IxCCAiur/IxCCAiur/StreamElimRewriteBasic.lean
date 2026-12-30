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


open private dataByteListRel_type_se exprSafeForByteListElim_plain_se RewriteExprIH_se RewriteArgsIH_se from IxCCAiur.StreamElimRewriteCore

/-! ## Section 5: Depth-Preserving `StreamWorldBridgeN` & `rewriteByteListProgram_backward_N` -/

section DepthPreservingBackward

variable {F : Type} [Field F] [DecidableEq F]


private theorem evalExprN_rewriteByteList_index_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed extSet : List String}
    {worldOpt worldOrig : World F}
    {depth sz : Nat}
    (ihSz : RewriteExprIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    {x : Expr} {i : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {c : Nat} {env : List (String × ByteListAbsTy)} {tOut : ByteListAbsTy}
    {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {vOpt : SourceValue F} {hOpt' : Heap F}
    (hsz : sizeOf (.index x i : Expr) ≤ sz)
    (hSafe : exprSafeForByteListElim d (.index x i) = true)
    (hHints : exprHintsFieldOnly extSet (.index x i) = true)
    (hTy : inferAbsTy? prog d env (.index x i) = some tOut)
    (hLM : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v (.index x i) = true)
    (hEnv : StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalExprN worldOpt depth [] localsOpt (qualifyExprF F (rewriteByteListExpr d stepped loadMap c (.index x i)).1) hOpt vOpt hOpt') :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.index x i)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  simp only [exprSafeForByteListElim] at hSafe
  simp only [exprHintsFieldOnly] at hHints
  simp only [inferAbsTy?] at hTy
  cases htx : inferAbsTy? prog d env x with
  | none => rw [htx] at hTy; simp at hTy
  | some tx =>
    rw [htx] at hTy
    simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index evX hproj =>
    have hszX : sizeOf x < sz := by simp at hsz; omega
    obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX, hsh'⟩ :=
      ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
        localsOpt localsOrig hOpt hOrig _ _ hSafe hHints htx hLM hEnv hsh evX
    cases hRelX with
    | tuple hvsRel =>
      rename_i vsOpt vsOrig
      simp only [projectValue, pure, Except.pure, throw] at hproj
      cases hget : vsOpt[i]? with
      | none => rw [hget] at hproj; simp at hproj
      | some wOpt =>
        rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
        have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
            List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
            ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
          intro j
          induction j with
          | zero =>
            intro a b w hr hg
            cases hr with
            | nil => simp at hg
            | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
          | succ j ihj =>
            intro a b w hr hg
            cases hr with
            | nil => simp at hg
            | cons _ tl => exact ihj tl hg
        obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
        refine ⟨wOrig, hOrig', .index evXO (by simp [projectValue, hgetO, pure, Except.pure]),
          extOpt, extOrig, hRelW, ?_, hsh'⟩
        cases tx with
        | pf =>
          simp only [Option.some.injEq] at hTy; subst hTy
          exact .noD rfl (hTyX.pf_inv.tuple_inv wOpt (List.mem_of_getElem? hget))
        | tuple ts =>
          exact hTyX.index_inv hTy hget
        | ptr _ | «enum» _ => simp at hTy
    | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
      simp [projectValue, throw] at hproj
    | byteList hs _ =>
      cases hs <;> simp [projectValue, throw] at hproj

private theorem evalExprN_rewriteByteList_project_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed extSet : List String}
    {worldOpt worldOrig : World F}
    {depth sz : Nat}
    (ihSz : RewriteExprIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    {x : Expr} {i : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {c : Nat} {env : List (String × ByteListAbsTy)} {tOut : ByteListAbsTy}
    {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {vOpt : SourceValue F} {hOpt' : Heap F}
    (hsz : sizeOf (.project x i : Expr) ≤ sz)
    (hSafe : exprSafeForByteListElim d (.project x i) = true)
    (hHints : exprHintsFieldOnly extSet (.project x i) = true)
    (hTy : inferAbsTy? prog d env (.project x i) = some tOut)
    (hLM : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v (.project x i) = true)
    (hEnv : StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalExprN worldOpt depth [] localsOpt (qualifyExprF F (rewriteByteListExpr d stepped loadMap c (.project x i)).1) hOpt vOpt hOpt') :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.project x i)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  simp only [exprSafeForByteListElim] at hSafe
  simp only [exprHintsFieldOnly] at hHints
  simp only [inferAbsTy?] at hTy
  cases htx : inferAbsTy? prog d env x with
  | none => rw [htx] at hTy; simp at hTy
  | some tx =>
    rw [htx] at hTy
    simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project evX hproj =>
    have hszX : sizeOf x < sz := by simp at hsz; omega
    obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX, hsh'⟩ :=
      ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
        localsOpt localsOrig hOpt hOrig _ _ hSafe hHints htx hLM hEnv hsh evX
    cases hRelX with
    | tuple hvsRel =>
      rename_i vsOpt vsOrig
      simp only [projectValue, pure, Except.pure, throw] at hproj
      cases hget : vsOpt[i]? with
      | none => rw [hget] at hproj; simp at hproj
      | some wOpt =>
        rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
        have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
            List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
            ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
          intro j
          induction j with
          | zero =>
            intro a b w hr hg
            cases hr with
            | nil => simp at hg
            | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
          | succ j ihj =>
            intro a b w hr hg
            cases hr with
            | nil => simp at hg
            | cons _ tl => exact ihj tl hg
        obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
        refine ⟨wOrig, hOrig', .project evXO (by simp [projectValue, hgetO, pure, Except.pure]),
          extOpt, extOrig, hRelW, ?_, hsh'⟩
        cases tx with
        | pf =>
          simp only [Option.some.injEq] at hTy; subst hTy
          exact .noD rfl (hTyX.pf_inv.tuple_inv wOpt (List.mem_of_getElem? hget))
        | tuple ts =>
          exact hTyX.index_inv hTy hget
        | ptr _ | «enum» _ => simp at hTy
    | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
      simp [projectValue, throw] at hproj
    | byteList hs _ =>
      cases hs <;> simp [projectValue, throw] at hproj

private theorem evalExprN_rewriteByteList_load_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed extSet : List String}
    {worldOpt worldOrig : World F}
    {depth sz : Nat}
    (ihSz : RewriteExprIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    {x : Expr}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {c : Nat} {env : List (String × ByteListAbsTy)} {tOut : ByteListAbsTy}
    {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {vOpt : SourceValue F} {hOpt' : Heap F}
    (hsz : sizeOf (.load x : Expr) ≤ sz)
    (hSafe : exprSafeForByteListElim d (.load x) = true)
    (hHints : exprHintsFieldOnly extSet (.load x) = true)
    (hTy : inferAbsTy? prog d env (.load x) = some tOut)
    (hLM : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v (.load x) = true)
    (hEnv : StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalExprN worldOpt depth [] localsOpt (qualifyExprF F (rewriteByteListExpr d stepped loadMap c (.load x)).1) hOpt vOpt hOpt') :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.load x)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  simp only [exprSafeForByteListElim] at hSafe
  simp only [exprHintsFieldOnly] at hHints
  simp only [inferAbsTy?] at hTy
  cases htx : inferAbsTy? prog d env x with
  | none => rw [htx] at hTy; simp at hTy
  | some tx =>
    rw [htx] at hTy
    cases tx with
    | ptr tInner =>
      simp only [Option.some.injEq] at hTy; subst hTy
      by_cases hVarX : ∃ vName, x = .var vName
      · obtain ⟨vName, rfl⟩ := hVarX
        simp only [rewriteByteListExpr] at ev
        cases hlk : loadMap.lookup vName with
        | some rNm =>
          rw [hlk] at ev
          simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          obtain ⟨hfindR, rfl⟩ := evalExprN_var_inv ev
          obtain ⟨henvV, rest, rVal, tailAddr, vTailOrig, hrOpt, hbs, hfindOrig, hgetOrig, hdl⟩ :=
            hEnv.loadMap_ok vName rNm hlk
          simp only [inferAbsTy?] at htx
          rw [henvV] at htx; injection htx with hp; injection hp with htEq; subst htEq
          rw [hrOpt] at hfindR; injection hfindR with hp2; injection hp2 with _ hrEq; subst hrEq
          refine ⟨vTailOrig, hOrig, .load (.var hfindOrig)
              (by simp [loadValue, hgetOrig, dataByteListRel_type_se hdl, bind, Except.bind, pure, Except.pure]),
            Heap.Extends.refl _, Heap.Extends.refl _, .byteList hbs hdl, .byteList hbs, hsh⟩
        | none =>
          rw [hlk] at ev
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          obtain ⟨vPtrOpt, evV, hload⟩ := evalExprN_load_inv ev
          obtain ⟨hfindOpt, rfl⟩ := evalExprN_var_inv evV
          simp only [exprSafeForByteListElim] at hSafe
          simp only [inferAbsTy?] at htx
          obtain ⟨vPtrOrig, hfindOrig, hRelP, hTyP⟩ :=
            hEnv.regular vName (.ptr tInner) vPtrOpt (by simpa using hSafe) hlk htx hfindOpt
          cases vPtrOpt with
          | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hload
          | ptr tyOpt aOpt =>
            obtain ⟨hNeBS, uOpt, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv_of_ptr
            simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
            subst hload
            cases hRelP with
            | byteList hs _ =>
              cases hs <;> exact absurd rfl hNeBS
            | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
              rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
              exact ⟨_, hOrig, .load (.var hfindOrig)
                (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
                Heap.Extends.refl _, Heap.Extends.refl _, hRelU, hTyU, hsh⟩
      · rw [rewriteByteListExpr_load_nonVar d stepped loadMap c (fun vName hv => hVarX ⟨vName, hv⟩)] at ev
        have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
          intro v hv
          have := hLM v hv
          cases x with
          | var vName => exact absurd ⟨vName, rfl⟩ hVarX
          | _ => exact this
        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨vPtrOpt, evX, hload⟩ := evalExprN_load_inv ev
        have hszX : sizeOf x < sz := by simp at hsz; omega
        obtain ⟨vPtrOrig, hOrig', evXO, extOpt, extOrig, hRelP, hTyP, hsh'⟩ :=
          ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env (.ptr tInner)
            localsOpt localsOrig hOpt hOrig vPtrOpt hOpt' hSafe hHints htx hLMx hEnv hsh evX
        cases vPtrOpt with
        | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hload
        | ptr tyOpt aOpt =>
          obtain ⟨hNeBS, uOpt, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv_of_ptr
          simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
          subst hload
          cases hRelP with
          | byteList hs _ =>
            cases hs <;> exact absurd rfl hNeBS
          | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
            rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
            exact ⟨_, hOrig', .load evXO
              (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
              extOpt, extOrig, hRelU, hTyU, hsh'⟩
    | pf | tuple _ | «enum» _ => simp at hTy

private theorem evalExprN_rewriteByteList_binary_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed extSet : List String}
    {worldOpt worldOrig : World F}
    {depth sz : Nat}
    (ihSz : RewriteExprIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    {op : Aiur.BinOp} {l r : Expr}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {c : Nat} {env : List (String × ByteListAbsTy)} {tOut : ByteListAbsTy}
    {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {vOpt : SourceValue F} {hOpt' : Heap F}
    (hsz : sizeOf (.binary op l r : Expr) ≤ sz)
    (hSafe : exprSafeForByteListElim d (.binary op l r) = true)
    (hHints : exprHintsFieldOnly extSet (.binary op l r) = true)
    (hTy : inferAbsTy? prog d env (.binary op l r) = some tOut)
    (hLM : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v (.binary op l r) = true)
    (hEnv : StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalExprN worldOpt depth [] localsOpt (qualifyExprF F (rewriteByteListExpr d stepped loadMap c (.binary op l r)).1) hOpt vOpt hOpt') :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.binary op l r)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
  simp only [exprHintsFieldOnly, Bool.and_eq_true] at hHints
  simp only [inferAbsTy?] at hTy
  cases htl : inferAbsTy? prog d env l with
  | none => rw [htl] at hTy; simp at hTy
  | some tl =>
    cases htr : inferAbsTy? prog d env r with
    | none => rw [htl, htr] at hTy; simp at hTy
    | some tr =>
      rw [htl, htr] at hTy
      cases tl <;> cases tr <;> simp at hTy
      subst hTy
      simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      obtain ⟨vLOpt, vROpt, hOpt1, evL, evR, hop⟩ := evalExprN_binary_inv ev
      have hszL : sizeOf l < sz := by simp at hsz; omega
      have hszR : sizeOf r < sz := by simp at hsz; omega
      have hLMl : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v l = true := by
        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
      have hLMr : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v r = true := by
        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
      obtain ⟨vLOrig, hOrig1, evLO, extOpt1, extOrig1, hRelL, _, hsh1⟩ :=
        ihSz (sizeOf l) hszL l (Nat.le_refl _) stepped loadMap c env .pf
          localsOpt localsOrig hOpt hOrig vLOpt hOpt1 hSafe.1 hHints.1 htl hLMl hEnv hsh evL
      have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c l).2 :=
        (rewriteByteListExpr_plain d stepped loadMap c l (exprSafeForByteListElim_plain_se hSafe.1)).2
      obtain ⟨vROrig, hOrig2, evRO, extOpt2, extOrig2, hRelR, _, hsh2⟩ :=
        ihSz (sizeOf r) hszR r (Nat.le_refl _) stepped loadMap _ env .pf
          localsOpt localsOrig hOpt1 hOrig1 vROpt hOpt' hSafe.2 hHints.2 htr hLMr
          ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) hsh1 evR
      cases hRelL with
      | field a =>
        cases hRelR with
        | field b =>
          have hvField : ∃ y : F, vOpt = .field y := by
            cases op with
            | add | sub | mul => simp [evalBinOp] at hop; exact ⟨_, hop.symm⟩
            | div =>
              simp only [evalBinOp] at hop
              split at hop
              · cases hop
              · injection hop with h; exact ⟨_, h.symm⟩
          obtain ⟨y, rfl⟩ := hvField
          exact ⟨.field y, hOrig2, .binary evLO evRO hop,
            extOpt1.trans extOpt2, extOrig1.trans extOrig2, .field y,
            .noD rfl (.field _), hsh2⟩
        | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
        | byteList hs _ => cases hs <;> simp [evalBinOp] at hop
      | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
      | byteList hs _ => cases hs <;> simp [evalBinOp] at hop

private theorem evalExprN_rewriteByteList_builtin_se
    {prog : Aiur.Generic.Program Nat}
    {d : DataByteListDesc} {closed extSet : List String}
    {worldOpt worldOrig : World F}
    {depth sz : Nat}
    (evalList : RewriteArgsIH_se (prog := prog) (d := d) (closed := closed) (extSet := extSet) (worldOpt := worldOpt) (worldOrig := worldOrig) depth sz)
    {op : Aiur.Generic.Builtin} {xs : List Expr}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {c : Nat} {env : List (String × ByteListAbsTy)} {tOut : ByteListAbsTy}
    {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
    {vOpt : SourceValue F} {hOpt' : Heap F}
    (hsz : sizeOf (.builtin op xs : Expr) ≤ sz)
    (hSafe : exprSafeForByteListElim d (.builtin op xs) = true)
    (hHints : exprHintsFieldOnly extSet (.builtin op xs) = true)
    (hTy : inferAbsTy? prog d env (.builtin op xs) = some tOut)
    (hLM : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v (.builtin op xs) = true)
    (hEnv : StreamEnvRel2 d prog.enums closed c stepped loadMap env hOpt hOrig localsOpt localsOrig)
    (hsh : ShadowHeap d hOpt hOrig)
    (ev : EvalExprN worldOpt depth [] localsOpt (qualifyExprF F (rewriteByteListExpr d stepped loadMap c (.builtin op xs)).1) hOpt vOpt hOpt') :
    ∃ vOrig hOrig',
      EvalExprN worldOrig depth [] localsOrig (qualifyExprF F (.builtin op xs)) hOrig vOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' vOpt vOrig ∧
      ValHasAbsTy2 d prog.enums closed hOpt' tOut vOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  simp only [exprSafeForByteListElim] at hSafe
  simp only [exprHintsFieldOnly] at hHints
  simp only [inferAbsTy?] at hTy
  cases hts : inferAbsTyList? prog d env xs with
  | none => rw [hts] at hTy; simp at hTy
  | some ts =>
    rw [hts] at hTy; dsimp only at hTy
    simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      List.map_map, Function.comp_def] at ev ⊢
    cases ev with | builtin evArgs happ =>
    have hszXs : sizeOf xs < sz := by simp at hsz; omega
    obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA, hsh'⟩ :=
      evalList hszXs hSafe hHints hts hLM hEnv hsh evArgs
    cases op with
    | ascribe tyA =>
      cases ts with
      | nil => simp at hTy
      | cons t1 ts1 =>
        cases ts1 with
        | cons _ _ => simp at hTy
        | nil =>
          simp only [Option.some.injEq] at hTy; subst hTy
          cases hTyA with | cons ht1 hnil =>
          cases hnil
          cases hRelA with | cons hr1 hnil2 =>
          cases hnil2
          simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
          exact ⟨_, hOrig', .builtin evArgsO rfl, extOpt, extOrig, hr1, ht1, hsh'⟩
    | debug msg =>
      simp only [Option.some.injEq] at hTy; subst hTy
      simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
      exact ⟨.tuple [], hOrig', .builtin evArgsO rfl, extOpt, extOrig, .tuple .nil,
        .noD rfl (.tuple fun _ h => nomatch h), hsh'⟩
    | assertEq msg =>
      rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩ <;> simp at hTy
      subst hTy
      cases hTyA with | cons _ tT1 =>
      cases tT1 with | cons _ tT2 =>
      cases tT2
      cases hRelA with | cons hr1 tR1 =>
      cases tR1 with | cons hr2 tR2 =>
      cases tR2
      simp only [Builtin.apply] at happ
      obtain ⟨hpf, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
      subst heq
      obtain ⟨rfl, hpfO⟩ := hr1.pointerFree_eq hpf
      obtain ⟨rfl, _⟩ := hr2.pointerFree_eq hpf
      exact ⟨.tuple [], hOrig',
        .builtin evArgsO (by simp [Builtin.apply, Aiur.evalAssertEq_ok, hpfO]),
        extOpt, extOrig, .tuple .nil, .noD rfl (.tuple fun _ h => nomatch h), hsh'⟩
    | ptrEq =>
      rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩
      · simp at hTy
      · simp at hTy
      · cases t1 <;> cases t2 <;> simp at hTy
        subst hTy
        cases hTyA with | cons ht1 tT1 =>
        cases tT1 with | cons ht2 tT2 =>
        cases tT2
        cases hRelA with | cons hr1 tR1 =>
        cases tR1 with | cons hr2 tR2 =>
        cases tR2
        simp only [Builtin.ptrEqEval] at happ
        cases hr1 with
        | field _ | tuple _ | construct _ _ _ => simp at happ
        | byteList hs _ =>
          cases hs <;> (
            obtain ⟨hNeBS1, _⟩ := ht1.ptr_inv_of_ptr
            exact absurd rfl hNeBS1)
        | ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1 =>
          cases hr2 with
          | field _ | tuple _ | construct _ _ _ => simp at happ
          | byteList hs _ =>
            cases hs <;> (
              obtain ⟨hNeBS2, _⟩ := ht2.ptr_inv_of_ptr
              exact absurd rfl hNeBS2)
          | ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2 =>
            obtain ⟨htyEq, _, _, eqB, rfl, heqImp⟩ := happ
            subst htyEq
            have htyOrigEq := rewriteCoreTy_inj d hno1 hno2 (hty1.symm.trans hty2)
            subst htyOrigEq
            have ha1Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR1).1
            have ha2Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR2).1
            refine ⟨.field (if eqB then 1 else 0), hOrig',
              .builtin evArgsO ⟨rfl, ha1Lt, ha2Lt, eqB, rfl, fun heqT => ?_⟩,
              extOpt, extOrig, .field _, .noD rfl (.field _), hsh'⟩
            exact StreamValRel.heapValueEq
              (.ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1)
              (.ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2)
              (heqImp heqT)
      · simp at hTy


end DepthPreservingBackward

end IxCC.AiurBackend.StreamElimBridge
