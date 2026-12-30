import IxCCAiur.StreamElimStageBFwdA
import IxCCAiur.StreamElimStageBFwdB
import IxCCAiur.StreamElimStageBFwdC
import IxCCAiur.StreamElimStageBFwdD
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace IxCC.AiurBackend.StreamElimStageBBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open IxCC.AiurBackend
open IxCC.AiurBackend.StreamElimBridge
open IxCC.AiurBackend.StreamElimStageB
open IxCC.AiurBackend.CompressionIntrinsics
open IxCC.AiurBackend.WitnessIO
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.BigNatLower (BigNatPlan)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (rewriteCoreTy coreTyNoByteStream rewriteCoreTy_inj StreamValRel ConstantSafeForByteList)
open IxCC.AiurBackend.SourceForward (HeapValRel EnvRel)
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.Backward
open IxCC.Fir
open IxCC.Fir.Shape
open Aiur
open Aiur.Generic
open Aiur.Generic.SourceSemantics
open Blake3Spec


open private qualified_ne_of_ne_ab find?_eq_some_of_mem_nodup_ab absTyOfLower_named_of_any_ab qualifyName_eq_qualified_of_noColon_ab from IxCCAiur.StreamElimStageBSub
open private evalExprN_var_eq_ab_prep evalExprN_let_inv_ab_prep evalExprN_construct_inv_ab_prep evalExprN_array8_vars_inv_ab_prep from IxCCAiur.StreamElimStageBFwdPrep
open private bound_call_stageB_digestToStream_ab bound_call_stageB_prependDigest_ab bound_call_stageB_writeU32Le_ab bound_call_stageB_readAddr32_ab from IxCCAiur.StreamElimStageBFwdA
open private bound_call_stageB_readTag0_ab bound_call_stageB_readTag2_ab bound_call_stageB_readTag4_ab from IxCCAiur.StreamElimStageBFwdB
open private bound_call_stageB_readBytesSlice_ab from IxCCAiur.StreamElimStageBFwdC
open private bound_call_stageB_skipBytesN_ab from IxCCAiur.StreamElimStageBFwdD

/-! ### 4.5 Forward Stage B Wrappers, `bound_call_stageB_spec`, & `streamWorldBridgeN_of_virtualOrigWorldAB` -/

section StageBForwardBridge

variable {F : Type} [Field F] [DecidableEq F]


private theorem evalExprN_var_eq_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hf : loc.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExprN w d [] loc (.var nm) h r h') :
    h = h' ∧ v = r :=
  evalExprN_var_eq_ab_prep hf ev

private theorem evalExprN_let_inv_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {pat : Aiur.Generic.Pattern F} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.letValue pat e body) h r h') :
    ∃ v1 h1 binds, EvalExprN w d [] loc e h v1 h1 ∧
      w.matchPattern [] h1 pat v1 = .ok (some binds) ∧
      EvalExprN w d [] (binds ++ loc) body h1 r h' :=
  evalExprN_let_inv_ab_prep ev

private theorem evalExprN_construct_inv_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {ty ctor : String} {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN w d [] loc (.construct ty (some []) ctor es) h r h') :
    ∃ vs, EvalArgsN w d [] loc es h vs h' ∧ r = .construct ty ctor vs :=
  evalExprN_construct_inv_ab_prep ev

private theorem evalExprN_array8_vars_inv_ab {w : World F} {d : Nat} {loc : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F}
    {h h' : Heap F} {r : SourceValue F}
    (h0 : loc.find? (·.1 == n0) = some (n0, v0))
    (h1 : loc.find? (·.1 == n1) = some (n1, v1))
    (h2 : loc.find? (·.1 == n2) = some (n2, v2))
    (h3 : loc.find? (·.1 == n3) = some (n3, v3))
    (h4 : loc.find? (·.1 == n4) = some (n4, v4))
    (h5 : loc.find? (·.1 == n5) = some (n5, v5))
    (h6 : loc.find? (·.1 == n6) = some (n6, v6))
    (h7 : loc.find? (·.1 == n7) = some (n7, v7))
    (ev : EvalExprN w d [] loc
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7]) h r h') :
    h' = h ∧ r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] :=
  evalExprN_array8_vars_inv_ab_prep h0 h1 h2 h3 h4 h5 h6 h7 ev

/-! #### Unified Stage B `bound_call` Discharge (`bound_call_stageB_spec`) -/

set_option maxHeartbeats 800000 in
/-- **Unified Forward Stage B `bound_call` Theorem (`bound_call_stageB_spec`):**
discharges all 9 Stage B stream-typed bindings (`digest_to_stream`, `prepend_digest`,
`write_u32_le`, `read_tag0`, `read_tag2`, `read_tag4`, `read_addr32`, `read_bytes_slice`,
`skip_bytes_n` — both canonical and adapted monomorphic result structs) at exact depth
`dOrig = dOpt` (`+0` depth slack, `+0` ROM slack). -/
theorem bound_call_stageB_spec (fc : FieldCompatible F)
    {s : Generic.Source F} {wOpt wOrig : World F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn}
    {d : DataByteListDesc} {closed boundNames : List String}
    {f13Spec? : Option F13StageASpec} {sp : StageBSpec} {f : Fn}
    (hNdOrig : (lpOrig.program.functions.map (·.name)).Nodup)
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    (hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true)
    (hTypedOrig : wOrig.typed = s.world.typed)
    (hHasRun : ∀ g ∈ fnsRun, WorldHasFn wOpt (qualified g.name) (g.params.map Prod.fst) (qualifyExprF F g.body))
    (hPrepOrig : ∀ args, args.length = sp.params.length →
      wOrig.prepare (qualified sp.fnName) args = .ok ([], sp.params.zip args, sp.virtualOrigBodyF d))
    (hU8Orig : U8FromFieldSpec wOrig)
    (hVCOrig : VCodecWorld wOrig d)
    (hBytesC : sp.kind.needsBytesPrim = true → BytesPrimSpec.BytesPrimContracts wOpt)
    (hCodecW : sp.kind.needsCodecPrim = true → CodecPrimSpec.CodecPrimWorld wOpt)
    (hCodecC : sp.kind.needsCodecPrim = true → CodecPrimSpec.CodecPrimContracts wOpt)
    (hHF : sp.kind.needsCodecPrim = true → CodecHelperHeapFree wOpt wOrig)
    (hSpChk : checkStageBSpec lpOrig fnsRun d boundNames f13Spec? sp = true)
    (hfMem : f ∈ lpOrig.program.functions)
    (hFnEq : f.name = sp.fnName)
    {d' : Nat} {argsOpt argsOrig : List (SourceValue F)}
    {hOpt hOpt' hOrig : Heap F} {rOpt : SourceValue F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy2 d lpOrig.program.enums closed hOpt)
      (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) argsOpt)
    (hsh : ShadowHeap d hOpt hOrig)
    (evOpt : EvalFnN wOpt d' (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFnN wOrig d' (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy2 d lpOrig.program.enums closed hOpt'
        (absTyOfLower lpOrig.program.enums f.result) rOpt ∧
      ShadowHeap d hOpt' hOrig' := by
  unfold checkStageBSpec at hSpChk
  simp only [Bool.and_eq_true] at hSpChk
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hOrigMatch⟩, hRunMatch⟩ := hSpChk
  have hFindOrig : lpOrig.program.functions.find? (·.name == sp.fnName) = some f := by
    rw [← hFnEq]; exact find?_eq_some_of_mem_nodup_ab (key := (·.name)) hNdOrig hfMem
  rw [hFindOrig] at hOrigMatch
  cases hFindRun : fnsRun.find? (·.name == sp.fnName) with
  | none => rw [hFindRun] at hRunMatch; cases hRunMatch
  | some fRun =>
    rw [hFindRun] at hRunMatch
    cases hExp : sp.expectedRunBody with
    | none => rw [hExp] at hRunMatch; cases hRunMatch
    | some expBody =>
      rw [hExp] at hRunMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hRunMatch
      obtain ⟨hRunPs, hRunBody⟩ := hRunMatch
      have hRunMem : fRun ∈ fnsRun := List.mem_of_find?_eq_some hFindRun
      have hRunNm : fRun.name = sp.fnName := beq_iff_eq.mp (by simpa using List.find?_some hFindRun)
      have hwfRun : WorldHasFn wOpt (qualified sp.fnName) sp.params (qualifyExprF F expBody) := by
        have h := hHasRun fRun hRunMem
        rwa [hRunNm, hRunPs, hRunBody] at h
      rw [hFnEq] at evOpt ⊢
      obtain ⟨_, evRunBody⟩ := Backward.evalFnN_plain_inv hwfRun
        (by
          -- Every expectedRunBody is plain; we extract via evalFnN_inv directly below if needed
          rw [isPlainExpr_qualifyExprF]
          rcases sp with ⟨fnNm, ps, kind⟩
          dsimp only [StageBSpec.expectedRunBody] at hExp
          cases kind with
          | digestToStream dw =>
            rcases dw with ⟨en, ct, bx⟩
            rcases ps with _ | ⟨dNm, _ | _⟩ <;> simp at hExp
            subst hExp; cases bx <;> simp [stageBUnpackDigestE, matchE, callE, vE,
              isPlainExpr, isPlainList, isPlainArms, List.map, List.range_succ, List.range_zero]
          | prependDigest dw =>
            rcases dw with ⟨en, ct, bx⟩
            rcases ps with _ | ⟨dNm, _ | ⟨tNm, _ | _⟩⟩ <;> simp at hExp
            subst hExp; cases bx <;> simp [stageBUnpackDigestE, matchE, callE, vE,
              isPlainExpr, isPlainList, isPlainArms, List.map, List.range_succ, List.range_zero]
          | writeU32Le =>
            rcases ps with _ | ⟨wNm, _ | ⟨tNm, _ | _⟩⟩ <;> simp at hExp
            subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
          | readTag0 td? =>
            rcases ps with _ | ⟨sNm, _ | _⟩ <;> try (simp at hExp; done)
            cases td? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some td =>
              rcases td with ⟨en, mk, hasF, okK, spT⟩
              simp at hExp; subst hExp
              cases spT <;> cases hasF <;> cases okK <;>
                simp [stageBTagContE, stageBWrapBoolE, letE, matchE, callE, vE, litE,
                  isPlainExpr, isPlainList, isPlainArms]
          | readTag2 td? | readTag4 td? =>
            rcases ps with _ | ⟨sNm, _ | _⟩ <;> try (simp at hExp; done)
            cases td? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some td =>
              rcases td with ⟨en, mk, hasF, okK, spT⟩
              cases hasF <;> simp at hExp
              subst hExp
              cases spT <;> cases okK <;>
                simp [stageBTagContE, stageBWrapBoolE, letE, matchE, callE, vE,
                  isPlainExpr, isPlainList, isPlainArms]
          | readAddr32 ad? =>
            rcases ps with _ | ⟨sNm, _ | _⟩ <;> try (simp at hExp; done)
            cases ad? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some ad =>
              rcases ad with ⟨en, mk, okK, wK⟩
              simp at hExp; subst hExp
              cases okK <;> cases wK <;>
                simp [stageBWrapBoolE, stageBWrapWords8E, letE, matchE, callE, vE,
                  isPlainExpr, isPlainList, isPlainArms]
          | readBytesSlice bd? =>
            rcases ps with _ | ⟨nNm, _ | ⟨sNm, _ | _⟩⟩ <;> try (simp at hExp; done)
            cases bd? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some bd =>
              rcases bd with ⟨en, mk, okK⟩
              simp at hExp; subst hExp
              cases okK <;>
                simp [stageBWrapBoolE, letE, matchE, callE, vE, isPlainExpr, isPlainList, isPlainArms]
          | skipBytesN sd? =>
            rcases ps with _ | ⟨nNm, _ | ⟨sNm, _ | _⟩⟩ <;> try (simp at hExp; done)
            cases sd? with
            | none => simp at hExp; subst hExp; simp [callE, vE, isPlainExpr, isPlainList]
            | some sd =>
              rcases sd with ⟨en, mk, okK⟩
              simp at hExp; subst hExp
              cases okK <;>
                simp [stageBWrapBoolE, letE, matchE, callE, vE, isPlainExpr, isPlainList, isPlainArms])
        evOpt
      rcases sp with ⟨fnNm, ps, kind⟩
      cases kind with
      | digestToStream dw => exact bound_call_stageB_digestToStream_ab hEnAnyD hTypedOrig hPrepOrig hU8Orig hBytesC hOrigMatch hExp hRelArgs hTyArgs hsh evRunBody
      | prependDigest dw => exact bound_call_stageB_prependDigest_ab hEnAnyD hTypedOrig hPrepOrig hU8Orig hBytesC hOrigMatch hExp hRelArgs hTyArgs hsh evRunBody
      | writeU32Le => exact bound_call_stageB_writeU32Le_ab hEnAnyD hTypedOrig hPrepOrig hU8Orig hCodecC hOrigMatch hExp hRelArgs hTyArgs hsh evRunBody
      | readTag0 td? => exact bound_call_stageB_readTag0_ab fc hNeCtor hEnAnyD hPrepOrig hU8Orig hVCOrig hCodecW hCodecC hHF hOrigMatch hExp hRelArgs hTyArgs hsh evRunBody
      | readTag2 td? => exact bound_call_stageB_readTag2_ab fc hNeCtor hEnAnyD hPrepOrig hU8Orig hVCOrig hCodecW hCodecC hHF hOrigMatch hExp hRelArgs hTyArgs hsh evRunBody
      | readTag4 td? => exact bound_call_stageB_readTag4_ab fc hNeCtor hEnAnyD hPrepOrig hU8Orig hVCOrig hCodecW hCodecC hHF hOrigMatch hExp hRelArgs hTyArgs hsh evRunBody
      | readAddr32 ad? => exact bound_call_stageB_readAddr32_ab fc hNeCtor hEnAnyD hPrepOrig hU8Orig hVCOrig hCodecW hCodecC hOrigMatch hExp hRelArgs hTyArgs hsh evRunBody
      | readBytesSlice bd? => exact bound_call_stageB_readBytesSlice_ab fc hNeCtor hEnAnyD hPrepOrig hVCOrig hCodecW hOrigMatch hExp hRelArgs hTyArgs hsh evRunBody
      | skipBytesN sd? => exact bound_call_stageB_skipBytesN_ab fc hNeCtor hEnAnyD hPrepOrig hVCOrig hCodecW hOrigMatch hExp hRelArgs hTyArgs hsh evRunBody

/-! #### Main Stage A × Stage B `StreamWorldBridgeN` Constructor -/

omit [Field F] [DecidableEq F] in
private theorem isProgQName_false_of_not_isProgQualified_ab {nm : String}
    (h : !isProgQualified nm = true) : InlineFuseProof.isProgQName nm = false := by
  cases hq : InlineFuseProof.isProgQName nm with
  | false => rfl
  | true =>
    have hEq : isProgQualified nm = true := by
      unfold isProgQualified
      unfold InlineFuseProof.isProgQName at hq
      simpa [moduleName, String.toList_append] using hq
    rw [hEq] at h; cases h

omit [Field F] [DecidableEq F] in
private theorem qualifyName_ne_of_safe_ab {d : DataByteListDesc} {nm : String}
    (hneD : nm ≠ d.enumName) (hneQ : nm ≠ qualified d.enumName)
    (hNoDol : nm.toList.contains '$' = false) :
    qualifyName nm ≠ qualified d.enumName ∧ qualifyName nm ≠ Blake3Spec.byteStreamEnum := by
  unfold qualifyName
  split
  · refine ⟨hneQ, ?_⟩
    intro heq
    have h1 := congrArg (fun s => s.toList.head?) heq
    simp only [Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol] at h1
    have hmem : '$' ∈ nm.toList := by
      cases hnm : nm.toList with
      | nil => simp [hnm] at h1
      | cons c cs =>
        simp [hnm] at h1
        exact h1 ▸ List.mem_cons_self
    have hdol : nm.toList.contains '$' = true := List.contains_iff_mem.mpr hmem
    rw [hNoDol] at hdol; cases hdol
  · refine ⟨qualified_ne_of_ne_ab hneD, ?_⟩
    intro heq
    have h1 := congrArg (fun s => s.toList.head?) heq
    simp [qualified, moduleName, Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol,
      String.toList_append, String.toList_ofList] at h1

/-- **Main Stage A × Stage B `StreamWorldBridgeN` Constructor
(`streamWorldBridgeN_of_virtualOrigWorldAB`):**
constructs `StreamWorldBridgeN lpOrig.program d closed boundNames extSet wOpt wOrigAB` directly
from `checkStreamElimStageABBridge = true`, `checkLibNoProgCallsExcept`, `IxVMIOWorld wOpt`,
`Blake3LibraryWorld s.world`, and the rewritten unbound-function inclusion `hRunSubStream`
(handling all 9 Stage B stream-typed bindings + `f13` + all 21 `D`-free `kp`/`bp` bindings with
exact `dOrig = dOpt` and `+0` ROM slack!). -/
theorem streamWorldBridgeN_of_virtualOrigWorldAB (fc : FieldCompatible F)
    {skip : List String} {s : Generic.Source F}
    {lpOrig : LoweredProgram} {fnsRun : List Fn} {d : DataByteListDesc}
    {boundNames closed extSet subNames : List String}
    {cert : List (String × RetSafety)} {f13Spec? : Option F13StageASpec}
    {stageBSpecs : List StageBSpec}
    (hStageAB : checkStreamElimStageABBridge s skip lpOrig fnsRun d
      boundNames closed extSet subNames cert f13Spec? stageBSpecs = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hixOpt : IxVMIOWorld (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun))
    (hb3S : Blake3Spec.Blake3LibraryWorld s.world)
    (hRunSubStream : ∀ f ∈ lpOrig.program.functions, f.name ∉ boundNames →
      rewriteByteListFn d f ∈ fnsRun) :
    StreamWorldBridgeN lpOrig.program d closed boundNames extSet
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      (virtualOrigWorldAB
        (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        lpOrig d boundNames f13Spec? stageBSpecs) := by
  set wOpt := InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun
  set wOrig := virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs
  unfold checkStreamElimStageABBridge at hStageAB
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hStageAB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hElig, hClosed⟩, hNdOrig⟩, hNdRun⟩, hNdSB⟩, hOrigNames⟩, _hRunNoVC⟩,
    hHintsB⟩, hExtSafeB⟩, hCertChk⟩, hSubClosed⟩, hNonSpec⟩, hF13Chk⟩, hSBChk⟩,
    hU8Map⟩, hSkipU8⟩, hBytesWChk⟩, hCodecWChk⟩, hSkipSBChk⟩ := hStageAB
  have hNoTS : ∀ f ∈ lpOrig.program.functions, f.name ≠ virtualToStream64Name d := fun f hf => by
    have h := List.all_eq_true.mp hOrigNames f hf
    simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1
  have hNoVC : ∀ f ∈ lpOrig.program.functions, (vCodecLocalNames d).contains f.name = false := fun f hf => by
    have h := List.all_eq_true.mp hOrigNames f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
  have hF13Parts : ∀ spec, f13Spec? = some spec →
      checkF13StageA lpOrig fnsRun d closed boundNames cert spec = true ∧
      (vCodecLocalNames d).contains spec.fnName = false := by
    intro spec hsp; rw [hsp] at hF13Chk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hF13Chk; exact hF13Chk
  have hF13InBound : ∀ spec, f13Spec? = some spec → spec.fnName ∈ boundNames := by
    intro spec hsp
    have h1 := (hF13Parts spec hsp).1
    unfold checkF13StageA at h1; simp only [Bool.and_eq_true] at h1
    exact List.contains_iff_mem.mp h1.1.1.1.1.1.1.1
  have hSBInBound : ∀ sp ∈ stageBSpecs, sp.fnName ∈ boundNames := by
    intro sp hsp
    have h := List.all_eq_true.mp hSBChk sp hsp
    unfold checkStageBSpec at h; simp only [Bool.and_eq_true] at h
    exact List.contains_iff_mem.mp h.1.1.1.1.1
  have hAgree : WorldRelAgreeOn wOpt wOrig (subworldPred subNames) :=
    worldRelAgreeOn_wOpt_virtualOrigWorldAB hlib hSubClosed
  have hHasRun := InlineFuseProof.overlayWorld_hasFns
    (InlineFuseDriverBridge.stripProgAndSkipWorld skip s.world) hNdRun
  have hNeCtor : d.nilCtor ≠ d.consCtor := by
    have hE := hElig; simp only [canElimByteList, Bool.and_eq_true, bne_iff_ne] at hE
    exact hE.1.1.1.1.1.1.1.1.2
  have hEnAnyD : lpOrig.program.enums.any (·.name == d.enumName) = true := by
    have hE := hElig; simp only [canElimByteList, Bool.and_eq_true] at hE
    have hDesc := hE.1.1.1.1.1.1.1.1.1.1
    unfold findDataByteListDesc at hDesc; dsimp only at hDesc
    cases hEn : lpOrig.program.enums.find? (·.name == d.enumName) with
    | none => rw [hEn] at hDesc; simp at hDesc
    | some ed =>
      exact List.any_eq_true.mpr ⟨ed, List.mem_of_find?_eq_some hEn, by simpa using List.find?_some hEn⟩
  have hU8Orig : U8FromFieldSpec wOrig :=
    u8FromFieldSpec_virtualOrigWorldAB hSkipU8 hU8Map hlib hSubClosed hb3S
  have hVCOrig : VCodecWorld wOrig d :=
    vCodecWorld_virtualOrigWorldAB wOpt lpOrig d boundNames f13Spec? stageBSpecs
      (fun spec hsp => (hF13Parts spec hsp).2)
  have hTypedOrig : wOrig.typed = s.world.typed := by
    exact ((sameAuxWorld_virtualOrigWorldAB _ _ _ _ _ _).trans
      (InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun)).typed_eq
  refine
    { elig := hElig
      enumClosed := hClosed
      hintsFieldOnly := fun f hf hUnb => by
        have h := List.all_eq_true.mp hHintsB f hf
        rcases (Bool.or_eq_true _ _).mp h with hc | hh
        · exact False.elim (hUnb (List.contains_iff_mem.mp hc))
        · exact hh
      ixvm := hixOpt
      progOpt := fun f hf hUnb => by
        have hMem := hRunSubStream f hf hUnb
        have hwf : WorldHasFn wOpt (qualified (rewriteByteListFn d f).name)
            ((rewriteByteListFn d f).params.map Prod.fst)
            (qualifyExprF F (rewriteByteListFn d f).body) := hHasRun (rewriteByteListFn d f) hMem
        have hNmEq : (rewriteByteListFn d f).name = f.name := rfl
        have hPsEq : (rewriteByteListFn d f).params.map Prod.fst = f.params.map Prod.fst := by
          simp [rewriteByteListFn]
        simpa only [hNmEq, hPsEq] using hwf
      progOrig := fun f hf hUnb _ _ _ argsOrig hRelArgs hTyArgs => by
        have hlen : argsOrig.length = f.params.length := by
          have h1 := hRelArgs.length_eq
          have h2 := hTyArgs.length_eq
          have h3 : (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)).length = f.params.length := by
            let rec aux : ∀ xs : List Lower.Ty, (absTyOfLowerList lpOrig.program.enums xs).length = xs.length
              | [] => rfl
              | _ :: rest => congrArg Nat.succ (aux rest)
            rw [aux, List.length_map]
          omega
        exact virtualOrigWorldAB_prepare_unbound wOpt lpOrig d boundNames f13Spec? stageBSpecs
          hNdOrig hNoTS hNoVC hF13InBound hSBInBound hf hUnb hlen
      bound_call := ?_
      hint_typed := ?_
      ext_call := ?_ }
  · intro f hf hBound d' argsOpt argsOrig hOpt hOpt' hOrig rOpt hRelArgs hTyArgs hsh evOpt
    by_cases hIsF13 : ∃ spec, f13Spec? = some spec ∧ f.name = spec.fnName
    · obtain ⟨spec, hsp, hfnEq⟩ := hIsF13
      have hF13 := (hF13Parts spec hsp).1
      unfold checkF13StageA at hF13
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hF13
      obtain ⟨⟨⟨⟨⟨⟨⟨_, hneTS⟩, hOutNeD⟩, hNoColOut⟩, hOutNoDol⟩, hPackSafe⟩, hOrigMatch⟩, hRunMatch⟩ := hF13
      have hFindOrig : lpOrig.program.functions.find? (·.name == spec.fnName) = some f := by
        rw [← hfnEq]; exact find?_eq_some_of_mem_nodup_ab (key := (·.name)) hNdOrig hf
      rw [hFindOrig] at hOrigMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hOrigMatch
      obtain ⟨hParamsEq, hResNoD⟩ := hOrigMatch
      cases hFindRun : fnsRun.find? (·.name == spec.fnName) with
      | none => rw [hFindRun] at hRunMatch; cases hRunMatch
      | some fRun =>
        rw [hFindRun] at hRunMatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hRunMatch
        obtain ⟨hRunPs, hRunBody⟩ := hRunMatch
        have hRunMem : fRun ∈ fnsRun := List.mem_of_find?_eq_some hFindRun
        have hRunNm : fRun.name = spec.fnName := beq_iff_eq.mp (by simpa using List.find?_some hFindRun)
        have hwfOpt : WorldHasFn wOpt (qualified spec.fnName) [spec.argNm]
            (.letValue (.bind "_b3_ws")
              (.call "Blake3::pack_digest" (some [])
                [.call "Blake3::hash" (some []) [.var spec.argNm]])
              (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws"))) := by
          have hwf0 := hHasRun fRun hRunMem
          rw [hRunNm, hRunPs, hRunBody] at hwf0
          have hBodyQ : qualifyExprF F (letE "_b3_ws"
                (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE spec.argNm]])
                (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")) =
              .letValue (.bind "_b3_ws")
                (.call "Blake3::pack_digest" (some [])
                  [.call "Blake3::hash" (some []) [.var spec.argNm]])
                (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr spec.dOut "_b3_ws")) := by
            have hq1 : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := by decide
            have hq2 : qualifyName "Blake3::hash" = "Blake3::hash" := by decide
            simp [letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Pattern.map,
              Aiur.Generic.Expr.map, hq1, hq2]
          dsimp only [wOpt]
          rw [InlineFuseDriverBridge.unfusedWorldExcept]
          simpa only [hBodyQ] using hwf0
        rw [hParamsEq] at hTyArgs
        simp only [List.map_cons, List.map_nil, absTyOfLowerList,
          absTyOfLower_named_of_any_ab hEnAnyD] at hTyArgs
        cases hTyArgs with | cons hTy0 hTyRest =>
        cases hTyRest
        cases hRelArgs with | cons hRel0 hRelRest =>
        cases hRelRest
        rw [hfnEq] at evOpt ⊢
        have hQNeOut : qualified spec.dOut.enumName ≠ qualified d.enumName ∧
            qualified spec.dOut.enumName ≠ Blake3Spec.byteStreamEnum := by
          have hneQ : spec.dOut.enumName ≠ qualified d.enumName := by
            intro h; have hcol := congrArg (fun s => hasDoubleColon s.toList) h
            have hQCol : hasDoubleColon (qualified d.enumName).toList = true := by
              simp [qualified, moduleName, String.toList_append, hasDoubleColon]
            rw [hNoColOut, hQCol] at hcol; cases hcol
          have h := qualifyName_ne_of_safe_ab hOutNeD hneQ hOutNoDol
          simpa [qualifyName_eq_qualified_of_noColon_ab hNoColOut] using h
        have hPackNoD : ∀ dP v h r h',
            EvalFnN wOpt dP "Blake3::pack_digest" [v] h r h' → ValNoStreamOrD d h' r := by
          intro dP v h r h' evP
          have hRet := evalFnN_ret_shape_unfusedWorldExcept (skip := skip) hCertChk dP evP
          unfold retCertUncondSafe at hPackSafe
          cases hlu : cert.lookup "Blake3::pack_digest" with
          | none => rw [hlu] at hPackSafe; cases hPackSafe
          | some rs =>
            rw [hlu] at hPackSafe
            cases rs with
            | none | cond => cases hPackSafe
            | uncond sh => exact (hRet.1 sh (Or.inl hlu)).toNoStreamOrD hPackSafe
            | both sh => exact (hRet.1 sh (Or.inr hlu)).toNoStreamOrD hPackSafe
        obtain ⟨rOrig, hOrig', extOpt, extOrig, hRelR, hTyR, hsh', evOrig⟩ :=
          bound_call_blake3_hash_words hNeCtor hNoColOut hQNeOut.1 hQNeOut.2 hResNoD hwfOpt
            (fun v => by
              rw [hsp]
              exact virtualOrigWorldAB_prepare_f13 wOpt lpOrig d boundNames spec stageBSpecs hneTS v)
            (fun v => virtualOrigWorldAB_prepare_toStream64 wOpt lpOrig d boundNames f13Spec? stageBSpecs v)
            (blake3LibraryWorld_unfusedWorldExcept hlib hb3S)
            hU8Orig hAgree (Or.inl (by decide)) (Or.inl (by decide)) hPackNoD hRel0 hTy0 hsh evOpt
        exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hRelR, hTyR, hsh'⟩
    · by_cases hIsSB : ∃ sp ∈ stageBSpecs, f.name = sp.fnName
      · obtain ⟨sp, hspMem, hfnEq⟩ := hIsSB
        have hSpChk := List.all_eq_true.mp hSBChk sp hspMem
        have hSpParts := hSpChk
        unfold checkStageBSpec at hSpParts
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSpParts
        obtain ⟨⟨⟨⟨⟨_, hneTS⟩, hNoVCSp⟩, hneF13⟩, _⟩, _⟩ := hSpParts
        have hneF13' : ∀ f13, f13Spec? = some f13 → sp.fnName ≠ f13.fnName := by
          intro f13 hf13; rw [hf13] at hneF13; exact bne_iff_ne.mp hneF13
        have hSkipSB : checkSkipNoStageBLib skip = true := by
          cases hEmp : stageBSpecs.isEmpty with
          | true =>
            have : stageBSpecs = [] := List.isEmpty_iff.mp hEmp
            subst this; cases hspMem
          | false => rw [hEmp] at hSkipSBChk; simpa using hSkipSBChk
        have hBytesC : sp.kind.needsBytesPrim = true → BytesPrimSpec.BytesPrimContracts wOpt := by
          intro hNeeds
          have hAny : stageBSpecs.any (fun s => s.kind.needsBytesPrim) = true :=
            List.any_eq_true.mpr ⟨sp, hspMem, hNeeds⟩
          rw [hAny] at hBytesWChk; simp only [↓reduceIte] at hBytesWChk
          exact bytesPrimContracts_unfusedWorldExcept hlib
            (BytesPrimSpec.BytesPrimContracts.ofCheck fc hBytesWChk)
        have hCodecChk : sp.kind.needsCodecPrim = true → CodecPrimSpec.checkCodecPrimWorld s = true := by
          intro hNeeds
          have hAny : stageBSpecs.any (fun s => s.kind.needsCodecPrim) = true :=
            List.any_eq_true.mpr ⟨sp, hspMem, hNeeds⟩
          rw [hAny] at hCodecWChk; simpa using hCodecWChk
        exact bound_call_stageB_spec fc hNdOrig hNeCtor hEnAnyD hTypedOrig hHasRun
          (fun args hlen => virtualOrigWorldAB_prepare_stageB wOpt lpOrig d boundNames f13Spec?
            stageBSpecs hNdSB hspMem hneTS hNoVCSp hneF13' hlen)
          hU8Orig hVCOrig hBytesC
          (fun hN => codecPrimWorld_unfusedWorldExcept hlib (CodecPrimSpec.codecPrimWorld_of_check (hCodecChk hN)))
          (fun hN => codecPrimContracts_unfusedWorldExcept fc hlib (hCodecChk hN))
          (fun hN => codecHelperHeapFree_wOpt_wOrigAB hSkipSB (hCodecChk hN))
          hSpChk hf hfnEq hRelArgs hTyArgs hsh evOpt
      · have hCond := List.all_eq_true.mp hNonSpec f hf
        have hBCont : boundNames.contains f.name = true := List.contains_iff_mem.mpr hBound
        have hNotSB : stageBSpecs.any (·.fnName == f.name) = false := by
          cases ha : stageBSpecs.any (·.fnName == f.name) with
          | false => rfl
          | true =>
            obtain ⟨sp, hsp, heq⟩ := List.any_eq_true.mp ha
            exact False.elim (hIsSB ⟨sp, hsp, (beq_iff_eq.mp heq).symm⟩)
        have hCondParts :
            absTyNoDClosedList d closed (absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) = true ∧
            absTyNoDClosed d closed (absTyOfLower lpOrig.program.enums f.result) = true ∧
            subNames.contains (qualified f.name) = true ∧
            retCertGuaranteesNoD cert (qualified f.name) = true := by
          cases hsp : f13Spec? with
          | none =>
            rw [hsp] at hCond
            simp only [hBCont, hNotSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hCond
            exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
          | some spec =>
            rw [hsp] at hCond
            have hne : f.name ≠ spec.fnName := fun heq => hIsF13 ⟨spec, hsp, heq⟩
            simp only [hBCont, beq_eq_false_iff_ne.mpr hne, hNotSB, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, Bool.and_eq_true] at hCond
            exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
        obtain ⟨hParamsNoD, hResNoD, hSubF, hCertF⟩ := hCondParts
        have hArgsNoD : ∀ a ∈ argsOpt, ValNoStreamOrD d hOpt a := by
          have aux : ∀ {ts : List ByteListAbsTy} {vs : List (SourceValue F)},
              absTyNoDClosedList d closed ts = true →
              List.Forall₂ (ValHasAbsTy2 d lpOrig.program.enums closed hOpt) ts vs →
              ∀ v ∈ vs, ValNoStreamOrD d hOpt v := by
            intro ts vs hts hfl
            induction hfl with
            | nil => intro _ hm; cases hm
            | cons hd _ ih =>
              simp only [absTyNoDClosedList, Bool.and_eq_true] at hts
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hd.valNoStreamOrD_of_absTyNoD hClosed hts.1
              · exact ih hts.2 v hv'
          exact aux hParamsNoD hTyArgs
        have hHVRArgs : List.Forall₂ (HeapValRel hOpt hOrig) argsOpt argsOrig := by
          clear evOpt hTyArgs
          induction hRelArgs with
          | nil => exact .nil
          | cons hd _ ih =>
            exact .cons (StreamValRel.toHeapValRel_of_noStreamOrD hd (hArgsNoD _ List.mem_cons_self))
              (ih fun a ha => hArgsNoD a (List.mem_cons_of_mem _ ha))
        obtain ⟨rOrig, hOrig', extOpt, extOrig, hvrR, hsh', evOrig⟩ :=
          evalFnN_rel_shadow hAgree d' (Or.inr hSubF) hHVRArgs hsh evOpt
        have hResNoDVal : ValNoStreamOrD d hOpt' rOpt :=
          evalFnN_ret_valNoStreamOrD_unfusedWorldExcept hCertChk hArgsNoD hCertF evOpt
        exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig,
          HeapValRel.toStreamValRel_of_noStreamOrD hvrR hResNoDVal,
          .noD hResNoD hResNoDVal, hsh'⟩
  · intro t c _ hfo hty
    refine ⟨hty, ?_, ?_⟩
    · have hauxW := InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
      have htyS : s.world.typed (Lower.qualifyTy t).toCore c = true := hauxW.typed_eq ▸ hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at htyS
      exact constantSafeForByteList_of_coreTyFieldOnly (htyS.1 ▸ hfo)
    · have hauxW := InlineFuseDriverBridge.sameAuxWorld_unfusedWorldExcept skip s.world fnsRun
      have htyS : s.world.typed (Lower.qualifyTy t).toCore c = true := hauxW.typed_eq ▸ hty
      simp only [Source.world, sourceWorld, Generic.hasType, Bool.and_eq_true,
        decide_eq_true_eq] at htyS
      exact .noD (absTyNoDClosed_of_coreTyFieldOnly hfo)
        (ValNoStreamOrD.of_constantSafe (constantSafeForByteList_of_coreTyFieldOnly (htyS.1 ▸ hfo)))
  · intro d' fnName argsOpt argsOrig hOpt hOpt' hOrig rOpt _ _ hNotProg hNmExt hNoDArgs hHVRArgs hsh evOpt
    have hnp : InlineFuseProof.isProgQName fnName = false :=
      isProgQName_false_of_not_isProgQualified_ab hNotProg
    obtain ⟨rOrig, hOrig', extOpt, extOrig, hvrR, hsh', evOrig⟩ :=
      evalFnN_rel_shadow hAgree d' (Or.inl hnp) hHVRArgs hsh evOpt
    have hCertExt : retCertGuaranteesNoD cert fnName = true :=
      List.all_eq_true.mp hExtSafeB fnName hNmExt
    have hNoDRes : ValNoStreamOrD d hOpt' rOpt :=
      evalFnN_ret_valNoStreamOrD_unfusedWorldExcept hCertChk hNoDArgs hCertExt evOpt
    exact ⟨rOrig, hOrig', evOrig, extOpt, extOrig, hNoDRes, hvrR, hsh'⟩

end StageBForwardBridge


end IxCC.AiurBackend.StreamElimStageBBridge
