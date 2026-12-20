import IxVM_A_Refinement.Ordinary.Trace

/-! # Full Stage Trace Extraction for `check_modeled_block` and `check_family`

Unwinds `Obs.«KernelModeled::check_modeled_block».obs`, `Obs.«KernelModeled::check_family».obs`,
and every stage helper they invoke, preserving:
- exact `ObsFn Obs.W` derivations for every stage and sub-stage;
- exact call-list containment (`∀ cl ∈ csStage, cl ∈ cs`) and direct call membership;
- `Heap.Extends` chains between consecutive stages and from start to finish. -/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement.Obs

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 120000

private theorem heap_extends_append {h h' : Heap F} {xs : List SV}
    (heq : h' = h ++ xs) : Heap.Extends h h' := by
  subst heq
  exact ⟨xs, rfl⟩

/-! ## Section 1: `check_modeled_ctor_guards`, `peers_agree`, and `block_elim` -/

/-- Positivity branch of `KernelModeled::check_modeled_ctor_guards`:
when `isUnsafe = 0`, `check_modeled_positivity` is observed; otherwise it is skipped. -/
inductive CtorPositivityBranch (rc blockAddr cty np isUnsafe : SV) :
    Heap F → Heap F → List (Call F) → Prop where
  | safe {h h' r csPos}
      (hisSafe : isUnsafe = .field 0)
      (obsPos : ObsFn W "KernelModeled::check_modeled_positivity" [rc, cty, np, blockAddr] h r h' csPos)
      (ext : Heap.Extends h h') :
      CtorPositivityBranch rc blockAddr cty np isUnsafe h h'
        ({ name := "KernelModeled::check_modeled_positivity", args := [rc, cty, np, blockAddr], heap := h } :: csPos)
  | skipped {h}
      (hisUnsafe : isUnsafe ≠ .field 0) :
      CtorPositivityBranch rc blockAddr cty np isUnsafe h h []

theorem CtorPositivityBranch.heap_extends {rc blockAddr cty np isUnsafe : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (b : CtorPositivityBranch rc blockAddr cty np isUnsafe h h' cs) :
    Heap.Extends h h' := by
  cases b with
  | safe _ _ ext => exact ext
  | skipped _ => exact Heap.Extends.refl _

/-- Unwound trace of `KernelModeled::check_modeled_ctor_guards` preserving all per-constructor
sub-calls (`check_uniform_occs`, `check_param_agreement`, `check_field_universes`, and
`check_modeled_positivity`), call-list containment, and heap extensions. -/
inductive CtorGuardsTrace (rc blockAddr indIdx nctors members nl np indTy lvl0 isUnsafe : SV) :
    SV → Heap F → Heap F → List (Call F) → Prop where
  | done {cidx h}
      (hsub : Aiur.evalBinOp .sub nctors cidx = .ok (.field 0)) :
      CtorGuardsTrace rc blockAddr indIdx nctors members nl np indTy lvl0 isUnsafe cidx h h []
  | step {cidx diff ptr cty w1 w2 w3 w4 w5 w6 w7 rUnif rParam rUniv nextCidx
          h h₁ h₁' h₂ h₃ h₄ h₅ h' csCprj csUnif csParam csUniv csPos csRest cs}
      (hsub : Aiur.evalBinOp .sub nctors cidx = .ok diff)
      (hne : diff ≠ .field 0)
      (obsCprj : ObsFn W "Ingress::get_ci_cprj" [blockAddr, indIdx, cidx] h ptr h₁ csCprj)
      (ldCtor : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Ctor"
        [w1, cty, w2, w3, w4, w5, w6, w7]))
      (allocNil : h₁' = h₁ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (obsUnif : ObsFn W "KernelModeled::check_uniform_occs"
        [cty, members, nl, np, .field 0,
          .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₁.length] h₁' rUnif h₂ csUnif)
      (obsParam : ObsFn W "KernelCheck::check_param_agreement" [rc, indTy, cty, np] h₂ rParam h₃ csParam)
      (obsUniv : ObsFn W "KernelCheck::check_field_universes" [rc, cty, np, lvl0] h₃ rUniv h₄ csUniv)
      (posBranch : CtorPositivityBranch rc blockAddr cty np isUnsafe h₄ h₅ csPos)
      (hadd : Aiur.evalBinOp .add cidx (.field 1) = .ok nextCidx)
      (rest : CtorGuardsTrace rc blockAddr indIdx nctors members nl np indTy lvl0 isUnsafe nextCidx h₅ h' csRest)
      (subCprj : ∀ cl ∈ csCprj, cl ∈ cs)
      (callUnif : ({name := "KernelModeled::check_uniform_occs", args := [cty, members, nl, np, .field 0, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₁.length], heap := h₁'} : Call F) ∈ cs)
      (subUnif : ∀ cl ∈ csUnif, cl ∈ cs)
      (callParam : ({name := "KernelCheck::check_param_agreement", args := [rc, indTy, cty, np], heap := h₂} : Call F) ∈ cs)
      (subParam : ∀ cl ∈ csParam, cl ∈ cs)
      (callUniv : ({name := "KernelCheck::check_field_universes", args := [rc, cty, np, lvl0], heap := h₃} : Call F) ∈ cs)
      (subUniv : ∀ cl ∈ csUniv, cl ∈ cs)
      (subPos : ∀ cl ∈ csPos, cl ∈ cs)
      (subRest : ∀ cl ∈ csRest, cl ∈ cs)
      (ext₁ : Heap.Extends h h₁)
      (ext₁' : Heap.Extends h₁ h₁')
      (ext₂ : Heap.Extends h₁' h₂)
      (ext₃ : Heap.Extends h₂ h₃)
      (ext₄ : Heap.Extends h₃ h₄)
      (ext₅ : Heap.Extends h₄ h₅)
      (extEnd : Heap.Extends h₅ h') :
      CtorGuardsTrace rc blockAddr indIdx nctors members nl np indTy lvl0 isUnsafe cidx h h' cs

theorem CtorGuardsTrace.heap_extends {rc blockAddr indIdx nctors members nl np indTy lvl0 isUnsafe cidx : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (tr : CtorGuardsTrace rc blockAddr indIdx nctors members nl np indTy lvl0 isUnsafe cidx h h' cs) :
    Heap.Extends h h' := by
  match tr with
  | .done _ => exact Heap.Extends.refl _
  | .step (ext₁ := e1) (ext₁' := e1') (ext₂ := e2) (ext₃ := e3) (ext₄ := e4) (ext₅ := e5) (extEnd := eEnd) .. =>
    exact e1.trans (e1'.trans (e2.trans (e3.trans (e4.trans (e5.trans eEnd)))))

theorem extract_check_modeled_ctor_guards
    {rc blockAddr indIdx nctors cidx members nl np indTy lvl0 isUnsafe r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_modeled_ctor_guards"
      [rc, blockAddr, indIdx, nctors, cidx, members, nl, np, indTy, lvl0, isUnsafe] h r h' cs) :
    CtorGuardsTrace rc blockAddr indIdx nctors members nl np indTy lvl0 isUnsafe cidx h h' cs := by
  match «KernelModeled::check_modeled_ctor_guards».obs ev with
  | .n0 (op_mmyajoju := hsub) (he_nkrxsxon := hh) (hc_fvdjlccv := hcs) .. =>
    subst hh hcs
    exact .done hsub
  | .other (op_mmyajoju := hsub) (hne_xjnibfzs := hne)
      (ev_agrkcdqg := obsCprj) (ld_fqrasxpu := ldCtor) (hm_swwptgiz := allocNil)
      (ev_hhahztrr := obsUnif) (ev_xsdwktac := obsParam) (ev_erqfpesa := obsUniv)
      (sg_vzegqufr := segPos) (op_rchkdwwp := hadd) (ev_kwxgfkxy := obsRest)
      (hc_kjrxaxhl := hcs) .. =>
    have rest := extract_check_modeled_ctor_guards obsRest
    match segPos with
    | .n0 (hv_qultygdd := hsafe) (ev_fdqyhkgg := obsPos) (hc_pzsbajkm := hcsPos) .. =>
      subst hcsPos
      have hPos := CtorPositivityBranch.safe hsafe obsPos obsPos.heap_extends
      exact .step hsub hne obsCprj ldCtor allocNil obsUnif obsParam obsUniv hPos hadd rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rcases List.mem_cons.mp hcl with rfl | hcl <;> (rw [hcs]; simp [hcl]))
        (fun cl hcl => by rw [hcs]; simp [hcl])
        obsCprj.heap_extends (heap_extends_append allocNil)
        obsUnif.heap_extends obsParam.heap_extends obsUniv.heap_extends
        hPos.heap_extends rest.heap_extends
    | .other (hne_nsmskswd := huns) (he_wtqgpqbf := hh) (hc_rwvaupfe := hcsPos) .. =>
      subst hh hcsPos
      exact .step hsub hne obsCprj ldCtor allocNil obsUnif obsParam obsUniv (.skipped huns) hadd rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun _ h => nomatch h)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        obsCprj.heap_extends (heap_extends_append allocNil)
        obsUnif.heap_extends obsParam.heap_extends obsUniv.heap_extends
        (Heap.Extends.refl _) rest.heap_extends
termination_by cs.length
decreasing_by rw [hcs]; simp; omega

/-- Optional peer-to-first-member parameter agreement branch inside `peers_agree_go`. -/
inductive PeerParamBranch (rc mblk iidx ty np : SV) :
    Heap F → Heap F → List (Call F) → Prop where
  | zeroParams {h} (hnp : np = .field 0) : PeerParamBranch rc mblk iidx ty np h h []
  | firstMember {h} (hnp : np ≠ .field 0) (hiidx : iidx = .field 0) :
      PeerParamBranch rc mblk iidx ty np h h []
  | checked {h h₁ h' ptr firstTy w1 w2 w3 w4 w5 w6 w7 rAgr csIprj csAgr}
      (hnp : np ≠ .field 0)
      (hiidx : iidx ≠ .field 0)
      (obsIprj : ObsFn W "Ingress::get_ci_iprj" [mblk, .field 0] h ptr h₁ csIprj)
      (ldFirst : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [w1, firstTy, w2, w3, w4, w5, w6, w7]))
      (obsAgr : ObsFn W "KernelCheck::check_param_agreement" [rc, firstTy, ty, np] h₁ rAgr h' csAgr)
      (ext₁ : Heap.Extends h h₁)
      (ext₂ : Heap.Extends h₁ h') :
      PeerParamBranch rc mblk iidx ty np h h'
        ({ name := "Ingress::get_ci_iprj", args := [mblk, .field 0], heap := h } ::
          (csIprj ++
            { name := "KernelCheck::check_param_agreement", args := [rc, firstTy, ty, np], heap := h₁ } :: csAgr))

theorem PeerParamBranch.heap_extends {rc mblk iidx ty np : SV} {h h' : Heap F} {cs : List (Call F)}
    (b : PeerParamBranch rc mblk iidx ty np h h' cs) : Heap.Extends h h' := by
  match b with
  | .zeroParams _ | firstMember _ _ => exact Heap.Extends.refl _
  | .checked (ext₁ := e1) (ext₂ := e2) .. => exact e1.trans e2

/-- Unwound trace of `KernelModeled::peers_agree_go`, recording each member's
`check_modeled_ctor_guards`, `get_result_sort_level`, `level_equal`, and optional
`check_param_agreement` with full call-list containment and heap extensions. -/
inductive PeersAgreeGoTrace (rc members nl0 lvl0 : SV) :
    SV → Heap F → Heap F → List (Call F) → Prop where
  | nil {todo h}
      (ldNil : loadValue h todo = .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Nil" [])) :
      PeersAgreeGoTrace rc members nl0 lvl0 todo h h []
  | cons {todo t restPtr ptr ty np ni nctors isUnsafe mblk iidx npni lvl rGuards
          h h₁ h₂ h₂' h₃ h₄ h₅ h' csCi csParam csLvl csEq csGuards csRest cs}
      (ldCons : loadValue h todo =
        .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Cons" [t, restPtr]))
      (obsCi : ObsFn W "Ingress::get_ci" [t] h ptr h₁ csCi)
      (ldInd : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [nl0, ty, np, ni, nctors, isUnsafe, mblk, iidx]))
      (paramBranch : PeerParamBranch rc mblk iidx ty np h₁ h₂ csParam)
      (hadd : Aiur.evalBinOp .add np ni = .ok npni)
      (allocNil : h₂' = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (obsLvl : ObsFn W "KernelCheck::get_result_sort_level"
        [rc, ty, npni, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length]
        h₂' lvl h₃ csLvl)
      (obsEq : ObsFn W "KernelLevels::level_equal" [lvl, lvl0] h₃ (.field 1) h₄ csEq)
      (obsGuards : ObsFn W "KernelModeled::check_modeled_ctor_guards"
        [rc, mblk, iidx, nctors, .field 0, members, nl0, np, ty, lvl0, isUnsafe]
        h₄ rGuards h₅ csGuards)
      (guardsTrace : CtorGuardsTrace rc mblk iidx nctors members nl0 np ty lvl0 isUnsafe
        (.field 0) h₄ h₅ csGuards)
      (rest : PeersAgreeGoTrace rc members nl0 lvl0 restPtr h₅ h' csRest)
      (subCi : ∀ cl ∈ csCi, cl ∈ cs)
      (subParam : ∀ cl ∈ csParam, cl ∈ cs)
      (callLvl : ({name := "KernelCheck::get_result_sort_level", args := [rc, ty, npni, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length], heap := h₂'} : Call F) ∈ cs)
      (subLvl : ∀ cl ∈ csLvl, cl ∈ cs)
      (callEq : ({name := "KernelLevels::level_equal", args := [lvl, lvl0], heap := h₃} : Call F) ∈ cs)
      (subEq : ∀ cl ∈ csEq, cl ∈ cs)
      (callGuards : ({name := "KernelModeled::check_modeled_ctor_guards", args := [rc, mblk, iidx, nctors, .field 0, members, nl0, np, ty, lvl0, isUnsafe], heap := h₄} : Call F) ∈ cs)
      (subGuards : ∀ cl ∈ csGuards, cl ∈ cs)
      (subRest : ∀ cl ∈ csRest, cl ∈ cs)
      (ext₁ : Heap.Extends h h₁)
      (ext₂ : Heap.Extends h₁ h₂)
      (ext₂' : Heap.Extends h₂ h₂')
      (ext₃ : Heap.Extends h₂' h₃)
      (ext₄ : Heap.Extends h₃ h₄)
      (ext₅ : Heap.Extends h₄ h₅)
      (extEnd : Heap.Extends h₅ h') :
      PeersAgreeGoTrace rc members nl0 lvl0 todo h h' cs

theorem PeersAgreeGoTrace.heap_extends {rc members nl0 lvl0 todo : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (tr : PeersAgreeGoTrace rc members nl0 lvl0 todo h h' cs) : Heap.Extends h h' := by
  match tr with
  | .nil _ => exact Heap.Extends.refl _
  | .cons (ext₁ := e1) (ext₂ := e2) (ext₂' := e2') (ext₃ := e3) (ext₄ := e4) (ext₅ := e5) (extEnd := eEnd) .. =>
    exact e1.trans (e2.trans (e2'.trans (e3.trans (e4.trans (e5.trans eEnd)))))

theorem extract_peers_agree_go {rc members todo nl0 lvl0 r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::peers_agree_go" [rc, members, todo, nl0, lvl0] h r h' cs) :
    PeersAgreeGoTrace rc members nl0 lvl0 todo h h' cs := by
  match «KernelModeled::peers_agree_go».obs ev with
  | .Nil (ld_bolbylmd := ldNil) (he_gcukvwpy := hh) (hc_juzzikeo := hcs) .. =>
    subst hh hcs
    exact .nil ldNil
  | .Cons (ld_bolbylmd := ldCons) (ev_rytawere := obsCi) (ld_pcpcqjsk := ldInd)
      (heq_zjaynyah := hnl) (sg_vbasjlfs := segParam) (op_litwlcod := hadd)
      (hm_ukgrkazl := allocNil) (ev_uibjrdri := obsLvl) (ev_mltlktaf := obsEq)
      (heq_wyzvsyyw := heq1) (ev_jkruzzis := obsGuards) (ev_grkdadky := obsRest)
      (hc_gtnunfxa := hcs) .. =>
    subst hnl
    rw [heq1] at obsEq
    have guardsTr := extract_check_modeled_ctor_guards obsGuards
    have rest := extract_peers_agree_go obsRest
    match segParam with
    | .n0 (hv_zyjvnchw := hnp) (he_abakbkzs := hh) (hc_xsrckner := hcsP) .. =>
      subst hh hcsP
      exact .cons ldCons obsCi ldInd (.zeroParams hnp) hadd allocNil obsLvl obsEq obsGuards guardsTr rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun _ h => nomatch h)
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        obsCi.heap_extends (Heap.Extends.refl _) (heap_extends_append allocNil)
        obsLvl.heap_extends obsEq.heap_extends obsGuards.heap_extends rest.heap_extends
    | .other_n0 (hne_unvvobky := hnp) (hv_qfvluqxv := hiidx) (he_qparyclv := hh) (hc_vxykkpnv := hcsP) .. =>
      subst hh hcsP
      exact .cons ldCons obsCi ldInd (.firstMember hnp hiidx) hadd allocNil obsLvl obsEq obsGuards guardsTr rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun _ h => nomatch h)
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        obsCi.heap_extends (Heap.Extends.refl _) (heap_extends_append allocNil)
        obsLvl.heap_extends obsEq.heap_extends obsGuards.heap_extends rest.heap_extends
    | .other_other (hne_unvvobky := hnp) (hne_tdrjgniw := hiidx)
        (ev_ctkfgwgg := obsIprj) (ld_qlnjbxzk := ldFirst) (ev_doyvwzir := obsAgr)
        (hc_vcwoipga := hcsP) .. =>
      subst hcsP
      have hParam := PeerParamBranch.checked hnp hiidx obsIprj ldFirst obsAgr obsIprj.heap_extends obsAgr.heap_extends
      exact .cons ldCons obsCi ldInd hParam hadd allocNil obsLvl obsEq obsGuards guardsTr rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by
          simp only [List.mem_cons, List.mem_append] at hcl
          rcases hcl with rfl | hcl | rfl | hcl
          · rw [hcs]; simp
          · rw [hcs]; simp [hcl]
          · rw [hcs]; simp
          · rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        obsCi.heap_extends hParam.heap_extends (heap_extends_append allocNil)
        obsLvl.heap_extends obsEq.heap_extends obsGuards.heap_extends rest.heap_extends
termination_by cs.length
decreasing_by rw [hcs]; simp; omega

/-- Unwound trace of `KernelModeled::peers_agree`. -/
structure PeersAgreeTrace (rc typeAddrs nl0 lvl0 : SV) (h h' : Heap F) (cs : List (Call F)) : Type where
  r : SV
  csGo : List (Call F)
  obsGo : ObsFn W "KernelModeled::peers_agree_go" [rc, typeAddrs, typeAddrs, nl0, lvl0] h r h' csGo
  trace : PeersAgreeGoTrace rc typeAddrs nl0 lvl0 typeAddrs h h' csGo
  callGo : ({name := "KernelModeled::peers_agree_go", args := [rc, typeAddrs, typeAddrs, nl0, lvl0], heap := h} : Call F) ∈ cs
  subGo : ∀ cl ∈ csGo, cl ∈ cs
  ext : Heap.Extends h h'

theorem extract_peers_agree {rc typeAddrs nl0 lvl0 r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::peers_agree" [rc, typeAddrs, nl0, lvl0] h r h' cs) :
    Nonempty (PeersAgreeTrace rc typeAddrs nl0 lvl0 h h' cs) := by
  match «KernelModeled::peers_agree».obs ev with
  | .run (ev_cwpfahgn := obsGo) (hc_sgljalbe := hcs) .. =>
    exact ⟨⟨r, _, obsGo, extract_peers_agree_go obsGo,
      by rw [hcs]; simp,
      fun cl hcl => by rw [hcs]; simp [hcl],
      obsGo.heap_extends⟩⟩

/-- Unwound trace of `KernelModeled::block_elim`, exposing `peers_agree` and its nested
`PeersAgreeTrace` along with exact call-list containment and heap extensions. -/
structure BlockElimTrace (rc typeAddrs : SV) (h : Heap F) (bnl off : SV) (h' : Heap F)
    (cs : List (Call F)) : Type where
  t0 : SV
  restPtr : SV
  ptr : SV
  ty : SV
  np : SV
  ni : SV
  w1 : SV
  w2 : SV
  w3 : SV
  w4 : SV
  npni : SV
  lvl0 : SV
  rPeers : SV
  h₁ : Heap F
  h₁' : Heap F
  h₂ : Heap F
  h₃ : Heap F
  csCi : List (Call F)
  csLvl : List (Call F)
  csPeers : List (Call F)
  csNotZero : List (Call F)
  ldCons : loadValue h typeAddrs = .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Cons" [t0, restPtr])
  obsCi : ObsFn W "Ingress::get_ci" [t0] h ptr h₁ csCi
  ldInd : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
    [bnl, ty, np, ni, w1, w2, w3, w4])
  hadd : Aiur.evalBinOp .add np ni = .ok npni
  allocNil : h₁' = h₁ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []]
  obsLvl : ObsFn W "KernelCheck::get_result_sort_level"
    [rc, ty, npni, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₁.length] h₁' lvl0 h₂ csLvl
  obsPeers : ObsFn W "KernelModeled::peers_agree" [rc, typeAddrs, bnl, lvl0] h₂ rPeers h₃ csPeers
  peersTrace : PeersAgreeTrace rc typeAddrs bnl lvl0 h₂ h₃ csPeers
  obsNotZero : ObsFn W "KernelLevels::level_is_not_zero" [lvl0] h₃ off h' csNotZero
  subCi : ∀ cl ∈ csCi, cl ∈ cs
  subLvl : ∀ cl ∈ csLvl, cl ∈ cs
  callPeers : ({name := "KernelModeled::peers_agree", args := [rc, typeAddrs, bnl, lvl0], heap := h₂} : Call F) ∈ cs
  subPeers : ∀ cl ∈ csPeers, cl ∈ cs
  subNotZero : ∀ cl ∈ csNotZero, cl ∈ cs
  ext₁ : Heap.Extends h h₁
  ext₁' : Heap.Extends h₁ h₁'
  ext₂ : Heap.Extends h₁' h₂
  ext₃ : Heap.Extends h₂ h₃
  ext₄ : Heap.Extends h₃ h'

theorem BlockElimTrace.extToPeers {rc typeAddrs bnl off : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : BlockElimTrace rc typeAddrs h bnl off h' cs) : Heap.Extends h tr.h₂ :=
  tr.ext₁.trans (tr.ext₁'.trans tr.ext₂)

theorem BlockElimTrace.heap_extends {rc typeAddrs bnl off : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : BlockElimTrace rc typeAddrs h bnl off h' cs) : Heap.Extends h h' :=
  tr.extToPeers.trans (tr.ext₃.trans tr.ext₄)

theorem extract_block_elim {rc typeAddrs bnl off : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::block_elim" [rc, typeAddrs] h (.tuple [bnl, off]) h' cs) :
    Nonempty (BlockElimTrace rc typeAddrs h bnl off h' cs) := by
  match «KernelModeled::block_elim».obs ev with
  | .run (ld11 := ldCons) (ev43 := obsCi) (ld37 := ldInd) (op147 := hadd)
      (hm159 := allocNil) (ev115 := obsLvl) (ev176 := obsPeers) (he213 := hr)
      (ev232 := obsNotZero) (he241 := hh) (hc242 := hcs) .. =>
    have hpair := Aiur.Value.tuple.inj hr
    simp only [List.cons.injEq, and_true] at hpair
    obtain ⟨hbnl, hoff⟩ := hpair
    subst hbnl hoff hh
    obtain ⟨trPeers⟩ := extract_peers_agree obsPeers
    exact ⟨{
      t0 := _, restPtr := _, ptr := _, ty := _, np := _, ni := _,
      w1 := _, w2 := _, w3 := _, w4 := _, npni := _, lvl0 := _, rPeers := _,
      h₁ := _, h₁' := _, h₂ := _, h₃ := _,
      csCi := _, csLvl := _, csPeers := _, csNotZero := _,
      ldCons := ldCons
      obsCi := obsCi
      ldInd := ldInd
      hadd := hadd
      allocNil := allocNil
      obsLvl := obsLvl
      obsPeers := obsPeers
      peersTrace := trPeers
      obsNotZero := obsNotZero
      subCi := fun cl hcl => by rw [hcs]; simp [hcl]
      subLvl := fun cl hcl => by rw [hcs]; simp [hcl]
      callPeers := by rw [hcs]; simp
      subPeers := fun cl hcl => by rw [hcs]; simp [hcl]
      subNotZero := fun cl hcl => by rw [hcs]; simp [hcl]
      ext₁ := obsCi.heap_extends
      ext₁' := heap_extends_append allocNil
      ext₂ := obsLvl.heap_extends
      ext₃ := obsPeers.heap_extends
      ext₄ := obsNotZero.heap_extends
    }⟩

/-! ## Section 2: `check_projection_fields` and `check_originals` -/

/-- Unwound trace of `KernelModeled::check_projection_fields`, preserving per-field
`peel_field_loop`, `proj_guard`, and `k_ensure_sort` calls with containment and heap extensions. -/
inductive ProjFieldsTrace (rc block idx addr after ctx fields : SV) :
    SV → Heap F → Heap F → List (Call F) → Prop where
  | done {i h}
      (hsub : Aiur.evalBinOp .sub fields i = .ok (.field 0)) :
      ProjFieldsTrace rc block idx addr after ctx fields i h h []
  | step {i diff domain rGuard rSort nextI h h₀ h₁ h₂ h₃ h' csPeel csGuard csSort csRest cs}
      (hsub : Aiur.evalBinOp .sub fields i = .ok diff)
      (hne : diff ≠ .field 0)
      (allocSelf : h₀ = h ++ [.construct "KernelTypes::KExprNode" "BVar" [.field 0]])
      (obsPeel : ObsFn W "KernelInfer::peel_field_loop"
        [after, i, .field 0, addr, .ptr (.enum "KernelTypes::KExprNode") h.length] h₀ domain h₁ csPeel)
      (obsGuard : ObsFn W "KernelInfer::proj_guard" [rc, block, idx, i] h₁ rGuard h₂ csGuard)
      (obsSort : ObsFn W "KernelInfer::k_ensure_sort" [rc, domain, ctx] h₂ rSort h₃ csSort)
      (hadd : Aiur.evalBinOp .add i (.field 1) = .ok nextI)
      (rest : ProjFieldsTrace rc block idx addr after ctx fields nextI h₃ h' csRest)
      (callPeel : ({name := "KernelInfer::peel_field_loop", args := [after, i, .field 0, addr, .ptr (.enum "KernelTypes::KExprNode") h.length], heap := h₀} : Call F) ∈ cs)
      (subPeel : ∀ cl ∈ csPeel, cl ∈ cs)
      (callGuard : ({name := "KernelInfer::proj_guard", args := [rc, block, idx, i], heap := h₁} : Call F) ∈ cs)
      (subGuard : ∀ cl ∈ csGuard, cl ∈ cs)
      (callSort : ({name := "KernelInfer::k_ensure_sort", args := [rc, domain, ctx], heap := h₂} : Call F) ∈ cs)
      (subSort : ∀ cl ∈ csSort, cl ∈ cs)
      (subRest : ∀ cl ∈ csRest, cl ∈ cs)
      (ext₀ : Heap.Extends h h₀)
      (ext₁ : Heap.Extends h₀ h₁)
      (ext₂ : Heap.Extends h₁ h₂)
      (ext₃ : Heap.Extends h₂ h₃)
      (extEnd : Heap.Extends h₃ h') :
      ProjFieldsTrace rc block idx addr after ctx fields i h h' cs

theorem ProjFieldsTrace.heap_extends {rc block idx addr after ctx fields i : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (tr : ProjFieldsTrace rc block idx addr after ctx fields i h h' cs) : Heap.Extends h h' := by
  match tr with
  | .done _ => exact Heap.Extends.refl _
  | .step (ext₀ := e0) (ext₁ := e1) (ext₂ := e2) (ext₃ := e3) (extEnd := eEnd) .. =>
    exact e0.trans (e1.trans (e2.trans (e3.trans eEnd)))

theorem extract_check_projection_fields
    {rc block idx addr after ctx fields i r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_projection_fields"
      [rc, block, idx, addr, after, ctx, fields, i] h r h' cs) :
    ProjFieldsTrace rc block idx addr after ctx fields i h h' cs := by
  match «KernelModeled::check_projection_fields».obs ev with
  | .n0 (op_mmyajoju := hsub) (he_nkrxsxon := hh) (hc_fvdjlccv := hcs) .. =>
    subst hh hcs
    exact .done hsub
  | .other (op_mmyajoju := hsub) (hne_xjnibfzs := hne) (hm_tjdieckk := allocSelf)
      (ev_haywsyks := obsPeel) (ev_qnvgcwgc := obsGuard) (ev_yfupaqlc := obsSort)
      (op_xbgtbqwi := hadd) (ev_jzkiklmz := obsRest) (hc_kjrxaxhl := hcs) .. =>
    have rest := extract_check_projection_fields obsRest
    exact .step hsub hne allocSelf obsPeel obsGuard obsSort hadd rest
      (by rw [hcs]; simp)
      (fun cl hcl => by rw [hcs]; simp [hcl])
      (by rw [hcs]; simp)
      (fun cl hcl => by rw [hcs]; simp [hcl])
      (by rw [hcs]; simp)
      (fun cl hcl => by rw [hcs]; simp [hcl])
      (fun cl hcl => by rw [hcs]; simp [hcl])
      (heap_extends_append allocSelf)
      obsPeel.heap_extends obsGuard.heap_extends obsSort.heap_extends rest.heap_extends
termination_by cs.length
decreasing_by rw [hcs]; simp; omega

/-- Projection-eligibility branch inside `KernelModeled::check_originals`. -/
inductive OriginalProjBranch (rc block addr np nl i : SV) :
    Heap F → Heap F → List (Call F) → Prop where
  | ineligible {h h' csElig}
      (obsElig : ObsFn W "KernelModeled::modeled_proj_eligible" [block, i] h (.field 0) h' csElig)
      (ext : Heap.Extends h h') :
      OriginalProjBranch rc block addr np nl i h h'
        ({ name := "KernelModeled::modeled_proj_eligible", args := [block, i], heap := h } :: csElig)
  | eligible {h h₁ h₂ h₂' h₃ h₄ h₄' h₅ h₆ h₆' h' eligVal ptr cty fields w1 w2 w3 w4 w5 w6
              after ctx lvls npMinus1 subject lifted rProj
              csElig csCprj csPeel csLvls csApp csLift csProj cs}
      (obsElig : ObsFn W "KernelModeled::modeled_proj_eligible" [block, i] h eligVal h₁ csElig)
      (hne : eligVal ≠ .field 0)
      (obsCprj : ObsFn W "Ingress::get_ci_cprj" [block, i, .field 0] h₁ ptr h₂ csCprj)
      (ldCtor : loadValue h₂ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Ctor"
        [w1, cty, w2, w3, w4, w5, fields, w6]))
      (allocNil : h₂' = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (obsPeel : ObsFn W "KernelCheck::peel_n_foralls_with_types"
        [cty, np, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length]
        h₂' (.tuple [after, ctx]) h₃ csPeel)
      (obsLvls : ObsFn W "KernelCheck::build_param_lvls_range" [.field 0, nl, .field 0] h₃ lvls h₄ csLvls)
      (allocHead : h₄' = h₄ ++ [.construct "KernelTypes::KExprNode" "Const" [addr, lvls]])
      (hsub : Aiur.evalBinOp .sub np (.field 1) = .ok npMinus1)
      (obsApp : ObsFn W "KernelCheck::build_apply_bvars_decreasing"
        [.ptr (.enum "KernelTypes::KExprNode") h₄.length, np, npMinus1, .field 0] h₄' subject h₅ csApp)
      (obsLift : ObsFn W "KernelSubst::expr_lift" [after, .field 1, .field 0] h₅ lifted h₆ csLift)
      (allocCtx : h₆' = h₆ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [subject, ctx]])
      (obsProj : ObsFn W "KernelModeled::check_projection_fields"
        [rc, block, i, addr, lifted,
          .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₆.length, fields, .field 0]
        h₆' rProj h' csProj)
      (projTrace : ProjFieldsTrace rc block i addr lifted
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₆.length) fields (.field 0) h₆' h' csProj)
      (callProj : ({name := "KernelModeled::check_projection_fields", args := [rc, block, i, addr, lifted, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₆.length, fields, .field 0], heap := h₆'} : Call F) ∈ cs)
      (subProj : ∀ cl ∈ csProj, cl ∈ cs)
      (subElig : ∀ cl ∈ csElig, cl ∈ cs)
      (extPre : Heap.Extends h h₆')
      (extProj : Heap.Extends h₆' h') :
      OriginalProjBranch rc block addr np nl i h h' cs

theorem OriginalProjBranch.heap_extends {rc block addr np nl i : SV} {h h' : Heap F} {cs : List (Call F)}
    (b : OriginalProjBranch rc block addr np nl i h h' cs) : Heap.Extends h h' := by
  match b with
  | .ineligible _ ext => exact ext
  | .eligible (extPre := e1) (extProj := e2) .. => exact e1.trans e2

/-- Unwound trace of `KernelModeled::check_originals`, recording per-member former checks,
`KernelCheck::check_modeled_ctors`, and optional `KernelModeled::check_projection_fields`,
with exact call-list containment and heap extensions. -/
inductive OriginalsTrace (rc block np nl : SV) :
    SV → SV → Heap F → Heap F → List (Call F) → Prop where
  | nil {addrs i h}
      (ldNil : loadValue h addrs = .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Nil" [])) :
      OriginalsTrace rc block np nl addrs i h h []
  | cons {addrs i addr restPtr ptr ty ni nc owner npni rVal rSafe rSort rCtors nextI
          h h₁ h₂ h₃ h₄ h₅ h₅' h₆ h₆a h₆b h₇ h₈ h₉ h'
          csCi csEq csTele csVal csSafe csSort csMent csCtors csProj csRest cs}
      (ldCons : loadValue h addrs =
        .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Cons" [addr, restPtr]))
      (obsCi : ObsFn W "Ingress::get_ci" [addr] h ptr h₁ csCi)
      (ldInd : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [nl, ty, np, ni, nc, .field 0, owner, i]))
      (obsEq : ObsFn W "Bytes::address_eq" [owner, block] h₁ (.field 1) h₂ csEq)
      (hadd : Aiur.evalBinOp .add np ni = .ok npni)
      (obsTele : ObsFn W "KernelCheck::former_is_tele" [ty, npni] h₂ (.field 1) h₃ csTele)
      (obsVal : ObsFn W "KernelCheck::validate_expr_well_scoped" [ty, .field 0, nl] h₃ rVal h₄ csVal)
      (obsSafe : ObsFn W "KernelCheck::assert_safety" [.field 0, ty] h₄ rSafe h₅ csSafe)
      (allocNil : h₅' = h₅ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (obsSort : ObsFn W "KernelInfer::k_ensure_sort"
        [rc, ty, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₅.length] h₅' rSort h₆ csSort)
      (allocBlkNil : h₆a = h₆ ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Nil" []])
      (allocBlkCons : h₆b = h₆a ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Cons"
        [block, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₆.length]])
      (obsMent : ObsFn W "KernelCheck::expr_mentions_block"
        [ty, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₆a.length] h₆b (.field 0) h₇ csMent)
      (obsCtors : ObsFn W "KernelCheck::check_modeled_ctors"
        [rc, np, ni, nc, nl, block, i, .field 0, .field 0] h₇ rCtors h₈ csCtors)
      (projBranch : OriginalProjBranch rc block addr np nl i h₈ h₉ csProj)
      (hnext : Aiur.evalBinOp .add i (.field 1) = .ok nextI)
      (rest : OriginalsTrace rc block np nl restPtr nextI h₉ h' csRest)
      (subCi : ∀ cl ∈ csCi, cl ∈ cs)
      (subEq : ∀ cl ∈ csEq, cl ∈ cs)
      (subTele : ∀ cl ∈ csTele, cl ∈ cs)
      (subVal : ∀ cl ∈ csVal, cl ∈ cs)
      (subSafe : ∀ cl ∈ csSafe, cl ∈ cs)
      (callSort : ({name := "KernelInfer::k_ensure_sort", args := [rc, ty, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₅.length], heap := h₅'} : Call F) ∈ cs)
      (subSort : ∀ cl ∈ csSort, cl ∈ cs)
      (subMent : ∀ cl ∈ csMent, cl ∈ cs)
      (callCtors : ({name := "KernelCheck::check_modeled_ctors", args := [rc, np, ni, nc, nl, block, i, .field 0, .field 0], heap := h₇} : Call F) ∈ cs)
      (subCtors : ∀ cl ∈ csCtors, cl ∈ cs)
      (subProj : ∀ cl ∈ csProj, cl ∈ cs)
      (subRest : ∀ cl ∈ csRest, cl ∈ cs)
      (extToCtors : Heap.Extends h h₇)
      (extCtors : Heap.Extends h₇ h₈)
      (extProj : Heap.Extends h₈ h₉)
      (extRest : Heap.Extends h₉ h') :
      OriginalsTrace rc block np nl addrs i h h' cs

theorem OriginalsTrace.heap_extends {rc block np nl addrs i : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : OriginalsTrace rc block np nl addrs i h h' cs) : Heap.Extends h h' := by
  match tr with
  | .nil _ => exact Heap.Extends.refl _
  | .cons (extToCtors := e1) (extCtors := e2) (extProj := e3) (extRest := e4) .. =>
    exact e1.trans (e2.trans (e3.trans e4))

theorem extract_check_originals {rc block addrs np nl i r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_originals" [rc, block, addrs, np, nl, i] h r h' cs) :
    OriginalsTrace rc block np nl addrs i h h' cs := by
  match «KernelModeled::check_originals».obs ev with
  | .Nil (ld_bolbylmd := ldNil) (he_gcukvwpy := hh) (hc_juzzikeo := hcs) .. =>
    subst hh hcs
    exact .nil ldNil
  | .Cons (ld_bolbylmd := ldCons) (ev_fnvkiccg := obsCi) (ld_gyhswifc := ldInd)
      (heq_pdkjesxg := huns) (ev_rvcqomfz := obsEq) (heq_jvyjquuw := heq1)
      (heq_cqbgafzc := hidx) (heq_rgvolmzh := hlvls) (heq_tlokrjpg := hparams)
      (op_njpnhfii := hadd) (ev_fbxzdwvt := obsTele) (heq_crulmnjb := htele1)
      (ev_kzyivdxy := obsVal) (ev_jcxcojvb := obsSafe) (hm_qxedgbhr := allocNil)
      (ev_asbdmulf := obsSort) (hm_iqzrxzhm := allocBlkCons) (hm_swlyrxuf := allocBlkNil)
      (ev_qmjzqkug := obsMent) (heq_ywmaplpq := hment0) (ev_ysquujws := obsCtors)
      (cs_vmiucaaf := csP) (sg_vbxpmimf := segProj) (op_htzqleeg := hnext) (ev_faltyxdt := obsRest)
      (hc_gtnunfxa := hcs) .. =>
    subst huns hidx hlvls hparams
    rw [heq1] at obsEq
    rw [htele1] at obsTele
    rw [hment0] at obsMent
    have extToCtors : Heap.Extends h _ :=
      obsCi.heap_extends.trans <| obsEq.heap_extends.trans <| obsTele.heap_extends.trans <|
      obsVal.heap_extends.trans <| obsSafe.heap_extends.trans <|
      (heap_extends_append allocNil).trans <| obsSort.heap_extends.trans <|
      (heap_extends_append allocBlkNil).trans <| (heap_extends_append allocBlkCons).trans
      obsMent.heap_extends
    have rest := extract_check_originals obsRest
    match segProj with
    | .n0 (ev_ygsjtnpe := obsElig) (he_qllqglyh := hh) (hc_asxvueiq := hcsP) .. =>
      subst hh hcsP
      exact .cons ldCons obsCi ldInd obsEq hadd obsTele obsVal obsSafe allocNil obsSort
        allocBlkNil allocBlkCons obsMent obsCtors (.ineligible obsElig obsElig.heap_extends) hnext rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rcases List.mem_cons.mp hcl with rfl | hcl <;> (rw [hcs]; simp [hcl]))
        (fun cl hcl => by rw [hcs]; simp [hcl])
        extToCtors obsCtors.heap_extends obsElig.heap_extends rest.heap_extends
    | .other (ev_ygsjtnpe := obsElig) (hne_dlhicuiy := hne) (ev_pqtrfmfj := obsCprj)
        (ld_hcqmlknv := ldCtor) (hm_tddqkgta := allocNilP) (ev_mvvqyiar := obsPeel)
        (hm_egumkyxv := allocHead) (ev_liybnola := obsLvls) (op_axqcaxfi := hsubP)
        (ev_iltcicfd := obsApp) (ev_araovobk := obsLift) (hm_mpxjauon := allocCtx)
        (ev_usrarglk := obsProj) (hc_pqexhvjl := hcsP) .. =>
      have extPre : Heap.Extends _ _ :=
        obsElig.heap_extends.trans <| obsCprj.heap_extends.trans <|
        (heap_extends_append allocNilP).trans <| obsPeel.heap_extends.trans <|
        obsLvls.heap_extends.trans <| (heap_extends_append allocHead).trans <|
        obsApp.heap_extends.trans <| obsLift.heap_extends.trans (heap_extends_append allocCtx)
      have hProjEl := OriginalProjBranch.eligible (cs := csP)
        obsElig hne obsCprj ldCtor allocNilP obsPeel obsLvls allocHead hsubP
        obsApp obsLift allocCtx obsProj (extract_check_projection_fields obsProj)
        (by rw [hcsP]; simp)
        (fun cl hcl => by rw [hcsP]; simp [hcl])
        (fun cl hcl => by rw [hcsP]; simp [hcl])
        extPre obsProj.heap_extends
      exact .cons ldCons obsCi ldInd obsEq hadd obsTele obsVal obsSafe allocNil obsSort
        allocBlkNil allocBlkCons obsMent obsCtors hProjEl hnext rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        extToCtors obsCtors.heap_extends (extPre.trans obsProj.heap_extends) rest.heap_extends
termination_by cs.length
decreasing_by rw [hcs]; simp; omega

/-! ## Section 3: `check_auxiliary_ctors` and `check_auxiliary_classes` -/

/-- Universe-check branch inside `KernelModeled::check_auxiliary_ctors`. -/
inductive AuxCtorUnivBranch (rc body level params : SV) :
    Heap F → Heap F → List (Call F) → Prop where
  | zero {h}
      (ldZero : loadValue h level = .ok (.construct "KernelTypes::KLevelNode" "Zero" [])) :
      AuxCtorUnivBranch rc body level params h h []
  | nonZero {h h' v r csUniv}
      (ldLvl : loadValue h level = .ok v)
      (hneZero : ∀ vs : List SV, vs.length = 0 → v ≠ .construct "KernelTypes::KLevelNode" "Zero" vs)
      (obsUniv : ObsFn W "KernelCheck::check_field_universes_inner" [rc, body, level, params] h r h' csUniv)
      (ext : Heap.Extends h h') :
      AuxCtorUnivBranch rc body level params h h'
        ({ name := "KernelCheck::check_field_universes_inner",
           args := [rc, body, level, params], heap := h } :: csUniv)

theorem AuxCtorUnivBranch.heap_extends {rc body level params : SV} {h h' : Heap F} {cs : List (Call F)}
    (b : AuxCtorUnivBranch rc body level params h h' cs) : Heap.Extends h h' := by
  cases b with
  | zero _ => exact Heap.Extends.refl _
  | nonZero _ _ _ ext => exact ext

/-- Unwound trace of `KernelModeled::check_auxiliary_ctors`. -/
inductive BlockAuxCtorsTrace (rc block params args levels level owner slot count : SV) :
    SV → Heap F → Heap F → List (Call F) → Prop where
  | done {j h}
      (hsub : Aiur.evalBinOp .sub count j = .ok (.field 0)) :
      BlockAuxCtorsTrace rc block params args levels level owner slot count j h h []
  | step {j diff ptr cty w1 w2 w3 w4 w5 ctyInst body rSort rPos nextJ
          h h₁ h₂ h₃ h₄ h₄a h₄b h₅ h₆ h'
          csCprj csInst csParams csSort csPos csUniv csRest cs}
      (hsub : Aiur.evalBinOp .sub count j = .ok diff)
      (hne : diff ≠ .field 0)
      (obsCprj : ObsFn W "Ingress::get_ci_cprj" [owner, slot, j] h ptr h₁ csCprj)
      (ldCtor : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Ctor"
        [w1, cty, w2, w3, j, w4, w5, .field 0]))
      (obsInst : ObsFn W "KernelLevels::expr_inst_levels" [cty, levels] h₁ ctyInst h₂ csInst)
      (obsParams : ObsFn W "KernelModeled::inst_ctor_params" [ctyInst, args] h₂ body h₃ csParams)
      (obsSort : ObsFn W "KernelInfer::k_ensure_sort" [rc, body, params] h₃ rSort h₄ csSort)
      (allocBlkNil : h₄a = h₄ ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Nil" []])
      (allocBlkCons : h₄b = h₄a ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Cons"
        [block, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₄.length]])
      (obsPos : ObsFn W "KernelModeled::check_modeled_pos_fields"
        [rc, body, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₄a.length, params] h₄b rPos h₅ csPos)
      (univBranch : AuxCtorUnivBranch rc body level params h₅ h₆ csUniv)
      (hadd : Aiur.evalBinOp .add j (.field 1) = .ok nextJ)
      (rest : BlockAuxCtorsTrace rc block params args levels level owner slot count nextJ h₆ h' csRest)
      (subCprj : ∀ cl ∈ csCprj, cl ∈ cs)
      (subInst : ∀ cl ∈ csInst, cl ∈ cs)
      (subParams : ∀ cl ∈ csParams, cl ∈ cs)
      (callSort : ({name := "KernelInfer::k_ensure_sort", args := [rc, body, params], heap := h₃} : Call F) ∈ cs)
      (subSort : ∀ cl ∈ csSort, cl ∈ cs)
      (callPos : ({name := "KernelModeled::check_modeled_pos_fields", args := [rc, body, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₄a.length, params], heap := h₄b} : Call F) ∈ cs)
      (subPos : ∀ cl ∈ csPos, cl ∈ cs)
      (subUniv : ∀ cl ∈ csUniv, cl ∈ cs)
      (subRest : ∀ cl ∈ csRest, cl ∈ cs)
      (extToPos : Heap.Extends h h₄b)
      (extPos : Heap.Extends h₄b h₅)
      (extUniv : Heap.Extends h₅ h₆)
      (extRest : Heap.Extends h₆ h') :
      BlockAuxCtorsTrace rc block params args levels level owner slot count j h h' cs

theorem BlockAuxCtorsTrace.heap_extends {rc block params args levels level owner slot count j : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (tr : BlockAuxCtorsTrace rc block params args levels level owner slot count j h h' cs) :
    Heap.Extends h h' := by
  match tr with
  | .done _ => exact Heap.Extends.refl _
  | .step (extToPos := e1) (extPos := e2) (extUniv := e3) (extRest := e4) .. =>
    exact e1.trans (e2.trans (e3.trans e4))

theorem extract_block_auxiliary_ctors
    {rc block params args levels level owner slot count j r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_auxiliary_ctors"
      [rc, block, params, args, levels, level, owner, slot, count, j] h r h' cs) :
    BlockAuxCtorsTrace rc block params args levels level owner slot count j h h' cs := by
  match «KernelModeled::check_auxiliary_ctors».obs ev with
  | .n0 (op_mmyajoju := hsub) (he_nkrxsxon := hh) (hc_fvdjlccv := hcs) .. =>
    subst hh hcs
    exact .done hsub
  | .other (op_mmyajoju := hsub) (hne_xjnibfzs := hne)
      (ev_atpbkpgi := obsCprj) (ld_xleyhjko := ldCtor)
      (heq_uppfvnih := huns) (heq_vzuwyymv := hidx)
      (ev_xkeedfxc := obsInst) (ev_ltlcrldf := obsParams) (ev_yfupaqlc := obsSort)
      (hm_rmuhjjmx := allocBlkCons) (hm_kdkspufh := allocBlkNil)
      (ev_zbuvoumn := obsPos) (sg_twipldtm := segUniv)
      (op_yfqvqbdt := hadd) (ev_dcdqzwwg := obsRest) (hc_kjrxaxhl := hcs) .. =>
    subst huns hidx
    have extToPos : Heap.Extends h _ :=
      obsCprj.heap_extends.trans <| obsInst.heap_extends.trans <| obsParams.heap_extends.trans <|
      obsSort.heap_extends.trans <| (heap_extends_append allocBlkNil).trans (heap_extends_append allocBlkCons)
    have rest := extract_block_auxiliary_ctors obsRest
    match segUniv with
    | .Zero (ld_htohzpll := ldZ) (he_ntqjewlg := hh) (hc_nmkdbilw := hcsU) .. =>
      subst hh hcsU
      exact .step hsub hne obsCprj ldCtor obsInst obsParams obsSort allocBlkNil allocBlkCons
        obsPos (.zero ldZ) hadd rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun _ h => nomatch h)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        extToPos obsPos.heap_extends (Heap.Extends.refl _) rest.heap_extends
    | .other (ld_htohzpll := ldL) (hne_zptjedlr := hneZ) (ev_smzknvup := obsU) (hc_spvdzdhd := hcsU) .. =>
      subst hcsU
      exact .step hsub hne obsCprj ldCtor obsInst obsParams obsSort allocBlkNil allocBlkCons
        obsPos (.nonZero ldL hneZ obsU obsU.heap_extends) hadd rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rcases List.mem_cons.mp hcl with rfl | hcl <;> (rw [hcs]; simp [hcl]))
        (fun cl hcl => by rw [hcs]; simp [hcl])
        extToPos obsPos.heap_extends obsU.heap_extends rest.heap_extends
termination_by cs.length
decreasing_by rw [hcs]; simp; omega

/-- Per-entry branch of `KernelModeled::check_auxiliary_classes`. -/
inductive AuxClassEntryBranch (rc block params blockLevel addr aux args levels : SV) :
    Heap F → Heap F → List (Call F) → Prop where
  | original {h} (haux : aux = .field 0) :
      AuxClassEntryBranch rc block params blockLevel addr aux args levels h h []
  | auxiliary {h h₁ h₂ h₃ h₃t h₄ h₅ h₅a h₅b h₅m h₆ h₇ h₇e h' ptr nl formerTy np ni nc owner slot
               npni formerInst former rSort level rCtors
               csCi csLenL csLenA csTele csInst csParams csMent csSort csLvl csLvlEq csCtors cs}
      (haux : aux ≠ .field 0)
      (obsCi : ObsFn W "Ingress::get_ci" [addr] h ptr h₁ csCi)
      (ldInd : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [nl, formerTy, np, ni, nc, .field 0, owner, slot]))
      (obsLenL : ObsFn W Names.«Lists::length<&KernelTypes::KLevelNode>» [levels] h₁ nl h₂ csLenL)
      (obsLenA : ObsFn W Names.«Lists::length<&KernelTypes::KExprNode>» [args] h₂ np h₃ csLenA)
      (hadd : Aiur.evalBinOp .add np ni = .ok npni)
      (obsFormerTele : ObsFn W "KernelCheck::former_is_tele" [formerTy, npni] h₃ (.field 1) h₃t csTele)
      (obsInst : ObsFn W "KernelLevels::expr_inst_levels" [formerTy, levels] h₃t formerInst h₄ csInst)
      (obsParams : ObsFn W "KernelModeled::inst_ctor_params" [formerInst, args] h₄ former h₅ csParams)
      (allocBlkNil : h₅a = h₅ ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Nil" []])
      (allocBlkCons : h₅b = h₅a ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Cons"
        [block, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₅.length]])
      (obsMentionsBlock : ObsFn W "KernelCheck::expr_mentions_block"
        [former, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₅a.length] h₅b (.field 0) h₅m csMent)
      (obsSort : ObsFn W "KernelInfer::k_ensure_sort" [rc, former, params] h₅m rSort h₆ csSort)
      (obsLvl : ObsFn W "KernelCheck::get_result_sort_level" [rc, former, ni, params] h₆ level h₇ csLvl)
      (obsLevelEq : ObsFn W "KernelLevels::level_equal" [level, blockLevel] h₇ (.field 1) h₇e csLvlEq)
      (obsCtors : ObsFn W "KernelModeled::check_auxiliary_ctors"
        [rc, block, params, args, levels, level, owner, slot, nc, .field 0] h₇e rCtors h' csCtors)
      (ctorsTrace : BlockAuxCtorsTrace rc block params args levels level owner slot nc (.field 0) h₇e h' csCtors)
      (callTele : ({name := "KernelCheck::former_is_tele", args := [formerTy, npni], heap := h₃} : Call F) ∈ cs)
      (subTele : ∀ cl ∈ csTele, cl ∈ cs)
      (callMent : ({name := "KernelCheck::expr_mentions_block", args := [former, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₅a.length], heap := h₅b} : Call F) ∈ cs)
      (subMent : ∀ cl ∈ csMent, cl ∈ cs)
      (callSort : ({name := "KernelInfer::k_ensure_sort", args := [rc, former, params], heap := h₅m} : Call F) ∈ cs)
      (subSort : ∀ cl ∈ csSort, cl ∈ cs)
      (callLvl : ({name := "KernelCheck::get_result_sort_level", args := [rc, former, ni, params], heap := h₆} : Call F) ∈ cs)
      (subLvl : ∀ cl ∈ csLvl, cl ∈ cs)
      (callLvlEq : ({name := "KernelLevels::level_equal", args := [level, blockLevel], heap := h₇} : Call F) ∈ cs)
      (subLvlEq : ∀ cl ∈ csLvlEq, cl ∈ cs)
      (callCtors : ({name := "KernelModeled::check_auxiliary_ctors", args := [rc, block, params, args, levels, level, owner, slot, nc, .field 0], heap := h₇e} : Call F) ∈ cs)
      (subCtors : ∀ cl ∈ csCtors, cl ∈ cs)
      (extToCtors : Heap.Extends h h₇e)
      (extCtors : Heap.Extends h₇e h') :
      AuxClassEntryBranch rc block params blockLevel addr aux args levels h h' cs

theorem AuxClassEntryBranch.heap_extends {rc block params blockLevel addr aux args levels : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (b : AuxClassEntryBranch rc block params blockLevel addr aux args levels h h' cs) : Heap.Extends h h' := by
  match b with
  | .original _ => exact Heap.Extends.refl _
  | .auxiliary (extToCtors := e1) (extCtors := e2) .. => exact e1.trans e2

/-- Unwound trace of `KernelModeled::check_auxiliary_classes`. -/
inductive BlockAuxClassesTrace (rc block params blockLevel : SV) :
    SV → Heap F → Heap F → List (Call F) → Prop where
  | nil {entries h}
      (ldNil : loadValue h entries =
        .ok (.construct Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>» "Nil" [])) :
      BlockAuxClassesTrace rc block params blockLevel entries h h []
  | cons {entries addr aux args levels restPtr h h₁ h' csEntry csRest cs}
      (ldCons : loadValue h entries =
        .ok (.construct Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
          "Cons" [.tuple [addr, aux, args, levels], restPtr]))
      (entryBranch : AuxClassEntryBranch rc block params blockLevel addr aux args levels h h₁ csEntry)
      (rest : BlockAuxClassesTrace rc block params blockLevel restPtr h₁ h' csRest)
      (subEntry : ∀ cl ∈ csEntry, cl ∈ cs)
      (subRest : ∀ cl ∈ csRest, cl ∈ cs)
      (extEntry : Heap.Extends h h₁)
      (extRest : Heap.Extends h₁ h') :
      BlockAuxClassesTrace rc block params blockLevel entries h h' cs

theorem BlockAuxClassesTrace.heap_extends {rc block params blockLevel entries : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : BlockAuxClassesTrace rc block params blockLevel entries h h' cs) : Heap.Extends h h' := by
  match tr with
  | .nil _ => exact Heap.Extends.refl _
  | .cons (extEntry := e1) (extRest := e2) .. => exact e1.trans e2

theorem extract_block_auxiliary_classes
    {rc block params blockLevel entries r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_auxiliary_classes" [rc, block, params, blockLevel, entries] h r h' cs) :
    BlockAuxClassesTrace rc block params blockLevel entries h h' cs := by
  match «KernelModeled::check_auxiliary_classes».obs ev with
  | .Nil (ld_bolbylmd := ldNil) (he_dfvxzzjt := hh) (hc_tkoffcpy := hcs) .. =>
    subst hh hcs
    exact .nil ldNil
  | .Cons (ld_bolbylmd := ldCons) (cs_uqwhavsi := csE) (sg_ewdcdzbw := segEntry)
      (ev_yveoailt := obsRest) (hc_tzpgighr := hcs) .. =>
    have rest := extract_block_auxiliary_classes obsRest
    match segEntry with
    | .n0 (hv_yyctfvvd := haux) (he_nqyyruls := hh) (hc_jjjzukfz := hcsE) .. =>
      subst hh hcsE
      exact .cons ldCons (.original haux) rest
        (fun _ h => nomatch h)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (Heap.Extends.refl _) rest.heap_extends
    | .other (hne_hdufepzu := haux) (ev_jakfitne := obsCi) (ld_abdswqwt := ldInd)
        (heq_kyorlsjx := huns) (ev_zbydbnbq := obsLenL) (heq_ppuahset := hlenL)
        (ev_kwbdmssl := obsLenA) (heq_uuqlgghk := hlenA) (op_qiiaglrb := hadd)
        (ev_xnwuepmg := obsTele) (heq_jsipfjtm := htele1)
        (ev_ydxhbpmm := obsInst) (ev_kgjynugf := obsParams)
        (hm_lestrrdn := allocBlkCons) (hm_ffipwvkp := allocBlkNil)
        (ev_ggknwjac := obsMent) (heq_gjdfutgy := hment0)
        (ev_mdpotmft := obsSort) (ev_pnmyxtrx := obsLvl)
        (ev_wwqmtcic := obsLvlEq) (heq_gefxnzkn := hlvlEq1)
        (ev_gkzdorvc := obsCtors) (hc_auivwyst := hcsE) .. =>
      subst huns
      rw [hlenL] at obsLenL
      rw [hlenA] at obsLenA
      rw [htele1] at obsTele
      rw [hment0] at obsMent
      rw [hlvlEq1] at obsLvlEq
      have extToCtors : Heap.Extends h _ :=
        obsCi.heap_extends.trans <| obsLenL.heap_extends.trans <| obsLenA.heap_extends.trans <|
        obsTele.heap_extends.trans <| obsInst.heap_extends.trans <| obsParams.heap_extends.trans <|
        (heap_extends_append allocBlkNil).trans <| (heap_extends_append allocBlkCons).trans <|
        obsMent.heap_extends.trans <| obsSort.heap_extends.trans <|
        obsLvl.heap_extends.trans obsLvlEq.heap_extends
      have hAuxEl := AuxClassEntryBranch.auxiliary (cs := csE)
        haux obsCi ldInd obsLenL obsLenA hadd obsTele obsInst obsParams
        allocBlkNil allocBlkCons obsMent obsSort obsLvl obsLvlEq obsCtors
        (extract_block_auxiliary_ctors obsCtors)
        (by rw [hcsE]; simp)
        (fun cl hcl => by rw [hcsE]; simp [hcl])
        (by rw [hcsE]; simp)
        (fun cl hcl => by rw [hcsE]; simp [hcl])
        (by rw [hcsE]; simp)
        (fun cl hcl => by rw [hcsE]; simp [hcl])
        (by rw [hcsE]; simp)
        (fun cl hcl => by rw [hcsE]; simp [hcl])
        (by rw [hcsE]; simp)
        (fun cl hcl => by rw [hcsE]; simp [hcl])
        (by rw [hcsE]; simp)
        (fun cl hcl => by rw [hcsE]; simp [hcl])
        extToCtors obsCtors.heap_extends
      exact .cons ldCons hAuxEl rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (extToCtors.trans obsCtors.heap_extends) rest.heap_extends
termination_by cs.length
decreasing_by rw [hcs]; simp; omega

/-! ## Section 4: `check_generated_recs` -/

/-- Unwound trace of `KernelModeled::check_generated_recs` preserving all per-recursor
sub-calls (`check_generated_header`, `Lists::lookup`, `check_generated_major`,
`build_rec_lvls_list`, `canonical_rules_at_pos`), exact call-list containment, and heap extensions. -/
inductive GenRecsTrace (rc block locator originals flat own family count np bnl off : SV) :
    SV → SV → SV → Heap F → Heap F → List (Call F) → Prop where
  | nil {todo k form h}
      (ldNil : loadValue h todo = .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Nil" []))
      (complete : k = count) :
      GenRecsTrace rc block locator originals flat own family count np bnl off todo k form h h []
  | cons {todo k form addr tail ptr ci nl ty params ni motives minors rules kbit uns owner slot
          rHdr expected aux args levels rMaj target pnl pty pnp pni nc puns pblk pidx
          elim lvls nextForm nextK
          h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h'
          csCi csHdr csLookup csMaj csParent csLvls csCanon csRest cs}
      (ldCons : loadValue h todo =
        .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Cons" [addr, tail]))
      (obsCi : ObsFn W "Ingress::get_ci" [addr] h ptr h₁ csCi)
      (ldCi : loadValue h₁ ptr = .ok ci)
      (ciShape : ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl, ty, params, ni, motives, minors, rules, kbit, uns, owner, slot])
      (obsHdr : ObsFn W "KernelModeled::check_generated_header"
        [rc, block, locator, originals, family, addr, count, np, bnl, off, k, ci] h₁ rHdr h₂ csHdr)
      (hdr : Header rc block locator originals family addr count np bnl off k ci h₁)
      (obsLookup : ObsFn W
        Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
        [flat, k] h₂ (.tuple [expected, aux, args, levels]) h₃ csLookup)
      (obsMaj : ObsFn W "KernelModeled::check_generated_major"
        [ty, np, motives, minors, ni, expected, aux, args, levels] h₃ rMaj h₄ csMaj)
      (obsParent : ObsFn W "Ingress::get_ci" [expected] h₄ target h₅ csParent)
      (ldParent : loadValue h₅ target = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [pnl, pty, pnp, pni, nc, puns, pblk, pidx]))
      (allocElim :
        (off = .field 1 ∧ elim = .ptr (.enum "KernelTypes::KLevelNode") h₅.length ∧
          h₆ = h₅ ++ [.construct "KernelTypes::KLevelNode" "Param" [.field 0]]) ∨
        (off ≠ .field 1 ∧ elim = .ptr (.enum "KernelTypes::KLevelNode") h₅.length ∧
          h₆ = h₅ ++ [.construct "KernelTypes::KLevelNode" "Zero" []]))
      (obsLvls : ObsFn W "KernelCheck::build_rec_lvls_list" [nl, .field 0] h₆ lvls h₇ csLvls)
      (obsCanon : ObsFn W "KernelCheck::canonical_rules_at_pos"
        [rc, flat, k, nc, pblk, pidx, np, motives, minors, lvls, family, own, rules,
          ty, pty, pnl, pni, elim, off, form] h₇ nextForm h₈ csCanon)
      (hadd : Aiur.evalBinOp .add k (.field 1) = .ok nextK)
      (rest : GenRecsTrace rc block locator originals flat own family count np bnl off
        tail nextK nextForm h₈ h' csRest)
      (subCi : ∀ cl ∈ csCi, cl ∈ cs)
      (callHdr : ({name := "KernelModeled::check_generated_header", args := [rc, block, locator, originals, family, addr, count, np, bnl, off, k, ci], heap := h₁} : Call F) ∈ cs)
      (subHdr : ∀ cl ∈ csHdr, cl ∈ cs)
      (subLookup : ∀ cl ∈ csLookup, cl ∈ cs)
      (callMaj : ({name := "KernelModeled::check_generated_major", args := [ty, np, motives, minors, ni, expected, aux, args, levels], heap := h₃} : Call F) ∈ cs)
      (subMaj : ∀ cl ∈ csMaj, cl ∈ cs)
      (subParent : ∀ cl ∈ csParent, cl ∈ cs)
      (subLvls : ∀ cl ∈ csLvls, cl ∈ cs)
      (callCanon : ({name := "KernelCheck::canonical_rules_at_pos", args := [rc, flat, k, nc, pblk, pidx, np, motives, minors, lvls, family, own, rules, ty, pty, pnl, pni, elim, off, form], heap := h₇} : Call F) ∈ cs)
      (subCanon : ∀ cl ∈ csCanon, cl ∈ cs)
      (subRest : ∀ cl ∈ csRest, cl ∈ cs)
      (ext₁ : Heap.Extends h h₁)
      (ext₂ : Heap.Extends h₁ h₂)
      (ext₃ : Heap.Extends h₂ h₃)
      (ext₄ : Heap.Extends h₃ h₄)
      (ext₅ : Heap.Extends h₄ h₅)
      (ext₆ : Heap.Extends h₅ h₆)
      (ext₇ : Heap.Extends h₆ h₇)
      (ext₈ : Heap.Extends h₇ h₈)
      (extRest : Heap.Extends h₈ h') :
      GenRecsTrace rc block locator originals flat own family count np bnl off todo k form h h' cs

theorem GenRecsTrace.heap_extends {rc block locator originals flat own family count np bnl off todo k form : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (tr : GenRecsTrace rc block locator originals flat own family count np bnl off todo k form h h' cs) :
    Heap.Extends h h' := by
  match tr with
  | .nil _ _ => exact Heap.Extends.refl _
  | .cons (ext₁ := e1) (ext₂ := e2) (ext₃ := e3) (ext₄ := e4) (ext₅ := e5)
      (ext₆ := e6) (ext₇ := e7) (ext₈ := e8) (extRest := eR) .. =>
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans eR)))))))

theorem GenRecsTrace.toSlots {rc block locator originals flat own family count np bnl off todo k form : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (tr : GenRecsTrace rc block locator originals flat own family count np bnl off todo k form h h' cs) :
    Slots rc block locator originals flat own family count np bnl off todo k form h h' := by
  induction tr with
  | nil ldNil complete => exact .done ldNil complete
  | cons ldCons obsCi ldCi ciShape obsHdr hdr obsLookup obsMaj obsParent ldParent
      _ obsLvls obsCanon hadd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact .next ldCons ⟨_, obsCi⟩ ldCi ciShape hdr ⟨_, obsHdr⟩ ⟨_, obsLookup⟩ ⟨_, obsMaj⟩
      ⟨_, obsParent⟩ ldParent ⟨_, obsLvls⟩ ⟨_, obsCanon⟩ hadd ih

theorem extract_check_generated_recs
    {rc block locator originals flat own family todo count np bnl off k form r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_generated_recs"
      [rc, block, locator, originals, flat, own, family, todo, count, np, bnl, off, k, form]
      h r h' cs) :
    GenRecsTrace rc block locator originals flat own family count np bnl off todo k form h h' cs := by
  match «KernelModeled::check_generated_recs».obs ev with
  | .Nil (ld_bolbylmd := ldNil) (heq_jgemhqwu := complete) (he_gcukvwpy := hh) (hc_juzzikeo := hcs) .. =>
    subst hh hcs
    exact .nil ldNil complete
  | .Cons (ld_bolbylmd := ldCons) (ev_gvplgghb := obsCi) (ld_wlteqzwl := ldCi)
      (ev_bkzerpmv := obsHdr) (ev_nmmhlzok := obsLookup) (ev_rzeezxjh := obsMaj)
      (ev_fcjknpdw := obsParent) (ld_chfoqvnw := ldParent) (sg_oilrznoi := segElim)
      (ev_ioyfqqok := obsLvls) (ev_gkizwbda := obsCanon) (op_oytmuboa := hadd)
      (ev_edzjiadz := obsRest) (hc_gtnunfxa := hcs) .. =>
    have rest := extract_check_generated_recs obsRest
    match segElim with
    | .n1 (hv_ovgxfumn := h1) (he_qxsnxvkr := hr) (hm_nylvawtz := hm) (hc_rerjhvxe := _) =>
      exact .cons ldCons obsCi ldCi rfl obsHdr (header obsHdr) obsLookup obsMaj obsParent ldParent
        (.inl ⟨h1, hr, hm⟩) obsLvls obsCanon hadd rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        obsCi.heap_extends obsHdr.heap_extends obsLookup.heap_extends obsMaj.heap_extends
        obsParent.heap_extends (heap_extends_append hm) obsLvls.heap_extends obsCanon.heap_extends rest.heap_extends
    | .other (hne_skrtosco := hne) (he_aligpfpl := hr) (hm_gkuczwro := hm) (hc_qxwmjtbg := _) =>
      exact .cons ldCons obsCi ldCi rfl obsHdr (header obsHdr) obsLookup obsMaj obsParent ldParent
        (.inr ⟨hne, hr, hm⟩) obsLvls obsCanon hadd rest
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (by rw [hcs]; simp)
        (fun cl hcl => by rw [hcs]; simp [hcl])
        (fun cl hcl => by rw [hcs]; simp [hcl])
        obsCi.heap_extends obsHdr.heap_extends obsLookup.heap_extends obsMaj.heap_extends
        obsParent.heap_extends (heap_extends_append hm) obsLvls.heap_extends obsCanon.heap_extends rest.heap_extends
termination_by cs.length
decreasing_by rw [hcs]; simp; omega

/-! ## Section 5: `check_family_refs` -/

/-- Unwound trace of `KernelModeled::check_family_refs`. -/
structure FamilyRefsTrace (rc block recAddr : SV) (h h' : Heap F) (cs : List (Call F)) : Type where
  w1 : SV
  w2 : SV
  refs : SV
  w3 : SV
  w4 : SV
  used : SV
  rSafe : SV
  rFrom : SV
  h₁ : Heap F
  h₂ : Heap F
  h₃ : Heap F
  csLoad : List (Call F)
  csIdxs : List (Call F)
  csSafe : List (Call F)
  csFrom : List (Call F)
  obsLoad : ObsFn W "Ingress::load_verified_constant" [recAddr] h
    (.construct "Ixon::Constant" "Mk" [w1, w2, refs, w3, w4]) h₁ csLoad
  obsIdxs : ObsFn W "KernelClaim::const_idxs_of"
    [.construct "Ixon::Constant" "Mk" [w1, w2, refs, w3, w4]] h₁ used h₂ csIdxs
  obsSafe : ObsFn W "KernelModeled::assert_inner_refs_safe" [rc, refs, used] h₂ rSafe h₃ csSafe
  obsFrom : ObsFn W "KernelModeled::check_family_refs_from" [rc, block, refs, used, .field 0] h₃ rFrom h' csFrom
  subLoad : ∀ cl ∈ csLoad, cl ∈ cs
  subIdxs : ∀ cl ∈ csIdxs, cl ∈ cs
  callSafe : ({name := "KernelModeled::assert_inner_refs_safe", args := [rc, refs, used], heap := h₂} : Call F) ∈ cs
  subSafe : ∀ cl ∈ csSafe, cl ∈ cs
  callFrom : ({name := "KernelModeled::check_family_refs_from", args := [rc, block, refs, used, .field 0], heap := h₃} : Call F) ∈ cs
  subFrom : ∀ cl ∈ csFrom, cl ∈ cs
  ext₁ : Heap.Extends h h₁
  ext₂ : Heap.Extends h₁ h₂
  ext₃ : Heap.Extends h₂ h₃
  ext₄ : Heap.Extends h₃ h'

theorem FamilyRefsTrace.heap_extends {rc block recAddr : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : FamilyRefsTrace rc block recAddr h h' cs) : Heap.Extends h h' :=
  tr.ext₁.trans (tr.ext₂.trans (tr.ext₃.trans tr.ext₄))

theorem extract_check_family_refs {rc block recAddr r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_family_refs" [rc, block, recAddr] h r h' cs) :
    Nonempty (FamilyRefsTrace rc block recAddr h h' cs) := by
  match «KernelModeled::check_family_refs».obs ev with
  | .run (ev_crkizsgj := obsLoad) (ev_hrjqjhbj := obsIdxs) (ev_cibsergi := obsSafe)
      (ev_gpjwpkhv := obsFrom) (hc_sgljalbe := hcs) .. =>
    exact ⟨{
      w1 := _, w2 := _, refs := _, w3 := _, w4 := _, used := _, rSafe := _, rFrom := _,
      h₁ := _, h₂ := _, h₃ := _, csLoad := _, csIdxs := _, csSafe := _, csFrom := _,
      obsLoad := obsLoad
      obsIdxs := obsIdxs
      obsSafe := obsSafe
      obsFrom := obsFrom
      subLoad := fun cl hcl => by rw [hcs]; simp [hcl]
      subIdxs := fun cl hcl => by rw [hcs]; simp [hcl]
      callSafe := by rw [hcs]; simp
      subSafe := fun cl hcl => by rw [hcs]; simp [hcl]
      callFrom := by rw [hcs]; simp
      subFrom := fun cl hcl => by rw [hcs]; simp [hcl]
      ext₁ := obsLoad.heap_extends
      ext₂ := obsIdxs.heap_extends
      ext₃ := obsSafe.heap_extends
      ext₄ := obsFrom.heap_extends
    }⟩

/-! ## Section 6: `check_family` and `check_modeled_block` -/

/-- Branch for `classes` in `KernelModeled::check_family`:
either `off = 0` and `classes = flat`, or `off ≠ 0` and `reconstruct_flat [block, 0]` is observed. -/
inductive ClassesBranch (block off flat : SV) :
    SV → Heap F → Heap F → List (Call F) → Prop where
  | same {h} (hoff : off = .field 0) : ClassesBranch block off flat flat h h []
  | reconstructed {classes h h' csRec}
      (hoff : off ≠ .field 0)
      (obsRec : ObsFn W "KernelModeled::reconstruct_flat" [block, .field 0] h classes h' csRec)
      (ext : Heap.Extends h h') :
      ClassesBranch block off flat classes h h'
        ({ name := "KernelModeled::reconstruct_flat", args := [block, .field 0], heap := h } :: csRec)

theorem ClassesBranch.heap_extends {block off flat classes : SV} {h h' : Heap F} {cs : List (Call F)}
    (b : ClassesBranch block off flat classes h h' cs) : Heap.Extends h h' := by
  cases b with
  | same _ => exact Heap.Extends.refl _
  | reconstructed _ _ ext => exact ext

/-- Complete stage-by-stage trace of `KernelModeled::check_family`, exposing every stage
observation, nested stage trace, call-list containment in `cs`, and `Heap.Extends` chain. -/
structure FamilyTrace (rc block recBlock : SV) (h : Heap F) (r : SV) (h' : Heap F)
    (cs : List (Call F)) : Type where
  clean : SV
  ordered : SV
  members : SV
  sharing : SV
  refs : SV
  univs : SV
  annotations : SV
  nTypes : SV
  np : SV
  originals : SV
  rNoTypeRole : SV
  bnl : SV
  off : SV
  rOrig : SV
  recs : SV
  candidate : SV
  flat : SV
  n : SV
  rNoRole : SV
  ptrFirst : SV
  first : SV
  wf1 : SV
  wf2 : SV
  ni0 : SV
  wf4 : SV
  wf5 : SV
  wf6 : SV
  wf7 : SV
  npNi0 : SV
  blockLevel : SV
  wPeel : SV
  params : SV
  classes : SV
  rAux : SV
  rRefs : SV
  own : SV
  -- Intermediate heaps along the sequential execution of `check_family`
  h₁ : Heap F
  h₂ : Heap F
  h₃ : Heap F
  h₄ : Heap F
  h₅ : Heap F
  h₆ : Heap F
  h₇ : Heap F
  h₈ : Heap F
  h₉ : Heap F
  h₁₀ : Heap F
  h₁₁ : Heap F
  h₁₂ : Heap F
  h₁₃ : Heap F
  h₁₄ : Heap F
  h₁₅ : Heap F
  h₁₆ : Heap F
  h₁₇ : Heap F
  h₁₈ : Heap F
  h₁₈a : Heap F
  h₁₈b : Heap F
  h₁₈' : Heap F
  h₁₉ : Heap F
  h₂₀ : Heap F
  h₂₁ : Heap F
  h₂₂ : Heap F
  h₂₃ : Heap F
  h₂₄ : Heap F
  -- Stage call lists
  csClean : List (Call F)
  csOrder : List (Call F)
  csLoad : List (Call F)
  csLenMembers : List (Call F)
  csIndcCount : List (Call F)
  csNparams : List (Call F)
  csOrigAddrs : List (Call F)
  csNoTypeRole : List (Call F)
  csBlockElim : List (Call F)
  csOriginals : List (Call F)
  csFamilyRecs : List (Call F)
  csFlatBlock : List (Call F)
  csNestedAux : List (Call F)
  csLenFlat : List (Call F)
  csLt1 : List (Call F)
  csLenRecs : List (Call F)
  csNoRole : List (Call F)
  csFirst : List (Call F)
  csBlockLevel : List (Call F)
  csPeelParams : List (Call F)
  csClasses : List (Call F)
  csLenClasses : List (Call F)
  csAuxClasses : List (Call F)
  csFamilyRefs : List (Call F)
  csOwnParams : List (Call F)
  csGenRecs : List (Call F)
  -- Stage observations
  obsClean : ObsFn W "KernelRoles::role_ctx_without_axioms" [rc] h clean h₁ csClean
  obsOrder : ObsFn W "KernelRoles::assert_in_order" [clean, recBlock] h₁ ordered h₂ csOrder
  obsLoad : ObsFn W "Ingress::load_verified_constant" [block] h₂
    (.construct "Ixon::Constant" "Mk"
      [.construct "Ixon::ConstantInfo" "Muts" [members], sharing, refs, univs, annotations]) h₃ csLoad
  obsLenMembers : ObsFn W Names.«Lists::length<Ixon::MutConst>» [members] h₃ nTypes h₄ csLenMembers
  obsIndcCount : ObsFn W "KernelModeled::muts_indc_count" [members] h₄ nTypes h₅ csIndcCount
  obsNparams : ObsFn W "KernelModeled::block_nparams" [members] h₅ np h₆ csNparams
  obsOrigAddrs : ObsFn W "Ingress::build_recur_addrs" [members, block] h₆ originals h₇ csOrigAddrs
  obsNoTypeRole : ObsFn W "KernelModeled::assert_no_type_role" [clean, originals] h₇ rNoTypeRole h₈ csNoTypeRole
  obsBlockElim : ObsFn W "KernelModeled::block_elim" [clean, originals] h₈ (.tuple [bnl, off]) h₉ csBlockElim
  blockElimTrace : BlockElimTrace clean originals h₈ bnl off h₉ csBlockElim
  obsOriginals : ObsFn W "KernelModeled::check_originals"
    [clean, block, originals, np, bnl, .field 0] h₉ rOrig h₁₀ csOriginals
  originalsTrace : OriginalsTrace clean block np bnl originals (.field 0) h₉ h₁₀ csOriginals
  obsFamilyRecs : ObsFn W "KernelModeled::family_recs" [recBlock] h₁₀ recs h₁₁ csFamilyRecs
  obsFlatBlock : ObsFn W "KernelCheck::build_flat_block" [recBlock, block, off] h₁₁ candidate h₁₂ csFlatBlock
  obsNestedAux : ObsFn W "KernelModeled::check_nested_aux" [block, candidate, off] h₁₂ flat h₁₃ csNestedAux
  obsLenFlat : ObsFn W
    Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
    [flat] h₁₃ n h₁₄ csLenFlat
  obsLt1 : ObsFn W "UInt32::less_than_fields" [.field 1, n] h₁₄ (.field 1) h₁₅ csLt1
  obsLenRecs : ObsFn W Names.«Lists::length<&[Field; 32]>» [recs] h₁₅ n h₁₆ csLenRecs
  obsNoRole : ObsFn W "KernelModeled::assert_no_role" [clean, recs] h₁₆ rNoRole h₁₇ csNoRole
  obsFirst : ObsFn W "Ingress::get_ci_iprj" [block, .field 0] h₁₇ ptrFirst h₁₈ csFirst
  ldFirst : loadValue h₁₈ ptrFirst = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
    [wf1, first, wf2, ni0, wf4, wf5, wf6, wf7])
  haddNpNi0 : Aiur.evalBinOp .add np ni0 = .ok npNi0
  allocNilLvl : h₁₈a = h₁₈ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []]
  obsBlockLevel : ObsFn W "KernelCheck::get_result_sort_level"
    [clean, first, npNi0, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₁₈.length]
    h₁₈a blockLevel h₁₈b csBlockLevel
  allocNilParams : h₁₈' = h₁₈b ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []]
  obsPeelParams : ObsFn W "KernelCheck::peel_n_foralls_with_types"
    [first, np, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₁₈b.length]
    h₁₈' (.tuple [wPeel, params]) h₁₉ csPeelParams
  classesBranch : ClassesBranch block off flat classes h₁₉ h₂₀ csClasses
  obsLenClasses : ObsFn W
    Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
    [classes] h₂₀ n h₂₁ csLenClasses
  obsAuxClasses : ObsFn W "KernelModeled::check_auxiliary_classes" [clean, block, params, blockLevel, classes]
    h₂₁ rAux h₂₂ csAuxClasses
  auxClassesTrace : BlockAuxClassesTrace clean block params blockLevel classes h₂₁ h₂₂ csAuxClasses
  obsFamilyRefs : ObsFn W "KernelModeled::check_family_refs" [clean, block, recBlock]
    h₂₂ rRefs h₂₃ csFamilyRefs
  familyRefsTrace : FamilyRefsTrace clean block recBlock h₂₂ h₂₃ csFamilyRefs
  obsOwnParams : ObsFn W "KernelCheck::build_flat_own_params" [flat] h₂₃ own h₂₄ csOwnParams
  obsGenRecs : ObsFn W "KernelModeled::check_generated_recs"
    [clean, block, recBlock, originals, flat, own, recs, recs, n, np, bnl, off, .field 0, .field 0]
    h₂₄ r h' csGenRecs
  genRecsTrace : GenRecsTrace clean block recBlock originals flat own recs n np bnl off
    recs (.field 0) (.field 0) h₂₄ h' csGenRecs
  -- Direct call membership & call-list containment in `cs`
  callClean : ({name := "KernelRoles::role_ctx_without_axioms", args := [rc], heap := h} : Call F) ∈ cs
  subClean : ∀ cl ∈ csClean, cl ∈ cs
  subOrder : ∀ cl ∈ csOrder, cl ∈ cs
  subLoad : ∀ cl ∈ csLoad, cl ∈ cs
  subLenMembers : ∀ cl ∈ csLenMembers, cl ∈ cs
  subIndcCount : ∀ cl ∈ csIndcCount, cl ∈ cs
  subNparams : ∀ cl ∈ csNparams, cl ∈ cs
  subOrigAddrs : ∀ cl ∈ csOrigAddrs, cl ∈ cs
  subNoTypeRole : ∀ cl ∈ csNoTypeRole, cl ∈ cs
  callBlockElim : ({name := "KernelModeled::block_elim", args := [clean, originals], heap := h₈} : Call F) ∈ cs
  subBlockElim : ∀ cl ∈ csBlockElim, cl ∈ cs
  callOriginals : ({name := "KernelModeled::check_originals", args := [clean, block, originals, np, bnl, .field 0], heap := h₉} : Call F) ∈ cs
  subOriginals : ∀ cl ∈ csOriginals, cl ∈ cs
  subFamilyRecs : ∀ cl ∈ csFamilyRecs, cl ∈ cs
  subFlatBlock : ∀ cl ∈ csFlatBlock, cl ∈ cs
  subNestedAux : ∀ cl ∈ csNestedAux, cl ∈ cs
  subLenFlat : ∀ cl ∈ csLenFlat, cl ∈ cs
  subLt1 : ∀ cl ∈ csLt1, cl ∈ cs
  subLenRecs : ∀ cl ∈ csLenRecs, cl ∈ cs
  subNoRole : ∀ cl ∈ csNoRole, cl ∈ cs
  subFirst : ∀ cl ∈ csFirst, cl ∈ cs
  callBlockLevel : ({name := "KernelCheck::get_result_sort_level", args := [clean, first, npNi0, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₁₈.length], heap := h₁₈a} : Call F) ∈ cs
  subBlockLevel : ∀ cl ∈ csBlockLevel, cl ∈ cs
  subPeelParams : ∀ cl ∈ csPeelParams, cl ∈ cs
  subClasses : ∀ cl ∈ csClasses, cl ∈ cs
  subLenClasses : ∀ cl ∈ csLenClasses, cl ∈ cs
  callAuxClasses : ({name := "KernelModeled::check_auxiliary_classes", args := [clean, block, params, blockLevel, classes], heap := h₂₁} : Call F) ∈ cs
  subAuxClasses : ∀ cl ∈ csAuxClasses, cl ∈ cs
  callFamilyRefs : ({name := "KernelModeled::check_family_refs", args := [clean, block, recBlock], heap := h₂₂} : Call F) ∈ cs
  subFamilyRefs : ∀ cl ∈ csFamilyRefs, cl ∈ cs
  subOwnParams : ∀ cl ∈ csOwnParams, cl ∈ cs
  callGenRecs : ({name := "KernelModeled::check_generated_recs", args := [clean, block, recBlock, originals, flat, own, recs, recs, n, np, bnl, off, .field 0, .field 0], heap := h₂₄} : Call F) ∈ cs
  subGenRecs : ∀ cl ∈ csGenRecs, cl ∈ cs
  -- Step-by-step heap extension chain
  ext₁ : Heap.Extends h h₁
  ext₂ : Heap.Extends h₁ h₂
  ext₃ : Heap.Extends h₂ h₃
  ext₄ : Heap.Extends h₃ h₄
  ext₅ : Heap.Extends h₄ h₅
  ext₆ : Heap.Extends h₅ h₆
  ext₇ : Heap.Extends h₆ h₇
  ext₈ : Heap.Extends h₇ h₈
  ext₉ : Heap.Extends h₈ h₉
  ext₁₀ : Heap.Extends h₉ h₁₀
  ext₁₁ : Heap.Extends h₁₀ h₁₁
  ext₁₂ : Heap.Extends h₁₁ h₁₂
  ext₁₃ : Heap.Extends h₁₂ h₁₃
  ext₁₄ : Heap.Extends h₁₃ h₁₄
  ext₁₅ : Heap.Extends h₁₄ h₁₅
  ext₁₆ : Heap.Extends h₁₅ h₁₆
  ext₁₇ : Heap.Extends h₁₆ h₁₇
  ext₁₈ : Heap.Extends h₁₇ h₁₈
  ext₁₈a : Heap.Extends h₁₈ h₁₈a
  ext₁₈b : Heap.Extends h₁₈a h₁₈b
  ext₁₈' : Heap.Extends h₁₈b h₁₈'
  ext₁₉ : Heap.Extends h₁₈' h₁₉
  ext₂₀ : Heap.Extends h₁₉ h₂₀
  ext₂₁ : Heap.Extends h₂₀ h₂₁
  ext₂₂ : Heap.Extends h₂₁ h₂₂
  ext₂₃ : Heap.Extends h₂₂ h₂₃
  ext₂₄ : Heap.Extends h₂₃ h₂₄
  ext₂₅ : Heap.Extends h₂₄ h'

theorem FamilyTrace.extToBlockElim {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : FamilyTrace rc block recBlock h r h' cs) : Heap.Extends h tr.h₈ :=
  tr.ext₁.trans <| tr.ext₂.trans <| tr.ext₃.trans <| tr.ext₄.trans <|
  tr.ext₅.trans <| tr.ext₆.trans <| tr.ext₇.trans tr.ext₈

theorem FamilyTrace.extToOriginals {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : FamilyTrace rc block recBlock h r h' cs) : Heap.Extends h tr.h₉ :=
  tr.extToBlockElim.trans tr.ext₉

theorem FamilyTrace.extToAuxClasses {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : FamilyTrace rc block recBlock h r h' cs) : Heap.Extends h tr.h₂₁ :=
  tr.extToOriginals.trans <| tr.ext₁₀.trans <| tr.ext₁₁.trans <| tr.ext₁₂.trans <|
  tr.ext₁₃.trans <| tr.ext₁₄.trans <| tr.ext₁₅.trans <| tr.ext₁₆.trans <|
  tr.ext₁₇.trans <| tr.ext₁₈.trans <| tr.ext₁₈a.trans <| tr.ext₁₈b.trans <| tr.ext₁₈'.trans <|
  tr.ext₁₉.trans <| tr.ext₂₀.trans tr.ext₂₁

theorem FamilyTrace.extToFamilyRefs {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : FamilyTrace rc block recBlock h r h' cs) : Heap.Extends h tr.h₂₂ :=
  tr.extToAuxClasses.trans tr.ext₂₂

theorem FamilyTrace.extToGenRecs {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : FamilyTrace rc block recBlock h r h' cs) : Heap.Extends h tr.h₂₄ :=
  tr.extToFamilyRefs.trans (tr.ext₂₃.trans tr.ext₂₄)

theorem FamilyTrace.heap_extends {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : FamilyTrace rc block recBlock h r h' cs) : Heap.Extends h h' :=
  tr.extToGenRecs.trans tr.ext₂₅

/-- Direct `peers_agree` extraction from `FamilyTrace` with call containment in `cs` and
heap extensions from `h` to `peers_agree` and to `h'`. -/
theorem FamilyTrace.peers_agree_stage {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : FamilyTrace rc block recBlock h r h' cs) :
    ObsFn W "KernelModeled::peers_agree"
      [tr.clean, tr.originals, tr.bnl, tr.blockElimTrace.lvl0]
      tr.blockElimTrace.h₂ tr.blockElimTrace.rPeers tr.blockElimTrace.h₃ tr.blockElimTrace.csPeers ∧
    (∀ cl ∈ tr.blockElimTrace.csPeers, cl ∈ cs) ∧
    Heap.Extends h tr.blockElimTrace.h₂ ∧
    Heap.Extends tr.blockElimTrace.h₂ tr.blockElimTrace.h₃ ∧
    Heap.Extends tr.blockElimTrace.h₃ h' := by
  refine ⟨tr.blockElimTrace.obsPeers,
    fun cl hcl => tr.subBlockElim cl (tr.blockElimTrace.subPeers cl hcl),
    tr.extToBlockElim.trans tr.blockElimTrace.extToPeers,
    tr.blockElimTrace.ext₃,
    tr.blockElimTrace.ext₄.trans ?_⟩
  exact tr.ext₁₀.trans <| tr.ext₁₁.trans <| tr.ext₁₂.trans <| tr.ext₁₃.trans <|
    tr.ext₁₄.trans <| tr.ext₁₅.trans <| tr.ext₁₆.trans <| tr.ext₁₇.trans <|
    tr.ext₁₈.trans <| tr.ext₁₈a.trans <| tr.ext₁₈b.trans <| tr.ext₁₈'.trans <| tr.ext₁₉.trans <|
    tr.ext₂₀.trans <| tr.ext₂₁.trans <| tr.ext₂₂.trans <| tr.ext₂₃.trans <| tr.ext₂₄.trans tr.ext₂₅

theorem extract_check_family {rc block recBlock r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_family" [rc, block, recBlock] h r h' cs) :
    Nonempty (FamilyTrace rc block recBlock h r h' cs) := by
  match «KernelModeled::check_family».obs ev with
  | .run (ev_spdgszmw := obsClean) (ev_yqjbwijz := obsOrder) (ev_tffdhkaf := obsLoad)
      (ev601 := obsLenMembers) (ev634 := obsIndcCount) (heq650 := hindcEq)
      (ev664 := obsNparams) (ev_fhwfbkbu := obsOrigAddrs) (ev_srfmazjk := obsNoTypeRole)
      (ev_khhwlndz := obsBlockElim) (ev_gewhgzoi := obsOriginals)
      (ev_yqufphbw := obsFamilyRecs) (ev_sxtmabtd := obsFlatBlock)
      (ev_pwnldugi := obsNestedAux) (ev_wgrdxpxq := obsLenFlat)
      (ev_dowjzuoi := obsLt1) (heq_rkkyjofg := hlt1)
      (ev_qpbvzkmv := obsLenRecs) (heq_nogwvvze := hlenRecs)
      (ev_ursqbimm := obsNoRole) (ev_dhyobyei := obsFirst) (ld_ydfodtmq := ldFirst)
      (op_kokmpetm := haddNpNi0) (hm_vjnynkbf := allocNilLvl) (ev_hfldupyl := obsBlockLevel)
      (hm_mpzffpar := allocNilParams) (ev_jklmnquz := obsPeelParams)
      (sg_amvlpzzv := segClasses) (ev_vyyljjue := obsLenClasses)
      (heq_gvjpucug := hlenClasses) (ev_fjigjolm := obsAuxClasses)
      (ev_txlftlfq := obsFamilyRefs) (ev_mijgdqjt := obsOwnParams)
      (ev_eyycsyxm := obsGenRecs) (hc1474 := hcs) .. =>
    rw [hindcEq] at obsIndcCount
    rw [hlt1] at obsLt1
    rw [hlenRecs] at obsLenRecs
    rw [hlenClasses] at obsLenClasses
    obtain ⟨trElim⟩ := extract_block_elim obsBlockElim
    obtain ⟨trRefs⟩ := extract_check_family_refs obsFamilyRefs
    match segClasses with
    | .n0 (hv_fcstnhhv := hoff) (he_mxqxpjhn := hcls) (he_mbothnfu := hh) (hc_mokilhze := hcsC) .. =>
      subst hcls hh hcsC
      exact ⟨{
        clean := _, ordered := _, members := _, sharing := _, refs := _, univs := _, annotations := _,
        nTypes := _, np := _, originals := _, rNoTypeRole := _, bnl := _, off := _, rOrig := _,
        recs := _, candidate := _, flat := _, n := _, rNoRole := _, ptrFirst := _, first := _,
        wf1 := _, wf2 := _, ni0 := _, wf4 := _, wf5 := _, wf6 := _, wf7 := _, npNi0 := _,
        blockLevel := _, wPeel := _,
        params := _, classes := _, rAux := _, rRefs := _, own := _,
        h₁ := _, h₂ := _, h₃ := _, h₄ := _, h₅ := _, h₆ := _, h₇ := _, h₈ := _, h₉ := _,
        h₁₀ := _, h₁₁ := _, h₁₂ := _, h₁₃ := _, h₁₄ := _, h₁₅ := _, h₁₆ := _, h₁₇ := _,
        h₁₈ := _, h₁₈a := _, h₁₈b := _, h₁₈' := _, h₁₉ := _, h₂₀ := _, h₂₁ := _, h₂₂ := _, h₂₃ := _, h₂₄ := _,
        csClean := _, csOrder := _, csLoad := _, csLenMembers := _, csIndcCount := _, csNparams := _,
        csOrigAddrs := _, csNoTypeRole := _, csBlockElim := _, csOriginals := _, csFamilyRecs := _,
        csFlatBlock := _, csNestedAux := _, csLenFlat := _, csLt1 := _, csLenRecs := _, csNoRole := _,
        csFirst := _, csBlockLevel := _, csPeelParams := _, csClasses := _, csLenClasses := _, csAuxClasses := _,
        csFamilyRefs := _, csOwnParams := _, csGenRecs := _,
        obsClean := obsClean
        obsOrder := obsOrder
        obsLoad := obsLoad
        obsLenMembers := obsLenMembers
        obsIndcCount := obsIndcCount
        obsNparams := obsNparams
        obsOrigAddrs := obsOrigAddrs
        obsNoTypeRole := obsNoTypeRole
        obsBlockElim := obsBlockElim
        blockElimTrace := trElim
        obsOriginals := obsOriginals
        originalsTrace := extract_check_originals obsOriginals
        obsFamilyRecs := obsFamilyRecs
        obsFlatBlock := obsFlatBlock
        obsNestedAux := obsNestedAux
        obsLenFlat := obsLenFlat
        obsLt1 := obsLt1
        obsLenRecs := obsLenRecs
        obsNoRole := obsNoRole
        obsFirst := obsFirst
        ldFirst := ldFirst
        haddNpNi0 := haddNpNi0
        allocNilLvl := allocNilLvl
        obsBlockLevel := obsBlockLevel
        allocNilParams := allocNilParams
        obsPeelParams := obsPeelParams
        classesBranch := .same hoff
        obsLenClasses := obsLenClasses
        obsAuxClasses := obsAuxClasses
        auxClassesTrace := extract_block_auxiliary_classes obsAuxClasses
        obsFamilyRefs := obsFamilyRefs
        familyRefsTrace := trRefs
        obsOwnParams := obsOwnParams
        obsGenRecs := obsGenRecs
        genRecsTrace := extract_check_generated_recs obsGenRecs
        callClean := by rw [hcs]; simp
        subClean := fun cl hcl => by rw [hcs]; simp [hcl]
        subOrder := fun cl hcl => by rw [hcs]; simp [hcl]
        subLoad := fun cl hcl => by rw [hcs]; simp [hcl]
        subLenMembers := fun cl hcl => by rw [hcs]; simp [hcl]
        subIndcCount := fun cl hcl => by rw [hcs]; simp [hcl]
        subNparams := fun cl hcl => by rw [hcs]; simp [hcl]
        subOrigAddrs := fun cl hcl => by rw [hcs]; simp [hcl]
        subNoTypeRole := fun cl hcl => by rw [hcs]; simp [hcl]
        callBlockElim := by rw [hcs]; simp
        subBlockElim := fun cl hcl => by rw [hcs]; simp [hcl]
        callOriginals := by rw [hcs]; simp
        subOriginals := fun cl hcl => by rw [hcs]; simp [hcl]
        subFamilyRecs := fun cl hcl => by rw [hcs]; simp [hcl]
        subFlatBlock := fun cl hcl => by rw [hcs]; simp [hcl]
        subNestedAux := fun cl hcl => by rw [hcs]; simp [hcl]
        subLenFlat := fun cl hcl => by rw [hcs]; simp [hcl]
        subLt1 := fun cl hcl => by rw [hcs]; simp [hcl]
        subLenRecs := fun cl hcl => by rw [hcs]; simp [hcl]
        subNoRole := fun cl hcl => by rw [hcs]; simp [hcl]
        subFirst := fun cl hcl => by rw [hcs]; simp [hcl]
        callBlockLevel := by rw [hcs]; simp
        subBlockLevel := fun cl hcl => by rw [hcs]; simp [hcl]
        subPeelParams := fun cl hcl => by rw [hcs]; simp [hcl]
        subClasses := fun _ h => nomatch h
        subLenClasses := fun cl hcl => by rw [hcs]; simp [hcl]
        callAuxClasses := by rw [hcs]; simp
        subAuxClasses := fun cl hcl => by rw [hcs]; simp [hcl]
        callFamilyRefs := by rw [hcs]; simp
        subFamilyRefs := fun cl hcl => by rw [hcs]; simp [hcl]
        subOwnParams := fun cl hcl => by rw [hcs]; simp [hcl]
        callGenRecs := by rw [hcs]; simp
        subGenRecs := fun cl hcl => by rw [hcs]; simp [hcl]
        ext₁ := obsClean.heap_extends
        ext₂ := obsOrder.heap_extends
        ext₃ := obsLoad.heap_extends
        ext₄ := obsLenMembers.heap_extends
        ext₅ := obsIndcCount.heap_extends
        ext₆ := obsNparams.heap_extends
        ext₇ := obsOrigAddrs.heap_extends
        ext₈ := obsNoTypeRole.heap_extends
        ext₉ := obsBlockElim.heap_extends
        ext₁₀ := obsOriginals.heap_extends
        ext₁₁ := obsFamilyRecs.heap_extends
        ext₁₂ := obsFlatBlock.heap_extends
        ext₁₃ := obsNestedAux.heap_extends
        ext₁₄ := obsLenFlat.heap_extends
        ext₁₅ := obsLt1.heap_extends
        ext₁₆ := obsLenRecs.heap_extends
        ext₁₇ := obsNoRole.heap_extends
        ext₁₈ := obsFirst.heap_extends
        ext₁₈a := heap_extends_append allocNilLvl
        ext₁₈b := obsBlockLevel.heap_extends
        ext₁₈' := heap_extends_append allocNilParams
        ext₁₉ := obsPeelParams.heap_extends
        ext₂₀ := Heap.Extends.refl _
        ext₂₁ := obsLenClasses.heap_extends
        ext₂₂ := obsAuxClasses.heap_extends
        ext₂₃ := obsFamilyRefs.heap_extends
        ext₂₄ := obsOwnParams.heap_extends
        ext₂₅ := obsGenRecs.heap_extends
      }⟩
    | .other (hne_ociepnnf := hoff) (ev_dnmtlibl := obsRec) (hc_sqhqmepr := hcsC) .. =>
      exact ⟨{
        clean := _, ordered := _, members := _, sharing := _, refs := _, univs := _, annotations := _,
        nTypes := _, np := _, originals := _, rNoTypeRole := _, bnl := _, off := _, rOrig := _,
        recs := _, candidate := _, flat := _, n := _, rNoRole := _, ptrFirst := _, first := _,
        wf1 := _, wf2 := _, ni0 := _, wf4 := _, wf5 := _, wf6 := _, wf7 := _, npNi0 := _,
        blockLevel := _, wPeel := _,
        params := _, classes := _, rAux := _, rRefs := _, own := _,
        h₁ := _, h₂ := _, h₃ := _, h₄ := _, h₅ := _, h₆ := _, h₇ := _, h₈ := _, h₉ := _,
        h₁₀ := _, h₁₁ := _, h₁₂ := _, h₁₃ := _, h₁₄ := _, h₁₅ := _, h₁₆ := _, h₁₇ := _,
        h₁₈ := _, h₁₈a := _, h₁₈b := _, h₁₈' := _, h₁₉ := _, h₂₀ := _, h₂₁ := _, h₂₂ := _, h₂₃ := _, h₂₄ := _,
        csClean := _, csOrder := _, csLoad := _, csLenMembers := _, csIndcCount := _, csNparams := _,
        csOrigAddrs := _, csNoTypeRole := _, csBlockElim := _, csOriginals := _, csFamilyRecs := _,
        csFlatBlock := _, csNestedAux := _, csLenFlat := _, csLt1 := _, csLenRecs := _, csNoRole := _,
        csFirst := _, csBlockLevel := _, csPeelParams := _, csClasses := _, csLenClasses := _, csAuxClasses := _,
        csFamilyRefs := _, csOwnParams := _, csGenRecs := _,
        obsClean := obsClean
        obsOrder := obsOrder
        obsLoad := obsLoad
        obsLenMembers := obsLenMembers
        obsIndcCount := obsIndcCount
        obsNparams := obsNparams
        obsOrigAddrs := obsOrigAddrs
        obsNoTypeRole := obsNoTypeRole
        obsBlockElim := obsBlockElim
        blockElimTrace := trElim
        obsOriginals := obsOriginals
        originalsTrace := extract_check_originals obsOriginals
        obsFamilyRecs := obsFamilyRecs
        obsFlatBlock := obsFlatBlock
        obsNestedAux := obsNestedAux
        obsLenFlat := obsLenFlat
        obsLt1 := obsLt1
        obsLenRecs := obsLenRecs
        obsNoRole := obsNoRole
        obsFirst := obsFirst
        ldFirst := ldFirst
        haddNpNi0 := haddNpNi0
        allocNilLvl := allocNilLvl
        obsBlockLevel := obsBlockLevel
        allocNilParams := allocNilParams
        obsPeelParams := obsPeelParams
        classesBranch := .reconstructed hoff obsRec obsRec.heap_extends
        obsLenClasses := obsLenClasses
        obsAuxClasses := obsAuxClasses
        auxClassesTrace := extract_block_auxiliary_classes obsAuxClasses
        obsFamilyRefs := obsFamilyRefs
        familyRefsTrace := trRefs
        obsOwnParams := obsOwnParams
        obsGenRecs := obsGenRecs
        genRecsTrace := extract_check_generated_recs obsGenRecs
        callClean := by rw [hcs]; simp
        subClean := fun cl hcl => by rw [hcs]; simp [hcl]
        subOrder := fun cl hcl => by rw [hcs]; simp [hcl]
        subLoad := fun cl hcl => by rw [hcs]; simp [hcl]
        subLenMembers := fun cl hcl => by rw [hcs]; simp [hcl]
        subIndcCount := fun cl hcl => by rw [hcs]; simp [hcl]
        subNparams := fun cl hcl => by rw [hcs]; simp [hcl]
        subOrigAddrs := fun cl hcl => by rw [hcs]; simp [hcl]
        subNoTypeRole := fun cl hcl => by rw [hcs]; simp [hcl]
        callBlockElim := by rw [hcs]; simp
        subBlockElim := fun cl hcl => by rw [hcs]; simp [hcl]
        callOriginals := by rw [hcs]; simp
        subOriginals := fun cl hcl => by rw [hcs]; simp [hcl]
        subFamilyRecs := fun cl hcl => by rw [hcs]; simp [hcl]
        subFlatBlock := fun cl hcl => by rw [hcs]; simp [hcl]
        subNestedAux := fun cl hcl => by rw [hcs]; simp [hcl]
        subLenFlat := fun cl hcl => by rw [hcs]; simp [hcl]
        subLt1 := fun cl hcl => by rw [hcs]; simp [hcl]
        subLenRecs := fun cl hcl => by rw [hcs]; simp [hcl]
        subNoRole := fun cl hcl => by rw [hcs]; simp [hcl]
        subFirst := fun cl hcl => by rw [hcs]; simp [hcl]
        callBlockLevel := by rw [hcs]; simp
        subBlockLevel := fun cl hcl => by rw [hcs]; simp [hcl]
        subPeelParams := fun cl hcl => by rw [hcs]; simp [hcl]
        subClasses := fun cl hcl => by
          rcases List.mem_cons.mp hcl with rfl | hcl
          · rw [hcs, hcsC]; simp
          · rw [hcs, hcsC]; simp [hcl]
        subLenClasses := fun cl hcl => by rw [hcs]; simp [hcl]
        callAuxClasses := by rw [hcs]; simp
        subAuxClasses := fun cl hcl => by rw [hcs]; simp [hcl]
        callFamilyRefs := by rw [hcs]; simp
        subFamilyRefs := fun cl hcl => by rw [hcs]; simp [hcl]
        subOwnParams := fun cl hcl => by rw [hcs]; simp [hcl]
        callGenRecs := by rw [hcs]; simp
        subGenRecs := fun cl hcl => by rw [hcs]; simp [hcl]
        ext₁ := obsClean.heap_extends
        ext₂ := obsOrder.heap_extends
        ext₃ := obsLoad.heap_extends
        ext₄ := obsLenMembers.heap_extends
        ext₅ := obsIndcCount.heap_extends
        ext₆ := obsNparams.heap_extends
        ext₇ := obsOrigAddrs.heap_extends
        ext₈ := obsNoTypeRole.heap_extends
        ext₉ := obsBlockElim.heap_extends
        ext₁₀ := obsOriginals.heap_extends
        ext₁₁ := obsFamilyRecs.heap_extends
        ext₁₂ := obsFlatBlock.heap_extends
        ext₁₃ := obsNestedAux.heap_extends
        ext₁₄ := obsLenFlat.heap_extends
        ext₁₅ := obsLt1.heap_extends
        ext₁₆ := obsLenRecs.heap_extends
        ext₁₇ := obsNoRole.heap_extends
        ext₁₈ := obsFirst.heap_extends
        ext₁₈a := heap_extends_append allocNilLvl
        ext₁₈b := obsBlockLevel.heap_extends
        ext₁₈' := heap_extends_append allocNilParams
        ext₁₉ := obsPeelParams.heap_extends
        ext₂₀ := obsRec.heap_extends
        ext₂₁ := obsLenClasses.heap_extends
        ext₂₂ := obsAuxClasses.heap_extends
        ext₂₃ := obsFamilyRefs.heap_extends
        ext₂₄ := obsOwnParams.heap_extends
        ext₂₅ := obsGenRecs.heap_extends
      }⟩

/-- Complete top-level trace of `KernelModeled::check_modeled_block`, combining
`KernelModeled::family_locator` with `FamilyTrace`, with exact call-list containment in `cs`
and heap extensions across all stages. -/
structure BlockTrace (rc block : SV) (h : Heap F) (r : SV) (h' : Heap F)
    (cs : List (Call F)) : Type where
  locator : SV
  hLoc : Heap F
  csLoc : List (Call F)
  csFam : List (Call F)
  obsLocator : ObsFn W "KernelModeled::family_locator" [block] h locator hLoc csLoc
  obsFamily : ObsFn W "KernelModeled::check_family" [rc, block, locator] hLoc r h' csFam
  family : FamilyTrace rc block locator hLoc r h' csFam
  callLocator : ({name := "KernelModeled::family_locator", args := [block], heap := h} : Call F) ∈ cs
  subLocator : ∀ cl ∈ csLoc, cl ∈ cs
  callFamily : ({name := "KernelModeled::check_family", args := [rc, block, locator], heap := hLoc} : Call F) ∈ cs
  subFamily : ∀ cl ∈ csFam, cl ∈ cs
  extLoc : Heap.Extends h hLoc
  extFam : Heap.Extends hLoc h'

theorem BlockTrace.heap_extends {rc block r : SV} {h h' : Heap F} {cs : List (Call F)}
    (tr : BlockTrace rc block h r h' cs) : Heap.Extends h h' :=
  tr.extLoc.trans tr.extFam

theorem BlockTrace.subStage {rc block r : SV} {h h' : Heap F} {cs csStage : List (Call F)}
    (tr : BlockTrace rc block h r h' cs) (hsub : ∀ cl ∈ csStage, cl ∈ tr.csFam) :
    ∀ cl ∈ csStage, cl ∈ cs :=
  fun cl hcl => tr.subFamily cl (hsub cl hcl)

theorem extract_check_modeled_block {rc block r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_modeled_block" [rc, block] h r h' cs) :
    Nonempty (BlockTrace rc block h r h' cs) := by
  match «KernelModeled::check_modeled_block».obs ev with
  | .run (ev_wnggyske := obsLoc) (ev55 := obsFam) (hc80 := hcs) .. =>
    obtain ⟨trFam⟩ := extract_check_family obsFam
    exact ⟨{
      locator := _, hLoc := _, csLoc := _, csFam := _,
      obsLocator := obsLoc
      obsFamily := obsFam
      family := trFam
      callLocator := by rw [hcs]; simp
      subLocator := fun cl hcl => by rw [hcs]; simp [hcl]
      callFamily := by rw [hcs]; simp
      subFamily := fun cl hcl => by rw [hcs]; simp [hcl]
      extLoc := obsLoc.heap_extends
      extFam := obsFam.heap_extends
    }⟩

/-- Extract `BlockTrace` for any `KernelModeled::check_modeled_block` call observed during
`IxVM::verify_claim`, with call-list containment in the top-level claim trace `cs`. -/
theorem verified_block_trace {digest result : SV} {h' : Heap F} {cs : List (Call F)}
    (run : ObsFn W "IxVM::verify_claim" [digest] [] result h' cs)
    {rc block : SV} {h : Heap F}
    (member : (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ cs) :
    ∃ r hEnd csBlock, (∀ cl ∈ csBlock, cl ∈ cs) ∧ Nonempty (BlockTrace rc block h r hEnd csBlock) := by
  obtain ⟨r, hEnd, csBlock, obs, sub⟩ := run.call_observed member
  exact ⟨r, hEnd, csBlock, sub, extract_check_modeled_block obs⟩

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.extract_check_modeled_ctor_guards [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_peers_agree_go [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_peers_agree [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_block_elim [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_projection_fields [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_originals [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_block_auxiliary_ctors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_block_auxiliary_classes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_generated_recs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_family_refs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_family [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_modeled_block [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.verified_block_trace [propext, Classical.choice, Quot.sound]
