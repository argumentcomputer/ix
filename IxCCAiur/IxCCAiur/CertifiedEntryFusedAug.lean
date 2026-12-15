import IxCCAiur.CertifiedEntryFusedExcept

/-! # Fused entry gate with library signatures and the standard `UInt32` helpers

`checkFusedChainExcept` types every function entering `InlineFuse` against `fnSigsOf fnsFL`,
which knows only the `UInt8`/`UInt32`/`UInt64`/`U8Byte` library signatures, and demands all four
`UInt32` helpers of `HelpersSelfContained` among them. A structured entry calls further library
functions (`Blake3::*`, stream and container primitives) and `TypedLower` emits the `UInt32`
helpers only on demand, so neither holds there. The chain here:

* types the functions under `fnSigsOfExt enums (fusedExtra s skip enums) fns`: the signatures
  of the non-`Prog`, non-generic library functions of the final source `s` whose result type is
  `ValOk`-trivial, so an extra callee's result needs no typing argument;
* runs the `InlineFuse` simulation on `fnsAug = fnsFL ++ missingStdU32Helpers fnsFL`, the
  field-lowered functions completed by the standard definitions of the absent helpers, and
  drops those helpers afterwards: the call-closed `fnsFL` never reaches them.

`s.world →(FieldLower post) W (fnsIF ++ appended) →(drop) W fnsIF →(InlineFuse) W fnsAug
  →(drop) W fnsFL →(FieldLower pre) W fnsRun`

with `W = unfusedWorldExcept skip s.world` and `fnsIF = pruneUnreachable roots
(optimizeFns fnsAug)`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedEntryFused

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Driver (F)
open Fir (Program FunId Fun)
open Fir.Shape (ShapeCert)
open TypedLower (LoweredProgram)
open BigNatLower (BigNatPlan)
open Lower (Fn qualified funName)
open BigNatChainBridge (BigBoundSoundRelative)
open InlineFuseProof (ValOk fnSigsOf fnSigsOfExt ExtraSigs isValOkTrivial overlayWorld
  overlayWorld_hasFns overlayWorld_providesFns checkInlineFuseSideCondExt
  checkInlineFuseSideCondExt_sound isProgQName isProgQName_qualified U32WorldSpec)
open InlineFuseDriverBridge (unfusedWorldExcept stripProgAndSkipWorld
  sameAuxWorld_unfusedWorldExcept checkLibNoProgCallsExcept checkHelpersSelfContained
  checkTypedTier libSelfContained_unfusedWorldExcept helpersSelfContained_unfusedWorldExcept)
open FieldLowerProof (ConstHelperSpec)
open CertifiedPassChain (RootLift EntryAbi CertifiedEntryLinked CertifiedBuildOptions
  checkCertifiedLinked)
open CertifiedEntryPost (checkFieldLowerTopExcept unfusedWorldExcept_prepare_other
  pruneUnreachable_sublist)
open CertifiedEntryGate (entryBigLowering checkFirChain firChain_of_check checkDeadJp
  deadJpStep_of_check checkConstFoldStep constFoldStep_of_check)

/-! ## `InlineFuse` with library signatures -/

/-- Library signatures available to the typing of the fused functions: those of the non-`Prog`,
non-generic functions of `s` outside `skip` with a `ValOk`-trivial result type. They are read
off `s` itself. -/
def fusedExtra (s : Generic.Source F) (skip : List String) (enums : List Aiur.Generic.EnumDecl) :
    ExtraSigs :=
  (InlineFuseProof.fnSigsOfSource s).filter fun e =>
    !skip.contains e.1 && isValOkTrivial enums e.2.2

/-- The checked source expands the input aliases of `Blake3::compress` to field arrays. The
field-word adapter builds those arrays with validated `UInt32` and `UInt8` values. This
certificate signature accepts those narrower inputs and retains the declared result type,
which `Blake3::pack_digest` consumes directly. -/
def blake3CompressInputs (extra : ExtraSigs) : ExtraSigs :=
  let word : Lower.Ty := .array .field 4
  let digest : Lower.Ty := .array word 8
  let flat : List Lower.Ty := [digest, .array word 16, .array .field 8, .field, .field]
  extra.map fun (name, args, result) =>
    if name == "Blake3::compress" && args == flat && result == digest then
      (name, [.array TypedRep.u32Ty 8, .array TypedRep.u32Ty 16, .array TypedRep.u8Ty 8,
        .field, .field], result)
    else (name, args, result)

private def fusedSideCond (s : Generic.Source F) (skip : List String)
    (enums : List Aiur.Generic.EnumDecl) (fns : List Fn) : Bool :=
  let base := fusedExtra s skip enums
  checkInlineFuseSideCondExt base enums fns ||
    (let refined := blake3CompressInputs base
     refined != base && checkInlineFuseSideCondExt refined enums fns)

private theorem fusedSideCond_witness {s : Generic.Source F} {skip : List String}
    {enums : List Aiur.Generic.EnumDecl} {fns : List Fn}
    (ok : fusedSideCond s skip enums fns = true) :
    ∃ extra, checkInlineFuseSideCondExt extra enums fns = true := by
  simp only [fusedSideCond, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with base | ⟨_, refined⟩
  · exact ⟨_, base⟩
  · exact ⟨_, refined⟩

private theorem prepare_of_evalFnA {w : World F} {nm : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} (ev : EvalFn w nm args h r h') :
    ∃ res, w.prepare nm args = .ok res := by
  cases ev with
  | intro hp _ => exact ⟨_, hp⟩
  | returned hp _ => exact ⟨_, hp⟩

private theorem forall₂_valOk_of_trivialA {enums : List Aiur.Generic.EnumDecl} {h : Heap F}
    {b : Nat} :
    ∀ {ts : List Lower.Ty} {vs : List (SourceValue F)},
      InlineFuseProof.isValOkTrivialList enums ts = true →
      ts.length = vs.length → List.Forall₂ (ValOk enums h b) ts vs
  | [], [], _, _ => .nil
  | _ :: _, [], _, hl => by simp at hl
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, v :: _, ht, hl => by
    simp only [InlineFuseProof.isValOkTrivialList, Bool.and_eq_true] at ht
    exact .cons (InlineFuseProof.valOk_of_isValOkTrivial v ht.1)
      (forall₂_valOk_of_trivialA ht.2 (by simpa using hl))

/-- `rootLift_inlineFuse_unfusedExcept` with the side condition typed under `fnSigsOfExt enums
extra fns`. -/
theorem rootLift_inlineFuse_unfusedExceptExt {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {program : Generic.Program Nat} {root : FunId} (skip : List String)
    (w : World F) {fns : List Fn} {roots : List String} {extra : ExtraSigs}
    {profileRows : Std.HashMap String Nat}
    (hchk : checkInlineFuseSideCondExt extra program.enums fns = true)
    (hndOpt : ((InlineFuse.optimizeFns fns profileRows).map (·.name)).Nodup)
    (hLib : InlineFuseProof.LibSelfContained (unfusedWorldExcept skip w fns))
    (hHelp : InlineFuseProof.HelpersSelfContained (unfusedWorldExcept skip w fns) fns)
    (hSpec : U32WorldSpec (unfusedWorldExcept skip w fns))
    (harity : checkRootArityOrd program
      (InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns profileRows)) fns root = true) :
    RootLift P cert plan program
      (unfusedWorldExcept skip w
        (InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns profileRows)))
      (unfusedWorldExcept skip w fns) root := by
  unfold RootLift
  intro _ _ args mid h' _ _ _ rok ev
  have hok := checkInlineFuseSideCondExt_sound hchk
  have hnd := hok.nodup
  have hndPr : ((InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns profileRows)).map
      (·.name)).Nodup :=
    hndOpt.sublist ((pruneUnreachable_sublist roots _).map _)
  obtain ⟨_, hp⟩ := prepare_of_evalFnA ev
  obtain ⟨f, hf, hlen⟩ := unfusedWorldExcept_prepare_qualified_ok hp
  unfold checkRootArityOrd at harity
  rw [hf] at harity
  cases hsig : fnSigsOf fns (qualified (funName root)) with
  | none => rw [hsig] at harity; cases harity
  | some sig =>
    obtain ⟨ptys, rty⟩ := sig
    rw [hsig] at harity
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at harity
    have hArgs : List.Forall₂ (ValOk program.enums mid mid.length) ptys args := by
      rcases harity.2 with htriv | hord
      · exact forall₂_valOk_of_trivialA htriv (harity.1.symm.trans hlen.symm)
      · unfold rootParamsOrd at hord
        cases hg : program.functions.find? (·.name == funName root) with
        | none => rw [hg] at hord; cases hord
        | some g =>
          rw [hg] at hord
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
          have hargs := rok g hg (by rw [hord.1]; exact hord.2)
          rwa [hord.1] at hargs
    have hOnly : ∀ g ∈ InlineFuse.optimizeFns fns profileRows,
        g ∉ InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns profileRows) →
        ∀ a res, (unfusedWorldExcept skip w (InlineFuse.pruneUnreachable roots
          (InlineFuse.optimizeFns fns profileRows))).prepare (qualified g.name) a ≠ .ok res := by
      intro g hg hgnot a res hp'
      have hnot : ∀ f' ∈ InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns profileRows),
          qualified f'.name ≠ qualified g.name := by
        intro f' hf' heq
        have hf'opt := (pruneUnreachable_sublist roots _).subset hf'
        have hfg : f' = g :=
          List.inj_on_of_nodup_map hndOpt hf'opt hg (InlineFuseProof.qualified_inj heq)
        exact hgnot (hfg ▸ hf')
      rw [unfusedWorldExcept_prepare_other skip w hnot,
        stripProgAndSkipWorld_prepare_qualified] at hp'
      cases hp'
    have hsigExt : fnSigsOfExt program.enums extra fns (qualified (funName root)) =
        some (ptys, rty) := by
      rw [InlineFuseProof.fnSigsOfExt_prog _ _ _ (isProgQName_qualified _)]
      exact hsig
    exact ⟨h', (InlineFuseProof.inlineFuse_backward (profileRows := profileRows) hok
      ((sameAuxWorld_unfusedWorldExcept skip w _).trans
        (sameAuxWorld_unfusedWorldExcept skip w _).symm)
      (overlayWorld_hasFns _ hndPr) hOnly
      (overlayWorld_hasFns _ hnd) (overlayWorld_providesFns _ hnd)
      (fun m a hm => (InlineFuseProof.overlayWorld_prepare_nonProg _ _ hm a).trans
        (InlineFuseProof.overlayWorld_prepare_nonProg _ _ hm a).symm)
      hLib hHelp hSpec hsigExt hArgs ev).1⟩

/-! ## The chain -/

namespace FusedChainExcept

/-- The field-lowered functions completed by the standard definitions of the absent
`UInt32` helpers. -/
abbrev fnsAug (c : FusedChainExcept) : List Fn :=
  c.fnsFL ++ InlineFuseNonVac.missingStdU32Helpers c.fnsFL

/-- Functions after `InlineFuse` of `fnsAug` and pruning. -/
abbrev fnsIFA (c : FusedChainExcept) : List Fn :=
  InlineFuse.pruneUnreachable c.roots (InlineFuse.optimizeFns c.fnsAug c.profileRows)

/-- Functions entering the final field lowering. -/
abbrev fnsTopA (c : FusedChainExcept) : List Fn := c.fnsIFA ++ c.appended

end FusedChainExcept

/-- Named decidable side conditions of the completed fused chain on the final source `s`, for
the root `Prog::f<root>`. -/
def fusedChainAugChecks (s : Generic.Source F) (program : Generic.Program Nat)
    (c : FusedChainExcept) (root : FunId) : List (String × Bool) :=
  let fnsFL := FieldLower.lowerFieldOps c.cfgPre c.fnsRun
  let fnsAug := fnsFL ++ InlineFuseNonVac.missingStdU32Helpers fnsFL
  let opt := InlineFuse.optimizeFns fnsAug c.profileRows
  let fnsIF := InlineFuse.pruneUnreachable c.roots opt
  let fnsTop := fnsIF ++ c.appended
  [("fieldLowerPre", checkFieldLowerUnfusedExcept c.skip s c.cfgPre c.fnsRun),
   ("inlineFuseSideCondExt", fusedSideCond s c.skip program.enums fnsAug),
   ("optimizedNodup", decide ((opt.map (·.name)).Nodup)),
   ("helpersSelfContained", checkHelpersSelfContained fnsAug),
   ("rootArity", checkRootArityOrd program fnsIF fnsAug root),
   ("rootInFieldLowered", fnsFL.any fun f => qualified f.name == qualified (funName root)),
   ("fieldLoweredCallsClosed", checkCallsClosed fnsFL),
   ("fusedCallsClosed", checkCallsClosed fnsIF),
   ("fieldLowerTop", checkFieldLowerTopExcept c.skip s c.cfgPost fnsTop),
   ("constHelpersPre", !c.cfgPre.foldConstHelpers || checkConstHelpers s c.usePair c.fnsRun),
   ("constHelpersPost", !c.cfgPost.foldConstHelpers || checkConstHelpers s c.usePair fnsTop)]

/-- Decidable side conditions of the completed fused chain: all of `fusedChainAugChecks`. -/
def checkFusedChainAug (s : Generic.Source F) (program : Generic.Program Nat)
    (c : FusedChainExcept) (root : FunId) : Bool :=
  let fnsFL := FieldLower.lowerFieldOps c.cfgPre c.fnsRun
  let fnsAug := fnsFL ++ InlineFuseNonVac.missingStdU32Helpers fnsFL
  let opt := InlineFuse.optimizeFns fnsAug c.profileRows
  let fnsIF := InlineFuse.pruneUnreachable c.roots opt
  let fnsTop := fnsIF ++ c.appended
  checkFieldLowerUnfusedExcept c.skip s c.cfgPre c.fnsRun &&
  fusedSideCond s c.skip program.enums fnsAug &&
  decide ((opt.map (·.name)).Nodup) &&
  checkHelpersSelfContained fnsAug &&
  checkRootArityOrd program fnsIF fnsAug root &&
  fnsFL.any (fun f => qualified f.name == qualified (funName root)) &&
  checkCallsClosed fnsFL &&
  checkCallsClosed fnsIF &&
  checkFieldLowerTopExcept c.skip s c.cfgPost fnsTop &&
  (!c.cfgPre.foldConstHelpers || checkConstHelpers s c.usePair c.fnsRun) &&
  (!c.cfgPost.foldConstHelpers || checkConstHelpers s c.usePair fnsTop)

/-- Semantic contract of the completed fused chain that no Bool check covers: the `UInt32`
contracts of the masked reference world entering `InlineFuse`. -/
structure FusedObligationsAug (s : Generic.Source F) (c : FusedChainExcept) : Prop where
  u32 : U32WorldSpec (unfusedWorldExcept c.skip s.world c.fnsAug)

/-- Decidable sufficient condition for `FusedObligationsAug`: `checkFusedU32Except` over
`fnsAug`. -/
def checkFusedU32Aug (s : Generic.Source F) (c : FusedChainExcept) : Bool :=
  checkTypedTier s .u32 && InlineFuseDriverBridge.checkU32ExtraTables s &&
  InlineFuseDriverBridge.checkU32LibTyped s && checkLibNoProgCallsExcept c.skip s &&
  c.skip.all (fun nm => !InlineFuseDriverBridge.isU32LibQName nm) &&
  decide ((c.fnsAug.map (·.name)).Nodup) && InlineFuseDriverBridge.checkU32HelpersInFns c.fnsAug

theorem fusedObligationsAug_of_checkFusedU32Aug {s : Generic.Source F} {c : FusedChainExcept}
    (h : checkFusedU32Aug s c = true) : FusedObligationsAug s c := by
  simp only [checkFusedU32Aug, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨htier, hextra⟩, hlibT⟩, hlib⟩, hskipU32⟩, hnd⟩, hhelp⟩ := h
  exact ⟨(InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorldExcept_of_check
    TypedGadgets.fieldCompatible64_goldilocks hskipU32 htier hextra hlibT hlib hnd
    hhelp).toU32WorldSpec⟩

/-- **Completed fused post-BigNat lift**: a checked completed fused chain lifts every typed root
call accepted by the final source `s` to the masked reference world of `fnsRun`. -/
theorem rootLift_of_checkFusedChainAug {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {program : Generic.Program Nat} {c : FusedChainExcept}
    {root : FunId} (hchk : checkFusedChainAug s program c root = true)
    (obl : FusedObligationsAug s c) :
    RootLift P cert plan program s.world (unfusedWorldExcept c.skip s.world c.fnsRun) root := by
  simp only [checkFusedChainAug, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPre, hIF⟩, hndOpt⟩, hhelp⟩, harity⟩, hrootFL⟩, hclosedFL⟩, hclosed⟩,
    hTop⟩, hcPre⟩, hcPost⟩ := hchk
  obtain ⟨extra, hIF⟩ := fusedSideCond_witness hIF
  obtain ⟨hndRun, hskip, hlib, hnoSkip, hndCalls, hng, hmaps⟩ :=
    checkFieldLowerUnfusedExcept_lib hPre
  have hndAug : (c.fnsAug.map (·.name)).Nodup := (checkInlineFuseSideCondExt_sound hIF).nodup
  have hndFL : (c.fnsFL.map (·.name)).Nodup :=
    hndAug.sublist ((List.sublist_append_left _ _).map _)
  have hndTop : (c.fnsTopA.map (·.name)).Nodup :=
    (CertifiedEntryPost.checkFieldLowerTopExcept_lib hTop).1
  have hndIF : (c.fnsIFA.map (·.name)).Nodup :=
    hndTop.sublist ((List.sublist_append_left _ _).map _)
  have constPre : c.cfgPre.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus)
        (unfusedWorldExcept c.skip s.world c.fnsRun) := by
    intro hf
    rw [hf] at hcPre
    exact constHelperSpec_of_checkExcept (by simpa using hcPre) hndRun hskip hlib hnoSkip hndCalls
      hng hmaps
  have constPost : c.cfgPost.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus)
        (unfusedWorldExcept c.skip s.world c.fnsTopA) := by
    intro hf
    rw [hf] at hcPost
    exact constHelperSpec_of_checkExcept (by simpa using hcPost) hndTop hskip hlib hnoSkip
      hndCalls hng hmaps
  have hroot : ∃ f ∈ c.fnsIFA, qualified f.name = qualified (funName root) := by
    unfold checkRootArityOrd at harity
    cases hfind : c.fnsIFA.find? (fun f => qualified f.name == qualified (funName root)) with
    | none => simp [hfind] at harity
    | some f => exact ⟨f, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩
  have hrootFL' : ∃ f ∈ c.fnsFL, qualified f.name = qualified (funName root) := by
    obtain ⟨f, hf, he⟩ := List.any_eq_true.mp hrootFL
    exact ⟨f, hf, by simpa using he⟩
  have top : RootLift P cert plan program s.world
      (unfusedWorldExcept c.skip s.world c.fnsTopA) root :=
    rootLift_of_backward fun _ _ _ ev =>
      CertifiedEntryPost.fieldLower_top_backwardExcept_qualified hTop constPost _ ev
  have drop : RootLift P cert plan program (unfusedWorldExcept c.skip s.world c.fnsTopA)
      (unfusedWorldExcept c.skip s.world c.fnsIFA) root :=
    rootLift_of_backward fun _ _ _ ev =>
      evalFn_unfusedWorldExcept_dropAppended hlib hndIF hclosed (.inr hroot) ev
  have fuse : RootLift P cert plan program (unfusedWorldExcept c.skip s.world c.fnsIFA)
      (unfusedWorldExcept c.skip s.world c.fnsAug) root :=
    rootLift_inlineFuse_unfusedExceptExt c.skip s.world hIF hndOpt
      (libSelfContained_unfusedWorldExcept hlib _)
      (helpersSelfContained_unfusedWorldExcept hlib hndAug hhelp)
      obl.u32 harity
  have dropAug : RootLift P cert plan program (unfusedWorldExcept c.skip s.world c.fnsAug)
      (unfusedWorldExcept c.skip s.world c.fnsFL) root :=
    rootLift_of_backward fun _ _ _ ev =>
      evalFn_unfusedWorldExcept_dropAppended hlib hndFL hclosedFL (.inr hrootFL') ev
  have pre : RootLift P cert plan program (unfusedWorldExcept c.skip s.world c.fnsFL)
      (unfusedWorldExcept c.skip s.world c.fnsRun) root :=
    rootLift_of_fieldLowerStep (fieldLowerStep_of_checkFieldLowerUnfusedExcept hPre constPre)
  exact rootLift_trans top (rootLift_trans drop (rootLift_trans fuse (rootLift_trans dropAug pre)))

/-! ## The gate -/

/-- Named Bool checks of the completed fused entry gate: those of `fusedCheckListExcept` with
the completed chain. -/
def fusedCheckListAug (abi : EntryAbi) (l : Driver.TypedLinked) (front : Driver.Front)
    (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit) (fuelEraseMin : Nat)
    (c : FusedChainExcept) (bindings : List (FunId × String)) (root : FunId)
    (lp : LoweredProgram) (plan : BigNatPlan) (spec : CompressionIntrinsics.AliasSpec) :
    List (String × Bool) :=
  [("firChain", checkFirChain front.levels.fir l.fuelErase.program l.firDead l.firPoly l.firSplit
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf),
   ("deadJpErase", checkDeadJp l.firSplit l.firBase),
   ("constFold", checkConstFoldStep l.firBase l.firWork l.lowered.cert opts.constFold),
   ("constFoldFuelSlack", decide (ConstFoldProof.constFoldFuelSlack opts.constFold ≤ fuelEraseMin)),
   ("rootRetained", (l.fuelErase.plan.get? root).isNone),
   ("rootExportedWork", decide (l.firWork.exports[i]? = some root)),
   ("certifiedLinked", checkCertifiedLinked { l with bigNatPlan := plan } opts
      (StructuredEntry.functionsOnly l.firWork) l.lowered.cert),
   ("entryAbi", abi.check l.firWork l.lowered.cert plan i l.lowered.program
      l.prepared.environment.source spec),
   ("sourceAlignment", abi.srcCheck front.levels (StructuredEntry.functionsOnly l.firWork)
      l.lowered.cert l.lowered.program root srcWit),
   ("fusedBigLoweredWorld", checkFieldLowerBigWorld l.prepared.environment.source lp plan
      c.skip c.fnsRun (bindings.map Prod.fst)),
   ("fusedChain", checkFusedChainAug l.prepared.environment.source l.lowered.program c root)]

/-- **Certified-build gate for a fused structured public entry**, with library signatures and the
standard `UInt32` helpers in the `InlineFuse` step. -/
def evaluateEntryFusedChecksAug (abi : EntryAbi) (l : Driver.TypedLinked)
    (front : Driver.Front) (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit)
    (fuelEraseMin : Nat) (c : FusedChainExcept) (bindings : List (FunId × String)) :
    Except String Unit :=
  match front.levels.src.roots[i]? with
  | none => .error s!"fused entry gate: source root {i} is missing"
  | some _ =>
    match front.levels.fir.exports[i]? with
    | none => .error s!"fused entry gate: FIR export {i} is missing"
    | some root =>
      match entryBigLowering l with
      | .error e => .error s!"fused entry gate: BigNat lowering of the working FIR failed: {e}"
      | .ok (lp, plan) =>
        match l.aliasSpec? with
        | none => .error "fused entry gate: the build has no public alias wrapper"
        | some spec =>
          let checks := fusedCheckListAug abi l front i opts srcWit fuelEraseMin c bindings
            root lp plan spec
          if checks.all (·.2) then .ok ()
          else .error s!"fused entry gate: failed checks {(checks.filter (!·.2)).map (·.1)}"

/-- Semantic obligations of the completed fused gate. -/
structure FusedGateObligationsAug (l : Driver.TypedLinked) (c : FusedChainExcept)
    (bindings : List (FunId × String)) where
  bindSlope : Nat
  bindSlack : Nat
  boundSound : ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
    ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
        (unfusedWorldExcept c.skip l.prepared.environment.source.world c.fnsRun) g chip
        bindSlope bindSlack
  chain : FusedObligationsAug l.prepared.environment.source c

/-- No chip bindings and a passing `checkFusedU32Aug`: nothing remains. -/
def FusedGateObligationsAug.unboundChecked (l : Driver.TypedLinked) (c : FusedChainExcept)
    (h : checkFusedU32Aug l.prepared.environment.source c = true) :
    FusedGateObligationsAug l c [] where
  bindSlope := 0
  bindSlack := 0
  boundSound _ _ _ _ _ hmem := by cases hmem
  chain := fusedObligationsAug_of_checkFusedU32Aug h

/-- **Soundness of the completed fused entry gate**: a passing gate, the front's FIR recheck and
the `FusedGateObligationsAug` construct `CertifiedEntryLinked abi front i` whose BigNat world is
`unfusedWorldExcept c.skip s.world c.fnsRun`. -/
theorem fusedChecksAug_implies_linked_source {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FusedChainExcept} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : FusedGateObligationsAug l c bindings)
    (h : evaluateEntryFusedChecksAug abi l front i opts srcWit fuelEraseMin c bindings =
      .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.P1 = l.fuelErase.program ∧ cl.srcWit = srcWit ∧
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = unfusedWorldExcept c.skip l.prepared.environment.source.world c.fnsRun := by
  unfold evaluateEntryFusedChecksAug at h
  cases hsrc : front.levels.src.roots[i]? with
  | none => simp only [hsrc] at h; cases h
  | some ar =>
  obtain ⟨address, sourceId⟩ := ar
  simp only [hsrc] at h
  cases hexp : front.levels.fir.exports[i]? with
  | none => simp only [hexp] at h; cases h
  | some root =>
  simp only [hexp] at h
  cases hlow : entryBigLowering l with
  | error e => simp only [hlow] at h; cases h
  | ok r =>
  obtain ⟨lp, plan⟩ := r
  simp only [hlow] at h
  cases hspec : l.aliasSpec? with
  | none => simp only [hspec] at h; cases h
  | some spec =>
  simp only [hspec] at h
  split at h
  case isFalse => cases h
  case isTrue hall =>
  simp only [fusedCheckListAug, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at hall
  obtain ⟨hChain, hDj, hCf, hSlack, hRet, hP4, hGate, hAbi, hSrc, hBig, hFused⟩ := hall
  exact ⟨
    { levels := front.levels
      rechecked := hFront
      address := address
      sourceId := sourceId
      sourceRoot := hsrc
      root := root
      exported := hexp
      P1 := l.fuelErase.program
      P2 := l.firDead
      P3 := l.firPoly
      PBase := l.firSplit
      PDeadJp := l.firBase
      P4 := l.firWork
      fplan := l.fuelErase.plan
      minFuel := fuelEraseMin - ConstFoldProof.constFoldFuelSlack opts.constFold
      firMinFuel := fuelEraseMin
      isDead := l.deadIsDead
      origOf := l.polyOrigOf
      firChain := firChain_of_check hChain
      deadJpStep := deadJpStep_of_check hDj
      retained := Option.isNone_iff_eq_none.mp hRet
      exportedP4 := of_decide_eq_true hP4
      shape := l.lowered.cert
      sched := l.resolvedSched
      lpBig := lp
      linked := { l with bigNatPlan := plan }
      firWorkEq := rfl
      opts := opts
      constFoldStep := constFoldStep_of_check hCf
      hFuelSlack := (Nat.sub_add_cancel (of_decide_eq_true hSlack)).le
      gate := hGate
      spec := spec
      entryOk := hAbi
      srcWit := srcWit
      sourceOk := hSrc
      wBig := unfusedWorldExcept c.skip l.prepared.environment.source.world c.fnsRun
      bindings := bindings
      bindSlope := obl.bindSlope
      bindSlack := obl.bindSlack
      bigWorld := bigLoweredWorld_of_checkFieldLowerBig hlow hBig
      boundSound := obl.boundSound lp plan hlow
      postPasses := rootLift_of_checkFusedChainAug hFused obl.chain },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The program and world projections of the certified entry witness. -/
theorem fusedChecksAug_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FusedChainExcept} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : FusedGateObligationsAug l c bindings)
    (h : evaluateEntryFusedChecksAug abi l front i opts srcWit fuelEraseMin c bindings =
      .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = unfusedWorldExcept c.skip l.prepared.environment.source.world c.fnsRun := by
  obtain ⟨w, _, _, hw⟩ := fusedChecksAug_implies_linked_source hFront obl h
  exact ⟨w, hw⟩

/-- info: 'IxCC.AiurBackend.CertifiedEntryFused.rootLift_of_checkFusedChainAug' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rootLift_of_checkFusedChainAug

/-- info: 'IxCC.AiurBackend.CertifiedEntryFused.fusedChecksAug_implies_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fusedChecksAug_implies_linked

end IxCC.AiurBackend.CertifiedEntryFused
