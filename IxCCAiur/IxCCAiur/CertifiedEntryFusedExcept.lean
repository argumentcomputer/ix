import IxCCAiur.CertifiedEntryFused

/-! # Certified entry gate for fused builds with masked outer wrappers

A fused build of a structured entry with a public alias wrapper (a library function such as
`FixedHop::verify_root` whose body calls `Prog::main0`) fails `checkLibNoProgCalls`, so the
gate of `CertifiedEntryFused` does not apply. The gate here masks the wrapper names `skip` out of
every reference world, which becomes `unfusedWorldExcept skip s.world fns`.

A structured entry also installs adapter functions (`main0` and its input readers) after
fusion, verbatim. They are the `appended` functions of the chain: the final field lowering
covers `fnsIF ++ appended`, and the root call, which never reaches them
(`checkCallsClosed fnsIF`), drops them before the `InlineFuse` step:

`s.world →(FieldLower post) W (fnsIF ++ appended) →(drop) W fnsIF →(InlineFuse) W fnsFL
  →(FieldLower pre) W fnsRun`

with `W = unfusedWorldExcept skip s.world`, `fnsFL = lowerFieldOps cfgPre fnsRun` and
`fnsIF = pruneUnreachable roots (optimizeFns fnsFL)` (`FusedChainExcept`). -/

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
open InlineFuseProof (ValOk fnSigsOf isValOkTrivialList overlayWorld overlayWorld_hasFns
  overlayWorld_providesFns checkInlineFuseSideCond checkInlineFuseSideCond_sound isProgQName
  isProgQName_qualified U32WorldSpec)
open InlineFuseDriverBridge (unfusedWorldExcept stripProgAndSkipWorld
  sameAuxWorld_unfusedWorldExcept checkLibNoProgCallsExcept checkNoCallsTo checkNoDollarCalls
  checkProgNonGeneric checkNoDollarMaps checkHelpersSelfContained checkTypedTier
  libSelfContained_unfusedWorldExcept helpersSelfContained_unfusedWorldExcept exprCallsSatisfy
  exprCallsBool exprCallsBool_map exprCallsSatisfy_of_bool exprCallsSatisfy_mono)
open FieldLowerProof (FieldLowerSpec ConstHelperSpec)
open CertifiedPassChain (RootLift FieldLowerStep InlineFuseStep EntryAbi CertifiedEntryLinked
  CertifiedBuildOptions checkCertifiedLinked)
open CertifiedEntryPost (checkSkipNames checkFieldLowerTopExcept unfusedWorldExcept_prepare_other
  pruneUnreachable_sublist lowerFieldOpsCore_names lowerFieldOps_sublist lowerFieldFn_name
  checkNativeFieldBinding fieldLowerSpec_of_native fieldsIsZeroSpec_unfusedWorldExcept)
open CertifiedEntryGate (entryBigLowering checkFirChain firChain_of_check checkDeadJp
  deadJpStep_of_check checkConstFoldStep constFoldStep_of_check)

/-! ## Masked reference worlds -/

section MaskedWorld

theorem stripProgAndSkipWorld_prepare_qualified (skip : List String) (w : World F) (nm : String)
    (args : List (SourceValue F)) :
    (stripProgAndSkipWorld skip w).prepare (qualified nm) args =
      .error (.unboundVariable (qualified nm)) := by
  have hof : (Instance.ofSymbol (qualified nm)).toOption = some ⟨qualified nm, []⟩ := by
    have hnd := InlineFuseDriverBridge.head?_ne_dollar_of_qualified nm
    cases hlist : (qualified nm).toList with
    | nil => simp [Instance.ofSymbol, hlist, Except.toOption]
    | cons c _ =>
      rw [hlist] at hnd
      have hc : c ≠ '$' := by simpa using hnd
      simp [Instance.ofSymbol, hlist, hc, Except.toOption]
  simp [stripProgAndSkipWorld, hof, isProgQName_qualified]

/-- A `Prog` name prepared by a masked reference world is one of its functions, called with
its arity. -/
theorem unfusedWorldExcept_prepare_qualified_ok {skip : List String} {w : World F}
    {fns : List Fn} {nm : String} {args : List (SourceValue F)} {res}
    (hp : (unfusedWorldExcept skip w fns).prepare (qualified nm) args = .ok res) :
    ∃ f, fns.find? (fun f => qualified f.name == qualified nm) = some f ∧
      args.length = f.params.length := by
  simp only [unfusedWorldExcept, overlayWorld] at hp
  split at hp
  · rename_i f hf
    split at hp
    · rename_i hlen
      exact ⟨f, hf, by simpa using hlen⟩
    · cases hp
  · rw [stripProgAndSkipWorld_prepare_qualified] at hp
    cases hp

private theorem forall₂_valOk_of_trivialE {enums : List Aiur.Generic.EnumDecl} {h : Heap F}
    {b : Nat} :
    ∀ {ts : List Lower.Ty} {vs : List (SourceValue F)}, isValOkTrivialList enums ts = true →
      ts.length = vs.length → List.Forall₂ (ValOk enums h b) ts vs
  | [], [], _, _ => .nil
  | _ :: _, [], _, hl => by simp at hl
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, v :: _, ht, hl => by
    simp only [InlineFuseProof.isValOkTrivialList, Bool.and_eq_true] at ht
    exact .cons (InlineFuseProof.valOk_of_isValOkTrivial v ht.1)
      (forall₂_valOk_of_trivialE ht.2 (by simpa using hl))

private theorem prepare_of_evalFnE {w : World F} {nm : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} (ev : EvalFn w nm args h r h') :
    ∃ res, w.prepare nm args = .ok res := by
  cases ev with
  | intro hp _ => exact ⟨_, hp⟩
  | returned hp _ => exact ⟨_, hp⟩

/-- Bodies the masked base world prepares call no `Prog` function. -/
private theorem stripProgAndSkipWorld_body_noProgCallsE {skip : List String}
    {s : Generic.Source F} (hlib : checkLibNoProgCallsExcept skip s = true) {m : String}
    {a : List (SourceValue F)} {ts : Types} {locs : Environment F Nat}
    {body : Aiur.Generic.Expr F}
    (hprep : (stripProgAndSkipWorld skip s.world).prepare m a = .ok (ts, locs, body)) :
    exprCallsSatisfy (fun x => isProgQName x = false) ts body := by
  simp only [stripProgAndSkipWorld] at hprep
  cases hof : (Instance.ofSymbol m).toOption with
  | none =>
    rw [hof] at hprep
    have hsf : s.program.sourceFunction? m = none := by
      simp [Program.sourceFunction?, hof]
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind] at hprep
    cases hlm : lookupMap s.tables m a with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok cv =>
      rw [hlm] at hprep
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, _, rfl⟩ := hprep
      exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] cv
  | some key =>
    rw [hof] at hprep
    cases hpf : isProgQName key.name with
    | true =>
      simp only [hpf, Bool.true_or, ↓reduceIte] at hprep
      cases hprep
    | false =>
      cases hsf0 : skip.contains key.name with
      | true =>
        simp only [hsf0, Bool.or_true, ↓reduceIte] at hprep
        cases hprep
      | false =>
        simp only [hpf, hsf0, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hprep
        simp only [Source.world, sourceWorld] at hprep
        cases hsf : s.program.sourceFunction? m with
        | none =>
          rw [hsf] at hprep
          simp only [bind, Except.bind] at hprep
          cases hlm : lookupMap s.tables m a with
          | error _ => rw [hlm] at hprep; cases hprep
          | ok cv =>
            rw [hlm] at hprep
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, _, rfl⟩ := hprep
            exact InlineFuseDriverBridge.exprCallsSatisfy_constantExpr _ [] cv
        | some sf =>
          rw [hsf] at hprep
          simp only [SourceFunction.prepare] at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, _, rfl⟩ := hprep
            obtain ⟨key', sfn, tenv, hof', hfn, _, hsfEq⟩ :=
              InlineFuseDriverBridge.sourceFunction?_eq_some hsf
            rw [hof] at hof'
            cases hof'
            subst hsfEq
            have hmem := List.mem_of_find?_eq_some hfn
            have hname : sfn.name = key.name := by simpa using List.find?_some hfn
            have hall := List.all_eq_true.mp hlib sfn hmem
            rw [hname, hpf, hsf0] at hall
            simp only [Bool.false_or] at hall
            exact exprCallsSatisfy_of_bool
              (fun _ cts hcb => by
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcb
                exact InlineFuseDriverBridge.isProgQName_instanceName_false tenv cts hcb.1)
              hall
          · cases hprep

end MaskedWorld

/-! ## Functions installed after fusion -/

section Appended

/-- Every function of `fns` calls only non-`Prog` names and functions of `fns`. -/
def checkCallsClosed (fns : List Fn) : Bool :=
  fns.all fun f =>
    exprCallsBool (fun nm => !isProgQName nm || (fns.map fun g => qualified g.name).contains nm)
      (Lower.qualifyExpr f.body)

private theorem unfusedWorldExcept_append_prepare {skip : List String} {w : World F}
    {fns extra : List Fn} {m : String}
    (hm : isProgQName m = false ∨ ∃ f ∈ fns, qualified f.name = m) (a : List (SourceValue F)) :
    (unfusedWorldExcept skip w (fns ++ extra)).prepare m a =
      (unfusedWorldExcept skip w fns).prepare m a := by
  rcases hm with hnp | ⟨f, hf, rfl⟩
  · rw [unfusedWorldExcept, unfusedWorldExcept, InlineFuseProof.overlayWorld_prepare_nonProg _ _ hnp,
      InlineFuseProof.overlayWorld_prepare_nonProg _ _ hnp]
  · obtain ⟨g, hg⟩ : ∃ g, fns.find? (fun g => qualified g.name == qualified f.name) = some g := by
      cases hfind : fns.find? (fun g => qualified g.name == qualified f.name) with
      | none =>
        have := List.find?_eq_none.mp hfind f hf
        simp at this
      | some g => exact ⟨g, rfl⟩
    simp only [unfusedWorldExcept, overlayWorld, List.find?_append, hg, Option.some_or]

/-- **Dropping functions installed after fusion**: a call of a non-`Prog` name or of a
function of a call-closed `fns` accepted by the masked reference world of `fns ++ extra` is
accepted by the masked reference world of `fns`. -/
theorem evalFn_unfusedWorldExcept_dropAppended {skip : List String} {s : Generic.Source F}
    (hlib : checkLibNoProgCallsExcept skip s = true) {fns extra : List Fn}
    (hnd : (fns.map (·.name)).Nodup) (hclosed : checkCallsClosed fns = true) {nm : String}
    (hnm : isProgQName nm = false ∨ ∃ f ∈ fns, qualified f.name = nm)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn (unfusedWorldExcept skip s.world (fns ++ extra)) nm args h r h') :
    EvalFn (unfusedWorldExcept skip s.world fns) nm args h r h' := by
  refine InlineFuseDriverBridge.evalFn_transfer_closed
    (P := fun m => isProgQName m = false ∨ ∃ f ∈ fns, qualified f.name = m)
    ((sameAuxWorld_unfusedWorldExcept skip s.world _).trans
      (sameAuxWorld_unfusedWorldExcept skip s.world _).symm)
    (fun m a res hP hp => by rw [← unfusedWorldExcept_append_prepare hP a]; exact hp)
    (fun m a ts locs body hP hp => ?_) hnm ev
  rw [unfusedWorldExcept_append_prepare hP a] at hp
  rcases hP with hnp | ⟨f, hf, rfl⟩
  · rw [unfusedWorldExcept,
      InlineFuseProof.overlayWorld_prepare_nonProg (stripProgAndSkipWorld skip s.world) fns hnp a]
      at hp
    exact exprCallsSatisfy_mono (fun _ hx => .inl hx) (stripProgAndSkipWorld_body_noProgCallsE hlib hp)
  · have hhas := overlayWorld_hasFns (stripProgAndSkipWorld skip s.world) hnd f hf a ts locs body hp
    obtain ⟨rfl, _, _, rfl⟩ := hhas
    have hbodyB := List.all_eq_true.mp hclosed f hf
    have hbodyF : exprCallsBool
        (fun nm => !isProgQName nm || (fns.map fun g => qualified g.name).contains nm)
        (Lower.qualifyExprF F f.body) = true := by
      rw [Lower.qualifyExprF, exprCallsBool_map]
      exact hbodyB
    refine exprCallsSatisfy_of_bool (fun cname _ hcb => ?_) hbodyF
    unfold instanceName Instance.symbol
    split
    · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcb
      rcases hcb with hnp | hmem
      · exact .inl hnp
      · obtain ⟨g, hg, hgn⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
        exact .inr ⟨g, hg, hgn⟩
    · exact .inl (by simp [isProgQName, String.toList_ofList])

end Appended

/-! ## InlineFuse between masked reference worlds -/

/-- The root's parameter types `ptys` are those of `Prog::f<root>` in the lowered `program`
and reach no `UInt8`/`UInt32` type, so `RootArgsOk` gives their `ValOk`. -/
def rootParamsOrd (program : Generic.Program Nat) (root : FunId) (ptys : List Lower.Ty) : Bool :=
  match program.functions.find? (·.name == funName root) with
  | some g => decide (g.params.map Prod.snd = ptys) && RootValOk.ordParamsOk program.enums ptys
  | none => false

/-- `checkRootArity` that also accepts root parameter types passing `rootParamsOrd`. -/
def checkRootArityOrd (program : Generic.Program Nat) (fnsAfter fnsBefore : List Fn)
    (root : FunId) : Bool :=
  match fnsAfter.find? (fun f => qualified f.name == qualified (funName root)),
      fnSigsOf fnsBefore (qualified (funName root)) with
  | some f, some (ptys, _) => f.params.length == ptys.length &&
      (isValOkTrivialList program.enums ptys || rootParamsOrd program root ptys)
  | _, _ => false

/-- `rootLift_inlineFuse_unfused` for the masked reference worlds. -/
theorem rootLift_inlineFuse_unfusedExcept {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {program : Generic.Program Nat} {root : FunId} (skip : List String) (w : World F)
    {fns : List Fn} {roots : List String} {profileRows : Std.HashMap String Nat}
    (hchk : checkInlineFuseSideCond program.enums fns = true)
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
  have hnd := (checkInlineFuseSideCond_sound hchk).nodup
  have hndPr : ((InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns profileRows)).map
      (·.name)).Nodup :=
    hndOpt.sublist ((pruneUnreachable_sublist roots _).map _)
  obtain ⟨_, hp⟩ := prepare_of_evalFnE ev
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
      · exact forall₂_valOk_of_trivialE htriv (harity.1.symm.trans hlen.symm)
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
    exact ⟨h', (InlineFuseProof.inlineFuse_backward_checked (profileRows := profileRows) hchk
      ((sameAuxWorld_unfusedWorldExcept skip w _).trans
        (sameAuxWorld_unfusedWorldExcept skip w _).symm)
      (overlayWorld_hasFns _ hndPr) hOnly
      (overlayWorld_hasFns _ hnd) (overlayWorld_providesFns _ hnd)
      (fun m a hm => (InlineFuseProof.overlayWorld_prepare_nonProg _ _ hm a).trans
        (InlineFuseProof.overlayWorld_prepare_nonProg _ _ hm a).symm)
      hLib hHelp hSpec hsig hArgs ev).1⟩

/-! ## Field lowering between masked reference worlds -/

section FieldLowerUnfusedExcept

/-- `fieldLowerStep_unfused` for the masked reference worlds. -/
theorem fieldLowerStep_unfusedExcept (skip : List String) (w : World F) (cfg : FieldLower.Config)
    (fns : List Fn)
    (hpEq : cfg.ambientModulus = FieldLower.goldilocksModulus)
    (hnd : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, Lower.isPlainExpr f.body = true)
    (hspec : FieldLowerSpec (unfusedWorldExcept skip w fns) (FieldLower.effectiveBindings cfg fns)
      cfg.foldConstHelpers) :
    FieldLowerStep (unfusedWorldExcept skip w (FieldLower.lowerFieldOps cfg fns))
      (unfusedWorldExcept skip w fns) := by
  have hndCore : ((FieldLower.lowerFieldOpsCore cfg fns).map (·.name)).Nodup := by
    rw [lowerFieldOpsCore_names]; exact hnd
  have hndPruned : ((FieldLower.lowerFieldOps cfg fns).map (·.name)).Nodup :=
    hndCore.sublist ((lowerFieldOps_sublist cfg fns).map _)
  refine .lower (unfusedWorldExcept skip w (FieldLower.lowerFieldOpsCore cfg fns)) cfg fns hpEq
    ((sameAuxWorld_unfusedWorldExcept skip w _).trans
      (sameAuxWorld_unfusedWorldExcept skip w _).symm)
    ((sameAuxWorld_unfusedWorldExcept skip w _).trans
      (sameAuxWorld_unfusedWorldExcept skip w _).symm)
    hnd hndParams hPlain
    (overlayWorld_hasFns _ hndPruned) (overlayWorld_hasFns _ hndCore)
    (overlayWorld_providesFns _ hndCore) (overlayWorld_hasFns _ hnd)
    (overlayWorld_providesFns _ hnd) ?_ ?_ hspec
  · intro nm args res hnot hprep
    rw [unfusedWorldExcept_prepare_other skip w hnot] at hprep
    by_cases hex : ∃ f ∈ FieldLower.lowerFieldOpsCore cfg fns, qualified f.name = nm
    · obtain ⟨f, _, rfl⟩ := hex
      rw [stripProgAndSkipWorld_prepare_qualified] at hprep
      cases hprep
    · rw [unfusedWorldExcept_prepare_other skip w (fun f hf heq => hex ⟨f, hf, heq⟩)]
      exact hprep
  · intro nm args res hnot hprep
    rw [unfusedWorldExcept_prepare_other skip w hnot] at hprep
    have hnot' : ∀ f ∈ fns, qualified f.name ≠ nm := by
      intro f hf
      have hmem : FieldLower.lowerFieldFn cfg.ambientModulus
          (FieldLower.effectiveBindings cfg fns) cfg.inlineFieldOps cfg.stripCheckU56
          cfg.foldConstHelpers f ∈ FieldLower.lowerFieldOpsCore cfg fns :=
        List.mem_map.mpr ⟨f, hf, rfl⟩
      have := hnot _ hmem
      rwa [lowerFieldFn_name] at this
    rw [unfusedWorldExcept_prepare_other skip w hnot']
    exact hprep

/-- Decidable side conditions of `fieldLowerStep_unfusedExcept` over the masked reference worlds
of a checked source `s`, with all effective bindings native. -/
def checkFieldLowerUnfusedExcept (skip : List String) (s : Generic.Source F)
    (cfg : FieldLower.Config) (fns : List Fn) : Bool :=
  cfg.ambientModulus == FieldLower.goldilocksModulus &&
  decide ((fns.map (·.name)).Nodup) &&
  fns.all (fun f => decide ((f.params.map Prod.fst).Nodup) && Lower.isPlainExpr f.body) &&
  FieldLower.checkFieldsIsZero s && checkSkipNames skip && checkLibNoProgCallsExcept skip s &&
  checkNoCallsTo skip s && checkNoDollarCalls s && checkProgNonGeneric s && checkNoDollarMaps s &&
  (FieldLower.effectiveBindings cfg fns).all (checkNativeFieldBinding fns)

/-- The source-level conditions of `checkFieldLowerUnfusedExcept` that the masked reference
world's library contracts rest on. -/
theorem checkFieldLowerUnfusedExcept_lib {skip : List String} {s : Generic.Source F}
    {cfg : FieldLower.Config} {fns : List Fn}
    (hchk : checkFieldLowerUnfusedExcept skip s cfg fns = true) :
    (fns.map (·.name)).Nodup ∧ checkSkipNames skip = true ∧
      checkLibNoProgCallsExcept skip s = true ∧ checkNoCallsTo skip s = true ∧
      checkNoDollarCalls s = true ∧ checkProgNonGeneric s = true ∧ checkNoDollarMaps s = true := by
  simp only [checkFieldLowerUnfusedExcept, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hnd⟩, _⟩, _⟩, hskip⟩, hlib⟩, hnoSkip⟩, hndCalls⟩, hng⟩, hmaps⟩, _⟩ := hchk
  exact ⟨hnd, hskip, hlib, hnoSkip, hndCalls, hng, hmaps⟩

/-- **Checked field lowering between masked reference worlds.** -/
theorem fieldLowerStep_of_checkFieldLowerUnfusedExcept {skip : List String}
    {s : Generic.Source F} {cfg : FieldLower.Config} {fns : List Fn}
    (hchk : checkFieldLowerUnfusedExcept skip s cfg fns = true)
    (hconst : cfg.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus) (unfusedWorldExcept skip s.world fns)) :
    FieldLowerStep (unfusedWorldExcept skip s.world (FieldLower.lowerFieldOps cfg fns))
      (unfusedWorldExcept skip s.world fns) := by
  simp only [checkFieldLowerUnfusedExcept, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpEq, hnd⟩, hfns⟩, hiz⟩, hskip⟩, hlib⟩, hnoSkip⟩, hndCalls⟩, hng⟩, hmaps⟩,
    hbs⟩ := hchk
  have hizU := fieldsIsZeroSpec_unfusedWorldExcept hiz hskip hlib hnoSkip hndCalls hng hmaps fns
  have hbase : FieldLowerSpec (unfusedWorldExcept skip s.world fns)
      (FieldLower.effectiveBindings cfg fns) false :=
    fieldLowerSpec_of_native (p := FieldLower.goldilocksModulus) hizU
      (overlayWorld_providesFns _ hnd) hbs
  have hspec : FieldLowerSpec (unfusedWorldExcept skip s.world fns)
      (FieldLower.effectiveBindings cfg fns) cfg.foldConstHelpers := by
    cases hfold : cfg.foldConstHelpers with
    | false => exact hbase
    | true => exact hbase.withConstHelpers (hconst hfold)
  exact fieldLowerStep_unfusedExcept skip s.world cfg fns hpEq hnd
    (fun f hf => of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfns f hf)).1)
    (fun f hf => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hfns f hf)).2) hspec

end FieldLowerUnfusedExcept

/-! ## The masked fused chain -/

/-- The post-BigNat functions of a fused build with masked outer wrappers: `fnsRun` enters the
first field lowering (`cfgPre`), `InlineFuse` prunes to `roots`, the functions `appended` are
installed after fusion, and the second field lowering (`cfgPost`) of `fnsIF ++ appended`
produces the final `Prog` functions. -/
structure FusedChainExcept where
  fnsRun : List Fn
  cfgPre : FieldLower.Config
  roots : List String
  cfgPost : FieldLower.Config
  /-- Byte-check tier of the constant helpers (`UInt8::from_fields` pairs or `U8Byte::check`). -/
  usePair : Bool
  /-- Outer wrapper names masked out of the reference worlds. -/
  skip : List String := []
  /-- Functions installed after fusion, outside the fused functions' call graph. -/
  appended : List Fn := []
  /-- Profile row counts passed to `InlineFuse.optimizeFns`. -/
  profileRows : Std.HashMap String Nat := {}

namespace FusedChainExcept

/-- Functions after the first field lowering. -/
abbrev fnsFL (c : FusedChainExcept) : List Fn := FieldLower.lowerFieldOps c.cfgPre c.fnsRun

/-- Functions after `InlineFuse` and pruning. -/
abbrev fnsIF (c : FusedChainExcept) : List Fn :=
  InlineFuse.pruneUnreachable c.roots (InlineFuse.optimizeFns c.fnsFL c.profileRows)

/-- Functions entering the final field lowering. -/
abbrev fnsTop (c : FusedChainExcept) : List Fn := c.fnsIF ++ c.appended

end FusedChainExcept

/-- Named decidable side conditions of the masked fused chain on the final source `s`, for the
root `Prog::f<root>`. -/
def fusedChainExceptChecks (s : Generic.Source F) (program : Generic.Program Nat)
    (c : FusedChainExcept) (root : FunId) : List (String × Bool) :=
  let fnsFL := FieldLower.lowerFieldOps c.cfgPre c.fnsRun
  let opt := InlineFuse.optimizeFns fnsFL c.profileRows
  let fnsIF := InlineFuse.pruneUnreachable c.roots opt
  let fnsTop := fnsIF ++ c.appended
  [("fieldLowerPre", checkFieldLowerUnfusedExcept c.skip s c.cfgPre c.fnsRun),
   ("inlineFuseSideCond", checkInlineFuseSideCond program.enums fnsFL),
   ("optimizedNodup", decide ((opt.map (·.name)).Nodup)),
   ("helpersSelfContained", checkHelpersSelfContained fnsFL),
   ("rootArity", checkRootArityOrd program fnsIF fnsFL root),
   ("fusedCallsClosed", checkCallsClosed fnsIF),
   ("fieldLowerTop", checkFieldLowerTopExcept c.skip s c.cfgPost fnsTop),
   ("constHelpersPre", !c.cfgPre.foldConstHelpers || checkConstHelpers s c.usePair c.fnsRun),
   ("constHelpersPost", !c.cfgPost.foldConstHelpers || checkConstHelpers s c.usePair fnsTop)]

/-- Decidable side conditions of the masked fused chain: all of `fusedChainExceptChecks`. The
`let`s evaluate the field lowering and `InlineFuse.optimizeFns` once. -/
def checkFusedChainExcept (s : Generic.Source F) (program : Generic.Program Nat)
    (c : FusedChainExcept) (root : FunId) : Bool :=
  let fnsFL := FieldLower.lowerFieldOps c.cfgPre c.fnsRun
  let opt := InlineFuse.optimizeFns fnsFL c.profileRows
  let fnsIF := InlineFuse.pruneUnreachable c.roots opt
  let fnsTop := fnsIF ++ c.appended
  checkFieldLowerUnfusedExcept c.skip s c.cfgPre c.fnsRun &&
  checkInlineFuseSideCond program.enums fnsFL &&
  decide ((opt.map (·.name)).Nodup) &&
  checkHelpersSelfContained fnsFL &&
  checkRootArityOrd program fnsIF fnsFL root &&
  checkCallsClosed fnsIF &&
  checkFieldLowerTopExcept c.skip s c.cfgPost fnsTop &&
  (!c.cfgPre.foldConstHelpers || checkConstHelpers s c.usePair c.fnsRun) &&
  (!c.cfgPost.foldConstHelpers || checkConstHelpers s c.usePair fnsTop)

/-- Semantic contract of the masked fused chain that no Bool check covers: the `UInt32`
contracts of the masked reference world entering `InlineFuse`. -/
structure FusedObligationsExcept (s : Generic.Source F) (c : FusedChainExcept) : Prop where
  u32 : U32WorldSpec (unfusedWorldExcept c.skip s.world c.fnsFL)

/-- Decidable sufficient condition for `FusedObligationsExcept`: the `UInt8`/`UInt32` library
tables and functions of `s`, no masked `UInt8`/`UInt32` name, and the twelve `Prog` arithmetic
and `UInt32` helpers verbatim in the functions entering `InlineFuse`. -/
def checkFusedU32Except (s : Generic.Source F) (c : FusedChainExcept) : Bool :=
  checkTypedTier s .u32 && InlineFuseDriverBridge.checkU32ExtraTables s &&
  InlineFuseDriverBridge.checkU32LibTyped s && checkLibNoProgCallsExcept c.skip s &&
  c.skip.all (fun nm => !InlineFuseDriverBridge.isU32LibQName nm) &&
  decide ((c.fnsFL.map (·.name)).Nodup) && InlineFuseDriverBridge.checkU32HelpersInFns c.fnsFL

theorem fusedObligationsExcept_of_checkFusedU32Except {s : Generic.Source F}
    {c : FusedChainExcept} (h : checkFusedU32Except s c = true) : FusedObligationsExcept s c := by
  simp only [checkFusedU32Except, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨htier, hextra⟩, hlibT⟩, hlib⟩, hskipU32⟩, hnd⟩, hhelp⟩ := h
  exact ⟨(InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorldExcept_of_check
    TypedGadgets.fieldCompatible64_goldilocks hskipU32 htier hextra hlibT hlib hnd
    hhelp).toU32WorldSpec⟩

/-- **Masked fused post-BigNat lift**: a checked masked fused chain lifts every typed root call
accepted by the final source `s` to the masked reference world of `fnsRun`. -/
theorem rootLift_of_checkFusedChainExcept {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {program : Generic.Program Nat} {c : FusedChainExcept}
    {root : FunId} (hchk : checkFusedChainExcept s program c root = true)
    (obl : FusedObligationsExcept s c) :
    RootLift P cert plan program s.world (unfusedWorldExcept c.skip s.world c.fnsRun) root := by
  simp only [checkFusedChainExcept, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hPre, hIF⟩, hndOpt⟩, hhelp⟩, harity⟩, hclosed⟩, hTop⟩, hcPre⟩, hcPost⟩ := hchk
  obtain ⟨hndRun, hskip, hlib, hnoSkip, hndCalls, hng, hmaps⟩ :=
    checkFieldLowerUnfusedExcept_lib hPre
  have hndTop : (c.fnsTop.map (·.name)).Nodup :=
    (CertifiedEntryPost.checkFieldLowerTopExcept_lib hTop).1
  have hndIF : (c.fnsIF.map (·.name)).Nodup :=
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
        (unfusedWorldExcept c.skip s.world c.fnsTop) := by
    intro hf
    rw [hf] at hcPost
    exact constHelperSpec_of_checkExcept (by simpa using hcPost) hndTop hskip hlib hnoSkip
      hndCalls hng hmaps
  have hroot : ∃ f ∈ c.fnsIF, qualified f.name = qualified (funName root) := by
    unfold checkRootArityOrd at harity
    cases hfind : c.fnsIF.find? (fun f => qualified f.name == qualified (funName root)) with
    | none => simp [hfind] at harity
    | some f => exact ⟨f, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩
  have top : RootLift P cert plan program s.world (unfusedWorldExcept c.skip s.world c.fnsTop) root :=
    rootLift_of_backward fun _ _ _ ev =>
      CertifiedEntryPost.fieldLower_top_backwardExcept_qualified hTop constPost _ ev
  have drop : RootLift P cert plan program (unfusedWorldExcept c.skip s.world c.fnsTop)
      (unfusedWorldExcept c.skip s.world c.fnsIF) root :=
    rootLift_of_backward fun _ _ _ ev =>
      evalFn_unfusedWorldExcept_dropAppended hlib hndIF hclosed (.inr hroot) ev
  have fuse : RootLift P cert plan program (unfusedWorldExcept c.skip s.world c.fnsIF)
      (unfusedWorldExcept c.skip s.world c.fnsFL) root :=
    rootLift_inlineFuse_unfusedExcept c.skip s.world hIF hndOpt
      (libSelfContained_unfusedWorldExcept hlib _)
      (helpersSelfContained_unfusedWorldExcept hlib (checkInlineFuseSideCond_sound hIF).nodup
        hhelp)
      obl.u32 harity
  have pre : RootLift P cert plan program (unfusedWorldExcept c.skip s.world c.fnsFL)
      (unfusedWorldExcept c.skip s.world c.fnsRun) root :=
    rootLift_of_fieldLowerStep (fieldLowerStep_of_checkFieldLowerUnfusedExcept hPre constPre)
  exact rootLift_trans top (rootLift_trans drop (rootLift_trans fuse pre))

/-! ## The gate -/

/-- Named Bool checks of the masked fused entry gate: those of `fusedCheckList` with the BigNat
world and the chain masked by `c.skip`. -/
def fusedCheckListExcept (abi : EntryAbi) (l : Driver.TypedLinked) (front : Driver.Front)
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
   ("fusedChain", checkFusedChainExcept l.prepared.environment.source l.lowered.program c
      root)]

/-- **Certified-build gate for a fused structured public entry with masked outer wrappers.** -/
def evaluateEntryFusedChecksExcept (abi : EntryAbi) (l : Driver.TypedLinked)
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
          let checks := fusedCheckListExcept abi l front i opts srcWit fuelEraseMin c bindings
            root lp plan spec
          if checks.all (·.2) then .ok ()
          else .error s!"fused entry gate: failed checks {(checks.filter (!·.2)).map (·.1)}"

/-- Semantic obligations of the masked fused gate: the chip-binding contracts against the masked
reference world of `c.fnsRun`, and the chain's `FusedObligationsExcept`. -/
structure FusedGateObligationsExcept (l : Driver.TypedLinked) (c : FusedChainExcept)
    (bindings : List (FunId × String)) where
  bindSlope : Nat
  bindSlack : Nat
  boundSound : ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
    ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
        (unfusedWorldExcept c.skip l.prepared.environment.source.world c.fnsRun) g chip
        bindSlope bindSlack
  chain : FusedObligationsExcept l.prepared.environment.source c

/-- No chip bindings: only the chain's obligations remain. -/
def FusedGateObligationsExcept.unbound (l : Driver.TypedLinked) (c : FusedChainExcept)
    (chain : FusedObligationsExcept l.prepared.environment.source c) :
    FusedGateObligationsExcept l c [] where
  bindSlope := 0
  bindSlack := 0
  boundSound _ _ _ _ _ hmem := by cases hmem
  chain := chain

/-- No chip bindings and a passing `checkFusedU32Except`: nothing remains. -/
def FusedGateObligationsExcept.unboundChecked (l : Driver.TypedLinked) (c : FusedChainExcept)
    (h : checkFusedU32Except l.prepared.environment.source c = true) :
    FusedGateObligationsExcept l c [] :=
  .unbound l c (fusedObligationsExcept_of_checkFusedU32Except h)

/-- **Soundness of the masked fused entry gate**: a passing gate, the front's FIR recheck and the
`FusedGateObligationsExcept` construct `CertifiedEntryLinked abi front i` whose BigNat world is
`unfusedWorldExcept c.skip s.world c.fnsRun`. -/
theorem fusedChecksExcept_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FusedChainExcept} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : FusedGateObligationsExcept l c bindings)
    (h : evaluateEntryFusedChecksExcept abi l front i opts srcWit fuelEraseMin c bindings =
      .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = unfusedWorldExcept c.skip l.prepared.environment.source.world c.fnsRun := by
  unfold evaluateEntryFusedChecksExcept at h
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
  simp only [fusedCheckListExcept, List.all_cons, List.all_nil, Bool.and_true,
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
      postPasses := rootLift_of_checkFusedChainExcept hFused obl.chain },
    rfl, rfl, rfl, rfl, rfl⟩

/-- info: 'IxCC.AiurBackend.CertifiedEntryFused.rootLift_of_checkFusedChainExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rootLift_of_checkFusedChainExcept

/-- info: 'IxCC.AiurBackend.CertifiedEntryFused.fusedChecksExcept_implies_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fusedChecksExcept_implies_linked

end IxCC.AiurBackend.CertifiedEntryFused
