import IxCCAiur.CertifiedEntryPost
import IxCCAiur.BigNatChainBridge
import IxCCAiur.LinkPasses
import IxCCAiur.TypedForward.World

/-! # Certified entry gate for fused builds

A fused build (`--field-lower --inline-fuse`, after the linkers and the Goldilocks limb
lowering) leaves the final linked source `s` with `Prog` functions that no longer match the
BigNat-lowered code. The gate here checks the BigNat-lowered code against the reference world
`unfusedWorld s.world fnsRun` of the functions `fnsRun` entering field lowering (linked and
limb-lowered), and connects the final world to it through the post-BigNat passes:

`s.world →(strip, FieldLower post) unfusedWorld s.world fnsIF →(InlineFuse) unfusedWorld s.world fnsFL
  →(FieldLower pre) unfusedWorld s.world fnsRun`

with `fnsFL = lowerFieldOps cfgPre fnsRun` and
`fnsIF = pruneUnreachable roots (optimizeFns fnsFL)` (`FusedChain`).

Linked functions and limb-lowered Goldilocks functions are BigNat chip bindings: the linkers
keep every unbound function verbatim, so `fnsRun` contains every unbound BigNat-lowered
function (`checkFusedBigWorld`), and each binding's behaviour is its `BigBoundSoundRelative`
contract against `unfusedWorld s.world fnsRun`.

* `rootLift_inlineFuse_unfused`: the `InlineFuse` step between reference worlds, with the root
  arguments' `ValOk` discharged by `checkRootArity` (root signature trivially `ValOk`).
* `constHelperSpec_of_check`: the constant-helper contract of a reference world from the
  byte-check tables of `s` and the six helpers present in its functions.
* `rootLift_of_checkFusedChain`: the whole post-BigNat lift from `checkFusedChain` and the
  semantic `FusedObligations` (`U32WorldSpec` of the world entering `InlineFuse`).
* `evaluateEntryFusedChecks` / `fusedChecks_implies_linked`: the gate, constructing
  `CertifiedEntryLinked` with `wBig := unfusedWorld s.world fnsRun`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedEntryFused

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Driver (F)
open Fir (Program FunId Fun)
open Fir.Shape (ShapeCert)
open TypedLower (LoweredProgram)
open BigNatLower (BigNatPlan)
open Lower (Fn qualified funName)
open BigNatWholeProof (BigLoweredWorld)
open BigNatChainBridge (BigBoundSoundRelative)
open InlineFuseProof (WorldHasFns LibSelfContained HelpersSelfContained U32WorldSpec ValOk
  fnSigsOf isValOkTrivialList overlayWorld overlayWorld_hasFns overlayWorld_providesFns
  checkInlineFuseSideCond checkInlineFuseSideCond_sound)
open InlineFuseProof (isProgQName)
open InlineFuseDriverBridge (unfusedWorld stripProgWorld stripBogusProgDollar
  sameAuxWorld_unfusedWorld sameAuxWorld_stripBogusProgDollar stripBogusProgDollar_prepare_nonProg
  checkLibNoProgCalls checkNoDollarCalls checkProgNonGeneric checkNoDollarMaps
  evalFn_to_stripBogusProgDollar checkHelpersSelfContained checkTypedTier
  libSelfContained_unfusedWorld helpersSelfContained_unfusedWorld)
open FieldLowerProof (ConstHelperSpec)
open CertifiedPassChain (RootLift FieldLowerStep InlineFuseStep EntryAbi CertifiedEntryLinked
  CertifiedBuildOptions checkCertifiedLinked)
open CertifiedEntryPost (checkFieldLowerUnfused fieldLowerStep_of_checkFieldLowerUnfused
  checkFieldLowerTop fieldLower_top_backward unfusedWorld_prepare_other
  stripProgWorld_prepare_qualified pruneUnreachable_sublist)
open CertifiedEntryGate (entryBigLowering checkFirChain firChain_of_check checkDeadJp
  deadJpStep_of_check checkConstFoldStep constFoldStep_of_check)

/-! ## Composing root lifts -/

section Lift

variable {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
  {program : Aiur.Generic.Program Nat} {root : FunId}

theorem rootLift_trans {w1 w2 w3 : World F} (l12 : RootLift P cert plan program w1 w2 root)
    (l23 : RootLift P cert plan program w2 w3 root) :
    RootLift P cert plan program w1 w3 root := by
  unfold RootLift at *
  intro fd vals args mid h' hfun reps ok rok ev
  obtain ⟨h2, ev2⟩ := l12 fd vals args mid h' hfun reps ok rok ev
  exact l23 fd vals args mid h2 hfun reps ok rok ev2

theorem rootLift_of_backward {w1 w2 : World F}
    (hb : ∀ (args : List (SourceValue F)) (mid h' : Heap F),
      EvalFn w1 (qualified (funName root)) args mid (.field 1) h' →
      EvalFn w2 (qualified (funName root)) args mid (.field 1) h') :
    RootLift P cert plan program w1 w2 root := by
  unfold RootLift
  intro _ _ args mid h' _ _ _ _ ev
  exact ⟨h', hb args mid h' ev⟩

theorem rootLift_of_fieldLowerStep {w1 w2 : World F} (step : FieldLowerStep w1 w2) :
    RootLift P cert plan program w1 w2 root :=
  rootLift_of_backward fun _ _ _ ev => step.backward ev

end Lift

/-! ## InlineFuse between reference worlds -/

section InlineFuse

private theorem forall₂_valOk_of_trivial {enums : List Aiur.Generic.EnumDecl} {h : Heap F}
    {b : Nat} :
    ∀ {ts : List Lower.Ty} {vs : List (SourceValue F)}, isValOkTrivialList enums ts = true →
      ts.length = vs.length → List.Forall₂ (ValOk enums h b) ts vs
  | [], [], _, _ => .nil
  | _ :: _, [], _, hl => by simp at hl
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, v :: _, ht, hl => by
    simp only [InlineFuseProof.isValOkTrivialList, Bool.and_eq_true] at ht
    exact .cons (InlineFuseProof.valOk_of_isValOkTrivial v ht.1)
      (forall₂_valOk_of_trivial ht.2 (by simpa using hl))

private theorem prepare_of_evalFn {w : World F} {nm : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} (ev : EvalFn w nm args h r h') :
    ∃ res, w.prepare nm args = .ok res := by
  cases ev with
  | intro hp _ => exact ⟨_, hp⟩
  | returned hp _ => exact ⟨_, hp⟩

/-- A `Prog` name prepared by a reference world is one of its functions, called with its
arity. -/
theorem unfusedWorld_prepare_qualified_ok {w : World F} {fns : List Fn} {nm : String}
    {args : List (SourceValue F)} {res}
    (hp : (unfusedWorld w fns).prepare (qualified nm) args = .ok res) :
    ∃ f, fns.find? (fun f => qualified f.name == qualified nm) = some f ∧
      args.length = f.params.length := by
  simp only [unfusedWorld, overlayWorld] at hp
  split at hp
  · rename_i f hf
    split at hp
    · rename_i hlen
      exact ⟨f, hf, by simpa using hlen⟩
    · cases hp
  · rw [stripProgWorld_prepare_qualified] at hp
    cases hp

/-- The root `qnm` of the fused functions `fnsAfter` has the arity of its signature in the
unfused functions `fnsBefore`, and every parameter type of that signature is trivially
`ValOk`. -/
def checkRootArity (enums : List Aiur.Generic.EnumDecl) (fnsAfter fnsBefore : List Fn)
    (qnm : String) : Bool :=
  match fnsAfter.find? (fun f => qualified f.name == qnm), fnSigsOf fnsBefore qnm with
  | some f, some (ptys, _) => f.params.length == ptys.length && isValOkTrivialList enums ptys
  | _, _ => false

/-- **InlineFuse between reference worlds**: over a common base `w`, a root call accepted by
the reference world of the fused and pruned functions is accepted by the reference world of
the unfused functions. -/
theorem rootLift_inlineFuse_unfused {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {program : Aiur.Generic.Program Nat}
    {root : FunId} (w : World F) {enums : List Aiur.Generic.EnumDecl} {fns : List Fn}
    {roots : List String}
    (hchk : checkInlineFuseSideCond enums fns = true)
    (hndOpt : ((InlineFuse.optimizeFns fns).map (·.name)).Nodup)
    (hLib : LibSelfContained (unfusedWorld w fns))
    (hHelp : HelpersSelfContained (unfusedWorld w fns) fns)
    (hSpec : U32WorldSpec (unfusedWorld w fns))
    (harity : checkRootArity enums
      (InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns)) fns
      (qualified (funName root)) = true) :
    RootLift P cert plan program
      (unfusedWorld w (InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns)))
      (unfusedWorld w fns) root := by
  unfold RootLift
  intro _ _ args mid h' _ _ _ _ ev
  have hnd := (checkInlineFuseSideCond_sound hchk).nodup
  have hndPr : ((InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns)).map
      (·.name)).Nodup :=
    hndOpt.sublist ((pruneUnreachable_sublist roots _).map _)
  obtain ⟨_, hp⟩ := prepare_of_evalFn ev
  obtain ⟨f, hf, hlen⟩ := unfusedWorld_prepare_qualified_ok hp
  unfold checkRootArity at harity
  rw [hf] at harity
  cases hsig : fnSigsOf fns (qualified (funName root)) with
  | none => rw [hsig] at harity; cases harity
  | some sig =>
    obtain ⟨ptys, rty⟩ := sig
    rw [hsig] at harity
    simp only [Bool.and_eq_true, beq_iff_eq] at harity
    have hArgs : List.Forall₂ (ValOk enums mid mid.length) ptys args :=
      forall₂_valOk_of_trivial harity.2 (harity.1.symm.trans hlen.symm)
    have hOnly : ∀ g ∈ InlineFuse.optimizeFns fns,
        g ∉ InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns) →
        ∀ a res, (unfusedWorld w (InlineFuse.pruneUnreachable roots
          (InlineFuse.optimizeFns fns))).prepare (qualified g.name) a ≠ .ok res := by
      intro g hg hgnot a res hp'
      have hnot : ∀ f' ∈ InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns),
          qualified f'.name ≠ qualified g.name := by
        intro f' hf' heq
        have hf'opt := (pruneUnreachable_sublist roots _).subset hf'
        have hfg : f' = g :=
          List.inj_on_of_nodup_map hndOpt hf'opt hg (InlineFuseProof.qualified_inj heq)
        exact hgnot (hfg ▸ hf')
      rw [unfusedWorld_prepare_other w hnot, stripProgWorld_prepare_qualified] at hp'
      cases hp'
    have step : InlineFuseStep
        (unfusedWorld w (InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns)))
        (unfusedWorld w fns) (qualified (funName root)) args mid :=
      .fuse enums fns roots ptys rty hchk
        ((sameAuxWorld_unfusedWorld w _).trans (sameAuxWorld_unfusedWorld w _).symm)
        (overlayWorld_hasFns _ hndPr) hOnly
        (overlayWorld_hasFns _ hnd) (overlayWorld_providesFns _ hnd)
        (fun m a hm => (InlineFuseProof.overlayWorld_prepare_nonProg _ _ hm a).trans
          (InlineFuseProof.overlayWorld_prepare_nonProg _ _ hm a).symm)
        hLib hHelp hSpec hsig hArgs
    exact ⟨h', step.backward ev⟩

/-- **Pruning between reference worlds** (`forcePrune`, and the pruning half of `InlineFuse`):
over a common base `w`, any call accepted by the reference world of the pruned functions is
accepted by the reference world of all functions. -/
theorem unfusedWorld_prune_backward (w : World F) {roots : List String} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup) {nm : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn (unfusedWorld w (InlineFuse.pruneUnreachable roots fns)) nm args h r h') :
    EvalFn (unfusedWorld w fns) nm args h r h' := by
  refine InlineFuseProof.pruneUnreachable_backward
    ((sameAuxWorld_unfusedWorld w _).trans (sameAuxWorld_unfusedWorld w _).symm)
    (overlayWorld_hasFns _ (hnd.sublist ((pruneUnreachable_sublist roots fns).map _)))
    (overlayWorld_providesFns _ hnd) ?_ ev
  intro nm' args' res hnot hprep
  rw [unfusedWorld_prepare_other w hnot] at hprep
  by_cases hex : ∃ f ∈ fns, qualified f.name = nm'
  · obtain ⟨f, _, rfl⟩ := hex
    rw [stripProgWorld_prepare_qualified] at hprep
    cases hprep
  · rw [unfusedWorld_prepare_other w (fun f hf heq => hex ⟨f, hf, heq⟩)]
    exact hprep

end InlineFuse

/-! ## Constant-helper contracts of a reference world -/

section ConstHelpers

/-- The 56-bit arithmetic helpers `TypedLower` emits, whose constant calls field lowering
folds. -/
def constHelperFns (usePair : Bool) : List Fn :=
  [TypedLower.checkU24Fn usePair, TypedLower.checkU56Fn usePair,
   TypedLower.subBorrow56Fn usePair, TypedLower.split32_24Fn usePair, TypedLower.mul56Fn,
   TypedLower.divmod56Fn]

/-- The byte-check tables of `s` for the `usePair` tier, and every constant helper present
verbatim in `fns`. -/
def checkConstHelpers (s : Generic.Source F) (usePair : Bool) (fns : List Fn) : Bool :=
  (if usePair then
    World.checkTables s && InlineFuseDriverBridge.checkFnTyped s "UInt8::from_fields"
      [("a", .field), ("b", .field)] TypedWorld.u8FromFieldsExpr
  else TypedWorld.checkU8ByteTable s) &&
  (constHelperFns usePair).all (fun g => LinkPasses.fnMemB g fns)

theorem byteCheckProvides_unfusedWorld {s : Generic.Source F} {usePair : Bool} (fns : List Fn)
    (hlib : checkLibNoProgCalls s = true) (hndCalls : checkNoDollarCalls s = true)
    (hng : checkProgNonGeneric s = true) (hmaps : checkNoDollarMaps s = true)
    (hfwd : TypedForward.ByteCheckFwd s.world usePair) :
    PartialEvalProof.ByteCheckProvides (unfusedWorld s.world fns) usePair := by
  have lift : ∀ {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F},
      isProgQName nm = false → nm.toList.head? ≠ some '$' →
      EvalFn s.world nm args h r h' → EvalFn (unfusedWorld s.world fns) nm args h r h' := by
    intro nm args h h' r hnp hnd ev
    exact libSelfContained_unfusedWorld hlib fns (stripBogusProgDollar s.world)
      (unfusedWorld s.world fns) nm args h h' r
      ((sameAuxWorld_stripBogusProgDollar _).trans (sameAuxWorld_unfusedWorld _ _).symm)
      (InlineFuseProof.SameAuxWorld.refl _)
      (fun m a hm => stripBogusProgDollar_prepare_nonProg s.world fns hm a)
      (fun _ _ _ => rfl) hnp (evalFn_to_stripBogusProgDollar hndCalls hng hmaps hnd ev)
  unfold PartialEvalProof.ByteCheckProvides
  cases usePair with
  | false =>
    intro b hb h
    exact lift (by decide) (by decide) (hfwd b hb h).toEvalFn
  | true =>
    intro b1 b2 h1 h2 h
    exact ⟨_, lift (by decide) (by decide) (hfwd b1 b2 h1 h2 h).toEvalFn⟩

theorem arith56HintsTyped_unfusedWorld (s : Generic.Source F) (fns : List Fn) :
    PartialEvalProof.Arith56HintsTyped (unfusedWorld s.world fns) where
  bytes8_typed k := by
    simp [unfusedWorld, overlayWorld, stripProgWorld, Generic.Source.world, sourceWorld, hasType,
      PartialEvalProof.bytes8Const, Value.type, wellFormed, Generic.Ty.toCore]
  tuple2_typed q r := by
    simp [unfusedWorld, overlayWorld, stripProgWorld, Generic.Source.world, sourceWorld, hasType,
      PartialEvalProof.tuple2Const, Value.type, wellFormed, Generic.Ty.toCore]

/-- **Checked constant-helper contract of a reference world**: the byte-check tables of the
final source and the six helpers present in `fns` give `ConstHelperSpec` over
`unfusedWorld s.world fns`. -/
theorem constHelperSpec_of_check {s : Generic.Source F} {usePair : Bool} {fns : List Fn}
    (hchk : checkConstHelpers s usePair fns = true) (hnd : (fns.map (·.name)).Nodup)
    (hlib : checkLibNoProgCalls s = true) (hndCalls : checkNoDollarCalls s = true)
    (hng : checkProgNonGeneric s = true) (hmaps : checkNoDollarMaps s = true) :
    ConstHelperSpec (p := FieldLower.goldilocksModulus) (unfusedWorld s.world fns) := by
  unfold checkConstHelpers at hchk
  obtain ⟨htab, hfns⟩ := (Bool.and_eq_true _ _).mp hchk
  have hfwd : TypedForward.ByteCheckFwd s.world usePair := by
    cases usePair with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htab
      exact TypedForward.byteCheckFwd_false_of_check htab
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true] at htab
      exact TypedForward.byteCheckFwd_true_of_check htab.1 htab.2
  have hmem : ∀ g ∈ constHelperFns usePair, g ∈ fns :=
    fun g hg => LinkPasses.mem_of_fnMemB (List.all_eq_true.mp hfns g hg)
  have prov : ∀ g ∈ constHelperFns usePair, PartialEvalProof.WorldProvidesFn
      (unfusedWorld s.world fns) (qualified g.name) (g.params.map Prod.fst)
      (Lower.qualifyExprF F g.body) :=
    fun g hg => overlayWorld_providesFns _ hnd g (hmem g hg)
  exact CertifiedPassChain.constHelperSpec_of_arith56World
    (byteCheckProvides_unfusedWorld fns hlib hndCalls hng hmaps hfwd)
    (arith56HintsTyped_unfusedWorld s fns)
    (prov (TypedLower.checkU24Fn usePair) (by simp [constHelperFns]))
    (prov (TypedLower.checkU56Fn usePair) (by simp [constHelperFns]))
    (prov (TypedLower.subBorrow56Fn usePair) (by simp [constHelperFns]))
    (prov (TypedLower.split32_24Fn usePair) (by simp [constHelperFns]))
    (prov TypedLower.mul56Fn (by simp [constHelperFns]))
    (prov TypedLower.divmod56Fn (by simp [constHelperFns]))

end ConstHelpers

/-! ## The fused post-BigNat chain -/

/-- The post-BigNat functions of a fused build: `fnsRun` enters the first field lowering
(`cfgPre`), `InlineFuse` prunes to `roots`, and the second field lowering (`cfgPost`) produces
the final `Prog` functions. -/
structure FusedChain where
  fnsRun : List Fn
  cfgPre : FieldLower.Config
  roots : List String
  cfgPost : FieldLower.Config
  /-- Byte-check tier of the constant helpers (`UInt8::from_fields` pairs or `U8Byte::check`). -/
  usePair : Bool

namespace FusedChain

/-- Functions after the first field lowering. -/
abbrev fnsFL (c : FusedChain) : List Fn := FieldLower.lowerFieldOps c.cfgPre c.fnsRun

/-- Functions after `InlineFuse` and pruning. -/
abbrev fnsIF (c : FusedChain) : List Fn :=
  InlineFuse.pruneUnreachable c.roots (InlineFuse.optimizeFns c.fnsFL)

end FusedChain

/-- Decidable side conditions of the fused post-BigNat chain on the final source `s`, for the
root `Prog::f<root>`. -/
def checkFusedChain (s : Generic.Source F) (enums : List Aiur.Generic.EnumDecl) (c : FusedChain)
    (root : FunId) : Bool :=
  checkFieldLowerUnfused s c.cfgPre c.fnsRun &&
  checkInlineFuseSideCond enums c.fnsFL &&
  decide (((InlineFuse.optimizeFns c.fnsFL).map (·.name)).Nodup) &&
  checkHelpersSelfContained c.fnsFL &&
  checkRootArity enums c.fnsIF c.fnsFL (qualified (funName root)) &&
  checkFieldLowerTop s c.cfgPost c.fnsIF &&
  (!c.cfgPre.foldConstHelpers || checkConstHelpers s c.usePair c.fnsRun) &&
  (!c.cfgPost.foldConstHelpers || checkConstHelpers s c.usePair c.fnsIF)

/-- Semantic contract of the fused chain that no Bool check covers: the `UInt32` contracts
of the reference world entering `InlineFuse`. -/
structure FusedObligations (s : Generic.Source F) (c : FusedChain) : Prop where
  u32 : U32WorldSpec (unfusedWorld s.world c.fnsFL)

/-- Decidable sufficient condition for `FusedObligations`: the `UInt8`/`UInt32` library tables
and functions of `s`, and the twelve `Prog` arithmetic and `UInt32` helpers verbatim in the
functions entering `InlineFuse`. -/
def checkFusedU32 (s : Generic.Source F) (c : FusedChain) : Bool :=
  checkTypedTier s .u32 && InlineFuseDriverBridge.checkU32ExtraTables s &&
  InlineFuseDriverBridge.checkU32LibTyped s && checkLibNoProgCalls s &&
  decide ((c.fnsFL.map (·.name)).Nodup) && InlineFuseDriverBridge.checkU32HelpersInFns c.fnsFL

theorem fusedObligations_of_checkFusedU32 {s : Generic.Source F} {c : FusedChain}
    (h : checkFusedU32 s c = true) : FusedObligations s c := by
  simp only [checkFusedU32, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨htier, hextra⟩, hlibT⟩, hlib⟩, hnd⟩, hhelp⟩ := h
  exact ⟨(InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorld_of_check
    TypedGadgets.fieldCompatible64_goldilocks htier hextra hlibT hlib hnd hhelp).toU32WorldSpec⟩

/-- **Fused post-BigNat lift**: a checked fused chain lifts every typed root call accepted by
the final source `s` to the reference world of `fnsRun`. -/
theorem rootLift_of_checkFusedChain {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {program : Aiur.Generic.Program Nat}
    {s : Generic.Source F} {enums : List Aiur.Generic.EnumDecl} {c : FusedChain} {root : FunId}
    (hchk : checkFusedChain s enums c root = true) (obl : FusedObligations s c) :
    RootLift P cert plan program s.world (unfusedWorld s.world c.fnsRun) root := by
  simp only [checkFusedChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hPre, hIF⟩, hndOpt⟩, hhelp⟩, harity⟩, hTop⟩, hcPre⟩, hcPost⟩ := hchk
  have hPre' := hPre
  simp only [checkFieldLowerUnfused, Bool.and_eq_true, decide_eq_true_eq] at hPre'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hndRun⟩, _⟩, _⟩, hlib⟩, hndCalls⟩, hng⟩, hmaps⟩, _⟩ := hPre'
  have hTop' := hTop
  simp only [checkFieldLowerTop, checkFieldLowerUnfused, Bool.and_eq_true,
    decide_eq_true_eq] at hTop'
  have hndIF : (c.fnsIF.map (·.name)).Nodup := hTop'.1.1.1.1.1.1.1.1.1.2
  have constPre : c.cfgPre.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus) (unfusedWorld s.world c.fnsRun) := by
    intro hf
    rw [hf] at hcPre
    exact constHelperSpec_of_check (by simpa using hcPre) hndRun hlib hndCalls hng hmaps
  have constPost : c.cfgPost.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus) (unfusedWorld s.world c.fnsIF) := by
    intro hf
    rw [hf] at hcPost
    exact constHelperSpec_of_check (by simpa using hcPost) hndIF hlib hndCalls hng hmaps
  have top : RootLift P cert plan program s.world (unfusedWorld s.world c.fnsIF) root :=
    rootLift_of_backward fun _ _ _ ev =>
      fieldLower_top_backward hTop constPost
        (InlineFuseDriverBridge.head?_ne_dollar_of_qualified _) ev
  have fuse : RootLift P cert plan program (unfusedWorld s.world c.fnsIF)
      (unfusedWorld s.world c.fnsFL) root :=
    rootLift_inlineFuse_unfused s.world hIF hndOpt (libSelfContained_unfusedWorld hlib _)
      (helpersSelfContained_unfusedWorld hlib (checkInlineFuseSideCond_sound hIF).nodup hhelp)
      obl.u32 harity
  have pre : RootLift P cert plan program (unfusedWorld s.world c.fnsFL)
      (unfusedWorld s.world c.fnsRun) root :=
    rootLift_of_fieldLowerStep (fieldLowerStep_of_checkFieldLowerUnfused hPre constPre)
  exact rootLift_trans top (rootLift_trans fuse pre)

/-! ## BigNat-lowered code against the reference world of `fnsRun` -/

/-- `BigLoweredWorld` side conditions for `unfusedWorld s.world fnsRun`: the typed tables and
kernel primitives of `s`, library functions free of `Prog` calls, distinct names in `fnsRun`,
and every unbound function of the BigNat lowering `lp` present verbatim in `fnsRun`. -/
def checkFusedBigWorld (s : Generic.Source F) (lp : LoweredProgram) (plan : BigNatPlan)
    (fnsRun : List Fn) (boundFids : List FunId) : Bool :=
  checkTypedTier s lp.tier && (plan.isEmpty || KernelPrimSpec.checkKernelPrimWorld s) &&
  checkLibNoProgCalls s && decide ((fnsRun.map (·.name)).Nodup) &&
  lp.program.functions.all (fun g =>
    !LinkPasses.isUnboundFnNameB boundFids g.name || LinkPasses.fnMemB g fnsRun)

theorem bigLoweredWorld_of_checkFused {l : Driver.TypedLinked} {lp : LoweredProgram}
    {plan : BigNatPlan} (hlow : entryBigLowering l = .ok (lp, plan)) {s : Generic.Source F}
    {fnsRun : List Fn} {boundFids : List FunId}
    (h : checkFusedBigWorld s lp plan fnsRun boundFids = true) :
    BigLoweredWorld (StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched lp
      plan (unfusedWorld s.world fnsRun) boundFids := by
  simp only [checkFusedBigWorld, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htier, hKp⟩, hlib⟩, hnd⟩, hsub⟩ := h
  refine BigNatChainBridge.bigLoweredWorld_unfusedWorld TypedGadgets.fieldCompatible64_goldilocks
    hlow htier ?_ hlib hnd ?_
  · intro hne
    rw [hne] at hKp
    simpa using hKp
  · intro g hg hunb
    have hg' := List.all_eq_true.mp hsub g hg
    rw [LinkPasses.isUnboundFnNameB_of_prop hunb] at hg'
    exact LinkPasses.mem_of_fnMemB (by simpa using hg')

/-! ## The gate -/

/-- Named Bool checks of the fused entry gate, once the source root, the FIR root `root`, the
BigNat lowering `(lp, plan)` and the alias wrapper `spec` have been selected. The first nine
are those of `CertifiedEntryGate.entryCheckList`. -/
def fusedCheckList (abi : EntryAbi) (l : Driver.TypedLinked) (front : Driver.Front) (i : Nat)
    (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit) (fuelEraseMin : Nat) (c : FusedChain)
    (bindings : List (FunId × String)) (root : FunId) (lp : LoweredProgram) (plan : BigNatPlan)
    (spec : CompressionIntrinsics.AliasSpec) : List (String × Bool) :=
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
   ("fusedBigLoweredWorld", checkFusedBigWorld l.prepared.environment.source lp plan c.fnsRun
      (bindings.map Prod.fst)),
   ("fusedChain", checkFusedChain l.prepared.environment.source l.lowered.program.enums c root)]

/-- **Certified-build gate for a fused structured public entry**: the checks of
`CertifiedEntryGate.evaluateEntryCertifiedChecks` with the BigNat-lowered code checked against
`unfusedWorld s.world c.fnsRun` (`s` the final linked source) and the fused chain `c` checked
from `s` down to that world. -/
def evaluateEntryFusedChecks (abi : EntryAbi) (l : Driver.TypedLinked) (front : Driver.Front)
    (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit) (fuelEraseMin : Nat)
    (c : FusedChain) (bindings : List (FunId × String)) : Except String Unit :=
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
          let checks := fusedCheckList abi l front i opts srcWit fuelEraseMin c bindings
            root lp plan spec
          if checks.all (·.2) then .ok ()
          else .error s!"fused entry gate: failed checks {(checks.filter (!·.2)).map (·.1)}"

/-- Semantic obligations of the fused gate: the chip-binding contracts against the reference
world of `c.fnsRun`, and the fused chain's `FusedObligations`. -/
structure FusedGateObligations (l : Driver.TypedLinked) (c : FusedChain)
    (bindings : List (FunId × String)) where
  bindSlope : Nat
  bindSlack : Nat
  boundSound : ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
    ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
        (unfusedWorld l.prepared.environment.source.world c.fnsRun) g chip bindSlope bindSlack
  chain : FusedObligations l.prepared.environment.source c

/-- No chip bindings: only the fused chain's obligations remain. -/
def FusedGateObligations.unbound (l : Driver.TypedLinked) (c : FusedChain)
    (chain : FusedObligations l.prepared.environment.source c) :
    FusedGateObligations l c [] where
  bindSlope := 0
  bindSlack := 0
  boundSound _ _ _ _ _ hmem := by cases hmem
  chain := chain

/-- No chip bindings and a passing `checkFusedU32`: nothing remains. -/
def FusedGateObligations.unboundChecked (l : Driver.TypedLinked) (c : FusedChain)
    (h : checkFusedU32 l.prepared.environment.source c = true) :
    FusedGateObligations l c [] :=
  .unbound l c (fusedObligations_of_checkFusedU32 h)

private theorem fusedCheckList_ok {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FusedChain} {bindings : List (FunId × String)} {root : FunId}
    {lp : LoweredProgram} {plan : BigNatPlan} {spec : CompressionIntrinsics.AliasSpec}
    (h : (fusedCheckList abi l front i opts srcWit fuelEraseMin c bindings root lp plan
      spec).all (·.2) = true) :
    checkFirChain front.levels.fir l.fuelErase.program l.firDead l.firPoly l.firSplit
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf = true ∧
    checkDeadJp l.firSplit l.firBase = true ∧
    checkConstFoldStep l.firBase l.firWork l.lowered.cert opts.constFold = true ∧
    ConstFoldProof.constFoldFuelSlack opts.constFold ≤ fuelEraseMin ∧
    l.fuelErase.plan.get? root = none ∧
    l.firWork.exports[i]? = some root ∧
    checkCertifiedLinked { l with bigNatPlan := plan } opts
      (StructuredEntry.functionsOnly l.firWork) l.lowered.cert = true ∧
    abi.check l.firWork l.lowered.cert plan i l.lowered.program
      l.prepared.environment.source spec = true ∧
    abi.srcCheck front.levels (StructuredEntry.functionsOnly l.firWork)
      l.lowered.cert l.lowered.program root srcWit = true ∧
    checkFusedBigWorld l.prepared.environment.source lp plan c.fnsRun
      (bindings.map Prod.fst) = true ∧
    checkFusedChain l.prepared.environment.source l.lowered.program.enums c root = true := by
  simp only [fusedCheckList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨hChain, hDj, hCf, hSlack, hRet, hP4, hGate, hAbi, hSrc, hBig, hFused⟩ := h
  exact ⟨hChain, hDj, hCf, of_decide_eq_true hSlack, Option.isNone_iff_eq_none.mp hRet,
    of_decide_eq_true hP4, hGate, hAbi, hSrc, hBig, hFused⟩

/-- **Soundness of the fused entry gate**: a passing gate, the front's FIR recheck and the
`FusedGateObligations` construct `CertifiedEntryLinked abi front i` whose FIR levels are
`front.levels`, whose lowered FIR is `l.firWork`, whose linked world and lowered code are those
of `l`, and whose BigNat world is `unfusedWorld s.world c.fnsRun`. -/
theorem fusedChecks_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FusedChain} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : FusedGateObligations l c bindings)
    (h : evaluateEntryFusedChecks abi l front i opts srcWit fuelEraseMin c bindings = .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = unfusedWorld l.prepared.environment.source.world c.fnsRun := by
  unfold evaluateEntryFusedChecks at h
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
  obtain ⟨hChain, hDj, hCf, hSlack, hRet, hP4, hGate, hAbi, hSrc, hBig, hFused⟩ :=
    fusedCheckList_ok hall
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
      retained := hRet
      exportedP4 := hP4
      shape := l.lowered.cert
      sched := l.resolvedSched
      lpBig := lp
      linked := { l with bigNatPlan := plan }
      firWorkEq := rfl
      opts := opts
      constFoldStep := constFoldStep_of_check hCf
      hFuelSlack := (Nat.sub_add_cancel hSlack).le
      gate := hGate
      spec := spec
      entryOk := hAbi
      srcWit := srcWit
      sourceOk := hSrc
      wBig := unfusedWorld l.prepared.environment.source.world c.fnsRun
      bindings := bindings
      bindSlope := obl.bindSlope
      bindSlack := obl.bindSlack
      bigWorld := bigLoweredWorld_of_checkFused hlow hBig
      boundSound := obl.boundSound lp plan hlow
      postPasses := rootLift_of_checkFusedChain hFused obl.chain },
    rfl, rfl, rfl, rfl, rfl⟩

/-- **Soundness of the fused entry gate** (`Nonempty` form). -/
theorem fusedChecks_implies {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FusedChain} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : FusedGateObligations l c bindings)
    (h : evaluateEntryFusedChecks abi l front i opts srcWit fuelEraseMin c bindings = .ok ()) :
    Nonempty (CertifiedEntryLinked abi front i) :=
  let ⟨cl, _⟩ := fusedChecks_implies_linked hFront obl h
  ⟨cl⟩

/-! ## Field lowering without fusion

`--field-lower` without `--inline-fuse` runs one field lowering of `fnsRun` (pruned to the
entry), so the post-BigNat chain is the single checked step `s.world → unfusedWorldExcept skip
s.world fnsRun` of `fieldLower_top_backwardExcept`. The names `skip` are public alias wrappers
(library functions calling `Prog::main0`), masked out of the reference world; with
`skip = []` it agrees with `unfusedWorld s.world fnsRun` on every call. -/

/-- The post-BigNat functions of an unfused field-lowered build. -/
structure FieldLowerChain where
  fnsRun : List Fn
  cfg : FieldLower.Config
  /-- Byte-check tier of the constant helpers (`UInt8::from_fields` pairs or `U8Byte::check`). -/
  usePair : Bool
  /-- Outer wrapper names masked out of the reference world. -/
  skip : List String := []

section ConstHelpersExcept

open InlineFuseDriverBridge (unfusedWorldExcept stripProgAndSkipWorld checkLibNoProgCallsExcept
  checkNoCallsTo)

theorem byteCheckProvides_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {usePair : Bool} (fns : List Fn) (hskip : CertifiedEntryPost.checkSkipNames skip = true)
    (hlib : checkLibNoProgCallsExcept skip s = true) (hnoSkip : checkNoCallsTo skip s = true)
    (hndCalls : checkNoDollarCalls s = true) (hng : checkProgNonGeneric s = true)
    (hmaps : checkNoDollarMaps s = true) (hfwd : TypedForward.ByteCheckFwd s.world usePair) :
    PartialEvalProof.ByteCheckProvides (unfusedWorldExcept skip s.world fns) usePair := by
  have hnsPair : skip.contains "UInt8::from_fields" = false :=
    CertifiedEntryPost.skip_contains_false_of_checkSkipNames hskip
      (.inr (by simp [CertifiedEntryPost.skipReservedNames]))
  have hnsByte : skip.contains "U8Byte::check" = false :=
    CertifiedEntryPost.skip_contains_false_of_checkSkipNames hskip
      (.inr (by simp [CertifiedEntryPost.skipReservedNames]))
  unfold PartialEvalProof.ByteCheckProvides
  cases usePair with
  | false =>
    intro b hb h
    exact CertifiedEntryPost.evalFn_source_to_unfusedWorldExcept hlib hndCalls hnoSkip hng hmaps
      fns (by decide) (by decide) hnsByte (hfwd b hb h).toEvalFn
  | true =>
    intro b1 b2 h1 h2 h
    exact ⟨_, CertifiedEntryPost.evalFn_source_to_unfusedWorldExcept hlib hndCalls hnoSkip hng
      hmaps fns (by decide) (by decide) hnsPair (hfwd b1 b2 h1 h2 h).toEvalFn⟩

theorem arith56HintsTyped_unfusedWorldExcept (skip : List String) (s : Generic.Source F)
    (fns : List Fn) :
    PartialEvalProof.Arith56HintsTyped (unfusedWorldExcept skip s.world fns) where
  bytes8_typed k := by
    simp [unfusedWorldExcept, overlayWorld, stripProgAndSkipWorld, Generic.Source.world,
      sourceWorld, hasType, PartialEvalProof.bytes8Const, Value.type, wellFormed,
      Generic.Ty.toCore]
  tuple2_typed q r := by
    simp [unfusedWorldExcept, overlayWorld, stripProgAndSkipWorld, Generic.Source.world,
      sourceWorld, hasType, PartialEvalProof.tuple2Const, Value.type, wellFormed,
      Generic.Ty.toCore]

/-- `constHelperSpec_of_check` for the masked reference world. -/
theorem constHelperSpec_of_checkExcept {skip : List String} {s : Generic.Source F}
    {usePair : Bool} {fns : List Fn}
    (hchk : checkConstHelpers s usePair fns = true) (hnd : (fns.map (·.name)).Nodup)
    (hskip : CertifiedEntryPost.checkSkipNames skip = true)
    (hlib : checkLibNoProgCallsExcept skip s = true) (hnoSkip : checkNoCallsTo skip s = true)
    (hndCalls : checkNoDollarCalls s = true) (hng : checkProgNonGeneric s = true)
    (hmaps : checkNoDollarMaps s = true) :
    ConstHelperSpec (p := FieldLower.goldilocksModulus) (unfusedWorldExcept skip s.world fns) := by
  unfold checkConstHelpers at hchk
  obtain ⟨htab, hfns⟩ := (Bool.and_eq_true _ _).mp hchk
  have hfwd : TypedForward.ByteCheckFwd s.world usePair := by
    cases usePair with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htab
      exact TypedForward.byteCheckFwd_false_of_check htab
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true] at htab
      exact TypedForward.byteCheckFwd_true_of_check htab.1 htab.2
  have hmem : ∀ g ∈ constHelperFns usePair, g ∈ fns :=
    fun g hg => LinkPasses.mem_of_fnMemB (List.all_eq_true.mp hfns g hg)
  have prov : ∀ g ∈ constHelperFns usePair, PartialEvalProof.WorldProvidesFn
      (unfusedWorldExcept skip s.world fns) (qualified g.name) (g.params.map Prod.fst)
      (Lower.qualifyExprF F g.body) :=
    fun g hg => overlayWorld_providesFns _ hnd g (hmem g hg)
  exact CertifiedPassChain.constHelperSpec_of_arith56World
    (byteCheckProvides_unfusedWorldExcept fns hskip hlib hnoSkip hndCalls hng hmaps hfwd)
    (arith56HintsTyped_unfusedWorldExcept skip s fns)
    (prov (TypedLower.checkU24Fn usePair) (by simp [constHelperFns]))
    (prov (TypedLower.checkU56Fn usePair) (by simp [constHelperFns]))
    (prov (TypedLower.subBorrow56Fn usePair) (by simp [constHelperFns]))
    (prov (TypedLower.split32_24Fn usePair) (by simp [constHelperFns]))
    (prov TypedLower.mul56Fn (by simp [constHelperFns]))
    (prov TypedLower.divmod56Fn (by simp [constHelperFns]))

end ConstHelpersExcept

def checkFieldLowerChain (s : Generic.Source F) (c : FieldLowerChain) : Bool :=
  CertifiedEntryPost.checkFieldLowerTopExcept c.skip s c.cfg c.fnsRun &&
  (!c.cfg.foldConstHelpers || checkConstHelpers s c.usePair c.fnsRun)

theorem rootLift_of_checkFieldLowerChain {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {program : Aiur.Generic.Program Nat}
    {s : Generic.Source F} {c : FieldLowerChain} {root : FunId}
    (hchk : checkFieldLowerChain s c = true) :
    RootLift P cert plan program s.world
      (InlineFuseDriverBridge.unfusedWorldExcept c.skip s.world c.fnsRun) root := by
  simp only [checkFieldLowerChain, Bool.and_eq_true] at hchk
  obtain ⟨hTop, hc⟩ := hchk
  obtain ⟨hndRun, hskip, hlib, hnoSkip, hndCalls, hng, hmaps⟩ :=
    CertifiedEntryPost.checkFieldLowerTopExcept_lib hTop
  have hconst : c.cfg.foldConstHelpers = true →
      ConstHelperSpec (p := FieldLower.goldilocksModulus)
        (InlineFuseDriverBridge.unfusedWorldExcept c.skip s.world c.fnsRun) := by
    intro hf
    rw [hf] at hc
    exact constHelperSpec_of_checkExcept (by simpa using hc) hndRun hskip hlib hnoSkip hndCalls
      hng hmaps
  exact rootLift_of_backward fun _ _ _ ev =>
    CertifiedEntryPost.fieldLower_top_backwardExcept_qualified hTop hconst _ ev

/-- `checkFusedBigWorld` against the masked reference world of `fnsRun`. -/
def checkFieldLowerBigWorld (s : Generic.Source F) (lp : LoweredProgram) (plan : BigNatPlan)
    (skip : List String) (fnsRun : List Fn) (boundFids : List FunId) : Bool :=
  checkTypedTier s lp.tier && (plan.isEmpty || KernelPrimSpec.checkKernelPrimWorld s) &&
  InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s &&
  decide ((fnsRun.map (·.name)).Nodup) &&
  lp.program.functions.all (fun g =>
    !LinkPasses.isUnboundFnNameB boundFids g.name || LinkPasses.fnMemB g fnsRun)

theorem bigLoweredWorld_of_checkFieldLowerBig {l : Driver.TypedLinked} {lp : LoweredProgram}
    {plan : BigNatPlan} (hlow : entryBigLowering l = .ok (lp, plan)) {s : Generic.Source F}
    {skip : List String} {fnsRun : List Fn} {boundFids : List FunId}
    (h : checkFieldLowerBigWorld s lp plan skip fnsRun boundFids = true) :
    BigLoweredWorld (StructuredEntry.functionsOnly l.firWork) l.lowered.cert l.resolvedSched lp
      plan (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) boundFids := by
  simp only [checkFieldLowerBigWorld, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htier, hKp⟩, hlib⟩, hnd⟩, hsub⟩ := h
  refine BigNatChainBridge.bigLoweredWorld_unfusedWorldExcept
    TypedGadgets.fieldCompatible64_goldilocks ⟨_, hlow⟩ htier ?_ hlib hnd ?_
  · intro hne
    rw [hne] at hKp
    simpa using hKp
  · intro g hg hunb
    have hg' := List.all_eq_true.mp hsub g hg
    rw [LinkPasses.isUnboundFnNameB_of_prop hunb] at hg'
    exact LinkPasses.mem_of_fnMemB (by simpa using hg')

/-- Named Bool checks of the field-lowering entry gate: those of `fusedCheckList` with the
single field-lowering step in place of the fused chain. -/
def fieldLowerCheckList (abi : EntryAbi) (l : Driver.TypedLinked) (front : Driver.Front)
    (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit) (fuelEraseMin : Nat)
    (c : FieldLowerChain) (bindings : List (FunId × String)) (root : FunId)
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
   ("fieldLowerBigLoweredWorld", checkFieldLowerBigWorld l.prepared.environment.source lp plan
      c.skip c.fnsRun (bindings.map Prod.fst)),
   ("fieldLowerChain", checkFieldLowerChain l.prepared.environment.source c)]

/-- **Certified-build gate for an unfused field-lowered structured public entry.** -/
def evaluateEntryFieldLowerChecks (abi : EntryAbi) (l : Driver.TypedLinked)
    (front : Driver.Front) (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit)
    (fuelEraseMin : Nat) (c : FieldLowerChain) (bindings : List (FunId × String)) :
    Except String Unit :=
  match front.levels.src.roots[i]? with
  | none => .error s!"field-lower entry gate: source root {i} is missing"
  | some _ =>
    match front.levels.fir.exports[i]? with
    | none => .error s!"field-lower entry gate: FIR export {i} is missing"
    | some root =>
      match entryBigLowering l with
      | .error e => .error s!"field-lower entry gate: BigNat lowering of the working FIR failed: {e}"
      | .ok (lp, plan) =>
        match l.aliasSpec? with
        | none => .error "field-lower entry gate: the build has no public alias wrapper"
        | some spec =>
          let checks := fieldLowerCheckList abi l front i opts srcWit fuelEraseMin c bindings
            root lp plan spec
          if checks.all (·.2) then .ok ()
          else .error s!"field-lower entry gate: failed checks {(checks.filter (!·.2)).map (·.1)}"

/-- Chip-binding contracts of the field-lowering gate against the masked reference world of
`c.fnsRun`. -/
structure FieldLowerGateObligations (l : Driver.TypedLinked) (c : FieldLowerChain)
    (bindings : List (FunId × String)) where
  bindSlope : Nat
  bindSlack : Nat
  boundSound : ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
    ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
        (InlineFuseDriverBridge.unfusedWorldExcept c.skip l.prepared.environment.source.world
          c.fnsRun) g chip bindSlope bindSlack

/-- No chip bindings: nothing remains. -/
def FieldLowerGateObligations.unbound (l : Driver.TypedLinked) (c : FieldLowerChain) :
    FieldLowerGateObligations l c [] where
  bindSlope := 0
  bindSlack := 0
  boundSound _ _ _ _ _ hmem := by cases hmem

/-- **Soundness of the field-lowering entry gate**: a passing gate, the front's FIR recheck and
the binding contracts construct `CertifiedEntryLinked abi front i` whose BigNat world is
`unfusedWorldExcept c.skip s.world c.fnsRun`. -/
theorem fieldLowerChecks_implies_linked_source {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FieldLowerChain} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : FieldLowerGateObligations l c bindings)
    (h : evaluateEntryFieldLowerChecks abi l front i opts srcWit fuelEraseMin c bindings = .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.P1 = l.fuelErase.program ∧ cl.srcWit = srcWit ∧
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun := by
  unfold evaluateEntryFieldLowerChecks at h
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
  simp only [fieldLowerCheckList, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at hall
  obtain ⟨hChain, hDj, hCf, hSlack, hRet, hP4, hGate, hAbi, hSrc, hBig, hFl⟩ := hall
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
      wBig := InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun
      bindings := bindings
      bindSlope := obl.bindSlope
      bindSlack := obl.bindSlack
      bigWorld := bigLoweredWorld_of_checkFieldLowerBig hlow hBig
      boundSound := obl.boundSound lp plan hlow
      postPasses := rootLift_of_checkFieldLowerChain hFl },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The program and world projections of the certified entry witness. -/
theorem fieldLowerChecks_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {c : FieldLowerChain} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : FieldLowerGateObligations l c bindings)
    (h : evaluateEntryFieldLowerChecks abi l front i opts srcWit fuelEraseMin c bindings = .ok ()) :
    ∃ cl : CertifiedEntryLinked abi front i,
      cl.levels = front.levels ∧ cl.P4 = l.firWork ∧ cl.linked.lowered = l.lowered ∧
      cl.linked.prepared.environment.source.world = l.prepared.environment.source.world ∧
      cl.wBig = InlineFuseDriverBridge.unfusedWorldExcept c.skip
        l.prepared.environment.source.world c.fnsRun := by
  obtain ⟨w, _, _, hw⟩ := fieldLowerChecks_implies_linked_source hFront obl h
  exact ⟨w, hw⟩

/-- info: 'IxCC.AiurBackend.CertifiedEntryFused.fieldLowerChecks_implies_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fieldLowerChecks_implies_linked

/-- info: 'IxCC.AiurBackend.CertifiedEntryFused.rootLift_of_checkFusedChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rootLift_of_checkFusedChain

/-- info: 'IxCC.AiurBackend.CertifiedEntryFused.fusedChecks_implies_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fusedChecks_implies_linked

end IxCC.AiurBackend.CertifiedEntryFused
