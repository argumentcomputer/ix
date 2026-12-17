import IxCCAiur.Driver
import IxCCAiur.BigNatWholeProof
import IxCCAiur.BigNatBindingContracts
import IxCCAiur.BigNatAcceptedCall
import IxCCAiur.FirPassCompose
import IxCCAiur.FieldLowerProof
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.PartialEvalProof
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.KernelPrimLink
import IxCCAiur.BytesPrimLink
import IxCCAiur.CodecPrimLink
import IxCCAiur.ContainerPrimLink
import IxCCAiur.RecursiveFirPublic
import IxCCAiur.RecursiveFirFront
import IxCCAiur.AggrEnvelopeFirInput
import IxCCAiur.AggrEnvelopeFirPublic
import IxCCAiur.AggrEnvelopeOrd
import IxCCAiur.DirectEntryOrd
import IxCCAiur.ConstFoldProof
import IxCCAiur.DeadJpEraseProof
import IxCCAiur.BigNatGlAddProof

/-! # Certified-Build Gate and Whole-Entry Pass Chain over `Driver.TypedLinked`

Composes the verified backend passes in `Driver.lean` execution order into whole-entry
backward soundness theorems over `Driver.TypedLinked`:

1. **Certified-Build Gate (`CertifiedBuildOptions`, `checkCertifiedLinked`)**:
   Enforces that unproved or unchecked lowering options are disallowed (`bigNatProofFragment = true`,
   `fastGoldilocksAdd = false` unless guarded addition checks passed, `fastGoldilocksLimbs = false`
   unless guarded multiplication checks passed, `constFold = false` unless `ConstFoldProof` checks
   passed, nonempty `BigNatPlan`, `bigCoreProgram = true`, and checked runtime libraries).
2. **Composed 5-Linker Backward Pass (`LinkPassesBundle`, `linkPasses_backward_gen`)**:
   Chains `ContainerPrimLink` → `CodecPrimLink` → `BytesPrimLink` → `KernelPrimLink` →
   `CompressionIntrinsics` in exact driver order (with identity steps when a linker has
   no active bindings).
3. **Post-BigNat Pass Chain (`PostBigNatChain`)**:
   Chains `FieldLower` (post-inline, including constructive `ConstHelperSpec` for
   `foldConstHelpers = true`) → optional `PartialEval` → `InlineFuse` →
   `FieldLower` (pre-inline) → 5-linkers, lifting `EvalFn` on `Prog::f<root>` from
   `linked.prepared.environment.source.world` back to the `BigNatLower` world `wBig`.
4. **Whole-Entry Certified Soundness over `Driver.TypedLinked`**:
   Composes the structured public entry (`RecursiveFirInput.publicEntryOk` for the
   recursive verifier; `AggrStreamABI` checked ingress + `envelopeFirInputsOk` for the
   aggregation envelope) with `PostBigNatChain`, `BigNatWholeProof` (with chip bindings
   including guarded Goldilocks limb addition/multiplication and `ptrEq` clock budget),
   `ConstFoldProof.ConstFoldStep`, `FirPassCompose.FirChain`, and `Recheck.runFir` all
   the way back to `Src.run` on the checked source program. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedPassChain

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Driver (F)
open Fir (Program FunId Fun)
open Fir.Shape (ShapeCert ValsOk)
open Schedule (CircuitSchedule)
open Lower (Fn qualified funName entryName)
open TypedLower (LoweredProgram)
open TypedGadgets (fieldCompatible64_goldilocks)
open TypedBackward (dummyEnc)
open Backward (EvalFnN)
open BigNatLower (BigNatPlan)
open BigNatWholeProof
open BigNatChainBridge (BigBoundSoundRelative)
open RecursiveFirInput (CtorSlot BytesLayout PublicWords SourceCtors
  sourceLayoutOk srcDigest srcBytes ctorMatchesStructured structuredVal_con_of_matches)

/-! ## Section 1: Certified-Build Gate -/

/-- Build-option record audited by the certified-build gate.
Explicitly tracks guarded fast paths (`fastGoldilocksAdd`, `fastGoldilocksLimbs`) and FIR
constant folding (`constFold`) alongside their verification flags so certified theorems
cannot cover an unchecked build configuration. -/
structure CertifiedBuildOptions where
  compression : Driver.CompressionOptions
  constFold : Bool
  guardedGlMulChecked : Bool
  guardedGlAddChecked : Bool := false
  constFoldChecked : Bool := false
  deriving BEq, DecidableEq, Repr

/-- Decidable certified-build policy:
- `bigNatProofFragment = true` (whole-program BigNat proof fragment enforced),
- `fastGoldilocksAdd = false` or `guardedGlAddChecked = true` (guarded addition check enforced),
- `fastGoldilocksLimbs = false` or `guardedGlMulChecked = true` (guarded multiplication check enforced),
- `constFold = false` or `constFoldChecked = true` (`ConstFoldProof.checkConstFold` enforced). -/
def CertifiedBuildOptions.ok (opts : CertifiedBuildOptions) : Bool :=
  opts.compression.bigNatProofFragment &&
  (!opts.compression.fastGoldilocksAdd || opts.guardedGlAddChecked) &&
  (!opts.compression.fastGoldilocksLimbs || opts.guardedGlMulChecked) &&
  (!opts.constFold || opts.constFoldChecked)

/-- Canonical certified production options: fragment check enabled, all optional fast paths off. -/
def CertifiedBuildOptions.productionCertified (entryName? : Option String := none) :
    CertifiedBuildOptions :=
  { compression :=
      { entryName := entryName?
        assertOk := false
        emulateGoldilocks := false
        linkBlake3 := true
        witnessIO := true
        fastGoldilocksLimbs := false
        fastGoldilocksAdd := false
        bigNatProofFragment := true }
    constFold := false
    guardedGlMulChecked := false
    guardedGlAddChecked := false
    constFoldChecked := false }

/-- Optimized certified production options: enables guarded Goldilocks limb multiplication,
guarded Goldilocks limb addition, and FIR constant folding with all verification flags set. -/
def CertifiedBuildOptions.productionOptimized (entryName? : Option String := none) :
    CertifiedBuildOptions :=
  { compression :=
      { entryName := entryName?
        assertOk := false
        emulateGoldilocks := false
        linkBlake3 := true
        witnessIO := true
        fastGoldilocksLimbs := true
        fastGoldilocksAdd := true
        bigNatProofFragment := true }
    constFold := true
    guardedGlMulChecked := true
    guardedGlAddChecked := true
    constFoldChecked := true }

theorem CertifiedBuildOptions.productionCertified_ok (entryName? : Option String) :
    (CertifiedBuildOptions.productionCertified entryName?).ok = true := rfl

theorem CertifiedBuildOptions.productionOptimized_ok (entryName? : Option String) :
    (CertifiedBuildOptions.productionOptimized entryName?).ok = true := rfl

theorem CertifiedBuildOptions.ok_spec {opts : CertifiedBuildOptions} (h : opts.ok = true) :
    opts.compression.bigNatProofFragment = true ∧
    (opts.compression.fastGoldilocksAdd = false ∨ opts.guardedGlAddChecked = true) ∧
    (opts.compression.fastGoldilocksLimbs = false ∨ opts.guardedGlMulChecked = true) ∧
    (opts.constFold = false ∨ opts.constFoldChecked = true) := by
  simp only [CertifiedBuildOptions.ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Decidable certified-build gate over a `Driver.TypedLinked` and its lowered internal FIR. -/
def checkCertifiedLinked (l : Driver.TypedLinked) (opts : CertifiedBuildOptions)
    (PWorkLower : Program) (cert : ShapeCert) : Bool :=
  let s := l.prepared.environment.source
  opts.ok &&
  l.shapeAccepted &&
  !l.bigNatPlan.isEmpty &&
  bigCoreProgram PWorkLower cert l.bigNatPlan &&
  KernelPrimSpec.checkKernelPrimWorld s &&
  Blake3Spec.checkBlake3World s &&
  WitnessIO.checkIxvmIOFunctions s &&
  WitnessIO.checkStarkIOFunctions s

theorem checkCertifiedLinked_spec {l : Driver.TypedLinked} {opts : CertifiedBuildOptions}
    {PWorkLower : Program} {cert : ShapeCert}
    (h : checkCertifiedLinked l opts PWorkLower cert = true) :
    opts.ok = true ∧
    l.shapeAccepted = true ∧
    l.bigNatPlan.isEmpty = false ∧
    bigCoreProgram PWorkLower cert l.bigNatPlan = true ∧
    KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true ∧
    Blake3Spec.checkBlake3World l.prepared.environment.source = true ∧
    WitnessIO.checkIxvmIOFunctions l.prepared.environment.source = true ∧
    WitnessIO.checkStarkIOFunctions l.prepared.environment.source = true := by
  simp only [checkCertifiedLinked, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## Section 2: Composed 5-Linker Backward Pass -/

section LinkPasses

variable {K : Type} [Field K] [DecidableEq K]

/-- Stage-wise backward bridge matching the exact 5-linker sequence in `Driver.applyTypedOptsChecked`:
1. `CompressionIntrinsics` (`wComp → wOrig`, or identity),
2. `KernelPrimLink` (`wKern → wComp`, or identity),
3. `BytesPrimLink` (`wBytes → wKern`, or identity),
4. `CodecPrimLink` (`wCodec → wBytes`, or identity),
5. `ContainerPrimLink` (`wFinal → wCodec`, or identity). -/
structure LinkPassesStep (wFinal wOrig : World K) (nm : String) where
  wComp : World K
  wKern : World K
  wBytes : World K
  wCodec : World K
  compStep :
    (wComp = wOrig) ∨
    ∃ (cfg : CompressionIntrinsics.CompressionConfig) (fns : List Fn),
      CompressionIntrinsicsProof.notAdapterCall
        (CompressionIntrinsicsProof.compressionAdapters cfg fns) nm = true ∧
      Nonempty (CompressionIntrinsicsProof.CompressionLowerBridgeGen wComp cfg fns wOrig)
  kernStep :
    (wKern = wComp) ∨
    ∃ (cfg : KernelPrimLink.KernelPrimConfig) (fns : List Fn),
      Nonempty (KernelPrimLink.KernelPrimLowerBridge wKern cfg fns wComp)
  bytesStep :
    (wBytes = wKern) ∨
    ∃ (cfg : BytesPrimLink.BytesPrimConfig) (fns : List Fn),
      Nonempty (BytesPrimLink.BytesPrimLowerBridge wBytes cfg fns wKern)
  codecStep :
    (wCodec = wBytes) ∨
    ∃ (cfg : CodecPrimLink.CodecPrimConfig) (fns : List Fn),
      Nonempty (CodecPrimLink.CodecPrimLowerBridge wCodec cfg fns wBytes)
  containerStep :
    (wFinal = wCodec) ∨
    ∃ (cfg : ContainerPrimLink.ContainerPrimConfig) (fns : List Fn),
      Nonempty (ContainerPrimLink.ContainerPrimLowerBridge wFinal cfg fns wCodec)

def LinkPassesStep.refl (w : World K) (nm : String) : LinkPassesStep w w nm :=
  ⟨w, w, w, w, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

/-- Lift any `EvalFn` backward across all five driver primitive linkers preserving arguments,
heap, and result identically. -/
theorem LinkPassesStep.backward {wFinal wOrig : World K} {nm : String}
    (step : LinkPassesStep wFinal wOrig nm)
    {args : List (SourceValue K)} {h h' : Heap K} {r : SourceValue K}
    (ev : EvalFn wFinal nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evCodec : EvalFn step.wCodec nm args h r h' := by
    rcases step.containerStep with hEq | ⟨_, _, ⟨b⟩⟩
    · exact hEq ▸ ev
    · exact b.backward ev
  have evBytes : EvalFn step.wBytes nm args h r h' := by
    rcases step.codecStep with hEq | ⟨_, _, ⟨b⟩⟩
    · exact hEq ▸ evCodec
    · exact b.backward evCodec
  have evKern : EvalFn step.wKern nm args h r h' := by
    rcases step.bytesStep with hEq | ⟨_, _, ⟨b⟩⟩
    · exact hEq ▸ evBytes
    · exact b.backward evBytes
  have evComp : EvalFn step.wComp nm args h r h' := by
    rcases step.kernStep with hEq | ⟨_, _, ⟨b⟩⟩
    · exact hEq ▸ evKern
    · exact b.backward evKern
  rcases step.compStep with hEq | ⟨_, _, hna, ⟨b⟩⟩
  · exact hEq ▸ evComp
  · exact b.backward hna evComp

end LinkPasses

/-! ## Section 3: Composed Post-BigNat Pass Chain (`FieldLower`, `InlineFuse`, `PartialEval`) -/

/-- Backward witness for one `FieldLower.lowerProgram` pass over Goldilocks
(either identity when `fieldLower = false`, or the checked hypotheses of
`FieldLowerProof.lowerFieldOps_backward_goldilocks`). -/
inductive FieldLowerStep (wAfter wBefore : World F) : Prop where
  | refl (h : wAfter = wBefore)
  | lower (wMid : World F) (cfg : FieldLower.Config) (fns : List Fn)
      (hpEq : cfg.ambientModulus = FieldLower.goldilocksModulus)
      (hauxPM : InlineFuseProof.SameAuxWorld wAfter wMid)
      (hauxMO : InlineFuseProof.SameAuxWorld wMid wBefore)
      (hndNames : (fns.map (·.name)).Nodup)
      (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
      (hPlain : ∀ f ∈ fns, Lower.isPlainExpr f.body = true)
      (hPrunedHas : InlineFuseProof.WorldHasFns wAfter (FieldLower.lowerFieldOps cfg fns))
      (hMidHas : InlineFuseProof.WorldHasFns wMid (FieldLower.lowerFieldOpsCore cfg fns))
      (hMidProv : InlineFuseProof.WorldProvidesFns wMid (FieldLower.lowerFieldOpsCore cfg fns))
      (hOrigHas : InlineFuseProof.WorldHasFns wBefore fns)
      (hOrigProv : InlineFuseProof.WorldProvidesFns wBefore fns)
      (hExtPM : ∀ nm args res,
        (∀ f ∈ FieldLower.lowerFieldOps cfg fns, qualified f.name ≠ nm) →
        wAfter.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
      (hExtMO : ∀ nm args res,
        (∀ f' ∈ FieldLower.lowerFieldOpsCore cfg fns, qualified f'.name ≠ nm) →
        wMid.prepare nm args = .ok res → wBefore.prepare nm args = .ok res)
      (hspec : FieldLowerProof.FieldLowerSpec wBefore (FieldLower.effectiveBindings cfg fns)
        cfg.foldConstHelpers)

/-- Constructive builder of `FieldLowerProof.ConstHelperSpec` over Goldilocks (`F`) from
`PartialEvalProof`'s 56-bit arithmetic helper contracts (`check_u24`, `check_u56`,
`split_32_24`, `sub_borrow_56`, `mul_56`, `divmod_56`), discharging `FieldLower.Config.foldConstHelpers = true`. -/
theorem constHelperSpec_of_arith56World {w : World F} {usePair : Bool}
    (hbc : PartialEvalProof.ByteCheckProvides w usePair)
    (hhints : PartialEvalProof.Arith56HintsTyped w)
    (hU24 : PartialEvalProof.WorldProvidesFn w (qualified "check_u24") ["x"]
      (Lower.qualifyExprF F (TypedLower.checkU24Fn usePair).body))
    (hU56 : PartialEvalProof.WorldProvidesFn w (qualified "check_u56") ["x"]
      (Lower.qualifyExprF F (TypedLower.checkU56Fn usePair).body))
    (hSub : PartialEvalProof.WorldProvidesFn w (qualified "sub_borrow_56") ["x", "y"]
      (Lower.qualifyExprF F (TypedLower.subBorrow56Fn usePair).body))
    (hSplit : PartialEvalProof.WorldProvidesFn w (qualified "split_32_24") ["x"]
      (Lower.qualifyExprF F (TypedLower.split32_24Fn usePair).body))
    (hMul : PartialEvalProof.WorldProvidesFn w (qualified "mul_56") ["x", "y"]
      (Lower.qualifyExprF F TypedLower.mul56Fn.body))
    (hDiv : PartialEvalProof.WorldProvidesFn w (qualified "divmod_56") ["x", "y"]
      (Lower.qualifyExprF F TypedLower.divmod56Fn.body)) :
    FieldLowerProof.ConstHelperSpec (p := FieldLower.goldilocksModulus) w where
  check_u56 n hn h :=
    PartialEvalProof.evalFn_check_u56_mk hbc hhints hU56 n h hn
  sub_borrow_56 a ha b hb h :=
    PartialEvalProof.evalFn_sub_borrow_56_mk hbc hhints hSub a b h ha hb
  mul_56 a ha b hb hab h :=
    PartialEvalProof.evalFn_mul_56_mk
      (fun k hk hh => PartialEvalProof.evalFn_split_32_24_mk hbc hhints hSplit k hh hk)
      (fun k hk hh => PartialEvalProof.evalFn_check_u24_mk hbc hhints hU24 k hh hk)
      (fun k hk hh => PartialEvalProof.evalFn_check_u56_mk hbc hhints hU56 k hh hk)
      hMul a b h ha hb hab
  divmod_56 a ha b hb hbPos h :=
    PartialEvalProof.evalFn_divmod_56_mk hhints
      (fun x y hx hy hxy hh =>
        PartialEvalProof.evalFn_mul_56_mk
          (fun k hk h0 => PartialEvalProof.evalFn_split_32_24_mk hbc hhints hSplit k h0 hk)
          (fun k hk h0 => PartialEvalProof.evalFn_check_u24_mk hbc hhints hU24 k h0 hk)
          (fun k hk h0 => PartialEvalProof.evalFn_check_u56_mk hbc hhints hU56 k h0 hk)
          hMul x y hh hx hy hxy)
      (fun k hk hh => PartialEvalProof.evalFn_check_u56_mk hbc hhints hU56 k hh hk)
      (fun x y hx hy hh => PartialEvalProof.evalFn_sub_borrow_56_mk hbc hhints hSub x y hh hx hy)
      hDiv a b h ha hbPos hb

/-- Construct a `FieldLowerStep` with `cfg.foldConstHelpers = true` from a base
`FieldLowerSpec` (with `foldConst = false`) and a `FieldLowerProof.ConstHelperSpec`. -/
theorem FieldLowerStep.lowerFoldConst {wAfter wBefore : World F}
    (wMid : World F) (cfg : FieldLower.Config) (fns : List Fn)
    (hpEq : cfg.ambientModulus = FieldLower.goldilocksModulus)
    (hfold : cfg.foldConstHelpers = true)
    (hauxPM : InlineFuseProof.SameAuxWorld wAfter wMid)
    (hauxMO : InlineFuseProof.SameAuxWorld wMid wBefore)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, Lower.isPlainExpr f.body = true)
    (hPrunedHas : InlineFuseProof.WorldHasFns wAfter (FieldLower.lowerFieldOps cfg fns))
    (hMidHas : InlineFuseProof.WorldHasFns wMid (FieldLower.lowerFieldOpsCore cfg fns))
    (hMidProv : InlineFuseProof.WorldProvidesFns wMid (FieldLower.lowerFieldOpsCore cfg fns))
    (hOrigHas : InlineFuseProof.WorldHasFns wBefore fns)
    (hOrigProv : InlineFuseProof.WorldProvidesFns wBefore fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ FieldLower.lowerFieldOps cfg fns, qualified f.name ≠ nm) →
      wAfter.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ FieldLower.lowerFieldOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wBefore.prepare nm args = .ok res)
    (hbase : FieldLowerProof.FieldLowerSpec wBefore (FieldLower.effectiveBindings cfg fns) false)
    (hconst : FieldLowerProof.ConstHelperSpec (p := FieldLower.goldilocksModulus) wBefore) :
    FieldLowerStep wAfter wBefore :=
  .lower wMid cfg fns hpEq hauxPM hauxMO hndNames hndParams hPlain
    hPrunedHas hMidHas hMidProv hOrigHas hOrigProv hExtPM hExtMO
    (hfold ▸ hbase.withConstHelpers hconst)

/-- Produce a `BigBoundSoundRelative ... 0 0` binding contract for a guarded Goldilocks
limb-addition function (`--goldilocks-limb-add`) from `SelectedAddContract.checkGuardedAdd`. -/
theorem guardedGlAdd_binding_sound {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {g : FunId} {s : Aiur.Generic.Source F}
    (r : BigNatGlAdd.RetainedAdd P cert sched g) {fuel : Nat}
    (hchk : SelectedAddContract.checkGuardedAdd s r fuel = true) :
    BigBoundSoundRelative P cert r.plan s.world g (qualified (funName g)) 0 0 :=
  SelectedAddContract.guardedAddRelative r hchk

theorem FieldLowerStep.backward {wAfter wBefore : World F}
    (step : FieldLowerStep wAfter wBefore)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wAfter nm args h r h') :
    EvalFn wBefore nm args h r h' := by
  cases step with
  | refl hEq => exact hEq ▸ ev
  | lower wMid cfg fns hpEq hauxPM hauxMO hndNames hndParams hPlain
      hPrunedHas hMidHas hMidProv hOrigHas hOrigProv hExtPM hExtMO hspec =>
    exact FieldLowerProof.lowerFieldOps_backward_goldilocks hpEq hauxPM hauxMO hndNames hndParams
      hPlain hPrunedHas hMidHas hMidProv hOrigHas hOrigProv hExtPM hExtMO hspec ev

/-- Backward witness for `InlineFuse.optimizeFns` + `pruneUnreachable` on call `(qnm, args, h)`
(either identity when `inlineFuse = false`, or `InlineFuseProof.inlineFuse_backward_checked`). -/
inductive InlineFuseStep (wAfter wBefore : World F) (qnm : String)
    (args : List (SourceValue F)) (h : Heap F) : Prop where
  | refl (hEq : wAfter = wBefore)
  | fuse (enums : List Aiur.Generic.EnumDecl) (fns : List Fn) (roots : List String)
      (ptys : List Lower.Ty) (rty : Lower.Ty)
      (hchk : InlineFuseProof.checkInlineFuseSideCond enums fns = true)
      (haux : InlineFuseProof.SameAuxWorld wAfter wBefore)
      (hPrunedHas : InlineFuseProof.WorldHasFns wAfter
        (InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns)))
      (hOnlyPruned : ∀ f ∈ InlineFuse.optimizeFns fns,
        f ∉ InlineFuse.pruneUnreachable roots (InlineFuse.optimizeFns fns) →
        ∀ a res, wAfter.prepare (qualified f.name) a ≠ .ok res)
      (hOrigHas : InlineFuseProof.WorldHasFns wBefore fns)
      (hOrigProv : InlineFuseProof.WorldProvidesFns wBefore fns)
      (hNonProg : ∀ m a, InlineFuseProof.isProgQName m = false →
        wAfter.prepare m a = wBefore.prepare m a)
      (hLib : InlineFuseProof.LibSelfContained wBefore)
      (hHelp : InlineFuseProof.HelpersSelfContained wBefore fns)
      (hSpec : InlineFuseProof.U32WorldSpec wBefore)
      (hSig : InlineFuseProof.fnSigsOf fns qnm = some (ptys, rty))
      (hArgs : List.Forall₂ (InlineFuseProof.ValOk enums h h.length) ptys args)

theorem InlineFuseStep.backward {wAfter wBefore : World F} {qnm : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (step : InlineFuseStep wAfter wBefore qnm args h)
    (ev : EvalFn wAfter qnm args h r h') :
    EvalFn wBefore qnm args h r h' := by
  cases step with
  | refl hEq => exact hEq ▸ ev
  | fuse enums fns roots ptys rty hchk haux hPrunedHas hOnlyPruned hOrigHas hOrigProv
      hNonProg hLib hHelp hSpec hSig hArgs =>
    exact (InlineFuseProof.inlineFuse_backward_checked hchk haux hPrunedHas hOnlyPruned
      hOrigHas hOrigProv hNonProg hLib hHelp hSpec hSig hArgs ev).1

/-- Backward witness for optional `PartialEval.partialEvalProg` on `(entry, args, h, r)`
(identity when `partialEval = false`, as in the recursive verifier and aggregator builds, or
`PartialEvalProof.partialEval_entry_backward` for pointer-free entries starting from `[]`). -/
inductive PartialEvalStep (wAfter wBefore : World F) (entry : String)
    (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F) : Prop where
  | refl (hEq : wAfter = wBefore)
  | eval (cfg : PartialEval.PEConfig) (roots : List String) (fns : List Fn)
      (hEmpty : h = [])
      (hNodup : (fns.map (·.name)).Nodup)
      (haux : PartialEvalProof.SameAuxWorld wAfter wBefore)
      (hfnClean : ∀ f ∈ fns, PartialEvalProof.isCleanExpr f.body = true)
      (hfnScoped : ∀ f ∈ fns, PartialEvalProof.scopedExpr (f.params.map Prod.fst) f.body = true)
      (hNoColon : ∀ f ∈ fns, Lower.hasDoubleColon f.name.toList = false)
      (hPrunedHas : PartialEvalProof.WorldHasFns wAfter (PartialEval.partialEvalFnsPruned cfg roots fns))
      (hOnlyKept : ∀ f ∈ PartialEval.partialEvalFns cfg fns,
        f ∉ PartialEval.partialEvalFnsPruned cfg roots fns →
        ∀ a res, wAfter.prepare (qualified f.name) a ≠ .ok res)
      (hOrigProv : PartialEvalProof.WorldProvidesFns wBefore fns)
      (hNonProg : PartialEvalProof.PrepareSameOnNonProg wAfter wBefore)
      (hClosed : PartialEvalProof.PrepareClosedOnProg wAfter wBefore
        (PartialEval.partialEvalFnsPruned cfg roots fns))
      (harith : PartialEvalProof.Arith56WorldSpec fns wBefore)
      (hargsPf : ∀ a ∈ args, a.pointerFree = true)
      (hrPf : r.pointerFree = true)

theorem PartialEvalStep.backward {wAfter wBefore : World F} {entry : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (step : PartialEvalStep wAfter wBefore entry args h r)
    (ev : EvalFn wAfter (qualified entry) args h r h') :
    ∃ hPrev', EvalFn wBefore (qualified entry) args h r hPrev' := by
  cases step with
  | refl hEq => exact ⟨h', hEq ▸ ev⟩
  | eval cfg roots fns hEmpty hNodup haux hfnClean hfnScoped hNoColon hPrunedHas hOnlyKept
      hOrigProv hNonProg hClosed harith hargsPf hrPf =>
    subst hEmpty
    exact PartialEvalProof.partialEval_entry_backward fieldCompatible64_goldilocks cfg roots fns
      hNodup haux hfnClean hfnScoped hNoColon hPrunedHas hOnlyKept hOrigProv hNonProg hClosed
      harith hargsPf hrPf ev

/-- Full post-BigNat pass chain matching `Driver.applyTypedOptsChecked` + `Driver.applyPostPrimOpts`
in exact execution order:
`wBig →(5-linkers) wLink →(FieldLower pre) wFLPre →(InlineFuse) wIF →(PartialEval) wPE →(FieldLower post) wFinal`. -/
structure PostBigNatChain (wFinal wBig : World F) (root : FunId)
    (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F) where
  wLink : World F
  wFLPre : World F
  wIF : World F
  wPE : World F
  linkStep : LinkPassesStep wLink wBig (qualified (funName root))
  flPreStep : FieldLowerStep wFLPre wLink
  ifStep : InlineFuseStep wIF wFLPre (qualified (funName root)) args h
  peStep : PartialEvalStep wPE wIF (funName root) args h r
  flPostStep : FieldLowerStep wFinal wPE

def PostBigNatChain.refl (w : World F) (root : FunId)
    (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F) :
    PostBigNatChain w w root args h r :=
  ⟨w, w, w, w, LinkPassesStep.refl w _, .refl rfl, .refl rfl, .refl rfl, .refl rfl⟩

/-- Lift an `EvalFn` on `Prog::f<root>` backward across all post-BigNat passes in `Driver.lean`
from `wFinal` back to `wBig`. -/
theorem PostBigNatChain.backward {wFinal wBig : World F} {root : FunId}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (chain : PostBigNatChain wFinal wBig root args h r)
    (ev : EvalFn wFinal (qualified (funName root)) args h r h') :
    ∃ hBig', EvalFn wBig (qualified (funName root)) args h r hBig' := by
  have evPE := chain.flPostStep.backward ev
  obtain ⟨hIF', evIF⟩ := chain.peStep.backward evPE
  have evFLPre := chain.ifStep.backward evIF
  have evLink := chain.flPreStep.backward evFLPre
  exact ⟨hIF', chain.linkStep.backward evLink⟩

/-! ## Section 4: Whole-Entry Certified Theorems over `Driver.TypedLinked` -/

private theorem publicWords_length {pub : SourceValue F} {ns : List Nat}
    (h : PublicWords pub ns) : ns.length = 8 := by
  have := h.length_eq
  simpa using this.symm

private theorem bytes_aligned {front : Recheck.FrontFir} {P : Fir.Program} {b : BytesLayout}
    {keys : SourceCtors}
    (n : ctorMatchesStructured front P keys.nil b.list.idxNil 0 = true)
    (c : ctorMatchesStructured front P keys.cons b.list.idxCons 2 = true) (bs : List UInt8) :
    Recheck.StructuredVal front (srcBytes keys bs) (StructuredEntry.encodeBytes P b.list bs) := by
  induction bs with
  | nil => exact structuredVal_con_of_matches n [] [] (.nil front) rfl
  | cons v bs ih =>
    exact structuredVal_con_of_matches c [] [] (.cons_nat v.toNat (.cons ih (.nil front))) rfl

private theorem digest_aligned {front : Recheck.FrontFir} {P : Fir.Program} {s : CtorSlot}
    {keys : SourceCtors}
    (c : ctorMatchesStructured front P keys.digest s.index 8 = true) {ns : List Nat}
    (len : ns.length = 8) :
    Recheck.StructuredVal front (srcDigest keys ns) (RecursiveFirInput.encodeDigest P s ns) :=
  structuredVal_con_of_matches c [] [] (.ofNats front ns) (by simpa using len)

private theorem recStructuredArgs_of_sourceLayoutOk {front : Recheck.FrontFir} {P : Fir.Program}
    {s : CtorSlot} {b : BytesLayout} {keys : SourceCtors}
    (ok : sourceLayoutOk front P s b keys = true) {sys claim : List Nat}
    (hs : sys.length = 8) (hc : claim.length = 8) (k cl p : List UInt8) :
    Recheck.StructuredArgs front
      [srcDigest keys sys, srcDigest keys claim, srcBytes keys k, srcBytes keys cl, srcBytes keys p]
      (RecursiveFirInput.encodeArgs P s b sys claim k cl p) := by
  simp only [sourceLayoutOk, Bool.and_eq_true] at ok
  obtain ⟨⟨dm, nm⟩, cm⟩ := ok
  exact .cons (digest_aligned dm hs)
    (.cons (digest_aligned dm hc)
      (.cons (bytes_aligned nm cm k)
        (.cons (bytes_aligned nm cm cl)
          (.cons (bytes_aligned nm cm p) (.nil front)))))

private theorem aggrStructuredArgs_of_sourceLayoutOk {front : Recheck.FrontFir} {P : Fir.Program}
    {s : CtorSlot} {b : BytesLayout} {keys : SourceCtors}
    (ok : sourceLayoutOk front P s b keys = true) {allowed claim : List Nat}
    (ha : allowed.length = 8) (hc : claim.length = 8) (blob : List UInt8) :
    Recheck.StructuredArgs front
      [srcDigest keys allowed, srcDigest keys claim, srcBytes keys blob]
      (AggrStreamABI.encodeEnvelopeArgs P s b allowed claim blob) := by
  simp only [sourceLayoutOk, Bool.and_eq_true] at ok
  obtain ⟨⟨dm, nm⟩, cm⟩ := ok
  exact .cons (digest_aligned dm ha)
    (.cons (digest_aligned dm hc) (.cons (bytes_aligned nm cm blob) (.nil front)))

private theorem big_bound_run_one {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {bindings : List (FunId × String)} {world : World F}
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false) (hbc : bigCoreProgram P cert plan = true)
    {bindSlope bindSlack : Nat}
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    (retOk : (retBigRep cert plan (bigFast P cert) f).isFieldNat = true)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F}
    (reps : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (valid : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h (.field 1) h') :
    ∃ k, Fir.run P k f vs = .ok (.lit (.nat 1)) := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  have hbudOn := bigPtrEqClockBudgetOn_none P cert sched plan (none : Option (Heap F))
  have hHook : BigBoundHook P cert plan world (bindings.map Prod.fst) none := by
    intro g hg gd hfunG _ d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' evFn'
    obtain ⟨⟨g', chip⟩, hmem, hgf⟩ := List.mem_map.mp hg
    dsimp only at hgf
    subst hgf
    obtain ⟨_, hchip, hbody, hred⟩ := hBound g' chip hmem
    obtain ⟨v, hspec, hbtvr⟩ := hchip gd hfunG d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' (hred d' ws' h1 r1 h2 evFn')
    obtain ⟨k, _, hrun⟩ := hbody d' vs' v hspec
    exact ⟨k, v, trivial, by rwa [IxCC.Fir.run_eq] at hrun, hbtvr⟩
  obtain ⟨k, v, _, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound fieldCompatible64_goldilocks lw ps hbc hbudOn hHook
      (fun d' _ => eval_tCodeBigE_sound_N fieldCompatible64_goldilocks lw ps hbc hbudOn hHook d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h (.field 1) h' reps valid evN (HeapBelow.none h')
  cases hret : retBigRep cert plan (bigFast P cert) f with
  | bigNat => simp [hret, BigNatLower.BigRep.isFieldNat] at retOk
  | base r =>
    rw [hret] at hbtvr retOk
    exact ⟨k, by rw [IxCC.Fir.run_eq]; exact btvr_fieldNat_eq_one fieldCompatible64_goldilocks retOk hbtvr ▸ hcall⟩

/-- Guarded single-call backward simulation from `EvalFn` in `world` to `Fir.run P` returning `1`,
supporting bound precompiles whose soundness relies on a whole-program `CallGuard P`. -/
theorem big_bound_run_one_guarded {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId} {world : World F}
    (lw : BigLoweredWorld P cert sched lp plan world boundFids)
    (hne : plan.isEmpty = false) (hbc : bigCoreProgram P cert plan = true)
    (guard : BigNatWholeProof.CallGuard P)
    (hHook : ∀ maxDepth,
      BigNatWholeProof.GuardedBoundHookCap P cert plan world boundFids none maxDepth guard)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    (retOk : (retBigRep cert plan (bigFast P cert) f).isFieldNat = true)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F}
    (reps : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (valid : ValsOk cert dummyEnc (cert.fn f).params vs)
    (hAllow : guard.allowed f vs)
    (ev : EvalFn world (qualified (funName f)) ws h (.field 1) h') :
    ∃ k, Fir.run P k f vs = .ok (.lit (.nat 1)) := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  have hbudOn := bigPtrEqClockBudgetOn_none P cert sched plan (none : Option (Heap F))
  obtain ⟨k, v, _, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound_guarded fieldCompatible64_goldilocks lw ps hbc hbudOn guard
      (hHook (d + 1)) (Nat.le_refl (d + 1))
      (fun d' hd' => eval_tCodeBigE_sound_N_guarded fieldCompatible64_goldilocks lw ps hbc hbudOn
        guard (hHook (d + 1)) d' (Nat.le_of_lt hd'))
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h (.field 1) h' reps valid evN
      (HeapBelow.none h') hAllow
  cases hret : retBigRep cert plan (bigFast P cert) f with
  | bigNat => simp [hret, BigNatLower.BigRep.isFieldNat] at retOk
  | base r =>
    rw [hret] at hbtvr retOk
    exact ⟨k, by rw [IxCC.Fir.run_eq]; exact btvr_fieldNat_eq_one fieldCompatible64_goldilocks retOk hbtvr ▸ hcall⟩

private theorem big_bound_run_one_relative {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {plan : BigNatPlan} {bindings : List (FunId × String)} {world : World F}
    (lw : BigLoweredWorld P cert sched lp plan world (bindings.map Prod.fst))
    (hne : plan.isEmpty = false) (hbc : bigCoreProgram P cert plan = true)
    {d bindSlope bindSlack ptrSlope ptrSlack valCap : Nat} {H : Heap F}
    (hbud : BigPtrEqClockBudgetRelative P cert sched plan ptrSlope ptrSlack)
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P cert).isPtrData dId = true →
      BTVR P cert plan (bigFast P cert) H (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P cert plan world g chip bindSlope bindSlack)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    (retOk : (retBigRep cert plan (bigFast P cert) f).isFieldNat = true)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F}
    (hBelow : Heap.Extends h' H)
    (reps : BTVRs P cert plan (bigFast P cert) h (paramBigReps cert plan (bigFast P cert) f fd) vs ws)
    (valid : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h (.field 1) h') :
    ∃ k, k ≤ (bindSlope + 1) * (d + 1) + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P k f vs = .ok (.lit (.nat 1)) := by
  obtain ⟨ps⟩ := bigProgramState_of_lowered lw.lowered hne
  set slack : Nat := Nat.max bindSlack (ptrSlope * valCap + ptrSlack)
  have hbudOn : BigPtrEqClockBudgetOn P cert sched plan (some H) (some (bindSlope, slack)) :=
    bigPtrEqClockBudgetOn_of_relative hne hbud hcap (Nat.le_max_right _ _)
  have hHook : BigBoundHook P cert plan world (bindings.map Prod.fst) (some (bindSlope, slack)) := by
    intro g hg gd hfunG _ d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' evFn'
    obtain ⟨⟨g', chip⟩, hmem, hgf⟩ := List.mem_map.mp hg
    dsimp only at hgf
    subst hgf
    obtain ⟨_, hchip, hbody, hred⟩ := hBound g' chip hmem
    obtain ⟨v, hspec, hbtvr⟩ := hchip gd hfunG d' vs' ws' h1 r1 h2 hbtvrs' hvsOk' (hred d' ws' h1 r1 h2 evFn')
    obtain ⟨k, hk, hrun⟩ := hbody d' vs' v hspec
    exact ⟨k, v, RelClockBound.mono_params (Nat.le_refl bindSlope) (Nat.le_max_left _ _) hk,
      by rwa [IxCC.Fir.run_eq] at hrun, hbtvr⟩
  obtain ⟨k, v, hk, hcall, hbtvr⟩ :=
    bFunSoundN_of_bCodeSound fieldCompatible64_goldilocks lw ps hbc hbudOn hHook
      (fun d' _ => eval_tCodeBigE_sound_N fieldCompatible64_goldilocks lw ps hbc hbudOn hHook d')
      d (Nat.lt_succ_self d) f fd hfun hsz vs ws h (.field 1) h' reps valid evN hBelow
  cases hret : retBigRep cert plan (bigFast P cert) f with
  | bigNat => simp [hret, BigNatLower.BigRep.isFieldNat] at retOk
  | base r =>
    rw [hret] at hbtvr retOk
    exact ⟨k, hk, by rw [IxCC.Fir.run_eq]; exact btvr_fieldNat_eq_one fieldCompatible64_goldilocks retOk hbtvr ▸ hcall⟩

/-- Optional dead join-point erasure step (`DeadJpErase.eraseProgram`) between
`SplitFastpath` (`PBase`) and `ConstFold` (`P4`). -/
inductive DeadJpStep (PIn POut : Program) : Prop where
  | refl (h : POut = PIn)
  | erase (h : POut = (DeadJpErase.eraseProgram PIn).1)

theorem DeadJpStep.run_backward {PIn POut : Program} (step : DeadJpStep PIn POut)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (h : Fir.run POut k f vs = .ok v) :
    Fir.run PIn k f vs = .ok v := by
  cases step with
  | refl heq => rwa [heq] at h
  | erase heq =>
    rw [heq] at h
    rwa [DeadJpErase.run_eraseProgram] at h

/-- **Certified Whole-Entry Compilation Bundle for the Recursive Verifier** over `Driver.TypedLinked`:
Connects `Recheck.runFir` → `FirPassCompose.FirChain` → `DeadJpStep` →
`ConstFoldProof.ConstFoldStep` → `BigNatLower` (nonempty plan, with optional chip bindings
including guarded Goldilocks limb addition/multiplication) → `PostBigNatChain` (`5-linkers`,
`FieldLower`, `InlineFuse`, optional `PartialEval`) → `RecursiveFirInput.publicEntryOk` under the
certified-build gate. -/
structure CertifiedRecursiveLinked (front : Driver.Front) (i : Nat) where
  levels : Recheck.FrontFir
  rechecked : Recheck.runFir front.cfg front.input.program front.cert = .ok levels
  address : Ixon.Address
  sourceId : Src.CId
  sourceRoot : levels.src.roots[i]? = some (address, sourceId)
  root : FunId
  exported : levels.fir.exports[i]? = some root
  P1 : Program
  P2 : Program
  P3 : Program
  PBase : Program
  PDeadJp : Program
  P4 : Program
  fplan : FuelErase.FuelPlan
  minFuel : Nat
  firMinFuel : Nat
  isDead : Key.CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirPassCompose.FirChain levels.fir P1 P2 P3 PBase fplan firMinFuel isDead origOf
  deadJpStep : DeadJpStep PBase PDeadJp
  retained : fplan.get? root = none
  exportedP4 : P4.exports[i]? = some root
  shape : ShapeCert
  sched : CircuitSchedule
  lpBig : LoweredProgram
  linked : Driver.TypedLinked
  firWorkEq : linked.firWork = P4
  opts : CertifiedBuildOptions
  constFoldStep : ConstFoldProof.ConstFoldStep PDeadJp P4 shape opts.constFold
  hFuelSlack : minFuel + ConstFoldProof.constFoldFuelSlack opts.constFold ≤ firMinFuel
  gate : checkCertifiedLinked linked opts (StructuredEntry.functionsOnly P4) shape = true
  spec : CompressionIntrinsics.AliasSpec
  entryOk : RecursiveFirInput.publicEntryOk P4 shape linked.bigNatPlan i
    linked.lowered.program linked.prepared.environment.source spec = true
  layout : RecursiveEntry.Layout
  layoutEq : RecursiveEntry.layout linked.lowered.program root = .ok layout
  digest : CtorSlot
  bytes : BytesLayout
  resolved : RecursiveFirInput.resolveLayouts (StructuredEntry.functionsOnly P4) shape root layout =
    some (digest, bytes)
  ctors : SourceCtors
  sourceLayout : sourceLayoutOk levels (StructuredEntry.functionsOnly P4) digest bytes ctors = true
  wBig : World F
  bindings : List (FunId × String)
  bindSlope : Nat
  bindSlack : Nat
  bigWorld : BigLoweredWorld (StructuredEntry.functionsOnly P4) shape sched lpBig linked.bigNatPlan
    wBig (bindings.map Prod.fst)
  boundSound : ∀ g chip, (g, chip) ∈ bindings →
    BigBoundSoundRelative (StructuredEntry.functionsOnly P4) shape linked.bigNatPlan wBig g chip
      bindSlope bindSlack
  postPasses : ∀ (args : List (SourceValue F)) (mid : Heap F),
    PostBigNatChain linked.prepared.environment.source.world wBig root args mid (.field 1)

private theorem CertifiedRecursiveLinked.fir_sound_vals {front : Driver.Front} {i : Nat}
    (c : CertifiedRecursiveLinked front i)
    {sys claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      "MultiStark::verify_multi_stark_proof" [sys, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (k cl p : List UInt8) (steps : Nat),
      k.length < 2 ^ 32 ∧ cl.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧
      PublicWords sys ns ∧ PublicWords claim nc ∧
      ValsOk c.shape dummyEnc (c.shape.fn c.root).params
        (RecursiveFirInput.encodeArgs (StructuredEntry.functionsOnly c.P4)
          c.digest c.bytes ns nc k cl p) ∧
      Fir.run (StructuredEntry.functionsOnly c.P4) steps c.root
        (RecursiveFirInput.encodeArgs (StructuredEntry.functionsOnly c.P4)
          c.digest c.bytes ns nc k cl p) = .ok (.lit (.nat 1)) := by
  obtain ⟨_, _, hne, hcore, hkern, hbl, hio, _⟩ := checkCertifiedLinked_spec c.gate
  obtain ⟨root', fd, lay, slot, b, ns, nc, k, cl, p, args, mid,
    hexp, hfun, hsize, hret, hlay, hres, _, hk32, hc32, hp32, pubS, pubC, reps, vals, call⟩ :=
    RecursiveFirInput.publicEntryOk_goldilocks c.entryOk hkern hbl hio ev
  rw [c.exportedP4] at hexp
  cases hexp
  rw [c.layoutEq] at hlay
  cases hlay
  rw [c.resolved] at hres
  cases hres
  obtain ⟨hBig', callBig⟩ := (c.postPasses args mid).backward call
  obtain ⟨steps, hrun⟩ := big_bound_run_one c.bigWorld hne hcore c.boundSound
    hfun hsize hret reps vals callBig
  exact ⟨ns, nc, k, cl, p, steps, hk32, hc32, hp32, pubS, pubC, vals, hrun⟩

/-- **Whole-entry FIR soundness for a certified `Driver.TypedLinked` recursive verifier**:
any accepted call of `MultiStark::verify_multi_stark_proof` yields decoded public digests
and private byte streams on which the lowered FIR `P4` returns `1`. -/
theorem CertifiedRecursiveLinked.fir_sound {front : Driver.Front} {i : Nat}
    (c : CertifiedRecursiveLinked front i)
    {sys claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      "MultiStark::verify_multi_stark_proof" [sys, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (k cl p : List UInt8) (steps : Nat),
      PublicWords sys ns ∧ PublicWords claim nc ∧
      Fir.run (StructuredEntry.functionsOnly c.P4) steps c.root
        (RecursiveFirInput.encodeArgs (StructuredEntry.functionsOnly c.P4)
          c.digest c.bytes ns nc k cl p) = .ok (.lit (.nat 1)) := by
  obtain ⟨ns, nc, k, cl, p, steps, _, _, _, pubS, pubC, _, hrun⟩ := c.fir_sound_vals ev
  exact ⟨ns, nc, k, cl, p, steps, pubS, pubC, hrun⟩

/-- **Whole-entry Source soundness (zero-fuel-erase production path) for a certified
`Driver.TypedLinked` recursive verifier**:
when `FuelErase` erased zero functions (`P1 = levels.fir`, as in the filtered production build),
an accepted call lifts all the way through `PostBigNatChain`, `BigNat`, `ConstFoldStep`,
`FirChain`, and `Recheck.runFir` to `Src.run` returning observation `1` (or `.stuck`). -/
theorem CertifiedRecursiveLinked.source_sound_of_noFuelErase {front : Driver.Front} {i : Nat}
    (c : CertifiedRecursiveLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    {sys claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      "MultiStark::verify_multi_stark_proof" [sys, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (k cl p : List UInt8),
      k.length < 2 ^ 32 ∧ cl.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧
      PublicWords sys ns ∧ PublicWords claim nc ∧
      let args := [srcDigest c.ctors ns, srcDigest c.ctors nc,
        srcBytes c.ctors k, srcBytes c.ctors cl, srcBytes c.ctors p]
      ((∃ k' v, Src.run c.levels.src k' c.sourceId args = .ok v ∧ c.levels.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run c.levels.src k' c.sourceId args = .stuck) := by
  obtain ⟨ns, nc, k, cl, p, steps, hk32, hc32, hp32, pubS, pubC, vals, hrun⟩ := c.fir_sound_vals ev
  refine ⟨ns, nc, k, cl, p, hk32, hc32, hp32, pubS, pubC, ?_⟩
  have hrunJp := c.constFoldStep.run_backward vals hrun
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrunJp
  have hrunBase := c.deadJpStep.run_backward hrunJp
  have hchainAny : FirPassCompose.FirChain c.levels.fir c.P1 c.P2 c.P3 c.PBase
      c.fplan (steps + ConstFoldProof.constFoldFuelSlack c.opts.constFold) c.isDead c.origOf :=
    ⟨Or.inl hNoFuel, c.firChain.dead, c.firChain.poly, c.firChain.split⟩
  have r0 := FirPassCompose.evalCall_firChain_lit hchainAny (Nat.le_refl _) c.retained
    (List.mem_of_getElem? c.exported) hrunBase
  exact Recheck.front_fir_structured_backward c.rechecked c.sourceRoot c.exported
    (recStructuredArgs_of_sourceLayoutOk c.sourceLayout
      (publicWords_length pubS) (publicWords_length pubC) k cl p) covered r0

/-- **Whole-entry Source soundness (general fuel-erased path with `BigPtrEqClockBudgetRelative`)**
for a certified `Driver.TypedLinked` recursive verifier, discharging `k ≤ minFuel` via
depth-bounded BigNat simulation and lifting across `ConstFoldStep`. -/
theorem CertifiedRecursiveLinked.source_sound_bounded {front : Driver.Front} {i : Nat}
    (c : CertifiedRecursiveLinked front i)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (StructuredEntry.functionsOnly c.P4) c.shape c.sched
      c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (args : List (SourceValue F)) (mid hBig' : Heap F),
      EvalFn c.wBig (qualified (funName c.root)) args mid (.field 1) hBig' →
      ∃ (d : Nat) (H : Heap F),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
          (bigFast (StructuredEntry.functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (StructuredEntry.functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (StructuredEntry.functionsOnly c.P4) c.shape) H (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * (d + 1) + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig d (qualified (funName c.root)) args mid (.field 1) hBig')
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    {sys claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      "MultiStark::verify_multi_stark_proof" [sys, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (k cl p : List UInt8),
      k.length < 2 ^ 32 ∧ cl.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧
      PublicWords sys ns ∧ PublicWords claim nc ∧
      let args := [srcDigest c.ctors ns, srcDigest c.ctors nc,
        srcBytes c.ctors k, srcBytes c.ctors cl, srcBytes c.ctors p]
      ((∃ k' v, Src.run c.levels.src k' c.sourceId args = .ok v ∧ c.levels.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run c.levels.src k' c.sourceId args = .stuck) := by
  obtain ⟨_, _, hne, hcore, hkern, hbl, hio, _⟩ := checkCertifiedLinked_spec c.gate
  obtain ⟨root', fd, lay, slot, b, ns, nc, k, cl, p, args, mid,
    hexp, hfun, hsize, hret, hlay, hres, _, hk32, hc32, hp32, pubS, pubC, reps, vals, call⟩ :=
    RecursiveFirInput.publicEntryOk_goldilocks c.entryOk hkern hbl hio ev
  rw [c.exportedP4] at hexp
  cases hexp
  rw [c.layoutEq] at hlay
  cases hlay
  rw [c.resolved] at hres
  cases hres
  obtain ⟨hBig', callBig⟩ := (c.postPasses args mid).backward call
  obtain ⟨d, H, hBelow, hcap, hfuel, evN⟩ := hDepth args mid hBig' callBig
  obtain ⟨steps, hsteps, hrun⟩ := big_bound_run_one_relative c.bigWorld hne hcore hbud hcap
    c.boundSound hfun hsize hret hBelow reps vals evN
  refine ⟨ns, nc, k, cl, p, hk32, hc32, hp32, pubS, pubC, ?_⟩
  have hrunJp := c.constFoldStep.run_backward vals hrun
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrunJp
  have hrunBase := c.deadJpStep.run_backward hrunJp
  have hleBase : steps + ConstFoldProof.constFoldFuelSlack c.opts.constFold ≤ c.firMinFuel :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hsteps hfuel) _) c.hFuelSlack
  have r0 := FirPassCompose.evalCall_firChain_lit c.firChain hleBase c.retained
    (List.mem_of_getElem? c.exported) hrunBase
  exact Recheck.front_fir_structured_backward c.rechecked c.sourceRoot c.exported
    (recStructuredArgs_of_sourceLayoutOk c.sourceLayout
      (publicWords_length pubS) (publicWords_length pubC) k cl p) covered r0

/-- **Certified Whole-Entry Compilation Bundle for the Aggregation Envelope** over `Driver.TypedLinked`:
Connects `Recheck.runFir` → `FirPassCompose.FirChain` → `DeadJpStep` →
`ConstFoldProof.ConstFoldStep` → `BigNatLower` (nonempty plan, with optional chip bindings
including guarded Goldilocks limb addition/multiplication) → `PostBigNatChain` →
`AggrStreamABI.CheckedEnvelopeIngress` + `envelopeFirInputsOk` under the certified-build gate. -/
structure CertifiedAggregationLinked (front : Driver.Front) (i : Nat) where
  levels : Recheck.FrontFir
  rechecked : Recheck.runFir front.cfg front.input.program front.cert = .ok levels
  address : Ixon.Address
  sourceId : Src.CId
  sourceRoot : levels.src.roots[i]? = some (address, sourceId)
  root : FunId
  exported : levels.fir.exports[i]? = some root
  P1 : Program
  P2 : Program
  P3 : Program
  PBase : Program
  PDeadJp : Program
  P4 : Program
  fplan : FuelErase.FuelPlan
  minFuel : Nat
  firMinFuel : Nat
  isDead : Key.CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirPassCompose.FirChain levels.fir P1 P2 P3 PBase fplan firMinFuel isDead origOf
  deadJpStep : DeadJpStep PBase PDeadJp
  retained : fplan.get? root = none
  exportedP4 : P4.exports[i]? = some root
  sizedP4 : root < (StructuredEntry.functionsOnly P4).size
  shape : ShapeCert
  sched : CircuitSchedule
  lpBig : LoweredProgram
  linked : Driver.TypedLinked
  firWorkEq : linked.firWork = P4
  opts : CertifiedBuildOptions
  constFoldStep : ConstFoldProof.ConstFoldStep PDeadJp P4 shape opts.constFold
  hFuelSlack : minFuel + ConstFoldProof.constFoldFuelSlack opts.constFold ≤ firMinFuel
  gate : checkCertifiedLinked linked opts (StructuredEntry.functionsOnly P4) shape = true
  returnNat : (retBigRep shape linked.bigNatPlan
    (bigFast (StructuredEntry.functionsOnly P4) shape) root).isFieldNat = true
  spec : CompressionIntrinsics.AliasSpec
  aliasWrapped : spec.hasWrapper = true
  aliasChecked : CompressionIntrinsics.checkAliasEntry linked.prepared.environment.source spec = true
  aliasPublic : spec.entry = AggrStreamABI.Entry.envelope.publicName
  aliasTarget : spec.targetEntry = qualified (entryName i)
  aliasPass : spec.assertOk = false
  aggrLayout : AggrStreamABI.Layout
  ingress : AggrStreamABI.CheckedEnvelopeIngress linked.lowered.program
    linked.prepared.environment.source aggrLayout root i
  digest : CtorSlot
  bytes : BytesLayout
  firInputs : AggrStreamABI.envelopeFirInputsOk (StructuredEntry.functionsOnly P4) shape
    linked.bigNatPlan i root aggrLayout digest bytes P4.exports = true
  ctors : SourceCtors
  sourceLayout : sourceLayoutOk levels (StructuredEntry.functionsOnly P4) digest bytes ctors = true
  wBig : World F
  bindings : List (FunId × String)
  bindSlope : Nat
  bindSlack : Nat
  bigWorld : BigLoweredWorld (StructuredEntry.functionsOnly P4) shape sched lpBig linked.bigNatPlan
    wBig (bindings.map Prod.fst)
  boundSound : ∀ g chip, (g, chip) ∈ bindings →
    BigBoundSoundRelative (StructuredEntry.functionsOnly P4) shape linked.bigNatPlan wBig g chip
      bindSlope bindSlack
  postPasses : ∀ (args : List (SourceValue F)) (mid : Heap F),
    PostBigNatChain linked.prepared.environment.source.world wBig root args mid (.field 1)

private theorem CertifiedAggregationLinked.fir_sound_vals {front : Driver.Front} {i : Nat}
    (c : CertifiedAggregationLinked front i)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      AggrStreamABI.Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue F)
      (readHeap : Heap F) (steps : Nat),
      EvalFn c.linked.prepared.environment.source.world
        (qualified AggrStreamABI.readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      ValsOk c.shape dummyEnc (c.shape.fn c.root).params
        (AggrStreamABI.encodeEnvelopeArgs (StructuredEntry.functionsOnly c.P4)
          c.digest c.bytes ns nc bs) ∧
      Fir.run (StructuredEntry.functionsOnly c.P4) steps c.root
        (AggrStreamABI.encodeEnvelopeArgs (StructuredEntry.functionsOnly c.P4)
          c.digest c.bytes ns nc bs) = .ok (.lit (.nat 1)) := by
  obtain ⟨_, _, hne, hcore, hkern, hbl, hio, _⟩ := checkCertifiedLinked_spec c.gate
  have selected := AggrStreamABI.envelope_alias_calls_selected c.ingress
    fieldCompatible64_goldilocks.toFieldCompatible
    (KernelPrimSpec.KernelPrimContracts.ofCheckGoldilocks hkern)
    (WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check hbl) hio)
    c.aliasWrapped c.aliasChecked c.aliasPublic c.aliasTarget c.aliasPass ev
  obtain ⟨fd, ns, nc, bs, raw, args, readHeap, mid, hfun, _, read, ext1, stream, _,
    pubA, pubC, reps, vals, call⟩ := selected.firInputs c.firInputs
  obtain ⟨hBig', callBig⟩ := (c.postPasses args mid).backward call
  obtain ⟨steps, hrun⟩ := big_bound_run_one c.bigWorld hne hcore c.boundSound
    hfun c.sizedP4 c.returnNat reps vals callBig
  exact ⟨ns, nc, bs, raw, readHeap, steps, read, ext1, stream, pubA, pubC, vals, hrun⟩

/-- **Whole-entry FIR soundness for a certified `Driver.TypedLinked` aggregation envelope**:
any accepted call of `MultiStark::ix_aggr` yields the witness stream, decoded public digests,
and a terminating FIR run of `P4` returning `1`. -/
theorem CertifiedAggregationLinked.fir_sound {front : Driver.Front} {i : Nat}
    (c : CertifiedAggregationLinked front i)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      AggrStreamABI.Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue F)
      (readHeap : Heap F) (steps : Nat),
      EvalFn c.linked.prepared.environment.source.world
        (qualified AggrStreamABI.readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      Fir.run (StructuredEntry.functionsOnly c.P4) steps c.root
        (AggrStreamABI.encodeEnvelopeArgs (StructuredEntry.functionsOnly c.P4)
          c.digest c.bytes ns nc bs) = .ok (.lit (.nat 1)) := by
  obtain ⟨ns, nc, bs, raw, readHeap, steps, read, ext1, stream, pubA, pubC, _, hrun⟩ :=
    c.fir_sound_vals ev
  exact ⟨ns, nc, bs, raw, readHeap, steps, read, ext1, stream, pubA, pubC, hrun⟩

/-- **Whole-entry Source soundness (zero-fuel-erase production path) for a certified
`Driver.TypedLinked` aggregation envelope**. -/
theorem CertifiedAggregationLinked.source_sound_of_noFuelErase {front : Driver.Front} {i : Nat}
    (c : CertifiedAggregationLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    {allowed claim : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world
      AggrStreamABI.Entry.envelope.publicName [allowed, claim] h (.tuple []) h') :
    ∃ (ns nc : List Nat) (bs : List UInt8) (raw : SourceValue F) (readHeap : Heap F),
      EvalFn c.linked.prepared.environment.source.world
        (qualified AggrStreamABI.readSlot.name) [.field 0, .field 0] h raw readHeap ∧
      Heap.Extends h readHeap ∧ WitnessIO.ByteStreamRel readHeap bs raw ∧
      PublicWords allowed ns ∧ PublicWords claim nc ∧
      let args := [srcDigest c.ctors ns, srcDigest c.ctors nc, srcBytes c.ctors bs]
      ((∃ k' v, Src.run c.levels.src k' c.sourceId args = .ok v ∧ c.levels.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run c.levels.src k' c.sourceId args = .stuck) := by
  obtain ⟨ns, nc, bs, raw, readHeap, steps, read, ext1, stream, pubA, pubC, vals, hrun⟩ :=
    c.fir_sound_vals ev
  refine ⟨ns, nc, bs, raw, readHeap, read, ext1, stream, pubA, pubC, ?_⟩
  have hrunJp := c.constFoldStep.run_backward vals hrun
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrunJp
  have hrunBase := c.deadJpStep.run_backward hrunJp
  have hchainAny : FirPassCompose.FirChain c.levels.fir c.P1 c.P2 c.P3 c.PBase
      c.fplan (steps + ConstFoldProof.constFoldFuelSlack c.opts.constFold) c.isDead c.origOf :=
    ⟨Or.inl hNoFuel, c.firChain.dead, c.firChain.poly, c.firChain.split⟩
  have r0 := FirPassCompose.evalCall_firChain_lit hchainAny (Nat.le_refl _) c.retained
    (List.mem_of_getElem? c.exported) hrunBase
  exact Recheck.front_fir_structured_backward c.rechecked c.sourceRoot c.exported
    (aggrStructuredArgs_of_sourceLayoutOk c.sourceLayout
      (publicWords_length pubA) (publicWords_length pubC) bs) covered r0

/-! ## Section 5: Build-Gate Regression Controls & Axiom Locks -/

#guard (CertifiedBuildOptions.productionCertified none).ok == true
#guard (CertifiedBuildOptions.productionOptimized none).ok == true
-- Unchecked constant folding is rejected by the certified-build policy.
#guard ({ CertifiedBuildOptions.productionCertified none with constFold := true }).ok == false
-- Unguarded Goldilocks limb addition is rejected by the certified-build policy.
#guard ({ CertifiedBuildOptions.productionCertified none with
          compression := { (CertifiedBuildOptions.productionCertified none).compression with
            fastGoldilocksAdd := true } }).ok == false
-- Unguarded Goldilocks limb multiplication is rejected by the certified-build policy.
#guard ({ CertifiedBuildOptions.productionCertified none with
          compression := { (CertifiedBuildOptions.productionCertified none).compression with
            fastGoldilocksLimbs := true } }).ok == false

/-- info: 'IxCC.AiurBackend.CertifiedPassChain.constHelperSpec_of_arith56World' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constHelperSpec_of_arith56World

/-- info: 'IxCC.AiurBackend.CertifiedPassChain.guardedGlAdd_binding_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedGlAdd_binding_sound

/-- info: 'IxCC.AiurBackend.CertifiedPassChain.DeadJpStep.run_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DeadJpStep.run_backward

/-- info: 'IxCC.AiurBackend.CertifiedPassChain.CertifiedRecursiveLinked.source_sound_of_noFuelErase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedRecursiveLinked.source_sound_of_noFuelErase

/-- info: 'IxCC.AiurBackend.CertifiedPassChain.CertifiedRecursiveLinked.source_sound_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedRecursiveLinked.source_sound_bounded

/-- info: 'IxCC.AiurBackend.CertifiedPassChain.CertifiedAggregationLinked.source_sound_of_noFuelErase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedAggregationLinked.source_sound_of_noFuelErase


/-! ## Section 5: Entry-independent certified bundle over a public entry ABI

`CertifiedRecursiveLinked` and `CertifiedAggregationLinked` differ only in how the
witness-facing public entry is checked and decoded. `EntryAbi` abstracts that part, and
`CertifiedEntryLinked abi` carries the shared pass chain, so one bundle and one pair of
soundness theorems serve every structured entry (the recursive verifier under any public
alias name, the aggregation envelope, ...). -/

/-- A witness-facing public entry ABI over structured FIR export `i`.

* `check`: the decidable entry checks (witness wrapper, public alias `entry`, adapters,
  selected FIR layouts) on the linked program.
* `Obs world P cert program root a b h mid vals`: what an accepted call `entry [a, b]` in
  source world `world` from heap `h` determines about the FIR argument values `vals` of
  `root` in the internal program `P`, with `mid` the heap at which the root is called. The
  world lets `Obs` tie `vals` to source evaluations made by the entry, such as a witness
  slot read.
* `sound`: an accepted public call of a checked entry reaches the root with arguments
  related to `vals` by `BTVRs`, and `Obs` holds.
* `srcCheck` / `srcAligned`: a decidable check, with ABI-specific witness data `SrcWit`,
  that every observed `vals` is the structured image of source arguments. -/
structure EntryAbi where
  entry : String
  arity : Nat
  check : Program → ShapeCert → BigNatPlan → Nat → Generic.Program Nat → Generic.Source F →
    CompressionIntrinsics.AliasSpec → Bool
  Obs : World F → Program → ShapeCert → Generic.Program Nat → FunId → SourceValue F →
    SourceValue F → Heap F → Heap F → List Fir.Val → Prop
  sound : ∀ {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {i : Nat}
    {program : Generic.Program Nat} {s : Generic.Source F} {spec : CompressionIntrinsics.AliasSpec}
    {a b : SourceValue F} {h h' : Heap F},
    check P cert plan i program s spec = true →
    KernelPrimSpec.checkKernelPrimWorld s = true → Blake3Spec.checkBlake3World s = true →
    WitnessIO.checkIxvmIOFunctions s = true →
    EvalFn s.world entry [a, b] h (.tuple []) h' →
    ∃ (root : FunId) (fd : Fun) (vals : List Fir.Val) (args : List (SourceValue F)) (mid : Heap F),
      P.exports[i]? = some root ∧
      (StructuredEntry.functionsOnly P).fun? root = some fd ∧
      root < (StructuredEntry.functionsOnly P).size ∧
      (retBigRep cert plan (bigFast (StructuredEntry.functionsOnly P) cert) root).isFieldNat = true ∧
      Obs s.world (StructuredEntry.functionsOnly P) cert program root a b h mid vals ∧
      BTVRs (StructuredEntry.functionsOnly P) cert plan (bigFast (StructuredEntry.functionsOnly P) cert)
        mid (paramBigReps cert plan (bigFast (StructuredEntry.functionsOnly P) cert) root fd) vals args ∧
      ValsOk cert dummyEnc (cert.fn root).params vals ∧
      EvalFn s.world (qualified (funName root)) args mid (.field 1) h' ∧
      RootValOk.RootArgsOk program root mid args
  obsLength : ∀ {world : World F} {P : Program} {cert : ShapeCert} {program : Generic.Program Nat}
    {root : FunId} {a b : SourceValue F} {h mid : Heap F} {vals : List Fir.Val},
    Obs world P cert program root a b h mid vals → vals.length = arity
  SrcWit : Type
  srcCheck : Recheck.FrontFir → Program → ShapeCert → Generic.Program Nat → FunId → SrcWit → Bool
  srcAligned : ∀ {world : World F} {front : Recheck.FrontFir} {P : Program} {cert : ShapeCert}
    {program : Generic.Program Nat} {root : FunId} {w : SrcWit} {a b : SourceValue F}
    {h mid : Heap F} {vals : List Fir.Val},
    srcCheck front P cert program root w = true → Obs world P cert program root a b h mid vals →
    ∃ srcArgs, Recheck.StructuredArgs front srcArgs vals

/-- Backward lift of an accepted root call across the post-BigNat passes, for root arguments
`args` that the BigNat typed representations relate to FIR values `vals` (as `EntryAbi.sound`
supplies them): a call of `Prog::f<root>` returning `1` in `wFinal` returns `1` in `wBig`. The
typing premises, and `RootArgsOk` of the arguments at the root's parameter types in the
lowered `program`, let passes whose backward simulation needs typed arguments (`InlineFuse`)
take part. -/
def RootLift (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (program : Generic.Program Nat) (wFinal wBig : World F) (root : FunId) : Prop :=
  ∀ (fd : Fun) (vals : List Fir.Val) (args : List (SourceValue F)) (mid h' : Heap F),
    P.fun? root = some fd →
    BTVRs P cert plan (bigFast P cert) mid (paramBigReps cert plan (bigFast P cert) root fd)
      vals args →
    ValsOk cert dummyEnc (cert.fn root).params vals →
    RootValOk.RootArgsOk program root mid args →
    EvalFn wFinal (qualified (funName root)) args mid (.field 1) h' →
    ∃ hBig', EvalFn wBig (qualified (funName root)) args mid (.field 1) hBig'

/-- An untyped `PostBigNatChain` for every argument list gives a `RootLift`. -/
theorem RootLift.ofChain {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {program : Generic.Program Nat} {wFinal wBig : World F} {root : FunId}
    (chain : ∀ (args : List (SourceValue F)) (mid : Heap F),
      PostBigNatChain wFinal wBig root args mid (.field 1)) :
    RootLift P cert plan program wFinal wBig root :=
  fun _ _ args mid _ _ _ _ _ ev => (chain args mid).backward ev

/-- **Certified whole-entry bundle over a public entry ABI**: the pass chain of
`CertifiedRecursiveLinked` (`Recheck.runFir` → `FirChain` → `DeadJpStep` → `ConstFoldStep` →
`BigNatLower` with bound chips → `PostBigNatChain`) with the entry-specific part delegated to
`abi`. -/
structure CertifiedEntryLinked (abi : EntryAbi) (front : Driver.Front) (i : Nat) where
  levels : Recheck.FrontFir
  rechecked : Recheck.runFir front.cfg front.input.program front.cert = .ok levels
  address : Ixon.Address
  sourceId : Src.CId
  sourceRoot : levels.src.roots[i]? = some (address, sourceId)
  root : FunId
  exported : levels.fir.exports[i]? = some root
  P1 : Program
  P2 : Program
  P3 : Program
  PBase : Program
  PDeadJp : Program
  P4 : Program
  fplan : FuelErase.FuelPlan
  minFuel : Nat
  firMinFuel : Nat
  isDead : Key.CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirPassCompose.FirChain levels.fir P1 P2 P3 PBase fplan firMinFuel isDead origOf
  deadJpStep : DeadJpStep PBase PDeadJp
  retained : fplan.get? root = none
  exportedP4 : P4.exports[i]? = some root
  shape : ShapeCert
  sched : CircuitSchedule
  lpBig : LoweredProgram
  linked : Driver.TypedLinked
  firWorkEq : linked.firWork = P4
  opts : CertifiedBuildOptions
  constFoldStep : ConstFoldProof.ConstFoldStep PDeadJp P4 shape opts.constFold
  hFuelSlack : minFuel + ConstFoldProof.constFoldFuelSlack opts.constFold ≤ firMinFuel
  gate : checkCertifiedLinked linked opts (StructuredEntry.functionsOnly P4) shape = true
  spec : CompressionIntrinsics.AliasSpec
  entryOk : abi.check P4 shape linked.bigNatPlan i linked.lowered.program
    linked.prepared.environment.source spec = true
  srcWit : abi.SrcWit
  sourceOk : abi.srcCheck levels (StructuredEntry.functionsOnly P4) shape linked.lowered.program
    root srcWit = true
  wBig : World F
  bindings : List (FunId × String)
  bindSlope : Nat
  bindSlack : Nat
  bigWorld : BigLoweredWorld (StructuredEntry.functionsOnly P4) shape sched lpBig linked.bigNatPlan
    wBig (bindings.map Prod.fst)
  boundSound : ∀ g chip, (g, chip) ∈ bindings →
    BigBoundSoundRelative (StructuredEntry.functionsOnly P4) shape linked.bigNatPlan wBig g chip
      bindSlope bindSlack
  postPasses : RootLift (StructuredEntry.functionsOnly P4) shape linked.bigNatPlan
    linked.lowered.program linked.prepared.environment.source.world wBig root

/-- **Whole-entry FIR soundness over an entry ABI**: an accepted call of the public alias
`abi.entry` determines FIR arguments `vals` (as `abi.Obs` describes) on which the lowered
FIR `P4` returns `1`. -/
theorem CertifiedEntryLinked.fir_sound {abi : EntryAbi} {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked abi front i)
    {a b : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world abi.entry [a, b] h (.tuple []) h') :
    ∃ (vals : List Fir.Val) (mid : Heap F) (steps : Nat),
      abi.Obs c.linked.prepared.environment.source.world (StructuredEntry.functionsOnly c.P4)
        c.shape c.linked.lowered.program c.root
        a b h mid vals ∧
      ValsOk c.shape dummyEnc (c.shape.fn c.root).params vals ∧
      Fir.run (StructuredEntry.functionsOnly c.P4) steps c.root vals = .ok (.lit (.nat 1)) := by
  obtain ⟨_, _, hne, hcore, hkern, hbl, hio, _⟩ := checkCertifiedLinked_spec c.gate
  obtain ⟨root', fd, vals, args, mid, hexp, hfun, hsize, hret, obs, reps, valsOk, call, rok⟩ :=
    abi.sound c.entryOk hkern hbl hio ev
  rw [c.exportedP4] at hexp
  cases hexp
  obtain ⟨_, callBig⟩ := c.postPasses fd vals args mid h' hfun reps valsOk rok call
  obtain ⟨steps, hrun⟩ := big_bound_run_one c.bigWorld hne hcore c.boundSound
    hfun hsize hret reps valsOk callBig
  exact ⟨vals, mid, steps, obs, valsOk, hrun⟩

/-- **Whole-entry Source soundness over an entry ABI (zero-fuel-erase path)**: an accepted
call of `abi.entry` gives source arguments, structurally aligned with the observed FIR
arguments, on which the source root returns observation `1` or gets stuck. -/
theorem CertifiedEntryLinked.source_sound_of_noFuelErase {abi : EntryAbi} {front : Driver.Front}
    {i : Nat} (c : CertifiedEntryLinked abi front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i abi.arity)
    {a b : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world abi.entry [a, b] h (.tuple []) h') :
    ∃ (vals : List Fir.Val) (mid : Heap F) (srcArgs : List Src.Value),
      abi.Obs c.linked.prepared.environment.source.world (StructuredEntry.functionsOnly c.P4)
        c.shape c.linked.lowered.program c.root
        a b h mid vals ∧
      Recheck.StructuredArgs c.levels srcArgs vals ∧
      ((∃ k' v, Src.run c.levels.src k' c.sourceId srcArgs = .ok v ∧
          c.levels.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run c.levels.src k' c.sourceId srcArgs = .stuck) := by
  obtain ⟨vals, mid, steps, obs, valsOk, hrun⟩ := c.fir_sound ev
  obtain ⟨srcArgs, aligned⟩ := abi.srcAligned c.sourceOk obs
  refine ⟨vals, mid, srcArgs, obs, aligned, ?_⟩
  have hrunJp := c.constFoldStep.run_backward valsOk hrun
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrunJp
  have hrunBase := c.deadJpStep.run_backward hrunJp
  have hchainAny : FirPassCompose.FirChain c.levels.fir c.P1 c.P2 c.P3 c.PBase
      c.fplan (steps + ConstFoldProof.constFoldFuelSlack c.opts.constFold) c.isDead c.origOf :=
    ⟨Or.inl hNoFuel, c.firChain.dead, c.firChain.poly, c.firChain.split⟩
  have r0 := FirPassCompose.evalCall_firChain_lit hchainAny (Nat.le_refl _) c.retained
    (List.mem_of_getElem? c.exported) hrunBase
  have hcov : c.levels.CoveredFO front.cfg front.cert i vals.length := by
    rw [abi.obsLength obs]; exact covered
  exact Recheck.front_fir_structured_backward c.rechecked c.sourceRoot c.exported
    aligned hcov r0

/-! ### The recursive-verifier ABI at any public alias name -/

/-- What an accepted recursive-entry call determines: the selected layouts, the decoded
public digests `ns`, `nc` and byte streams `k`, `cl`, `p` (each shorter than `2^32`), and
`vals` their FIR encoding. -/
def recursiveObs (_world : World F) (P : Program) (cert : ShapeCert) (program : Generic.Program Nat)
    (root : FunId)
    (sys claim : SourceValue F) (h mid : Heap F) (vals : List Fir.Val) : Prop :=
  ∃ (d : RecursiveEntry.Layout) (slot : CtorSlot) (b : BytesLayout) (ns nc : List Nat)
    (k cl p : List UInt8),
    RecursiveEntry.layout program root = .ok d ∧
    RecursiveFirInput.resolveLayouts P cert root d = some (slot, b) ∧
    Heap.Extends h mid ∧ k.length < 2 ^ 32 ∧ cl.length < 2 ^ 32 ∧ p.length < 2 ^ 32 ∧
    PublicWords sys ns ∧ PublicWords claim nc ∧
    vals = RecursiveFirInput.encodeArgs P slot b ns nc k cl p

/-- Source alignment check of the recursive entry: the selected layouts match the source
constructors `ctors`. -/
def recursiveSrcCheck (front : Recheck.FrontFir) (P : Program) (cert : ShapeCert)
    (program : Generic.Program Nat) (root : FunId) (ctors : SourceCtors) : Bool :=
  match RecursiveEntry.layout program root with
  | .error _ => false
  | .ok d =>
    match RecursiveFirInput.resolveLayouts P cert root d with
    | none => false
    | some (slot, b) => sourceLayoutOk front P slot b ctors

/-- Direct-slot descriptor matching `RecursiveEntry.attachDirect` (`key`, `claims`, `proof`). -/
def recursiveDirectEntry : DirectEntryOrd.DirectEntry :=
  ⟨"_recursive_inputs", "witness wrapper assertion failed", RecursiveEntry.directSlots⟩

/-- The recursive-verifier ABI (`RecursiveFirInput.publicEntryOk` or direct `DirectEntryOrd`
byte-list readers) with public alias `entry` (`MultiStark::verify_multi_stark_proof`,
`CompressWrap::verify_root`, `FixedHop::verify_root`, ...). -/
def recursiveAbi (entry : String) : EntryAbi where
  entry := entry
  arity := 5
  check P cert plan i program s spec :=
    RecursiveFirInput.publicEntryOk P cert plan i program s spec entry ||
    DirectEntryOrd.directEntryOk P cert plan i program s spec recursiveDirectEntry entry
  Obs := recursiveObs
  sound := by
    intro P cert plan i program s spec a b h h' checked kernel blake io ev
    obtain hstd | hdir := Bool.or_eq_true_iff.mp checked
    · obtain ⟨root, fd, d, slot, bl, ns, nc, k, cl, p, args, mid, hexp, hfun, hsize, hret, hlay, hres,
        ext, hk, hc, hp, pubS, pubC, reps, vals, call, rok⟩ :=
        RecursiveFirInput.publicEntryOk_goldilocks_ord hstd kernel blake io ev
      exact ⟨root, fd, _, args, mid, hexp, hfun, hsize, hret,
        ⟨d, slot, bl, ns, nc, k, cl, p, hlay, hres, ext, hk, hc, hp, pubS, pubC, rfl⟩, reps, vals, call,
        rok⟩
    · obtain ⟨root, fd, d, slot, bl, ns, nc, bss, args, mid, hexp, hfun, hsize, hret, hlay, hres,
        ext, hlen, hbounds, pubS, pubC, reps, vals, call, rok⟩ :=
        DirectEntryOrd.directEntryOk_goldilocks hdir kernel blake io ev
      rcases bss with _ | ⟨k, _ | ⟨cl, _ | ⟨p, _ | _⟩⟩⟩ <;>
        simp [recursiveDirectEntry, RecursiveEntry.directSlots] at hlen
      exact ⟨root, fd, _, args, mid, hexp, hfun, hsize, hret,
        ⟨d, slot, bl, ns, nc, k, cl, p, hlay, hres, ext,
          hbounds k (by simp), hbounds cl (by simp), hbounds p (by simp), pubS, pubC, rfl⟩,
        reps, vals, call, rok⟩
  obsLength := by
    rintro world P cert program root a b h mid vals ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    rfl
  SrcWit := SourceCtors
  srcCheck := recursiveSrcCheck
  srcAligned := by
    rintro world front P cert program root w a b h mid vals ok
      ⟨d, slot, bl, ns, nc, k, cl, p, hlay, hres, _, _, _, _, pubS, pubC, rfl⟩
    simp only [recursiveSrcCheck, hlay, hres] at ok
    exact ⟨_, recStructuredArgs_of_sourceLayoutOk ok
      (publicWords_length pubS) (publicWords_length pubC) k cl p⟩

/-! ### The aggregation envelope ABI -/

/-- What an accepted aggregation-envelope call determines: the selected layouts, the decoded
public digests `ns` (allowed identity) and `nc` (output claim), an existentially quantified
private witness stream `bs`, and `vals` their FIR encoding. -/
def aggrEnvelopeObs (_world : World F) (P : Program) (cert : ShapeCert)
    (program : Generic.Program Nat) (root : FunId)
    (allowed claim : SourceValue F) (h mid : Heap F) (vals : List Fir.Val) : Prop :=
  ∃ (d : AggrStreamABI.Layout) (slot : CtorSlot) (b : BytesLayout) (ns nc : List Nat)
    (bs : List UInt8),
    AggrStreamABI.layoutFor program root AggrStreamABI.Entry.envelope.slots.length = .ok d ∧
    RecursiveFirInput.resolveLayouts P cert root d.core = some (slot, b) ∧
    Heap.Extends h mid ∧
    PublicWords allowed ns ∧ PublicWords claim nc ∧
    vals = AggrStreamABI.encodeEnvelopeArgs P slot b ns nc bs

/-- Source alignment check of the aggregation envelope: the selected layouts match the
source constructors `ctors`. -/
def aggrEnvelopeSrcCheck (front : Recheck.FrontFir) (P : Program) (cert : ShapeCert)
    (program : Generic.Program Nat) (root : FunId) (ctors : SourceCtors) : Bool :=
  match AggrStreamABI.layoutFor program root AggrStreamABI.Entry.envelope.slots.length with
  | .error _ => false
  | .ok d =>
    match RecursiveFirInput.resolveLayouts P cert root d.core with
    | none => false
    | some (slot, b) => sourceLayoutOk front P slot b ctors

/-- The aggregation envelope ABI (`AggrEnvelopeFirPublic.publicEntryOk`): public alias
`MultiStark::ix_aggr` over `(allowedDigest, outClaimDigest)`, with the private v1 envelope read
from witness slot `(0, 0)`. -/
def aggrEnvelopeAbi : EntryAbi where
  entry := AggrStreamABI.Entry.envelope.publicName
  arity := 3
  check P cert plan i program s spec :=
    AggrEnvelopeFirPublic.publicEntryOk P cert plan i program s spec
  Obs := aggrEnvelopeObs
  sound := by
    intro P cert plan i program s spec a b h h' checked kernel blake io ev
    obtain ⟨root, fd, d, slot, bl, ns, nc, bs, raw, args, readHeap, mid, hexp, hfun, hsize, hret,
      hlay, hres, read, ext1, stream, ext2, pubA, pubC, reps, vals, call, rok⟩ :=
      AggrEnvelopeFirPublic.publicEntryOk_goldilocks_ord checked kernel blake io ev
    exact ⟨root, fd, _, args, mid, hexp, hfun, hsize, hret,
      ⟨d, slot, bl, ns, nc, bs, hlay, hres, ext1.trans ext2, pubA, pubC, rfl⟩,
      reps, vals, call, rok⟩
  obsLength := by
    rintro world P cert program root a b h mid vals
      ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩
    rfl
  SrcWit := SourceCtors
  srcCheck := aggrEnvelopeSrcCheck
  srcAligned := by
    rintro world front P cert program root w a b h mid vals ok
      ⟨d, slot, bl, ns, nc, bs, hlay, hres, _, pubA, pubC, rfl⟩
    simp only [aggrEnvelopeSrcCheck, hlay, hres] at ok
    exact ⟨_, aggrStructuredArgs_of_sourceLayoutOk ok
      (publicWords_length pubA) (publicWords_length pubC) bs⟩

/-- **Certified whole-entry bundle with a `CallGuard`** (used for fixed-key static-table entries
such as `AggrSplitFixed`, where bound `fixed_ixvm.*` functions rely on an interprocedural
`FixedKeyBox` argument invariant and opaque-pointer heap relocation on `wBig`). -/
structure CertifiedGuardedEntryLinked (front : Driver.Front) (i : Nat) where
  entry : String
  arity : Nat
  Obs : World F → Program → ShapeCert → Generic.Program Nat → FunId → SourceValue F →
    SourceValue F → Heap F → Heap F → List Fir.Val → Prop
  obsLength : ∀ {world : World F} {P : Program} {cert : ShapeCert} {program : Generic.Program Nat}
    {root : FunId} {a b : SourceValue F} {h mid : Heap F} {vals : List Fir.Val},
    Obs world P cert program root a b h mid vals → vals.length = arity
  levels : Recheck.FrontFir
  rechecked : Recheck.runFir front.cfg front.input.program front.cert = .ok levels
  address : Ixon.Address
  sourceId : Src.CId
  sourceRoot : levels.src.roots[i]? = some (address, sourceId)
  root : FunId
  exported : levels.fir.exports[i]? = some root
  P1 : Program
  P2 : Program
  P3 : Program
  PBase : Program
  PDeadJp : Program
  P4 : Program
  fplan : FuelErase.FuelPlan
  minFuel : Nat
  firMinFuel : Nat
  isDead : Key.CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirPassCompose.FirChain levels.fir P1 P2 P3 PBase fplan firMinFuel isDead origOf
  deadJpStep : DeadJpStep PBase PDeadJp
  retained : fplan.get? root = none
  exportedP4 : P4.exports[i]? = some root
  shape : ShapeCert
  sched : CircuitSchedule
  lpBig : LoweredProgram
  linked : Driver.TypedLinked
  firWorkEq : linked.firWork = P4
  opts : CertifiedBuildOptions
  constFoldStep : ConstFoldProof.ConstFoldStep PDeadJp P4 shape opts.constFold
  hFuelSlack : minFuel + ConstFoldProof.constFoldFuelSlack opts.constFold ≤ firMinFuel
  gate : checkCertifiedLinked linked opts (StructuredEntry.functionsOnly P4) shape = true
  wBig : World F
  boundFids : List FunId
  bigWorld : BigLoweredWorld (StructuredEntry.functionsOnly P4) shape sched lpBig linked.bigNatPlan
    wBig boundFids
  guard : BigNatWholeProof.CallGuard (StructuredEntry.functionsOnly P4)
  guardedHook : ∀ maxDepth,
    BigNatWholeProof.GuardedBoundHookCap (StructuredEntry.functionsOnly P4) shape
      linked.bigNatPlan wBig boundFids none maxDepth guard
  entryToBig : ∀ {a b : SourceValue F} {h h' : Heap F},
    EvalFn linked.prepared.environment.source.world entry [a, b] h (.tuple []) h' →
    ∃ (fd : Fun) (vals : List Fir.Val) (argsBig : List (SourceValue F)) (mid midBig hBig' : Heap F),
      (StructuredEntry.functionsOnly P4).fun? root = some fd ∧
      root < (StructuredEntry.functionsOnly P4).size ∧
      (retBigRep shape linked.bigNatPlan
        (bigFast (StructuredEntry.functionsOnly P4) shape) root).isFieldNat = true ∧
      Obs linked.prepared.environment.source.world (StructuredEntry.functionsOnly P4)
        shape linked.lowered.program root a b h mid vals ∧
      BTVRs (StructuredEntry.functionsOnly P4) shape linked.bigNatPlan
        (bigFast (StructuredEntry.functionsOnly P4) shape)
        midBig (paramBigReps shape linked.bigNatPlan
          (bigFast (StructuredEntry.functionsOnly P4) shape) root fd) vals argsBig ∧
      ValsOk shape dummyEnc (shape.fn root).params vals ∧
      guard.allowed root vals ∧
      EvalFn wBig (qualified (funName root)) argsBig midBig (.field 1) hBig'
  srcAligned : ∀ {a b : SourceValue F} {h mid : Heap F} {vals : List Fir.Val},
    Obs linked.prepared.environment.source.world (StructuredEntry.functionsOnly P4)
      shape linked.lowered.program root a b h mid vals →
    ∃ srcArgs, Recheck.StructuredArgs levels srcArgs vals

/-- **Whole-entry FIR soundness for a guarded certified entry**. -/
theorem CertifiedGuardedEntryLinked.fir_sound {front : Driver.Front} {i : Nat}
    (c : CertifiedGuardedEntryLinked front i)
    {a b : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world c.entry [a, b] h (.tuple []) h') :
    ∃ (vals : List Fir.Val) (mid : Heap F) (steps : Nat),
      c.Obs c.linked.prepared.environment.source.world (StructuredEntry.functionsOnly c.P4)
        c.shape c.linked.lowered.program c.root a b h mid vals ∧
      ValsOk c.shape dummyEnc (c.shape.fn c.root).params vals ∧
      Fir.run (StructuredEntry.functionsOnly c.P4) steps c.root vals = .ok (.lit (.nat 1)) := by
  obtain ⟨_, _, hne, hcore, _, _, _, _⟩ := checkCertifiedLinked_spec c.gate
  obtain ⟨fd, vals, argsBig, mid, midBig, hBig', hfun, hsize, hret, obs, reps, valsOk, hAllow, callBig⟩ :=
    c.entryToBig ev
  obtain ⟨steps, hrun⟩ := big_bound_run_one_guarded c.bigWorld hne hcore c.guard c.guardedHook
    hfun hsize hret reps valsOk hAllow callBig
  exact ⟨vals, mid, steps, obs, valsOk, hrun⟩

/-- **Whole-entry Source soundness (zero-fuel-erase path) for a guarded certified entry**. -/
theorem CertifiedGuardedEntryLinked.source_sound_of_noFuelErase {front : Driver.Front} {i : Nat}
    (c : CertifiedGuardedEntryLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i c.arity)
    {a b : SourceValue F} {h h' : Heap F}
    (ev : EvalFn c.linked.prepared.environment.source.world c.entry [a, b] h (.tuple []) h') :
    ∃ (vals : List Fir.Val) (mid : Heap F) (srcArgs : List Src.Value),
      c.Obs c.linked.prepared.environment.source.world (StructuredEntry.functionsOnly c.P4)
        c.shape c.linked.lowered.program c.root a b h mid vals ∧
      Recheck.StructuredArgs c.levels srcArgs vals ∧
      ((∃ k' v, Src.run c.levels.src k' c.sourceId srcArgs = .ok v ∧
          c.levels.srcObs v = some (.nat 1)) ∨
        ∃ k', Src.run c.levels.src k' c.sourceId srcArgs = .stuck) := by
  obtain ⟨vals, mid, steps, obs, valsOk, hrun⟩ := c.fir_sound ev
  obtain ⟨srcArgs, aligned⟩ := c.srcAligned obs
  refine ⟨vals, mid, srcArgs, obs, aligned, ?_⟩
  have hrunJp := c.constFoldStep.run_backward valsOk hrun
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrunJp
  have hrunBase := c.deadJpStep.run_backward hrunJp
  have hchainAny : FirPassCompose.FirChain c.levels.fir c.P1 c.P2 c.P3 c.PBase
      c.fplan (steps + ConstFoldProof.constFoldFuelSlack c.opts.constFold) c.isDead c.origOf :=
    ⟨Or.inl hNoFuel, c.firChain.dead, c.firChain.poly, c.firChain.split⟩
  have r0 := FirPassCompose.evalCall_firChain_lit hchainAny (Nat.le_refl _) c.retained
    (List.mem_of_getElem? c.exported) hrunBase
  have hcov : c.levels.CoveredFO front.cfg front.cert i vals.length := by
    rw [c.obsLength obs]; exact covered
  exact Recheck.front_fir_structured_backward c.rechecked c.sourceRoot c.exported
    aligned hcov r0

/-- info: 'IxCC.AiurBackend.CertifiedPassChain.CertifiedEntryLinked.source_sound_of_noFuelErase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedEntryLinked.source_sound_of_noFuelErase

/-- info: 'IxCC.AiurBackend.CertifiedPassChain.CertifiedGuardedEntryLinked.source_sound_of_noFuelErase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedGuardedEntryLinked.source_sound_of_noFuelErase

end IxCC.AiurBackend.CertifiedPassChain
