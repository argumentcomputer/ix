import IxCCAiur.CertifiedPassChain
import IxCCAiur.CertifiedBuild

/-! # Certified-build gate for a structured public entry ABI

`evaluateEntryCertifiedChecks abi l front i …` is a decidable gate over a linked build `l`
whose success (`= .ok ()`) constructs `CertifiedPassChain.CertifiedEntryLinked abi front i`
(`entryChecks_implies`), so that `CertifiedEntryLinked.fir_sound` and
`CertifiedEntryLinked.source_sound_of_noFuelErase` apply to the build. The gate is generic in
the entry ABI: `recursiveAbi entry` for the recursive verifier under any public alias name,
`aggrEnvelopeAbi` for the aggregation envelope.

The bundle is built with
* `levels := front.levels`, `P1 … P4 := l.fuelErase.program, l.firDead, l.firPoly,
  l.firSplit, l.firBase, l.firWork`, `shape := l.lowered.cert`, `sched := l.resolvedSched`;
* `lpBig`, `plan` the result of re-running `BigNatLower.lowerProgramWithBigNat` on the
  export-free `l.firWork` (`entryBigLowering`), and `linked := { l with bigNatPlan := plan }`
  (same program, prepared world and lowered code as `l`; `entryChecks_implies_linked`
  records the equalities);
* `spec` the alias wrapper `l.aliasSpec?`;
* `wBig := sBig.world` for a caller-chosen source `sBig` (the final linked source in an
  unfused build).

Fields derived from decidable checks: `sourceRoot`, `exported`, `firChain` (all four
`FirChain` stages from `front.levels.fir`), `deadJpStep`, `retained`, `exportedP4`,
`constFoldStep`, `hFuelSlack`, `gate` (`checkCertifiedLinked`), `entryOk` (`abi.check`),
`sourceOk` (`abi.srcCheck`), and `bigWorld` (`checkUnfusedBigLoweredWorld` on `sBig`).

Fields taken as hypotheses:
* `rechecked`: `Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels`
  (argument `hFront`; discharged by `Driver.frontCertified_runFir`,
  `Driver.frontAutoCertified_runFir`, `Driver.frontWithGuesses_runFir`, … for the front the
  build was run on);
* `boundSound` and `postPasses` (`EntryGateObligations`). Both are discharged without further
  assumptions when `sBig` is the final linked source and no function is bound to a chip
  (`EntryGateObligations.unfusedUnbound`, used by `entryChecks_implies_unfused`); with
  `sBig` the final source, `postPasses` is `PostBigNatChain.refl` and only the per-binding
  `BigBoundSoundRelative` contracts remain (`EntryGateObligations.unfused`). When
  FieldLower, InlineFuse, PartialEval or a linker rewrites the world after BigNat lowering,
  `sBig` is the pre-pass source and `postPasses` must be supplied as a `PostBigNatChain`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedEntryGate

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Driver (F)
open Fir (Program FunId)
open Fir.Shape (ShapeCert)
open TypedLower (LoweredProgram)
open BigNatLower (BigNatPlan)
open BigNatChainBridge (BigBoundSoundRelative)
open CertifiedPassChain (EntryAbi CertifiedEntryLinked CertifiedBuildOptions DeadJpStep
  PostBigNatChain checkCertifiedLinked recursiveAbi)

/-! ## Decidable sub-checks -/

/-- BigNat lowering of the export-free working FIR `l.firWork` under the linked shape
certificate and schedule. -/
def entryBigLowering (l : Driver.TypedLinked) : Except String (LoweredProgram × BigNatPlan) :=
  BigNatLower.lowerProgramWithBigNat (StructuredEntry.functionsOnly l.firWork) l.lowered.cert
    l.resolvedSched

/-- Each of the four `FirPassCompose.FirChain` stages is either the identity or its checked
rewrite. -/
def checkFirChain (P0 P1 P2 P3 P4 : Program) (plan : FuelErase.FuelPlan) (minFuel : Nat)
    (isDead : Key.CtorKey → Nat → Bool) (origOf : Array FunId) : Bool :=
  (Driver.firProgramEq P0 P1 ||
    match FuelErase.eraseProgram? P0 plan minFuel false with
    | some Q => Driver.firProgramEq Q P1
    | none => false) &&
  (Driver.firProgramEq P1 P2 ||
    match DeadFieldErase.eraseProgram? P1 isDead with
    | some Q => Driver.firProgramEq Q P2
    | none => false) &&
  (Driver.firProgramEq P2 P3 || PolyFunSpecialize.checkCloneProgram P2 P3 origOf) &&
  (Driver.firProgramEq P3 P4 || SplitFastpath.checkSplitProgram P3 P4)

theorem firChain_of_check {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : Key.CtorKey → Nat → Bool} {origOf : Array FunId}
    (h : checkFirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf = true) :
    FirPassCompose.FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf := by
  unfold checkFirChain at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hFuel, hDead⟩, hPoly⟩, hSplit⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases (Bool.or_eq_true _ _).mp hFuel with hEq | hOpt
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · cases hfe : FuelErase.eraseProgram? P0 plan minFuel false with
      | none => rw [hfe] at hOpt; cases hOpt
      | some Q =>
        rw [hfe] at hOpt
        exact Or.inr (congrArg some (Driver.firProgramEq_eq hOpt))
  · rcases (Bool.or_eq_true _ _).mp hDead with hEq | hOpt
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · cases hde : DeadFieldErase.eraseProgram? P1 isDead with
      | none => rw [hde] at hOpt; cases hOpt
      | some Q =>
        rw [hde] at hOpt
        exact Or.inr (congrArg some (Driver.firProgramEq_eq hOpt))
  · rcases (Bool.or_eq_true _ _).mp hPoly with hEq | hChk
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr hChk
  · rcases (Bool.or_eq_true _ _).mp hSplit with hEq | hChk
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr hChk

/-- Dead join-point erasure from `PIn` to `POut` is the identity or `DeadJpErase.eraseProgram`. -/
def checkDeadJp (PIn POut : Program) : Bool :=
  Driver.firProgramEq PIn POut || Driver.firProgramEq (DeadJpErase.eraseProgram PIn).1 POut

theorem deadJpStep_of_check {PIn POut : Program} (h : checkDeadJp PIn POut = true) :
    DeadJpStep PIn POut := by
  rcases (Bool.or_eq_true _ _).mp h with hEq | hEr
  · exact .refl (Driver.firProgramEq_eq hEq).symm
  · exact .erase (Driver.firProgramEq_eq hEr).symm

/-- Constant folding from `PBase` to `PWork`: the identity, or (when enabled) the checked
`ConstFoldProof.constFoldProg`. -/
def checkConstFoldStep (PBase PWork : Program) (cert : ShapeCert) : Bool → Bool
  | false => Driver.firProgramEq PBase PWork
  | true => Driver.firProgramEq PBase PWork ||
      (Driver.firProgramEq (ConstFoldProof.constFoldProg PBase cert) PWork &&
        ConstFoldProof.checkConstFold PBase cert)

theorem constFoldStep_of_check {PBase PWork : Program} {cert : ShapeCert} {cf : Bool}
    (h : checkConstFoldStep PBase PWork cert cf = true) :
    ConstFoldProof.ConstFoldStep PBase PWork cert cf := by
  cases cf with
  | false =>
    simp only [checkConstFoldStep] at h
    exact .refl (Driver.firProgramEq_eq h).symm
  | true =>
    simp only [checkConstFoldStep] at h
    rcases (Bool.or_eq_true _ _).mp h with hEq | hF
    · exact .foldUnchanged (Driver.firProgramEq_eq hEq).symm
    · obtain ⟨hEq, hChk⟩ := (Bool.and_eq_true _ _).mp hF
      exact .fold (Driver.firProgramEq_eq hEq).symm hChk

/-! ## The gate -/

/-- Named Bool checks of the entry gate, once the source root, the FIR root `root`, the
BigNat lowering `(lp, plan)` and the alias wrapper `spec` have been selected. -/
def entryCheckList (abi : EntryAbi) (l : Driver.TypedLinked) (front : Driver.Front) (i : Nat)
    (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit) (fuelEraseMin : Nat)
    (sBig : Generic.Source F) (bindings : List (FunId × String))
    (root : FunId) (lp : LoweredProgram) (plan : BigNatPlan)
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
   ("bigLoweredWorld", CertifiedBuild.checkUnfusedBigLoweredWorld sBig lp plan
      (bindings.map Prod.fst))]

/-- **Certified-build gate for a structured public entry** (see the module docstring for the
bundle it constructs). `srcWit` is the ABI's source-alignment witness (for `recursiveAbi` and
`aggrEnvelopeAbi`, the source constructors `RecursiveFirInput.sourceCtors?`), `fuelEraseMin`
the `FuelErase` floor the build used, `sBig` the source the BigNat-lowered code is checked
against, and `bindings` the functions bound to chips. -/
def evaluateEntryCertifiedChecks (abi : EntryAbi) (l : Driver.TypedLinked) (front : Driver.Front)
    (i : Nat) (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit) (fuelEraseMin : Nat)
    (sBig : Generic.Source F) (bindings : List (FunId × String)) : Except String Unit :=
  match front.levels.src.roots[i]? with
  | none => .error s!"entry gate: source root {i} is missing"
  | some _ =>
    match front.levels.fir.exports[i]? with
    | none => .error s!"entry gate: FIR export {i} is missing"
    | some root =>
      match entryBigLowering l with
      | .error e => .error s!"entry gate: BigNat lowering of the working FIR failed: {e}"
      | .ok (lp, plan) =>
        match l.aliasSpec? with
        | none => .error "entry gate: the build has no public alias wrapper"
        | some spec =>
          let checks := entryCheckList abi l front i opts srcWit fuelEraseMin sBig bindings
            root lp plan spec
          if checks.all (·.2) then .ok ()
          else .error s!"entry gate: failed checks {(checks.filter (!·.2)).map (·.1)}"

/-- Semantic obligations of the entry gate that no Bool check covers: chip-binding contracts
for every `(g, chip) ∈ bindings` against `sBig.world`, and the post-BigNat pass chain from the
final linked world back to `sBig.world`. -/
structure EntryGateObligations (l : Driver.TypedLinked) (i : Nat) (sBig : Generic.Source F)
    (bindings : List (FunId × String)) where
  bindSlope : Nat
  bindSlack : Nat
  boundSound : ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
    ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
        sBig.world g chip bindSlope bindSlack
  postPasses : ∀ root, l.firWork.exports[i]? = some root →
    ∀ (args : List (SourceValue F)) (mid : Heap F),
      PostBigNatChain l.prepared.environment.source.world sBig.world root args mid (.field 1)

/-- Unfused build (`sBig` the final linked source): the post-BigNat chain is the identity and
only the chip-binding contracts remain. -/
def EntryGateObligations.unfused (l : Driver.TypedLinked) (i : Nat)
    (bindings : List (FunId × String)) (bindSlope bindSlack : Nat)
    (hBound : ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
          l.prepared.environment.source.world g chip bindSlope bindSlack) :
    EntryGateObligations l i l.prepared.environment.source bindings where
  bindSlope := bindSlope
  bindSlack := bindSlack
  boundSound := hBound
  postPasses root _ args mid := PostBigNatChain.refl _ root args mid _

/-- Unfused build with no chip bindings: no obligation remains. -/
def EntryGateObligations.unfusedUnbound (l : Driver.TypedLinked) (i : Nat) :
    EntryGateObligations l i l.prepared.environment.source [] :=
  .unfused l i [] 0 0 fun _ _ _ _ _ hmem => by cases hmem

private theorem entryCheckList_ok {abi : EntryAbi} {l : Driver.TypedLinked} {front : Driver.Front}
    {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit} {fuelEraseMin : Nat}
    {sBig : Generic.Source F} {bindings : List (FunId × String)} {root : FunId}
    {lp : LoweredProgram} {plan : BigNatPlan} {spec : CompressionIntrinsics.AliasSpec}
    (h : (entryCheckList abi l front i opts srcWit fuelEraseMin sBig bindings root lp plan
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
    CertifiedBuild.checkUnfusedBigLoweredWorld sBig lp plan (bindings.map Prod.fst) = true := by
  simp only [entryCheckList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨hChain, hDj, hCf, hSlack, hRet, hP4, hGate, hAbi, hSrc, hBig⟩ := h
  exact ⟨hChain, hDj, hCf, of_decide_eq_true hSlack, Option.isNone_iff_eq_none.mp hRet,
    of_decide_eq_true hP4, hGate, hAbi, hSrc, hBig⟩

/-- **Soundness of the entry gate**: a passing gate, the front's FIR recheck and the
`EntryGateObligations` construct `CertifiedEntryLinked abi front i` whose FIR levels are
`front.levels`, whose lowered FIR is `l.firWork`, and whose linked world and lowered code are
those of `l`. -/
theorem entryChecks_implies_linked_source {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {sBig : Generic.Source F} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : EntryGateObligations l i sBig bindings)
    (h : evaluateEntryCertifiedChecks abi l front i opts srcWit fuelEraseMin sBig bindings =
      .ok ()) :
    ∃ c : CertifiedEntryLinked abi front i,
      c.P1 = l.fuelErase.program ∧ c.srcWit = srcWit ∧
      c.levels = front.levels ∧ c.P4 = l.firWork ∧ c.linked.lowered = l.lowered ∧
      c.linked.prepared.environment.source.world = l.prepared.environment.source.world := by
  unfold evaluateEntryCertifiedChecks at h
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
  obtain ⟨hChain, hDj, hCf, hSlack, hRet, hP4, hGate, hAbi, hSrc, hBig⟩ := entryCheckList_ok hall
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
      wBig := sBig.world
      bindings := bindings
      bindSlope := obl.bindSlope
      bindSlack := obl.bindSlack
      bigWorld := CertifiedBuild.bigLoweredWorld_of_checkUnfused
        TypedGadgets.fieldCompatible64_goldilocks hlow sBig hBig
      boundSound := obl.boundSound lp plan hlow
      postPasses := CertifiedPassChain.RootLift.ofChain (obl.postPasses root hP4) },
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The program and world projections of the certified entry witness. -/
theorem entryChecks_implies_linked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {sBig : Generic.Source F} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : EntryGateObligations l i sBig bindings)
    (h : evaluateEntryCertifiedChecks abi l front i opts srcWit fuelEraseMin sBig bindings =
      .ok ()) :
    ∃ c : CertifiedEntryLinked abi front i,
      c.levels = front.levels ∧ c.P4 = l.firWork ∧ c.linked.lowered = l.lowered ∧
      c.linked.prepared.environment.source.world = l.prepared.environment.source.world := by
  obtain ⟨w, _, _, hw⟩ := entryChecks_implies_linked_source hFront obl h
  exact ⟨w, hw⟩

/-- **Soundness of the entry gate** (`Nonempty` form). -/
theorem entryChecks_implies {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat} {sBig : Generic.Source F} {bindings : List (FunId × String)}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (obl : EntryGateObligations l i sBig bindings)
    (h : evaluateEntryCertifiedChecks abi l front i opts srcWit fuelEraseMin sBig bindings =
      .ok ()) :
    Nonempty (CertifiedEntryLinked abi front i) :=
  let ⟨c, _⟩ := entryChecks_implies_linked hFront obl h
  ⟨c⟩

/-- **Unfused, unbound builds**: checking the BigNat-lowered code against the final linked
source with no chip bindings leaves only the front recheck as a hypothesis. -/
theorem entryChecks_implies_unfused_source {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (h : evaluateEntryCertifiedChecks abi l front i opts srcWit fuelEraseMin
      l.prepared.environment.source [] = .ok ()) :
    ∃ c : CertifiedEntryLinked abi front i,
      c.P1 = l.fuelErase.program ∧ c.srcWit = srcWit ∧
      c.levels = front.levels ∧ c.P4 = l.firWork ∧ c.linked.lowered = l.lowered ∧
      c.linked.prepared.environment.source.world = l.prepared.environment.source.world :=
  entryChecks_implies_linked_source hFront (EntryGateObligations.unfusedUnbound l i) h

/-- The program and world projections of the certified entry witness. -/
theorem entryChecks_implies_unfused {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit}
    {fuelEraseMin : Nat}
    (hFront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (h : evaluateEntryCertifiedChecks abi l front i opts srcWit fuelEraseMin
      l.prepared.environment.source [] = .ok ()) :
    ∃ c : CertifiedEntryLinked abi front i,
      c.levels = front.levels ∧ c.P4 = l.firWork ∧ c.linked.lowered = l.lowered ∧
      c.linked.prepared.environment.source.world = l.prepared.environment.source.world := by
  obtain ⟨w, _, _, hw⟩ := entryChecks_implies_unfused_source hFront h
  exact ⟨w, hw⟩

/-- The source pass-chain hypotheses supplied by the structured driver's
post-gate checks of unchanged fuel-erased FIR and exact root arity. -/
theorem sourceConditions_of_checked {abi : EntryAbi} {l : Driver.TypedLinked}
    {front : Driver.Front} {i : Nat} (c : CertifiedEntryLinked abi front i)
    (levels : c.levels = front.levels) (fuel : c.P1 = l.fuelErase.program)
    (unchanged : Driver.firProgramEq front.levels.fir l.fuelErase.program = true)
    (arity : (front.levels.src.roots[i]?.bind fun (_, id) =>
      Recheck.declaredParams front.levels.src id) = some abi.arity) :
    c.P1 = c.levels.fir ∧ c.levels.CoveredFO front.cfg front.cert i abi.arity := by
  rw [levels]
  refine ⟨fuel.trans (Driver.firProgramEq_eq unchanged).symm, Or.inl ?_⟩
  intro addr id found n declared
  simpa [found, declared] using arity.symm

/-! ## Recursive-verifier specialisation -/

/-- The entry gate at the recursive-verifier ABI with public alias `entry`. -/
abbrev evaluateRecursiveEntryChecks (entry : String) (l : Driver.TypedLinked)
    (front : Driver.Front) (i : Nat) (opts : CertifiedBuildOptions)
    (ctors : RecursiveFirInput.SourceCtors) (fuelEraseMin : Nat) (sBig : Generic.Source F)
    (bindings : List (FunId × String)) : Except String Unit :=
  evaluateEntryCertifiedChecks (recursiveAbi entry) l front i opts ctors fuelEraseMin sBig bindings

/-- info: 'IxCC.AiurBackend.CertifiedEntryGate.entryChecks_implies_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryChecks_implies_linked

/-- info: 'IxCC.AiurBackend.CertifiedEntryGate.entryChecks_implies_unfused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entryChecks_implies_unfused

end IxCC.AiurBackend.CertifiedEntryGate
