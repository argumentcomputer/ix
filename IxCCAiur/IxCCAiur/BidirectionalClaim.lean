import IxCCAiur.Sq7Bridge
import IxCCAiur.GroundedClaim
import IxCCAiur.Sq8FibCert
import IxCCAiur.GroundCompose
import IxCCAiur.CompiledCert
import Aiur.MultiStarkBridgeExt
import Aiur.Optimized.Depth.Completeness
import Aiur.Optimized.Grouping.Completeness
import Mathlib.RingTheory.Localization.FractionRing

/-! # End-to-End Bidirectional `Ix ↔ Aiur / Multi-STARK` Compiler Equivalence (`IxCCAiur.BidirectionalClaim`, `S8-01`)

Unifies **all 8 squares** of the `Ix ↔ IxCC.Src ↔ IxCC.Fir ↔ Formal Aiur ↔ Multi-STARK` commutation
diagram into exact `↔` (`Iff`) equivalence theorems between Ix kernel denotation
(`SameDenotation` / `StrongModel` + `Denotes` / concrete `Ix.Kernel.VSet.{u}`) and Goldilocks (`GF`)
`checkMemo` / Stage-2 Multi-STARK acceptance:

1. **Section 1**: Target predicates (`CheckMemoAcceptsNat`, `CheckMemoAcceptsNatRelative`,
   `MultiStarkStage2AcceptsNat`, `_At`, `_SegmentedAcceptsNatAt`) and modular hypothesis bundles.
2. **Section 2**: Flagship bidirectional `checkMemo` equivalences (`ix_to_aiur_bidirectional_checkMemo`,
   `_strongModel`, `_VSet`, `_relative`, `_relative_VSet`, `_defEq_VSet`).
3. **Section 3**: Flagship bidirectional Stage-2 Multi-STARK equivalences (`ix_to_aiur_bidirectional_multistark`,
   `_VSet`, `_at_VSet`, `ix_to_aiur_multistark_segmented_implies_denotes_VSet`, `ix_to_aiur_checkMemo_iff_multistark`).
4. **Section 4**: Bidirectional `CompiledCert.TypedCert` corollaries (`ix_to_aiur_bidirectional_typedCert`,
   `_VSet`, `_artifact_VSet`, `_package_VSet` with `S8-05` `ArtifactBytesValid` / `Aiur.Artifact.package` BLAKE3 pin).
5. **Section 5**: Concrete Goldilocks non-vacuity witnesses (`fib_bidirectional_source_goldilocks`,
   `fib_5_bidirectional_goldilocks`, `fib_5_unconditional_forward_and_backward`,
   `fib_bidirectional_typedCert_goldilocks`, `fib_5_bidirectional_typedCert_goldilocks`).
6. **Section 6**: `#guard_msgs in #print axioms` fences pinning all 20 flagship theorems strictly to
   `[propext, Classical.choice, Quot.sound]`.

Strictly pure Lean 4: zero `sorry`, `admit`, custom `axiom`, `native_decide`, `bv_decide`, `partial`, `unsafe`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BidirectionalClaim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library Aiur.Optimized
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open IxCC.Fir (Program Fun FunId evalCall)
open IxCC.Key (CtorKey)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (natLimit qualified funName entryName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep (Rep scanFeatures)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedBackward (TVR exportParamsOk)
open IxCC.AiurBackend.TypedForward (TypedForwardWorld TypedForwardDom typed_entry_forward_sound_of_dom)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof (BTVR bigFast retBigRep bigCoreProgram BigLoweredWorld BigPtrEqClockBudget BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.BigNatForward (BigNatForwardWorld BigNatForwardDom typed_entry_forward_sound_big)
open IxCC.AiurBackend.FirPassCompose (FirChain FirChainExact evalCall_firChain_fwd_lit)
open IxCC.AiurBackend.LinkPasses (certifiedLinkFns)
open IxCC.AiurBackend.Sq5Forward (HeapValRel LinkedSourceCompat boundQualifiedNames)
open IxCC.AiurBackend.Sq6Bridge (checkSourcePtrEqFree BoundFnFwdSpecExact evalFn_certifiedLinkFns_forward_exact exactEvalFn_of_evalFn_checkSourcePtrEqFree)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundBounded decodedTraceROM groupedCircuitDepth romValDepthBound)
open IxCC.AiurBackend.CodecBytesBoundSound (BigBoundHookBelow)
open IxCC.AiurBackend.Sq5BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Progress (checkShapeCanonNat)
open IxCC.AiurBackend.GroundCompose (GroundedFrontWitness StrongModelDenotesEqVSet acceptedEnv_strongModel groundedFrontWitness_of_checks groundCheck_spec natBasis_of_grounded exactDeclaredFO_of_arity closedExpr_mkAppN_const_lits)
open IxCC.AiurBackend.GroundedClaim (stage2Circuits stage2Ledger grounded_typedCert_accepted_nat_sameDenotation grounded_bigNat_firChain_entry_bounded_sameDenotation grounded_bigNat_firChain_accepted_nat_sameDenotation grounded_bigNat_firChain_stage2_goldilocks_VSet)

universe u w

/-! ## Section 1: Target Predicates & Bundled Compiler Hypotheses -/

section TargetPredicates

/-- Goldilocks base field (`Aiur.Library.U32.Goldilocks.F`, definitionally `Claim.G`). -/
abbrev GF : Type := Aiur.Library.U32.Goldilocks.F

variable
  {source : Circuit.System GF} {modProg : Modules.Program GF} {prepared : Modules.Prepared modProg}
  {dcfg : Depth.Config} {id : String → Except String Nat}

/-- Concrete Ix kernel application expression `(κ rootC) (litE ns[0]) ... (litE ns[k-1])`. -/
def rootAppExpr (k : IxCC.Src.KernelFront.Kernel) (rootC : IxCC.Src.CId)
    (ns : List Nat) : IxCC.Grounding.KExpr :=
  Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd rootC) [])
    (ns.map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr))

/-- Strong-model denotation agreement in an arbitrary set theory `(V : Type w) [SetTheory V]`. -/
def StrongModelDenotesEq (V : Type w) [Ix.Kernel.SetTheory V]
    (env : IxCC.Grounding.KEnv) (e₁ e₂ : IxCC.Grounding.KExpr) : Prop :=
  ∃ sm : Ix.Kernel.Cached.StrongModel V env,
    ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
      ∃ X, Ix.Kernel.Denotes sm.model.cval env φ ρ e₁ X ∧
        Ix.Kernel.Denotes sm.model.cval env φ ρ e₂ X

/-- Transparent alias for the unsegmented Multi-STARK circuit list over `plan` (`segmented = false`). -/
abbrev unsegStage2Circuits (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup extDegree : Nat)
    (romLayout : RomLayout) : List (CompiledCircuit GF) :=
  lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout

/-- Transparent alias for the trimmed unsegmented Multi-STARK ledger (`preamble = 0`). -/
noncomputable abbrev unsegStage2Ledger (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup extDegree : Nat)
    (romLayout : RomLayout) (root : Circuit.Message GF) (traces : List (CircuitTrace GF)) :
    List GF →₀ GF :=
  Finsupp.mapDomain Tiling.trimZeros
    ((List.zipWith circuitLedger
        (unsegStage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)
        traces).sum +
      Finsupp.single (Tiling.Bridge.encode callableId root) 1)

/-- Non-vanishing lookup denominator predicate for Stage-2 rational LogUp accumulators. -/
def LookupDenomsNonzero {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    (circuits : List (CompiledCircuit GF)) (traces : List (CircuitTrace GF))
    (hlen : traces.length = circuits.length) : Prop :=
  ∀ (i : Nat) (hi : i < circuits.length),
    let tr := traces[i]'(hlen ▸ hi)
    ∀ r < tr.height, ∀ l ∈ circuits[i].lookups,
      (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
        (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
        (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0

/-- Universal Stage-2 rational LogUp satisfaction over every extension field `K` and
non-degenerate verifier challenges `(β, γ)`. -/
def UniversalStage2LogUp (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup extDegree : Nat)
    (romLayout : RomLayout) (root : Circuit.Message GF) (traces : List (CircuitTrace GF)) : Prop :=
  ∀ {K : Type} [Field K] (embed : GF →+* K) (β γ : K),
    let circuits := unsegStage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout
    (hlen : traces.length = circuits.length) →
    LookupDenomsNonzero embed β γ circuits traces hlen →
    ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
      (∀ (i : Nat) (hi : i < circuits.length),
        CircuitStage2Satisfied embed β γ circuits[i] (traces[i]'(hlen ▸ hi))
          (acc i) (accInitial i) (accFinal i)) ∧
      ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ = 0

/-- Shared `checkMemo` trace-witness validity clause for unboxed `Nat` I/O. -/
def CheckMemoTraceValid (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap : Nat) (ns : List Nat) (n : Nat) (rom : WidthROM GF) (wires : List (WireValue GF))
    (output : WireValue GF) (root : Circuit.Message GF) (rows : List (Circuit.WeightedRow GF)) : Prop :=
  rom.Valid ∧
  DecodesValues compiled.specialized.program.enums wires
    (entryValues (ns.map fun (m : Nat) => (.field (m : GF) : SourceValue GF))) ∧
  output.decode compiled.specialized.program.enums = some (.field (n : GF)) ∧
  Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
  Depth.erase dcfg root =
    Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
  root.channel ∉ dcfg.names ∧
  rows.length ≤ rowCap ∧
  plan.checkMemo (Circuit.Erasure.rawROM rom) root rows = .ok ()

/-- **Circuit-Side `checkMemo` Acceptance Predicate for Unboxed `Nat` I/O (`CheckMemoAcceptsNat`)**. -/
def CheckMemoAcceptsNat (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap : Nat) (ns : List Nat) (n : Nat) : Prop :=
  ∃ rom wires output root rows,
    CheckMemoTraceValid compiled physical plan entry rowCap ns n rom wires output root rows

/-- **Relative-Budget `checkMemo` Acceptance Predicate (`CheckMemoAcceptsNatRelative`)**:
extends `CheckMemoAcceptsNat` with a ROM inline-depth bound `romValDepthBound ≤ romDepthCap`. -/
def CheckMemoAcceptsNatRelative (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap romDepthCap : Nat) (ns : List Nat) (n : Nat) : Prop :=
  ∃ rom wires output root rows,
    CheckMemoTraceValid compiled physical plan entry rowCap ns n rom wires output root rows ∧
    romValDepthBound (decodedTraceROM compiled rom) ≤ romDepthCap

/-- Shared root-wire / depth-erasure / context well-formedness clause for Multi-STARK predicates. -/
def RootWiresValid (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact) (callableId : String → Nat)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (ns : List Nat) (n : Nat) (wires : List (WireValue GF)) (output : WireValue GF)
    (root : Circuit.Message GF) : Prop :=
  DecodesValues compiled.specialized.program.enums wires
    (entryValues (ns.map fun (m : Nat) => (.field (m : GF) : SourceValue GF))) ∧
  output.decode compiled.specialized.program.enums = some (.field (n : GF)) ∧
  Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
  Depth.erase dcfg root =
    Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
  root.channel ∉ dcfg.names ∧
  Tiling.Bridge.Shaped.check (Depth.system dcfg physical.system)
    (Tiling.Grouped.allChips plan) callableId root Library.U32.Goldilocks.modulus = true ∧
  (Depth.system dcfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()

/-- Shared Stage-2 LogUp challenge non-degeneracy (`hden`, `hsep`, `hnonroot`) on ledger `L`. -/
def Stage2LedgerNonDeg {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    (L : List GF →₀ GF) : Prop :=
  (∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0) ∧
  (∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k → rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed)) ∧
  (let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
   Q ≠ 0 → Q.eval β ≠ 0)

/-- Shared Stage-1 fixed-table validity and chip-enable check for Multi-STARK predicates. -/
def Stage1TablesAndEnables (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (logBlowup : Nat) (traces : List (CircuitTrace GF)) : Prop :=
  FixedTablesValid source callableId (lowerFixedTables (F := GF) fixedMaps logBlowup)
    (tblTracesOf callableId plan fixedMaps logBlowup traces) ∧
  (∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)

/-- **Full Multi-STARK Stage-2 Acceptance Predicate (`MultiStarkStage2AcceptsNat`)**:
Stage-1 AIR + fixed tables + chip enables + universal Stage-2 rational LogUp satisfaction +
Goldilocks finite-capacity bounds. -/
def MultiStarkStage2AcceptsNat (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact) (callableId : String → Nat)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup extDegree : Nat)
    (romLayout : RomLayout) (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap : Nat) (ns : List Nat) (n : Nat) : Prop :=
  let circuits := unsegStage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout
  ∃ wires output root traces,
    RootWiresValid compiled physical callableId plan entry ns n wires output root ∧
    List.Forall₂ CircuitAirSatisfied circuits traces ∧
    Stage1TablesAndEnables callableId plan fixedMaps logBlowup traces ∧
    UniversalStage2LogUp callableId plan fixedMaps romWidths logBlowup extDegree romLayout root traces ∧
    totalRows (fnTracesOf callableId plan traces) ≤ rowCap ∧
    systemLookupBudget circuits traces < Library.U32.Goldilocks.modulus ∧
    List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces)

/-- **Concrete-Challenge Stage-2 Multi-STARK Acceptance Predicate (`MultiStarkStage2AcceptsNatAt`)**. -/
def MultiStarkStage2AcceptsNatAt (K : Type) [Field K] (embed : GF →+* K) (β γ : K)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (callableId : String → Nat) (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup extDegree : Nat)
    (romLayout : RomLayout) (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap : Nat) (ns : List Nat) (n : Nat) : Prop :=
  let circuits := unsegStage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout
  ∃ (wires : List (WireValue GF)) (output : WireValue GF) (root : Circuit.Message GF)
    (traces : List (CircuitTrace GF)) (airOk : List.Forall₂ CircuitAirSatisfied circuits traces)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
    RootWiresValid compiled physical callableId plan entry ns n wires output root ∧
    Stage1TablesAndEnables callableId plan fixedMaps logBlowup traces ∧
    (∀ (j : Nat) (hj : j < circuits.length),
      CircuitStage2Satisfied embed β γ circuits[j] (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j)) ∧
    ((List.range circuits.length).map fun j => accFinal j - accInitial j).sum +
      (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ = 0 ∧
    Stage2LedgerNonDeg embed β γ
      (unsegStage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout root traces) ∧
    totalRows (fnTracesOf callableId plan traces) ≤ rowCap ∧
    systemLookupBudget circuits traces < Library.U32.Goldilocks.modulus ∧
    List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces)

/-- **Segmented-Mode Concrete-Challenge Stage-2 Multi-STARK Acceptance Predicate**
(with `MEMSEG` preamble `memsegPreambleLedger`). -/
def MultiStarkStage2SegmentedAcceptsNatAt (K : Type) [Field K] (embed : GF →+* K) (β γ : K)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (callableId : String → Nat) (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup extDegree : Nat)
    (romLayout : RomLayout) (ivlsOf : Nat → List (Nat × Nat))
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap : Nat) (ns : List Nat) (n : Nat) : Prop :=
  let circuits := stage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout
  ∃ (wires : List (WireValue GF)) (output : WireValue GF) (root : Circuit.Message GF)
    (traces : List (CircuitTrace GF)) (airOk : List.Forall₂ CircuitAirSatisfied circuits traces)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
    RootWiresValid compiled physical callableId plan entry ns n wires output root ∧
    Stage1TablesAndEnables callableId plan fixedMaps logBlowup traces ∧
    (∀ (j : Nat) (hj : j < circuits.length),
      CircuitStage2Satisfied embed β γ circuits[j] (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j)) ∧
    ((List.range circuits.length).map fun j => accFinal j - accInitial j).sum +
      (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
      ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0 ∧
    Stage2LedgerNonDeg embed β γ
      (stage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree romLayout root ivlsOf traces) ∧
    totalRows (fnTracesOf callableId plan traces) ≤ rowCap ∧
    systemLookupBudget circuits traces < Library.U32.Goldilocks.modulus ∧
    List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces)

/-- Bundled primitive-linking configurations for `LinkPasses.certifiedLinkFns`. -/
structure LinkCfgs where
  cCfg : CompressionIntrinsics.CompressionConfig
  kCfg : KernelPrimLink.KernelPrimConfig
  bCfg : BytesPrimLink.BytesPrimConfig
  codCfg : CodecPrimLink.CodecPrimConfig
  contCfg : ContainerPrimLink.ContainerPrimConfig

/-- Bundled Squares 1–2 front-end grounding & canonical-shape hypotheses for a `Nat`-returning root. -/
structure Sq1ToSq2FrontHyps (k : IxCC.Src.KernelFront.Kernel)
    (cfg : IxCC.Recheck.Config) (P : IxCC.Src.Program) (c : IxCC.Recheck.Cert)
    (f : IxCC.Recheck.FrontFir) (g : FunId)
    (view : IxCC.Correct.View) (target : IxCC.Ixon.Address) (rootC : IxCC.Src.CId)
    (abi : IxCC.Correct.Abi) (shapes : IxCC.SrcShape.Cert) : Prop where
  hf : IxCC.Recheck.runFir cfg P c = .ok f
  hexp : f.fir.exports[0]? = some g
  hg : IxCC.Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi
  hnat : abi.result = .nat
  hroot : f.src.roots.head? = some (target, rootC)
  hrec : IxCC.Grounding.natRecBG k.acc.env = true
  hshape : checkShapeCanonNat f.src shapes 0 abi.arity = true

/-- Shared Squares 3–7 certified `BigNatLower` + `FirChainExact` + `certifiedLinkFns` +
`ModulesArtifact` + `Grouping.Plan` compiler & finite-resource hypotheses. -/
structure Sq3ToSq7BigNatCommonHyps
    (P0 P1 P2 P3 P4 : Program) (fuelPlan : FuelErase.FuelPlan) (minFuel : Nat)
    (isDead : CtorKey → Nat → Bool) (origOf : Array FunId) (g : FunId)
    (cert : ShapeCert) (sched : CircuitSchedule) (lpOrig lpRun : LoweredProgram)
    (bigPlan : BigNatPlan) (sOrig : Generic.Source GF) (lcfg : LinkCfgs) (boundFids : List FunId)
    (prepared : Modules.Prepared modProg) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id) (measures : Depth.Structural.Plan)
    (entryNm : String) (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap : Nat) (ns : List Nat) : Prop where
  hc : FirChainExact P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf
  hplan : fuelPlan.get? g = none
  hclock : evalCall P0 minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout
  certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true
  names : (Tiling.Grouped.circuitNames plan).Nodup
  hFind : prepared.find? entryNm = some entry
  hRes : entry.resolved.name = qualified (entryName 0)
  fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world
  dom : BigNatForwardDom P4 cert bigPlan
  lw : BigLoweredWorld P4 cert sched lpOrig bigPlan prepared.environment.source.world boundFids
  hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan)
  hne : bigPlan.isEmpty = false
  hexpOk : exportParamsOk P4 cert = true
  hretFieldNat : (retBigRep cert bigPlan (bigFast P4 cert) g).isFieldNat = true
  hOrigFree : checkSourcePtrEqFree sOrig = true
  hLinked : lpRun.program.functions =
    certifiedLinkFns lcfg.cCfg lcfg.kCfg lcfg.bCfg lcfg.codCfg lcfg.contCfg lpOrig.program.functions
  hComp : ∀ b ∈ lcfg.cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid
  hKern : ∀ b ∈ lcfg.kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid
  hBytes : ∀ b ∈ lcfg.bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid
  hCodec : ∀ b ∈ lcfg.codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid
  hCont : ∀ b ∈ lcfg.contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid
  hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids
  hBoundFwd : ∀ nm ∈ boundQualifiedNames boundFids,
    BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm
  hCap : ∀ w h', SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
    (ns.map fun (m : Nat) => (.field (m : GF) : SourceValue GF)) [] w h' → h'.length ≤ Fintype.card GF
  hexcl : ∀ rom : WireROM GF, Depth.ExactExclusive dcfg physical.system rom
  hdepthCap : ∀ w h',
    SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
      (ns.map fun (m : Nat) => (.field (m : GF) : SourceValue GF)) [] w h' →
    ∀ (encode : Nat → GF) {wires : List (WireValue GF)} {output : WireValue GF},
      DecodesValues compiled.circuit.system.enums wires
        (entryValues (ns.map fun (m : Nat) => (.field (m : GF) : SourceValue GF))) →
      output.decode compiled.circuit.system.enums = some (w.mapAddress encode) →
      Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
      let wrom := WidthROM.ofHeapEncode h' encode compiled.specialized.program.enums
      Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
      ∃ t : Circuit.Derivation physical.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
        Depth.maxSccHeight dcfg t ≤ 2 ^ dcfg.bits ∧ t.nodeCount ≤ rowCap
  hRowCapLe39 : rowCap ≤ 2 ^ 39

/-- Constant-budget (`B`) specialization of `Sq3ToSq7BigNatCommonHyps` for bidirectional
`checkMemo` and Stage-2 Multi-STARK equivalence. -/
structure Sq3ToSq7BigNatCheckMemoHyps
    (P0 P1 P2 P3 P4 : Program) (fuelPlan : FuelErase.FuelPlan) (minFuel : Nat)
    (isDead : CtorKey → Nat → Bool) (origOf : Array FunId) (g : FunId)
    (cert : ShapeCert) (sched : CircuitSchedule) (lpOrig lpRun : LoweredProgram)
    (bigPlan : BigNatPlan) (sOrig : Generic.Source GF) (lcfg : LinkCfgs)
    (bindings : List (FunId × String)) (prepared : Modules.Prepared modProg)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id) (measures : Depth.Structural.Plan)
    (entryNm : String) (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap B : Nat) (ns : List Nat) : Prop
  extends Sq3ToSq7BigNatCommonHyps P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf g cert sched
    lpOrig lpRun bigPlan sOrig lcfg (bindings.map Prod.fst) prepared compiled physical plan
    measures entryNm entry rowCap ns where
  hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B)
  hBoundBack : ∀ g' chip, (g', chip) ∈ bindings →
    BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g' chip B
  hfuel : groupedCircuitDepth compiled rowCap + B ≤ minFuel

/-- Relative-budget specialization of `Sq3ToSq7BigNatCommonHyps` (`BigBoundHookBelow` +
`BigPtrEqClockBudgetRelative`), composing with `GroundedClaim.grounded_bigNat_firChain_accepted_nat`. -/
structure Sq3ToSq7BigNatRelativeHyps
    (P0 P1 P2 P3 P4 : Program) (fuelPlan : FuelErase.FuelPlan) (minFuel : Nat)
    (isDead : CtorKey → Nat → Bool) (origOf : Array FunId) (g : FunId)
    (cert : ShapeCert) (sched : CircuitSchedule) (lpOrig lpRun : LoweredProgram)
    (bigPlan : BigNatPlan) (sOrig : Generic.Source GF) (lcfg : LinkCfgs) (boundFids : List FunId)
    (prepared : Modules.Prepared modProg) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id) (measures : Depth.Structural.Plan)
    (entryNm : String) (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap romDepthCap bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat) (ns : List Nat) : Prop
  extends Sq3ToSq7BigNatCommonHyps P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf g cert sched
    lpOrig lpRun bigPlan sOrig lcfg boundFids prepared compiled physical plan
    measures entryNm entry rowCap ns where
  hRomDepthCap : ∀ w h',
    SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
      (ns.map fun (m : Nat) => (.field (m : GF) : SourceValue GF)) [] w h' →
    ∀ encode : Nat → GF,
      romValDepthBound
        (decodedTraceROM compiled (WidthROM.ofHeapEncode h' encode compiled.specialized.program.enums)) ≤
        romDepthCap
  hDepthCap :
    groupedCallDepth rowCap compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth + 1 ≤ maxDepth
  hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack
  hBoundBack :
    BigBoundHookBelow P4 cert bigPlan prepared.environment.source.world boundFids
      (some (bindSlope, bindSlack)) maxDepth
  hfuel :
    (bindSlope + 1) * groupedCircuitDepth compiled rowCap +
      Nat.max bindSlack (ptrSlope * romDepthCap + ptrSlack) ≤ minFuel

/-- Bundled Stage-1 / Stage-2 Multi-STARK lowering configuration and finite-capacity hypotheses. -/
structure Sq7MultiStarkHyps (prepared : Modules.Prepared modProg)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (callableId : String → Nat) (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (logBlowup extDegree : Nat)
    (romLayout : RomLayout) (tblPreps : List (Nat → Nat → GF))
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (rowCap bound : Nat) (ns : List Nat) : Prop where
  idOk : ∀ x n, id x = .ok n → n = callableId x
  hdisj : PlanDisjoint plan
  enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true
  htblCover : FixedTablesCover (source := Depth.system dcfg physical.system)
    callableId fixedMaps logBlowup tblPreps
  small : Tiling.SmallCast GF bound
  hheapCap : ∀ w h', SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
    (ns.map fun (m : Nat) => (.field (m : GF) : SourceValue GF)) [] w h' → h'.length ≤ bound
  hndRom : romWidths.Nodup
  hromWidthsLt : ∀ w ∈ romWidths, w < bound
  hromWidthsMod : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus
  hmemWidth : ∀ c ∈ Tiling.Grouped.allChips plan,
    ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus
  hromWidthsCover : ∀ w h',
    SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
      (ns.map fun (m : Nat) => (.field (m : GF) : SourceValue GF)) [] w h' →
    ∀ e ∈ (WidthROM.ofHeapEncode h' (fun i : Nat => (i : GF))
      compiled.specialized.program.enums).entries, e.2.length ∈ romWidths
  hRowCapBatch : rowCap ≤ maxBatchRows
  hshapedRoot : ∀ r : Circuit.Message GF, r.channel = entry.resolved.name →
    (Depth.system dcfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) r = .ok () →
    Tiling.Bridge.Shaped.check (Depth.system dcfg physical.system)
      (Tiling.Grouped.allChips plan) callableId r Library.U32.Goldilocks.modulus = true
  hStage1Cap : ∀ r : Circuit.Message GF,
    (∃ traces, LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout r 0 traces) →
    ∃ traces,
      LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout r 0 traces ∧
      totalRows (fnTracesOf callableId plan traces) ≤ rowCap ∧
      systemLookupBudget
        (unsegStage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)
        traces < Library.U32.Goldilocks.modulus ∧
      List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ Library.U32.Goldilocks.modulus)
        romWidths (romTracesOf callableId plan fixedMaps logBlowup traces)

/-- Bundled forward-simulation and finite-resource hypotheses for `CompiledCert.TypedCert`
bidirectional theorems. -/
structure Sq3ToSq7TypedCertHyps
    {P : Program} {shapeCert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (tcert : CompiledCert.TypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      prepared 0) (retR : Rep) (ns : List Nat) : Prop where
  hret : lp.exportReps[0]? = some retR
  hfn : retR.isFieldNat = true
  fw : TypedForwardWorld P shapeCert sched lp
    prepared.environment.source.program.enum? prepared.environment.source.world
  hdom : TypedForwardDom P shapeCert
  hPtrFree : checkSourcePtrEqFree prepared.environment.source = true
  names : (Tiling.Grouped.circuitNames tcert.plan).Nodup
  hCap : ∀ w h', SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
    (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF)) [] w h' → h'.length ≤ Fintype.card GF
  hexcl : ∀ rom : WireROM GF, Depth.ExactExclusive tcert.dcfg tcert.physical.system rom
  hdepthCap : ∀ w h',
    SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
      (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF)) [] w h' →
    ∀ (encode : Nat → GF) {wires : List (WireValue GF)} {output : WireValue GF},
      DecodesValues tcert.compiled.circuit.system.enums wires
        (entryValues (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF))) →
      output.decode tcert.compiled.circuit.system.enums = some (w.mapAddress encode) →
      Circuit.Erasure.Signed tcert.compiled.circuit.system ⟨tcert.entry.resolved.name, wires, output⟩ →
      let wrom := WidthROM.ofHeapEncode h' encode tcert.compiled.specialized.program.enums
      Circuit.Derives tcert.physical.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message tcert.compiled.circuit.system ⟨tcert.entry.resolved.name, wires, output⟩) →
      ∃ t : Circuit.Derivation tcert.physical.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message tcert.compiled.circuit.system ⟨tcert.entry.resolved.name, wires, output⟩),
        Depth.maxSccHeight tcert.dcfg t ≤ 2 ^ tcert.dcfg.bits ∧ t.nodeCount ≤ 2 ^ 39

end TargetPredicates

/-! ## Core Internal Bridges -/

section InternalBridges

variable
  {k : IxCC.Src.KernelFront.Kernel} {cfg : IxCC.Recheck.Config}
  {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir} {g : FunId}
  {view : IxCC.Correct.View} {target : IxCC.Ixon.Address} {rootC : IxCC.Src.CId}
  {abi : IxCC.Correct.Abi} {shapes : IxCC.SrcShape.Cert}
  {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
  {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
  {cert : ShapeCert} {sched : CircuitSchedule}
  {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
  {sOrig : Generic.Source GF} {lcfg : LinkCfgs} {boundFids : List FunId}
  {modProg : Modules.Program GF} {prepared : Modules.Prepared modProg}
  {compiled : ModulesArtifact prepared} {physical : Physical.Prepared compiled.circuit.artifact}
  {dcfg : Depth.Config} {id : String → Except String Nat} {callableId : String → Nat}
  {plan : Grouping.Plan (Depth.system dcfg physical.system) id}
  {measures : Depth.Structural.Plan} {entryNm : String}
  {entry : Modules.Selection modProg prepared.environment.assembly.instances}
  {fixedMaps : List FixedMapMeta} {romWidths : List Nat}
  {logBlowup extDegree : Nat} {romLayout : RomLayout}
  {rowCap : Nat} {ns : List Nat} {n : Nat}

private theorem btvr_fieldNat_eq {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan} {fast : BigNatLower.FastRepEnv}
    {h : Heap F} {br : BigRep} {n : Nat} {w : SourceValue F}
    (hfn : br.isFieldNat = true) (hbtvr : BTVR P cert plan fast h br (.lit (.nat n)) w) :
    w = .field (n : F) := by
  cases br with
  | bigNat => simp [BigRep.isFieldNat] at hfn
  | base r =>
    cases r <;> simp [BigRep.isFieldNat, Rep.isFieldNat] at hfn
    all_goals cases hbtvr; rfl

private theorem tvr_fieldNat_eq {F : Type} [Field F]
    {P : Program} {cert : ShapeCert} {feat : TypedRep.Features}
    {h : Heap F} {r : Rep} {n : Nat} {w : SourceValue F}
    (hfn : r.isFieldNat = true) (htvr : TVR P cert feat h r (.lit (.nat n)) w) :
    w = .field (n : F) := by
  cases r <;> simp [Rep.isFieldNat] at hfn
  all_goals cases htvr; rfl

private theorem vals_of_natList (hns : ∀ m ∈ ns, m < natLimit) :
    (ns.map fun (m : Nat) => (m : GF)).map ZMod.val = ns := by
  induction ns with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨Claim.val_natCast_lt (hns a (List.mem_cons_self ..)),
      ih fun m hm => hns m (List.mem_cons_of_mem _ hm)⟩

private theorem decodesValues_fieldList {enums : Declarations} {wires : List (WireValue GF)}
    (hDec : DecodesValues enums wires
      (entryValues (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF)))) :
    DecodesValues enums wires (entryValues ((ns.map fun (x : Nat) => (x : GF)).map Value.field)) := by
  rw [List.map_map]; exact hDec

private theorem groupedCircuitDepth_mono (compiled : ModulesArtifact prepared) {r₁ r₂ : Nat}
    (hle : r₁ ≤ r₂) : groupedCircuitDepth compiled r₁ ≤ groupedCircuitDepth compiled r₂ := by
  unfold groupedCircuitDepth
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) _

private theorem heapValRel_fieldList {F : Type} [Field F] (h1 h2 : Heap F) (ns : List Nat) :
    List.Forall₂ (HeapValRel h1 h2)
      (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))
      (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F)) := by
  induction ns with
  | nil => exact .nil
  | cons m rest ih => exact .cons (.field (m : F)) ih

private theorem widthROM_ofHeapEncode_addr (heap : Heap GF) (encode : Nat → GF)
    (enums : Declarations) {e : GF × List GF}
    (he : e ∈ (WidthROM.ofHeapEncode heap encode enums).entries) :
    ∃ idx < heap.length, e.1 = encode idx := by
  obtain ⟨⟨a, w⟩, hw, rfl⟩ := List.mem_map.mp he
  obtain ⟨cell, hcell, hfm⟩ := List.mem_filterMap.mp hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hcell; dsimp only at hfm
  cases hEnc : (heap[i].mapAddress encode).encode enums with
  | none => rw [hEnc] at hfm; cases hfm
  | some w' =>
    rw [hEnc] at hfm; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfm
    exact ⟨i.val, i.isLt, hfm.1.symm⟩

private theorem checkContext_empty_of_checkContext {F : Type} [Field F] [DecidableEq F]
    {sys : Circuit.System F} {rom : WidthROM F} {root : Circuit.Message F}
    (hctx : sys.checkContext (Circuit.Erasure.rawROM rom) root = .ok ()) :
    sys.checkContext (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok () := by
  obtain ⟨hformed, hpub, _, hwf⟩ := Circuit.System.checkContext_iff.mp hctx
  exact Circuit.System.checkContext_iff.mpr
    ⟨hformed, hpub, Circuit.Erasure.rawROM_valid (fun _ h => by cases h), hwf⟩

private theorem depth_erase_channel {F : Type} (cfg : Depth.Config) (m : Circuit.Message F) :
    (Depth.erase cfg m).channel = m.channel := by
  unfold Depth.erase; split <;> rfl

private theorem entry_outside_cfg_names {F : Type} [Field F] [DecidableEq F]
    {src : Generic.Source F} {entries : List String} {specialized : Generic.Specialized src entries}
    (compiled : GenericArtifact specialized) (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg physical.system)
    {name : String} (hentry : name ∈ compiled.artifact.entries)
    {origChip : Circuit.Chip F} (hfound : compiled.artifact.system.findChip? name = some origChip) :
    name ∉ cfg.names := by
  have herased : (Circuit.Erasure.system compiled.artifact.system).findChip? name =
      some (Circuit.Erasure.chip compiled.artifact.system origChip) := by simp [hfound]
  have hfixed : Dedup.rename physical.merged.representatives name = name := by
    have h := congrArg Circuit.Message.channel
      (physical.merged.certificate.entry_fixed (root := ⟨name, [], ⟨.tuple [], []⟩⟩) hentry)
    simpa [Circuit.Message.rename] using h
  have hphys : physical.system.findChip? name =
      some ((Circuit.Erasure.chip compiled.artifact.system origChip).rename
        (Dedup.rename physical.merged.representatives)) := by
    have h := physical.merged.certificate.lookup name
    rw [hfixed, herased] at h; simpa [Physical.Prepared.system] using h
  have hmem := List.mem_of_find?_eq_some hphys
  have hname : ((Circuit.Erasure.chip compiled.artifact.system origChip).rename
      (Dedup.rename physical.merged.representatives)).name = name :=
    Circuit.System.findChip_name hphys
  rw [← hname]; exact facts.chipName _ hmem

/-- Lift a single-model kernel denotation equality through Square 1 and Square 2 to `Fir.run`. -/
private theorem src_to_fir_forward_of_denotes_nat {V : Type w} [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (hlen : ns.length = abi.arity)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (M : Ix.Kernel.Model V k.acc.env)
    {φ : Ix.Kernel.LevelParam → Nat} {ρ : Ix.Kernel.BVarIdx → V} {X : V}
    (hApp : Ix.Kernel.Denotes M.cval k.acc.env φ ρ (rootAppExpr k rootC ns) X)
    (hLit : Ix.Kernel.Denotes M.cval k.acc.env φ ρ (IxCC.Grounding.litE n) X) :
    ∃ kFir, IxCC.Fir.run f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) := by
  obtain ⟨root', res, hroot', -, -, hparams, hG, hRes⟩ := groundCheck_spec frontH.hg
  have hrr : root' = rootC := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans frontH.hroot))).2
  subst hrr
  cases res with
  | «enum» D =>
    obtain ⟨addrs, hresA, -⟩ := hRes
    have hnat := frontH.hnat; rw [hresA] at hnat; cases hnat
  | nat =>
    have harity : ns.length = IxCC.Correct.arityOf f.src root' := by
      rw [hlen]; simp [IxCC.Correct.Abi.arity, hparams]
    rw [← harity] at hG
    obtain ⟨kSrc, vSrc, hSrcRun, hRb⟩ :=
      IxCC.Grounding.src_forward_of_denotes_nat M hG.check hG.noCanon hG.litDefs hG.inst
        hG.headRegime hG.root (natBasis_of_grounded hG)
        (IxCC.Grounding.natRecStoredG_of_check frontH.hrec)
        (IxCC.Correct.foArgs_nats f.src (IxCC.Correct.keyMap k.rd) ns) hterm hApp hLit
    have hvEq : vSrc = .lit n := IxCC.Recheck.srcReadbackAll_eq_nat_iff.mp hRb
    subst hvEq
    have hroot0 : f.src.roots[0]? = some (target, root') := by
      rw [← List.head?_eq_getElem?]; exact frontH.hroot
    have hexact : IxCC.Recheck.ExactDeclaredFO f.src 0
        (ns.map fun m => (IxCC.Fir.Val.lit (.nat m))).length := by
      rw [List.length_map]; exact exactDeclaredFO_of_arity frontH.hroot harity
    obtain ⟨kFir, _, w, hFirRun, hvrW, hObsEq, _⟩ :=
      IxCC.Recheck.front_fir_structured_forward_vr frontH.hf hroot0 frontH.hexp
        (IxCC.Recheck.StructuredArgs.ofNats f ns) hexact hSrcRun
    have hoW : IxCC.Fir.obsV w = some (.nat n) := hObsEq.symm.trans (IxCC.Recheck.srcObs_lit f n)
    have hwEq : w = .lit (.nat n) := IxCC.Fir.Proof.vr_obsV_injective hvrW (.lit (.nat n)) hoW rfl
    subst hwEq; exact ⟨kFir, hFirRun⟩

/-- Under grounding and CBV termination, strong-model denotation agreement in a single set theory `V`
is equivalent to universal `IxCC.Correct.SameDenotation.{w}` across all models. -/
private theorem strongModelDenotesEq_iff_sameDenotation (V : Type w) [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (hlen : ns.length = abi.arity)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit)) :
    StrongModelDenotesEq V k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      IxCC.Correct.SameDenotation.{w} k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) := by
  constructor
  · intro ⟨sm, hden⟩
    obtain ⟨X, hApp, hLit⟩ := hden (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
    obtain ⟨kFir, hrun0⟩ := src_to_fir_forward_of_denotes_nat frontH hlen hterm sm.model hApp hLit
    exact GroundedClaim.grounded_fir_eval_nat_sameDenotation frontH.hf frontH.hexp frontH.hg
      frontH.hroot hlen (by simpa [IxCC.Fir.run_eq] using hrun0)
      (by rw [hlen]; exact frontH.hshape)
  · intro hSame
    obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
    exact ⟨sm, fun φ ρ => hSame V sm.model φ ρ⟩

/-- Shared Squares 1 → 6 forward simulation from `SameDenotation` to `ExactEvalFn` on the
linked `Modules.Prepared` source world. -/
private theorem sq1_to_sq6_forward_exact_bigNat (V : Type w) [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (comH : Sq3ToSq7BigNatCommonHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg boundFids prepared
      compiled physical plan measures entryNm entry rowCap ns)
    (hSame : IxCC.Correct.SameDenotation.{w} k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n)) :
    ∃ h', SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
      (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF)) [] (.field (n : GF)) h' := by
  obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
  obtain ⟨X, hApp, hLit⟩ := hSame V sm.model (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
  obtain ⟨kFir, hrun0⟩ := src_to_fir_forward_of_denotes_nat frontH hlen hterm sm.model hApp hLit
  have hcall0 : evalCall f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) := by
    simpa [IxCC.Fir.run_eq] using hrun0
  have hne0 : evalCall f.fir kFir g (ns.map fun m => .lit (.nat m)) ≠ .timeout := by
    rw [hcall0]; intro h; cases h
  have hmin : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) :=
    ((IxCC.Fir.evalCall_mono f.fir g (ns.map fun m => .lit (.nat m))).eq_of_ne_timeout
      hne0 comH.hclock).symm.trans hcall0
  have hcall4 : evalCall P4 minFuel g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) :=
    evalCall_firChain_fwd_lit comH.hc (Nat.le_refl minFuel) comH.hplan
      (List.mem_of_getElem? frontH.hexp) hmin
  have hexp4 : P4.exports[0]? = some g := by rw [comH.hc.exports_eq]; exact frontH.hexp
  have hrun4 : IxCC.Fir.run P4 minFuel g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) := by
    simpa [IxCC.Fir.run_eq] using hcall4
  obtain ⟨_, w1, h1', _, _, _, ev1, hbtvr1⟩ :=
    typed_entry_forward_sound_big fieldCompatible64_goldilocks comH.fw comH.dom comH.hstd
      comH.hne comH.hexpOk hexp4 hns hrun4
  obtain ⟨w2, h2', _, hRel, ev2Exact⟩ :=
    evalFn_certifiedLinkFns_forward_exact comH.hOrigFree comH.hLinked comH.hComp comH.hKern
      comH.hBytes comH.hCodec comH.hCont comH.hCompat comH.hBoundFwd
      (heapValRel_fieldList [] [] ns) ev1
  have hw2Eq : w2 = .field (n : GF) :=
    btvr_fieldNat_eq comH.hretFieldNat (Sq5Forward.BTVR.of_heapValRel hbtvr1 hRel)
  subst hw2Eq; exact ⟨h2', ev2Exact⟩

/-- Row-count-bounded variant of `Sq7Bridge.modulesArtifact_depth_grouped_checkMemo_complete_exact`
at an explicit injective heap address embedding `encode`, additionally returning `rows.length ≤ rowCap`
and empty-ROM `checkContext = .ok ()`. -/
private theorem modulesArtifact_depth_grouped_checkMemo_complete_exact_with_encode
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    {name : String} {args : List (SourceValue GF)} {value : SourceValue GF} {heap : Heap GF}
    (evaluated : prepared.ExactEvalFn name args value heap) (encode : Nat → GF)
    (hdistinct : ∀ i j, i < heap.length → j < heap.length → encode i = encode j → i = j)
    (hexcl : ∀ rom : WireROM GF, Depth.ExactExclusive dcfg physical.system rom)
    (hdepthCap : ∀ {entry : Modules.Selection modProg prepared.environment.assembly.instances},
      prepared.find? name = some entry →
      ∀ {wires : List (WireValue GF)} {output : WireValue GF},
        DecodesValues compiled.circuit.system.enums wires (entryValues args) →
        output.decode compiled.circuit.system.enums = some (value.mapAddress encode) →
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
        ∃ t : Circuit.Derivation physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
          Depth.maxSccHeight dcfg t ≤ 2 ^ dcfg.bits ∧ t.nodeCount ≤ rowCap) :
    ∃ entry, prepared.find? name = some entry ∧
      let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
      ∃ wires output liftedRoot rows,
        DecodesValues compiled.specialized.program.enums wires (entryValues args) ∧
        output.decode compiled.specialized.program.enums = some (value.mapAddress encode) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        Depth.erase dcfg liftedRoot =
          Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        liftedRoot.channel ∉ dcfg.names ∧
        rows.length ≤ rowCap ∧
        plan.checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok () ∧
        (Depth.system dcfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) liftedRoot = .ok () := by
  obtain ⟨entry, selected, wires, output, hdec, hout, hwromValid, hsigned, hderPhys, _, _⟩ :=
    compiled.physical_heap_complete_exact physical evaluated encode hdistinct
  obtain ⟨certified, _, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  have hfacts := Depth.Structural.certify_liftFacts certified.1
  have hentryMem : entry.resolved.name ∈ prepared.entries := Modules.Prepared.entry_mem selected
  obtain ⟨origChip, hfound⟩ :=
    Option.isSome_iff_exists.mp (compiled.circuit.valid.entry_chip hentryMem)
  have hentryArt : entry.resolved.name ∈ compiled.circuit.artifact.entries := by
    simpa only [compiled.circuit.valid.entries_eq] using hentryMem
  have hnotCfg : entry.resolved.name ∉ dcfg.names :=
    entry_outside_cfg_names compiled.circuit physical hfacts hentryArt hfound
  set wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
  obtain ⟨tree, hbudget, hnodes⟩ := hdepthCap selected hdec hout hsigned hderPhys
  have hexact := Depth.exactSlotsBalanced_of_exactExclusive hfacts
    (hexcl (Circuit.Erasure.rawROM wrom)) tree
  have hgap := Depth.gapBudget_of_maxSccHeight hfacts tree hbudget
  set d := Depth.sccHeight dcfg tree
  set liftedRoot :=
    Depth.liftMessage dcfg d
      (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
  let liftedTree := Depth.liftDerivation hfacts tree hgap hexact
  have hliftedCount : liftedTree.nodeCount = tree.nodeCount := by
    rw [Circuit.Derivation.nodeCount_eq_rows_length,
      Depth.liftDerivation_rows_length hfacts tree hgap hexact,
      ← Circuit.Derivation.nodeCount_eq_rows_length]
  have hctx := physical.depth_checkContext hfacts (root := ⟨entry.resolved.name, wires, output⟩)
    hwromValid hfound d
  obtain ⟨rows, hlenLe, _, hcheck⟩ := plan.checkMemo_complete_unit activated names hctx liftedTree
  have hrowsLe : rows.length ≤ rowCap := hlenLe.trans (hliftedCount.le.trans hnodes)
  have hEnums : compiled.circuit.system.enums = compiled.specialized.program.enums :=
    compiled.circuit.enums_eq
  rw [hEnums] at hdec hout
  refine ⟨entry, selected, wires, output, liftedRoot, rows,
    hdec, hout, hwromValid, hsigned, Depth.erase_liftMessage dcfg d _, ?_,
    hrowsLe, hcheck, checkContext_empty_of_checkContext hctx⟩
  simpa [liftedRoot, Depth.liftMessage_channel, Circuit.Erasure.message_channel] using hnotCfg

/-! ### Bivariate Rational Function Field `GF(γ)(β)` for Universal Stage-2 LogUp Extraction -/

private abbrev K0 : Type := FractionRing (_root_.Polynomial GF)
private abbrev K2 : Type := FractionRing (_root_.Polynomial K0)
private noncomputable def emb0 : GF →+* K0 := (algebraMap (_root_.Polynomial GF) K0).comp _root_.Polynomial.C
private noncomputable def emb1 : K0 →+* K2 := (algebraMap (_root_.Polynomial K0) K2).comp _root_.Polynomial.C
private noncomputable def emb2 : GF →+* K2 := emb1.comp emb0
private noncomputable def gamma0 : K0 := algebraMap (_root_.Polynomial GF) K0 _root_.Polynomial.X
private noncomputable def gamma2 : K2 := emb1 gamma0
private noncomputable def beta2 : K2 := algebraMap (_root_.Polynomial K0) K2 _root_.Polynomial.X

private theorem eval_map_C_eq_algebraMap {R : Type} [Field R] (p : _root_.Polynomial R) :
    (p.map ((algebraMap (_root_.Polynomial R) (FractionRing (_root_.Polynomial R))).comp
        _root_.Polynomial.C)).eval
      (algebraMap (_root_.Polynomial R) (FractionRing (_root_.Polynomial R)) _root_.Polynomial.X) =
    algebraMap (_root_.Polynomial R) (FractionRing (_root_.Polynomial R)) p := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q ihp ihq => simp [_root_.Polynomial.map_add, _root_.Polynomial.eval_add, ihp, ihq]
  | monomial n a =>
    rw [_root_.Polynomial.map_monomial, _root_.Polynomial.eval_monomial,
      ← _root_.Polynomial.C_mul_X_pow_eq_monomial]
    simp [map_mul, map_pow]

private theorem rlcEval_emb2_eq (xs : List GF) :
    rlcEval gamma2 (xs.map emb2) = emb1 (rlcEval gamma0 (xs.map emb0)) := by
  induction xs with
  | nil => simp [rlcEval]
  | cons a rest ih =>
    simp only [List.map_cons, rlcEval, List.foldr_cons]
    change rlcEval gamma2 (rest.map emb2) * gamma2 + emb2 a =
      emb1 (rlcEval gamma0 (rest.map emb0) * gamma0 + emb0 a)
    rw [ih, map_add, map_mul]; rfl

private theorem rlcPoly_map_emb0 (xs : List GF) :
    rlcPoly (xs.map emb0) = (rlcPoly xs).map emb0 := by
  induction xs with
  | nil => simp [rlcPoly]
  | cons a rest ih =>
    simp only [List.map_cons, rlcPoly, List.foldr_cons]
    change rlcPoly (rest.map emb0) * _root_.Polynomial.X + _root_.Polynomial.C (emb0 a) =
      _root_.Polynomial.map emb0 (rlcPoly rest * _root_.Polynomial.X + _root_.Polynomial.C a)
    rw [ih, _root_.Polynomial.map_add, _root_.Polynomial.map_mul,
      _root_.Polynomial.map_X, _root_.Polynomial.map_C]

private theorem fingerprint_beta2_ne_zero (args : List GF) :
    fingerprint beta2 gamma2 (args.map emb2) ≠ 0 := by
  rw [fingerprint_eq_add_rlc, rlcEval_emb2_eq]
  have hpoly : beta2 + emb1 (rlcEval gamma0 (args.map emb0)) =
      algebraMap (_root_.Polynomial K0) K2
        (_root_.Polynomial.X + _root_.Polynomial.C (rlcEval gamma0 (args.map emb0))) := by
    simp [beta2, emb1]
  rw [hpoly]; intro h0
  have hp0 : _root_.Polynomial.X + _root_.Polynomial.C (rlcEval gamma0 (args.map emb0)) = 0 :=
    IsFractionRing.injective (_root_.Polynomial K0) K2 (h0.trans (map_zero _).symm)
  have h1 : (_root_.Polynomial.X + _root_.Polynomial.C (rlcEval gamma0 (args.map emb0))).coeff 1 = 0 := by
    rw [hp0]; rfl
  simp at h1

private theorem rlcEval_gamma2_inj {k₁ k₂ : List GF}
    (ht₁ : Aiur.Tiling.trimZeros k₁ = k₁) (ht₂ : Aiur.Tiling.trimZeros k₂ = k₂)
    (heq : rlcEval gamma2 (k₁.map emb2) = rlcEval gamma2 (k₂.map emb2)) : k₁ = k₂ := by
  have hrlc : ∀ xs : List GF,
      rlcEval gamma2 (xs.map emb2) = emb1 (algebraMap (_root_.Polynomial GF) K0 (rlcPoly xs)) := by
    intro xs; rw [rlcEval_emb2_eq]; congr 1
    rw [← eval_rlcPoly, rlcPoly_map_emb0]; exact eval_map_C_eq_algebraMap (rlcPoly xs)
  rw [hrlc k₁, hrlc k₂] at heq
  have hpeq : rlcPoly k₁ = rlcPoly k₂ :=
    IsFractionRing.injective (_root_.Polynomial GF) K0
      (((IsFractionRing.injective (_root_.Polynomial K0) K2).comp _root_.Polynomial.C_injective) heq)
  rw [← ht₁, ← ht₂]
  exact Aiur.Tiling.Grouped.trimZeros_eq_iff.mpr fun i => by
    simpa [coeff_rlcPoly] using congrArg (fun p : _root_.Polynomial GF => p.coeff i) hpeq

private theorem trimZeros_mem_mapDomain_support {f : List GF →₀ GF} {k : List GF}
    (hk : k ∈ (Finsupp.mapDomain Aiur.Tiling.trimZeros f).support) :
    Aiur.Tiling.trimZeros k = k := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
  exact trimZeros_idemp x

private theorem logupClearedPoly_beta2_nonroot {S : Finset (List GF)} (L : List GF →₀ GF) :
    let Q := logupClearedPoly S (fun k => rlcEval gamma2 (k.map emb2)) (fun k => emb2 (L k))
    Q ≠ 0 → Q.eval beta2 ≠ 0 := by
  intro Q hQne h0
  let Q0 : _root_.Polynomial K0 :=
    logupClearedPoly S (fun k => rlcEval gamma0 (k.map emb0)) (fun k => emb0 (L k))
  have hQmap : Q = Q0.map emb1 := by
    dsimp only [Q, Q0, logupClearedPoly]; rw [_root_.Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_C, _root_.Polynomial.map_prod]; congr 1
    refine Finset.prod_congr rfl fun k' _ => ?_
    rw [_root_.Polynomial.map_add, _root_.Polynomial.map_X, _root_.Polynomial.map_C, rlcEval_emb2_eq k']
  have hQ0ne : Q0 ≠ 0 := fun hQ0 => hQne (by rw [hQmap, hQ0, _root_.Polynomial.map_zero])
  rw [hQmap] at h0
  have hev := eval_map_C_eq_algebraMap Q0
  change (Q0.map emb1).eval beta2 = algebraMap (_root_.Polynomial K0) K2 Q0 at hev
  rw [hev] at h0
  exact hQ0ne (IsFractionRing.injective (_root_.Polynomial K0) K2 (h0.trans (map_zero _).symm))

private theorem lookupDenomsNonzero_beta2
    (circuits : List (CompiledCircuit GF)) (traces : List (CircuitTrace GF))
    (hlen : traces.length = circuits.length) :
    LookupDenomsNonzero emb2 beta2 gamma2 circuits traces hlen := by
  intro i hi tr r _ l _
  unfold evalLookup; dsimp only
  have hmap' :
      (l.args.map fun a => emb2 (a.eval (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
        (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
        (if r + 1 < tr.height then 1 else 0))) =
      (l.args.map fun a => a.eval (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
        (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
        (if r + 1 < tr.height then 1 else 0)).map emb2 := by
    rw [List.map_map]; rfl
  change fingerprint beta2 gamma2 _ ≠ 0; rw [hmap']; exact fingerprint_beta2_ne_zero _

private theorem multistark_to_at_beta2
    (h : MultiStarkStage2AcceptsNat compiled physical callableId plan fixedMaps romWidths
      logBlowup extDegree romLayout entry rowCap ns n) :
    MultiStarkStage2AcceptsNatAt K2 emb2 beta2 gamma2 compiled physical callableId plan
      fixedMaps romWidths logBlowup extDegree romLayout entry rowCap ns n := by
  obtain ⟨wires, output, root, traces, hRoot, airOk, hTables, huniv, hrows, hbudget, hromCap⟩ := h
  obtain ⟨acc, accInitial, accFinal, hstage2, hclose⟩ :=
    huniv emb2 beta2 gamma2 airOk.length_eq.symm
      (lookupDenomsNonzero_beta2 _ traces airOk.length_eq.symm)
  exact ⟨wires, output, root, traces, airOk, acc, accInitial, accFinal, hRoot, hTables,
    hstage2, hclose,
    ⟨fun k _ => fingerprint_beta2_ne_zero k,
     fun k hk k' hk' hne heq => hne (rlcEval_gamma2_inj (trimZeros_mem_mapDomain_support hk')
       (trimZeros_mem_mapDomain_support hk) heq),
     logupClearedPoly_beta2_nonroot _⟩,
    hrows, hbudget, hromCap⟩

end InternalBridges

/-! ## Section 2: Flagship Bidirectional `checkMemo` Equivalence (Squares 1 ↔ 7/8) -/

section BidirectionalMain

variable
  {k : IxCC.Src.KernelFront.Kernel} {cfg : IxCC.Recheck.Config}
  {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir} {g : FunId}
  {view : IxCC.Correct.View} {target : IxCC.Ixon.Address} {rootC : IxCC.Src.CId}
  {abi : IxCC.Correct.Abi} {shapes : IxCC.SrcShape.Cert}
  {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
  {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
  {cert : ShapeCert} {sched : CircuitSchedule}
  {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
  {sOrig : Generic.Source GF} {lcfg : LinkCfgs}
  {bindings : List (FunId × String)} {boundFids : List FunId}
  {modProg : Modules.Program GF} {prepared : Modules.Prepared modProg}
  {dcfg : Depth.Config} {id : String → Except String Nat}
  {measures : Depth.Structural.Plan} {entryNm : String}
  {rowCap B bound romDepthCap bindSlope bindSlack ptrSlope ptrSlack maxDepth : Nat}
  {ns : List Nat} {n m : Nat} {t₁ t₂ : IxCC.Grounding.KExpr}

/-- Shared Squares 1 → 7 forward helper producing a `CheckMemoTraceValid` witness plus its
backing heap and address encoding. -/
private theorem sq1_to_sq7_forward_checkMemo_witness (V : Type w) [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (comH : Sq3ToSq7BigNatCommonHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg boundFids prepared
      compiled physical plan measures entryNm entry rowCap ns)
    (hSame : IxCC.Correct.SameDenotation.{w} k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n)) :
    ∃ h2' encode wires output liftedRoot rows,
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF)) [] (.field (n : GF)) h2' ∧
      CheckMemoTraceValid compiled physical plan entry rowCap ns n
        (WidthROM.ofHeapEncode h2' encode compiled.specialized.program.enums)
        wires output liftedRoot rows := by
  obtain ⟨h2', ev2Exact⟩ := sq1_to_sq6_forward_exact_bigNat V frontH hlen hns hterm comH hSame
  have hModEval : prepared.ExactEvalFn entryNm
      (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF)) (.field (n : GF)) h2' :=
    ⟨entry, comH.hFind, comH.hRes.symm ▸ ev2Exact⟩
  obtain ⟨encode, hdistinct⟩ :=
    Aiur.heap_address_embedding h2' (comH.hCap (.field (n : GF)) h2' ev2Exact)
  obtain ⟨entry', hFind', wires, output, liftedRoot, rows,
    hDec, hOut, hValid, hSigned, hErase, hNotCfg, hRowsLe, hCheck, _⟩ :=
    modulesArtifact_depth_grouped_checkMemo_complete_exact_with_encode compiled physical plan
      comH.certOK comH.names hModEval encode hdistinct comH.hexcl
      (fun {entry''} hFind'' {wires output} hDec hOut hSigned hDer => by
        cases Option.some.inj (hFind''.symm.trans comH.hFind)
        exact comH.hdepthCap (.field (n : GF)) h2' ev2Exact encode hDec hOut hSigned hDer)
  have hentryEq : entry' = entry := Option.some.inj (hFind'.symm.trans comH.hFind)
  rcases hentryEq.symm with rfl
  exact ⟨h2', encode, wires, output, liftedRoot, rows, ev2Exact,
    hValid, hDec, by simpa [Value.mapAddress] using hOut, hSigned, hErase, hNotCfg, hRowsLe, hCheck⟩

/-- **Flagship Bidirectional `Ix ↔ Formal Aiur checkMemo` Equivalence (Squares 1 ↔ 7/8,
arbitrary `(V : Type w) [Ix.Kernel.SetTheory V]`)**. -/
theorem ix_to_aiur_bidirectional_checkMemo (V : Type w) [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (backH : Sq3ToSq7BigNatCheckMemoHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg bindings prepared
      compiled physical plan measures entryNm entry rowCap B ns) :
    IxCC.Correct.SameDenotation.{w} k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      CheckMemoAcceptsNat compiled physical plan entry rowCap ns n := by
  constructor
  · intro hSame
    obtain ⟨h2', encode, wires, output, liftedRoot, rows, _, hTr⟩ :=
      sq1_to_sq7_forward_checkMemo_witness V frontH compiled physical plan entry hlen hns hterm
        backH.toSq3ToSq7BigNatCommonHyps hSame
    exact ⟨_, wires, output, liftedRoot, rows, hTr⟩
  · intro ⟨rom, wires, output, root, rows, hValid, hDec, hOut, hSigned, hErase, hNotCfg, hRowsLe, hCheck⟩
    obtain ⟨certified, bits, activated⟩ := Physical.Prepared.checkDepthPlan_sound backH.certOK
    obtain ⟨value, heap, ⟨entry', hFind', hevBnd⟩, hRep⟩ :=
      prepared.depth_grouped_activated_heap_sound_bounded_goldilocks compiled physical certified bits
        plan activated backH.hFind hValid hSigned hErase hNotCfg (hRowsLe.trans backH.hRowCapLe39)
        hCheck (decodesValues_fieldList hDec) hOut
    have hentryEq : entry' = entry := Option.some.inj (hFind'.symm.trans backH.hFind)
    rcases hentryEq.symm with rfl
    cases hRep; rw [backH.hRes] at hevBnd
    have hSameRaw :=
      grounded_bigNat_firChain_entry_bounded_sameDenotation.{w} frontH.hf backH.hc.toFirChain
        backH.lw backH.dom.core backH.hexpOk backH.hbud (fun _ => backH.hBoundBack)
        (fun h => absurd h (by rw [backH.hne]; decide)) frontH.hexp backH.hplan frontH.hg
        frontH.hroot (by simp [hlen]) (Backward.EvalFnN.ofEvalFnBounded hevBnd)
        ((Nat.add_le_add_right (groupedCircuitDepth_mono compiled hRowsLe) B).trans backH.hfuel)
        (by simpa [hlen] using frontH.hshape)
    rw [vals_of_natList hns, Claim.val_natCast_lt hn] at hSameRaw
    exact hSameRaw

/-- Strong-model form of `ix_to_aiur_bidirectional_checkMemo` for any `(V : Type w) [SetTheory V]`. -/
theorem ix_to_aiur_bidirectional_checkMemo_strongModel (V : Type w) [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (backH : Sq3ToSq7BigNatCheckMemoHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg bindings prepared
      compiled physical plan measures entryNm entry rowCap B ns) :
    StrongModelDenotesEq V k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      CheckMemoAcceptsNat compiled physical plan entry rowCap ns n :=
  (strongModelDenotesEq_iff_sameDenotation V frontH hlen hterm).trans
    (ix_to_aiur_bidirectional_checkMemo V frontH compiled physical plan entry hlen hns hn hterm backH)

/-- **Concrete `Ix.Kernel.VSet.{u}` Flagship Bidirectional `checkMemo` Equivalence**:
zero abstract `SetTheory` parameter under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem ix_to_aiur_bidirectional_checkMemo_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (backH : Sq3ToSq7BigNatCheckMemoHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg bindings prepared
      compiled physical plan measures entryNm entry rowCap B ns) :
    StrongModelDenotesEqVSet hΩ k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      CheckMemoAcceptsNat compiled physical plan entry rowCap ns n := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_bidirectional_checkMemo_strongModel Ix.Kernel.VSet.{u} frontH compiled physical
    plan entry hlen hns hn hterm backH

/-- **Relative-Budget Bidirectional `checkMemo` Equivalence (`Sq5BoundHookBelow` + `GroundedClaim`)**. -/
theorem ix_to_aiur_bidirectional_checkMemo_relative (V : Type w) [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (backH : Sq3ToSq7BigNatRelativeHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg boundFids prepared
      compiled physical plan measures entryNm entry rowCap romDepthCap bindSlope bindSlack
      ptrSlope ptrSlack maxDepth ns) :
    IxCC.Correct.SameDenotation.{w} k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      CheckMemoAcceptsNatRelative compiled physical plan entry rowCap romDepthCap ns n := by
  constructor
  · intro hSame
    obtain ⟨h2', encode, wires, output, liftedRoot, rows, ev2Exact, hTr⟩ :=
      sq1_to_sq7_forward_checkMemo_witness V frontH compiled physical plan entry hlen hns hterm
        backH.toSq3ToSq7BigNatCommonHyps hSame
    exact ⟨_, wires, output, liftedRoot, rows, hTr, backH.hRomDepthCap (.field (n : GF)) h2' ev2Exact encode⟩
  · intro ⟨rom, wires, output, root, rows,
      ⟨hValid, hDec, hOut, hSigned, hErase, hNotCfg, hRowsLe, hCheck⟩, hRomDepthLe⟩
    have hfuelRow :
        (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
          Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
          minFuel :=
      Nat.le_trans
        (Nat.add_le_add (Nat.mul_le_mul_left _ (groupedCircuitDepth_mono compiled hRowsLe))
          (max_le_max_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hRomDepthLe) _)))
        backH.hfuel
    have hSameRaw :=
      grounded_bigNat_firChain_accepted_nat_sameDenotation.{w} frontH.hf backH.hc.toFirChain
        prepared backH.lw backH.dom.core backH.hexpOk compiled physical plan backH.certOK
        backH.hFind backH.hRes frontH.hexp backH.hplan frontH.hg frontH.hroot hValid
        (by simp [hlen]) hSigned hErase hNotCfg hRowsLe backH.hRowCapLe39 backH.hDepthCap
        hCheck (decodesValues_fieldList hDec) hOut backH.hbud (fun _ => backH.hBoundBack)
        (fun h => absurd h (by rw [backH.hne]; decide)) hfuelRow
        (by simpa [hlen] using frontH.hshape)
    rw [vals_of_natList hns, Claim.val_natCast_lt hn] at hSameRaw
    exact hSameRaw

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_bidirectional_checkMemo_relative`. -/
theorem ix_to_aiur_bidirectional_checkMemo_relative_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (backH : Sq3ToSq7BigNatRelativeHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg boundFids prepared
      compiled physical plan measures entryNm entry rowCap romDepthCap bindSlope bindSlack
      ptrSlope ptrSlack maxDepth ns) :
    StrongModelDenotesEqVSet hΩ k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      CheckMemoAcceptsNatRelative compiled physical plan entry rowCap romDepthCap ns n := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact (strongModelDenotesEq_iff_sameDenotation Ix.Kernel.VSet.{u} frontH hlen hterm).trans
    (ix_to_aiur_bidirectional_checkMemo_relative Ix.Kernel.VSet.{u} frontH compiled physical
      plan entry hlen hns hn hterm backH)

/-- **Numerical `DefEq` Biconditional Corollary in `VSet.{u}`**:
whenever Ix's kernel establishes `DefEq k.acc.env 0 (rootAppExpr k rootC ns) (litE m)`,
an accepted `checkMemo` trace exists for `(ns, n)` **if and only if** `n = m`! -/
theorem ix_to_aiur_bidirectional_checkMemo_defEq_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (rootAppExpr k rootC ns) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (IxCC.Grounding.litE m) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0 (rootAppExpr k rootC ns) (IxCC.Grounding.litE m))
    (backH : Sq3ToSq7BigNatCheckMemoHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg bindings prepared
      compiled physical plan measures entryNm entry rowCap B ns) :
    CheckMemoAcceptsNat compiled physical plan entry rowCap ns n ↔ n = m := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hiff := ix_to_aiur_bidirectional_checkMemo_VSet hΩ frontH compiled physical plan entry
    hlen hns hn hterm backH
  obtain ⟨_, _, _, _, _, _, hG, _⟩ := groundCheck_spec frontH.hg
  have hN := natBasis_of_grounded hG
  have hR := IxCC.Grounding.natRecStoredG_of_check frontH.hrec
  constructor
  · intro hacc
    obtain ⟨sm, hden⟩ := hiff.mpr hacc
    obtain ⟨X₁, hApp₁, hLit₁⟩ :=
      IxCC.Grounding.defEq_denotes_exists sm
        (closedExpr_mkAppN_const_lits (IxCC.Correct.keyMap k.rd rootC) ns)
        ⟨rfl, rfl⟩ hi₁ hi₂ hde (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
    obtain ⟨X₂, hApp₂, hLit₂⟩ := hden (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
    have hX : X₂ = X₁ := Ix.Kernel.Denotes_functional hApp₂ hApp₁
    subst hX
    exact IxCC.Grounding.nat_denotes_inj sm.model hN hR hLit₂ hLit₁
  · intro rfl
    obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} k.acc
    exact hiff.mp ⟨sm, fun φ ρ =>
      IxCC.Grounding.defEq_denotes_exists sm
        (closedExpr_mkAppN_const_lits (IxCC.Correct.keyMap k.rd rootC) ns)
        ⟨rfl, rfl⟩ hi₁ hi₂ hde φ ρ⟩

/-! ## Section 3: Flagship Bidirectional Stage-2 Multi-STARK Equivalence (Squares 1 ↔ 7/8) -/

/-- Shared backward soundness helper from `MultiStarkStage2AcceptsNatAt K embed β γ` to
`IxCC.Correct.SameDenotation`. -/
private theorem sameDenotation_of_multistark_at
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (callableId : String → Nat) (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout) (tblPreps : List (Nat → Nat → GF))
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (backH : Sq3ToSq7BigNatCheckMemoHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg bindings prepared
      compiled physical plan measures entryNm entry rowCap B ns)
    (msH : Sq7MultiStarkHyps prepared compiled physical callableId plan fixedMaps romWidths
      logBlowup extDegree romLayout tblPreps entry rowCap bound ns)
    (hMS : MultiStarkStage2AcceptsNatAt K embed β γ compiled physical callableId plan fixedMaps
      romWidths logBlowup extDegree romLayout entry rowCap ns n) :
    IxCC.Correct.SameDenotation.{w} k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) := by
  obtain ⟨wires, output, root, traces, airOk, acc, accInitial, accFinal,
    ⟨hDec, hOut, hSigned, hErase, hNotCfg, hShaped, hctxEmpty⟩,
    ⟨fixedValid, enablesOk⟩, hstage2, hclose, ⟨hden, hsep, hnonroot⟩,
    hRowsLe, hBudget, hRomCap⟩ := hMS
  obtain ⟨_, value, heap, hevBnd, hRep⟩ :=
    lowerFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks embed β γ
      prepared compiled physical plan backH.certOK backH.hFind hSigned hErase hNotCfg
      (decodesValues_fieldList hDec) hOut
      callableId msH.idOk backH.names fixedMaps romWidths msH.hndRom logBlowup extDegree
      romLayout traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden
      hsep hnonroot (hRowsLe.trans msH.hRowCapBatch) hBudget hRomCap msH.hromWidthsMod
      msH.hmemWidth hShaped hctxEmpty
  cases hRep; rw [backH.hRes] at hevBnd
  have hSameRaw :=
    grounded_bigNat_firChain_entry_bounded_sameDenotation.{w} frontH.hf backH.hc.toFirChain
      backH.lw backH.dom.core backH.hexpOk backH.hbud (fun _ => backH.hBoundBack)
      (fun h => absurd h (by rw [backH.hne]; decide)) frontH.hexp backH.hplan frontH.hg
      frontH.hroot (by simp [hlen]) (Backward.EvalFnN.ofEvalFnBounded hevBnd)
      ((Nat.add_le_add_right (groupedCircuitDepth_mono compiled hRowsLe) B).trans backH.hfuel)
      (by simpa [hlen] using frontH.hshape)
  rw [vals_of_natList hns, Claim.val_natCast_lt hn] at hSameRaw
  exact hSameRaw

/-- **Flagship Bidirectional `Ix ↔ Stage-2 Multi-STARK` Equivalence (Squares 1 ↔ 7/8,
arbitrary `(V : Type w) [Ix.Kernel.SetTheory V]`)**. -/
theorem ix_to_aiur_bidirectional_multistark (V : Type w) [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (callableId : String → Nat) (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout) (tblPreps : List (Nat → Nat → GF))
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (backH : Sq3ToSq7BigNatCheckMemoHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg bindings prepared
      compiled physical plan measures entryNm entry rowCap B ns)
    (msH : Sq7MultiStarkHyps prepared compiled physical callableId plan fixedMaps romWidths
      logBlowup extDegree romLayout tblPreps entry rowCap bound ns) :
    IxCC.Correct.SameDenotation.{w} k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      MultiStarkStage2AcceptsNat compiled physical callableId plan fixedMaps romWidths
        logBlowup extDegree romLayout entry rowCap ns n := by
  constructor
  · intro hSame
    obtain ⟨h2', ev2Exact⟩ :=
      sq1_to_sq6_forward_exact_bigNat V frontH hlen hns hterm backH.toSq3ToSq7BigNatCommonHyps hSame
    have hModEval : prepared.ExactEvalFn entryNm
        (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF)) (.field (n : GF)) h2' :=
      ⟨entry, backH.hFind, backH.hRes.symm ▸ ev2Exact⟩
    have hheapLe : h2'.length ≤ bound := msH.hheapCap (.field (n : GF)) h2' ev2Exact
    have hdistinct : ∀ i j, i < h2'.length → j < h2'.length → (i : GF) = (j : GF) → i = j :=
      fun i j hi hj heq =>
        msH.small.inj (Nat.lt_of_lt_of_le hi hheapLe) (Nat.lt_of_lt_of_le hj hheapLe) heq
    obtain ⟨entry', hFind', wires, output, liftedRoot, wrows,
      hDec, hOut, hValid, hSigned, hErase, hNotCfg, _, hCheck, hctxEmpty⟩ :=
      modulesArtifact_depth_grouped_checkMemo_complete_exact_with_encode compiled physical plan
        backH.certOK backH.names hModEval (fun i : Nat => (i : GF)) hdistinct
        backH.hexcl
        (fun {entry''} hFind'' {wires output} hDec hOut hSigned hDer => by
          cases Option.some.inj (hFind''.symm.trans backH.hFind)
          exact backH.hdepthCap (.field (n : GF)) h2' ev2Exact (fun i : Nat => (i : GF))
            hDec hOut hSigned hDer)
    have hentryEq : entry' = entry := Option.some.inj (hFind'.symm.trans backH.hFind)
    rcases hentryEq.symm with rfl
    obtain ⟨traces₀, hSat₀, _, _⟩ :=
      checkMemo_implies_lowerFullSystem_satisfied callableId msH.idOk plan backH.names msH.hdisj
        msH.enablesOk fixedMaps romWidths logBlowup extDegree romLayout tblPreps msH.htblCover
        hValid msH.hndRom msH.small msH.hromWidthsLt
        (msH.hromWidthsCover (.field (n : GF)) h2' ev2Exact) h2'.length hheapLe
        (fun e he => widthROM_ofHeapEncode_addr h2' (fun i : Nat => (i : GF))
          compiled.specialized.program.enums he)
        hCheck
    obtain ⟨traces, hSat, hRowsLe, hBudget, hRomCap⟩ := msH.hStage1Cap liftedRoot ⟨traces₀, hSat₀⟩
    have hchan : liftedRoot.channel = entry.resolved.name := by
      have hch := congrArg Circuit.Message.channel hErase
      simpa [depth_erase_channel, Circuit.Erasure.message_channel] using hch
    have huniv : UniversalStage2LogUp callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout liftedRoot traces := by
      intro K _ embed β γ circuits hlenTr hdenTr
      obtain ⟨acc, accInitial, accFinal, hstage2, hclose⟩ :=
        trimmed_balance_implies_stage2 embed β γ circuits traces
          (Tiling.Bridge.encode callableId liftedRoot) 0 hlenTr hSat.logupBalanced hdenTr
      exact ⟨acc, accInitial, accFinal, hstage2, by simpa [ledgerLogUpSum_zero] using hclose⟩
    exact ⟨wires, output, liftedRoot, traces,
      ⟨hDec, by simpa [Value.mapAddress] using hOut, hSigned, hErase, hNotCfg,
       msH.hshapedRoot liftedRoot hchan hctxEmpty, hctxEmpty⟩,
      hSat.airOk, ⟨hSat.fixedValid, hSat.enablesOk⟩, huniv, hRowsLe, hBudget, hRomCap⟩
  · intro hMS
    exact sameDenotation_of_multistark_at emb2 beta2 gamma2 frontH compiled physical callableId
      plan entry fixedMaps romWidths logBlowup extDegree romLayout tblPreps hlen hns hn
      backH msH (multistark_to_at_beta2 hMS)

/-- **Concrete `Ix.Kernel.VSet.{u}` Flagship Bidirectional Stage-2 Multi-STARK Equivalence**. -/
theorem ix_to_aiur_bidirectional_multistark_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (callableId : String → Nat) (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout) (tblPreps : List (Nat → Nat → GF))
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (backH : Sq3ToSq7BigNatCheckMemoHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg bindings prepared
      compiled physical plan measures entryNm entry rowCap B ns)
    (msH : Sq7MultiStarkHyps prepared compiled physical callableId plan fixedMaps romWidths
      logBlowup extDegree romLayout tblPreps entry rowCap bound ns) :
    StrongModelDenotesEqVSet hΩ k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      MultiStarkStage2AcceptsNat compiled physical callableId plan fixedMaps romWidths
        logBlowup extDegree romLayout entry rowCap ns n := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact (strongModelDenotesEq_iff_sameDenotation Ix.Kernel.VSet.{u} frontH hlen hterm).trans
    (ix_to_aiur_bidirectional_multistark Ix.Kernel.VSet.{u} frontH compiled physical callableId
      plan entry fixedMaps romWidths logBlowup extDegree romLayout tblPreps
      hlen hns hn hterm backH msH)

/-- **Concrete Fixed-Challenge Stage-2 Multi-STARK Bidirectional Equivalence (`VSet.{u}`)**:
for any concrete extension field `K`, embedding `embed : GF →+* K`, and challenges `(β, γ)`
avoiding trace lookup denominators. -/
theorem ix_to_aiur_bidirectional_multistark_at_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (K : Type) [Field K] (embed : GF →+* K) (β γ : K)
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (callableId : String → Nat) (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout) (tblPreps : List (Nat → Nat → GF))
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (backH : Sq3ToSq7BigNatCheckMemoHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg bindings prepared
      compiled physical plan measures entryNm entry rowCap B ns)
    (msH : Sq7MultiStarkHyps prepared compiled physical callableId plan fixedMaps romWidths
      logBlowup extDegree romLayout tblPreps entry rowCap bound ns)
    (hNonDeg : ∀ (traces : List (CircuitTrace GF))
      (hlenTr : traces.length =
        (unsegStage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout).length),
      LookupDenomsNonzero embed β γ
        (unsegStage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)
        traces hlenTr) :
    StrongModelDenotesEqVSet hΩ k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      MultiStarkStage2AcceptsNatAt K embed β γ compiled physical callableId plan fixedMaps
        romWidths logBlowup extDegree romLayout entry rowCap ns n := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hiff := ix_to_aiur_bidirectional_multistark_VSet hΩ frontH compiled physical callableId
    plan entry fixedMaps romWidths logBlowup extDegree romLayout tblPreps
    hlen hns hn hterm backH msH
  constructor
  · intro hDen
    obtain ⟨wires, output, root, traces, hRoot, airOk, hTables, huniv,
      hRowsLe, hBudget, hRomCap⟩ := hiff.mp hDen
    obtain ⟨acc2, accInit2, accFin2, hstage2_2, hclose2⟩ :=
      huniv emb2 beta2 gamma2 airOk.length_eq.symm
        (lookupDenomsNonzero_beta2 _ traces airOk.length_eq.symm)
    have hsum0 := batch_stage2_logup_eq_trimmed_sum emb2 beta2 gamma2
      (unsegStage2Circuits callableId plan fixedMaps romWidths logBlowup extDegree romLayout)
      traces acc2 accInit2 accFin2 (Tiling.Bridge.encode callableId root) 0
      airOk.length_eq.symm hstage2_2 (by simpa [ledgerLogUpSum_zero] using hclose2)
    simp only [add_zero] at hsum0
    have hbal : unsegStage2Ledger callableId plan fixedMaps romWidths logBlowup extDegree
        romLayout root traces = 0 :=
      trimmed_ledger_zero_of_logup_sum emb2 beta2 gamma2 _
        (fun x _ => fingerprint_beta2_ne_zero x)
        (fun x hx y hy hne heq => hne (rlcEval_gamma2_inj (trimZeros_mem_mapDomain_support hy)
          (trimZeros_mem_mapDomain_support hx) heq))
        (logupClearedPoly_beta2_nonroot _) hsum0
    obtain ⟨acc, accInitial, accFinal, hstage2, hclose⟩ :=
      huniv embed β γ airOk.length_eq.symm (hNonDeg traces airOk.length_eq.symm)
    refine ⟨wires, output, root, traces, airOk, acc, accInitial, accFinal, hRoot, hTables,
      hstage2, hclose, ?_, hRowsLe, hBudget, hRomCap⟩
    refine ⟨by simp [hbal], by simp [hbal], ?_⟩
    dsimp only; intro hQne; exfalso; apply hQne; simp [hbal, logupClearedPoly]
  · intro hMS
    exact (strongModelDenotesEq_iff_sameDenotation Ix.Kernel.VSet.{u} frontH hlen hterm).mpr
      (sameDenotation_of_multistark_at embed β γ frontH compiled physical callableId plan entry
        fixedMaps romWidths logBlowup extDegree romLayout tblPreps hlen hns hn backH msH hMS)

/-- **Segmented Stage-2 Multi-STARK Soundness Bridge in `VSet.{u}`**:
composes `GroundedClaim.grounded_bigNat_firChain_stage2_goldilocks_VSet` with `MEMSEG` preamble. -/
theorem ix_to_aiur_multistark_segmented_implies_denotes_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {env : IxCC.Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {rcfg : IxCC.Recheck.Config} {inp : IxCC.Recheck.Input} {rc : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir}
    (hacc : IxCC.Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : IxCC.Recheck.checkCanonicalRelevance rcfg inp rc.table rc.relevance = true)
    (frontH : Sq1ToSq2FrontHyps inp.kernel rcfg inp.program rc front g view target rootC abi shapes)
    (hc : FirChain front.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (prepared : Modules.Prepared modProg)
    (lw : BigLoweredWorld P4 cert sched lpOrig bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true) (hexpOk : exportParamsOk P4 cert = true)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (selected : prepared.find? entryNm = some entry)
    (hname : entry.resolved.name = qualified (entryName 0)) (hplan : fuelPlan.get? g = none)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout) (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hRowCapBatch : rowCap ≤ maxBatchRows)
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g' chip, (g', chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g' chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : groupedCircuitDepth compiled rowCap + B ≤ minFuel)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hMS : MultiStarkStage2SegmentedAcceptsNatAt K embed β γ compiled physical callableId plan
      fixedMaps romWidths logBlowup extDegree romLayout ivlsOf entry rowCap ns n) :
    GroundedFrontWitness.{u + 1} env limits rcfg inp rc front ∧
      IxCC.Correct.keyOf inp.kernel.acc target = some (IxCC.Correct.keyMap inp.kernel.rd rootC) ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env (rootAppExpr inp.kernel rootC ns)
        (IxCC.Grounding.litE n) := by
  obtain ⟨wires, output, root, traces, airOk, acc, accInitial, accFinal,
    ⟨hDec, hOut, hSigned, hErase, hNotCfg, hShaped, hctxEmpty⟩,
    ⟨fixedValid, enablesOk⟩, hstage2, hclose, ⟨hden, hsep, hnonroot⟩,
    hRowsLe, hBudget, hRomCnt⟩ := hMS
  obtain ⟨_, hwit, hkey, hdenVSet⟩ :=
    grounded_bigNat_firChain_stage2_goldilocks_VSet hΩ embed β γ hacc hrd hcanonRel frontH.hf
      hc prepared lw hbc hexpOk compiled physical plan certOK selected hname frontH.hexp hplan
      frontH.hg frontH.hroot (by simp [hlen]) hSigned hErase hNotCfg
      (decodesValues_fieldList hDec) hOut
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj
      traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden hsep hnonroot
      (hRowsLe.trans hRowCapBatch) hBudget hRomCnt hromWidths hmemWidth hShaped hctxEmpty
      hbud hBound hEmpty
      ((Nat.add_le_add_right (groupedCircuitDepth_mono compiled hRowsLe) B).trans hfuel)
      (by simpa [hlen] using frontH.hshape)
  rw [vals_of_natList hns, Claim.val_natCast_lt hn] at hdenVSet
  exact ⟨hwit, hkey, hdenVSet⟩

/-- **Direct Circuit ↔ Multi-STARK Equivalence (`CheckMemoAcceptsNat ↔ MultiStarkStage2AcceptsNat`)**. -/
theorem ix_to_aiur_checkMemo_iff_multistark (V : Type w) [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (callableId : String → Nat) (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout) (tblPreps : List (Nat → Nat → GF))
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit))
    (backH : Sq3ToSq7BigNatCheckMemoHyps f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf g
      cert sched lpOrig lpRun bigPlan sOrig lcfg bindings prepared
      compiled physical plan measures entryNm entry rowCap B ns)
    (msH : Sq7MultiStarkHyps prepared compiled physical callableId plan fixedMaps romWidths
      logBlowup extDegree romLayout tblPreps entry rowCap bound ns) :
    CheckMemoAcceptsNat compiled physical plan entry rowCap ns n ↔
      MultiStarkStage2AcceptsNat compiled physical callableId plan fixedMaps romWidths
        logBlowup extDegree romLayout entry rowCap ns n :=
  (ix_to_aiur_bidirectional_checkMemo V frontH compiled physical plan entry
    hlen hns hn hterm backH).symm.trans
    (ix_to_aiur_bidirectional_multistark V frontH compiled physical callableId plan entry
      fixedMaps romWidths logBlowup extDegree romLayout tblPreps hlen hns hn hterm backH msH)

end BidirectionalMain

/-! ## Section 4: Bidirectional `CompiledCert.TypedCert` & `VerifiedTypedCert` Corollaries -/

section BidirectionalTypedCert

variable
  {k : IxCC.Src.KernelFront.Kernel} {cfg : IxCC.Recheck.Config}
  {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert} {f : IxCC.Recheck.FrontFir} {g : FunId}
  {view : IxCC.Correct.View} {target : IxCC.Ixon.Address} {rootC : IxCC.Src.CId}
  {abi : IxCC.Correct.Abi} {shapes : IxCC.SrcShape.Cert}
  {shapeCert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
  {modProg : Modules.Program GF} {prepared : Modules.Prepared modProg}
  {retR : Rep} {ns : List Nat} {n : Nat}

/-- **Bidirectional `Ix ↔ CompiledCert.TypedCert` Equivalence (arbitrary `(V : Type w) [SetTheory V]`)**. -/
theorem ix_to_aiur_bidirectional_typedCert (V : Type w) [Ix.Kernel.SetTheory V]
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (tcert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (tH : Sq3ToSq7TypedCertHyps tcert retR ns)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit)) :
    IxCC.Correct.SameDenotation.{w} k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      CheckMemoAcceptsNat tcert.compiled tcert.physical tcert.plan tcert.entry (2 ^ 39) ns n := by
  constructor
  · intro hSame
    obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
    obtain ⟨X, hApp, hLit⟩ := hSame V sm.model (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
    obtain ⟨kFir, hrun0⟩ := src_to_fir_forward_of_denotes_nat frontH hlen hterm sm.model hApp hLit
    obtain ⟨_, w, h', hrepEq, _, ev, htvr⟩ :=
      typed_entry_forward_sound_of_dom fieldCompatible64_goldilocks tH.fw tH.hdom frontH.hexp hns hrun0
    have hretEq : TypedRep.repOf f.fir shapeCert (scanFeatures f.fir) (shapeCert.fn g).ret = retR :=
      Option.some.inj (hrepEq.symm.trans tH.hret)
    rw [hretEq] at htvr
    have hwEq : w = .field (n : GF) := tvr_fieldNat_eq tH.hfn htvr
    subst hwEq
    have evExact :
        SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
          (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF)) [] (.field (n : GF)) h' :=
      exactEvalFn_of_evalFn_checkSourcePtrEqFree tH.hPtrFree ev
    have hModEval : prepared.ExactEvalFn tcert.external
        (ns.map fun (x : Nat) => (.field (x : GF) : SourceValue GF)) (.field (n : GF)) h' :=
      ⟨tcert.entry, tcert.selected, tcert.entryNameEq.symm ▸ evExact⟩
    obtain ⟨encode, hdistinct⟩ :=
      Aiur.heap_address_embedding h' (tH.hCap (.field (n : GF)) h' evExact)
    obtain ⟨entry', hFind', wires, output, liftedRoot, rows,
      hDec, hOut, hValid, hSigned, hErase, hNotCfg, hRowsLe, hCheck, _⟩ :=
      modulesArtifact_depth_grouped_checkMemo_complete_exact_with_encode tcert.compiled tcert.physical
        tcert.plan tcert.depthPlanOk tH.names hModEval encode hdistinct tH.hexcl
        (fun {entry''} hFind'' {wires output} hDec hOut hSigned hDer => by
          cases Option.some.inj (hFind''.symm.trans tcert.selected)
          exact tH.hdepthCap (.field (n : GF)) h' evExact encode hDec hOut hSigned hDer)
    have hentryEq : entry' = tcert.entry := Option.some.inj (hFind'.symm.trans tcert.selected)
    rcases hentryEq.symm with rfl
    exact ⟨WidthROM.ofHeapEncode h' encode tcert.compiled.specialized.program.enums,
      wires, output, liftedRoot, rows, hValid, hDec,
      by simpa [Value.mapAddress] using hOut, hSigned, hErase, hNotCfg, hRowsLe, hCheck⟩
  · intro ⟨rom, wires, output, root, rows, hValid, hDec, hOut, hSigned, hErase, hNotCfg, hRowsLe, hCheck⟩
    have hSameRaw :=
      grounded_typedCert_accepted_nat_sameDenotation.{w} frontH.hf tcert frontH.hexp tH.hret tH.hfn
        frontH.hg frontH.hroot (by simp [hlen]) hValid hSigned hErase hNotCfg hRowsLe hCheck
        (decodesValues_fieldList hDec) hOut (by simpa [hlen] using frontH.hshape)
    rw [vals_of_natList hns, Claim.val_natCast_lt hn] at hSameRaw
    exact hSameRaw

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_bidirectional_typedCert`. -/
theorem ix_to_aiur_bidirectional_typedCert_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (frontH : Sq1ToSq2FrontHyps k cfg P c f g view target rootC abi shapes)
    (tcert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (tH : Sq3ToSq7TypedCertHyps tcert retR ns)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit)) :
    StrongModelDenotesEqVSet hΩ k.acc.env (rootAppExpr k rootC ns) (IxCC.Grounding.litE n) ↔
      CheckMemoAcceptsNat tcert.compiled tcert.physical tcert.plan tcert.entry (2 ^ 39) ns n := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact (strongModelDenotesEq_iff_sameDenotation Ix.Kernel.VSet.{u} frontH hlen hterm).trans
    (ix_to_aiur_bidirectional_typedCert Ix.Kernel.VSet.{u} frontH tcert tH hlen hns hn hterm)

/-- **Flagship Bidirectional `CompiledCert.TypedCert` Artifact-Bound Equivalence in `VSet.{u}`**:
combines `S8-05` `CompiledCert.ArtifactBytesValid` (canonical `encodeCheckedPlan` /
`encodeCheckedExecution` serialization binding) + pure-Lean BLAKE3 digest pin,
`GroundedFrontWitness`, target key agreement, and the exact `↔` equivalence between Ix kernel
denotation in `VSet.{u}` and `checkMemo` acceptance. -/
theorem ix_to_aiur_bidirectional_typedCert_artifact_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : IxCC.Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits} {inp : IxCC.Recheck.Input}
    (hacc : IxCC.Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (frontH : Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes)
    (tcert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (tH : Sq3ToSq7TypedCertHyps tcert retR ns)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit)) :
    CompiledCert.ArtifactBytesValid tcert.compiled tcert.physical tcert.dcfg tcert.measures
        tcert.plan tcert.artifactKind tcert.artifactBytes ∧
      tcert.artifactDigest = IxCC.Ixon.Address.blake3Pure tcert.artifactBytes ∧
      GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      IxCC.Correct.keyOf inp.kernel.acc target = some (IxCC.Correct.keyMap inp.kernel.rd rootC) ∧
      (StrongModelDenotesEqVSet hΩ inp.kernel.acc.env (rootAppExpr inp.kernel rootC ns)
          (IxCC.Grounding.litE n) ↔
        CheckMemoAcceptsNat tcert.compiled tcert.physical tcert.plan
          tcert.entry (2 ^ 39) ns n) := by
  obtain ⟨root', -, hroot', -, hkey, -, -, -⟩ := groundCheck_spec frontH.hg
  have hrr : root' = rootC := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans frontH.hroot))).2
  subst hrr
  exact ⟨tcert.artifactBytesValid, tcert.digestEq,
    groundedFrontWitness_of_checks hacc hrd hcanonRel frontH.hf, hkey,
    ix_to_aiur_bidirectional_typedCert_VSet hΩ frontH tcert tH hlen hns hn hterm⟩

/-- **Flagship Bidirectional `.program` `TypedCert` Package-Bound Equivalence in `VSet.{u}`**:
specializes `ix_to_aiur_bidirectional_typedCert_artifact_VSet` to reusable `.program` artifacts
via `TypedCert.artifactBytes_eq_package`, tying `tcert.artifactBytes` byte-for-byte to
`encodeCheckedPlan` and `Aiur.Artifact.package`. -/
theorem ix_to_aiur_bidirectional_typedCert_package_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : IxCC.Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits} {inp : IxCC.Recheck.Input}
    (hacc : IxCC.Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : IxCC.Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : IxCC.Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (frontH : Sq1ToSq2FrontHyps inp.kernel cfg inp.program c f g view target rootC abi shapes)
    (tcert : CompiledCert.TypedCert (P := f.fir) (shapeCert := shapeCert)
      (sched := sched) (lp := lp) prepared 0)
    (hkind : tcert.artifactKind = .program)
    (tH : Sq3ToSq7TypedCertHyps tcert retR ns)
    (hlen : ns.length = abi.arity) (hns : ∀ x ∈ ns, x < natLimit) (hn : n < natLimit)
    (hterm : IxCC.Grounding.ReturnsNat f.src rootC (ns.map IxCC.Src.Value.lit)) :
    CompiledCert.encodeCheckedPlan tcert.compiled tcert.physical tcert.dcfg tcert.measures
        tcert.plan = .ok tcert.artifactBytes ∧
      (∃ (ex : Aiur.Execution.Export GF) (trace : ByteArray),
        Aiur.Artifact.package ex Aiur.Library.U32.Goldilocks.modulus ZMod.val (some trace) =
          .ok tcert.artifactBytes) ∧
      tcert.artifactDigest = IxCC.Ixon.Address.blake3Pure tcert.artifactBytes ∧
      GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      IxCC.Correct.keyOf inp.kernel.acc target = some (IxCC.Correct.keyMap inp.kernel.rd rootC) ∧
      (StrongModelDenotesEqVSet hΩ inp.kernel.acc.env (rootAppExpr inp.kernel rootC ns)
          (IxCC.Grounding.litE n) ↔
        CheckMemoAcceptsNat tcert.compiled tcert.physical tcert.plan
          tcert.entry (2 ^ 39) ns n) := by
  obtain ⟨hEnc, hPkg, hDig⟩ := tcert.artifactBytes_eq_package hkind
  obtain ⟨-, -, hWit, hKey, hIff⟩ :=
    ix_to_aiur_bidirectional_typedCert_artifact_VSet hΩ hacc hrd hcanonRel frontH tcert tH
      hlen hns hn hterm
  exact ⟨hEnc, hPkg, hDig, hWit, hKey, hIff⟩

end BidirectionalTypedCert

/-! ## Section 5: Concrete Goldilocks Non-Vacuity Witnesses (`fib_bidirectional_*`) -/

section ConcreteFibWitnesses

/-- Concrete Goldilocks `checkMemo` acceptance predicate on `Sq8FibCert.fibPlanMod` for
`Prog::main0(x) = y` within the Goldilocks row cap `2 ^ 39`. -/
def CheckMemoAcceptsFibSource (x y : Nat) : Prop :=
  ∃ (rom : WidthROM GF) (wires : List (WireValue GF)) (output : WireValue GF)
    (root : Circuit.Message GF) (rows : List (Circuit.WeightedRow GF)),
    rom.Valid ∧
    DecodesValues Sq8FibCert.fibSpecialized.program.enums wires (entryValues [.field (x : GF)]) ∧
    output.decode Sq8FibCert.fibSpecialized.program.enums = some (.field (y : GF)) ∧
    Circuit.Erasure.Signed Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
    Depth.erase Sq8FibCert.fibDcfg root =
      Circuit.Erasure.message Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
    root.channel ∉ Sq8FibCert.fibDcfg.names ∧
    rows.length ≤ 2 ^ 39 ∧
    Sq8FibCert.fibPlanMod.checkMemo (Circuit.Erasure.rawROM rom) root rows = .ok ()

private theorem fibPlanMod_names_nodup :
    (Aiur.Tiling.Grouped.circuitNames Sq8FibCert.fibPlanMod).Nodup := by decide +kernel

private theorem fibDcfg_recursive_false (s : String) : Sq8FibCert.fibDcfg.recursive s = false := by
  unfold Depth.Config.recursive Depth.Config.plan Sq8FibCert.fibDcfg
  simp only [List.lookup]
  split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

private theorem fibDcfg_exactExclusive (rom : WireROM GF) :
    Depth.ExactExclusive Sq8FibCert.fibDcfg Sq8FibCert.fibPhysicalMod.system rom := by
  intro chip _ row _ i j hi hj _ _ _ hrec; rw [fibDcfg_recursive_false] at hrec; cases hrec

private theorem fibDcfg_maxSccHeight_zero {rom : WireROM GF} {m : Circuit.Message GF}
    (t : Circuit.Derivation Sq8FibCert.fibPhysicalMod.system rom m) :
    Depth.maxSccHeight Sq8FibCert.fibDcfg t = 0 := by
  induction t using Circuit.Derivation.rec
    (motive_2 := fun _ ts => Depth.forestMaxSccHeight Sq8FibCert.fibDcfg ts = 0) with
  | table _ => rfl
  | node _ _ _ _ _ ih => simp [Depth.maxSccHeight, Depth.sccHeight, fibDcfg_recursive_false, ih]
  | nil => rfl
  | cons _ _ ih1 ih2 => simp [Depth.forestMaxSccHeight, ih1, ih2]

/-- **100% UNCONDITIONAL Concrete Goldilocks Bidirectional Witness for `K1.fib` (`S8-01`)**:
ZERO compiler, world, `prepared`, `tcert`, or `hRefRefl` hypotheses! For every `x y : Nat`
within the 56-bit Goldilocks range (`x < natLimit`, `y < natLimit`, `K1.fib x < natLimit`)
and finite derivation node-count bound on `fibPhysicalMod`,
**`y = K1.fib x ↔ CheckMemoAcceptsFibSource x y`**! -/
theorem fib_bidirectional_source_goldilocks
    {x y : Nat} (hx : x < natLimit) (hy : y < natLimit) (hfib : K1.fib x < natLimit)
    (htrace : ∀ (encode : Nat → GF) {wires : List (WireValue GF)} {output : WireValue GF},
      DecodesValues Sq8FibCert.fibGenericArtifact.system.enums wires (entryValues [.field (x : GF)]) →
      output.decode Sq8FibCert.fibGenericArtifact.system.enums = some (.field (K1.fib x : GF)) →
      Circuit.Erasure.Signed Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ →
      let wrom := WidthROM.ofHeapEncode [] encode Sq8FibCert.fibSpecialized.program.enums
      Circuit.Derives Sq8FibCert.fibPhysicalMod.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩) →
      ∃ t : Circuit.Derivation Sq8FibCert.fibPhysicalMod.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩),
        t.nodeCount ≤ 2 ^ 39) :
    y = K1.fib x ↔ CheckMemoAcceptsFibSource x y := by
  constructor
  · intro hyeq; subst hyeq
    obtain ⟨encode, hdistinct⟩ := Aiur.heap_address_embedding ([] : Heap GF) (Nat.zero_le _)
    obtain ⟨wires, output, hdec, hout, hwromValid, hsigned, hderPhys, _, _⟩ :=
      Sq8FibCert.fibGenericArtifact.physical_heap_complete_exact Sq8FibCert.fibPhysicalMod (by simp)
        (Sq8FibCert.fib_source_forward_exact_of_K1_fib x hfib) encode hdistinct
    obtain ⟨certified, _, activated⟩ :=
      Physical.Prepared.checkDepthPlan_sound Sq8FibCert.fibDepthPlanMod_ok
    have hfacts := Depth.Structural.certify_liftFacts certified.1
    obtain ⟨origChip, hfound⟩ :=
      Option.isSome_iff_exists.mp
        (Sq8FibCert.fibGenericArtifact.valid.entry_chip (name := "Prog::main0") (by simp))
    have hnotCfg : "Prog::main0" ∉ Sq8FibCert.fibDcfg.names := by decide
    set wrom := WidthROM.ofHeapEncode [] encode Sq8FibCert.fibSpecialized.program.enums
    obtain ⟨tree, hnodes⟩ :=
      htrace encode hdec (by simpa [Value.mapAddress] using hout) hsigned hderPhys
    have hbudget : Depth.maxSccHeight Sq8FibCert.fibDcfg tree ≤ 2 ^ Sq8FibCert.fibDcfg.bits := by
      rw [fibDcfg_maxSccHeight_zero tree]; exact Nat.zero_le _
    have hexact := Depth.exactSlotsBalanced_of_exactExclusive hfacts
      (fibDcfg_exactExclusive (Circuit.Erasure.rawROM wrom)) tree
    have hgap := Depth.gapBudget_of_maxSccHeight hfacts tree hbudget
    set d := Depth.sccHeight Sq8FibCert.fibDcfg tree
    set liftedRoot :=
      Depth.liftMessage Sq8FibCert.fibDcfg d
        (Circuit.Erasure.message Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩)
    let liftedTree := Depth.liftDerivation hfacts tree hgap hexact
    have hliftedCount : liftedTree.nodeCount = tree.nodeCount := by
      rw [Circuit.Derivation.nodeCount_eq_rows_length,
        Depth.liftDerivation_rows_length hfacts tree hgap hexact,
        ← Circuit.Derivation.nodeCount_eq_rows_length]
    have hctx := Sq8FibCert.fibPhysicalMod.depth_checkContext hfacts
      (root := ⟨"Prog::main0", wires, output⟩) hwromValid hfound d
    obtain ⟨rows, hlenLe, _, hcheck⟩ :=
      Sq8FibCert.fibPlanMod.checkMemo_complete_unit activated fibPlanMod_names_nodup hctx liftedTree
    have hrowsLe : rows.length ≤ 2 ^ 39 := hlenLe.trans (hliftedCount.le.trans hnodes)
    have hEnums : Sq8FibCert.fibGenericArtifact.system.enums =
        Sq8FibCert.fibSpecialized.program.enums := Sq8FibCert.fibGenericArtifact.enums_eq
    rw [hEnums] at hdec hout
    refine ⟨wrom, wires, output, liftedRoot, rows, hwromValid, hdec,
      by simpa [Value.mapAddress] using hout, hsigned,
      Depth.erase_liftMessage Sq8FibCert.fibDcfg d _, ?_, hrowsLe, hcheck⟩
    simpa [liftedRoot, Depth.liftMessage_channel, Circuit.Erasure.message_channel] using hnotCfg
  · intro ⟨rom, wires, output, root, rows, hValid, hDec, hOut, hSigned, hErase, hNotCfg, hBound, hCheck⟩
    have hEq :=
      Sq8FibCert.fib_concrete_source_backward_eq_K1_fib hValid hSigned hErase hNotCfg hBound hCheck
        hDec hOut
    rw [Claim.val_natCast_lt hy, Claim.val_natCast_lt hx] at hEq
    exact hEq

/-- **Concrete Numeric Bidirectional Witness at `x = 5, y = 5` (`K1.fib 5 = 5`)**. -/
theorem fib_5_bidirectional_goldilocks
    (htrace : ∀ (encode : Nat → GF) {wires : List (WireValue GF)} {output : WireValue GF},
      DecodesValues Sq8FibCert.fibGenericArtifact.system.enums wires (entryValues [.field (5 : GF)]) →
      output.decode Sq8FibCert.fibGenericArtifact.system.enums = some (.field (5 : GF)) →
      Circuit.Erasure.Signed Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ →
      let wrom := WidthROM.ofHeapEncode [] encode Sq8FibCert.fibSpecialized.program.enums
      Circuit.Derives Sq8FibCert.fibPhysicalMod.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩) →
      ∃ t : Circuit.Derivation Sq8FibCert.fibPhysicalMod.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩),
        t.nodeCount ≤ 2 ^ 39) :
    (∀ y < natLimit, y = 5 ↔ CheckMemoAcceptsFibSource 5 y) ∧
      CheckMemoAcceptsFibSource 5 5 := by
  have hx5 : 5 < natLimit := by decide
  have hfib5 : K1.fib 5 = 5 := rfl
  have hiff : ∀ y < natLimit, y = 5 ↔ CheckMemoAcceptsFibSource 5 y := fun y hy => by
    have h := fib_bidirectional_source_goldilocks (x := 5) (y := y) hx5 hy (by rw [hfib5]; exact hx5) htrace
    rwa [hfib5] at h
  exact ⟨hiff, (hiff 5 hx5).mp rfl⟩

/-- **Zero-Hypothesis Concrete `K1.fib 5 = 5` Forward + Backward Non-Vacuity Package**. -/
theorem fib_5_unconditional_forward_and_backward :
    (∃ encode : Nat → GF,
      let wrom := WidthROM.ofHeapEncode [] encode Sq8FibCert.fibSpecialized.program.enums
      ∃ wires output liftedRoot rows,
        DecodesValues Sq8FibCert.fibGenericArtifact.system.enums wires (entryValues [.field (5 : GF)]) ∧
        output.decode Sq8FibCert.fibGenericArtifact.system.enums = some (.field (5 : GF)) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
        Depth.erase Sq8FibCert.fibDcfg liftedRoot =
          Circuit.Erasure.message Sq8FibCert.fibGenericArtifact.system ⟨"Prog::main0", wires, output⟩ ∧
        liftedRoot.channel ∉ Sq8FibCert.fibDcfg.names ∧
        Sq8FibCert.fibPlanMod.checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok ()) ∧
    (∀ y < natLimit, CheckMemoAcceptsFibSource 5 y → y = 5) := by
  refine ⟨Sq8FibCert.fib_5_source_checkMemo, fun y hy ⟨_, _, _, _, _, hV, hD, hO, hS, hE, hN, hB, hC⟩ => ?_⟩
  have hEq := Sq8FibCert.fib_concrete_source_backward_eq_K1_fib hV hS hE hN hB hC hD hO
  rw [Claim.val_natCast_lt hy, Claim.val_natCast_lt (by decide : 5 < natLimit)] at hEq; exact hEq

private theorem fib_typedCert_iff_of_fwd_bwd
    {modProg : Modules.Program GF} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    (entry : Modules.Selection modProg prepared.environment.assembly.instances)
    {x y : Nat} (hx : x < natLimit) (hy : y < natLimit)
    (hFindCert : prepared.find? (qualified (entryName 0)) = some entry)
    (hrows : ∀ rom root, (∃ rows, plan.checkMemo rom root rows = .ok ()) →
      ∃ rows, rows.length ≤ 2 ^ 39 ∧ plan.checkMemo rom root rows = .ok ())
    (hfwd : ∃ entry', prepared.find? (qualified (entryName 0)) = some entry' ∧
      ∃ encode : Nat → GF,
        let wrom := WidthROM.ofHeapEncode [] encode compiled.specialized.program.enums
        ∃ wires output liftedRoot rows,
          DecodesValues compiled.circuit.system.enums wires (entryValues [.field (x : GF)]) ∧
          output.decode compiled.circuit.system.enums = some (.field (K1.fib x : GF)) ∧ wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry'.resolved.name, wires, output⟩ ∧
          Depth.erase dcfg liftedRoot =
            Circuit.Erasure.message compiled.circuit.system ⟨entry'.resolved.name, wires, output⟩ ∧
          liftedRoot.channel ∉ dcfg.names ∧
          plan.checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok ())
    (hbwd : ∀ {rom : WidthROM GF}, rom.Valid →
      ∀ {wires : List (WireValue GF)} {output : WireValue GF},
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
      ∀ {root : Circuit.Message GF},
        Depth.erase dcfg root =
          Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
        root.channel ∉ dcfg.names → ∀ {rows : List (Circuit.WeightedRow GF)}, rows.length ≤ 2 ^ 39 →
        plan.checkMemo (Circuit.Erasure.rawROM rom) root rows = .ok () →
        DecodesValues compiled.specialized.program.enums wires (entryValues [.field (x : GF)]) →
        output.decode compiled.specialized.program.enums = some (.field (y : GF)) →
        ((y : GF)).val = K1.fib ((x : GF)).val) :
    y = K1.fib x ↔ CheckMemoAcceptsNat compiled physical plan entry (2 ^ 39) [x] y := by
  constructor
  · intro hyeq; subst hyeq
    obtain ⟨entry', hFind', encode, wires, output, liftedRoot, rows₀,
      hDec, hOut, hValid, hSigned, hErase, hNotCfg, hCheck₀⟩ := hfwd
    have hentryEq : entry' = entry := Option.some.inj (hFind'.symm.trans hFindCert)
    rcases hentryEq.symm with rfl
    obtain ⟨rows, hRowsLe, hCheck⟩ :=
      hrows (Circuit.Erasure.rawROM (WidthROM.ofHeapEncode [] encode compiled.specialized.program.enums))
        liftedRoot ⟨rows₀, hCheck₀⟩
    have hEnums : compiled.circuit.system.enums = compiled.specialized.program.enums := compiled.circuit.enums_eq
    rw [hEnums] at hDec hOut
    exact ⟨WidthROM.ofHeapEncode [] encode compiled.specialized.program.enums, wires, output, liftedRoot, rows,
      hValid, by simpa only [List.map_cons, List.map_nil] using hDec, hOut, hSigned, hErase, hNotCfg, hRowsLe, hCheck⟩
  · intro ⟨_, _, _, _, _, hV, hD, hO, hS, hE, hN, hB, hC⟩
    have hEq := hbwd hV hS hE hN hB hC (by simpa only [List.map_cons, List.map_nil] using hD) hO
    rw [Claim.val_natCast_lt hy, Claim.val_natCast_lt hx] at hEq; exact hEq

/-- **Concrete Goldilocks `CompiledCert.TypedCert` Bidirectional Witness for `K1.fib`**:
instantiates `CheckMemoAcceptsNat` on `Sq8FibCert.fibTypedCert` (with `S8-05` canonical package
bytes `bytes` and `encodeCheckedPlan` proof `hBytes`). -/
theorem fib_bidirectional_typedCert_goldilocks
    (hRefRefl : ∀ r : Modules.Ref, (r == r) = true)
    (bytes : ByteArray)
    (hBytes : CompiledCert.encodeCheckedPlan (Sq8FibCert.fibCompiled hRefRefl)
      (Sq8FibCert.fibPhysical hRefRefl) Sq8FibCert.fibDcfg Sq8FibCert.fibMeasures
      (Sq8FibCert.fibPlan hRefRefl) = .ok bytes)
    {x y : Nat} (hx : x < natLimit) (hy : y < natLimit) (hfib : K1.fib x < natLimit)
    (hrows : ∀ rom root,
      (∃ rows, (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).plan.checkMemo rom root rows = .ok ()) →
      ∃ rows, rows.length ≤ 2 ^ 39 ∧
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).plan.checkMemo rom root rows = .ok ()) :
    y = K1.fib x ↔
      CheckMemoAcceptsNat (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).compiled
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).physical
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).plan
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).entry (2 ^ 39) [x] y :=
  fib_typedCert_iff_of_fwd_bwd
    (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).compiled
    (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).physical
    (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).plan
    (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).entry hx hy
    (Eq.mp (congrArg (fun s =>
        (Sq8FibCert.fibPrepared hRefRefl).find? s =
          some (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).entry)
      (by decide +kernel : qualified (entryName 0) = "Prog::main0").symm)
      (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).selected)
    hrows (Sq8FibCert.fib_typed_forward_checkMemo_of_K1_fib hRefRefl x hfib)
    (Sq8FibCert.fib_concrete_typedCert_backward_eq_K1_fib hRefRefl)

/-- Concrete `K1.fib 5 = 5` witness for `Sq8FibCert.fibTypedCert`. -/
theorem fib_5_bidirectional_typedCert_goldilocks
    (hRefRefl : ∀ r : Modules.Ref, (r == r) = true)
    (bytes : ByteArray)
    (hBytes : CompiledCert.encodeCheckedPlan (Sq8FibCert.fibCompiled hRefRefl)
      (Sq8FibCert.fibPhysical hRefRefl) Sq8FibCert.fibDcfg Sq8FibCert.fibMeasures
      (Sq8FibCert.fibPlan hRefRefl) = .ok bytes)
    (hrows : ∀ rom root,
      (∃ rows, (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).plan.checkMemo rom root rows = .ok ()) →
      ∃ rows, rows.length ≤ 2 ^ 39 ∧
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).plan.checkMemo rom root rows = .ok ()) :
    (∀ y < natLimit, y = 5 ↔
        CheckMemoAcceptsNat (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).compiled
          (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).physical
          (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).plan
          (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).entry (2 ^ 39) [5] y) ∧
      CheckMemoAcceptsNat (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).compiled
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).physical
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).plan
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).entry (2 ^ 39) [5] 5 :=
  have hx5 : 5 < natLimit := by decide
  have hfib5 : K1.fib 5 = 5 := rfl
  have hiff : ∀ y < natLimit, y = 5 ↔
      CheckMemoAcceptsNat (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).compiled
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).physical
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).plan
        (Sq8FibCert.fibTypedCert hRefRefl bytes hBytes).entry (2 ^ 39) [5] y := fun y hy =>
    Iff.trans (by simp only [hfib5])
      (fib_bidirectional_typedCert_goldilocks hRefRefl bytes hBytes (x := 5) (y := y)
        hx5 hy (by rw [hfib5]; exact hx5) hrows)
  ⟨hiff, (hiff 5 hx5).mp rfl⟩

end ConcreteFibWitnesses

end IxCC.AiurBackend.BidirectionalClaim

/-! ## Section 6: Mechanical Axiom Hygiene Fences -/

section BidirectionalClaimAxiomAudit

/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_strongModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_strongModel
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_VSet
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_relative
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_relative_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_relative_VSet
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_defEq_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_defEq_VSet
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_multistark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_multistark
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_multistark_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_multistark_VSet
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_multistark_at_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_multistark_at_VSet
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_multistark_segmented_implies_denotes_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_multistark_segmented_implies_denotes_VSet
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_checkMemo_iff_multistark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_checkMemo_iff_multistark
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_VSet
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_artifact_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_artifact_VSet
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.fib_bidirectional_source_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.fib_bidirectional_source_goldilocks
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.fib_5_bidirectional_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.fib_5_bidirectional_goldilocks
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.fib_5_unconditional_forward_and_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.fib_5_unconditional_forward_and_backward
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.fib_bidirectional_typedCert_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.fib_bidirectional_typedCert_goldilocks
/-- info: 'IxCC.AiurBackend.BidirectionalClaim.fib_5_bidirectional_typedCert_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCC.AiurBackend.BidirectionalClaim.fib_5_bidirectional_typedCert_goldilocks

end BidirectionalClaimAxiomAudit
