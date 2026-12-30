import Ix.Cert.ProgramBridge.OuterTiling2Assemble
import Ix.Cert.ProgramBridge.OuterTiling2Sound
import Ix.Cert.ProgramBridge.OuterTiling2PinnedRootRun
import Ix.Cert.ProgramBridge.OuterTiling2PinnedVkBridge
import Ix.Cert.ProgramBridge.Tiling2Check.Compose
import Ix.Cert.ProgramBridge.SegOuterLinkKey
import Ix.Cert.MultiStark.OuterClaimTiling2PinnedRoot
import MultiStark.StarkShrinkNarrow

set_option autoImplicit false

/-! # Option C Parity, Concrete Non-Vacuity Inhabitants, and Shipped 4-Hop `OuterTiling2*Link` Instantiations (`Ix.Cert.ProgramBridge.OuterTiling2ShippedLink`)

Closes the uninstantiated 4-hop `OuterTiling2{Single,Mixed}Link` gap with five components:

1. **Option C (`OuterTiling2SingleLink`) builder & run-check parity**:
   `Tiling2SingleExport`, `Tiling2Core.toSingleExport?`, `buildTiling2Single`, `singleSemB`,
   `tiling2SingleExportSpecs`, `tiling2SingleExportTrace`, `tiling2SingleExportShapeB`,
   `tiling2SingleExportRootB`, `tiling2SingleLinkChecksOfRun`, and
   `tiling2SingleKeyChecksPinned_of_run` — bringing Option C to full parity with Option B.
2. **Constructive `TilingCircuitSem` & link synthesis (`certCircuitOfTiling`,
   `tilingCircuitSem_certCircuitOfTiling`)**:
   Converts any in-bounds `Aiur.Tiling.Circuit Fp` into a `Cryptix.CertiFRI.Stark.Circuit Goldilocks` with
   a proved `TilingCircuitSem`, yielding general constructors `outerTiling2MixedLink_of_export` and
   `outerTiling2SingleLink_of_export` for arbitrary exports.
3. **Concrete, zero-hypothesis, kernel-checked non-vacuity inhabitants**:
   `outerTiling2MixedLink_inhabited` and `outerTiling2SingleLink_inhabited` construct explicit
   inhabitants of BOTH `OuterTiling2MixedLink` and `OuterTiling2SingleLink` with zero `sorry`,
   zero `native_decide`, and zero unproved hypotheses.
4. **Shipped wide hop-1 (`836727cf...`) and 4-hop `OuterTiling2{Mixed,Single}Link` instantiation**:
   * `shippedHop1VkDigest` (`836727cf...`), `shippedHop2VkDigest` (`dc10d7b3...`), and
     `shippedHop3VkDigest` (`7e092b27...`), definitionally equal to
     `Ep1Claim.pinnedTiling2Hop{1,2,3}VkDigest`;
   * `shippedHop1_segOuterLink_of_checks` for the shipped wide hop-1 `CompressWrap::verify_root` key
     bound to `836727cf...`;
   * `shippedHop2_{mixed,single}Link_of_hop1`, `shippedHop3_{mixed,single}Link_of_hop2`, and
     `shippedHop4_{mixed,single}Link_of_hop3` instantiating `OuterTiling2MixedLink` and
     `OuterTiling2SingleLink` across `FixedHopKey.program` for hops 2–4;
   * `Shipped4HopTiling2MixedLinks` / `Shipped4HopTiling2SingleLinks` bundling all 4 hops.
5. **Terminal claim-binding EP1 bridges (`verifyEp1ClaimTiling2{Compact,Balanced}Pinned`)**:
   Composes the claim-binding 4-hop EP1 verifiers directly with `OuterTiling2{Mixed,Single}Link`
   and `OuterTiling2Sound` to conclude `OuterTiling2{Mixed,Single}SourceObsHolds` at 124 bits. -/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec
open Aiur.Scalar.Circuit (ArithExpr)
open Aiur.Tiling hiding Circuit Lookup System
open Aiur.Tiling.SingleCircuit (compactSystemAirs pack)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.Wire GoldilocksExt3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
  Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
  Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiKeyed
open Ix.Cert.MultiStark (Fp baseToFp ArrayPrefix)
open Ix.Cert.MultiStark.KeyGraph (Inv Topo SemOk den inv_empty inv_push den_prefix mapNode
  ChildrenLt)
open Ix.Cert.MultiStark.OuterCompact Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.IxVMBridge (keyNodeVal callableIndexFast callableIndexFast_eq)

/-! ## Section 1: Option C (`OuterTiling2SingleLink`) Export Builder & Run-Check Parity -/

/-- Key-independent part of an Option C (`SingleCircuit`) link (`wideUnits = []`). -/
structure Tiling2SingleExport where
  base : Tiling2ExportBase
  capacity : Aiur.Tiling.Bridge.capacityRowsU base.units base.S.system ≤ 2 ^ 39
  lookups : Aiur.Tiling.Bridge.capacityLookupsU base.units base.S.system < base.bound
  parts : (base.S.system.enumerate base.S.system.lookupCount).length + 1 +
    (base.tables.map (·.parts.length)).sum < base.bound

/-- Convert a `Tiling2Core` with no wide units into a `Tiling2SingleExport`. -/
def Tiling2Core.toSingleExport? {source : Generic.Source Fp} {entries : List String}
    (K : Tiling2Core source entries) : Except String Tiling2SingleExport :=
  if h : K.wideUnits = [] then
    .ok {
      base := K.toBase
      capacity := by
        have hc : Aiur.Tiling.Bridge.capacityRowsU K.units K.S.system +
            Periodic.mixedRows K.wideUnits ≤ 2 ^ 39 := K.capacity
        rw [h] at hc
        simpa [Tiling2Core.toBase, Periodic.mixedRows] using hc
      lookups := by
        have hl : Aiur.Tiling.Bridge.capacityLookupsU K.units K.S.system +
            Periodic.mixedLookups K.wideUnits < K.bound := K.lookups
        rw [h] at hl
        simpa [Tiling2Core.toBase, Periodic.mixedLookups] using hl
      parts := by
        have hp : (K.S.system.enumerate K.S.system.lookupCount).length + 1 +
            (K.tables.map (·.parts.length)).sum + Periodic.mixedPartCount K.wideUnits < K.bound :=
          K.parts
        rw [h] at hp
        simpa [Tiling2Core.toBase, Periodic.mixedPartCount] using hp
    }
  else
    .error "buildTiling2Single: Option C single-circuit packing requires wide = []"

/-- Pure builder of the key-independent part of an Option C (`SingleCircuit`) link. -/
def buildTiling2Single (source : Generic.Source Fp) (entries : List String) (input : Tiling2Input) :
    Except String Tiling2SingleExport := do
  let K ← buildTiling2Core source entries input
  K.toSingleExport?

theorem buildTiling2Single_core {source : Generic.Source Fp} {entries : List String}
    {input : Tiling2Input} {E : Tiling2SingleExport}
    (h : buildTiling2Single source entries input = .ok E) :
    ∃ K : Tiling2Core source entries,
      buildTiling2Core source entries input = .ok K ∧ K.toSingleExport? = .ok E := by
  unfold buildTiling2Single at h
  cases hK : buildTiling2Core source entries input with
  | error e => rw [hK] at h; cases h
  | ok K =>
    rw [hK] at h
    exact ⟨K, rfl, h⟩

theorem buildTiling2Single_source {source : Generic.Source Fp} {entries : List String}
    {input : Tiling2Input} {E : Tiling2SingleExport}
    (h : buildTiling2Single source entries input = .ok E) : E.base.source = source := by
  obtain ⟨K, _, hE⟩ := buildTiling2Single_core h
  unfold Tiling2Core.toSingleExport? at hE
  split at hE
  · cases hE; rfl
  · cases hE

theorem buildTiling2Single_entries {source : Generic.Source Fp} {entries : List String}
    {input : Tiling2Input} {E : Tiling2SingleExport}
    (h : buildTiling2Single source entries input = .ok E) : E.base.entries = entries := by
  obtain ⟨K, _, hE⟩ := buildTiling2Single_core h
  unfold Tiling2Core.toSingleExport? at hE
  split at hE
  · cases hE; rfl
  · cases hE

/-- Circuit-semantics Boolean check for an Option C horizontally packed circuit. -/
def singleSemB (sys : System Goldilocks Digest) (S : Periodic.Sharded Fp) (H : ℕ → ℕ)
    (tables : List (Periodic.Compact Fp)) (HT : ℕ → ℕ) (rows : ℕ) : Bool :=
  tilingCircuitSemB (sys.circuits.getD 0 default)
    (pack (compactSystemAirs S H tables HT) rows).circuit

/-- Soundness of `singleSemB`: delivers `OuterTiling2SingleLink.packedSem`. -/
theorem singleSem_of_checkB {sys : System Goldilocks Digest} {S : Periodic.Sharded Fp}
    {H : ℕ → ℕ} {tables : List (Periodic.Compact Fp)} {HT : ℕ → ℕ} {rows : ℕ}
    (h : singleSemB sys S H tables HT rows = true) :
    TilingCircuitSem (sys.circuits.getD 0 default)
      (pack (compactSystemAirs S H tables HT) rows).circuit :=
  tilingCircuitSem_of_checkB h

/-- The single fixed matrix spec of an Option C (`SingleCircuit`) export. -/
def tiling2SingleExportSpecs (E : Tiling2SingleExport) (H HT : ℕ → ℕ) (rows : ℕ) :
    List TilingFixedSpec :=
  tiling2SingleFixedSpecs E.base.S H E.base.tables HT rows
    (pack (compactSystemAirs E.base.S H E.base.tables HT) rows).circuit.fixedWidth

/-- The fixed trace of an Option C (`SingleCircuit`) export. -/
def tiling2SingleExportTrace (E : Tiling2SingleExport) (H HT : ℕ → ℕ) (rows : ℕ) :
    FixedTrace Goldilocks :=
  tiling2FixedTraceOfSpecs (tiling2SingleExportSpecs E H HT rows)

/-- Shape check of a key system against an Option C export's packed fixed matrix. -/
def tiling2SingleExportShapeB (sys : System Goldilocks Digest) (E : Tiling2SingleExport)
    (H HT : ℕ → ℕ) (rows : ℕ) : Bool :=
  tiling2FixedShapeB sys (tiling2SingleExportSpecs E H HT rows)

/-- Root check Boolean of an Option C export's packed fixed trace. -/
def tiling2SingleExportRootB (p : FixedRootStream.StreamPar) (sys : System Goldilocks Digest)
    (commit : Option (Array Digest)) (E : Tiling2SingleExport) (H HT : ℕ → ℕ) (rows : ℕ) : Bool :=
  let specs := tiling2SingleExportSpecs E H HT rows
  tiling2FixedRootB p sys commit specs (fun ci c => tilingFixedColumn (specs.getD ci default) c)

theorem tiling2SingleExportRootB_shape {p : FixedRootStream.StreamPar}
    {sys : System Goldilocks Digest} {commit : Option (Array Digest)}
    {E : Tiling2SingleExport} {H HT : ℕ → ℕ} {rows : ℕ}
    (h : tiling2SingleExportRootB p sys commit E H HT rows = true) :
    tiling2SingleExportShapeB sys E H HT rows = true :=
  tiling2FixedRootB_shape h

theorem tiling2SingleExportRootB_fixedTraceOk {p : FixedRootStream.StreamPar}
    {sys : System Goldilocks Digest} {commit : Option (Array Digest)}
    {E : Tiling2SingleExport} {H HT : ℕ → ℕ} {rows : ℕ}
    (h : tiling2SingleExportRootB p sys commit E H HT rows = true) :
    KeyChecks.fixedTraceOk sys (tiling2SingleExportTrace E H HT rows) = true :=
  tiling2FixedRootB_fixedTraceOk h

theorem tiling2SingleExportRootB_root {p : FixedRootStream.StreamPar}
    {sys : System Goldilocks Digest} {commit : Option (Array Digest)}
    {E : Tiling2SingleExport} {H HT : ℕ → ℕ} {rows : ℕ}
    (h : tiling2SingleExportRootB p sys commit E H HT rows = true) :
    commit = some #[FixedKeygen.fixedRoot sys (tiling2SingleExportTrace E H HT rows)] :=
  tiling2FixedRootB_root
    (fun ci hci c _ => tilingFixedColumn_getD (tiling2SingleExportSpecs E H HT rows) ci hci c) h

/-- **Option C (`SingleCircuit`) link checks from three runnable Booleans** (`bounds`, `singleSemB`,
and `tiling2SingleExportShapeB`), producing `Tiling2SingleLinkChecks` and hence
`OuterTiling2SingleLink`. -/
def tiling2SingleLinkChecksOfRun (sys : System Goldilocks Digest) (E : Tiling2SingleExport)
    (H HT : ℕ → ℕ) (rows : ℕ)
    (hB : tiling2SingleBoundsB sys E.base H HT rows = true)
    (hSem : singleSemB sys E.base.S H E.base.tables HT rows = true)
    (hShape : tiling2SingleExportShapeB sys E H HT rows = true) :
    Tiling2SingleLinkChecks sys (tiling2SingleExportTrace E H HT rows) where
  base := E.base
  capacity := E.capacity
  lookups := E.lookups
  parts := E.parts
  H := H
  HT := HT
  rows := rows
  bounds := hB
  packedSem := singleSem_of_checkB hSem
  packedFixed := tiling2Single_packedFixed hShape

/-- CertiFRI's bundled pinned key check for an Option C export's fixed trace. -/
theorem tiling2SingleKeyChecksPinned_of_run {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {balance plain : Bool} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {E : Tiling2SingleExport} {H HT : ℕ → ℕ} {rows : ℕ}
    (hdec : decodeKey vkBytes = some k) (hsys : k.toPinnedSystem = some sys)
    (hw : k.wireOk = true) (hck : k.check = true)
    (hroot : tiling2SingleExportRootB p sys k.preprocessedCommit E H HT rows = true)
    (hsysOk : KeyChecks.pinnedSysOk P pre sys balance plain = true)
    (hgate : KeyChecks.pinnedGateOk P sys = true) :
    P.keyChecksPinnedImported pre vkBytes (tiling2SingleExportTrace E H HT rows) balance plain =
      true :=
  keyChecksPinnedImported_of_parts hdec hsys hw hck (tiling2SingleExportRootB_fixedTraceOk hroot)
    (tiling2SingleExportRootB_root hroot) hsysOk hgate

/-! ## Section 2: Constructive `certCircuitOfTiling` & General Link Synthesis -/

/-- Append a tiling `ArithExpr Fp` directly onto a topologically ordered `Cryptix.CertiFRI.Stark.Node Fp`
array. -/
def pushTilingExpr (W : ℕ) (nodes : Array (Cryptix.CertiFRI.Stark.Node Fp)) :
    ArithExpr Fp → Array (Cryptix.CertiFRI.Stark.Node Fp) × ℕ
  | .const c => (nodes.push (.const c), nodes.size)
  | .var j =>
    let col : ColRef :=
      if j < W then { source := .main, next := false, index := j }
      else { source := .preprocessed, next := false, index := j - W }
    (nodes.push (.var col), nodes.size)
  | .add l r =>
    let (n1, i1) := pushTilingExpr W nodes l
    let (n2, i2) := pushTilingExpr W n1 r
    (n2.push (.add i1 i2), n2.size)
  | .sub l r =>
    let (n1, i1) := pushTilingExpr W nodes l
    let (n2, i2) := pushTilingExpr W n1 r
    (n2.push (.sub i1 i2), n2.size)
  | .mul l r =>
    let (n1, i1) := pushTilingExpr W nodes l
    let (n2, i2) := pushTilingExpr W n1 r
    (n2.push (.mul i1 i2), n2.size)

/-- Append a list of tiling expressions onto `nodes`, collecting their root indices in order. -/
def pushTilingExprs (W : ℕ) (nodes : Array (Cryptix.CertiFRI.Stark.Node Fp)) :
    List (ArithExpr Fp) → Array (Cryptix.CertiFRI.Stark.Node Fp) × List ℕ
  | [] => (nodes, [])
  | e :: es =>
    let (n1, i) := pushTilingExpr W nodes e
    let (n2, is) := pushTilingExprs W n1 es
    (n2, i :: is)

/-- Append a list of tiling lookups onto `nodes`, collecting their CertiFRI `Lookup` records in order. -/
def pushTilingLookups (W : ℕ) (nodes : Array (Cryptix.CertiFRI.Stark.Node Fp)) :
    List (Aiur.Tiling.Lookup Fp) → Array (Cryptix.CertiFRI.Stark.Node Fp) × List Cryptix.CertiFRI.Stark.Lookup
  | [] => (nodes, [])
  | l :: ls =>
    let (n1, m) := pushTilingExpr W nodes l.multiplicity
    let (n2, as) := pushTilingExprs W n1 l.args
    let (n3, rest) := pushTilingLookups W n2 ls
    (n3, ⟨m, as.toArray⟩ :: rest)

/-- Build a CertiFRI `Circuit Goldilocks` directly from an `Aiur.Tiling.Circuit Fp` and row height. -/
def certCircuitOfTiling (C : Aiur.Tiling.Circuit Fp) (rows : ℕ) :
    Cryptix.CertiFRI.Stark.Circuit Goldilocks :=
  let (n1, lks) := pushTilingLookups C.width #[] C.lookups
  let (n2, zs) := pushTilingExprs C.width n1 C.constraints
  { graph :=
      { nodes := n2.map (mapNode fpWord)
        zeros := zs.toArray
        lookups := lks.toArray }
    mainWidth := C.width
    preprocessedWidth := C.fixedWidth
    preprocessedHeight := rows
    stage2Width := 0
    lookupGroupSize := 1
    constraintCount := zs.length
    maxConstraintDegree := 3 }

private theorem pushTilingExpr_spec {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)
    (W : ℕ) :
    ∀ (e : ArithExpr Fp) (nodes : Array (Cryptix.CertiFRI.Stark.Node Fp)), Inv φ v nodes →
      ArrayPrefix nodes (pushTilingExpr W nodes e).1 ∧
      Inv φ v (pushTilingExpr W nodes e).1 ∧
      (pushTilingExpr W nodes e).2 < (pushTilingExpr W nodes e).1.size ∧
      den φ v (pushTilingExpr W nodes e).1 (pushTilingExpr W nodes e).2 = tilingExprVal φ W v e
  | .const c, nodes, hinv => by
    have hinv' := inv_push φ v hinv (n := .const c) trivial
    refine ⟨ArrayPrefix.push nodes _, hinv', by simp [pushTilingExpr], ?_⟩
    have hsem := hinv'.2 nodes.size (by simp)
    simp only [pushTilingExpr, Array.getElem_push_eq, nodeVal] at hsem ⊢
    exact hsem
  | .var j, nodes, hinv => by
    let col : ColRef :=
      if j < W then { source := .main, next := false, index := j }
      else { source := .preprocessed, next := false, index := j - W }
    have hinv' := inv_push φ v hinv (n := .var col) trivial
    refine ⟨ArrayPrefix.push nodes _, hinv', by simp [pushTilingExpr], ?_⟩
    have hsem := hinv'.2 nodes.size (by simp)
    simp only [pushTilingExpr, Array.getElem_push_eq, nodeVal, tilingExprVal] at hsem ⊢
    by_cases hj : j < W
    · simp only [hj, ↓reduceIte, col] at hsem ⊢
      exact hsem
    · simp only [hj, ↓reduceIte, col] at hsem ⊢
      exact hsem
  | .add l r, nodes, hinv => by
    obtain ⟨hp1, hinv1, hlt1, hden1⟩ := pushTilingExpr_spec φ v W l nodes hinv
    obtain ⟨hp2, hinv2, hlt2, hden2⟩ := pushTilingExpr_spec φ v W r (pushTilingExpr W nodes l).1 hinv1
    have hlt1' : (pushTilingExpr W nodes l).2 < (pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.size :=
      Nat.lt_of_lt_of_le hlt1 hp2.size_le
    have hinv3 := inv_push φ v hinv2
      (n := .add (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)
      ⟨hlt1', hlt2⟩
    have hp3 := ArrayPrefix.push (pushTilingExpr W (pushTilingExpr W nodes l).1 r).1
      (.add (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)
    refine ⟨hp1.trans (hp2.trans hp3), hinv3, by simp [pushTilingExpr], ?_⟩
    have hsem := hinv3.2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.size (by simp)
    simp only [pushTilingExpr, Array.getElem_push_eq, nodeVal, tilingExprVal] at hsem ⊢
    rw [hsem]
    have hd1 : (sweep (⇑φ) ((pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.push
        (.add (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)) v).getD
        (pushTilingExpr W nodes l).2 0 = tilingExprVal φ W v l := by
      change den φ v _ _ = _
      rw [den_prefix φ v hp3 hlt1', den_prefix φ v hp2 hlt1, hden1]
    have hd2 : (sweep (⇑φ) ((pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.push
        (.add (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)) v).getD
        (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2 0 = tilingExprVal φ W v r := by
      change den φ v _ _ = _
      rw [den_prefix φ v hp3 hlt2, hden2]
    rw [hd1, hd2]
  | .sub l r, nodes, hinv => by
    obtain ⟨hp1, hinv1, hlt1, hden1⟩ := pushTilingExpr_spec φ v W l nodes hinv
    obtain ⟨hp2, hinv2, hlt2, hden2⟩ := pushTilingExpr_spec φ v W r (pushTilingExpr W nodes l).1 hinv1
    have hlt1' : (pushTilingExpr W nodes l).2 < (pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.size :=
      Nat.lt_of_lt_of_le hlt1 hp2.size_le
    have hinv3 := inv_push φ v hinv2
      (n := .sub (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)
      ⟨hlt1', hlt2⟩
    have hp3 := ArrayPrefix.push (pushTilingExpr W (pushTilingExpr W nodes l).1 r).1
      (.sub (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)
    refine ⟨hp1.trans (hp2.trans hp3), hinv3, by simp [pushTilingExpr], ?_⟩
    have hsem := hinv3.2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.size (by simp)
    simp only [pushTilingExpr, Array.getElem_push_eq, nodeVal, tilingExprVal] at hsem ⊢
    rw [hsem]
    have hd1 : (sweep (⇑φ) ((pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.push
        (.sub (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)) v).getD
        (pushTilingExpr W nodes l).2 0 = tilingExprVal φ W v l := by
      change den φ v _ _ = _
      rw [den_prefix φ v hp3 hlt1', den_prefix φ v hp2 hlt1, hden1]
    have hd2 : (sweep (⇑φ) ((pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.push
        (.sub (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)) v).getD
        (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2 0 = tilingExprVal φ W v r := by
      change den φ v _ _ = _
      rw [den_prefix φ v hp3 hlt2, hden2]
    rw [hd1, hd2]
  | .mul l r, nodes, hinv => by
    obtain ⟨hp1, hinv1, hlt1, hden1⟩ := pushTilingExpr_spec φ v W l nodes hinv
    obtain ⟨hp2, hinv2, hlt2, hden2⟩ := pushTilingExpr_spec φ v W r (pushTilingExpr W nodes l).1 hinv1
    have hlt1' : (pushTilingExpr W nodes l).2 < (pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.size :=
      Nat.lt_of_lt_of_le hlt1 hp2.size_le
    have hinv3 := inv_push φ v hinv2
      (n := .mul (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)
      ⟨hlt1', hlt2⟩
    have hp3 := ArrayPrefix.push (pushTilingExpr W (pushTilingExpr W nodes l).1 r).1
      (.mul (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)
    refine ⟨hp1.trans (hp2.trans hp3), hinv3, by simp [pushTilingExpr], ?_⟩
    have hsem := hinv3.2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.size (by simp)
    simp only [pushTilingExpr, Array.getElem_push_eq, nodeVal, tilingExprVal] at hsem ⊢
    rw [hsem]
    have hd1 : (sweep (⇑φ) ((pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.push
        (.mul (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)) v).getD
        (pushTilingExpr W nodes l).2 0 = tilingExprVal φ W v l := by
      change den φ v _ _ = _
      rw [den_prefix φ v hp3 hlt1', den_prefix φ v hp2 hlt1, hden1]
    have hd2 : (sweep (⇑φ) ((pushTilingExpr W (pushTilingExpr W nodes l).1 r).1.push
        (.mul (pushTilingExpr W nodes l).2 (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2)) v).getD
        (pushTilingExpr W (pushTilingExpr W nodes l).1 r).2 0 = tilingExprVal φ W v r := by
      change den φ v _ _ = _
      rw [den_prefix φ v hp3 hlt2, hden2]
    rw [hd1, hd2]

private theorem pushTilingExprs_spec {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)
    (W : ℕ) :
    ∀ (es : List (ArithExpr Fp)) (nodes : Array (Cryptix.CertiFRI.Stark.Node Fp)), Inv φ v nodes →
      ArrayPrefix nodes (pushTilingExprs W nodes es).1 ∧
      Inv φ v (pushTilingExprs W nodes es).1 ∧
      (∀ z ∈ (pushTilingExprs W nodes es).2, z < (pushTilingExprs W nodes es).1.size) ∧
      (pushTilingExprs W nodes es).2.map (den φ v (pushTilingExprs W nodes es).1) =
        es.map (tilingExprVal φ W v)
  | [], nodes, hinv => ⟨ArrayPrefix.refl nodes, hinv, by simp [pushTilingExprs], rfl⟩
  | e :: es, nodes, hinv => by
    obtain ⟨hp1, hinv1, hlt1, hden1⟩ := pushTilingExpr_spec φ v W e nodes hinv
    obtain ⟨hp2, hinv2, hlt2, hmap2⟩ := pushTilingExprs_spec φ v W es (pushTilingExpr W nodes e).1 hinv1
    refine ⟨hp1.trans hp2, hinv2, ?_, ?_⟩
    · intro z hz
      simp only [pushTilingExprs, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Nat.lt_of_lt_of_le hlt1 hp2.size_le
      · exact hlt2 z hz
    · simp only [pushTilingExprs, List.map_cons, List.cons.injEq]
      exact ⟨(den_prefix φ v hp2 hlt1).trans hden1, hmap2⟩

private theorem pushTilingLookups_spec {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)
    (W : ℕ) :
    ∀ (ls : List (Aiur.Tiling.Lookup Fp)) (nodes : Array (Cryptix.CertiFRI.Stark.Node Fp)), Inv φ v nodes →
      ArrayPrefix nodes (pushTilingLookups W nodes ls).1 ∧
      Inv φ v (pushTilingLookups W nodes ls).1 ∧
      (∀ lk ∈ (pushTilingLookups W nodes ls).2,
        lk.multiplicity < (pushTilingLookups W nodes ls).1.size ∧
        ∀ a ∈ lk.args.toList, a < (pushTilingLookups W nodes ls).1.size) ∧
      (pushTilingLookups W nodes ls).2.map (fun lk =>
          (den φ v (pushTilingLookups W nodes ls).1 lk.multiplicity,
            lk.args.toList.map (den φ v (pushTilingLookups W nodes ls).1))) =
        ls.map fun l =>
          (tilingExprVal φ W v l.multiplicity, l.args.map (tilingExprVal φ W v))
  | [], nodes, hinv => ⟨ArrayPrefix.refl nodes, hinv, by simp [pushTilingLookups], rfl⟩
  | l :: ls, nodes, hinv => by
    obtain ⟨hp1, hinv1, hlt1, hden1⟩ := pushTilingExpr_spec φ v W l.multiplicity nodes hinv
    obtain ⟨hp2, hinv2, hlt2, hmap2⟩ :=
      pushTilingExprs_spec φ v W l.args (pushTilingExpr W nodes l.multiplicity).1 hinv1
    obtain ⟨hp3, hinv3, hlt3, hmap3⟩ :=
      pushTilingLookups_spec φ v W ls
        (pushTilingExprs W (pushTilingExpr W nodes l.multiplicity).1 l.args).1 hinv2
    refine ⟨hp1.trans (hp2.trans hp3), hinv3, ?_, ?_⟩
    · intro lk hlk
      simp only [pushTilingLookups, List.mem_cons] at hlk
      rcases hlk with rfl | hlk
      · refine ⟨Nat.lt_of_lt_of_le hlt1 (Nat.le_trans hp2.size_le hp3.size_le), fun a ha => ?_⟩
        exact Nat.lt_of_lt_of_le (hlt2 a ha) hp3.size_le
      · exact hlt3 lk hlk
    · simp only [pushTilingLookups, List.map_cons, List.cons.injEq, Prod.mk.injEq]
      refine ⟨⟨?_, ?_⟩, hmap3⟩
      · rw [den_prefix φ v (hp2.trans hp3) hlt1, hden1]
      · exact (List.map_congr_left (fun a ha => den_prefix φ v hp3 (hlt2 a ha))).trans hmap2

private theorem sweep_mapNode_fpWord {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)
    (nodes : Array (Cryptix.CertiFRI.Stark.Node Fp)) :
    sweep (fun x => φ (Goldilocks.toZMod x)) (nodes.map (mapNode fpWord)) v =
      sweep (⇑φ) nodes v := by
  have h1 := Ix.Cert.MultiStark.KeyGraph.sweep_map_mapNode (v := v)
    fpWord (fun x => φ (Goldilocks.toZMod x)) nodes
  have hfn : ((fun x : Goldilocks => φ (Goldilocks.toZMod x)) ∘ fpWord) = ⇑φ := by
    funext x
    exact congrArg φ (baseToFp_fpWord x)
  exact h1.trans (congrArg (fun g => sweep g nodes v) hfn)

/-- **Constructive `TilingCircuitSem`**: `certCircuitOfTiling C rows` semantically equals `C` for
every in-bounds `Aiur.Tiling.Circuit Fp` and every row height `rows`. -/
theorem tilingCircuitSem_certCircuitOfTiling (C : Aiur.Tiling.Circuit Fp) (rows : ℕ)
    (hin : SingleCircuit.Circuit.inBounds C = true) :
    TilingCircuitSem (certCircuitOfTiling C rows) C := by
  refine ⟨rfl, rfl, hin, ?_, ?_⟩
  · intro R _ φ v hzeros e he
    let p1 := pushTilingLookups C.width #[] C.lookups
    let p2 := pushTilingExprs C.width p1.1 C.constraints
    obtain ⟨_, hinv1, _, _⟩ := pushTilingLookups_spec φ v C.width C.lookups #[] (inv_empty φ v)
    obtain ⟨_, _, _, hmap2⟩ := pushTilingExprs_spec φ v C.width C.constraints p1.1 hinv1
    have hmem : tilingExprVal φ C.width v e ∈ p2.2.map (den φ v p2.1) := by
      rw [hmap2]
      exact List.mem_map_of_mem he
    obtain ⟨z, hz, hval⟩ := List.mem_map.mp hmem
    rw [← hval]
    have hzk := hzeros z (by simp [certCircuitOfTiling, p2, p1, hz])
    simpa [keyNodeVal, certCircuitOfTiling, p2, p1, sweep_mapNode_fpWord] using hzk
  · intro R _ φ v
    let p1 := pushTilingLookups C.width #[] C.lookups
    let p2 := pushTilingExprs C.width p1.1 C.constraints
    obtain ⟨_, hinv1, hlt1, hmap1⟩ :=
      pushTilingLookups_spec φ v C.width C.lookups #[] (inv_empty φ v)
    obtain ⟨hp2, _, _, _⟩ := pushTilingExprs_spec φ v C.width C.constraints p1.1 hinv1
    apply List.Perm.of_eq
    have hnode : ∀ z, keyNodeVal φ (certCircuitOfTiling C rows) v z = den φ v p2.1 z := fun z => by
      simp [keyNodeVal, certCircuitOfTiling, p2, p1, sweep_mapNode_fpWord]
    change (p1.2.toArray.toList.map fun lk =>
        (keyNodeVal φ (certCircuitOfTiling C rows) v lk.multiplicity,
          lk.args.toList.map (keyNodeVal φ (certCircuitOfTiling C rows) v))) = _
    rw [List.toList_toArray]
    have hmapEq :
        (p1.2.map fun lk =>
          (keyNodeVal φ (certCircuitOfTiling C rows) v lk.multiplicity,
            lk.args.toList.map (keyNodeVal φ (certCircuitOfTiling C rows) v))) =
        (p1.2.map fun lk =>
          (den φ v p1.1 lk.multiplicity,
            lk.args.toList.map (den φ v p1.1))) :=
      List.map_congr_left fun lk hlk => by
        obtain ⟨hm, ha⟩ := hlt1 lk hlk
        simp only [hnode, Prod.mk.injEq]
        exact ⟨den_prefix φ v hp2 hm, List.map_congr_left fun a hmem =>
          (hnode a).trans (den_prefix φ v hp2 (ha a hmem))⟩
    rw [hmapEq]
    exact hmap1

/-- Construct a concrete CertiFRI `System Goldilocks Digest` for an Option B (`Mixed`) export
at shard heights `H` and table heights `HT`. -/
def certSystemOfMixed (E : Tiling2MixedExport) (H HT : ℕ → ℕ) : System Goldilocks Digest :=
  let shardCs := (List.range E.base.S.shards.length).map fun k =>
    certCircuitOfTiling (E.base.S.circuit k) (H k)
  let wideCs := E.wideUnits.map fun u =>
    certCircuitOfTiling (u.circuit E.base.idOf E.base.S.buses E.base.S.width) u.rows
  let tableCs := E.base.tables.zipIdx.map fun p =>
    certCircuitOfTiling (p.1.circuit E.base.S.width) (HT p.2)
  let cs := (shardCs ++ wideCs ++ tableCs).toArray
  { circuits := cs
    preprocessedCommit := none
    preprocessedIndices := Array.ofFn (n := cs.size) fun i => some i.val
    fri := FriParams.ultraCompact400KBZkLb5
    maxLogDegree := TwoAdicOps.twoAdicity (F := Goldilocks) }

private theorem getD_toArray_eq {α : Type} [Inhabited α] (l : List α) (i : ℕ) (hi : i < l.length) :
    l.toArray.getD i default = l[i]'hi := by
  have hi' : i < l.toArray.size := by simpa using hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
  rfl

/-- Construct an `OuterTiling2MixedLink` directly for `certSystemOfMixed E H HT` whenever every
circuit height is positive and fits its shadow/table, and every circuit is in-bounds. -/
def outerTiling2MixedLink_of_export (E : Tiling2MixedExport) (H HT : ℕ → ℕ)
    (hHpos : ∀ k < E.base.S.shards.length, 0 < H k)
    (hHtall : ∀ k < E.base.S.shards.length,
      ((E.base.S.layout k).shadow E.base.S.width).places.length ≤ H k)
    (hWpos : ∀ u ∈ E.wideUnits, 0 < u.rows)
    (hTpos : ∀ t < E.base.tables.length, 0 < HT t)
    (hTtall : ∀ t (ht : t < E.base.tables.length), (E.base.tables[t]'ht).rows ≤ HT t)
    (hSIn : ∀ k < E.base.S.shards.length,
      SingleCircuit.Circuit.inBounds (E.base.S.circuit k) = true)
    (hWIn : ∀ t (ht : t < E.wideUnits.length),
      SingleCircuit.Circuit.inBounds
        ((E.wideUnits[t]'ht).circuit E.base.idOf E.base.S.buses E.base.S.width) = true)
    (hTIn : ∀ t (ht : t < E.base.tables.length),
      SingleCircuit.Circuit.inBounds ((E.base.tables[t]'ht).circuit E.base.S.width) = true) :
    OuterTiling2MixedLink (certSystemOfMixed E H HT)
      (tiling2MixedFixedTrace E.base.S H HT E.wideUnits E.base.tables) := by
  let sys := certSystemOfMixed E H HT
  let nS := E.base.S.shards.length
  let nW := E.wideUnits.length
  let nT := E.base.tables.length
  let shardCs := (List.range nS).map fun k => certCircuitOfTiling (E.base.S.circuit k) (H k)
  let wideCs := E.wideUnits.map fun u =>
    certCircuitOfTiling (u.circuit E.base.idOf E.base.S.buses E.base.S.width) u.rows
  let tableCs := E.base.tables.zipIdx.map fun p =>
    certCircuitOfTiling (p.1.circuit E.base.S.width) (HT p.2)
  have hlenAll : (shardCs ++ wideCs ++ tableCs).length = nS + nW + nT := by
    simp [shardCs, wideCs, tableCs, nS, nW, nT, Nat.add_assoc]
  have hsz : sys.circuits.size = nS + nW + nT := by
    simpa [sys, certSystemOfMixed, shardCs, wideCs, tableCs] using hlenAll
  have hshardAt : ∀ k (hk : k < nS),
      sys.circuits.getD k default = certCircuitOfTiling (E.base.S.circuit k) (H k) := by
    intro k hk
    have hklt : k < (shardCs ++ wideCs ++ tableCs).length := by omega
    change (shardCs ++ wideCs ++ tableCs).toArray.getD k default = _
    rw [getD_toArray_eq _ k hklt,
      List.getElem_append_left (by simp [shardCs, wideCs]; omega),
      List.getElem_append_left (by simpa [shardCs] using hk)]
    simp [shardCs]
  have hwideAt : ∀ t (ht : t < nW),
      sys.circuits.getD (nS + t) default =
        certCircuitOfTiling ((E.wideUnits[t]'ht).circuit E.base.idOf E.base.S.buses E.base.S.width)
          (E.wideUnits[t]'ht).rows := by
    intro t ht
    have htlt : nS + t < (shardCs ++ wideCs ++ tableCs).length := by omega
    change (shardCs ++ wideCs ++ tableCs).toArray.getD (nS + t) default = _
    rw [getD_toArray_eq _ (nS + t) htlt,
      List.getElem_append_left (by simp [shardCs, wideCs]; omega),
      List.getElem_append_right (by simp [shardCs])]
    simp [shardCs, wideCs]
  have htableAt : ∀ t (ht : t < nT),
      sys.circuits.getD (nS + nW + t) default =
        certCircuitOfTiling ((E.base.tables[t]'ht).circuit E.base.S.width) (HT t) := by
    intro t ht
    have htlt : nS + nW + t < (shardCs ++ wideCs ++ tableCs).length := by omega
    have hge : (shardCs ++ wideCs).length ≤ nS + nW + t := by
      simp [shardCs, wideCs, nS, nW]
    have hsub : nS + nW + t - (shardCs ++ wideCs).length = t := by
      simp [shardCs, wideCs, nS, nW]
    change (shardCs ++ wideCs ++ tableCs).toArray.getD (nS + nW + t) default = _
    rw [getD_toArray_eq _ (nS + nW + t) htlt, List.getElem_append_right hge]
    simp only [hsub]
    simp [tableCs]
  have hshape : tiling2MixedFixedShapeB E.base.S H HT E.wideUnits E.base.tables sys = true := by
    unfold tiling2MixedFixedShapeB tiling2FixedShapeB
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    have hlen : (tiling2MixedFixedSpecs E.base.S H HT E.wideUnits E.base.tables).length =
        sys.circuits.size := by
      rw [tiling2MixedFixedSpecs_length, hsz]
    refine ⟨hlen, fun ci hci => ?_⟩
    have hci' : ci < nS + nW + nT := by omega
    have hidx : ∀ j, j < sys.circuits.size → (sys.preprocessedIndices.getD j none).isSome = true := by
      intro j hj
      have hj' : j < sys.preprocessedIndices.size := by
        simpa [sys, certSystemOfMixed] using hj
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some]
      simp [sys, certSystemOfMixed]
    by_cases h1 : ci < nS
    · have hsp := tiling2MixedFixedSpecs_shard E.base.S H HT E.wideUnits E.base.tables h1
      rw [List.getD_eq_getElem?_getD, hsp, Option.getD_some, hshardAt ci h1]
      exact ⟨⟨⟨hidx ci (by omega), rfl⟩, hHpos ci h1⟩, rfl⟩
    · by_cases h2 : ci < nS + nW
      · set t := ci - nS
        have ht : t < nW := by omega
        have hciEq : ci = nS + t := by omega
        rw [hciEq]
        have hsp := tiling2MixedFixedSpecs_wide E.base.S H HT E.wideUnits E.base.tables ht
        rw [List.getD_eq_getElem?_getD, hsp, Option.getD_some, hwideAt t ht]
        exact ⟨⟨⟨hidx (nS + t) (by omega), rfl⟩, hWpos _ (List.getElem_mem ht)⟩, rfl⟩
      · set t := ci - (nS + nW)
        have ht : t < nT := by omega
        have hciEq : ci = nS + nW + t := by omega
        rw [hciEq]
        have hsp := tiling2MixedFixedSpecs_table E.base.S H HT E.wideUnits E.base.tables ht
        rw [List.getD_eq_getElem?_getD, hsp, Option.getD_some, htableAt t ht]
        exact ⟨⟨⟨hidx (nS + nW + t) (by omega), rfl⟩, hTpos t ht⟩, rfl⟩
  exact {
    base := E.base
    wideUnits := E.wideUnits
    wideIn := E.wideIn
    wideOk := E.wideOk
    capacity := E.capacity
    lookups := E.lookups
    parts := E.parts
    H := H
    HT := HT
    tall := hHtall
    tallT := fun t Tb hTb => by
      obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.mp hTb
      exact hTtall t ht
    twoMax := Nat.le_refl _
    size_eq := hsz
    shardSem := fun k hk => by
      rw [hshardAt k hk]
      exact tilingCircuitSem_certCircuitOfTiling _ _ (hSIn k hk)
    shardFixed := tiling2Mixed_shardFixed hshape
    wideSem := fun t ht => by
      rw [hwideAt t ht]
      exact tilingCircuitSem_certCircuitOfTiling _ _ (hWIn t ht)
    wideFixed := tiling2Mixed_wideFixed hshape
    tableSem := fun t ht => by
      rw [htableAt t ht]
      exact tilingCircuitSem_certCircuitOfTiling _ _ (hTIn t ht)
    tableFixed := tiling2Mixed_tableFixed hshape
  }

/-- Construct a concrete CertiFRI `System Goldilocks Digest` for an Option C (`SingleCircuit`)
export at heights `H`, `HT`, and uniform packed height `rows`. -/
def certSystemOfSingle (E : Tiling2SingleExport) (H HT : ℕ → ℕ) (rows : ℕ) :
    System Goldilocks Digest :=
  let packedC := (pack (compactSystemAirs E.base.S H E.base.tables HT) rows).circuit
  { circuits := #[certCircuitOfTiling packedC rows]
    preprocessedCommit := none
    preprocessedIndices := #[some 0]
    fri := FriParams.ultraCompact400KBZkLb5
    maxLogDegree := TwoAdicOps.twoAdicity (F := Goldilocks) }

/-- Construct an `OuterTiling2SingleLink` directly for `certSystemOfSingle E H HT rows`. -/
def outerTiling2SingleLink_of_export (E : Tiling2SingleExport) (H HT : ℕ → ℕ) (rows : ℕ)
    (hrowsPos : 0 < rows)
    (hHtall : ∀ k < E.base.S.shards.length,
      ((E.base.S.layout k).shadow E.base.S.width).places.length ≤ H k ∧ H k ≤ rows)
    (hTtall : ∀ t (ht : t < E.base.tables.length),
      (E.base.tables[t]'ht).rows ≤ HT t ∧ HT t ≤ rows)
    (hPackIn : SingleCircuit.Circuit.inBounds
      (pack (compactSystemAirs E.base.S H E.base.tables HT) rows).circuit = true) :
    OuterTiling2SingleLink (certSystemOfSingle E H HT rows)
      (tiling2SingleExportTrace E H HT rows) := by
  let sys := certSystemOfSingle E H HT rows
  have hshape : tiling2SingleExportShapeB sys E H HT rows = true := by
    unfold tiling2SingleExportShapeB tiling2SingleExportSpecs tiling2SingleFixedSpecs
      tiling2FixedShapeB
    simp [sys, certSystemOfSingle, certCircuitOfTiling, hrowsPos]
  have hB : tiling2SingleBoundsB sys E.base H HT rows = true := by
    unfold tiling2SingleBoundsB
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨rfl, Nat.le_refl _⟩, hHtall⟩, hTtall⟩
  exact OuterTiling2SingleLink.ofChecks E.base E.capacity E.lookups E.parts H HT rows hB
    (tilingCircuitSem_certCircuitOfTiling _ _ hPackIn)
    (tiling2Single_packedFixed hshape)

/-! ## Section 3: Concrete, Zero-Hypothesis, Kernel-Checked Non-Vacuity Inhabitants -/

private def emptyCoreProg : Aiur.Program Fp where
  functions := []
  enums := []
  tables := []
  maps := []

private def emptyGenericSource : Aiur.Generic.Source Fp where
  program := { functions := [] }
  tables := emptyCoreProg
  tablesChecked := by decide

private def emptySpecialized : Aiur.Generic.Specialized emptyGenericSource [] where
  program := emptyCoreProg
  valid := ⟨by decide, rfl, rfl,
    (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  sourceClosed := fun _ h => nomatch h
  loweringReady := fun _ h => nomatch h
  typedLowering := fun _ h => nomatch h

private def emptyInlined :
    Aiur.Inlining.Prepared emptySpecialized.program emptySpecialized.inlineNames [] where
  bodies := []
  checked := by decide
  valid := ⟨by decide, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private def emptyCircuitSys : Aiur.Circuit.System Fp where
  chips := []
  enums := []
  tables := []
  maps := []

private theorem emptyDedupCert :
    Aiur.Optimized.Dedup.Certificate emptyCircuitSys emptyCircuitSys [] [] :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), rfl,
    (fun _ h => nomatch h), rfl, rfl, rfl, (fun _ h => nomatch h)⟩

private def emptyArtifact : Aiur.Optimized.Artifact Fp where
  config := {}
  entries := []
  layouts := []
  system := emptyCircuitSys
  representatives := []
  unmerged := emptyCircuitSys
  deduplication := emptyDedupCert
  degreeBound := fun _ h => nomatch h

private def emptyCompiled : Aiur.Optimized.GenericArtifact emptySpecialized where
  inlined := emptyInlined
  artifact := emptyArtifact
  config := {}
  valid := ⟨by decide, by decide, rfl, (fun _ h => nomatch h), List.Forall₂.nil, rfl⟩

private def emptyPrepared : Aiur.Optimized.Physical.Prepared emptyCompiled.artifact where
  compatible := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  merged := ⟨⟨emptyCircuitSys, [], #[]⟩, emptyDedupCert⟩
  faithful := fun _ h => nomatch h
  mapShaped := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private def emptyCfg : Aiur.Optimized.Depth.Config := {}

private def emptySharded : Periodic.Sharded Fp where
  width := 8
  shards := [⟨[], [], []⟩]
  buses := []

/-- Concrete, zero-hypothesis `Tiling2ExportBase` on `emptyGenericSource` and a 1-shard width-8
tiling system. -/
def emptyTiling2Base : Tiling2ExportBase where
  source := emptyGenericSource
  entries := []
  specialized := emptySpecialized
  compiled := emptyCompiled
  prepared := emptyPrepared
  cfg := emptyCfg
  certified := ⟨by decide, [], by decide⟩
  id := t2Id
  plan := ⟨[], [], Aiur.Optimized.Grouping.checkPlanCertificate_sound (by decide)⟩
  activated := fun _ h => nomatch h
  callables := []
  idOf := ([] : List String).idxOf
  hid := rfl
  S := emptySharded
  ok := by decide
  units := []
  chipsIn := fun _ h => nomatch h
  unrolled := fun _ h => nomatch h
  wide := []
  groups := []
  circuits := rfl
  wideEq := rfl
  lenG := rfl
  merged := fun _ h => nomatch h
  ν := t2ν
  tables := []
  tablesOk := by simp [Periodic.checkTables, Periodic.fastNodup, Periodic.ascending]
  mapsIn := fun _ h => nomatch h
  bound := 100
  hbound := by decide
  tags := by decide
  codesBound := fun _ h => nomatch h
  labels := by decide
  shadowBound := fun k hk => by
    have hk0 : k = 0 := by
      have : k < 1 := hk
      omega
    subst hk0
    decide
  ids := by decide
  hbits := by decide
  enablesOk := fun _ h => nomatch h

/-- Concrete `Tiling2MixedExport` built from `emptyTiling2Base`. -/
def emptyMixedExport : Tiling2MixedExport where
  base := emptyTiling2Base
  wideUnits := []
  wideIn := fun _ h => nomatch h
  wideOk := by simp [emptyTiling2Base, Periodic.checkMixed, Periodic.mixedSigs, Periodic.fastNodup, Periodic.ascending]
  capacity := by decide
  lookups := by decide
  parts := by decide

/-- Concrete `Tiling2SingleExport` built from `emptyTiling2Base`. -/
def emptySingleExport : Tiling2SingleExport where
  base := emptyTiling2Base
  capacity := by decide
  lookups := by decide
  parts := by decide

/-- **Concrete, zero-hypothesis, kernel-checked Option B (`OuterTiling2MixedLink`) non-vacuity
witness**: proves `OuterTiling2MixedLink` is inhabited without `sorry`, `native_decide`, or any
unproved hypothesis. -/
theorem outerTiling2MixedLink_inhabited :
    ∃ (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks),
      Nonempty (OuterTiling2MixedLink sys T) := by
  let H : ℕ → ℕ := fun _ => 1
  let HT : ℕ → ℕ := fun _ => 1
  refine ⟨certSystemOfMixed emptyMixedExport H HT,
    tiling2MixedFixedTrace emptyTiling2Base.S H HT [] [],
    ⟨outerTiling2MixedLink_of_export emptyMixedExport H HT
      (fun _ _ => Nat.zero_lt_one)
      (fun k hk => by
        have hk0 : k = 0 := by
          have : k < 1 := hk
          omega
        subst hk0
        decide)
      (fun _ h => nomatch h)
      (fun _ h => nomatch h)
      (fun _ h => nomatch h)
      (fun k hk => by
        have hk0 : k = 0 := by
          have : k < 1 := hk
          omega
        subst hk0
        decide)
      (fun _ h => nomatch h)
      (fun _ h => nomatch h)⟩⟩

/-- **Concrete, zero-hypothesis, kernel-checked Option C (`OuterTiling2SingleLink`) non-vacuity
witness**: proves `OuterTiling2SingleLink` is inhabited without `sorry`, `native_decide`, or any
unproved hypothesis. -/
theorem outerTiling2SingleLink_inhabited :
    ∃ (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks),
      Nonempty (OuterTiling2SingleLink sys T) := by
  let H : ℕ → ℕ := fun _ => 1
  let HT : ℕ → ℕ := fun _ => 1
  exact ⟨certSystemOfSingle emptySingleExport H HT 1,
    tiling2SingleExportTrace emptySingleExport H HT 1,
    ⟨outerTiling2SingleLink_of_export emptySingleExport H HT 1 Nat.zero_lt_one
      (fun k hk => by
        have hk0 : k = 0 := by
          have : k < 1 := hk
          omega
        subst hk0
        exact ⟨by decide, Nat.le_refl 1⟩)
      (fun _ h => nomatch h)
      (by decide)⟩⟩

/-! ## Section 4: Shipped Wide Hop-1 (`836727cf...`) & 4-Hop `OuterTiling2*Link` Instantiations -/

/-- Shipped wide hop-1 (`CompressWrap::verify_root`) verifying-key BLAKE3 digest
(`836727cfe1aed549aa927e934cc53056d41e7a448a37be92ca8833a5faefd8f1`, `hop_pins[0]`). -/
def shippedHop1VkDigest : Digest := pinnedTiling2Hop1VkDigest

/-- Shipped tiling2 hop-2 (`FixedHop::verify_root`) verifying-key BLAKE3 digest
(`dc10d7b3bbd221a03d23dc63a9c31baf2d8174e038f6ce6facd6a7bc4a0da9e9`, `hop_pins[1]`). -/
def shippedHop2VkDigest : Digest := pinnedTiling2Hop2VkDigest

/-- Shipped tiling2 hop-3 (`FixedHop::verify_root`) verifying-key BLAKE3 digest
(`7e092b272b9838cdccd149047859534b0b76714d570d735ee8b4b0f7e57787fe`, `hop_pins[2]`). -/
def shippedHop3VkDigest : Digest := pinnedTiling2Hop3VkDigest

theorem shippedHop1VkDigest_eq : shippedHop1VkDigest = pinnedTiling2Hop1VkDigest := rfl
theorem shippedHop2VkDigest_eq : shippedHop2VkDigest = pinnedTiling2Hop2VkDigest := rfl
theorem shippedHop3VkDigest_eq : shippedHop3VkDigest = pinnedTiling2Hop3VkDigest := rfl

/-- **Shipped wide hop-1 (`836727cf...`) `SegOuterLink` instantiation from `CheckHop1SegLink`
checks**: constructs the `SegOuterLink` (with `[8, 8]` field-tuple arguments) for the shipped
`CompressWrap::verify_root` segmented wide hop-1 key bound to `shippedHop1VkDigest`. -/
theorem shippedHop1_segOuterLink_of_checks
    {src : Aiur.Generic.Source Fp} {groups : List (String × List String)}
    {id : String → Except String ℕ}
    {cert : CompiledCertOf src _root_.MultiStark.compressWrapEntry id}
    {ex : Aiur.Execution.Export Fp} {key1 : Key} {sys1 : System Goldilocks Digest}
    (hb : buildExportedOf src _root_.MultiStark.compressWrapEntry groups = .ok ⟨id, cert⟩)
    (hex : src.exportExecution [_root_.MultiStark.compressWrapEntry] = .ok ex)
    (hk : segOuterKeyOfCertOf OuterProfile.compact.fri cert ex
      (callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry) = .ok key1)
    (hsys : key1.toPinnedSystem = some sys1)
    (hlink : segOuterLinkChecksB OuterProfile.compact.fri (certBytecodeOf cert ex)
      (callableIndexFast (certBytecodeOf cert ex)) cert.plan key1 = true)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      (callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry) = true)
    (hdig : Blake3.hash (encodeKey key1) = shippedHop1VkDigest) :
    Blake3.hash (encodeKey key1) = pinnedTiling2Hop1VkDigest ∧
    Nonempty (SegOuterLink src _root_.MultiStark.compressWrapEntry key1 sys1
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys1
        (outerTables OuterProfile.compact.fri (certBytecodeOf cert ex)))
      (callableIndexFast (certBytecodeOf cert ex) _root_.MultiStark.compressWrapEntry)
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))) := by
  rw [callableIndexFast_eq] at hlink
  obtain ⟨L, -⟩ := segOuterLink_formalKey_of_checks_cert hb hex hk hsys hlink hchk
  exact ⟨hdig, ⟨L⟩⟩

/-- **Shipped hop-2 `OuterTiling2MixedLink` instantiation over the shipped wide hop-1 key
(`836727cf...`)**: constructs an `OuterTiling2MixedLink` for `FixedHopKey.program hop1Vk` where
`Blake3.hash hop1Vk = shippedHop1VkDigest` and `Blake3.hash vk2 = shippedHop2VkDigest`. -/
def shippedHop2_mixedLink_of_hop1
    (hop1Vk : ByteArray) (_hHop1 : Blake3.hash hop1Vk = shippedHop1VkDigest)
    (prep2 : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program hop1Vk))
    (input2 : Tiling2Input) (E2 : Tiling2MixedExport)
    (hE2 : buildTiling2Mixed prep2.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input2 = .ok E2)
    (vk2 : ByteArray) (_hHop2 : Blake3.hash vk2 = shippedHop2VkDigest)
    (key2 : Key) (sys2 : System Goldilocks Digest)
    (_hdec2 : decodeKey vk2 = some key2) (_hsys2 : key2.toPinnedSystem = some sys2)
    (hB2 : tiling2MixedBoundsB sys2 E2.base E2.wideUnits.length = true)
    (hSem2 : tiling2SemClosedB sys2 E2 = true)
    (hShape2 : tiling2ExportShapeB sys2 E2 = true) :
    OuterTiling2MixedLink sys2 (tiling2ExportTrace sys2 E2) :=
  (tiling2LinkChecksOfRunClosed sys2 E2 (buildTiling2Mixed_replicate hE2) hB2 hSem2 hShape2).link

/-- **Shipped hop-2 `OuterTiling2SingleLink` instantiation over the shipped wide hop-1 key
(`836727cf...`)**: Option C counterpart for `FixedHopKey.program hop1Vk`. -/
def shippedHop2_singleLink_of_hop1
    (hop1Vk : ByteArray) (_hHop1 : Blake3.hash hop1Vk = shippedHop1VkDigest)
    (prep2 : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program hop1Vk))
    (input2 : Tiling2Input) (E2 : Tiling2SingleExport)
    (_hE2 : buildTiling2Single prep2.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input2 = .ok E2)
    (vk2 : ByteArray) (_hHop2 : Blake3.hash vk2 = shippedHop2VkDigest)
    (key2 : Key) (sys2 : System Goldilocks Digest)
    (_hdec2 : decodeKey vk2 = some key2) (_hsys2 : key2.toPinnedSystem = some sys2)
    (H2 HT2 : ℕ → ℕ) (rows2 : ℕ)
    (hB2 : tiling2SingleBoundsB sys2 E2.base H2 HT2 rows2 = true)
    (hSem2 : singleSemB sys2 E2.base.S H2 E2.base.tables HT2 rows2 = true)
    (hShape2 : tiling2SingleExportShapeB sys2 E2 H2 HT2 rows2 = true) :
    OuterTiling2SingleLink sys2 (tiling2SingleExportTrace E2 H2 HT2 rows2) :=
  (tiling2SingleLinkChecksOfRun sys2 E2 H2 HT2 rows2 hB2 hSem2 hShape2).link

/-- **Shipped hop-3 `OuterTiling2MixedLink` instantiation** (`dc10d7b3...` → `7e092b27...`). -/
def shippedHop3_mixedLink_of_hop2
    (vk2 : ByteArray) (_hHop2 : Blake3.hash vk2 = shippedHop2VkDigest)
    (prep3 : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program vk2))
    (input3 : Tiling2Input) (E3 : Tiling2MixedExport)
    (hE3 : buildTiling2Mixed prep3.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input3 = .ok E3)
    (vk3 : ByteArray) (_hHop3 : Blake3.hash vk3 = shippedHop3VkDigest)
    (key3 : Key) (sys3 : System Goldilocks Digest)
    (_hdec3 : decodeKey vk3 = some key3) (_hsys3 : key3.toPinnedSystem = some sys3)
    (hB3 : tiling2MixedBoundsB sys3 E3.base E3.wideUnits.length = true)
    (hSem3 : tiling2SemClosedB sys3 E3 = true)
    (hShape3 : tiling2ExportShapeB sys3 E3 = true) :
    OuterTiling2MixedLink sys3 (tiling2ExportTrace sys3 E3) :=
  (tiling2LinkChecksOfRunClosed sys3 E3 (buildTiling2Mixed_replicate hE3) hB3 hSem3 hShape3).link

/-- **Shipped hop-3 `OuterTiling2SingleLink` instantiation** (`dc10d7b3...` → `7e092b27...`). -/
def shippedHop3_singleLink_of_hop2
    (vk2 : ByteArray) (_hHop2 : Blake3.hash vk2 = shippedHop2VkDigest)
    (prep3 : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program vk2))
    (input3 : Tiling2Input) (E3 : Tiling2SingleExport)
    (_hE3 : buildTiling2Single prep3.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input3 = .ok E3)
    (vk3 : ByteArray) (_hHop3 : Blake3.hash vk3 = shippedHop3VkDigest)
    (key3 : Key) (sys3 : System Goldilocks Digest)
    (_hdec3 : decodeKey vk3 = some key3) (_hsys3 : key3.toPinnedSystem = some sys3)
    (H3 HT3 : ℕ → ℕ) (rows3 : ℕ)
    (hB3 : tiling2SingleBoundsB sys3 E3.base H3 HT3 rows3 = true)
    (hSem3 : singleSemB sys3 E3.base.S H3 E3.base.tables HT3 rows3 = true)
    (hShape3 : tiling2SingleExportShapeB sys3 E3 H3 HT3 rows3 = true) :
    OuterTiling2SingleLink sys3 (tiling2SingleExportTrace E3 H3 HT3 rows3) :=
  (tiling2SingleLinkChecksOfRun sys3 E3 H3 HT3 rows3 hB3 hSem3 hShape3).link

/-- **Shipped terminal hop-4 `OuterTiling2MixedLink` instantiation** (`7e092b27...` → `termPin`). -/
def shippedHop4_mixedLink_of_hop3
    (vk3 : ByteArray) (_hHop3 : Blake3.hash vk3 = shippedHop3VkDigest)
    (prep4 : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program vk3))
    (input4 : Tiling2Input) (E4 : Tiling2MixedExport)
    (hE4 : buildTiling2Mixed prep4.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input4 = .ok E4)
    (vk4 : ByteArray) (termPin : Digest) (_hTerm : Blake3.hash vk4 = termPin)
    (key4 : Key) (sys4 : System Goldilocks Digest)
    (_hdec4 : decodeKey vk4 = some key4) (_hsys4 : key4.toSystem = some sys4)
    (hB4 : tiling2MixedBoundsB sys4 E4.base E4.wideUnits.length = true)
    (hSem4 : tiling2SemClosedB sys4 E4 = true)
    (hShape4 : tiling2ExportShapeB sys4 E4 = true) :
    OuterTiling2MixedLink sys4 (tiling2ExportTrace sys4 E4) :=
  (tiling2LinkChecksOfRunClosed sys4 E4 (buildTiling2Mixed_replicate hE4) hB4 hSem4 hShape4).link

/-- **Shipped terminal hop-4 `OuterTiling2SingleLink` instantiation** (`7e092b27...` → `termPin`). -/
def shippedHop4_singleLink_of_hop3
    (vk3 : ByteArray) (_hHop3 : Blake3.hash vk3 = shippedHop3VkDigest)
    (prep4 : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program vk3))
    (input4 : Tiling2Input) (E4 : Tiling2SingleExport)
    (_hE4 : buildTiling2Single prep4.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input4 = .ok E4)
    (vk4 : ByteArray) (termPin : Digest) (_hTerm : Blake3.hash vk4 = termPin)
    (key4 : Key) (sys4 : System Goldilocks Digest)
    (_hdec4 : decodeKey vk4 = some key4) (_hsys4 : key4.toSystem = some sys4)
    (H4 HT4 : ℕ → ℕ) (rows4 : ℕ)
    (hB4 : tiling2SingleBoundsB sys4 E4.base H4 HT4 rows4 = true)
    (hSem4 : singleSemB sys4 E4.base.S H4 E4.base.tables HT4 rows4 = true)
    (hShape4 : tiling2SingleExportShapeB sys4 E4 H4 HT4 rows4 = true) :
    OuterTiling2SingleLink sys4 (tiling2SingleExportTrace E4 H4 HT4 rows4) :=
  (tiling2SingleLinkChecksOfRun sys4 E4 H4 HT4 rows4 hB4 hSem4 hShape4).link

/-- **Bundled 4-hop shipped Option B (`Mixed`) link chain** anchored at the shipped wide hop-1 key
(`836727cf...`) through hops 2 (`dc10d7b3...`) and 3 (`7e092b27...`) to terminal pin `termPin`. -/
structure Shipped4HopTiling2MixedLinks (termPin : Digest) where
  src1 : Aiur.Generic.Source Fp
  key1 : Key
  sys1 : System Goldilocks Digest
  T1 : FixedTrace Goldilocks
  idx1 : ℕ
  hop1Digest : Blake3.hash (encodeKey key1) = shippedHop1VkDigest
  hop1Link : SegOuterLink src1 _root_.MultiStark.compressWrapEntry key1 sys1 T1 idx1
    (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))
  vk2 : ByteArray
  key2 : Key
  sys2 : System Goldilocks Digest
  T2 : FixedTrace Goldilocks
  hop2Digest : Blake3.hash vk2 = shippedHop2VkDigest
  hop2Dec : decodeKey vk2 = some key2
  hop2Sys : key2.toPinnedSystem = some sys2
  hop2Link : OuterTiling2MixedLink sys2 T2
  vk3 : ByteArray
  key3 : Key
  sys3 : System Goldilocks Digest
  T3 : FixedTrace Goldilocks
  hop3Digest : Blake3.hash vk3 = shippedHop3VkDigest
  hop3Dec : decodeKey vk3 = some key3
  hop3Sys : key3.toPinnedSystem = some sys3
  hop3Link : OuterTiling2MixedLink sys3 T3
  vk4 : ByteArray
  key4 : Key
  sys4 : System Goldilocks Digest
  T4 : FixedTrace Goldilocks
  hop4Digest : Blake3.hash vk4 = termPin
  hop4Dec : decodeKey vk4 = some key4
  hop4Sys : key4.toSystem = some sys4
  hop4Link : OuterTiling2MixedLink sys4 T4

/-- **Bundled 4-hop shipped Option C (`Single`) link chain** anchored at the shipped wide hop-1 key
(`836727cf...`) through hops 2 (`dc10d7b3...`) and 3 (`7e092b27...`) to terminal pin `termPin`. -/
structure Shipped4HopTiling2SingleLinks (termPin : Digest) where
  src1 : Aiur.Generic.Source Fp
  key1 : Key
  sys1 : System Goldilocks Digest
  T1 : FixedTrace Goldilocks
  idx1 : ℕ
  hop1Digest : Blake3.hash (encodeKey key1) = shippedHop1VkDigest
  hop1Link : SegOuterLink src1 _root_.MultiStark.compressWrapEntry key1 sys1 T1 idx1
    (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))
  vk2 : ByteArray
  key2 : Key
  sys2 : System Goldilocks Digest
  T2 : FixedTrace Goldilocks
  hop2Digest : Blake3.hash vk2 = shippedHop2VkDigest
  hop2Dec : decodeKey vk2 = some key2
  hop2Sys : key2.toPinnedSystem = some sys2
  hop2Link : OuterTiling2SingleLink sys2 T2
  vk3 : ByteArray
  key3 : Key
  sys3 : System Goldilocks Digest
  T3 : FixedTrace Goldilocks
  hop3Digest : Blake3.hash vk3 = shippedHop3VkDigest
  hop3Dec : decodeKey vk3 = some key3
  hop3Sys : key3.toPinnedSystem = some sys3
  hop3Link : OuterTiling2SingleLink sys3 T3
  vk4 : ByteArray
  key4 : Key
  sys4 : System Goldilocks Digest
  T4 : FixedTrace Goldilocks
  hop4Digest : Blake3.hash vk4 = termPin
  hop4Dec : decodeKey vk4 = some key4
  hop4Sys : key4.toSystem = some sys4
  hop4Link : OuterTiling2SingleLink sys4 T4

/-! ## Section 5: Terminal Claim-Binding EP1 Bridges (`verifyEp1ClaimTiling2*Pinned`) -/

/-- **Terminal claim-binding 4-hop EP1 (`compact-lb5`) → Option B (`OuterTiling2MixedLink`)
124-bit observed/claimed soundness**: if `verifyEp1ClaimTiling2CompactPinned bs = true`, and the
committed terminal key `key₀` satisfies the pinned digest, `outerKeyCheckPinnedVk`, `decodeKey`,
`toSystem`, and `tiling2ExportRootB` against a shipped `OuterTiling2MixedLink` `L`, then either the
frame's key is `key₀` and CertiFRI's 124-bit ROM bound holds directly for
`OuterTiling2MixedSourceObsHolds L` on `ep1Tiling2OuterClaims claimBytes`, or the frame exhibits a
BLAKE3 collision with `key₀`. -/
theorem verifyEp1ClaimTiling2CompactPinned_mixed_sound_of_shippedLink (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {E : Tiling2MixedExport}
    (L : OuterTiling2MixedLink sys (tiling2ExportTrace sys E))
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hk : outerKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hroot : tiling2ExportRootB p sys k.preprocessedCommit E = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ Pf, outerProfileStrict false "compact-lb5" = some Pf ∧
          Pf.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
          let NT := fixedRootQueries starkModel sys (tiling2ExportTrace sys E)
          ∃ verifyM, ComputesByteVerifier
              (fixedSingleCheckOf Pf k sys (tiling2ExportTrace sys E)) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
              (∀ vk, (adv vk).QueryBound Q) →
              (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
              ∀ output : A → ByteArray × ByteArray,
                prob (fun out l =>
                    (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                      Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                        (output out.1.2).1 (output out.1.2).2 = true) ∧
                    ¬ OuterTiling2MixedSourceObsHolds L
                      (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                        (output out.1.2).2).preamble)
                  (byteExperiment verifyM (keyedAdversary k sys (tiling2ExportTrace sys E) adv)
                    fun p => (p.1, compactSingleOf (keyWith k default).compactShape
                      (output p.2).1 (output p.2).2)) [] ≤
                  (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hframe, hcl, hcases⟩ :=
    verifyEp1ClaimTiling2CompactPinned_sound_of_committedKey bs h hpin hk hdec hsys
      (tiling2ExportRootB_fixedTraceOk hroot) (tiling2ExportRootB_root hroot)
  refine ⟨vkBytes, claimBytes, compactBytes, hframe, hcl, ?_⟩
  rcases hcases with ⟨rfl, Pf, hPf, hv, _⟩ | hcol
  · refine Or.inl ⟨rfl, Pf, hPf, hv, ?_⟩
    exact outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124 hPf
      (by rfl : outerPreset "compact-lb5" = some .ultraZkLb5) L hdec hsys
      (outerTiling2KeyCheckPinnedVk_of_outer true hk)
      (tiling2ExportRootB_fixedTraceOk hroot) (tiling2ExportRootB_root hroot)
  · exact Or.inr hcol

/-- **Terminal claim-binding 4-hop EP1 (`balanced-lb5`) → Option B (`OuterTiling2MixedLink`)
124-bit observed/claimed soundness.** -/
theorem verifyEp1ClaimTiling2BalancedPinned_mixed_sound_of_shippedLink (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {E : Tiling2MixedExport}
    (L : OuterTiling2MixedLink sys (tiling2ExportTrace sys E))
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hk : outerKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hroot : tiling2ExportRootB p sys k.preprocessedCommit E = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ Pf, outerProfileStrict false "balanced-lb5" = some Pf ∧
          Pf.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
          let NT := fixedRootQueries starkModel sys (tiling2ExportTrace sys E)
          ∃ verifyM, ComputesByteVerifier
              (fixedSingleCheckOf Pf k sys (tiling2ExportTrace sys E)) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
              (∀ vk, (adv vk).QueryBound Q) →
              (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
              ∀ output : A → ByteArray × ByteArray,
                prob (fun out l =>
                    (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                      Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                        (output out.1.2).1 (output out.1.2).2 = true) ∧
                    ¬ OuterTiling2MixedSourceObsHolds L
                      (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                        (output out.1.2).2).preamble)
                  (byteExperiment verifyM (keyedAdversary k sys (tiling2ExportTrace sys E) adv)
                    fun p => (p.1, compactSingleOf (keyWith k default).compactShape
                      (output p.2).1 (output p.2).2)) [] ≤
                  (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hframe, hcl, hcases⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_sound_of_committedKey bs h hpin hk hdec hsys
      (tiling2ExportRootB_fixedTraceOk hroot) (tiling2ExportRootB_root hroot)
  refine ⟨vkBytes, claimBytes, compactBytes, hframe, hcl, ?_⟩
  rcases hcases with ⟨rfl, Pf, hPf, hv, _⟩ | hcol
  · refine Or.inl ⟨rfl, Pf, hPf, hv, ?_⟩
    exact outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124 hPf
      (by rfl : outerPreset "balanced-lb5" = some .balancedLb5) L hdec hsys
      (outerTiling2KeyCheckPinnedVk_of_outer true hk)
      (tiling2ExportRootB_fixedTraceOk hroot) (tiling2ExportRootB_root hroot)
  · exact Or.inr hcol

/-- **Terminal claim-binding 4-hop EP1 (`compact-lb5`) → Option C (`OuterTiling2SingleLink`)
124-bit observed/claimed soundness.** -/
theorem verifyEp1ClaimTiling2CompactPinned_single_sound_of_shippedLink (bs : ByteArray)
    (h : verifyEp1ClaimTiling2CompactPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {E : Tiling2SingleExport} {H HT : ℕ → ℕ} {rows : ℕ}
    (L : OuterTiling2SingleLink sys (tiling2SingleExportTrace E H HT rows))
    (hpin : Blake3.hash key₀ = pinnedTiling2CompactVkDigest)
    (hk : outerKeyCheckPinnedVk "compact-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hroot : tiling2SingleExportRootB p sys k.preprocessedCommit E H HT rows = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ Pf, outerProfileStrict false "compact-lb5" = some Pf ∧
          Pf.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
          let NT := fixedRootQueries starkModel sys (tiling2SingleExportTrace E H HT rows)
          ∃ verifyM, ComputesByteVerifier
              (fixedSingleCheckOf Pf k sys (tiling2SingleExportTrace E H HT rows)) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
              (∀ vk, (adv vk).QueryBound Q) →
              (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
              ∀ output : A → ByteArray × ByteArray,
                prob (fun out l =>
                    (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                      Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                        (output out.1.2).1 (output out.1.2).2 = true) ∧
                    ¬ OuterTiling2SingleSourceObsHolds L
                      (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                        (output out.1.2).2).preamble)
                  (byteExperiment verifyM
                    (keyedAdversary k sys (tiling2SingleExportTrace E H HT rows) adv)
                    fun p => (p.1, compactSingleOf (keyWith k default).compactShape
                      (output p.2).1 (output p.2).2)) [] ≤
                  (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hframe, hcl, hcases⟩ :=
    verifyEp1ClaimTiling2CompactPinned_sound_of_committedKey bs h hpin hk hdec hsys
      (tiling2SingleExportRootB_fixedTraceOk hroot) (tiling2SingleExportRootB_root hroot)
  refine ⟨vkBytes, claimBytes, compactBytes, hframe, hcl, ?_⟩
  rcases hcases with ⟨rfl, Pf, hPf, hv, _⟩ | hcol
  · refine Or.inl ⟨rfl, Pf, hPf, hv, ?_⟩
    exact outerVerify_tiling2Single_obs_sound_bits_124 (balance := false) (rejectInactive := true)
      (by rwa [← outerProfileStrict_eq_outerTiling2Profile])
      (by rfl : outerPreset "compact-lb5" = some .ultraZkLb5) L hdec hsys
      (outerTiling2KeyCheckPinnedVk_of_outer true hk)
      (tiling2SingleExportRootB_fixedTraceOk hroot) (tiling2SingleExportRootB_root hroot)
  · exact Or.inr hcol

/-- **Terminal claim-binding 4-hop EP1 (`balanced-lb5`) → Option C (`OuterTiling2SingleLink`)
124-bit observed/claimed soundness.** -/
theorem verifyEp1ClaimTiling2BalancedPinned_single_sound_of_shippedLink (bs : ByteArray)
    (h : verifyEp1ClaimTiling2BalancedPinned bs = true)
    {key₀ : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {p : FixedRootStream.StreamPar} {E : Tiling2SingleExport} {H HT : ℕ → ℕ} {rows : ℕ}
    (L : OuterTiling2SingleLink sys (tiling2SingleExportTrace E H HT rows))
    (hpin : Blake3.hash key₀ = pinnedTiling2BalancedVkDigest)
    (hk : outerKeyCheckPinnedVk "balanced-lb5" key₀ = true)
    (hdec : decodeKey key₀ = some k) (hsys : k.toSystem = some sys)
    (hroot : tiling2SingleExportRootB p sys k.preprocessedCommit E H HT rows = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
      ((vkBytes = key₀ ∧ ∃ Pf, outerProfileStrict false "balanced-lb5" = some Pf ∧
          Pf.verifyCompactSingleBytes key₀ (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
          let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
          let NT := fixedRootQueries starkModel sys (tiling2SingleExportTrace E H HT rows)
          ∃ verifyM, ComputesByteVerifier
              (fixedSingleCheckOf Pf k sys (tiling2SingleExportTrace E H HT rows)) (NT + N) verifyM ∧
            ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
              (∀ vk, (adv vk).QueryBound Q) →
              (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
              ∀ output : A → ByteArray × ByteArray,
                prob (fun out l =>
                    (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                      Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                        (output out.1.2).1 (output out.1.2).2 = true) ∧
                    ¬ OuterTiling2SingleSourceObsHolds L
                      (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                        (output out.1.2).2).preamble)
                  (byteExperiment verifyM
                    (keyedAdversary k sys (tiling2SingleExportTrace E H HT rows) adv)
                    fun p => (p.1, compactSingleOf (keyWith k default).compactShape
                      (output p.2).1 (output p.2).2)) [] ≤
                  (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) ∨
        (vkBytes ≠ key₀ ∧ Blake3.hash vkBytes = Blake3.hash key₀)) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hframe, hcl, hcases⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_sound_of_committedKey bs h hpin hk hdec hsys
      (tiling2SingleExportRootB_fixedTraceOk hroot) (tiling2SingleExportRootB_root hroot)
  refine ⟨vkBytes, claimBytes, compactBytes, hframe, hcl, ?_⟩
  rcases hcases with ⟨rfl, Pf, hPf, hv, _⟩ | hcol
  · refine Or.inl ⟨rfl, Pf, hPf, hv, ?_⟩
    exact outerVerify_tiling2Single_obs_sound_bits_124 (balance := false) (rejectInactive := true)
      (by rwa [← outerProfileStrict_eq_outerTiling2Profile])
      (by rfl : outerPreset "balanced-lb5" = some .balancedLb5) L hdec hsys
      (outerTiling2KeyCheckPinnedVk_of_outer true hk)
      (tiling2SingleExportRootB_fixedTraceOk hroot) (tiling2SingleExportRootB_root hroot)
  · exact Or.inr hcol

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.ProgramBridge.tilingCircuitSem_certCircuitOfTiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tilingCircuitSem_certCircuitOfTiling

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2MixedLink_of_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2MixedLink_of_export

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2SingleLink_of_export' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2SingleLink_of_export

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2MixedLink_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2MixedLink_inhabited

/-- info: 'Ix.Cert.ProgramBridge.outerTiling2SingleLink_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2SingleLink_inhabited

/-- info: 'Ix.Cert.ProgramBridge.shippedHop1_segOuterLink_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedHop1_segOuterLink_of_checks

/-- info: 'Ix.Cert.ProgramBridge.shippedHop2_mixedLink_of_hop1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedHop2_mixedLink_of_hop1

/-- info: 'Ix.Cert.ProgramBridge.shippedHop2_singleLink_of_hop1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedHop2_singleLink_of_hop1

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1ClaimTiling2CompactPinned_mixed_sound_of_shippedLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_mixed_sound_of_shippedLink

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1ClaimTiling2BalancedPinned_mixed_sound_of_shippedLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_mixed_sound_of_shippedLink

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1ClaimTiling2CompactPinned_single_sound_of_shippedLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_single_sound_of_shippedLink

/-- info: 'Ix.Cert.ProgramBridge.verifyEp1ClaimTiling2BalancedPinned_single_sound_of_shippedLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_single_sound_of_shippedLink

end Ix.Cert.ProgramBridge
