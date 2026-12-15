import Ix.Cert.MultiStark.FormalKey
import Ix.Cert.MultiStark.FormalKeySem
import Ix.Cert.MultiStark.KeyOfPlan
import Ix.Cert.MultiStark.KeyOfPlanSpec
import Ix.Cert.MultiStark.KeyGraphLink
import Ix.Cert.MultiStark.FixedTables
import Ix.Cert.MultiStark.PinnedVerifier
import Ix.Cert.MultiStark.PinnedSoundness
import Ix.Cert.ProgramBridge.Cert
import Ix.Cert.ProgramBridge.CircuitSound
import Ix.Cert.IxVMBridge.Defs
import Ix.Cert.IxVMBridge.KeySem
import Ix.Cert.IxVMBridge.Adapt
import Ix.Cert.IxVMBridge.Messages
import Ix.Cert.IxVMBridge.Budget
import Ix.Cert.IxVMBridge.Sharded
import Ix.Cert.IxVMBridge.ShardedRom
import Ix.Cert.IxVMBridge.ShardedCheckMemo
import Ix.Cert.IxVMBridge.ClaimsBytes
import Ix.Cert.IxVMBridge.RootCheckCommon
import IxCCAiur.Claim
import IxCCAiur.TypedRep
import IxCCAiur.CompiledCert

set_option autoImplicit false

/-! # TCB-Clean Key-to-Source Bridge for Certified Smart Contracts

Connects CertiFRI's pinned Multi-STARK batch verifier (`Ix.Cert.MultiStark.PinnedSoundness`)
to `IxCC.AiurBackend.Claim.Accepted` for arbitrary compiled `IxCCAiur` smart contracts,
with **zero** direct or transitive `IxVM_A` imports (strictly 0/0 TCB-clean under
`Scripts/CheckTcbDisjointness.lean` Fence 2c):

1. **Seam 2 — Fixed & Table-Free Formal Keys (`formalKeyOfCertOfAny`, `contractKeySafetyOk`):**
   Computes a formal verifying key from `CompiledCertOf` via `FormalKey.keyOfPlan`, accepting
   both circuits with fixed tables (`preprocessedCommit = some #[fixedRoot sys T]`,
   `noFixedOk key = false`) and table-free circuits (`preprocessedCommit = none`,
   `noFixedOk key = true`), and checks all runnable CertiFRI key-safety predicates.
2. **Seam 1 — Input-Dependent Output `ContractProgramLink` & Accepted-Batch Bridge:**
   Generalizes `ProgramLink` so `outputOf : Pub → WireValue Fp` and `resultOf : Pub → Value Fp`
   depend on the public statement `p : Pub`, handles both `FixedTables.fixedTrace` and
   `VerifyBytesPinnedNoFixed.emptyTrace`, lifts `BatchStatementHoldsFieldPlainBase` directly to
   `memoFacts_of_fieldPlainBase` and `Claim.Accepted`, and provides both `factsOf_accepted_fixed`
   and `factsOf_accepted_noFixed`.
3. **Seam 3 — Runnable Scalar-Field & Return-Value Root Checks:**
   Provides runnable root-message checks (`rootChecksScalarNatB`, `rootChecksScalarEnumB`,
   `rootChecksScalarUnitB`) and certified `ContractRootFacts` constructors for:
   - `Nat^k → Nat` (unboxed field return `.field y`),
   - `Nat^k → Enum` (dedicated fieldless enum `TypedRep.enumQName ind`, handling both 1-constructor
     implicit-tag and multi-constructor tagged wire encodings), and
   - `Nat^k → ()` (`--assert-ok` predicate returning unit tuple).
-/

namespace IxCC.AiurBackend.SmartContract.KeyBridge

open CertiFri CertiFri.P3
open CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.Stark (Profile)
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Pinned (keyRomWidths keyCircuitRowWeight)
open Ix.Cert.ProgramBridge (CompiledCertOf certBytecodeOf buildExportedOf buildExportedOf_id
  buildFromExport buildFromExport_id buildFromCompiled buildFromCompiled_id
  buildFromExportPerChip buildFromExportPerChip_id buildExportedOfPerChip buildExportedOfPerChip_id
  CompiledCertOfPerChip)
open Ix.Cert.IxVMBridge (KeyGraphSem FixedTableSem batchClaimsFp shardTraces
  loweredSystemSatisfiedSharded_of_fieldPlainBase msgLedger_boundaryOk
  msgLedger_eq_memsegPreambleLedger romEntries_romShardsOf_forall₂
  extractWidthROMSharded_valid_segmented_zmod extractWidthROMSharded romShardsOf
  shardedBudget shardedBudget_shardTraces_le
  lowerFullSystem_satisfied_implies_checkMemo_sharded
  shardedRows_fnShardsOf_le shardedRows_shardTraces_le_of_batchRowsOk
  romEntries_romShardsOf_le lookupRowsBudget_lt
  fieldTupleTy unitWireFp shapedCheckFast shapedCheckFast_spec shapedCheck_of_shaped
  callableIndexFast callableIndexFast_eq)
open Aiur Aiur.Circuit Aiur.Execution Aiur.Optimized Aiur.Optimized.Depth
open Aiur.Optimized.Grouping Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)

/-! ## Local TCB-Clean Utilities -/

private theorem buildIdOf_ok {bc : Execution.Bytecode Fp} {x : String} {n : Nat}
    (h : FormalKey.buildIdOf bc x = .ok n) : n = FormalKey.callableIndexOf bc x := by
  unfold FormalKey.buildIdOf at h
  split at h
  · cases h; rfl
  · cases h

private theorem foldl_append_claims (hs : List (CertiFri.Stark.ShardHeader Goldilocks Digest))
    (acc : Array (Array Goldilocks)) :
    (hs.foldl (fun acc h => acc ++ h.claims) acc).toList =
      acc.toList ++ hs.flatMap fun h => h.claims.toList := by
  induction hs generalizing acc with
  | nil => simp
  | cons h t ih => simp [ih]

/-- The base-field claims of a batch are its claims (`batchClaims`, in shard order) read through
`Goldilocks.toZMod`. -/
theorem batchClaimsFp_eq (b : Wire.Batch) :
    batchClaimsFp b.preamble =
      (batchClaims b).toList.map fun c => c.toList.map Ix.Cert.MultiStark.baseToFp := by
  simp only [batchClaimsFp, batchClaims, ← Array.foldl_toList, foldl_append_claims,
    List.nil_append, List.map_flatMap]
  rfl

/-- The public claim of an entry at callable index `idx` whose argument and output words are `ws`,
as a base-field message: the function channel `1`, the callable index, then `ws`. -/
def claimFpOf (idx : ℕ) (ws : List Fp) : List Fp :=
  (1 : Fp) :: (idx : Fp) :: ws

/-- The claims bytes `claimsBytes` decode to the single claim `claimFpOf idx ws`. -/
def ClaimsFor (idx : ℕ) (ws : List Fp) (claimsBytes : ByteArray) : Prop :=
  ∃ c : Array Goldilocks, Wire.decodeClaims claimsBytes = some #[c] ∧
    c.toList.map Ix.Cert.MultiStark.baseToFp = claimFpOf idx ws

/-! ## Seam 2: Fixed & Table-Free Formal Key (`formalKeyOfCertOfAny`) -/

/-- **The verifying key of a compiled certificate (fixed or table-free)**: verifies that `entry`
has callable number `entryIdx` in `certBytecodeOf cert ex` and calls `FormalKey.keyOfPlan`,
accepting both `preprocessedCommit = some _` (circuits with fixed tables) and
`preprocessedCommit = none` (table-free circuits). -/
def formalKeyOfCertOfAny {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Execution.Export Fp) (entryIdx : Nat) : Except String Key :=
  let bc := certBytecodeOf cert ex
  if FormalKey.callableIndexOf bc entry == entryIdx then
    FormalKey.keyOfPlan bc (FormalKey.callableIndexOf bc) cert.plan
  else
    .error s!"{entry} is not callable {entryIdx}"

private theorem noFixedOk_iff_commit_none_of_formalKeyOf
    {params : Wire.KeyParams} {inputs : List (CircuitInput Fp)}
    {tables : Array FixedTables.Table} {k : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (h : FormalKey.formalKeyOf params inputs tables = .ok k)
    (hsys : k.toPinnedSystem = some sys) :
    Pinned.noFixedOk k = true ↔ k.preprocessedCommit = none := by
  obtain ⟨hchk, -, -, -⟩ := FormalKey.formalKeyOf_checks h
  obtain ⟨-, hsi, -⟩ := FormalKey.toPinnedSystem_fields hsys
  have hpi : k.preprocessedIndices = FormalKey.prepIndices k.circuits :=
    FormalKey.formalKeyOf_indices h
  constructor
  · intro hnf
    have hnf' : sys.preprocessedIndices.all Option.isNone = true := by
      simpa [Pinned.noFixedOk, hsys] using hnf
    rcases FormalKey.formalKeyOf_commit h hsys with ⟨-, hnone⟩ | ⟨hallFalse, -⟩
    · exact hnone
    · exfalso
      have hnotAll : ∃ c ∈ k.circuits, (c.preprocessedHeight == 0) ≠ true := by
        by_contra hno
        have hall : k.circuits.all (·.preprocessedHeight == 0) = true :=
          Array.all_eq_true_iff_forall_mem.mpr fun c hc => by
            by_contra hne
            exact hno ⟨c, hc, hne⟩
        rw [hall] at hallFalse
        cases hallFalse
      obtain ⟨c, hc, hne⟩ := hnotAll
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hc
      have hne0 : (k.circuits[i].preprocessedHeight != 0) = true := by
        cases h0 : (k.circuits[i].preprocessedHeight == 0)
        · simp [bne, h0]
        · exact absurd h0 hne
      have hsome : ((FormalKey.prepIndices k.circuits).getD i none).isSome = true := by
        rw [FormalKey.prepIndices_getD_isSome k.circuits hi, hne0]
      have hnoneI : sys.preprocessedIndices.getD i none = none :=
        VerifyBytesPinnedNoFixed.preprocessedIndices_getD_eq_none hnf' i
      rw [hsi, hpi] at hnoneI
      rw [hnoneI] at hsome
      cases hsome
  · intro hnone
    have hall : k.preprocessedIndices.all Option.isNone = true :=
      PinnedKeyCoverage.Key.trailerOk_none (PinnedKeyCoverage.Key.trailerOk_of_check hchk) hnone
    simp [Pinned.noFixedOk, hsys, hsi, hall]

/-- Wire, structural, and round-trip checks of any key returned by `FormalKey.keyOfPlan`. -/
theorem keyOfPlan_checks {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    {bc : Execution.Bytecode Fp} {callableId : String → Nat}
    {plan : Grouping.Plan source id} {key : Key}
    (h : FormalKey.keyOfPlan bc callableId plan = .ok key) :
    key.check = true ∧ key.wireOk = true ∧ key.params = FormalKey.batchKeyParams ∧
      decodeKey (encodeKey key) = some key := by
  unfold FormalKey.keyOfPlan at h
  cases hfm : FormalKey.fixedMapsOf bc with
  | error e => simp only [hfm, bind, Except.bind] at h; cases h
  | ok fixedMaps =>
    simp only [hfm, bind, Except.bind] at h
    cases hk : FormalKey.formalKeyOf FormalKey.batchKeyParams
        (lowerPlanFunctionsOrdered callableId plan ++
          lowerFixedTables (F := Fp) fixedMaps FormalKey.batchKeyParams.logBlowup ++
          lowerRomCircuitsWithLayout (F := Fp) (FormalKey.romWidthsOfPlan bc plan) true .vectorized)
        (FormalKey.fixedSourceOf ZMod.val bc).fixedTables with
    | error e => simp only [hk] at h; cases h
    | ok k =>
      simp only [hk] at h
      split at h
      · cases h
        obtain ⟨hchk, hwire, hparams, -⟩ := FormalKey.formalKeyOf_checks hk
        exact ⟨hchk, hwire, hparams, FormalKey.formalKeyOf_decode hk⟩
      · cases h

/-- For a key computed by `FormalKey.keyOfPlan` with pinned system `sys`, `Pinned.noFixedOk key`
holds if and only if `key.preprocessedCommit = none`. -/
theorem keyOfPlan_noFixedOk_iff {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    {bc : Execution.Bytecode Fp} {callableId : String → Nat}
    {plan : Grouping.Plan source id} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (h : FormalKey.keyOfPlan bc callableId plan = .ok key)
    (hsys : key.toPinnedSystem = some sys) :
    Pinned.noFixedOk key = true ↔ key.preprocessedCommit = none := by
  unfold FormalKey.keyOfPlan at h
  cases hfm : FormalKey.fixedMapsOf bc with
  | error e => simp only [hfm, bind, Except.bind] at h; cases h
  | ok fixedMaps =>
    simp only [hfm, bind, Except.bind] at h
    cases hk : FormalKey.formalKeyOf FormalKey.batchKeyParams
        (lowerPlanFunctionsOrdered callableId plan ++
          lowerFixedTables (F := Fp) fixedMaps FormalKey.batchKeyParams.logBlowup ++
          lowerRomCircuitsWithLayout (F := Fp) (FormalKey.romWidthsOfPlan bc plan) true .vectorized)
        (FormalKey.fixedSourceOf ZMod.val bc).fixedTables with
    | error e => simp only [hk] at h; cases h
    | ok k =>
      simp only [hk] at h
      split at h
      · cases h
        exact noFixedOk_iff_commit_none_of_formalKeyOf hk hsys
      · cases h

/-- When `FormalKey.keyOfPlan` produces a key with fixed tables (`Pinned.noFixedOk key = false`),
the fixed trace `FixedTables.fixedTrace sys (fixedSourceOf ZMod.val bc).fixedTables` passes
`Exec.Stark.fixedTraceOk`. -/
theorem keyOfPlan_fixedTraceOk {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    {bc : Execution.Bytecode Fp} {callableId : String → Nat}
    {plan : Grouping.Plan source id} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (h : FormalKey.keyOfPlan bc callableId plan = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hfix : Pinned.noFixedOk key = false) :
    Exec.Stark.fixedTraceOk sys
      (FixedTables.fixedTrace sys (FormalKey.fixedSourceOf ZMod.val bc).fixedTables) = true := by
  unfold FormalKey.keyOfPlan at h
  cases hfm : FormalKey.fixedMapsOf bc with
  | error e => simp only [hfm, bind, Except.bind] at h; cases h
  | ok fixedMaps =>
    simp only [hfm, bind, Except.bind] at h
    cases hk : FormalKey.formalKeyOf FormalKey.batchKeyParams
        (lowerPlanFunctionsOrdered callableId plan ++
          lowerFixedTables (F := Fp) fixedMaps FormalKey.batchKeyParams.logBlowup ++
          lowerRomCircuitsWithLayout (F := Fp) (FormalKey.romWidthsOfPlan bc plan) true .vectorized)
        (FormalKey.fixedSourceOf ZMod.val bc).fixedTables with
    | error e => simp only [hk] at h; cases h
    | ok k =>
      simp only [hk] at h
      split at h
      · cases h
        obtain ⟨-, -, -, hfc⟩ := FormalKey.formalKeyOf_checks hk
        rcases hfc with hnone | ⟨sysT, hsysT, hcheck⟩
        · have hnf := (noFixedOk_iff_commit_none_of_formalKeyOf hk hsys).mpr hnone
          rw [hnf] at hfix
          cases hfix
        · obtain ⟨sys', hsys', hTok, -⟩ := FixedTables.fixedCheck_spec hcheck
          rw [hsys] at hsys'
          cases hsys'
          obtain ⟨c1, i1, -⟩ := FormalKey.toPinnedSystem_fields hsysT
          obtain ⟨c2, i2, -⟩ := FormalKey.toPinnedSystem_fields hsys
          have hc : sysT.circuits = sys.circuits := c1.trans c2.symm
          have hi : sysT.preprocessedIndices = sys.preprocessedIndices := i1.trans i2.symm
          rwa [FormalKey.fixedTrace_congr hc hi] at hTok
      · cases h

/-- **Unpacking `formalKeyOfCertOfAny` (fixed and table-free)**: recovers the callable index,
`FormalKey.keyOfPlan`, `PlanKeyFacts`, `key.check`, `key.wireOk`, wire round-trip
`decodeKey (encodeKey key) = some key`, `FixedTableSem`, and the exact fixed-vs-noFixed
dichotomy. -/
theorem formalKeyOfCertOfAny_ok {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest}
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys) :
    let bc := certBytecodeOf cert ex
    let T := FixedTables.fixedTrace sys (FormalKey.fixedSourceOf ZMod.val bc).fixedTables
    FormalKey.callableIndexOf bc entry = entryIdx ∧
    FormalKey.keyOfPlan bc (FormalKey.callableIndexOf bc) cert.plan = .ok key ∧
    key.check = true ∧
    key.wireOk = true ∧
    decodeKey (encodeKey key) = some key ∧
    ∃ fixedMaps,
      FormalKey.fixedMapsOf bc = .ok fixedMaps ∧
      FormalKey.PlanKeyFacts key cert.plan (FormalKey.callableIndexOf bc) fixedMaps
        (FormalKey.romWidthsOfPlan bc cert.plan) ∧
      FixedTableSem sys T (Depth.system cert.cfg cert.prepared.system)
        (FormalKey.callableIndexOf bc)
        (lowerPlanFunctionsOrdered (FormalKey.callableIndexOf bc) cert.plan).length
        (lowerFixedTables (F := Fp) fixedMaps 2) ∧
      ((Pinned.noFixedOk key = false ∧
          key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
          Exec.Stark.fixedTraceOk sys T = true) ∨
        (Pinned.noFixedOk key = true ∧
          key.preprocessedCommit = none ∧
          ∀ (i : Nat) (hi : i < (lowerFixedTables (F := Fp) fixedMaps 2).length),
            ((lowerFixedTables (F := Fp) fixedMaps 2)[i]'hi).preprocessed.height = 0)) := by
  intro bc T
  unfold formalKeyOfCertOfAny at hk
  dsimp only at hk
  split at hk
  · rename_i hentry
    have hentryEq : FormalKey.callableIndexOf bc entry = entryIdx := beq_iff_eq.mp hentry
    have hkp : FormalKey.keyOfPlan bc (FormalKey.callableIndexOf bc) cert.plan = .ok key := hk
    obtain ⟨hchk, hwire, -, hdec⟩ := keyOfPlan_checks hkp
    obtain ⟨fm, hfm, P⟩ := FormalKey.keyOfPlan_spec hkp
    obtain ⟨fm', hfm', hcom, hfix⟩ := FormalKey.keyOfPlan_fixedTableSem hkp hsys
    rw [hfm] at hfm'
    cases hfm'
    have hnfIff := keyOfPlan_noFixedOk_iff hkp hsys
    refine ⟨hentryEq, hkp, hchk, hwire, hdec, fm, hfm, P, ?_, ?_⟩
    · unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold FormalKey.FixedTableSem FormalKey.fixedRowFp at hfix
      exact hfix
    · rcases hcom with hsome | ⟨hnone, hzero⟩
      · have hnf : Pinned.noFixedOk key = false := by
          cases h : Pinned.noFixedOk key
          · rfl
          · have hn := hnfIff.mp h
            rw [hn] at hsome
            cases hsome
        exact Or.inl ⟨hnf, hsome, keyOfPlan_fixedTraceOk hkp hsys hnf⟩
      · exact Or.inr ⟨hnfIff.mpr hnone, hnone, hzero⟩
  · cases hk

/-- Runnable key-safety check bundling every CertiFRI soundness precondition on a pinned key. -/
def contractKeySafetyOk (key : Key) : Bool :=
  Pinned.keyOk key && Pinned.keyedBaseOk key && Pinned.keyedPlainOk key &&
    key.params.logBlowup == 2 && decide (128 ≤ key.params.numQueries) &&
    key.params.queryPowBits == 20

/-- Unpacking `contractKeySafetyOk key = true` into the six CertiFRI soundness hypotheses. -/
theorem contractKeySafetyOk_spec {key : Key} (h : contractKeySafetyOk key = true) :
    Pinned.keyOk key = true ∧
    Pinned.keyedBaseOk key = true ∧
    Pinned.keyedPlainOk key = true ∧
    key.params.logBlowup = 2 ∧
    128 ≤ key.params.numQueries ∧
    key.params.queryPowBits = 20 := by
  simp only [contractKeySafetyOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## Seam 1: Input-Dependent Output `ContractProgramLink` & Accepted-Batch Bridge -/

/-- Transport a `Generic.Specialized` + `GenericArtifact` along an equality of entry lists. -/
def transportGenericArtifact {F : Type} [Field F] [DecidableEq F]
    {source : Generic.Source F} {e₁ e₂ : List String} (h : e₁ = e₂)
    (specialized : Generic.Specialized source e₁)
    (compiled : GenericArtifact specialized) :
    Σ s : Generic.Specialized source e₂, GenericArtifact s := by
  subst h
  exact ⟨specialized, compiled⟩

/-- Package a single-entry `CompiledCertOf` over `prepared.environment.source` as an
`Aiur.Optimized.ModulesArtifact prepared`. -/
def toModulesArtifact {moduleProg : Aiur.Modules.Program Fp}
    (prepared : Aiur.Modules.Prepared moduleProg) {entry : String}
    {id : String → Except String Nat}
    (hentries : prepared.entries = [entry])
    (cert : CompiledCertOf prepared.environment.source entry id) :
    ModulesArtifact prepared :=
  let pair := transportGenericArtifact hentries.symm cert.specialized cert.compiled
  ⟨pair.1, pair.2⟩

/-- When `prepared.selections = [sel]`, `prepared.entries = [sel.resolved.name]` and
`prepared.find? sel.external = some sel`. -/
theorem modules_entries_singleton {moduleProg : Aiur.Modules.Program Fp}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.selections = [sel]) :
    prepared.entries = [sel.resolved.name] ∧ prepared.find? sel.external = some sel := by
  constructor
  · simp [Aiur.Modules.Prepared.entries, hsel]
  · simp [Aiur.Modules.Prepared.find?, hsel]

/-- The lowered system of a compiled certificate at the production batch parameters. -/
abbrev loweredOfCert {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (fixedMaps : List FixedMapMeta) (romWidths : List Nat) :
    List (CompiledCircuit Fp) :=
  lowerFullSystem callableId cert.plan fixedMaps romWidths 2 true 3 .vectorized

/-- **Input-dependent root-message facts of `entry`** on every public statement `p : Pub`:
generalizes `ProgramBridge.RootFactsOf` so `outputOf p` and `resultOf p` depend on `p`. -/
structure ContractRootFacts {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (idx : ℕ) (Pub : Type)
    (argsOf : Pub → List (SourceValue Fp))
    (outputOf : Pub → WireValue Fp)
    (resultOf : Pub → Value Fp)
    (wordsOf : Pub → List Fp) where
  rootOf : Pub → Message Fp
  wiresOf : Pub → List (WireValue Fp)
  signed : ∀ p, Erasure.Signed cert.compiled.system ⟨entry, wiresOf p, outputOf p⟩
  rooted : ∀ p, Depth.erase cert.cfg (rootOf p) =
    Erasure.message cert.compiled.system ⟨entry, wiresOf p, outputOf p⟩
  outside : ∀ p, (rootOf p).channel ∉ cert.cfg.names
  arguments : ∀ p, DecodesValues cert.specialized.program.enums (wiresOf p)
    (entryValues (argsOf p))
  decoded : ∀ p, (outputOf p).decode cert.specialized.program.enums = some (resultOf p)
  rootEncode : ∀ p, trimZeros (encode callableId (rootOf p)) =
    trimZeros (claimFpOf idx (wordsOf p))
  shaped : ∀ p, Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
    callableId (rootOf p) (2 ^ 63) = true
  ctxEmpty : ∀ p, (Depth.system cert.cfg cert.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootOf p) = .ok ()

/-- **The link between a pinned verifying key and a smart-contract entry `entry` of `source`**,
with input-dependent public outputs `outputOf p` / `resultOf p` and supporting both fixed-table
(`FixedTables.fixedTrace`) and table-free (`VerifyBytesPinnedNoFixed.emptyTrace`) keys. -/
structure ContractProgramLink (source : Generic.Source Fp) (entry : String) (key : Key)
    (sys : CertiFri.Stark.System Goldilocks Digest) (T : FixedTrace Goldilocks) (idx : ℕ)
    (Pub : Type)
    (argsOf : Pub → List (SourceValue Fp))
    (outputOf : Pub → WireValue Fp)
    (resultOf : Pub → Value Fp)
    (wordsOf : Pub → List Fp) where
  id : String → Except String Nat
  cert : CompiledCertOf source entry id
  callableId : String → Nat
  idOk : ∀ x n, id x = .ok n → n = callableId x
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  names : (circuitNames cert.plan).Nodup
  romNodup : romWidths.Nodup
  romWidthsLt : ∀ w ∈ romWidths, w < 2 ^ 63
  memWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  enables : ∀ c ∈ allChips cert.plan, checkChipEnables c = true
  keyRom : ∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths
  sem : KeyGraphSem sys (loweredOfCert cert callableId fixedMaps romWidths)
  fixedSem : FixedTableSem sys T (Depth.system cert.cfg cert.prepared.system)
    callableId
    (lowerPlanFunctionsOrdered callableId cert.plan).length
    (lowerFixedTables (F := Fp) fixedMaps 2)
  romLanes : ∀ (j : ℕ) (hj : j < romWidths.length),
    romLayoutLanes .vectorized romWidths[j] ≤
      keyCircuitRowWeight (key.circuits.getD
        ((lowerPlanFunctionsOrdered callableId cert.plan).length +
          (lowerFixedTables (F := Fp) fixedMaps 2).length + j) default)
  rootOf : Pub → Message Fp
  wiresOf : Pub → List (WireValue Fp)
  signed : ∀ p, Erasure.Signed cert.compiled.system ⟨entry, wiresOf p, outputOf p⟩
  rooted : ∀ p, Depth.erase cert.cfg (rootOf p) =
    Erasure.message cert.compiled.system ⟨entry, wiresOf p, outputOf p⟩
  outside : ∀ p, (rootOf p).channel ∉ cert.cfg.names
  arguments : ∀ p, DecodesValues cert.specialized.program.enums (wiresOf p)
    (entryValues (argsOf p))
  decoded : ∀ p, (outputOf p).decode cert.specialized.program.enums = some (resultOf p)
  rootEncode : ∀ p, trimZeros (encode callableId (rootOf p)) =
    trimZeros (claimFpOf idx (wordsOf p))
  shaped : ∀ p, Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
    callableId (rootOf p) (2 ^ 63) = true
  ctxEmpty : ∀ p, (Depth.system cert.cfg cert.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootOf p) = .ok ()

/-- The canonical fixed trace associated with `(key, sys, bc)`: `VerifyBytesPinnedNoFixed.emptyTrace`
when `Pinned.noFixedOk key = true`, and `FixedTables.fixedTrace` of `bc`'s fixed tables otherwise. -/
def contractFixedTrace (key : Key) (sys : CertiFri.Stark.System Goldilocks Digest)
    (bc : Execution.Bytecode Fp) : FixedTrace Goldilocks :=
  if Pinned.noFixedOk key then
    VerifyBytesPinnedNoFixed.emptyTrace sys
  else
    FixedTables.fixedTrace sys (FormalKey.fixedSourceOf ZMod.val bc).fixedTables

/-- **Build `ContractProgramLink` from any `CompiledCertOf` whose `id = buildIdOf`**, handling
both fixed-table (`noFixedOk key = false`) and table-free (`noFixedOk key = true`) keys. -/
theorem contractProgramLink_of_formalKey_of_id {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest} {Pub : Type}
    {argsOf : Pub → List (SourceValue Fp)}
    {outputOf : Pub → WireValue Fp}
    {resultOf : Pub → Value Fp}
    {wordsOf : Pub → List Fp}
    (hid : id = FormalKey.buildIdOf (certBytecodeOf cert ex))
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : ContractRootFacts cert (FormalKey.callableIndexOf (certBytecodeOf cert ex)) entryIdx
      Pub argsOf outputOf resultOf wordsOf) :
    let T := contractFixedTrace key sys (certBytecodeOf cert ex)
    ((Pinned.noFixedOk key = false ∧
        key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
        Exec.Stark.fixedTraceOk sys T = true) ∨
      (Pinned.noFixedOk key = true ∧
        key.preprocessedCommit = none ∧
        T = VerifyBytesPinnedNoFixed.emptyTrace sys)) ∧
    ∃ L : ContractProgramLink source entry key sys T entryIdx Pub
      argsOf outputOf resultOf wordsOf,
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  obtain ⟨-, -, -, -, -, fm, -, P, hfixOrig, hmode⟩ := formalKeyOfCertOfAny_ok hk hsys
  have hidOk : ∀ x n, id x = .ok n → n = FormalKey.callableIndexOf (certBytecodeOf cert ex) x :=
    fun x n h => buildIdOf_ok (hid ▸ h)
  have hsem := FormalKey.keyGraphSem_of_refines P.refines hsys
  have hfixedSem : FixedTableSem sys T (Depth.system cert.cfg cert.prepared.system)
      (FormalKey.callableIndexOf (certBytecodeOf cert ex))
      (lowerPlanFunctionsOrdered (FormalKey.callableIndexOf (certBytecodeOf cert ex))
        cert.plan).length
      (lowerFixedTables (F := Fp) fm 2) := by
    rcases hmode with ⟨hnf, -, -⟩ | ⟨hnf, -, hzero⟩
    · have hTeq : T = FixedTables.fixedTrace sys
          (FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables := by
        simp [T, contractFixedTrace, hnf]
      rw [hTeq]
      exact hfixOrig
    · intro i hi hpos
      have h0 := hzero i hi
      omega
  refine ⟨?_, ⟨{
    id := id
    cert := cert
    callableId := FormalKey.callableIndexOf (certBytecodeOf cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold FormalKey.keyNodeVal FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := hfixedSem
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl⟩⟩
  rcases hmode with ⟨hnf, hcom, hTok⟩ | ⟨hnf, hnone, -⟩
  · have hTeq : T = FixedTables.fixedTrace sys
        (FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables := by
      simp [T, contractFixedTrace, hnf]
    exact Or.inl ⟨hnf, hTeq.symm ▸ hcom, hTeq.symm ▸ hTok⟩
  · exact Or.inr ⟨hnf, hnone, by simp [T, contractFixedTrace, hnf]⟩

/-- **Build `ContractProgramLink` from `buildExportedOf`, `exportExecution`, `formalKeyOfCertOfAny`,
`key.toPinnedSystem = some sys`, and `ContractRootFacts`**, handling both fixed-table and
table-free keys. -/
theorem contractProgramLink_of_formalKey {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    {sys : CertiFri.Stark.System Goldilocks Digest} {Pub : Type}
    {argsOf : Pub → List (SourceValue Fp)}
    {outputOf : Pub → WireValue Fp}
    {resultOf : Pub → Value Fp}
    {wordsOf : Pub → List Fp}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOfAny cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : ContractRootFacts cert (FormalKey.callableIndexOf (certBytecodeOf cert ex)) entryIdx
      Pub argsOf outputOf resultOf wordsOf) :
    let T := contractFixedTrace key sys (certBytecodeOf cert ex)
    ((Pinned.noFixedOk key = false ∧
        key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
        Exec.Stark.fixedTraceOk sys T = true) ∨
      (Pinned.noFixedOk key = true ∧
        key.preprocessedCommit = none ∧
        T = VerifyBytesPinnedNoFixed.emptyTrace sys)) ∧
    ∃ L : ContractProgramLink source entry key sys T entryIdx Pub
      argsOf outputOf resultOf wordsOf,
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  obtain ⟨ex', hex', hid⟩ := buildExportedOf_id hb
  rw [hex] at hex'
  cases hex'
  exact contractProgramLink_of_formalKey_of_id hid hk hsys R

/-- **An accepted base-field batch statement gives accepted memo rows** for any
`ContractProgramLink`: a valid ROM of at most `2 ^ 39` entries and at most `2 ^ 39` weighted rows
passing `L.cert.plan.checkMemo` for `L.rootOf p`. -/
theorem memoFacts_of_fieldPlainBase {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {idx : ℕ} {Pub : Type}
    {argsOf : Pub → List (SourceValue Fp)}
    {outputOf : Pub → WireValue Fp}
    {resultOf : Pub → Value Fp}
    {wordsOf : Pub → List Fp}
    (L : ContractProgramLink source entry key sys T idx Pub argsOf outputOf resultOf wordsOf)
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp)),
      rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
      L.cert.plan.checkMemo (Erasure.rawROM rom) (L.rootOf p) rows = .ok () := by
  set lowered := loweredOfCert L.cert L.callableId L.fixedMaps L.romWidths with hlowered
  obtain ⟨t, hsat⟩ := loweredSystemSatisfiedSharded_of_fieldPlainBase L.callableId L.cert.plan
    L.fixedMaps L.romWidths 2 true 3 .vectorized (L.rootOf p) L.sem L.fixedSem hheights htwo
    hclaims (L.rootEncode p).symm L.enables (msgLedger_boundaryOk hmsg) h
  obtain ⟨ivlsOf, hEq, hdisj⟩ := msgLedger_eq_memsegPreambleLedger hmsg L.romNodup L.keyRom
  rw [hEq] at hsat
  set traces := shardTraces sys pre t lowered.length with htraces
  have hp16 : 16 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have h63lt : 2 ^ 63 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have hn : lowered.length = (lowerPlanFunctionsOrdered L.callableId L.cert.plan).length +
      (lowerFixedTables (F := Fp) L.fixedMaps 2).length + L.romWidths.length := by
    simp [hlowered, loweredOfCert, lowerFullSystem_eq_map, lowerRomCircuitsWithLayout_eq]
    omega
  have hromCnt := romEntries_romShardsOf_forall₂ sys pre t L.callableId L.cert.plan L.fixedMaps
    2 key lowered.length L.romWidths .vectorized Aiur.Library.U32.Goldilocks.modulus
    (by norm_num [Aiur.Library.U32.Goldilocks.modulus]) hn L.romLanes hrows
  have hvalid := extractWidthROMSharded_valid_segmented_zmod hp16 L.callableId L.idOk L.cert.plan
    L.fixedMaps L.romWidths L.romNodup (fun w hw => lt_trans (L.romWidthsLt w hw) h63lt) 2 3
    .vectorized (L.rootOf p) ivlsOf (fun w _ => hdisj w) traces hsat hromCnt
  have hctx : (Depth.system L.cert.cfg L.cert.prepared.system).checkContext
      (Erasure.rawROM (extractWidthROMSharded L.romWidths .vectorized
        (romShardsOf L.callableId L.cert.plan L.fixedMaps 2 traces))) (L.rootOf p) = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := Aiur.Circuit.System.checkContext_iff.mp (L.ctxEmpty p)
    exact Aiur.Circuit.System.checkContext_iff.mpr
      ⟨hformed, hpub, Erasure.rawROM_valid hvalid, hwf⟩
  have hlen : ∀ ci (hci : ci < lowered.length),
      lowered[ci].lookups.length = (sys.circuits.getD ci default).graph.lookups.size := by
    intro ci hci
    have := (L.sem.lookups ci hci (RingHom.id Fp)
      ⟨#[], #[], #[], #[], #[], #[], #[], 0, 0, 0⟩).length_eq
    simpa using this.symm
  have hbud : shardedBudget lowered traces < 2 ^ 63 := by
    have := shardedBudget_shardTraces_le sys pre t lowered hlen
    rw [htraces]
    omega
  obtain ⟨wrows, hwlen, hmemo⟩ := lowerFullSystem_satisfied_implies_checkMemo_sharded
    L.callableId L.idOk L.cert.plan L.cert.wellFormedActivation L.names L.fixedMaps L.romWidths
    2 true 3 .vectorized (L.rootOf p) _ traces hsat goldilocks_smallCast_63
    goldilocks_sixteen_lt_63 hbud L.romWidthsLt L.memWidth (L.shaped p) hctx
  have hrowsLen : wrows.length ≤ 2 ^ 39 :=
    hwlen.trans ((shardedRows_fnShardsOf_le _ _ _).trans
      (shardedRows_shardTraces_le_of_batchRowsOk key sys pre t _ hrows))
  have hromLen := romEntries_romShardsOf_le sys pre t L.callableId L.cert.plan L.fixedMaps 2 key
    lowered.length L.romWidths .vectorized L.romLanes hrows
  exact ⟨_, wrows, hvalid, hromLen, hrowsLen, hmemo⟩

private theorem accepted_of_generic {source : Generic.Source Fp} {e₁ e₂ : List String}
    (heq : e₁ = e₂)
    {specialized : Generic.Specialized source e₁}
    {compiled : GenericArtifact specialized}
    {physical : Physical.Prepared compiled.artifact}
    {dcfg : Depth.Config} {id : String → Except String Nat}
    {plan : Grouping.Plan (Depth.system dcfg physical.system) id}
    {entry : String} {rom : WidthROM Fp}
    {wires : List (WireValue Fp)} {output : WireValue Fp}
    {root : Message Fp} {rows : List (WeightedRow Fp)}
    {args : List (SourceValue Fp)} {result : Value Fp}
    (hcert : Physical.Prepared.DepthCertified compiled physical dcfg)
    (hbits : dcfg.bits ≤ 24)
    (hact : plan.WellFormedActivation)
    (hsigned : Erasure.Signed compiled.system ⟨entry, wires, output⟩)
    (hrooted : Depth.erase dcfg root = Erasure.message compiled.system ⟨entry, wires, output⟩)
    (hmemo : plan.checkMemo (Erasure.rawROM rom) root rows = .ok ())
    (hargs : DecodesValues specialized.program.enums wires (entryValues args))
    (hdec : output.decode specialized.program.enums = some result) :
    ∃ (specialized' : Generic.Specialized source e₂)
      (compiled' : GenericArtifact specialized')
      (physical' : Physical.Prepared compiled'.artifact)
      (plan' : Grouping.Plan (Depth.system dcfg physical'.system) id),
      Physical.Prepared.DepthCertified compiled' physical' dcfg ∧
      dcfg.bits ≤ 24 ∧
      plan'.WellFormedActivation ∧
      Erasure.Signed compiled'.system ⟨entry, wires, output⟩ ∧
      Depth.erase dcfg root = Erasure.message compiled'.system ⟨entry, wires, output⟩ ∧
      plan'.checkMemo (Erasure.rawROM rom) root rows = .ok () ∧
      DecodesValues specialized'.program.enums wires (entryValues args) ∧
      output.decode specialized'.program.enums = some result := by
  subst heq
  exact ⟨specialized, compiled, physical, plan, hcert, hbits, hact, hsigned, hrooted,
    hmemo, hargs, hdec⟩

/-- **Lift an accepted base-field batch statement into `IxCC.AiurBackend.Claim.Accepted`**:
connects `ContractProgramLink` and `BatchStatementHoldsFieldPlainBase` directly to the certified
`IxCCAiur` claim interface (`Claim.Accepted`, `TypedClaim.typed_accepted_nat`,
`TypedClaim.typed_accepted_enum`, etc.). -/
theorem accepted_of_fieldPlainBase {moduleProg : Aiur.Modules.Program Fp}
    (prepared : Aiur.Modules.Prepared moduleProg)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    (hentries : prepared.entries = [sel.resolved.name])
    {i : Nat}
    (hname : sel.resolved.name = Lower.qualified (Lower.entryName i))
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {idx : ℕ} {Pub : Type}
    {argsOf : Pub → List (SourceValue Fp)}
    {outputOf : Pub → WireValue Fp}
    {resultOf : Pub → Value Fp}
    {wordsOf : Pub → List Fp}
    (L : ContractProgramLink prepared.environment.source sel.resolved.name key sys T idx Pub
      argsOf outputOf resultOf wordsOf)
    {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      B pre)
    (hmsg : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    Claim.Accepted prepared i (argsOf p) (resultOf p) := by
  obtain ⟨rom, rows, hvalid, -, hrowsLen, hmemo⟩ :=
    memoFacts_of_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨specialized', compiled', physical', plan', hcert', hbits', hact', hsigned', hrooted',
      hmemo', hargs', hdec'⟩ :=
    accepted_of_generic hentries.symm
      L.cert.depthCertified L.cert.bitsLe24 L.cert.wellFormedActivation
      (L.signed p) (L.rooted p) hmemo (L.arguments p) (L.decoded p)
  exact ⟨L.id, ⟨specialized', compiled'⟩, physical', L.cert.cfg, plan', external, sel,
    rom, L.wiresOf p, outputOf p, L.rootOf p, rows,
    hcert', hbits', hact', hsel, hname, hvalid, hsigned', hrooted',
    L.outside p, hrowsLen, hmemo', hargs', hdec'⟩

/-- **Accepted batch facts for keys with fixed tables (`noFixedOk key = false`)**:
extracts `messagesOk`, `batchRowsOk`, `hheights`, `htwo`, `hlk`, and `batchClaimsFp` from
`verifyBytesPinnedOf` on `encodeKey (keyWith key d)`, `batchPolicyOk`, and `ClaimsFor`. -/
theorem factsOf_accepted_fixed {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    Pinned.messagesOk key pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx ws, ClaimsFor idx ws o.1 → batchClaimsFp pre = [claimFpOf idx ws]) := by
  have hsys : ∀ d', (keyWith key d').toPinnedSystem = some (sys.withFixedCommit d') :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [Pinned.batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    have := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx ws ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, batchClaimsFp_eq, hcl]
    simp [hcc]

/-- **Accepted batch facts for table-free keys (`noFixedOk key = true`)**:
extracts `messagesOk`, `batchRowsOk`, `hheights`, `htwo`, `hlk`, and `batchClaimsFp` from
`verifyBytesPinnedOf` on `encodeKey key`, `batchPolicyOk`, and `ClaimsFor`. -/
theorem factsOf_accepted_noFixed {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest}
    (hks : key.toPinnedSystem = some sys)
    (hdecK : decodeKey (encodeKey key) = some key)
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey key)
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    Pinned.messagesOk key pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx ws, ClaimsFor idx ws o.1 → batchClaimsFp pre = [claimFpOf idx ws]) := by
  have htwoRaw := VerifyBytesPinnedNoFixed.twoAdic_of_verifyBytesPinnedOf_key hdecK hks hfixed hacc
  have htwo : ∀ q ∈ shardPairs (pinnedBatchOf o.2.2).batch.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) :=
    fun q hq => by have := htwoRaw q hq; omega
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  have hheights := VerifyBytesPinnedNoFixed.heights_of_pinnedBatchCheckOf hchk
  simp only [Pinned.batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, ?_, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [hpb]; exact hheights
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    have := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx ws ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, batchClaimsFp_eq, hcl]
    simp [hcc]

/-! ## Seam 3: Runnable Scalar-Field & Return-Value Root Checks -/

section RootHelpers

private theorem checkNames_fieldTuple (decls : Declarations) (n : ℕ) :
    (fieldTupleTy n).checkNames decls = .ok () := by
  have key : ∀ k, List.foldlM (fun _ a => Ty.checkNames decls a) PUnit.unit
      (List.replicate k Ty.field) = .ok () := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.foldlM_cons, Ty.checkNames]
      exact ih
  unfold fieldTupleTy
  rw [Ty.checkNames]
  simpa using key n

private theorem layoutWith_fieldTuple (resolve : String → Except DeclError Layout) (n : ℕ) :
    (fieldTupleTy n).layoutWith resolve = .ok (.tuple (List.replicate n .field)) := by
  unfold fieldTupleTy
  rw [Ty.layoutWith]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.mapM_cons] at ih ⊢
    rw [Ty.layoutWith]
    revert ih
    cases h : List.mapM (Ty.layoutWith resolve) (List.replicate n Ty.field) <;>
      simp [bind, Except.bind, pure, Except.pure]

private theorem layout_fieldTuple (decls : Declarations) (n : ℕ) :
    decls.layout (fieldTupleTy n) = .ok (.tuple (List.replicate n .field)) := by
  unfold Declarations.layout
  rw [checkNames_fieldTuple]
  show Declarations.expand decls (decls.length + 1) (fieldTupleTy n) = _
  rw [Declarations.expand]
  exact layoutWith_fieldTuple _ n

private theorem decodeList_fields (ws : List Fp) :
    Layout.decodeList (List.replicate ws.length Layout.field) ws = some (ws.map Value.field) := by
  induction ws with
  | nil => rw [List.length_nil, List.replicate_zero, Layout.decodeList]; rfl
  | cons w ws ih =>
    rw [List.length_cons, List.replicate_succ, Layout.decodeList]
    simp [Aiur.Layout.width, Layout.decode, ih]

private theorem wellFormed_fields {A : Type} (decls : Declarations) (ws : List Fp) :
    (Value.tuple (ws.map Value.field) : Value Fp A).wellFormed decls = true := by
  rw [Value.wellFormed]
  simp only [List.map_map, List.all_eq_true, List.mem_map, Function.comp_apply]
  rintro _ ⟨w, -, rfl⟩
  rw [Value.wellFormed]
  rfl

private theorem type_fields {A : Type} (ws : List Fp) :
    (Value.tuple (ws.map Value.field) : Value Fp A).type = fieldTupleTy ws.length := by
  rw [Value.type, List.map_map]
  unfold fieldTupleTy
  congr 1
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, Function.comp_apply, List.length_cons, List.replicate_succ, ih]
    rw [Value.type]

private theorem decode_fieldTuple (decls : Declarations) (ws : List Fp) :
    WireValue.decode decls ⟨fieldTupleTy ws.length, ws⟩ = some (.tuple (ws.map Value.field)) := by
  unfold WireValue.decode
  simp only [layout_fieldTuple, Except.toOption]
  show (do
    let decoded ← Layout.decode (Layout.tuple (List.replicate ws.length Layout.field)) ws
    if decoded.hasType decls (fieldTupleTy ws.length) then some decoded else none) = _
  rw [Layout.decode, decodeList_fields]
  simp [Value.hasType, wellFormed_fields, bind, pure]
  exact type_fields ws

private theorem pointerFree_fieldTuple (decls : Declarations) (n : ℕ) :
    (fieldTupleTy n).pointerFree decls = true := by
  unfold Ty.pointerFree
  rw [layout_fieldTuple]
  simp only
  rw [Layout.pointerFree]
  simp only [List.map_replicate, List.all_eq_true, List.mem_replicate]
  rintro _ ⟨-, rfl⟩
  rw [Layout.pointerFree]
  rfl

private theorem layout_field (decls : Declarations) :
    decls.layout .field = .ok .field := by
  unfold Declarations.layout
  rw [Ty.checkNames]
  show Declarations.expand decls (decls.length + 1) .field = _
  rw [Declarations.expand, Ty.layoutWith]

private theorem decode_field_wire (decls : Declarations) (x : Fp) :
    WireValue.decode decls ⟨.field, [x]⟩ = some (.field x) := by
  unfold WireValue.decode
  simp only [layout_field, Except.toOption]
  show (do
    let decoded ← Layout.decode .field [x]
    if decoded.hasType decls .field then some decoded else none) = _
  simp [Layout.decode, Value.hasType, Value.type]

private theorem pointerFree_field (decls : Declarations) :
    Ty.field.pointerFree decls = true := by
  unfold Ty.pointerFree
  rw [layout_field]
  simp [Layout.pointerFree]

private theorem shaped_congr {source : Aiur.Circuit.System Fp} {chips : List (Chip Fp)}
    {idOf : String → Nat} {r r' : Message Fp} {bound : ℕ} (hc : r.channel = r'.channel)
    (hs : Erasure.messageShape r = Erasure.messageShape r') :
    Shaped.check source chips idOf r bound = Shaped.check source chips idOf r' bound := by
  unfold Shaped.check Aiur.Tiling.Bridge.channels
  rw [hc, hs]

/-- Scalar `.field` wire arguments for an entry taking `as : List Fp`. -/
def scalarFieldWires (as : List Fp) : List (WireValue Fp) :=
  as.map fun x => ⟨.field, [x]⟩

private theorem scalarFieldWires_shape (as : List Fp) :
    (scalarFieldWires as).map Erasure.shape = List.replicate as.length (.field, 1) := by
  unfold scalarFieldWires
  rw [List.map_map]
  refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
  intro s hs
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
  rfl

private theorem scalarFieldWires_words (as : List Fp) :
    (scalarFieldWires as).flatMap WireValue.words = as := by
  unfold scalarFieldWires
  rw [List.flatMap_map]
  simp

private theorem decodesValues_scalar (decls : Declarations) (as : List Fp) :
    DecodesValues decls (scalarFieldWires as) (entryValues (as.map Value.field)) := by
  unfold DecodesValues scalarFieldWires entryValues
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun x _ => ?_
  rw [decode_field_wire]
  simp [Value.mapAddress]

end RootHelpers

/-! ### 3A. Scalar `Nat^k → Nat` (`rootChecksScalarNatB`, `rootFactsScalarNat_of_checks`) -/

section ScalarNatRootChecks

/-- Source message of a scalar `Nat^k → Nat` entry `entry(a₀, …, a_{k-1} : Fp) -> Fp`. -/
def scalarNatEntryMessage (entry : String) (as : List Fp) (y : Fp) : Message Fp :=
  ⟨entry, scalarFieldWires as, ⟨.field, [y]⟩⟩

/-- Root message of a scalar `Nat^k → Nat` entry in `cert.compiled.system`. -/
def scalarNatRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (as : List Fp) (y : Fp) : Message Fp :=
  Erasure.message cert.compiled.system (scalarNatEntryMessage entry as y)

/-- Runnable root-message check for a scalar `Nat^k → Nat` entry (`entry(a₀..a_{k-1} : Fp) -> Fp`)
evaluated at the all-zero witness. -/
def rootChecksScalarNatB {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (entryIdx arity : Nat) : Bool :=
  let zeroAs := List.replicate arity (0 : Fp)
  let zeroEntry := scalarNatEntryMessage entry zeroAs 0
  let zeroRoot := scalarNatRootMessage cert zeroAs 0
  !cert.cfg.recursive entry &&
    !cert.cfg.names.contains entry &&
    (match cert.compiled.system.findChip? entry with
      | some target => decide (Erasure.messageShape zeroEntry = Erasure.signature target)
      | none => true) &&
    shapedCheckFast (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      zeroRoot (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) zeroRoot with
      | .ok () => true
      | .error _ => false) &&
    callableId entry == entryIdx

private theorem messageShape_scalarNatEntryMessage (entry : String) {as₁ as₂ : List Fp}
    (hlen : as₁.length = as₂.length) (y₁ y₂ : Fp) :
    Erasure.messageShape (scalarNatEntryMessage entry as₁ y₁) =
      Erasure.messageShape (scalarNatEntryMessage entry as₂ y₂) := by
  simp [Erasure.messageShape, Erasure.shape, scalarNatEntryMessage, scalarFieldWires_shape, hlen]

private theorem scalarNatRootMessage_channel {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (as : List Fp) (y : Fp) :
    (scalarNatRootMessage cert as y).channel = entry := by
  unfold scalarNatRootMessage Erasure.message
  split <;> rfl

private theorem messageShape_scalarNatRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    {as₁ as₂ : List Fp} (hlen : as₁.length = as₂.length) (y₁ y₂ : Fp) :
    Erasure.messageShape (scalarNatRootMessage cert as₁ y₁) =
      Erasure.messageShape (scalarNatRootMessage cert as₂ y₂) := by
  simp only [scalarNatRootMessage, Erasure.message, scalarNatEntryMessage]
  by_cases h : Erasure.dynamic cert.compiled.system entry = true <;>
    simp [h, Erasure.messageShape, Erasure.flatten, Erasure.shape, Erasure.pack,
      scalarFieldWires_words, scalarFieldWires_shape, hlen]

private theorem encode_scalarNatRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (as : List Fp) (y : Fp) :
    encode callableId (scalarNatRootMessage cert as y) =
      (1 : Fp) :: (callableId entry : Fp) :: (as ++ [y]) := by
  unfold scalarNatRootMessage Erasure.message
  split <;>
    simp [encode, Erasure.flatten, scalarNatEntryMessage, scalarFieldWires_words,
      Aiur.Tiling.Bridge.CALL]

private theorem wellFormed_scalarNatRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Declarations) (as : List Fp) (y : Fp) :
    (scalarNatRootMessage cert as y).WellFormed decls := by
  unfold scalarNatRootMessage Erasure.message
  split
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [Erasure.flatten, List.mem_singleton] at ha
      subst ha
      exact ⟨_, decode_fieldTuple decls ((scalarNatEntryMessage entry as y).args.flatMap
        WireValue.words)⟩
    · exact ⟨_, decode_fieldTuple decls ((scalarNatEntryMessage entry as y).result.words)⟩
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [scalarNatEntryMessage, scalarFieldWires, List.mem_map] at ha
      obtain ⟨x, _, rfl⟩ := ha
      exact ⟨_, decode_field_wire decls x⟩
    · exact ⟨_, decode_field_wire decls y⟩

private theorem publicArguments_scalarNatRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Declarations) (as : List Fp) (y : Fp) :
    (scalarNatRootMessage cert as y).PublicArguments decls := by
  intro a ha
  unfold scalarNatRootMessage Erasure.message at ha
  split at ha
  · simp only [Erasure.flatten, List.mem_singleton] at ha
    subst ha
    simpa [Erasure.pack] using pointerFree_fieldTuple decls _
  · simp only [scalarNatEntryMessage, scalarFieldWires, List.mem_map] at ha
    obtain ⟨x, _, rfl⟩ := ha
    exact pointerFree_field decls

private theorem rootChecksScalarNatB_parts {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {entryIdx arity : Nat}
    (h : rootChecksScalarNatB cert callableId entryIdx arity = true) :
    cert.cfg.recursive entry = false ∧
    entry ∉ cert.cfg.names ∧
    Erasure.Signed cert.compiled.system
      (scalarNatEntryMessage entry (List.replicate arity 0) 0) ∧
    Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
      callableId (scalarNatRootMessage cert (List.replicate arity 0) 0) (2 ^ 63) = true ∧
    (Depth.system cert.cfg cert.prepared.system).checkContext
      (Erasure.rawROM ⟨[]⟩) (scalarNatRootMessage cert (List.replicate arity 0) 0) = .ok () ∧
    callableId entry = entryIdx := by
  simp only [rootChecksScalarNatB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hrec, hnames⟩, hsig⟩, hshaped⟩, hctx⟩, hidx⟩ := h
  refine ⟨hrec, ?_, ?_, shapedCheck_of_shaped (shapedCheckFast_spec hshaped), ?_, hidx⟩
  · intro hmem
    rw [List.contains_eq_any_beq] at hnames
    simp only [List.any_eq_false, beq_iff_eq] at hnames
    exact hnames _ hmem rfl
  · intro target ht
    rw [show (scalarNatEntryMessage entry (List.replicate arity 0) 0).channel = entry from rfl] at ht
    rw [ht] at hsig
    exact of_decide_eq_true hsig
  · revert hctx
    cases (Depth.system cert.cfg cert.prepared.system).checkContext (Erasure.rawROM ⟨[]⟩)
        (scalarNatRootMessage cert (List.replicate arity 0) 0) with
    | ok u => intro _; cases u; rfl
    | error _ => intro hc; cases hc

/-- **Certified `ContractRootFacts` for a scalar `Nat^k → Nat` entry**, constructed from the
runnable check `rootChecksScalarNatB cert callableId entryIdx arity = true`. -/
def rootFactsScalarNat_of_checks {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {entryIdx arity : Nat}
    (h : rootChecksScalarNatB cert callableId entryIdx arity = true) :
    ContractRootFacts cert callableId entryIdx
      ({ as : List Fp // as.length = arity } × Fp)
      (fun p => p.1.1.map Value.field)
      (fun p => ⟨.field, [p.2]⟩)
      (fun p => .field p.2)
      (fun p => p.1.1 ++ [p.2]) where
  rootOf := fun p => scalarNatRootMessage cert p.1.1 p.2
  wiresOf := fun p => scalarFieldWires p.1.1
  signed := fun p target ht => by
    show Erasure.messageShape (scalarNatEntryMessage entry p.1.1 p.2) = _
    rw [messageShape_scalarNatEntryMessage entry (p.1.2.trans List.length_replicate.symm) p.2 0]
    exact (rootChecksScalarNatB_parts h).2.2.1 target ht
  rooted := fun p => by
    unfold Depth.erase
    rw [scalarNatRootMessage_channel, (rootChecksScalarNatB_parts h).1]
    rfl
  outside := fun p => by
    rw [scalarNatRootMessage_channel]
    exact (rootChecksScalarNatB_parts h).2.1
  arguments := fun p => decodesValues_scalar _ p.1.1
  decoded := fun p => decode_field_wire cert.specialized.program.enums p.2
  rootEncode := fun p => by
    rw [encode_scalarNatRootMessage, (rootChecksScalarNatB_parts h).2.2.2.2.2]
    rfl
  shaped := fun p => by
    rw [shaped_congr
      ((scalarNatRootMessage_channel cert p.1.1 p.2).trans
        (scalarNatRootMessage_channel cert (List.replicate arity 0) 0).symm)
      (messageShape_scalarNatRootMessage cert (p.1.2.trans List.length_replicate.symm) p.2 0)]
    exact (rootChecksScalarNatB_parts h).2.2.2.1
  ctxEmpty := fun p => by
    obtain ⟨-, -, hrom, hwf⟩ :=
      Aiur.Circuit.System.checkContext_iff.mp (rootChecksScalarNatB_parts h).2.2.2.2.1
    exact Aiur.Circuit.System.checkContext_iff.mpr
      ⟨wellFormed_scalarNatRootMessage cert _ p.1.1 p.2,
       publicArguments_scalarNatRootMessage cert _ p.1.1 p.2, hrom, hwf⟩

end ScalarNatRootChecks

/-! ### 3B. Scalar `Nat^k → Enum` (`rootChecksScalarEnumB`, `rootFactsScalarEnum_of_checks`) -/

section ScalarEnumRootChecks

/-- Expected `Aiur.EnumDecl` for a dedicated fieldless enum `TypedRep.enumQName ind` with
constructor names `ctorNames`. -/
def fieldlessEnumDecl (ind : IxCC.Src.CId) (ctorNames : List String) : EnumDecl where
  name := TypedRep.enumQName ind
  constructors := ctorNames.map fun c => { name := c, fields := [] }

/-- Wire words of a fieldless enum constructor tag (`[]` when `count = 1`, `[(tag : Fp)]`
otherwise), matching `Aiur.Layout.enumWords` on empty payload. -/
def enumTagWords (count tag : Nat) : List Fp :=
  Layout.enumWords count (tag : Fp) []

/-- Raw wire value of a fieldless dedicated enum `TypedRep.enumQName ind` with `count`
constructors at tag `tag`. -/
def enumOutputWireRaw (ind : IxCC.Src.CId) (count tag : Nat) : WireValue Fp :=
  ⟨.enum (TypedRep.enumQName ind), enumTagWords count tag⟩

/-- Wire value of a fieldless dedicated enum `TypedRep.enumQName ind` at constructor `tag`. -/
def enumOutputWire (ind : IxCC.Src.CId) (ctorNames : List String)
    (tag : Fin ctorNames.length) : WireValue Fp :=
  enumOutputWireRaw ind ctorNames.length tag.1

/-- Source message of a scalar `Nat^k → Enum` entry (raw tag form). -/
def scalarEnumEntryMessageRaw (entry : String) (ind : IxCC.Src.CId) (count : Nat)
    (as : List Fp) (tag : Nat) : Message Fp :=
  ⟨entry, scalarFieldWires as, enumOutputWireRaw ind count tag⟩

/-- Root message of a scalar `Nat^k → Enum` entry in `cert.compiled.system` (raw tag form). -/
def scalarEnumRootMessageRaw {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ind : IxCC.Src.CId) (count : Nat) (as : List Fp) (tag : Nat) : Message Fp :=
  Erasure.message cert.compiled.system (scalarEnumEntryMessageRaw entry ind count as tag)

/-- Runnable root-message check for a scalar `Nat^k → Enum` entry returning a dedicated fieldless
enum `TypedRep.enumQName ind` with constructors `ctorNames`, evaluated at the zero witness. -/
def rootChecksScalarEnumB {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (entryIdx arity : Nat) (ind : IxCC.Src.CId)
    (ctorNames : List String) : Bool :=
  let expectedDecl := fieldlessEnumDecl ind ctorNames
  let zeroAs := List.replicate arity (0 : Fp)
  let zeroEntry := scalarEnumEntryMessageRaw entry ind ctorNames.length zeroAs 0
  let zeroRoot := scalarEnumRootMessageRaw cert ind ctorNames.length zeroAs 0
  decide (ctorNames.length ≤ Aiur.Library.U32.Goldilocks.modulus) &&
    decide (cert.specialized.program.enums.findEnum? (TypedRep.enumQName ind) =
      some expectedDecl) &&
    (Erasure.dynamic cert.compiled.system entry ||
      decide ((Depth.system cert.cfg cert.prepared.system).enums.findEnum? (TypedRep.enumQName ind) =
        some expectedDecl)) &&
    !cert.cfg.recursive entry &&
    !cert.cfg.names.contains entry &&
    (match cert.compiled.system.findChip? entry with
      | some target => decide (Erasure.messageShape zeroEntry = Erasure.signature target)
      | none => true) &&
    shapedCheckFast (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      zeroRoot (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) zeroRoot with
      | .ok () => true
      | .error _ => false) &&
    callableId entry == entryIdx

private theorem mapM_fieldless_ctors (decls : Declarations) (d : Nat) (cs : List String) :
    (cs.map fun c => ({ name := c, fields := [] } : ConstructorDecl)).mapM
      (fun ctor => do
        return (ctor.name, Layout.tuple (← ctor.fields.mapM (decls.expand d)))) =
    .ok (cs.map fun c => (c, Layout.tuple [])) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    rw [List.map_cons, List.mapM_cons]
    show (do
      let hd ← (do return (c, Layout.tuple (← ([] : List Ty).mapM (decls.expand d))))
      let tl ← (rest.map fun c => ({ name := c, fields := [] } : ConstructorDecl)).mapM
        (fun (ctor : ConstructorDecl) => do
          return (ctor.name, Layout.tuple (← ctor.fields.mapM (decls.expand d))))
      pure (hd :: tl)) = _
    rw [ih]
    rfl

private theorem layout_fieldlessEnum {decls : Declarations} {nm : String} {cs : List String}
    (hfind : decls.findEnum? nm = some ⟨nm, cs.map fun c => ⟨c, []⟩⟩) :
    decls.layout (.enum nm) = .ok (.enum nm (cs.map fun c => (c, Layout.tuple []))) := by
  unfold Declarations.layout
  have hchk : (Ty.enum nm).checkNames decls = .ok () := by
    rw [Ty.checkNames, hfind]
    rfl
  rw [hchk]
  show Declarations.expand decls (decls.length + 1) (.enum nm) = _
  rw [Declarations.expand, Ty.layoutWith]
  simp only [hfind]
  show (do
    let ctors ← (cs.map fun c => ({ name := c, fields := [] } : ConstructorDecl)).mapM
      (fun (ctor : ConstructorDecl) => do
        return (ctor.name, Layout.tuple (← ctor.fields.mapM (decls.expand decls.length))))
    pure (Layout.enum nm ctors)) = _
  rw [mapM_fieldless_ctors]
  rfl

private theorem width_tuple_nil : (Aiur.Layout.tuple []).width = 0 := by
  rw [Aiur.Layout.width]
  rfl

private theorem payloadWidth_fieldless (cs : List String) :
    Layout.payloadWidth (cs.map fun c => (c, Layout.tuple [])) = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, Layout.payloadWidth_cons, ih, width_tuple_nil]
    rfl

private theorem decodeConstructor_fieldless :
    ∀ (cs : List String) (start k : Nat) (hk : k < cs.length),
      start + cs.length ≤ Aiur.Library.U32.Goldilocks.modulus →
      Layout.decodeConstructor (cs.map fun c => (c, Layout.tuple []))
        (((start + k : Nat) : Fp)) [] start = some (cs[k], [])
  | [], _, _, hk, _ => absurd hk (by simp)
  | c :: rest, start, 0, _, _ => by
    simp only [List.map_cons, Nat.add_zero, List.getElem_cons_zero]
    unfold Layout.decodeConstructor
    simp only [↓reduceIte]
    have hw : (Aiur.Layout.tuple []).width = 0 := width_tuple_nil
    have hd : Layout.decode (F := Fp) (Layout.tuple []) [] = some (.tuple []) := by
      rw [Layout.decode, Layout.decodeList]
      rfl
    simp [hw, hd]
  | c :: rest, start, k + 1, hk, hlt => by
    simp only [List.map_cons, List.getElem_cons_succ]
    unfold Layout.decodeConstructor
    have hne : (((start + (k + 1) : Nat) : Fp)) ≠ ((start : Nat) : Fp) := by
      intro heq
      have h1 := ZMod.val_natCast_of_lt (show start + (k + 1) < Aiur.Library.U32.Goldilocks.modulus by
        simp only [List.length_cons] at hk hlt; omega)
      have h2 := ZMod.val_natCast_of_lt (show start < Aiur.Library.U32.Goldilocks.modulus by
        simp only [List.length_cons] at hk hlt; omega)
      have hv := congrArg ZMod.val heq
      rw [h1, h2] at hv
      omega
    simp only [hne, ↓reduceIte]
    have hshift : start + (k + 1) = (start + 1) + k := by omega
    rw [hshift]
    exact decodeConstructor_fieldless rest (start + 1) k
      (by simpa using hk) (by simp only [List.length_cons] at hlt; omega)

private theorem wellFormed_fieldlessEnum {decls : Declarations} {nm : String} {cs : List String}
    (hfind : decls.findEnum? nm = some ⟨nm, cs.map fun c => ⟨c, []⟩⟩)
    (tag : Fin cs.length) :
    (Value.construct nm cs[tag.1] [] : Value Fp).wellFormed decls = true := by
  rw [Value.wellFormed]
  unfold Declarations.findConstructor?
  simp only [hfind, bind, Option.bind]
  have hmem : ({ name := cs[tag.1], fields := [] } : ConstructorDecl) ∈
      cs.map fun c => ({ name := c, fields := [] } : ConstructorDecl) :=
    List.mem_map.mpr ⟨cs[tag.1], List.getElem_mem tag.2, rfl⟩
  cases hfc : (cs.map fun c => ({ name := c, fields := [] } : ConstructorDecl)).find?
      (·.name == cs[tag.1]) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfc _ hmem
    simp at hnone
  | some defn =>
    have hdefnMem := List.mem_of_find?_eq_some hfc
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hdefnMem
    cases hEq
    rfl

/-- Decoding `enumOutputWire ind ctorNames tag` recovers the dedicated fieldless enum value
`.construct (TypedRep.enumQName ind) ctorNames[tag.1] []` for both single-constructor (0 words)
and multi-constructor (1 tag word) enums. -/
theorem decode_enumOutputWire {decls : Declarations} {ind : IxCC.Src.CId}
    {ctorNames : List String}
    (hfind : decls.findEnum? (TypedRep.enumQName ind) = some (fieldlessEnumDecl ind ctorNames))
    (hlt : ctorNames.length ≤ Aiur.Library.U32.Goldilocks.modulus)
    (tag : Fin ctorNames.length) :
    (enumOutputWire ind ctorNames tag).decode decls =
      some (.construct (TypedRep.enumQName ind) ctorNames[tag.1] []) := by
  unfold WireValue.decode enumOutputWire enumOutputWireRaw enumTagWords
  rw [layout_fieldlessEnum hfind]
  simp only [Except.toOption, bind, Option.bind]
  rw [Layout.decode]
  have himp : (ctorNames.map fun c => (c, Layout.tuple [])).length = 1 →
      ((tag.1 : Nat) : Fp) = ((0 : Nat) : Fp) := by
    intro h1
    simp only [List.length_map] at h1
    have h0 : tag.1 = 0 := by omega
    rw [h0]
  have hparts : Layout.enumParts (ctorNames.map fun c => (c, Layout.tuple [])).length
      ((0 : Nat) : Fp) (Layout.enumWords ctorNames.length (tag.1 : Fp) []) =
      some ((tag.1 : Fp), []) := by
    simpa only [List.length_map] using Layout.enumParts_enumWords [] himp
  rw [hparts]
  simp only [bind, Option.bind, payloadWidth_fieldless, List.length_nil, ↓reduceIte]
  have hdc := decodeConstructor_fieldless ctorNames 0 tag.1 tag.2 (by omega)
  simp only [Nat.zero_add] at hdc
  rw [hdc]
  simp [Value.hasType, Value.type, wellFormed_fieldlessEnum hfind tag]

private theorem encodeConstructor_fieldless :
    ∀ (cs : List String) (start k : Nat) (hk : k < cs.length),
      cs.Nodup →
      Layout.encodeConstructor (F := Fp) (cs.map fun c => (c, Layout.tuple []))
        cs[k] [] start = some (start + k, [])
  | [], _, _, hk, _ => absurd hk (by simp)
  | c :: rest, start, 0, _, _ => by
    simp only [List.map_cons, List.getElem_cons_zero, Nat.add_zero]
    unfold Layout.encodeConstructor
    have he : Layout.encode (F := Fp) (Layout.tuple []) (.tuple []) = some [] := by
      rw [Layout.encode, Layout.encodeList]
    simp [he]
  | c :: rest, start, k + 1, hk, hnd => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hk' : k < rest.length := by simpa using hk
    have hne : c ≠ rest[k]'hk' := fun h => hnot (h ▸ List.getElem_mem hk')
    simp only [List.map_cons, List.getElem_cons_succ]
    unfold Layout.encodeConstructor
    simp only [hne, ↓reduceIte]
    have ih := encodeConstructor_fieldless rest (start + 1) k hk' hnd'
    rwa [show start + 1 + k = start + (k + 1) by omega] at ih

/-- Encoding `.construct (TypedRep.enumQName ind) ctorNames[tag.1] []` via `Aiur.Value.encode`
produces `enumOutputWire ind ctorNames tag` whenever `ctorNames` is duplicate-free. -/
theorem encode_enumOutputWire {decls : Declarations} {ind : IxCC.Src.CId}
    {ctorNames : List String}
    (hfind : decls.findEnum? (TypedRep.enumQName ind) = some (fieldlessEnumDecl ind ctorNames))
    (hnd : ctorNames.Nodup)
    (tag : Fin ctorNames.length) :
    Value.encode decls (.construct (TypedRep.enumQName ind) ctorNames[tag.1] [] : Value Fp) =
      some (enumOutputWire ind ctorNames tag) := by
  unfold Value.encode
  rw [wellFormed_fieldlessEnum hfind tag]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Value.type, layout_fieldlessEnum hfind]
  simp only [Except.toOption, bind, Option.bind]
  rw [Layout.encode]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, bind, Option.bind]
  have hec := encodeConstructor_fieldless ctorNames 0 tag.1 tag.2 hnd
  simp only [Nat.zero_add] at hec
  rw [hec]
  simp [enumOutputWire, enumOutputWireRaw, enumTagWords, payloadWidth_fieldless]

private theorem enumTagWords_length (count tag : Nat) :
    (enumTagWords count tag).length = Layout.tagWidth count := by
  simp [enumTagWords]

private theorem messageShape_scalarEnumEntryMessageRaw (entry : String) (ind : IxCC.Src.CId)
    (count : Nat) {as₁ as₂ : List Fp} (hlen : as₁.length = as₂.length) (tag₁ tag₂ : Nat) :
    Erasure.messageShape (scalarEnumEntryMessageRaw entry ind count as₁ tag₁) =
      Erasure.messageShape (scalarEnumEntryMessageRaw entry ind count as₂ tag₂) := by
  simp [Erasure.messageShape, Erasure.shape, scalarEnumEntryMessageRaw, enumOutputWireRaw,
    scalarFieldWires_shape, enumTagWords_length, hlen]

private theorem scalarEnumRootMessageRaw_channel {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ind : IxCC.Src.CId) (count : Nat) (as : List Fp) (tag : Nat) :
    (scalarEnumRootMessageRaw cert ind count as tag).channel = entry := by
  unfold scalarEnumRootMessageRaw Erasure.message
  split <;> rfl

private theorem messageShape_scalarEnumRootMessageRaw {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ind : IxCC.Src.CId) (count : Nat) {as₁ as₂ : List Fp} (hlen : as₁.length = as₂.length)
    (tag₁ tag₂ : Nat) :
    Erasure.messageShape (scalarEnumRootMessageRaw cert ind count as₁ tag₁) =
      Erasure.messageShape (scalarEnumRootMessageRaw cert ind count as₂ tag₂) := by
  simp only [scalarEnumRootMessageRaw, Erasure.message, scalarEnumEntryMessageRaw]
  by_cases h : Erasure.dynamic cert.compiled.system entry = true <;>
    simp [h, Erasure.messageShape, Erasure.flatten, Erasure.shape, Erasure.pack,
      enumOutputWireRaw, scalarFieldWires_words, scalarFieldWires_shape,
      enumTagWords_length, hlen]

private theorem encode_scalarEnumRootMessageRaw {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (ind : IxCC.Src.CId) (count : Nat) (as : List Fp) (tag : Nat) :
    encode callableId (scalarEnumRootMessageRaw cert ind count as tag) =
      (1 : Fp) :: (callableId entry : Fp) :: (as ++ enumTagWords count tag) := by
  unfold scalarEnumRootMessageRaw Erasure.message
  split <;>
    simp [encode, Erasure.flatten, scalarEnumEntryMessageRaw, enumOutputWireRaw,
      scalarFieldWires_words, Aiur.Tiling.Bridge.CALL]

private theorem wellFormed_scalarEnumRootMessageRaw {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Declarations) (ind : IxCC.Src.CId) (ctorNames : List String)
    (hlt : ctorNames.length ≤ Aiur.Library.U32.Goldilocks.modulus)
    (hdynOrDecl : Erasure.dynamic cert.compiled.system entry = true ∨
      decls.findEnum? (TypedRep.enumQName ind) = some (fieldlessEnumDecl ind ctorNames))
    (as : List Fp) (tag : Fin ctorNames.length) :
    (scalarEnumRootMessageRaw cert ind ctorNames.length as tag.1).WellFormed decls := by
  unfold scalarEnumRootMessageRaw Erasure.message
  split
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [Erasure.flatten, List.mem_singleton] at ha
      subst ha
      exact ⟨_, decode_fieldTuple decls
        ((scalarEnumEntryMessageRaw entry ind ctorNames.length as tag.1).args.flatMap
          WireValue.words)⟩
    · exact ⟨_, decode_fieldTuple decls
        ((scalarEnumEntryMessageRaw entry ind ctorNames.length as tag.1).result.words)⟩
  · rename_i hnotDyn
    have hfind : decls.findEnum? (TypedRep.enumQName ind) =
        some (fieldlessEnumDecl ind ctorNames) :=
      hdynOrDecl.resolve_left (fun hd => hnotDyn hd)
    refine ⟨fun a ha => ?_, ?_⟩
    · simp only [scalarEnumEntryMessageRaw, scalarFieldWires, List.mem_map] at ha
      obtain ⟨x, _, rfl⟩ := ha
      exact ⟨_, decode_field_wire decls x⟩
    · exact ⟨_, decode_enumOutputWire hfind hlt tag⟩

private theorem publicArguments_scalarEnumRootMessageRaw {source : Generic.Source Fp}
    {entry : String} {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Declarations) (ind : IxCC.Src.CId) (count : Nat) (as : List Fp) (tag : Nat) :
    (scalarEnumRootMessageRaw cert ind count as tag).PublicArguments decls := by
  intro a ha
  unfold scalarEnumRootMessageRaw Erasure.message at ha
  split at ha
  · simp only [Erasure.flatten, List.mem_singleton] at ha
    subst ha
    simpa [Erasure.pack] using pointerFree_fieldTuple decls _
  · simp only [scalarEnumEntryMessageRaw, scalarFieldWires, List.mem_map] at ha
    obtain ⟨x, _, rfl⟩ := ha
    exact pointerFree_field decls

private theorem rootChecksScalarEnumB_parts {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {entryIdx arity : Nat} {ind : IxCC.Src.CId}
    {ctorNames : List String}
    (h : rootChecksScalarEnumB cert callableId entryIdx arity ind ctorNames = true) :
    ctorNames.length ≤ Aiur.Library.U32.Goldilocks.modulus ∧
    cert.specialized.program.enums.findEnum? (TypedRep.enumQName ind) =
      some (fieldlessEnumDecl ind ctorNames) ∧
    (Erasure.dynamic cert.compiled.system entry = true ∨
      (Depth.system cert.cfg cert.prepared.system).enums.findEnum? (TypedRep.enumQName ind) =
        some (fieldlessEnumDecl ind ctorNames)) ∧
    cert.cfg.recursive entry = false ∧
    entry ∉ cert.cfg.names ∧
    Erasure.Signed cert.compiled.system
      (scalarEnumEntryMessageRaw entry ind ctorNames.length (List.replicate arity 0) 0) ∧
    Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
      callableId
      (scalarEnumRootMessageRaw cert ind ctorNames.length (List.replicate arity 0) 0)
      (2 ^ 63) = true ∧
    (Depth.system cert.cfg cert.prepared.system).checkContext
      (Erasure.rawROM ⟨[]⟩)
      (scalarEnumRootMessageRaw cert ind ctorNames.length (List.replicate arity 0) 0) = .ok () ∧
    callableId entry = entryIdx := by
  simp only [rootChecksScalarEnumB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlt, hdecl⟩, hdepthDecl⟩, hrec⟩, hnames⟩, hsig⟩, hshaped⟩, hctx⟩, hidx⟩ := h
  refine ⟨hlt, hdecl, hdepthDecl, hrec, ?_, ?_,
    shapedCheck_of_shaped (shapedCheckFast_spec hshaped), ?_, hidx⟩
  · intro hmem
    rw [List.contains_eq_any_beq] at hnames
    simp only [List.any_eq_false, beq_iff_eq] at hnames
    exact hnames _ hmem rfl
  · intro target ht
    rw [show (scalarEnumEntryMessageRaw entry ind ctorNames.length
      (List.replicate arity 0) 0).channel = entry from rfl] at ht
    rw [ht] at hsig
    exact of_decide_eq_true hsig
  · revert hctx
    cases (Depth.system cert.cfg cert.prepared.system).checkContext (Erasure.rawROM ⟨[]⟩)
        (scalarEnumRootMessageRaw cert ind ctorNames.length (List.replicate arity 0) 0) with
    | ok u => intro _; cases u; rfl
    | error _ => intro hc; cases hc

/-- **Certified `ContractRootFacts` for a scalar `Nat^k → Enum` entry** returning a dedicated
fieldless enum `TypedRep.enumQName ind`, constructed from `rootChecksScalarEnumB = true`. -/
def rootFactsScalarEnum_of_checks {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {entryIdx arity : Nat} {ind : IxCC.Src.CId}
    {ctorNames : List String}
    (h : rootChecksScalarEnumB cert callableId entryIdx arity ind ctorNames = true) :
    ContractRootFacts cert callableId entryIdx
      ({ as : List Fp // as.length = arity } × Fin ctorNames.length)
      (fun p => p.1.1.map Value.field)
      (fun p => enumOutputWire ind ctorNames p.2)
      (fun p => .construct (TypedRep.enumQName ind) ctorNames[p.2.1] [])
      (fun p => p.1.1 ++ enumTagWords ctorNames.length p.2.1) where
  rootOf := fun p => scalarEnumRootMessageRaw cert ind ctorNames.length p.1.1 p.2.1
  wiresOf := fun p => scalarFieldWires p.1.1
  signed := fun p target ht => by
    show Erasure.messageShape (scalarEnumEntryMessageRaw entry ind ctorNames.length p.1.1 p.2.1) = _
    rw [messageShape_scalarEnumEntryMessageRaw entry ind ctorNames.length
      (p.1.2.trans List.length_replicate.symm) p.2.1 0]
    exact (rootChecksScalarEnumB_parts h).2.2.2.2.2.1 target ht
  rooted := fun p => by
    unfold Depth.erase
    rw [scalarEnumRootMessageRaw_channel, (rootChecksScalarEnumB_parts h).2.2.2.1]
    rfl
  outside := fun p => by
    rw [scalarEnumRootMessageRaw_channel]
    exact (rootChecksScalarEnumB_parts h).2.2.2.2.1
  arguments := fun p => decodesValues_scalar _ p.1.1
  decoded := fun p =>
    decode_enumOutputWire (rootChecksScalarEnumB_parts h).2.1
      (rootChecksScalarEnumB_parts h).1 p.2
  rootEncode := fun p => by
    rw [encode_scalarEnumRootMessageRaw, (rootChecksScalarEnumB_parts h).2.2.2.2.2.2.2.2]
    rfl
  shaped := fun p => by
    rw [shaped_congr
      ((scalarEnumRootMessageRaw_channel cert ind ctorNames.length p.1.1 p.2.1).trans
        (scalarEnumRootMessageRaw_channel cert ind ctorNames.length
          (List.replicate arity 0) 0).symm)
      (messageShape_scalarEnumRootMessageRaw cert ind ctorNames.length
        (p.1.2.trans List.length_replicate.symm) p.2.1 0)]
    exact (rootChecksScalarEnumB_parts h).2.2.2.2.2.2.1
  ctxEmpty := fun p => by
    obtain ⟨-, -, hrom, hwf⟩ :=
      Aiur.Circuit.System.checkContext_iff.mp (rootChecksScalarEnumB_parts h).2.2.2.2.2.2.2.1
    exact Aiur.Circuit.System.checkContext_iff.mpr
      ⟨wellFormed_scalarEnumRootMessageRaw cert _ ind ctorNames
         (rootChecksScalarEnumB_parts h).1
         (rootChecksScalarEnumB_parts h).2.2.1 p.1.1 p.2,
       publicArguments_scalarEnumRootMessageRaw cert _ ind ctorNames.length p.1.1 p.2.1,
       hrom, hwf⟩

end ScalarEnumRootChecks

/-! ### 3C. Scalar `Nat^k → ()` (`rootChecksScalarUnitB`, `rootFactsScalarUnit_of_checks`) -/

section ScalarUnitRootChecks

/-- Source message of a scalar `Nat^k → ()` (`--assert-ok`) entry. -/
def scalarUnitEntryMessage (entry : String) (as : List Fp) : Message Fp :=
  ⟨entry, scalarFieldWires as, unitWireFp⟩

/-- Root message of a scalar `Nat^k → ()` entry in `cert.compiled.system`. -/
def scalarUnitRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (as : List Fp) : Message Fp :=
  Erasure.message cert.compiled.system (scalarUnitEntryMessage entry as)

/-- Runnable root-message check for a scalar `Nat^k → ()` (`--assert-ok`) entry evaluated at the
all-zero witness. -/
def rootChecksScalarUnitB {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (entryIdx arity : Nat) : Bool :=
  let zeroAs := List.replicate arity (0 : Fp)
  let zeroEntry := scalarUnitEntryMessage entry zeroAs
  let zeroRoot := scalarUnitRootMessage cert zeroAs
  !cert.cfg.recursive entry &&
    !cert.cfg.names.contains entry &&
    (match cert.compiled.system.findChip? entry with
      | some target => decide (Erasure.messageShape zeroEntry = Erasure.signature target)
      | none => true) &&
    shapedCheckFast (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan) callableId
      zeroRoot (2 ^ 63) &&
    (match (Depth.system cert.cfg cert.prepared.system).checkContext
        (Erasure.rawROM ⟨[]⟩) zeroRoot with
      | .ok () => true
      | .error _ => false) &&
    callableId entry == entryIdx

private theorem messageShape_scalarUnitEntryMessage (entry : String) {as₁ as₂ : List Fp}
    (hlen : as₁.length = as₂.length) :
    Erasure.messageShape (scalarUnitEntryMessage entry as₁) =
      Erasure.messageShape (scalarUnitEntryMessage entry as₂) := by
  simp [Erasure.messageShape, scalarUnitEntryMessage, scalarFieldWires_shape, hlen]

private theorem scalarUnitRootMessage_channel {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) (as : List Fp) :
    (scalarUnitRootMessage cert as).channel = entry := by
  unfold scalarUnitRootMessage Erasure.message
  split <;> rfl

private theorem messageShape_scalarUnitRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    {as₁ as₂ : List Fp} (hlen : as₁.length = as₂.length) :
    Erasure.messageShape (scalarUnitRootMessage cert as₁) =
      Erasure.messageShape (scalarUnitRootMessage cert as₂) := by
  simp only [scalarUnitRootMessage, Erasure.message, scalarUnitEntryMessage]
  by_cases h : Erasure.dynamic cert.compiled.system entry = true <;>
    simp [h, Erasure.messageShape, Erasure.flatten, Erasure.shape, Erasure.pack, unitWireFp,
      scalarFieldWires_words, scalarFieldWires_shape, hlen]

private theorem encode_scalarUnitRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (as : List Fp) :
    encode callableId (scalarUnitRootMessage cert as) =
      (1 : Fp) :: (callableId entry : Fp) :: as := by
  unfold scalarUnitRootMessage Erasure.message
  split <;>
    simp [encode, Erasure.flatten, scalarUnitEntryMessage, unitWireFp, scalarFieldWires_words,
      Aiur.Tiling.Bridge.CALL]

private theorem wellFormed_scalarUnitRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Declarations) (as : List Fp) :
    (scalarUnitRootMessage cert as).WellFormed decls := by
  unfold scalarUnitRootMessage Erasure.message
  split
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [Erasure.flatten, List.mem_singleton] at ha
      subst ha
      exact ⟨_, decode_fieldTuple decls
        ((scalarUnitEntryMessage entry as).args.flatMap WireValue.words)⟩
    · exact ⟨_, decode_fieldTuple decls ((scalarUnitEntryMessage entry as).result.words)⟩
  · refine ⟨fun a ha => ?_, ?_⟩
    · simp only [scalarUnitEntryMessage, scalarFieldWires, List.mem_map] at ha
      obtain ⟨x, _, rfl⟩ := ha
      exact ⟨_, decode_field_wire decls x⟩
    · exact ⟨_, by simpa [scalarUnitEntryMessage, unitWireFp] using decode_fieldTuple decls []⟩

private theorem publicArguments_scalarUnitRootMessage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (decls : Declarations) (as : List Fp) :
    (scalarUnitRootMessage cert as).PublicArguments decls := by
  intro a ha
  unfold scalarUnitRootMessage Erasure.message at ha
  split at ha
  · simp only [Erasure.flatten, List.mem_singleton] at ha
    subst ha
    simpa [Erasure.pack] using pointerFree_fieldTuple decls _
  · simp only [scalarUnitEntryMessage, scalarFieldWires, List.mem_map] at ha
    obtain ⟨x, _, rfl⟩ := ha
    exact pointerFree_field decls

private theorem rootChecksScalarUnitB_parts {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {entryIdx arity : Nat}
    (h : rootChecksScalarUnitB cert callableId entryIdx arity = true) :
    cert.cfg.recursive entry = false ∧
    entry ∉ cert.cfg.names ∧
    Erasure.Signed cert.compiled.system
      (scalarUnitEntryMessage entry (List.replicate arity 0)) ∧
    Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
      callableId (scalarUnitRootMessage cert (List.replicate arity 0)) (2 ^ 63) = true ∧
    (Depth.system cert.cfg cert.prepared.system).checkContext
      (Erasure.rawROM ⟨[]⟩) (scalarUnitRootMessage cert (List.replicate arity 0)) = .ok () ∧
    callableId entry = entryIdx := by
  simp only [rootChecksScalarUnitB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hrec, hnames⟩, hsig⟩, hshaped⟩, hctx⟩, hidx⟩ := h
  refine ⟨hrec, ?_, ?_, shapedCheck_of_shaped (shapedCheckFast_spec hshaped), ?_, hidx⟩
  · intro hmem
    rw [List.contains_eq_any_beq] at hnames
    simp only [List.any_eq_false, beq_iff_eq] at hnames
    exact hnames _ hmem rfl
  · intro target ht
    rw [show (scalarUnitEntryMessage entry (List.replicate arity 0)).channel = entry from rfl] at ht
    rw [ht] at hsig
    exact of_decide_eq_true hsig
  · revert hctx
    cases (Depth.system cert.cfg cert.prepared.system).checkContext (Erasure.rawROM ⟨[]⟩)
        (scalarUnitRootMessage cert (List.replicate arity 0)) with
    | ok u => intro _; cases u; rfl
    | error _ => intro hc; cases hc

/-- **Certified `ContractRootFacts` for a scalar `Nat^k → ()` (`--assert-ok`) entry**, constructed
from `rootChecksScalarUnitB cert callableId entryIdx arity = true`. -/
def rootFactsScalarUnit_of_checks {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {callableId : String → Nat} {entryIdx arity : Nat}
    (h : rootChecksScalarUnitB cert callableId entryIdx arity = true) :
    ContractRootFacts cert callableId entryIdx
      { as : List Fp // as.length = arity }
      (fun as => as.1.map Value.field)
      (fun _ => ⟨.tuple [], []⟩)
      (fun _ => .tuple [])
      (fun as => as.1) where
  rootOf := fun as => scalarUnitRootMessage cert as.1
  wiresOf := fun as => scalarFieldWires as.1
  signed := fun as target ht => by
    show Erasure.messageShape (scalarUnitEntryMessage entry as.1) = _
    rw [messageShape_scalarUnitEntryMessage entry (as.2.trans List.length_replicate.symm)]
    exact (rootChecksScalarUnitB_parts h).2.2.1 target ht
  rooted := fun as => by
    unfold Depth.erase
    rw [scalarUnitRootMessage_channel, (rootChecksScalarUnitB_parts h).1]
    rfl
  outside := fun as => by
    rw [scalarUnitRootMessage_channel]
    exact (rootChecksScalarUnitB_parts h).2.1
  arguments := fun as => decodesValues_scalar _ as.1
  decoded := fun _ => decode_fieldTuple cert.specialized.program.enums []
  rootEncode := fun as => by
    rw [encode_scalarUnitRootMessage, (rootChecksScalarUnitB_parts h).2.2.2.2.2]
    rfl
  shaped := fun as => by
    rw [shaped_congr
      ((scalarUnitRootMessage_channel cert as.1).trans
        (scalarUnitRootMessage_channel cert (List.replicate arity 0)).symm)
      (messageShape_scalarUnitRootMessage cert (as.2.trans List.length_replicate.symm))]
    exact (rootChecksScalarUnitB_parts h).2.2.2.1
  ctxEmpty := fun as => by
    obtain ⟨-, -, hrom, hwf⟩ :=
      Aiur.Circuit.System.checkContext_iff.mp (rootChecksScalarUnitB_parts h).2.2.2.2.1
    exact Aiur.Circuit.System.checkContext_iff.mpr
      ⟨wellFormed_scalarUnitRootMessage cert _ as.1,
       publicArguments_scalarUnitRootMessage cert _ as.1, hrom, hwf⟩

end ScalarUnitRootChecks

/-! ## Axiom Fences -/

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.formalKeyOfCertOfAny_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms formalKeyOfCertOfAny_ok

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.contractKeySafetyOk_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contractKeySafetyOk_spec

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.contractProgramLink_of_formalKey' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contractProgramLink_of_formalKey

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.memoFacts_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms memoFacts_of_fieldPlainBase

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.accepted_of_fieldPlainBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms accepted_of_fieldPlainBase

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.factsOf_accepted_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms factsOf_accepted_fixed

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.factsOf_accepted_noFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms factsOf_accepted_noFixed

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.rootFactsScalarNat_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rootFactsScalarNat_of_checks

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.rootFactsScalarEnum_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rootFactsScalarEnum_of_checks

/--
info: 'IxCC.AiurBackend.SmartContract.KeyBridge.rootFactsScalarUnit_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rootFactsScalarUnit_of_checks

end IxCC.AiurBackend.SmartContract.KeyBridge
