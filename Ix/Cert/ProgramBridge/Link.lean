import Ix.Cert.IxVMBridge.KeyGraph
import Ix.Cert.MultiStark.KeyGraphLink
import Ix.Cert.MultiStark.KeyOfPlanSpec
import Ix.Cert.ProgramBridge.CircuitSound

set_option autoImplicit false

/-! # The link between a pinned key and one entry of a Goldilocks Aiur program

`ProgramLink source entry key sys T idx argsOf wordsOf` is `Ix.Cert.IxVMBridge.IxVMLink` over an
arbitrary checked source `source` and entry `entry` in place of `IxVM_A.source` and
`verify_claim`, with the public input of the entry ranging over a type `Pub`:

* `argsOf p` are the entry's source arguments on the public input `p`;
* `wordsOf p` are the words of its public claim after the channel and the entry index, so that
  the claim of `entry` at index `idx` on `p` is `claimFpOf idx (wordsOf p)`.

`RootFactsOf` collects the facts about the root message of `entry (argsOf p)`;
`programLink_formalKey` builds the link for the key `formalKeyOfCertOf` computes from a
certificate `buildExportedOf` builds, from those facts and the key-graph theorems, as
`ixvmLink_formalKey` does for IxVM.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.MultiStark.Pinned (keyRomWidths keyCircuitRowWeight)
open Aiur Aiur.Circuit Aiur.Execution Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)

/-! ## Claims -/

/-- **The public claim of an entry** at index `idx` whose argument and output words are `ws`, as a
base-field message: the function channel `1`, the index, then `ws`. -/
def claimFpOf (idx : ℕ) (ws : List Fp) : List Fp :=
  (1 : Fp) :: (idx : Fp) :: ws

/-- The claims bytes `claimsBytes` decode to the single claim `claimFpOf idx ws`. -/
def ClaimsForOf (idx : ℕ) (ws : List Fp) (claimsBytes : ByteArray) : Prop :=
  ∃ c : Array Goldilocks, Wire.decodeClaims claimsBytes = some #[c] ∧
    c.toList.map Ix.Cert.MultiStark.baseToFp = claimFpOf idx ws

/-- The active 16-word IxVM claim is the claim of the digest's words. -/
theorem claimFp_eq_claimFpOf (idx : ℕ) (d : Ix.Cert.IxVMBridge.Digest16) :
    Ix.Cert.IxVMBridge.claimFp idx d = claimFpOf idx (List.ofFn d) := rfl

/-- Legacy 8-word (`v6`) IxVM claim is the claim of the 8-word digest's words. -/
theorem claimFp8_eq_claimFpOf (idx : ℕ) (d : Ix.Cert.IxVMBridge.Digest8) :
    Ix.Cert.IxVMBridge.claimFp8 idx d = claimFpOf idx (List.ofFn d) := rfl

/-! ## The link -/

/-- The lowered system of a compilation at the production lowering parameters. -/
abbrev loweredOfCert {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (fixedMaps : List FixedMapMeta) (romWidths : List Nat) :
    List (CompiledCircuit Fp) :=
  lowerFullSystem callableId cert.plan fixedMaps romWidths 2 true 3 .vectorized

/-- **The link between a pinned key and the entry `entry` of `source`** (see the module
docstring and `Ix.Cert.IxVMBridge.IxVMLink`). -/
structure ProgramLink (source : Aiur.Generic.Source Fp) (entry : String) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (idx : ℕ) {Pub : Type}
    (argsOf : Pub → List (SourceValue Fp)) (wordsOf : Pub → List Fp) where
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
  sem : Ix.Cert.IxVMBridge.KeyGraphSem sys (loweredOfCert cert callableId fixedMaps romWidths)
  fixedSem : Ix.Cert.IxVMBridge.FixedTableSem sys T (Depth.system cert.cfg cert.prepared.system)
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
  output : WireValue Fp
  result : Value Fp
  signed : ∀ p, Erasure.Signed cert.compiled.system ⟨entry, wiresOf p, output⟩
  rooted : ∀ p, Depth.erase cert.cfg (rootOf p) =
    Erasure.message cert.compiled.system ⟨entry, wiresOf p, output⟩
  outside : ∀ p, (rootOf p).channel ∉ cert.cfg.names
  arguments : ∀ p, DecodesValues cert.specialized.program.enums (wiresOf p)
    (entryValues (argsOf p))
  decoded : output.decode cert.specialized.program.enums = some result
  rootEncode : ∀ p, trimZeros (encode callableId (rootOf p)) = trimZeros (claimFpOf idx (wordsOf p))
  shaped : ∀ p, Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
    callableId (rootOf p) (2 ^ 63) = true
  ctxEmpty : ∀ p, (Depth.system cert.cfg cert.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootOf p) = .ok ()

/-- **The root-message facts of `entry`** on every public input, for a certificate, a callable
numbering and an entry index: the root-message fields of `ProgramLink`. -/
structure RootFactsOf {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (callableId : String → Nat) (idx : ℕ) {Pub : Type}
    (argsOf : Pub → List (SourceValue Fp)) (wordsOf : Pub → List Fp) where
  rootOf : Pub → Message Fp
  wiresOf : Pub → List (WireValue Fp)
  output : WireValue Fp
  result : Value Fp
  signed : ∀ p, Erasure.Signed cert.compiled.system ⟨entry, wiresOf p, output⟩
  rooted : ∀ p, Depth.erase cert.cfg (rootOf p) =
    Erasure.message cert.compiled.system ⟨entry, wiresOf p, output⟩
  outside : ∀ p, (rootOf p).channel ∉ cert.cfg.names
  arguments : ∀ p, DecodesValues cert.specialized.program.enums (wiresOf p)
    (entryValues (argsOf p))
  decoded : output.decode cert.specialized.program.enums = some result
  rootEncode : ∀ p, trimZeros (encode callableId (rootOf p)) = trimZeros (claimFpOf idx (wordsOf p))
  shaped : ∀ p, Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
    callableId (rootOf p) (2 ^ 63) = true
  ctxEmpty : ∀ p, (Depth.system cert.cfg cert.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootOf p) = .ok ()

/-! ## The facts of the key of a certificate -/

/-- **The key of a certificate built by `buildExportedOf`, and its facts**: the certificate's
callable numbering `id` agrees with `callableIndexOf` of its bytecode wherever it succeeds,
`entry` has number `entryIdx`, the key commits to fixed traces, and the key satisfies
`PlanKeyFacts` with `cert.plan`, the fixed-map metadata and the ROM widths of the bytecode. -/
theorem formalKeyOfCertOf_spec {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) :
    (∀ x n, id x = .ok n → n = callableIndexOf (certBytecodeOf cert ex) x) ∧
      callableIndexOf (certBytecodeOf cert ex) entry = entryIdx ∧
      key.preprocessedCommit.isSome = true ∧
      ∃ fixedMaps, fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps ∧
        PlanKeyFacts key cert.plan (callableIndexOf (certBytecodeOf cert ex)) fixedMaps
          (romWidthsOfPlan (certBytecodeOf cert ex) cert.plan) := by
  obtain ⟨ex', hex', hid⟩ := buildExportedOf_id hb
  rw [hex] at hex'
  cases hex'
  obtain ⟨hentry, hkp, hc⟩ := formalKeyOfCertOf_ok hk
  exact ⟨fun x n h => buildIdOf_ok (hid ▸ h), hentry, hc, keyOfPlan_spec hkp⟩

/-- **The fixed traces of the key of a certificate**: the key commits to the root of the fixed
traces `T` of the certificate's bytecode, and `T` satisfies `FixedTableSem`. -/
theorem formalKeyOfCertOf_fixedTableSem {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    {sys : System Goldilocks Digest}
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys) :
    ∃ fixedMaps, fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps ∧
      key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys
          (Ix.Cert.MultiStark.FixedTables.fixedTrace sys
            (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)] ∧
      Ix.Cert.MultiStark.FormalKey.FixedTableSem sys
        (Ix.Cert.MultiStark.FixedTables.fixedTrace sys
          (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        (Depth.system cert.cfg cert.prepared.system) (callableIndexOf (certBytecodeOf cert ex))
        (lowerPlanFunctionsOrdered (callableIndexOf (certBytecodeOf cert ex)) cert.plan).length
        (lowerFixedTables (F := Fp) fixedMaps 2) := by
  obtain ⟨-, hkp, hc⟩ := formalKeyOfCertOf_ok hk
  obtain ⟨fixedMaps, hfm, hcom, hsem⟩ := keyOfPlan_fixedTableSem hkp hsys
  refine ⟨fixedMaps, hfm, ?_, hsem⟩
  rcases hcom with hcom | ⟨hnone, -⟩
  · exact hcom
  · rw [hnone] at hc; cases hc

/-- The link records the exact public result specified by the certified root message. -/
theorem programLink_formalKey_result {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (callableIndexOf (certBytecodeOf cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf wordsOf, L.result = R.result := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  have hsem := keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id
    cert := cert
    callableId := callableIndexOf (certBytecodeOf cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
        Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl⟩⟩

/-- **The link for the Lean-computed key of a program.** Let `key` be the key
`formalKeyOfCertOf` computes from the certificate `buildExportedOf` builds, with entry index
`entryIdx` and pinned system `sys`, and let `T` be the fixed traces of its bytecode. Then `key`
commits to the root of `T`, and, given the root-message facts at `entryIdx`,
`ProgramLink source entry key sys T entryIdx argsOf wordsOf` holds. -/
theorem programLink_formalKey {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (callableIndexOf (certBytecodeOf cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (ProgramLink source entry key sys T entryIdx argsOf wordsOf) := by
  obtain ⟨hroot, link, _⟩ := programLink_formalKey_result hb hex hk hsys R
  exact ⟨hroot, ⟨link⟩⟩

/-! ## General `id`-indexed and per-chip degree-budget key & link theorems -/

/-- **The key of any compiled certificate whose callable numbering is `buildIdOf` of its depth
bytecode**: works identically for uniform and per-chip degree-budget builds and for any
execution export `ex` (e.g. `source.exportExecution [entry]` or
`Modules.Prepared.exportExecutionFromInlined`). -/
theorem formalKeyOfCertOf_spec_of_id {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    (hid : id = buildIdOf (certBytecodeOf cert ex))
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) :
    (∀ x n, id x = .ok n → n = callableIndexOf (certBytecodeOf cert ex) x) ∧
      callableIndexOf (certBytecodeOf cert ex) entry = entryIdx ∧
      key.preprocessedCommit.isSome = true ∧
      ∃ fixedMaps, fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps ∧
        PlanKeyFacts key cert.plan (callableIndexOf (certBytecodeOf cert ex)) fixedMaps
          (romWidthsOfPlan (certBytecodeOf cert ex) cert.plan) := by
  obtain ⟨hentry, hkp, hc⟩ := formalKeyOfCertOf_ok hk
  exact ⟨fun x n h => buildIdOf_ok (hid ▸ h), hentry, hc, keyOfPlan_spec hkp⟩

/-- Exact formal-key facts for a certificate built by `buildFromCompiled`. -/
theorem formalKeyOfCertFromCompiled_spec {source : Aiur.Generic.Source Fp} {entry : String}
    {specialized : Aiur.Generic.Specialized source [entry]}
    {compiled : Optimized.GenericArtifact specialized}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {entryIdx : Nat} {key : Key}
    (hb : buildFromCompiled specialized compiled groups ex = .ok ⟨id, cert⟩)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) :
    (∀ x n, id x = .ok n → n = callableIndexOf (certBytecodeOf cert ex) x) ∧
      callableIndexOf (certBytecodeOf cert ex) entry = entryIdx ∧
      key.preprocessedCommit.isSome = true ∧
      ∃ fixedMaps, fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps ∧
        PlanKeyFacts key cert.plan (callableIndexOf (certBytecodeOf cert ex)) fixedMaps
          (romWidthsOfPlan (certBytecodeOf cert ex) cert.plan) :=
  formalKeyOfCertOf_spec_of_id (buildFromCompiled_id hb) hk

/-- Exact formal-key facts for a per-chip certificate built by `buildFromExportPerChip` over
any supplied execution export `ex` (such as `Modules.Prepared.exportExecutionFromInlined`). -/
theorem formalKeyOfCertFromExportPerChip_spec {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {entryIdx : Nat} {key : Key}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key) :
    (∀ x n, id x = .ok n → n = callableIndexOf (certBytecodeOf pc.cert ex) x) ∧
      callableIndexOf (certBytecodeOf pc.cert ex) entry = entryIdx ∧
      key.preprocessedCommit.isSome = true ∧
      ∃ fixedMaps, fixedMapsOf (certBytecodeOf pc.cert ex) = .ok fixedMaps ∧
        PlanKeyFacts key pc.cert.plan (callableIndexOf (certBytecodeOf pc.cert ex)) fixedMaps
          (romWidthsOfPlan (certBytecodeOf pc.cert ex) pc.cert.plan) :=
  formalKeyOfCertOf_spec_of_id (buildFromExportPerChip_id hb) hk

/-- Exact formal-key facts for a per-chip certificate built by `buildExportedOfPerChip`. -/
theorem formalKeyOfCertPerChip_spec {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key) :
    (∀ x n, id x = .ok n → n = callableIndexOf (certBytecodeOf pc.cert ex) x) ∧
      callableIndexOf (certBytecodeOf pc.cert ex) entry = entryIdx ∧
      key.preprocessedCommit.isSome = true ∧
      ∃ fixedMaps, fixedMapsOf (certBytecodeOf pc.cert ex) = .ok fixedMaps ∧
        PlanKeyFacts key pc.cert.plan (callableIndexOf (certBytecodeOf pc.cert ex)) fixedMaps
          (romWidthsOfPlan (certBytecodeOf pc.cert ex) pc.cert.plan) := by
  obtain ⟨ex', hex', hid⟩ := buildExportedOfPerChip_id hb
  rw [hex] at hex'
  cases hex'
  exact formalKeyOfCertOf_spec_of_id hid hk

/-- **Exact `ProgramLink` for any compiled certificate whose callable numbering is `buildIdOf`
of its depth bytecode**, preserving both `L.result = R.result` and
`(⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩`. -/
theorem programLink_formalKey_exact_of_id {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hid : id = buildIdOf (certBytecodeOf cert ex))
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (callableIndexOf (certBytecodeOf cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf wordsOf,
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec_of_id hid hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  have hsem := keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id
    cert := cert
    callableId := callableIndexOf (certBytecodeOf cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
        Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩⟩

/-- Exact `ProgramLink` for a certificate built by `buildFromCompiled`. -/
theorem programLink_formalKey_exact_fromCompiled {source : Aiur.Generic.Source Fp} {entry : String}
    {specialized : Aiur.Generic.Specialized source [entry]}
    {compiled : Optimized.GenericArtifact specialized}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildFromCompiled specialized compiled groups ex = .ok ⟨id, cert⟩)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (callableIndexOf (certBytecodeOf cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf wordsOf,
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ :=
  programLink_formalKey_exact_of_id (buildFromCompiled_id hb) hk hsys R

/-- Exact `ProgramLink` for a per-chip certificate built by `buildFromExportPerChip` over any
supplied execution export `ex` (e.g. `Modules.Prepared.exportExecutionFromInlined`). -/
theorem programLink_formalKey_exact_fromExport_perChip {source : Aiur.Generic.Source Fp}
    {entry : String} {groups : List (String × List String)} {ex : Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf pc.cert (callableIndexOf (certBytecodeOf pc.cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf wordsOf,
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, pc.cert⟩ :=
  programLink_formalKey_exact_of_id (buildFromExportPerChip_id hb) hk hsys R

/-- `ProgramLink` for a per-chip certificate built by `buildFromExportPerChip`. -/
theorem programLink_formalKey_fromExport_perChip {source : Aiur.Generic.Source Fp}
    {entry : String} {groups : List (String × List String)} {ex : Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf pc.cert (callableIndexOf (certBytecodeOf pc.cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (ProgramLink source entry key sys T entryIdx argsOf wordsOf) := by
  obtain ⟨hroot, link, _, _⟩ := programLink_formalKey_exact_fromExport_perChip hb hk hsys R
  exact ⟨hroot, ⟨link⟩⟩

/-- Exact `ProgramLink` for a per-chip certificate built by `buildExportedOfPerChip`. -/
theorem programLink_formalKey_exact_perChip {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf pc.cert (callableIndexOf (certBytecodeOf pc.cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf wordsOf,
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, pc.cert⟩ := by
  obtain ⟨ex', hex', hid⟩ := buildExportedOfPerChip_id hb
  rw [hex] at hex'
  cases hex'
  exact programLink_formalKey_exact_of_id hid hk hsys R

/-- Per-chip degree-budget companion to `programLink_formalKey_result`. -/
theorem programLink_formalKey_result_perChip {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf pc.cert (callableIndexOf (certBytecodeOf pc.cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf wordsOf, L.result = R.result := by
  obtain ⟨hroot, link, hres, _⟩ := programLink_formalKey_exact_perChip hb hex hk hsys R
  exact ⟨hroot, ⟨link, hres⟩⟩

/-- Per-chip degree-budget companion to `programLink_formalKey`. -/
theorem programLink_formalKey_perChip {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key) (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf pc.cert (callableIndexOf (certBytecodeOf pc.cert ex)) entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (ProgramLink source entry key sys T entryIdx argsOf wordsOf) := by
  obtain ⟨hroot, link, _, _⟩ := programLink_formalKey_exact_perChip hb hex hk hsys R
  exact ⟨hroot, ⟨link⟩⟩

/-! ## Vectorized Program Links (`VectorizedProgramLink`) -/

/-- The lowered vectorized system of a vectorized compilation at the production lowering parameters. -/
abbrev loweredOfVectorizedCert {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (vcert : CompiledVectorizedCertOf source entry id)
    (callableId : String → Nat) (fixedMaps : List FixedMapMeta) (romWidths : List Nat) :
    List (CompiledCircuit Fp) :=
  Optimized.Vectorize.lowerVectorizedFullSystem callableId vcert.vplan fixedMaps romWidths
    2 true 3 .vectorized

/-- **Vectorized companion of `ProgramLink`**: links a pinned verifying key, its pinned system
`sys`, and its fixed trace `T` to a certified horizontally vectorized compilation
`CompiledVectorizedCertOf source entry id`. -/
structure VectorizedProgramLink (source : Aiur.Generic.Source Fp) (entry : String) (key : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (idx : ℕ) {Pub : Type}
    (argsOf : Pub → List (SourceValue Fp)) (wordsOf : Pub → List Fp) where
  id : String → Except String Nat
  vcert : CompiledVectorizedCertOf source entry id
  callableId : String → Nat
  idOk : ∀ x n, id x = .ok n → n = callableId x
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  names : (circuitNames vcert.base.plan).Nodup
  romNodup : romWidths.Nodup
  romWidthsLt : ∀ w ∈ romWidths, w < 2 ^ 63
  memWidth : ∀ c ∈ allChips vcert.base.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  enables : ∀ c ∈ allChips vcert.base.plan, checkChipEnables c = true
  keyRom : ∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths
  fnLanes : ∀ (i : ℕ)
    (hi : i < (Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vcert.vplan).length),
    vcert.vplan.lanesOf
      ((Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vcert.vplan)[i]'hi).name ≤
      keyCircuitRowWeight (key.circuits.getD i default)
  sem : Ix.Cert.IxVMBridge.KeyGraphSem sys
    (loweredOfVectorizedCert vcert callableId fixedMaps romWidths)
  fixedSem : Ix.Cert.IxVMBridge.FixedTableSem sys T
    (Depth.system vcert.base.cfg vcert.base.prepared.system) callableId
    (Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vcert.vplan).length
    (lowerFixedTables (F := Fp) fixedMaps 2)
  romLanes : ∀ (j : ℕ) (hj : j < romWidths.length),
    romLayoutLanes .vectorized romWidths[j] ≤
      keyCircuitRowWeight (key.circuits.getD
        ((Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered callableId vcert.vplan).length +
          (lowerFixedTables (F := Fp) fixedMaps 2).length + j) default)
  rootOf : Pub → Message Fp
  wiresOf : Pub → List (WireValue Fp)
  output : WireValue Fp
  result : Value Fp
  signed : ∀ p, Erasure.Signed vcert.base.compiled.system ⟨entry, wiresOf p, output⟩
  rooted : ∀ p, Depth.erase vcert.base.cfg (rootOf p) =
    Erasure.message vcert.base.compiled.system ⟨entry, wiresOf p, output⟩
  outside : ∀ p, (rootOf p).channel ∉ vcert.base.cfg.names
  arguments : ∀ p, DecodesValues vcert.base.specialized.program.enums (wiresOf p)
    (entryValues (argsOf p))
  decoded : output.decode vcert.base.specialized.program.enums = some result
  rootEncode : ∀ p, trimZeros (encode callableId (rootOf p)) = trimZeros (claimFpOf idx (wordsOf p))
  shaped : ∀ p, Shaped.check (Depth.system vcert.base.cfg vcert.base.prepared.system)
    (allChips vcert.base.plan) callableId (rootOf p) (2 ^ 63) = true
  ctxEmpty : ∀ p, (Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootOf p) = .ok ()

theorem formalKeyOfVectorizedCertOf_spec {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat} {vcert : CompiledVectorizedCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    (hb : buildExportedOf source entry groups = .ok ⟨id, vcert.base⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfVectorizedCertOf vcert ex entryIdx = .ok key) :
    (∀ x n, id x = .ok n → n = callableIndexOf (certBytecodeOf vcert.base ex) x) ∧
      callableIndexOf (certBytecodeOf vcert.base ex) entry = entryIdx ∧
      key.preprocessedCommit.isSome = true ∧
      ∃ fixedMaps, fixedMapsOf (certBytecodeOf vcert.base ex) = .ok fixedMaps ∧
        VectorizedPlanKeyFacts key vcert.vplan (callableIndexOf (certBytecodeOf vcert.base ex))
          fixedMaps (romWidthsOfPlan (certBytecodeOf vcert.base ex) vcert.base.plan) := by
  obtain ⟨ex', hex', hid⟩ := buildExportedOf_id hb
  rw [hex] at hex'
  cases hex'
  obtain ⟨hentry, hkp, hc⟩ := formalKeyOfVectorizedCertOf_ok hk
  exact ⟨fun x n h => buildIdOf_ok (hid ▸ h), hentry, hc, keyOfVectorizedPlan_spec hkp⟩

theorem formalKeyOfVectorizedCertOf_fixedTableSem {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {vcert : CompiledVectorizedCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    {sys : System Goldilocks Digest}
    (hk : formalKeyOfVectorizedCertOf vcert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys) :
    ∃ fixedMaps, fixedMapsOf (certBytecodeOf vcert.base ex) = .ok fixedMaps ∧
      key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys
          (Ix.Cert.MultiStark.FixedTables.fixedTrace sys
            (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex)).fixedTables)] ∧
      Ix.Cert.MultiStark.FormalKey.FixedTableSem sys
        (Ix.Cert.MultiStark.FixedTables.fixedTrace sys
          (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex)).fixedTables)
        (Depth.system vcert.base.cfg vcert.base.prepared.system)
        (callableIndexOf (certBytecodeOf vcert.base ex))
        (Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered
          (callableIndexOf (certBytecodeOf vcert.base ex)) vcert.vplan).length
        (lowerFixedTables (F := Fp) fixedMaps 2) := by
  obtain ⟨-, hkp, hc⟩ := formalKeyOfVectorizedCertOf_ok hk
  obtain ⟨fixedMaps, hfm, hcom, hsem⟩ := keyOfVectorizedPlan_fixedTableSem hkp hsys
  refine ⟨fixedMaps, hfm, ?_, hsem⟩
  rcases hcom with hcom | ⟨hnone, -⟩
  · exact hcom
  · rw [hnone] at hc; cases hc

theorem vectorizedProgramLink_formalKey_result {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat} {vcert : CompiledVectorizedCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildExportedOf source entry groups = .ok ⟨id, vcert.base⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfVectorizedCertOf vcert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf vcert.base (callableIndexOf (certBytecodeOf vcert.base ex)) entryIdx
      argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : VectorizedProgramLink source entry key sys T entryIdx argsOf wordsOf,
        L.result = R.result := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfVectorizedCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfVectorizedCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  have hsem := keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id
    vcert := vcert
    callableId := callableIndexOf (certBytecodeOf vcert.base ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := romWidthsOfPlan (certBytecodeOf vcert.base ex) vcert.base.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    fnLanes := P.fnLanes
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
        Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl⟩⟩

theorem vectorizedProgramLink_formalKey {source : Aiur.Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat} {vcert : CompiledVectorizedCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hb : buildExportedOf source entry groups = .ok ⟨id, vcert.base⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfVectorizedCertOf vcert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf vcert.base (callableIndexOf (certBytecodeOf vcert.base ex)) entryIdx
      argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (VectorizedProgramLink source entry key sys T entryIdx argsOf wordsOf) := by
  obtain ⟨hroot, link, _⟩ := vectorizedProgramLink_formalKey_result hb hex hk hsys R
  exact ⟨hroot, ⟨link⟩⟩

end Ix.Cert.ProgramBridge
