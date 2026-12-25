import Ix.Cert.ProgramBridge.Consumer
import Aiur.Optimized.Depth.Grouped

set_option autoImplicit false

/-! # Bridge between `Modules.Prepared` / `ModulesArtifact` and `ProgramBridge`

Connects the module-level compilation structures (`Aiur.Modules.Prepared`,
`Aiur.Optimized.ModulesArtifact`) produced by the `IxCCAiur` compiler driver with the
`Generic.Source`-based structures (`CompiledCertOf`, `ProgramLink`) used by
`Ix.Cert.ProgramBridge`:

* `CompiledCertOf.toModulesArtifact` and `compiledCertOfModulesArtifact` transport a single-entry
  compilation (`prepared.entries = [entry]`) in both directions between `GenericArtifact`
  over `Generic.Specialized prepared.environment.source [entry]` and `ModulesArtifact prepared`.
* `evalFnBounded_of_fieldPlainBase` and `modules_evalFnBounded_of_fieldPlainBase` lift CertiFRI's
  `BatchStatementHoldsFieldPlainBase` directly to call-depth-bounded source execution
  (`Generic.OpenSource.EvalFnBounded` and `Modules.Prepared.EvalFnBounded`) together with the
  heap representation relation `Represents`, without any deterministic extraction assumption.
* `modules_evalFn_of_fieldPlainBase` delivers unbounded `Modules.Prepared.EvalFn`.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Depth Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Generic.SourceSemantics (ObsFn CallsInROM)

/-! ## Transport between `GenericArtifact` and `ModulesArtifact` -/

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
def CompiledCertOf.toModulesArtifact {moduleProg : Modules.Program Fp}
    (prepared : Modules.Prepared moduleProg) {entry : String} {id : String → Except String Nat}
    (hentries : prepared.entries = [entry])
    (cert : CompiledCertOf prepared.environment.source entry id) :
    ModulesArtifact prepared :=
  let pair := transportGenericArtifact hentries.symm cert.specialized cert.compiled
  ⟨pair.1, pair.2⟩

/-- Helper transporting a `GenericArtifact` and its checked depth/grouping plan along an
equality `entries = [entry]` into a `CompiledCertOf source entry id`. -/
def compiledCertOfEntries {source : Generic.Source Fp} {entries : List String} {entry : String}
    {id : String → Except String Nat}
    (hentries : entries = [entry])
    (specialized : Generic.Specialized source entries)
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    (cfg : Depth.Config) (measures : Depth.Structural.Plan)
    (singles : List (Chip Fp)) (groups : List (Grouping.Packed Fp id))
    (planCertChecked : checkPlanCertificate (Depth.system cfg physical.system) singles groups = true)
    (depthPlanChecked :
      physical.checkDepthPlan compiled.inlined.program cfg measures
        (⟨singles, groups, checkPlanCertificate_sound planCertChecked⟩ :
          Grouping.Plan (Depth.system cfg physical.system) id) = true) :
    CompiledCertOf source entry id := by
  subst hentries
  exact {
    specialized := specialized
    compiled := compiled
    prepared := physical
    cfg := cfg
    measures := measures
    singles := singles
    groups := groups
    planCertChecked := planCertChecked
    depthPlanChecked := depthPlanChecked
  }

/-- Convert a single-entry `ModulesArtifact prepared` together with its checked physical, depth,
and grouping certificates into a `CompiledCertOf prepared.environment.source entry id`. -/
def compiledCertOfModulesArtifact {moduleProg : Modules.Program Fp}
    (prepared : Modules.Prepared moduleProg) {entry : String} {id : String → Except String Nat}
    (hentries : prepared.entries = [entry])
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    (cfg : Depth.Config) (measures : Depth.Structural.Plan)
    (singles : List (Chip Fp)) (groups : List (Grouping.Packed Fp id))
    (planCertChecked : checkPlanCertificate (Depth.system cfg physical.system) singles groups = true)
    (depthPlanChecked :
      physical.checkDepthPlan compiled.circuit.inlined.program cfg measures
        (⟨singles, groups, checkPlanCertificate_sound planCertChecked⟩ :
          Grouping.Plan (Depth.system cfg physical.system) id) = true) :
    CompiledCertOf prepared.environment.source entry id :=
  compiledCertOfEntries hentries compiled.specialized compiled.circuit physical cfg measures
    singles groups planCertChecked depthPlanChecked

/-- When `prepared.selections = [sel]`, the entry list of `prepared` is `[sel.resolved.name]`
and `prepared.find? sel.external = some sel`. -/
theorem modules_entries_singleton {moduleProg : Modules.Program Fp}
    {prepared : Modules.Prepared moduleProg}
    {sel : Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.selections = [sel]) :
    prepared.entries = [sel.resolved.name] ∧ prepared.find? sel.external = some sel := by
  constructor
  · simp [Modules.Prepared.entries, hsel]
  · simp [Modules.Prepared.find?, hsel]

/-! ## Call-depth-bounded source execution from `BatchStatementHoldsFieldPlainBase` -/

/-- The call-depth bound delivered by `Physical.Prepared.depth_grouped_activated_heap_sound_bounded`
for a certified compilation `cert` and row count `n`. -/
def depthCallBound {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) (n : Nat) : Nat :=
  (n * cert.compiled.inlined.program.functions.length) *
    (cert.compiled.inlined.maxExpandDepth + 1) +
    cert.compiled.inlined.maxExpandDepth

/-- From an accepted batch statement and a `ProgramLink`, extract a valid ROM (`≤ 2^39` entries),
accepted memo rows (`≤ 2^39` rows), a call-depth-bounded source evaluation `EvalFnBounded` of
`entry (argsOf p)` with explicit depth bound `depthCallBound L.cert rows.length`, and the heap
representation relation `Represents` tying the source return value to `L.result`. -/
theorem evalFnBounded_of_fieldPlainBase {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : ProgramLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp))
      (value : SourceValue Fp) (heap : Heap Fp),
      rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
      L.cert.plan.checkMemo (Erasure.rawROM rom) (L.rootOf p) rows = .ok () ∧
      Generic.OpenSource.EvalFnBounded source.world
        (depthCallBound L.cert rows.length) entry (argsOf p) [] value heap ∧
      Represents
        ((Erasure.typedROM L.cert.compiled.system rom).decode L.cert.specialized.program.enums)
        heap value L.result := by
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    memoFacts_of_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨value, heap, heval, hrep⟩ :=
    L.cert.prepared.depth_grouped_activated_heap_sound_bounded L.cert.compiled
      L.cert.depthCertified L.cert.bitsLe24 L.cert.plan L.cert.wellFormedActivation
      (List.mem_singleton.mpr rfl) hvalid (L.signed p) (L.rooted p) (L.outside p)
      hrowsLen Depth.goldilocks_characteristic hmemo (L.arguments p) L.decoded
  exact ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, hmemo, heval, hrep⟩

/-- Module-level call-depth-bounded soundness from `BatchStatementHoldsFieldPlainBase`:
when `L` links a key to `prepared.environment.source` at a selected entry `sel`, an accepted
batch statement yields `Modules.Prepared.EvalFnBounded` at `external` with explicit call-depth
bound `depthCallBound L.cert rows.length`. -/
theorem modules_evalFnBounded_of_fieldPlainBase {moduleProg : Modules.Program Fp}
    (prepared : Modules.Prepared moduleProg)
    {external : String}
    {sel : Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : ProgramLink prepared.environment.source sel.resolved.name key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp))
      (value : SourceValue Fp) (heap : Heap Fp),
      rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
      L.cert.plan.checkMemo (Erasure.rawROM rom) (L.rootOf p) rows = .ok () ∧
      prepared.EvalFnBounded (depthCallBound L.cert rows.length) external (argsOf p) value heap ∧
      Represents
        ((Erasure.typedROM L.cert.compiled.system rom).decode L.cert.specialized.program.enums)
        heap value L.result := by
  obtain ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, hmemo, heval, hrep⟩ :=
    evalFnBounded_of_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  exact ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, hmemo, ⟨sel, hsel, heval⟩, hrep⟩

/-- Module-level unbounded `Modules.Prepared.EvalFn` from `BatchStatementHoldsFieldPlainBase`. -/
theorem modules_evalFn_of_fieldPlainBase {moduleProg : Modules.Program Fp}
    (prepared : Modules.Prepared moduleProg)
    {external : String}
    {sel : Modules.Selection moduleProg prepared.environment.assembly.instances}
    (hsel : prepared.find? external = some sel)
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : ProgramLink prepared.environment.source sel.resolved.name key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp))
      (value : SourceValue Fp) (heap : Heap Fp),
      rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
      L.cert.plan.checkMemo (Erasure.rawROM rom) (L.rootOf p) rows = .ok () ∧
      prepared.EvalFn external (argsOf p) value heap ∧
      Represents
        ((Erasure.typedROM L.cert.compiled.system rom).decode L.cert.specialized.program.enums)
        heap value L.result := by
  obtain ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, hmemo, ⟨sel', hsel', heval⟩, hrep⟩ :=
    modules_evalFnBounded_of_fieldPlainBase prepared hsel L h hmsg hrows hheights htwo hlk hclaims
  exact ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, hmemo,
    ⟨sel', hsel', heval.toEvalFn⟩, hrep⟩

end Ix.Cert.ProgramBridge
