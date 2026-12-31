import Ix.Cert.ProgramBridge.Consumer
import Ix.Cert.IxVMBridge.TwoRun
import Ix.Cert.IxVMBridge.Final
import Ix.Cert.Aggr.RecursionPcdIx
import Aiur.Optimized.Depth.Grouped

set_option autoImplicit false
set_option maxRecDepth 4000

/-! # Probabilistic Single-Run, Two-Run, and `VmChildStatement` Bridge for Compiled IxVM

Replaces any assumed deterministic trace extraction (`CompiledLeafCircuitWitness.extract`) with
CertiFRI's probabilistic random-oracle byte soundness (`soundness_verifyBatchBytes_imported_field_base_tight`)
and two-batch composition (`TwoRun.prob_twoBatch_le`), parameterized over any compiled IxVM
`ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d)`:

* **Single-run & two-run consumer predicates**:
  - `CompiledIxVMConsumer1` / `CompiledIxVMConsumer2` (observed `ObsFn` derivations with `CallsInROM`);
  - `CompiledIxVMConsumer1Bounded` / `CompiledIxVMConsumer2Bounded` (call-depth-bounded
    `Generic.OpenSource.EvalFnBounded` derivations together with `Represents ... L.result`,
    directly matching `IxCCAiur.IxVM`'s `ParamsEntry` + `BigNat` backward simulation).
* **Probabilistic headlines**:
  - `compiled_ixvm_single_run_soundness` & `compiled_ixvm_single_run_soundness_bits_124` (124-bit
    universal work-bit form);
  - `compiled_ixvm_two_run_soundness` & `compiled_ixvm_two_run_soundness_bounded` (two-run
    binding + typing composition in `twoBatchExperiment`, matching
    `IxVMBridge.ixvm_two_run_soundness_end_to_end`);
  - `compiled_ixvm_two_run_soundness_bits_123` (123-bit universal work-bit form + fixed-budget
    corollaries at `T ≤ 2^60` and `T ≤ 2^80`).
* **Aggregator child bridge (`VmChildStatement`)**:
  - `compiledConsumer1_of_vmChildStatement`, `compiledConsumer1Bounded_of_vmChildStatement`,
    `compiledConsumer2_of_vmChildStatements`, and `compiledConsumer2Bounded_of_vmChildStatements`,
    connecting `Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement` directly to the compiled IxVM
    consumer statements for recursive aggregation.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr.Recursion (ByteNode)
open Ix.Cert.Aggr.RecursionIx (IsVmNode)
open Ix.Cert.Aggr.RecursionConsumer (LeafFacts)
open Ix.Cert.Aggr.RecursionPcdIx (VmChildStatement)
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Depth Aiur.Optimized.Grouping
open Aiur.Generic.SourceSemantics (ObsFn CallsInROM)

/-! ## Compiled IxVM Consumer Statements -/

/-- Call-depth bound for a compiled IxVM certificate at row count `n`. -/
def compiledCallDepthBound {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) (n : Nat) : Nat :=
  (n * cert.compiled.inlined.program.functions.length) *
    (cert.compiled.inlined.maxExpandDepth + 1) +
    cert.compiled.inlined.maxExpandDepth

/-- Single-run observed consumer statement for a compiled IxVM entry on claim digest `d`. -/
def CompiledIxVMConsumer1 (source : Generic.Source Fp) (entry : String)
    (argsOf : Digest16 → List (SourceValue Fp))
    (P : List (Generic.SourceSemantics.Call Fp) → Digest16 → Prop) (d : Digest16) : Prop :=
  ∃ (value : SourceValue Fp) (heap : Heap Fp) (calls : List (Generic.SourceSemantics.Call Fp)),
    ObsFn source.world entry (argsOf d) [] value heap calls ∧ P calls d

/-- Two-run (binding + typing) observed consumer statement for a compiled IxVM entry on
binding claim digest `dB` and typing claim digest `dA`. -/
def CompiledIxVMConsumer2 (source : Generic.Source Fp) (entry : String)
    (argsOf : Digest16 → List (SourceValue Fp))
    (P2 : List (Generic.SourceSemantics.Call Fp) → List (Generic.SourceSemantics.Call Fp) → Digest16 → Digest16 → Prop)
    (dA dB : Digest16) : Prop :=
  ∃ (vB : SourceValue Fp) (hB : Heap Fp) (callsB : List (Generic.SourceSemantics.Call Fp)),
    ObsFn source.world entry (argsOf dB) [] vB hB callsB ∧
    ∃ (vA : SourceValue Fp) (hA : Heap Fp) (callsA : List (Generic.SourceSemantics.Call Fp)),
      ObsFn source.world entry (argsOf dA) [] vA hA callsA ∧
      P2 callsA callsB dA dB

/-- Single-run call-depth-bounded execution witness for a linked compiled IxVM entry on claim
digest `d`: valid ROM (`≤ 2^39`), accepted memo rows (`≤ 2^39`), call-depth-bounded source
evaluation `EvalFnBounded`, and heap representation of `L.result`. -/
def CompiledIxVMExecBounded {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    (d : Digest16) : Prop :=
  ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp))
    (value : SourceValue Fp) (heap : Heap Fp),
    rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
    L.cert.plan.checkMemo (Erasure.rawROM rom) (L.rootOf d) rows = .ok () ∧
    Generic.OpenSource.EvalFnBounded source.world
      (compiledCallDepthBound L.cert rows.length) entry (argsOf d) [] value heap ∧
    Represents
      ((Erasure.typedROM L.cert.compiled.system rom).decode L.cert.specialized.program.enums)
      heap value L.result

/-- Two-run (binding + typing) call-depth-bounded execution witness for a linked compiled IxVM
entry on binding digest `dB` and typing digest `dA`, together with a semantic consequence `Q`. -/
def CompiledIxVMConsumer2Bounded {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    (Q : Digest16 → Digest16 → Prop) (dA dB : Digest16) : Prop :=
  CompiledIxVMExecBounded L dB ∧ CompiledIxVMExecBounded L dA ∧ Q dA dB

/-! ## Deterministic Steps from `BatchStatementHoldsFieldPlainBase` & `LeafFacts` -/

theorem compiledConsumer1_of_fieldPlainBase {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {P : List (Generic.SourceSemantics.Call Fp) → Digest16 → Prop} (hP : CircuitSoundOf source entry argsOf P)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {d : Digest16}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFp idx d]) :
    CompiledIxVMConsumer1 source entry argsOf P d := by
  obtain ⟨value, heap, calls, hobs, -, hp⟩ :=
    consumerOf_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims P hP
  exact ⟨value, heap, calls, hobs, hp⟩

theorem compiledExecBounded_of_fieldPlainBase {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {d : Digest16}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFp idx d]) :
    CompiledIxVMExecBounded L d := by
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    memoFacts_of_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨value, heap, heval, hrep⟩ :=
    L.cert.prepared.depth_grouped_activated_heap_sound_bounded L.cert.compiled
      L.cert.depthCertified L.cert.bitsLe24 L.cert.plan L.cert.wellFormedActivation
      (List.mem_singleton.mpr rfl) hvalid (L.signed d) (L.rooted d) (L.outside d)
      hrowsLen Depth.goldilocks_characteristic hmemo (L.arguments d) L.decoded
  exact ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, hmemo, heval, hrep⟩

theorem compiledConsumer2_of_fieldPlainBase {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {P2 : List (Generic.SourceSemantics.Call Fp) → List (Generic.SourceSemantics.Call Fp) → Digest16 → Digest16 → Prop}
    (hP2 : CircuitSoundOf source entry argsOf fun callsB dB =>
      CircuitSoundOf source entry argsOf fun callsA dA => P2 callsA callsB dA dB)
    {B : Cryptix.CertiFRI.Stark.BatchBounds}
    {preB preA : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest} {dB dA : Digest16}
    (hB : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B preB)
    (hA : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B preA)
    (fB : messagesOk key preB.headers.size preB.messages = true ∧ batchRowsOk key preB = true ∧
      (∀ q ∈ shardPairs preB, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs preB,
        q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
      Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys preB + 1 < 2 ^ 63 ∧
      batchClaimsFp preB = [claimFp idx dB])
    (fA : messagesOk key preA.headers.size preA.messages = true ∧ batchRowsOk key preA = true ∧
      (∀ q ∈ shardPairs preA, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
      (∀ q ∈ shardPairs preA,
        q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
      Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys preA + 1 < 2 ^ 63 ∧
      batchClaimsFp preA = [claimFp idx dA]) :
    CompiledIxVMConsumer2 source entry argsOf P2 dA dB := by
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := fB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := fA
  obtain ⟨vB, hB', callsB, oB, -, hsB⟩ :=
    consumerOf_fieldPlainBase L hB mB rB hhB htB lB cB _ hP2
  obtain ⟨vA, hA', callsA, oA, -, hsA⟩ :=
    consumerOf_fieldPlainBase L hA mA rA hhA htA lA cA _ hsB
  exact ⟨vB, hB', callsB, oB, vA, hA', callsA, oA, hsA⟩

/-! ## `LeafFacts` and `VmChildStatement` Bridges (for Recursive Aggregation) -/

theorem compiledConsumer1_of_leafFacts {source : Generic.Source Fp} {entry : String}
    {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    {P : List (Generic.SourceSemantics.Call Fp) → Digest16 → Prop} (hP : CircuitSoundOf source entry argsOf P)
    {d : Digest16} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    (h : LeafFacts kV sysV TV idx d pre) :
    CompiledIxVMConsumer1 source entry argsOf P d := by
  obtain ⟨hs, hm, hr, hh, ht, hl, hc⟩ := h
  exact compiledConsumer1_of_fieldPlainBase L hP hs hm hr hh ht hl hc

theorem compiledExecBounded_of_leafFacts {source : Generic.Source Fp} {entry : String}
    {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    {d : Digest16} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    (h : LeafFacts kV sysV TV idx d pre) :
    CompiledIxVMExecBounded L d := by
  obtain ⟨hs, hm, hr, hh, ht, hl, hc⟩ := h
  exact compiledExecBounded_of_fieldPlainBase L hs hm hr hh ht hl hc

/-! ## Vectorized Compiled IxVM Bounded Execution Bridges -/

/-- Single-run call-depth-bounded execution witness for a linked vectorized compiled IxVM entry
on claim digest `d` under explicit row cap `rowCap ≤ 2^39`. -/
def CompiledIxVMVectorizedExecBounded {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    (rowCap : Nat) (d : Digest16) : Prop :=
  ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp))
    (value : SourceValue Fp) (heap : Heap Fp),
    rom.Valid ∧ rom.entries.length ≤ rowCap ∧ rows.length ≤ rowCap ∧
    L.vcert.base.plan.checkMemo (Erasure.rawROM rom) (L.rootOf d) rows = .ok () ∧
    Generic.OpenSource.EvalFnBounded source.world
      (compiledCallDepthBound L.vcert.base rows.length) entry (argsOf d) [] value heap ∧
    Represents
      ((Erasure.typedROM L.vcert.base.compiled.system rom).decode
        L.vcert.base.specialized.program.enums)
      heap value L.result

theorem compiledVectorizedConsumer1_of_fieldPlainBase {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {P : List (Generic.SourceSemantics.Call Fp) → Digest16 → Prop}
    (hP : CircuitSoundOf source entry argsOf P)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {d : Digest16}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOk key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFp idx d]) :
    CompiledIxVMConsumer1 source entry argsOf P d := by
  obtain ⟨value, heap, calls, hobs, -, hp⟩ :=
    consumerOf_vectorized_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims P hP
  exact ⟨value, heap, calls, hobs, hp⟩

theorem compiledVectorizedExecBounded_of_fieldPlainBase_withCap {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {d : Digest16}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOkWithCap rowCap key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFp idx d]) :
    CompiledIxVMVectorizedExecBounded L rowCap d := by
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    memoFacts_of_vectorized_fieldPlainBase_withCap L h hmsg hrows hheights htwo hlk hclaims
  have hcap := (pairsRowsWeighted_le_of_batchRowsOkWithCap key pre hrows).1
  obtain ⟨value, heap, heval, hrep⟩ :=
    L.vcert.base.prepared.depth_grouped_activated_heap_sound_bounded L.vcert.base.compiled
      L.vcert.base.depthCertified L.vcert.base.bitsLe24 L.vcert.base.plan
      L.vcert.base.wellFormedActivation (List.mem_singleton.mpr rfl) hvalid (L.signed d)
      (L.rooted d) (L.outside d) (hrowsLen.trans hcap) Depth.goldilocks_characteristic hmemo
      (L.arguments d) L.decoded
  exact ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, hmemo, heval, hrep⟩

theorem compiledVectorizedExecBounded_of_leafFacts {source : Generic.Source Fp} {entry : String}
    {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    {d : Digest16} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    (h : LeafFacts kV sysV TV idx d pre) :
    CompiledIxVMVectorizedExecBounded L (2 ^ 39) d := by
  obtain ⟨hs, hm, hr, hh, ht, hl, hc⟩ := h
  have hmax : Ix.Cert.MultiStark.MAX_BATCH_ROWS = 2 ^ 39 := by decide
  rw [← hmax]
  exact compiledVectorizedExecBounded_of_fieldPlainBase_withCap L hs hm
    ((batchRowsOkWithCap_max kV pre).trans hr) hh ht hl hc

theorem compiledVectorizedExecBounded_of_vmChildStatement {source : Generic.Source Fp}
    {entry : String}
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    {c : ByteNode} (hvm : VmChildStatement kA kV sysV TV idx c)
    (his : IsVmNode kA kV c) {d : Digest16} (hcl : ClaimsFor idx d c.2.1) :
    CompiledIxVMVectorizedExecBounded L (2 ^ 39) d :=
  compiledVectorizedExecBounded_of_leafFacts L (hvm his d hcl)

theorem compiledConsumer2_of_leafFacts {source : Generic.Source Fp} {entry : String}
    {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    {P2 : List (Generic.SourceSemantics.Call Fp) → List (Generic.SourceSemantics.Call Fp) → Digest16 → Digest16 → Prop}
    (hP2 : CircuitSoundOf source entry argsOf fun callsB dB =>
      CircuitSoundOf source entry argsOf fun callsA dA => P2 callsA callsB dA dB)
    {dA dB : Digest16} {preA preB : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    (hB : LeafFacts kV sysV TV idx dB preB) (hA : LeafFacts kV sysV TV idx dA preA) :
    CompiledIxVMConsumer2 source entry argsOf P2 dA dB := by
  obtain ⟨sB, fB⟩ := hB
  obtain ⟨sA, fA⟩ := hA
  exact compiledConsumer2_of_fieldPlainBase L hP2 sB sA fB fA

/-- `VmChildStatement` for a compiled IxVM child node delivers `CompiledIxVMConsumer1`
without any deterministic extraction assumption. -/
theorem compiledConsumer1_of_vmChildStatement {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    {P : List (Generic.SourceSemantics.Call Fp) → Digest16 → Prop} (hP : CircuitSoundOf source entry argsOf P)
    {c : ByteNode} (hvm : VmChildStatement kA kV sysV TV idx c)
    (his : IsVmNode kA kV c) {d : Digest16} (hcl : ClaimsFor idx d c.2.1) :
    CompiledIxVMConsumer1 source entry argsOf P d :=
  compiledConsumer1_of_leafFacts L hP (hvm his d hcl)

/-- `VmChildStatement` for a compiled IxVM child node delivers `CompiledIxVMExecBounded`. -/
theorem compiledExecBounded_of_vmChildStatement {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    {c : ByteNode} (hvm : VmChildStatement kA kV sysV TV idx c)
    (his : IsVmNode kA kV c) {d : Digest16} (hcl : ClaimsFor idx d c.2.1) :
    CompiledIxVMExecBounded L d :=
  compiledExecBounded_of_leafFacts L (hvm his d hcl)

/-- Two `VmChildStatement` child nodes (binding `cB` and typing `cA`) deliver
`CompiledIxVMConsumer2`. -/
theorem compiledConsumer2_of_vmChildStatements {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    {P2 : List (Generic.SourceSemantics.Call Fp) → List (Generic.SourceSemantics.Call Fp) → Digest16 → Digest16 → Prop}
    (hP2 : CircuitSoundOf source entry argsOf fun callsB dB =>
      CircuitSoundOf source entry argsOf fun callsA dA => P2 callsA callsB dA dB)
    {cB cA : ByteNode}
    (hvmB : VmChildStatement kA kV sysV TV idx cB) (hisB : IsVmNode kA kV cB)
    (hvmA : VmChildStatement kA kV sysV TV idx cA) (hisA : IsVmNode kA kV cA)
    {dB dA : Digest16} (hclB : ClaimsFor idx dB cB.2.1) (hclA : ClaimsFor idx dA cA.2.1) :
    CompiledIxVMConsumer2 source entry argsOf P2 dA dB :=
  compiledConsumer2_of_leafFacts L hP2 (hvmB hisB dB hclB) (hvmA hisA dA hclA)

/-- Two `VmChildStatement` child nodes (binding `cB` and typing `cA`) deliver
`CompiledIxVMConsumer2Bounded` for any semantic implication `hQ` from the two bounded executions. -/
theorem compiledConsumer2Bounded_of_vmChildStatements {source : Generic.Source Fp} {entry : String}
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    {Q : Digest16 → Digest16 → Prop}
    (hQ : ∀ dA dB, CompiledIxVMExecBounded L dB → CompiledIxVMExecBounded L dA → Q dA dB)
    {cB cA : ByteNode}
    (hvmB : VmChildStatement kA kV sysV TV idx cB) (hisB : IsVmNode kA kV cB)
    (hvmA : VmChildStatement kA kV sysV TV idx cA) (hisA : IsVmNode kA kV cA)
    {dB dA : Digest16} (hclB : ClaimsFor idx dB cB.2.1) (hclA : ClaimsFor idx dA cA.2.1) :
    CompiledIxVMConsumer2Bounded L Q dA dB :=
  have eB := compiledExecBounded_of_vmChildStatement L hvmB hisB hclB
  have eA := compiledExecBounded_of_vmChildStatement L hvmA hisA hclA
  ⟨eB, eA, hQ dA dB eB eA⟩

/-! ## Probabilistic Single-Run & Two-Run Soundness (Random-Oracle Model) -/

/-- **Probabilistic single-run soundness for any compiled IxVM program**: replaces deterministic
trace extraction with CertiFRI's tight random-oracle byte soundness (`tightBound`). -/
theorem compiled_ixvm_single_run_soundness {source : Generic.Source Fp} {entry : String}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {P : List (Generic.SourceSemantics.Call Fp) → Digest16 → Prop} (hP : CircuitSoundOf source entry argsOf P)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor idx d (out r.1.2).1 ∧
                ¬ CompiledIxVMConsumer1 source entry argsOf P d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hfam : familySystem key = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq, hsysT]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw)
      (by simpa [templateKey_eq] using hckT)
  have hfixed : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ := facts_of_accepted hks hroot hdecK hfixed hacc hpol
  exact hnot (compiledConsumer1_of_fieldPlainBase L hP hS hm hr hh ht hl (hcl idx d hc))

/-- **124-bit universal work-bit single-run soundness** for any compiled IxVM,
composed with CertiFRI's `tightBound_bits_124` work-bit bound `hbits`. -/
theorem compiled_ixvm_single_run_soundness_bits_124 {source : Generic.Source Fp} {entry : String}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {P : List (Generic.SourceSemantics.Call Fp) → Digest16 → Prop} (hP : CircuitSoundOf source entry argsOf P)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest)
    (hbits : ∀ Q W : ℕ,
      let prof := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
      let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
      min 1 (tightBound prof.bounds.shards NT N SQ Q W) ≤
        (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor idx d (out r.1.2).1 ∧
                ¬ CompiledIxVMConsumer1 source entry argsOf P d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_single_run_soundness L hP hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW out =>
    (hbound A adv Q W hQ hW out).trans (hbits Q W)⟩

/-- **Probabilistic two-run (binding + typing) soundness for any compiled IxVM program**:
compiled counterpart of `IxVMBridge.ixvm_two_run_soundness_end_to_end`, in `twoBatchExperiment`
with CertiFRI's tight two-run bound. -/
theorem compiled_ixvm_two_run_soundness {source : Generic.Source Fp} {entry : String}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {P2 : List (Generic.SourceSemantics.Call Fp) → List (Generic.SourceSemantics.Call Fp) → Digest16 → Digest16 → Prop}
    (hP2 : CircuitSoundOf source entry argsOf fun callsB dB =>
      CircuitSoundOf source entry argsOf fun callsA dA => P2 callsA callsB dA dB)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
        batchPolicyOk key (proofMessagesBytes proofBytes) proofBytes = true ∧
        (aiurProfile key).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest vkBytes claimsBytes
          (proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      (aiurProfile key).verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        (aiurProfile key).verifyBytesPinnedOf G (encodeKey key) claimsBytes messagesBytes
          proofBytes) ∧
    keyWith key (FixedKeygen.fixedRoot sys T) = key ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16, ClaimsFor idx dB (outB out.1.2.1).1 ∧
                ClaimsFor idx dA (outA out.1.2.1).1 ∧
                ¬ CompiledIxVMConsumer2 source entry argsOf P2 dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  obtain ⟨hkd, -, hcongr, hreal, verifyM, hcomp, hbound⟩ :=
    soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hfam : familySystem key = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq, hsysT]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw)
      (by simpa [templateKey_eq] using hckT)
  have hfixed : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hreal, hcongr, hkd, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
        (aiurProfile key).bounds)
      (fun Q W => min 1 (tightBound (aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards)
        ((aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (aiurProfile key).bounds.toBounds 32) Q W))
      (fun A' adv' Q' W' hQ' hW' output =>
        le_min (prob_le_one _ _ _) (hbound A' adv' Q' W' hQ' hW' output))
      adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := facts_of_accepted hks hroot hdecK hfixed haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := facts_of_accepted hks hroot hdecK hfixed haccA hpolA
  exact hnot (compiledConsumer2_of_fieldPlainBase L hP2 sB sA
    ⟨mB, rB, hhB, htB, lB, cB idx dB hcB⟩ ⟨mA, rA, hhA, htA, lA, cA idx dA hcA⟩)

/-- **Probabilistic two-run call-depth-bounded soundness** for any compiled IxVM program:
connects `twoBatchExperiment` directly to `CompiledIxVMConsumer2Bounded L Q dA dB` (which takes
two `EvalFnBounded` + `Represents ... L.result` executions, matching `IxCCAiur.IxVM`'s
`ParamsEntry` + `BigNat` backward simulation with zero deterministic extraction). -/
theorem compiled_ixvm_two_run_soundness_bounded {source : Generic.Source Fp} {entry : String}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMExecBounded L dB → CompiledIxVMExecBounded L dA → Qsem dA dB)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16, ClaimsFor idx dB (outB out.1.2.1).1 ∧
                ClaimsFor idx dA (outA out.1.2.1).1 ∧
                ¬ CompiledIxVMConsumer2Bounded L Qsem dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hfam : familySystem key = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq, hsysT]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw)
      (by simpa [templateKey_eq] using hckT)
  have hfixed : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
        (aiurProfile key).bounds)
      (fun Q W => min 1 (tightBound (aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards)
        ((aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (aiurProfile key).bounds.toBounds 32) Q W))
      (fun A' adv' Q' W' hQ' hW' output =>
        le_min (prob_le_one _ _ _) (hbound A' adv' Q' W' hQ' hW' output))
      adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := facts_of_accepted hks hroot hdecK hfixed haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := facts_of_accepted hks hroot hdecK hfixed haccA hpolA
  have eB := compiledExecBounded_of_fieldPlainBase L sB mB rB hhB htB lB (cB idx dB hcB)
  have eA := compiledExecBounded_of_fieldPlainBase L sA mA rA hhA htA lA (cA idx dA hcA)
  exact hnot ⟨eB, eA, hQsem dA dB eB eA⟩

/-- Arithmetic helper combining two 124-bit work-bit bounds (`T₁ ≤ T₂`) into one 123-bit bound. -/
theorem twoRun_bits_123_arith {S NT N SQ Q W : ℕ}
    (h1 : min 1 (tightBound S NT N SQ Q W) ≤ (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124)
    (h2 : min 1 (tightBound S NT N SQ (Q + (NT + N)) (W + (NT + N) * (S + 1))) ≤
      (((NT + (Q + (NT + N))) + (NT + N) + (W + (NT + N) * (S + 1)) : ℕ) : ℝ) / 2 ^ 124) :
    min 1 (tightBound S NT N SQ Q W) +
      min 1 (tightBound S NT N SQ (Q + (NT + N)) (W + (NT + N) * (S + 1))) ≤
      (((NT + (Q + (NT + N))) + (NT + N) + (W + (NT + N) * (S + 1)) : ℕ) : ℝ) / 2 ^ 123 := by
  have hle : (((NT + Q) + (NT + N) + W : ℕ) : ℝ) ≤
      (((NT + (Q + (NT + N))) + (NT + N) + (W + (NT + N) * (S + 1)) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (NT + Q) + (NT + N) + W ≤
      (NT + (Q + (NT + N))) + (NT + N) + (W + (NT + N) * (S + 1)))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 124 := by positivity
  have h1' : min 1 (tightBound S NT N SQ Q W) ≤
      (((NT + (Q + (NT + N))) + (NT + N) + (W + (NT + N) * (S + 1)) : ℕ) : ℝ) / 2 ^ 124 :=
    h1.trans (div_le_div_of_nonneg_right hle hpos.le)
  have hsum := add_le_add h1' h2
  refine hsum.trans (le_of_eq ?_)
  ring

/-- **123-bit universal work-bit two-run soundness** for any compiled IxVM program,
composed with CertiFRI's `tightBound_bits_124` work-bit bound `hbits`. -/
theorem compiled_ixvm_two_run_soundness_bits_123 {source : Generic.Source Fp} {entry : String}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMExecBounded L dB → CompiledIxVMExecBounded L dA → Qsem dA dB)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest)
    (hbits : ∀ Q W : ℕ,
      let prof := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
      let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
      min 1 (tightBound prof.bounds.shards NT N SQ Q W) ≤
        (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16, ClaimsFor idx dB (outB out.1.2.1).1 ∧
                ClaimsFor idx dA (outA out.1.2.1).1 ∧
                ¬ CompiledIxVMConsumer2Bounded L Qsem dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            (((NT + (Q + (NT + N))) + (NT + N) + (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ) /
              2 ^ 123 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_two_run_soundness_bounded L hQsem hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW outB outA =>
    (hbound A adv Q W hQ hW outB outA).trans
      (twoRun_bits_123_arith (hbits Q W) (hbits _ _))⟩

/-- Fixed-budget corollary (`T ≤ 2 ^ 60` gives failure probability `≤ 1 / 2 ^ 63`). -/
theorem twoRun_budget_60 {Wtot : ℕ} (h : Wtot ≤ 2 ^ 60) :
    (Wtot : ℝ) / 2 ^ 123 ≤ 1 / 2 ^ 63 := by
  have hR : (Wtot : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h
  calc (Wtot : ℝ) / 2 ^ 123 ≤ (2 ^ 60 : ℝ) / 2 ^ 123 :=
        div_le_div_of_nonneg_right hR (by positivity)
    _ = 1 / 2 ^ 63 := by ring

/-- Fixed-budget corollary (`T ≤ 2 ^ 80` gives failure probability `≤ 1 / 2 ^ 43`). -/
theorem twoRun_budget_80 {Wtot : ℕ} (h : Wtot ≤ 2 ^ 80) :
    (Wtot : ℝ) / 2 ^ 123 ≤ 1 / 2 ^ 43 := by
  have hR : (Wtot : ℝ) ≤ 2 ^ 80 := by exact_mod_cast h
  calc (Wtot : ℝ) / 2 ^ 123 ≤ (2 ^ 80 : ℝ) / 2 ^ 123 :=
        div_le_div_of_nonneg_right hR (by positivity)
    _ = 1 / 2 ^ 43 := by ring

/-! ## Probabilistic Single-Run & Two-Run Soundness for Vectorized Compiled IxVM (`lanes ≤ 16`) -/

/-- Two-run (binding + typing) call-depth-bounded execution witness for a linked vectorized
compiled IxVM entry (`lanes ≤ 16`) on binding digest `dB` and typing digest `dA`. -/
def CompiledIxVMVectorizedConsumer2Bounded {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    (Q : Digest16 → Digest16 → Prop) (dA dB : Digest16) : Prop :=
  CompiledIxVMVectorizedExecBounded L (2 ^ 39) dB ∧
  CompiledIxVMVectorizedExecBounded L (2 ^ 39) dA ∧
  Q dA dB

/-- **Probabilistic single-run soundness** for any certified vectorized (`lanes ≤ 16`) compiled
IxVM program: connects `byteExperiment` directly to `CompiledIxVMConsumer1` with CertiFRI's tight
bound. -/
theorem compiled_ixvm_vectorized_single_run_soundness {source : Generic.Source Fp} {entry : String}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {P : List (Generic.SourceSemantics.Call Fp) → Digest16 → Prop} (hP : CircuitSoundOf source entry argsOf P)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor idx d (out r.1.2).1 ∧
                ¬ CompiledIxVMConsumer1 source entry argsOf P d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hfam : familySystem key = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq, hsysT]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw)
      (by simpa [templateKey_eq] using hckT)
  have hfixed : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ := facts_of_accepted hks hroot hdecK hfixed hacc hpol
  exact hnot (compiledVectorizedConsumer1_of_fieldPlainBase L hP hS hm hr hh ht hl (hcl idx d hc))

/-- **124-bit universal work-bit single-run soundness** for any certified vectorized (`lanes ≤ 16`)
compiled IxVM program, composed with CertiFRI's `tightBound_bits_124` work-bit bound `hbits`. -/
theorem compiled_ixvm_vectorized_single_run_soundness_bits_124
    {source : Generic.Source Fp} {entry : String}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {P : List (Generic.SourceSemantics.Call Fp) → Digest16 → Prop} (hP : CircuitSoundOf source entry argsOf P)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest)
    (hbits : ∀ Q W : ℕ,
      let prof := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
      let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
      min 1 (tightBound prof.bounds.shards NT N SQ Q W) ≤
        (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor idx d (out r.1.2).1 ∧
                ¬ CompiledIxVMConsumer1 source entry argsOf P d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_vectorized_single_run_soundness L hP hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW out =>
    (hbound A adv Q W hQ hW out).trans (hbits Q W)⟩

/-- **Probabilistic two-run call-depth-bounded soundness** for any certified vectorized
(`lanes ≤ 16`) compiled IxVM program: connects `twoBatchExperiment` directly to
`CompiledIxVMVectorizedConsumer2Bounded L Qsem dA dB`. -/
theorem compiled_ixvm_vectorized_two_run_soundness_bounded
    {source : Generic.Source Fp} {entry : String}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMVectorizedExecBounded L (2 ^ 39) dB →
      CompiledIxVMVectorizedExecBounded L (2 ^ 39) dA → Qsem dA dB)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16, ClaimsFor idx dB (outB out.1.2.1).1 ∧
                ClaimsFor idx dA (outA out.1.2.1).1 ∧
                ¬ CompiledIxVMVectorizedConsumer2Bounded L Qsem dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfix hks hT hroot
      hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hfam : familySystem key = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq, hsysT]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec hw)
      (by simpa [templateKey_eq] using hckT)
  have hfixed : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  refine (prob_mono (fun out l hE => ?_) _ _).trans
    (prob_twoBatch_le hcomp.queryBound hdecK (aiurProfile key).verifyBytesPinnedOf
      (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
        (aiurProfile key).bounds)
      (fun Q W => min 1 (tightBound (aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards)
        ((aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (aiurProfile key).bounds.toBounds 32) Q W))
      (fun A' adv' Q' W' hQ' hW' output =>
        le_min (prob_le_one _ _ _) (hbound A' adv' Q' W' hQ' hW' output))
      adv hQ hW outB outA)
  obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  obtain ⟨hSB, hSA⟩ := hcon
  have sB := hSB ⟨GB, hGB, haccB⟩
  have sA := hSA ⟨GA, hGA, haccA⟩
  obtain ⟨mB, rB, hhB, htB, lB, cB⟩ := facts_of_accepted hks hroot hdecK hfixed haccB hpolB
  obtain ⟨mA, rA, hhA, htA, lA, cA⟩ := facts_of_accepted hks hroot hdecK hfixed haccA hpolA
  have hmax : Ix.Cert.MultiStark.MAX_BATCH_ROWS = 2 ^ 39 := by decide
  have eB : CompiledIxVMVectorizedExecBounded L (2 ^ 39) dB := by
    rw [← hmax]
    exact compiledVectorizedExecBounded_of_fieldPlainBase_withCap L sB mB
      ((batchRowsOkWithCap_max key _).trans rB) hhB htB lB (cB idx dB hcB)
  have eA : CompiledIxVMVectorizedExecBounded L (2 ^ 39) dA := by
    rw [← hmax]
    exact compiledVectorizedExecBounded_of_fieldPlainBase_withCap L sA mA
      ((batchRowsOkWithCap_max key _).trans rA) hhA htA lA (cA idx dA hcA)
  exact hnot ⟨eB, eA, hQsem dA dB eB eA⟩

/-- **123-bit universal work-bit two-run soundness** for any certified vectorized (`lanes ≤ 16`)
compiled IxVM program, composed with CertiFRI's `tightBound_bits_124` work-bit bound `hbits`. -/
theorem compiled_ixvm_vectorized_two_run_soundness_bits_123
    {source : Generic.Source Fp} {entry : String}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {idx : ℕ} {argsOf : Digest16 → List (SourceValue Fp)}
    (L : VectorizedProgramLink source entry key sys T idx argsOf (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMVectorizedExecBounded L (2 ^ 39) dB →
      CompiledIxVMVectorizedExecBounded L (2 ^ 39) dA → Qsem dA dB)
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest)
    (hbits : ∀ Q W : ℕ,
      let prof := aiurProfile key
      let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
      let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
      min 1 (tightBound prof.bounds.shards NT N SQ Q W) ≤
        (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16, ClaimsFor idx dB (outB out.1.2.1).1 ∧
                ClaimsFor idx dA (outA out.1.2.1).1 ∧
                ¬ CompiledIxVMVectorizedConsumer2Bounded L Qsem dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            (((NT + (Q + (NT + N))) + (NT + N) + (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ) /
              2 ^ 123 := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    compiled_ixvm_vectorized_two_run_soundness_bounded L hQsem hdec hkey hbase hplain hfix hks hT
      hroot hbl hqn hqpow s₀
  exact ⟨verifyM, hcomp, fun A adv Q W hQ hW outB outA =>
    (hbound A adv Q W hQ hW outB outA).trans
      (twoRun_bits_123_arith (hbits Q W) (hbits _ _))⟩

end Ix.Cert.IxVMBridge
