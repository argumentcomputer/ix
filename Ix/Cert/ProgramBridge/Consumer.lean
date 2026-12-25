import Ix.Cert.ProgramBridge.Link

set_option autoImplicit false

/-! # From an accepted batch statement to an observed derivation of a program's entry

`consumerOf_fieldPlainBase` is `Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase` for an arbitrary
`ProgramLink`: if a batch preamble satisfies CertiFRI's `BatchStatementHoldsFieldPlainBase` for
the key's system `sys` and the fixed traces `T`, passes Ix's message policy, row bound, height
and two-adicity checks and lookup-row budget, and carries exactly the claim of the entry on the
public input `p`, then for every `P` with `CircuitSoundOf source entry argsOf P` some observed
derivation of `entry (argsOf p)` from the empty heap has calls satisfying `P`, and its calls are
carried by a valid ROM of at most `2 ^ 39` entries (the ROM of the batch's memory circuits).

`consumerOf_fieldPlainBase_obs` is its instance at the trivial `P` (`circuitSoundOf_true`):
an observed derivation exists, with no hypothesis on the program beyond the link.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Aiur.Generic.SourceSemantics (ObsFn CallsInROM)

/-- **An accepted batch statement gives accepted memo rows**: a valid ROM of at most `2 ^ 39`
entries and at most `2 ^ 39` rows that the grouped, activated memo checker of the link's plan
accepts for the root message of the entry on `p`. -/
theorem memoFacts_of_fieldPlainBase {source : Aiur.Generic.Source Fp} {entry : String}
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
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp (L.ctxEmpty p)
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hvalid, hwf⟩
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

/-- **An accepted batch statement gives the circuit statement of the entry on `p`** (see the
module docstring). -/
theorem consumerOf_fieldPlainBase {source : Aiur.Generic.Source Fp} {entry : String}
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
    ∀ P : List (Aiur.Generic.SourceSemantics.Call Fp) → Pub → Prop,
      CircuitSoundOf source entry argsOf P →
      ∃ (value : SourceValue Fp) (heap : Heap Fp)
        (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
        ObsFn source.world entry (argsOf p) [] value heap calls ∧
        (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
          CallsInROM (L.cert.compiled.traceROM rom) calls) ∧
        P calls p := by
  intro P hP
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    memoFacts_of_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨value, heap, calls, hobs, hcarried, hpc⟩ :=
    hP L.cert.compiled L.cert.prepared L.cert.depthCertified L.cert.bitsLe24 L.cert.plan
      L.cert.wellFormedActivation hvalid hromLen p (L.signed p) (L.rooted p) (L.outside p)
      hrowsLen hmemo (L.arguments p) L.decoded
  exact ⟨value, heap, calls, hobs, ⟨rom, hvalid, hromLen, hcarried⟩, hpc⟩

/-- **An accepted batch statement gives an observed derivation of the entry on `p`**, whose
calls a valid ROM of at most `2 ^ 39` entries carries: `consumerOf_fieldPlainBase` at the
trivial statement, whose circuit soundness holds for every program (`circuitSoundOf_true`). -/
theorem consumerOf_fieldPlainBase_obs {source : Aiur.Generic.Source Fp} {entry : String}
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
    ∃ (value : SourceValue Fp) (heap : Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      ObsFn source.world entry (argsOf p) [] value heap calls ∧
      ∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (L.cert.compiled.traceROM rom) calls := by
  obtain ⟨value, heap, calls, hobs, hrom, -⟩ := consumerOf_fieldPlainBase L h hmsg hrows hheights
    htwo hlk hclaims _ (circuitSoundOf_true source entry argsOf)
  exact ⟨value, heap, calls, hobs, hrom⟩

/-- `IxVM.Refinement.CircuitSound` is the generic circuit statement of `IxVM_A.source` at
`verify_claim` on a digest argument. -/
theorem circuitSound_iff (P : List (Aiur.Generic.SourceSemantics.Call Fp) → Digest8 → Prop) :
    IxVM.Refinement.CircuitSound P ↔
      CircuitSoundOf IxVM_A.source IxVM_A.entry (fun d => [IxVM.Refinement.digestValue d]) P :=
  Iff.rfl

/-! ## Vectorized Consumer Bridge (`VectorizedProgramLink`) -/

/-- **Vectorized sharded batch statement → accepted memo rows under an explicit `rowCap ≤ 2^39`**:
extracts a valid ROM (`≤ rowCap` entries) and weighted rows (`≤ rowCap`, bounded via
`shardedWeightedRows_shardTraces_le_of_batchRowsOkWithCap`) passing `L.vcert.base.plan.checkMemo`
for the root message of `entry` on `p`. -/
theorem memoFacts_of_vectorized_fieldPlainBase_withCap {rowCap : Nat}
    {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : VectorizedProgramLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hmsg : messagesOk key pre.headers.size pre.messages = true)
    (hrows : batchRowsOkWithCap rowCap key pre = true)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp)),
      rom.Valid ∧ rom.entries.length ≤ rowCap ∧ rows.length ≤ rowCap ∧
      L.vcert.base.plan.checkMemo (Erasure.rawROM rom) (L.rootOf p) rows = .ok () := by
  set lowered := loweredOfVectorizedCert L.vcert L.callableId L.fixedMaps L.romWidths with hlowered
  obtain ⟨t, hsat⟩ := loweredVectorizedSystemSatisfiedSharded_of_fieldPlainBase L.callableId
    L.vcert.vplan L.fixedMaps L.romWidths 2 true 3 .vectorized (L.rootOf p) L.sem L.fixedSem
    hheights htwo hclaims (L.rootEncode p).symm L.enables (msgLedger_boundaryOk hmsg) h
  obtain ⟨ivlsOf, hEq, hdisj⟩ := msgLedger_eq_memsegPreambleLedger hmsg L.romNodup L.keyRom
  rw [hEq] at hsat
  set traces := shardTraces sys pre t lowered.length with htraces
  have hp16 : 16 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have h63lt : 2 ^ 63 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have hn : lowered.length =
      (Optimized.Vectorize.lowerVectorizedPlanFunctionsOrdered L.callableId L.vcert.vplan).length +
      (lowerFixedTables (F := Fp) L.fixedMaps 2).length + L.romWidths.length := by
    rw [hlowered]
    unfold loweredOfVectorizedCert Optimized.Vectorize.lowerVectorizedFullSystem
    simp [lowerRomCircuitsWithLayout_eq, Nat.add_assoc]
  have hromCnt := romEntries_vecRomShardsOf_forall₂_withCap sys pre t L.callableId L.vcert.vplan
    L.fixedMaps 2 key lowered.length L.romWidths .vectorized Aiur.Library.U32.Goldilocks.modulus
    (by norm_num [Aiur.Library.U32.Goldilocks.modulus]) hn L.romLanes hrows
  have hvalid := extractWidthROMSharded_valid_segmented_zmod_vectorized hp16 L.callableId L.idOk
    L.vcert.vplan L.fixedMaps L.romWidths L.romNodup
    (fun w hw => lt_trans (L.romWidthsLt w hw) h63lt) 2 3 .vectorized (L.rootOf p) ivlsOf
    (fun w _ => hdisj w) traces hsat hromCnt
  have hctx : (Depth.system L.vcert.base.cfg L.vcert.base.prepared.system).checkContext
      (Erasure.rawROM (extractWidthROMSharded L.romWidths .vectorized
        (vecRomShardsOf L.callableId L.vcert.vplan L.fixedMaps 2 traces))) (L.rootOf p) = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp (L.ctxEmpty p)
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hvalid, hwf⟩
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
  obtain ⟨wrows, hwlen, hmemo⟩ := lowerVectorizedFullSystem_satisfied_implies_checkMemo_sharded
    L.callableId L.idOk L.vcert.vplan L.vcert.valid L.vcert.base.wellFormedActivation L.names
    L.fixedMaps L.romWidths 2 true 3 .vectorized (L.rootOf p) _ traces hsat
    goldilocks_smallCast_63 goldilocks_sixteen_lt_63 hbud L.romWidthsLt L.memWidth (L.shaped p) hctx
  have hrowsLen : wrows.length ≤ rowCap :=
    hwlen.trans (shardedWeightedRows_shardTraces_le_of_batchRowsOkWithCap sys pre t L.callableId
      L.vcert.vplan key lowered.length (fun i hi _ => L.fnLanes i hi) hrows)
  have hromLen := romEntries_vecRomShardsOf_le_withCap sys pre t L.callableId L.vcert.vplan
    L.fixedMaps 2 key lowered.length L.romWidths .vectorized L.romLanes hrows
  exact ⟨_, wrows, hvalid, hromLen, hrowsLen, hmemo⟩

/-- **Vectorized sharded batch statement → accepted memo rows at `MAX_BATCH_ROWS = 2 ^ 39`**. -/
theorem memoFacts_of_vectorized_fieldPlainBase {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : VectorizedProgramLink source entry key sys T idx argsOf wordsOf)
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
    ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp)),
      rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
      L.vcert.base.plan.checkMemo (Erasure.rawROM rom) (L.rootOf p) rows = .ok () := by
  have hmax : Ix.Cert.MultiStark.MAX_BATCH_ROWS = 2 ^ 39 := by decide
  rw [← hmax]
  exact memoFacts_of_vectorized_fieldPlainBase_withCap L h hmsg
    ((batchRowsOkWithCap_max key pre).trans hrows) hheights htwo hlk hclaims

/-- **Vectorized consumer theorem**: connects `VectorizedProgramLink` directly into any
`CircuitSoundOf source entry argsOf P`. -/
theorem consumerOf_vectorized_fieldPlainBase {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : VectorizedProgramLink source entry key sys T idx argsOf wordsOf)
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
    ∀ P : List (Aiur.Generic.SourceSemantics.Call Fp) → Pub → Prop,
      CircuitSoundOf source entry argsOf P →
      ∃ (value : SourceValue Fp) (heap : Heap Fp)
        (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
        ObsFn source.world entry (argsOf p) [] value heap calls ∧
        (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
          CallsInROM (L.vcert.base.compiled.traceROM rom) calls) ∧
        P calls p := by
  intro P hP
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    memoFacts_of_vectorized_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨value, heap, calls, hobs, hcarried, hpc⟩ :=
    hP L.vcert.base.compiled L.vcert.base.prepared L.vcert.base.depthCertified L.vcert.base.bitsLe24
      L.vcert.base.plan L.vcert.base.wellFormedActivation hvalid hromLen p (L.signed p) (L.rooted p)
      (L.outside p) hrowsLen hmemo (L.arguments p) L.decoded
  exact ⟨value, heap, calls, hobs, ⟨rom, hvalid, hromLen, hcarried⟩, hpc⟩

/-- **Observed derivation from a vectorized batch statement** (trivial `P`, no program hypothesis). -/
theorem consumerOf_vectorized_fieldPlainBase_obs {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : VectorizedProgramLink source entry key sys T idx argsOf wordsOf)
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
    ∃ (value : SourceValue Fp) (heap : Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      ObsFn source.world entry (argsOf p) [] value heap calls ∧
      ∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (L.vcert.base.compiled.traceROM rom) calls := by
  obtain ⟨value, heap, calls, hobs, hrom, -⟩ := consumerOf_vectorized_fieldPlainBase L h hmsg hrows
    hheights htwo hlk hclaims _ (circuitSoundOf_true source entry argsOf)
  exact ⟨value, heap, calls, hobs, hrom⟩

end Ix.Cert.ProgramBridge
