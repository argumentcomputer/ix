import Ix.Cert.ProgramBridge.SegOuterLink
import Ix.Cert.ProgramBridge.Consumer
import Ix.Cert.ProgramBridge.Claimed

set_option autoImplicit false

/-! # From an accepted segmented batch statement to an observed derivation of the entry

`segOuterConsumerOf_fieldPlainBase_claimed` is `consumerOf_fieldPlainBase` for a `SegOuterLink`,
with the field-argument bound of `outerConsumerOf_fieldPlainBase_claimed`: a batch preamble of ANY
number of shards satisfying CertiFRI's base-field statement for the key's system `sys` and fixed
traces `T`, which passes Ix's message policy (`messagesOk`) and row bound (`batchRowsOk`), whose
trace heights are those of the fixed traces and within the two-adicity, whose lookup rows stay
below `2 ^ 63`, and which carries exactly the claim of the entry on `p`, gives, for every `P` the
circuit is sound for, an observed derivation of `entry (argsOf p)` whose calls satisfy `P`, are
carried by a valid ROM of at most `2 ^ 39` entries, and have at most `2 ^ 39` distinct field values
at every argument position of every retained function.

## What the boundary messages assert, and why accepting them is sound

The messages of a batch are `MEMSEG` closure pairs: for a ROM width `w`, a pull
`(-1, [16, w, a])` and a push `(+1, [16, w, b])` with `a < b`, the intervals of one width ordered
and disjoint (`checkClosurePairs`, inside `messagesOk`). Under the message policy the ledger of
the messages is the `MEMSEG` preamble ledger of those intervals
(`msgLedger_eq_memsegPreambleLedger`), and lookup balance of the whole batch (the base-field
statement) is an equation between it and the lookups the circuits of all shards send, the `MEMSEG`
lookups of the segmented ROM circuits among them. The messages are therefore not trusted: they are
data the balance equation is checked against, and they assert only at which addresses the ROM of
each width is cut into segments. From the balance equation and the disjointness of the intervals,
`extractWidthROMSharded_valid_segmented_zmod` derives that the ROM traces of each width, over all
shards, assemble into ONE valid ROM, the object the memo checker of the plan is run against. The
honest one-shard prover sends two messages per ROM width, `a = 0` and `b` the number of entries;
nothing in this file uses that shape.

This is the proof of `memoFacts_of_fieldPlainBase` with the link's blowup in place of `2 ^ 2`.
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
open Aiur.Generic.SourceSemantics (ObsFn CallsInROM FieldArgsBoundedOn)

/-- **An accepted segmented batch statement gives accepted memo rows**: a valid ROM of at most
`2 ^ 39` entries and at most `2 ^ 39` rows that the grouped, activated memo checker of the link's
plan accepts for the root message of the entry on `p`. -/
theorem segOuterMemoFacts_of_fieldPlainBase {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : SegOuterLink source entry key sys T idx argsOf wordsOf)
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
      L.cert.plan.checkMemo (Erasure.rawROM rom) (L.root.rootOf p) rows = .ok () := by
  set lowered := lowerFullSystem L.callableId L.cert.plan L.fixedMaps L.romWidths L.logBlowup true
    3 .vectorized with hlowered
  obtain ⟨t, hsat⟩ := loweredSystemSatisfiedSharded_of_fieldPlainBase L.callableId L.cert.plan
    L.fixedMaps L.romWidths L.logBlowup true 3 .vectorized (L.root.rootOf p) L.sem L.fixedSem
    hheights htwo hclaims (L.root.rootEncode p).symm L.enables (msgLedger_boundaryOk hmsg) h
  obtain ⟨ivlsOf, hEq, hdisj⟩ := msgLedger_eq_memsegPreambleLedger hmsg L.romNodup L.keyRom
  rw [hEq] at hsat
  set traces := shardTraces sys pre t lowered.length with htraces
  have hp16 : 16 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have h63lt : 2 ^ 63 < Aiur.Library.U32.Goldilocks.modulus := by
    norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have hn : lowered.length = (lowerPlanFunctionsOrdered L.callableId L.cert.plan).length +
      (lowerFixedTables (F := Fp) L.fixedMaps L.logBlowup).length + L.romWidths.length := by
    simp [hlowered, lowerFullSystem_eq_map, lowerRomCircuitsWithLayout_eq]
    omega
  have hromCnt := romEntries_romShardsOf_forall₂ sys pre t L.callableId L.cert.plan L.fixedMaps
    L.logBlowup key lowered.length L.romWidths .vectorized Aiur.Library.U32.Goldilocks.modulus
    (by norm_num [Aiur.Library.U32.Goldilocks.modulus]) hn L.romLanes hrows
  have hvalid := extractWidthROMSharded_valid_segmented_zmod hp16 L.callableId L.idOk L.cert.plan
    L.fixedMaps L.romWidths L.romNodup (fun w hw => lt_trans (L.romWidthsLt w hw) h63lt)
    L.logBlowup 3 .vectorized (L.root.rootOf p) ivlsOf (fun w _ => hdisj w) traces hsat hromCnt
  have hctx : (Depth.system L.cert.cfg L.cert.prepared.system).checkContext
      (Erasure.rawROM (extractWidthROMSharded L.romWidths .vectorized
        (romShardsOf L.callableId L.cert.plan L.fixedMaps L.logBlowup traces)))
        (L.root.rootOf p) = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp (L.root.ctxEmpty p)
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
    L.logBlowup true 3 .vectorized (L.root.rootOf p) _ traces hsat goldilocks_smallCast_63
    goldilocks_sixteen_lt_63 hbud L.romWidthsLt L.memWidth (L.root.shaped p) hctx
  have hrowsLen : wrows.length ≤ 2 ^ 39 :=
    hwlen.trans ((shardedRows_fnShardsOf_le _ _ _).trans
      (shardedRows_shardTraces_le_of_batchRowsOk key sys pre t _ hrows))
  have hromLen := romEntries_romShardsOf_le sys pre t L.callableId L.cert.plan L.fixedMaps
    L.logBlowup key lowered.length L.romWidths .vectorized L.romLanes hrows
  exact ⟨_, wrows, hvalid, hromLen, hrowsLen, hmemo⟩

/-- **An accepted segmented batch statement gives the circuit statement of the entry on `p`, with
the field-argument bound** on the functions the compilation retains, for every `P` whose claimed
circuit statement holds (`CircuitSoundClaimedOf`; at `P = True` it holds for every program,
`circuitSoundClaimedOf_true`). See the module docstring. -/
theorem segOuterConsumerOf_fieldPlainBase_claimed {source : Aiur.Generic.Source Fp}
    {entry : String} {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {idx : ℕ} {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : SegOuterLink source entry key sys T idx argsOf wordsOf)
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
      CircuitSoundClaimedOf source entry argsOf P →
      ∃ (value : SourceValue Fp) (heap : Heap Fp)
        (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
        ObsFn source.world entry (argsOf p) [] value heap calls ∧
        (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
          CallsInROM (L.cert.compiled.traceROM rom) calls) ∧
        FieldArgsBoundedOn L.cert.compiled.Retained calls (2 ^ 39) ∧
        P calls p := by
  intro P hP
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    segOuterMemoFacts_of_fieldPlainBase L h hmsg hrows hheights htwo hlk hclaims
  obtain ⟨value, heap, calls, hobs, hcarried, hbound, hpc⟩ :=
    hP L.cert.compiled L.cert.prepared L.cert.depthCertified L.cert.bitsLe24 L.cert.plan
      L.cert.wellFormedActivation hvalid hromLen p (L.root.signed p) (L.root.rooted p)
      (L.root.outside p) hrowsLen hmemo (L.root.arguments p) L.root.decoded
  exact ⟨value, heap, calls, hobs, ⟨rom, hvalid, hromLen, hcarried⟩, hbound, hpc⟩

/-! ## Axiom fence -/

/-- info: 'Ix.Cert.ProgramBridge.segOuterConsumerOf_fieldPlainBase_claimed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms segOuterConsumerOf_fieldPlainBase_claimed

end Ix.Cert.ProgramBridge
