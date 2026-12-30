import Ix.Cert.ProgramBridge.OuterSourceSound
import Ix.Cert.ProgramBridge.OuterZkLink
import Ix.Cert.IxVMBridge.AdaptZk

set_option autoImplicit false

/-! # The hiding outer statement and the source execution of the entry

CertiFRI's hiding outer theorem (`OuterCompact.outerVerify_zk_sound`) ends at
`OneShardStatementHoldsFieldPlainFixedBaseZk` of the hiding outer system. The step from it to the
sharded Aiur statement is the hiding adapter of the base-field chain,
`loweredSystemSatisfiedSharded_of_fieldPlainFixedBaseZk` (`Ix/Cert/IxVMBridge/AdaptZk.lean`).

* `outerMemoFacts_of_satisfied`: the memo part of `outerMemoFacts_of_fieldPlainBase`, from any
  satisfied sharded lowering of one shard (whatever its boundary ledger) to accepted memo rows.
* `outerZkConsumerOf_fieldPlainFixedBaseZk`: through the hiding adapter and an `OuterLink` of the hiding
  system (`outerZkLink_formalKey_of_checks`), the hiding statement of one shard and no messages
  gives an observed derivation of the entry, with the field-argument bound.
* `outerSourceHolds_of_zkStatement`: the same, as `OuterSourceHolds` for an entry on two digests.

The facts of the decoded preamble the consumer takes (one header, no messages, one activity flag per
circuit, heights those of the fixed traces and within `2 ^ sys.maxLogDegree`) are, for the
transparent verifier, derived from acceptance (`outerAccept_facts`); for the hiding verifier they
are hypotheses here.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System BatchPreamble ShardHeader BatchBounds activeIndices)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Aiur.Generic.SourceSemantics (Call ObsFn CallsInROM FieldArgsBoundedOn)

/-- **A satisfied sharded outer lowering of one shard gives accepted memo rows**: the memo part
of `outerMemoFacts_of_fieldPlainBase`, for any boundary ledger. -/
theorem outerMemoFacts_of_satisfied {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedKeygen.FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : OuterLink source entry key sys T idx argsOf wordsOf)
    {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest} {p : Pub}
    {bl : Ledger Fp} {t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks}
    (hsat : LoweredSystemSatisfiedSharded L.callableId L.cert.plan L.fixedMaps L.romWidths
      L.logBlowup false 3 .vectorized (L.root.rootOf p) bl
      (shardTraces sys pre t (lowerFullSystem L.callableId L.cert.plan L.fixedMaps L.romWidths
        L.logBlowup false 3 .vectorized).length))
    (hpre : pre.headers = #[hdr]) (hact : hdr.active.size = sys.circuits.size)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) :
    ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp)),
      rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
      L.cert.plan.checkMemo (Erasure.rawROM rom) (L.root.rootOf p) rows = .ok () := by
  set M := sys.maxLogDegree with hM
  set lb := L.logBlowup
  set lowered := lowerFullSystem L.callableId L.cert.plan L.fixedMaps L.romWidths lb false 3
    .vectorized with hlowered
  set traces := shardTraces sys pre t lowered.length with htraces
  have hone : ∀ trs ∈ traces, trs.length ≤ 1 := shardTraces_length_le_one sys hpre t _
  have hheight : ∀ trs ∈ traces, ∀ tr ∈ trs, tr.height ≤ 2 ^ M :=
    shardTraces_height_le t _ hdeg
  obtain ⟨-, -, hRomAir, -, -⟩ := hsat.split
  set romTrs := romShardsOf L.callableId L.cert.plan L.fixedMaps lb traces with hromTrs
  have hromSub : ∀ trs ∈ romTrs, trs ∈ traces := fun trs htrs =>
    List.mem_of_mem_drop htrs
  have hRomAir' : List.Forall₂ (fun c trs => ∀ tr ∈ trs, CircuitAirSatisfied c tr)
      ((lowerRomCircuitsWithLayout (F := Fp) L.romWidths false .vectorized).map
        (compileRetune lb 3)) romTrs := hRomAir
  have hlanes : ∀ w ∈ L.romWidths, romLayoutLanes .vectorized w ≤ romLanesSum L.romWidths :=
    fun w hw => le_sum_of_mem (List.mem_map_of_mem hw)
  have hcapW : ∀ w ∈ L.romWidths, ∀ trs ∈ romTrs, ∀ tr ∈ trs,
      romLayoutLanes .vectorized w * tr.height ≤ 2 ^ 39 := by
    intro w hw trs htrs tr htr
    have := hheight trs (hromSub trs htrs) tr htr
    calc romLayoutLanes .vectorized w * tr.height
        ≤ romLanesSum L.romWidths * 2 ^ M := Nat.mul_le_mul (hlanes w hw) this
      _ ≤ 2 ^ 39 := L.romBound
  have hRomW : List.Forall₂ (fun w trs => ∀ tr ∈ trs, CircuitAirSatisfied
      (compileRetune lb 3 (lowerKLaneRomCircuit w (romLayoutLanes .vectorized w) false)) tr)
      L.romWidths romTrs := by
    simpa only [lowerRomCircuitsWithLayout_eq, List.map_map, Function.comp_def,
      List.forall₂_map_left_iff] using hRomAir'
  have hcap : List.Forall₂ (fun w trs => ∀ tr ∈ trs,
      romLayoutLanes .vectorized w * tr.height ≤ 2 ^ 63) L.romWidths romTrs :=
    forall₂_of_mem hRomW fun w hw trs htrs _ tr htr =>
      (hcapW w hw trs htrs tr htr).trans (by norm_num)
  have hvalid := extractWidthROMSharded_valid_unsegmented goldilocks_smallCast_63 L.romWidths
    L.romNodup .vectorized lb 3 romTrs hRomAir' (fun trs htrs => hone trs (hromSub trs htrs)) hcap
  have hctx : (Depth.system L.cert.cfg L.cert.prepared.system).checkContext
      (Erasure.rawROM (extractWidthROMSharded L.romWidths .vectorized romTrs))
        (L.root.rootOf p) = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := System.checkContext_iff.mp (L.root.ctxEmpty p)
    exact System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hvalid, hwf⟩
  /- The lookup budget. -/
  have hlen : ∀ ci (hci : ci < lowered.length),
      lowered[ci].lookups.length = (sys.circuits.getD ci default).graph.lookups.size := by
    intro ci hci
    have := (L.sem.lookups ci hci (RingHom.id Fp)
      ⟨#[], #[], #[], #[], #[], #[], #[], 0, 0, 0⟩).length_eq
    simpa using this.symm
  have hbud : shardedBudget lowered traces < 2 ^ 63 := by
    have h1 := shardedBudget_shardTraces_le sys pre t lowered hlen
    have h2 : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre ≤
        2 ^ M * sysLookups sys := by
      have := sum_shardPairs_le_one hpre hact hdeg
        (fun ci => (sys.circuits.getD ci default).graph.lookups.size)
      unfold Stark.Admissible.preambleRows Stark.Admissible.headerRows
      rw [← sum_shardPairs pre fun ci => (sys.circuits.getD ci default).graph.lookups.size]
      exact this
    have h3 := L.lookupBound
    rw [Nat.mul_comm, ← hM] at h3
    rw [htraces]
    omega
  obtain ⟨wrows, hwlen, hmemo⟩ := lowerFullSystem_satisfied_implies_checkMemo_sharded
    L.callableId L.idOk L.cert.plan L.cert.wellFormedActivation L.names L.fixedMaps L.romWidths
    lb false 3 .vectorized (L.root.rootOf p) _ traces hsat goldilocks_smallCast_63
    goldilocks_sixteen_lt_63 hbud L.romWidthsLt L.memWidth (L.root.shaped p) hctx
  /- The rows. -/
  have hrowsAll : shardedRows traces ≤ 2 ^ 39 := by
    have h1 := shardedRows_shardTraces_le sys pre t lowered.length
    have h2 := sum_shardPairs_le_one hpre hact hdeg (fun _ => 1)
    simp only [Nat.mul_one, List.map_const', List.sum_replicate, List.length_range,
      smul_eq_mul] at h2
    have h3 := L.rowsBound
    rw [Nat.mul_comm, ← hM] at h3
    rw [htraces]
    omega
  have hrowsLen : wrows.length ≤ 2 ^ 39 :=
    hwlen.trans ((shardedRows_fnShardsOf_le _ _ _).trans hrowsAll)
  /- The ROM entries. -/
  have hromLen : (extractWidthROMSharded L.romWidths .vectorized romTrs).entries.length ≤ 2 ^ 39 := by
    refine (extractWidthROMSharded_length_le L.romWidths .vectorized romTrs).trans ?_
    refine (sum_zipWith_le_map _ (fun w => romLayoutLanes .vectorized w * 2 ^ M) L.romWidths romTrs
      fun w _ trs htrs => ?_).trans ?_
    · have h1 := hone trs (hromSub trs htrs)
      have hh := hheight trs (hromSub trs htrs)
      match trs, h1, hh with
      | [], _, _ => simp
      | [tr], _, hh =>
        simpa using Nat.mul_le_mul_left _ (hh tr List.mem_cons_self)
      | _ :: _ :: _, h1, _ => simp at h1
    · rw [List.sum_map_mul_right]
      exact L.romBound
  exact ⟨_, wrows, hvalid, hromLen, hrowsLen, hmemo⟩

/-- **The hiding one-shard outer statement gives the circuit statement of the entry on `p`**,
through the hiding adapter, with the field-argument bound on the retained functions. -/
theorem outerZkConsumerOf_fieldPlainFixedBaseZk {source : Aiur.Generic.Source Fp}
    {entry : String} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : OuterLink source entry key sys T idx argsOf wordsOf)
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    {p : Pub}
    (h : OneShardStatementHoldsFieldPlainFixedBaseZk GoldilocksExt3.starkModel sys T
      Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∀ P : List (Aiur.Generic.SourceSemantics.Call Fp) → Pub → Prop,
      CircuitSoundClaimedOf source entry argsOf P →
      ∃ (value : SourceValue Fp) (heap : Heap Fp)
        (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
        ObsFn source.world entry (argsOf p) [] value heap calls ∧
        (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
          CallsInROM (L.cert.compiled.traceROM rom) calls) ∧
        FieldArgsBoundedOn L.cert.compiled.Retained calls (2 ^ 39) ∧ P calls p := by
  intro P hP
  have hmsg0 : msgLedger pre = 0 := by
    simp [msgLedger, msgItemsFp, hmsgs, itemsLedger_nil]
  have hboundary : ∀ t, msgLedger pre t ≠ 0 → t.head? = some (memsegTag : Fp) := by
    intro t ht
    rw [hmsg0] at ht
    simp at ht
  obtain ⟨t, hsat⟩ := loweredSystemSatisfiedSharded_of_fieldPlainFixedBaseZk L.callableId L.cert.plan L.fixedMaps L.romWidths L.logBlowup false 3
    .vectorized (L.root.rootOf p) L.sem L.fixedSem hheights
    (fun q hq => (hdeg q hq).trans L.twoMax) hclaims (L.root.rootEncode p).symm L.enables
    hboundary h
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    outerMemoFacts_of_satisfied L hsat hpre hact hdeg
  obtain ⟨value, heap, calls, hobs, hcarried, hbound, hpc⟩ :=
    hP L.cert.compiled L.cert.prepared L.cert.depthCertified L.cert.bitsLe24 L.cert.plan
      L.cert.wellFormedActivation hvalid hromLen p (L.root.signed p) (L.root.rooted p)
      (L.root.outside p) hrowsLen hmemo (L.root.arguments p) L.root.decoded
  exact ⟨value, heap, calls, hobs, ⟨rom, hvalid, hromLen, hcarried⟩, hbound, hpc⟩

/-- **The hiding one-shard statement of the outer system gives the source statement** of an
entry on two digests, through the hiding adapter. -/
theorem outerSourceHolds_of_zkStatement {source : Aiur.Generic.Source Fp}
    {entry : String} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks} {idx : ℕ}
    (L : OuterLink source entry key sys T idx (tupleArgs (widths := [8, 8]))
      (tupleWords (widths := [8, 8])))
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest} {hdr : ShardHeader Goldilocks Digest}
    (h : OneShardStatementHoldsFieldPlainFixedBaseZk GoldilocksExt3.starkModel sys T
      Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree) :
    OuterSourceHolds L pre := by
  intro a b hclaims
  rw [← claimFpOf_digestPair] at hclaims
  obtain ⟨value, heap, calls, hobs, hrom, hbound, -⟩ :=
    outerZkConsumerOf_fieldPlainFixedBaseZk L h hpre hmsgs hact hheights hdeg hclaims _
      (circuitSoundClaimedOf_true source entry (tupleArgs (widths := [8, 8])))
  rw [tupleArgs_digestPair] at hobs
  exact ⟨value, heap, calls, hobs, hrom, hbound⟩

end Ix.Cert.ProgramBridge
