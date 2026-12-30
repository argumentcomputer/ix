import Ix.Cert.ProgramBridge.OuterLink
import Ix.Cert.ProgramBridge.Consumer
import Ix.Cert.ProgramBridge.Claimed

set_option autoImplicit false

/-! # From an accepted one-shard outer statement to an observed derivation of the entry

`outerConsumerOf_fieldPlainBase` is `consumerOf_fieldPlainBase` for an `OuterLink`: a batch
preamble of ONE shard and no messages (the preamble of a single outer proof) satisfying CertiFRI's
base-field statement for the outer system `sys` and fixed traces `T`, whose trace heights are
those of the fixed traces (`hheights`), at most `2 ^ sys.maxLogDegree` (`hdeg`), whose header has one activity flag per circuit
(`hact`), and which carries exactly the claim of the entry on `p`, gives, for every `P` the
circuit is sound for, an observed derivation of `entry (argsOf p)` whose calls satisfy `P` and are
carried by a valid ROM of at most `2 ^ 39` entries.

Every fact the batch consumer takes from Ix's message and row policies follows here from the
shape of one shard and the link's bounds: no messages, so no boundary ledger; at most one trace
per circuit, so the unsegmented ROM circuits address each entry once
(`extractWidthROMSharded_valid_unsegmented`); and the rows, ROM entries and lookup budget are
bounded by the circuit count, lanes and lookups times `2 ^ sys.maxLogDegree`.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System BatchPreamble ShardHeader activeIndices)
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (Ledger trimZeros)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)
open Aiur.Generic.SourceSemantics (ObsFn CallsInROM FieldArgsBoundedOn)

/-! ## Lists -/

theorem forall₂_of_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      (∀ a ∈ l, ∀ b ∈ l', R a b → S a b) → List.Forall₂ S l l'
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons hab hrest, h =>
    .cons (h _ List.mem_cons_self _ List.mem_cons_self hab)
      (forall₂_of_mem hrest fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb))

theorem sum_zipWith_le_map {α β : Type} (H : α → β → ℕ) (f : α → ℕ) :
    ∀ (l : List α) (l' : List β), (∀ a ∈ l, ∀ b ∈ l', H a b ≤ f a) →
      (List.zipWith H l l').sum ≤ (l.map f).sum
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: as, b :: bs, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
    exact Nat.add_le_add (h a List.mem_cons_self b List.mem_cons_self)
      (sum_zipWith_le_map H f as bs fun a' ha b' hb =>
        h a' (List.mem_cons_of_mem _ ha) b' (List.mem_cons_of_mem _ hb))

theorem le_sum_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum :=
  List.le_sum_of_mem h

/-! ## One shard -/

section OneShard

variable {sys : System Goldilocks Digest} {pre : BatchPreamble Goldilocks Digest}
  {hdr : ShardHeader Goldilocks Digest} {M : ℕ}

theorem shardPairs_eq_of_one (hpre : pre.headers = #[hdr]) :
    shardPairs pre = (activeIndices hdr.active).zipIdx.map fun p => (0, hdr, p) := by
  simp [shardPairs, hpre]

theorem shardTraces_height_le
    (t : ℕ × ShardHeader Goldilocks Digest × (ℕ × ℕ) → ℕ → ℕ → Goldilocks) (n : ℕ)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ M) :
    ∀ trs ∈ shardTraces sys pre t n, ∀ tr ∈ trs, tr.height ≤ 2 ^ M := by
  intro trs htrs tr htr
  simp only [shardTraces, List.mem_map, List.mem_range] at htrs
  obtain ⟨ci, -, rfl⟩ := htrs
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htr
  exact Nat.pow_le_pow_right (by norm_num) (hdeg q (List.mem_filter.mp hq).1)

/-- The sum over the pairs of one shard of `2 ^ k` times a weight of the circuit is at most
`2 ^ M` times the weights of all circuits. -/
theorem sum_shardPairs_le_one (hpre : pre.headers = #[hdr])
    (hact : hdr.active.size = sys.circuits.size)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ M) (W : ℕ → ℕ) :
    ((shardPairs pre).map fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 * W q.2.2.1).sum ≤
      2 ^ M * ((List.range sys.circuits.size).map W).sum := by
  have h1 : ((shardPairs pre).map fun q => 2 ^ q.2.1.logDegrees.getD q.2.2.2 0 * W q.2.2.1).sum ≤
      ((shardPairs pre).map fun q => 2 ^ M * W q.2.2.1).sum :=
    sum_map_mono fun q hq => Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (hdeg q hq))
  refine h1.trans ?_
  have hz : ∀ (l : List ℕ) (n : ℕ), ((l.zipIdx n).map fun p => W p.1) = l.map W := by
    intro l
    induction l with
    | nil => intro n; rfl
    | cons x xs ih => intro n; simp [List.zipIdx_cons, ih]
  have hsub : List.Sublist (activeIndices hdr.active) (List.range sys.circuits.size) := by
    rw [← hact]
    exact List.filter_sublist
  calc ((shardPairs pre).map fun q => 2 ^ M * W q.2.2.1).sum
      = 2 ^ M * ((shardPairs pre).map fun q => W q.2.2.1).sum := by rw [List.sum_map_mul_left]
    _ = 2 ^ M * ((activeIndices hdr.active).map W).sum := by
        rw [shardPairs_eq_of_one hpre, List.map_map]
        congr 2
        exact hz _ 0
    _ ≤ 2 ^ M * ((List.range sys.circuits.size).map W).sum :=
        Nat.mul_le_mul_left _ ((hsub.map W).sum_le_sum (fun _ _ => Nat.zero_le _))

/-- The pairs of one shard number at most the circuits. -/
theorem shardPairs_length_le_one (hpre : pre.headers = #[hdr])
    (hact : hdr.active.size = sys.circuits.size) :
    (shardPairs pre).length ≤ sys.circuits.size := by
  rw [shardPairs_eq_of_one hpre, List.length_map, List.length_zipIdx, ← hact]
  unfold activeIndices
  exact (List.length_filter_le _ _).trans (by simp)

end OneShard

/-! ## The consumer -/

/-- **An accepted one-shard outer statement gives accepted memo rows**: a valid ROM of at most
`2 ^ 39` entries and at most `2 ^ 39` rows that the grouped, activated memo checker of the link's
plan accepts for the root message of the entry on `p`. -/
theorem outerMemoFacts_of_fieldPlainBase {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : OuterLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {hdr : Cryptix.CertiFRI.Stark.ShardHeader Goldilocks Digest} {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
    (hclaims : batchClaimsFp pre = [claimFpOf idx (wordsOf p)]) :
    ∃ (rom : WidthROM Fp) (rows : List (WeightedRow Fp)),
      rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧ rows.length ≤ 2 ^ 39 ∧
      L.cert.plan.checkMemo (Erasure.rawROM rom) (L.root.rootOf p) rows = .ok () := by
  set M := sys.maxLogDegree with hM
  set lb := L.logBlowup
  set lowered := lowerFullSystem L.callableId L.cert.plan L.fixedMaps L.romWidths lb false 3
    .vectorized with hlowered
  have htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks) :=
    fun q hq => (hdeg q hq).trans L.twoMax
  have hmsg0 : msgLedger pre = 0 := by
    simp [msgLedger, msgItemsFp, hmsgs, itemsLedger_nil]
  have hboundary : ∀ t, msgLedger pre t ≠ 0 → t.head? = some (memsegTag : Fp) := by
    intro t ht
    rw [hmsg0] at ht
    simp at ht
  obtain ⟨t, hsat⟩ := loweredSystemSatisfiedSharded_of_fieldPlainBase L.callableId L.cert.plan
    L.fixedMaps L.romWidths lb false 3 .vectorized (L.root.rootOf p) L.sem L.fixedSem hheights htwo
    hclaims (L.root.rootEncode p).symm L.enables hboundary h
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

/-- **An accepted one-shard outer statement gives the circuit statement of the entry on `p`**
(see the module docstring). -/
theorem outerConsumerOf_fieldPlainBase {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : OuterLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {hdr : Cryptix.CertiFRI.Stark.ShardHeader Goldilocks Digest} {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hpre : pre.headers = #[hdr]) (hmsgs : pre.messages = #[])
    (hact : hdr.active.size = sys.circuits.size)
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (hdeg : ∀ q ∈ shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ sys.maxLogDegree)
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
    outerMemoFacts_of_fieldPlainBase L h hpre hmsgs hact hheights hdeg hclaims
  obtain ⟨value, heap, calls, hobs, hcarried, hpc⟩ :=
    hP L.cert.compiled L.cert.prepared L.cert.depthCertified L.cert.bitsLe24 L.cert.plan
      L.cert.wellFormedActivation hvalid hromLen p (L.root.signed p) (L.root.rooted p)
      (L.root.outside p) hrowsLen hmemo (L.root.arguments p) L.root.decoded
  exact ⟨value, heap, calls, hobs, ⟨rom, hvalid, hromLen, hcarried⟩, hpc⟩

/-- **`outerConsumerOf_fieldPlainBase` with the field-argument bound** on the functions the
compilation retains, for every `P` whose claimed circuit statement holds
(`CircuitSoundClaimedOf`; at `P = True` it holds for every program,
`circuitSoundClaimedOf_true`). -/
theorem outerConsumerOf_fieldPlainBase_claimed {source : Aiur.Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {idx : ℕ}
    {Pub : Type} {argsOf : Pub → List (SourceValue Fp)} {wordsOf : Pub → List Fp}
    (L : OuterLink source entry key sys T idx argsOf wordsOf)
    {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    {hdr : Cryptix.CertiFRI.Stark.ShardHeader Goldilocks Digest} {p : Pub}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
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
        FieldArgsBoundedOn L.cert.compiled.Retained calls (2 ^ 39) ∧
        P calls p := by
  intro P hP
  obtain ⟨rom, rows, hvalid, hromLen, hrowsLen, hmemo⟩ :=
    outerMemoFacts_of_fieldPlainBase L h hpre hmsgs hact hheights hdeg hclaims
  obtain ⟨value, heap, calls, hobs, hcarried, hbound, hpc⟩ :=
    hP L.cert.compiled L.cert.prepared L.cert.depthCertified L.cert.bitsLe24 L.cert.plan
      L.cert.wellFormedActivation hvalid hromLen p (L.root.signed p) (L.root.rooted p)
      (L.root.outside p) hrowsLen hmemo (L.root.arguments p) L.root.decoded
  exact ⟨value, heap, calls, hobs, ⟨rom, hvalid, hromLen, hcarried⟩, hbound, hpc⟩

end Ix.Cert.ProgramBridge
