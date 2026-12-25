import IxCCAiur.Compression.WireBridge.MessagePolicy

/-! # The weighted rows of a batch (`WireBridge.BatchRows`)

CertiFRI's batch check `Pinned.batchRowsOk` bounds the rows of a batch, each pair (shard, active
circuit) weighted by `Pinned.keyCircuitRowWeight` (`AdmissionSpec.circuitRowWeight`), by
`MAX_BATCH_ROWS`. The mirror checks the K-lane weighted sum with `batchRowsOk` over
`circuitRowWeights`, bounding every prefix.

Because `CompressWrapPure.circuitRowWeights` (mirroring `StarkVerifier.lean`, which accepts
constant multiplicities up to `2^24` via `fieldLeU24`) and `AdmissionSpec.circuitRowWeight`
(mirroring `batch.rs`, which caps unpeeled constants at `64`) differ on synthetic keys with
`Const 100` multiplicities (witnessed by `const100CounterexampleKey`), dominance is captured by
the computable key-only parity check `keyRowWeightsMirrorOk`:

* `keyRowWeightsMirrorOk`: pure computable check on `k : Key` alone verifying both
  `keyRomWidthsMirrorOk k` and `∀ kc ∈ k.circuits, keyCircuitRowWeight kc ≤ mirrorKeyCircuitRowWeight kc`;
  `rfl`-invariant under changing `preprocessedCommit` (including `keyWith k d`) and
  kernel-reducible by `decide` on empty-lookup circuits (`keyRowWeightsMirrorOk_empty_decide`).
* `circuitRowWeights_ge`: every mirror weight dominates CertiFRI's `keyCircuitRowWeight` under
  `keyRowWeightsMirrorOk`.
* `batchRowsOk_bridge`: the mirror's acceptance gives `Pinned.batchRowsOk` of the related
  preamble.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Per-circuit mirror row weight and key-only parity predicate -/

/-- One circuit's logical row weight as computed by `CompressWrapPure.circuitRowWeights`. -/
def mirrorCircuitRowWeight (c : StarkWire.SysCircuit) : Nat :=
  match c.lookups with
  | .nil => 1
  | .cons _ _ =>
    let affsRev := buildAffs c.nodes .nil 0
    let mw := circuitMemsegWidth c affsRev
    if mw.fst == 1 then
      let k := romLanesOf mw.snd
      if sysLookupListLen c.lookups == k + 2 && c.mainWidth == 1 + k * (mw.snd + 2) then k else 1
    else
      let lp := circuitLanePullsLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 emptyBoolFacts 0 0
      let raw := lp.fst + overflowWeightOf lp.snd
      let wFn := callPullWeight raw
      if c.prepHeight == 0 then
        let ur := circuitUnsegRomLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 0 0 emptyBoolFacts
        if ur.fst == 1 then
          let k := romLanesOf ur.snd
          if sysLookupListLen c.lookups == k && c.mainWidth == 1 + k * (ur.snd + 2) then
            if k < wFn then wFn else k
          else wFn
        else wFn
      else wFn

/-- Per-circuit mirror logical row weight evaluated directly on a CertiFRI `KeyCircuit`. -/
def mirrorKeyCircuitRowWeight (kc : KeyCircuit) : Nat :=
  mirrorCircuitRowWeight (keyCircuitToSysCircuit kc)

private theorem keyCircuitRowWeight_of_lookups_empty {kc : KeyCircuit}
    (hemp : kc.graph.lookups.isEmpty = true) :
    Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc = 1 := by
  have hsz : kc.graph.lookups.size = 0 := by
    simpa [Array.isEmpty] using hemp
  have hnil : kc.graph.lookups = #[] := Array.eq_empty_of_size_eq_zero hsz
  rw [Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight_eq_full]
  unfold Ix.Cert.MultiStark.Pinned.keyCircuitRowWeightFull
    Ix.Cert.MultiStark.AdmissionSpec.circuitRowWeight
    Ix.Cert.MultiStark.AdmissionSpec.circuitRomWidth?
    Ix.Cert.MultiStark.AdmissionSpec.circuitMemsegWidth?
    Ix.Cert.MultiStark.AdmissionSpec.circuitLanePullWeight
    Ix.Cert.MultiStark.Pinned.KeyCircuit.toAdmissionView
  simp [hnil]

private theorem mirrorKeyCircuitRowWeight_of_lookups_empty {kc : KeyCircuit}
    (hemp : kc.graph.lookups.isEmpty = true) :
    mirrorKeyCircuitRowWeight kc = 1 := by
  have hsz : kc.graph.lookups.size = 0 := by
    simpa [Array.isEmpty] using hemp
  have hnil : kc.graph.lookups = #[] := Array.eq_empty_of_size_eq_zero hsz
  unfold mirrorKeyCircuitRowWeight mirrorCircuitRowWeight keyCircuitToSysCircuit
  simp [hnil, listToSysLookupList]

/-- **Computable key-only admission parity between the mirror (`CompressWrapPure` / `StarkVerifier`)
and `AdmissionSpec` (`Pinned`)**:
1. `keyRomWidthsMirrorOk k`: every canonical segmented `<ROM:w>` width accepted by the mirror is
   also accepted by `Pinned.keyCircuitMemsegWidth?`;
2. every circuit's mirror logical row weight dominates `Pinned.keyCircuitRowWeight` (short-circuiting
   on empty-lookup circuits, where both weights are identically `1`, so `keyRowWeightsMirrorOk`
   reduces purely in the Lean kernel by `decide` on empty-lookup keys).

`rfl`-invariant under changing `preprocessedCommit` (including `keyWith k d`). -/
def keyRowWeightsMirrorOk (k : Key) : Bool :=
  keyRomWidthsMirrorOk k &&
    k.circuits.toList.all fun kc =>
      match kc.graph.lookups.toList with
      | [] => true
      | _ :: _ =>
        decide (Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc ≤ mirrorKeyCircuitRowWeight kc)

/-- Any key whose circuits all have empty lookups passes `keyRowWeightsMirrorOk` unconditionally. -/
theorem keyRowWeightsMirrorOk_of_lookups_empty {k : Key}
    (h : k.circuits.all (fun kc => kc.graph.lookups.isEmpty) = true) :
    keyRowWeightsMirrorOk k = true := by
  simp only [keyRowWeightsMirrorOk, keyRomWidthsMirrorOk, Bool.and_eq_true, List.all_eq_true]
  rw [Array.all_eq_true'] at h
  have hnil : ∀ kc ∈ k.circuits.toList, kc.graph.lookups.toList = [] := by
    intro kc hkc
    have hemp := h kc (Array.mem_toList_iff.mp hkc)
    have hsz : kc.graph.lookups.size = 0 := by simpa [Array.isEmpty] using hemp
    rw [Array.eq_empty_of_size_eq_zero hsz]
  exact ⟨fun kc hkc => by simp [hnil kc hkc], fun kc hkc => by simp [hnil kc hkc]⟩

/-- `keyRowWeightsMirrorOk` does not read `preprocessedCommit` (in particular, `keyWith k d`). -/
theorem keyRowWeightsMirrorOk_with_commit (k : Key) (pc : Option (Array Digest)) :
    keyRowWeightsMirrorOk { k with preprocessedCommit := pc } = keyRowWeightsMirrorOk k := rfl

/-- `keyRowWeightsMirrorOk` implies `keyRomWidthsMirrorOk`. -/
theorem keyRomWidthsMirrorOk_of_rowWeights {k : Key} (h : keyRowWeightsMirrorOk k = true) :
    keyRomWidthsMirrorOk k = true := by
  simp only [keyRowWeightsMirrorOk, Bool.and_eq_true] at h
  exact h.1

/-- Every circuit of a key passing `keyRowWeightsMirrorOk` has its `Pinned.keyCircuitRowWeight`
dominated by `mirrorKeyCircuitRowWeight`. -/
theorem keyCircuitRowWeight_le_mirror {k : Key} (h : keyRowWeightsMirrorOk k = true) :
    ∀ kc ∈ k.circuits.toList,
      Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc ≤ mirrorKeyCircuitRowWeight kc := by
  simp only [keyRowWeightsMirrorOk, Bool.and_eq_true, List.all_eq_true] at h
  intro kc hkc
  have hkc' := h.2 kc hkc
  cases hlks : kc.graph.lookups.toList with
  | nil =>
    have hemp : kc.graph.lookups.isEmpty = true := by
      simp [Array.isEmpty, ← Array.length_toList, hlks]
    rw [keyCircuitRowWeight_of_lookups_empty hemp, mirrorKeyCircuitRowWeight_of_lookups_empty hemp]
  | cons _ _ =>
    simp only [hlks, decide_eq_true_eq] at hkc'
    exact hkc'

/-- **Every mirror circuit weight dominates CertiFRI's `keyCircuitRowWeight`** under
`keyRowWeightsMirrorOk`. -/
theorem circuitRowWeights_ge : ∀ (cs : SysCircuitList) (kcs : List KeyCircuit),
    LRel CircuitRel (sysCircuitListToList cs) kcs →
    (∀ kc ∈ kcs, Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc ≤ mirrorKeyCircuitRowWeight kc) →
      LRel (fun w kc => Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc ≤ w)
        (natListToList (circuitRowWeights cs)) kcs
  | .nil, [], _, _ => trivial
  | .nil, _ :: _, hr, _ => absurd hr id
  | .cons _ _, [], hr, _ => absurd hr id
  | .cons c rest, kc :: kcs, ⟨hc, hr⟩, hdom => by
    have ih := circuitRowWeights_ge rest kcs hr
      (fun k hk => hdom k (List.mem_cons_of_mem _ hk))
    refine ⟨?_, ih⟩
    change Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc ≤ mirrorCircuitRowWeight c
    have heq : mirrorCircuitRowWeight c = mirrorKeyCircuitRowWeight kc := by
      rw [sysCircuit_eq_of_circuitRel hc]; rfl
    rw [heq]
    exact hdom kc List.mem_cons_self

/-! ## Weighted rows sum bridge -/

/-- The weighted rows of one header dominate CertiFRI's `TS` sum whenever every mirror weight
dominates `f`. -/
theorem shardRowsCheck_ge_TS (f : KeyCircuit → Nat) :
    ∀ (ws : NatList) (kcs : List KeyCircuit) (act : NatList) (bs : List Bool) (lds : NatList),
      LRel (fun w kc => f kc ≤ w) (natListToList ws) kcs → LRel BitRel (natListToList act) bs →
      (shardRowsCheck ws act lds).fst = 1 →
      TS bs (fun ci pos => 2 ^ (natListToList lds).getD pos 0 * f (kcs.getD ci default)) ≤
        (shardRowsCheck ws act lds).snd
  | .nil, kcs, act, bs, lds, hw, hb, hs => by
    cases kcs with
    | cons _ _ => exact absurd hw id
    | nil =>
      cases act with
      | cons _ _ => simp [shardRowsCheck] at hs
      | nil =>
        cases bs with
        | cons _ _ => exact absurd hb id
        | nil =>
          cases lds with
          | nil => simp [TS, activeL, shardRowsCheck]
          | cons _ _ => simp [shardRowsCheck] at hs
  | .cons wt wrest, kcs, act, bs, lds, hw, hb, hs => by
    cases kcs with
    | nil => exact absurd hw id
    | cons kc kcs =>
    obtain ⟨hwt, hwr⟩ := hw
    cases act with
    | nil => simp [shardRowsCheck] at hs
    | cons a arest =>
    cases bs with
    | nil => exact absurd hb id
    | cons b brest =>
    obtain ⟨hab, hbr⟩ := hb
    cases b with
    | false =>
      have h00 : ((0 : Nat) != 0 && (0 : Nat) != 1) = false := rfl
      have e0 : ((0 : Nat) == 0) = true := rfl
      have ha : a = 0 := by simpa [BitRel] using hab
      subst ha
      have hs' : (shardRowsCheck wrest arest lds).fst = 1 := by
        simpa only [shardRowsCheck, h00, e0, Bool.false_eq_true, ↓reduceIte] using hs
      rw [TS_cons]
      simp only [shardRowsCheck, h00, e0, Bool.false_eq_true, ↓reduceIte, List.getD_cons_succ]
      exact shardRowsCheck_ge_TS f wrest kcs arest brest lds hwr hbr hs'
    | true =>
      have ha : a = 1 := by simpa [BitRel] using hab
      subst ha
      cases lds with
      | nil => simp [shardRowsCheck] at hs
      | cons ld lrest =>
      have h10 : ((1 : Nat) != 0 && (1 : Nat) != 1) = false := rfl
      have e1 : ((1 : Nat) == 0) = false := rfl
      simp only [shardRowsCheck, h10, e1, Bool.false_eq_true, ↓reduceIte] at hs
      by_cases hld : ld > 32
      · simp [hld] at hs
      · simp only [hld, ↓reduceIte] at hs
        rw [TS_cons]
        have ih := shardRowsCheck_ge_TS f wrest kcs arest brest lrest hwr hbr hs
        simp only [shardRowsCheck, h10, e1, Bool.false_eq_true, ↓reduceIte, hld,
          pow2NatSmall_eq_pow2NatExact, pow2NatExact_eq, natListToList, List.getD_cons_zero,
          List.getD_cons_succ]
        have hmul : 2 ^ ld * f kc ≤ wt * 2 ^ ld := by
          rw [Nat.mul_comm wt]
          exact Nat.mul_le_mul_left (2 ^ ld) hwt
        omega

/-- An accepted run of the mirror's `batchRowsOk` from `acc` bounds `acc` plus the rows of all
headers. -/
theorem batchRowsOk_sum (ws : NatList) : ∀ (hs : ShardHeaderList) (acc : Nat),
    batchRowsOk ws hs acc = 1 → acc ≤ maxBatchRows →
      acc + ((shardHeaderListToList hs).map fun h =>
        (shardRowsCheck ws h.active h.logDegrees).snd).sum ≤ maxBatchRows
  | .nil, acc, _, hacc => by simpa [shardHeaderListToList] using hacc
  | .cons h rest, acc, hok, _ => by
    simp only [batchRowsOk] at hok
    split at hok
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have := batchRowsOk_sum ws rest _ hok hc.2
      simp only [shardHeaderListToList, List.map_cons, List.sum_cons]
      omega
    · cases hok

/-- CertiFRI's weighted rows of one header, as `TS`. -/
theorem shardRows_eq_TS (k : Key) (h : Stark.ShardHeader Goldilocks Digest) :
    Ix.Cert.MultiStark.Pinned.shardRows k h =
      TS h.active.toList fun ci pos => 2 ^ h.logDegrees.toList.getD pos 0 *
        Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight (k.circuits.toList.getD ci default) := by
  unfold Ix.Cert.MultiStark.Pinned.shardRows TS
  rw [activeIndices_eq_activeL]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨ci, pos⟩ := p
  dsimp only
  rw [array_getD_toList, array_getD_toList]

theorem rows_sum_le (ws : NatList) (k : Key)
    (hw : LRel (fun w kc => Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc ≤ w)
      (natListToList ws) k.circuits.toList) :
    ∀ (mh : List StarkWire.ShardHeader) (hs : List (Stark.ShardHeader Goldilocks Digest)),
      LRel HeaderRel mh hs → (∀ h ∈ mh, (shardRowsCheck ws h.active h.logDegrees).fst = 1) →
      (hs.map (Ix.Cert.MultiStark.Pinned.shardRows k)).sum ≤
        (mh.map fun h => (shardRowsCheck ws h.active h.logDegrees).snd).sum
  | [], [], _, _ => Nat.le_refl 0
  | [], _ :: _, hr, _ => absurd hr id
  | _ :: _, [], hr, _ => absurd hr id
  | x :: xs, y :: ys, ⟨hxy, hr⟩, hshape => by
    simp only [List.map_cons, List.sum_cons]
    have htail := rows_sum_le ws k hw xs ys hr (fun h hh => hshape h (List.mem_cons_of_mem _ hh))
    have hhead : Ix.Cert.MultiStark.Pinned.shardRows k y ≤
        (shardRowsCheck ws x.active x.logDegrees).snd := by
      rw [shardRows_eq_TS, ← lrel_eq_iff hxy.2.2.1]
      exact shardRowsCheck_ge_TS _ ws k.circuits.toList x.active y.active.toList
        x.logDegrees hw hxy.1 (hshape x List.mem_cons_self)
    omega

/-- **The weighted rows**: for a key passing `keyRowWeightsMirrorOk`, the mirror's `batchRowsOk`
of headers related to CertiFRI's preamble `pre` gives `Pinned.batchRowsOk` of `pre`. -/
theorem batchRowsOk_bridge {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hwt : keyRowWeightsMirrorOk k = true)
    {mh : ShardHeaderList} {pre : Stark.BatchPreamble Goldilocks Digest}
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1) :
    Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true := by
  have hw := circuitRowWeights_ge m.circuits k.circuits.toList hrel.2.1
    (keyCircuitRowWeight_le_mirror hwt)
  have hsum := batchRowsOk_sum _ mh 0 hrows (by decide)
  have hle := rows_sum_le _ k hw _ _ hH (batchRowsOk_shards _ mh 0 hrows)
  rw [Nat.zero_add] at hsum
  unfold Ix.Cert.MultiStark.Pinned.batchRowsOk
  rw [decide_eq_true_eq, show Ix.Cert.MultiStark.MAX_BATCH_ROWS = maxBatchRows by decide]
  exact Nat.le_trans hle hsum

/-! ## Non-vacuity and exactness witnesses for `keyRowWeightsMirrorOk` -/

private def witnessKeyOfCircuit (kc : KeyCircuit) : Key :=
  { params :=
      { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1,
        numQueries := 64, commitPowBits := 0, queryPowBits := 0, stage1Pinning := true }
    circuits := #[kc]
    preprocessedCommit := none
    preprocessedIndices := #[none]
    vkDigest := default }

/-- Empty-lookup witness circuit (`nodes = #[.const 0], zeros = #[0], lookups = #[]`),
matching `CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey`. -/
def emptyLookupWitnessKey : Key :=
  witnessKeyOfCircuit
    { graph := { nodes := #[.const ⟨0, by decide⟩], zeros := #[0], lookups := #[] }
      lookupPrefixLen := 1, maxConstraintDegree := 1, lookupGroupSize := 1,
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

/-- **Kernel-reducible non-vacuity (`by decide`)**: `keyRowWeightsMirrorOk` reduces purely in the
Lean kernel on empty-lookup circuits. -/
theorem keyRowWeightsMirrorOk_empty_decide :
    keyRowWeightsMirrorOk emptyLookupWitnessKey = true := by decide

theorem keyRowWeightsMirrorOk_empty_rfl :
    keyRowWeightsMirrorOk emptyLookupWitnessKey = true := rfl

/-- Positive witness: `Const 1` send + negated main-column pull on `CALL = 1` (`wt = 1` in both
`AdmissionSpec` and `CompressWrapPure`). -/
def posCallWitnessKey : Key :=
  witnessKeyOfCircuit
    { graph :=
        { nodes := #[.const ⟨1, by decide⟩,
                     .var { source := .main, next := false, index := 0 },
                     .neg 1]
          zeros := #[]
          lookups := #[{ multiplicity := 0, args := #[0] },
                       { multiplicity := 2, args := #[0] }] }
      lookupPrefixLen := 3, maxConstraintDegree := 1, lookupGroupSize := 1,
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

#guard keyRowWeightsMirrorOk posCallWitnessKey == true

/-- Negative witness (`Const 100` counterexample): two `Const 100` sends + one `-x_0` pull on
`CALL = 1`. `AdmissionSpec.circuitRowWeight` rejects `a.c = 100 > 64` (`wt = 3`), whereas
`CompressWrapPure.affNonnegUb` accepts `c = 100 ≤ 2^24` via `fieldLeU24` (`wt = 1`). -/
def const100CounterexampleKey : Key :=
  witnessKeyOfCircuit
    { graph :=
        { nodes := #[.const ⟨100, by decide⟩,
                     .const ⟨1, by decide⟩,
                     .var { source := .main, next := false, index := 0 },
                     .neg 2]
          zeros := #[]
          lookups := #[{ multiplicity := 0, args := #[1] },
                       { multiplicity := 0, args := #[1] },
                       { multiplicity := 3, args := #[1] }] }
      lookupPrefixLen := 4, maxConstraintDegree := 1, lookupGroupSize := 1,
      mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0 }

#guard (Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight const100CounterexampleKey.circuits[0]! == 3)
#guard (mirrorKeyCircuitRowWeight const100CounterexampleKey.circuits[0]! == 1)
#guard keyRowWeightsMirrorOk const100CounterexampleKey == false

end WireBridge
