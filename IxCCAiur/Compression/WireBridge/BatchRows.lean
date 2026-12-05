import IxCCAiur.Compression.WireBridge.MessagePolicy

/-! # The weighted rows of a batch (`WireBridge.BatchRows`)

CertiFRI's batch check `Pinned.batchRowsOk` bounds the rows of a batch, each pair (shard, active
circuit) weighted by `keyCircuitRowWeight`, by `MAX_BATCH_ROWS`. The mirror checks the stricter
K-lane weighted sum (`S7-01`, weighting both `C6` vectorized `<ROM:w>` circuits and `K`-lane
horizontally vectorized function circuits by their lane counts) with `batchRowsOk` over
`circuitRowWeights`, bounding every prefix.

* `circuitRowWeights_ge`: every mirror weight dominates CertiFRI's `keyCircuitRowWeight`, when
  every lookup argument names a node (`ArgsIn`, which `Pinned.keyOk` gives, `argsIn_of_keyOk`).
* `batchRowsOk_bridge`: the mirror's acceptance gives `Pinned.batchRowsOk` of the related
  preamble.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open CertiFri CertiFri.P3 CertiFri.P3.Wire

/-- **Every mirror circuit weight dominates CertiFRI's `keyCircuitRowWeight`** (exact equality on
segmented `<ROM:w>` circuits, and `1 ≤ max(callPulls, 1)` on function/fixed circuits, `S7-01`). -/
theorem circuitRowWeights_ge : ∀ (cs : SysCircuitList) (kcs : List KeyCircuit),
    LRel CircuitRel (sysCircuitListToList cs) kcs → (∀ kc ∈ kcs, ArgsIn kc) →
      LRel (fun w kc => Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc ≤ w)
        (natListToList (circuitRowWeights cs)) kcs
  | .nil, [], _, _ => trivial
  | .nil, _ :: _, hr, _ => absurd hr id
  | .cons _ _, [], hr, _ => absurd hr id
  | .cons c rest, kc :: kcs, ⟨hc, hr⟩, hin => by
    have ih := circuitRowWeights_ge rest kcs hr (fun k hk => hin k (List.mem_cons_of_mem _ hk))
    refine ⟨?_, ih⟩
    simp only [circuitMemsegWidth_eq hc (hin kc List.mem_cons_self)]
    unfold Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight
    cases Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc with
    | none =>
      dsimp only
      by_cases hph : c.prepHeight = 0
      · by_cases hp : circuitCallPulls c.nodes c.lookups = 0
        · simp [hph, hp]
        · simp [hph, hp]; omega
      · simp [hph]
    | some w =>
      change (if (decide (Ix.Cert.MultiStark.romLanes w > 1) &&
          kc.mainWidth == 1 + Ix.Cert.MultiStark.romLanes w * (w + 2)) = true
        then Ix.Cert.MultiStark.romLanes w else 1) ≤
        (if c.mainWidth == 1 + romLanesOf w * (w + 2) then romLanesOf w else 1)
      rw [hc.1, show romLanesOf w = Ix.Cert.MultiStark.romLanes w from rfl]
      by_cases h1 : Ix.Cert.MultiStark.romLanes w > 1
      · simp [h1]
      · have h1' : Ix.Cert.MultiStark.romLanes w = 1 := by
          unfold Ix.Cert.MultiStark.romLanes at h1 ⊢
          split_ifs at h1 ⊢ <;> omega
        simp [h1']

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

/-- **The weighted rows**: for a key whose lookup arguments name nodes, the mirror's `batchRowsOk`
of headers related to CertiFRI's preamble `pre` gives `Pinned.batchRowsOk` of `pre`. -/
theorem batchRowsOk_bridge {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hin : ∀ kc ∈ k.circuits.toList, ArgsIn kc)
    {mh : ShardHeaderList} {pre : Stark.BatchPreamble Goldilocks Digest}
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1) :
    Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true := by
  have hw := circuitRowWeights_ge m.circuits k.circuits.toList hrel.2.1 hin
  have hsum := batchRowsOk_sum _ mh 0 hrows (by decide)
  have hle := rows_sum_le _ k hw _ _ hH (batchRowsOk_shards _ mh 0 hrows)
  rw [Nat.zero_add] at hsum
  unfold Ix.Cert.MultiStark.Pinned.batchRowsOk
  rw [decide_eq_true_eq, show Ix.Cert.MultiStark.MAX_BATCH_ROWS = maxBatchRows by decide]
  exact Nat.le_trans hle hsum

end WireBridge
