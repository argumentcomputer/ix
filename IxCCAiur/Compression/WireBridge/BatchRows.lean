import IxCCAiur.Compression.WireBridge.MessagePolicy

/-! # The weighted rows of a batch (`WireBridge.BatchRows`)

CertiFRI's batch check `Pinned.batchRowsOk` bounds the rows of a batch, each pair (shard, active
circuit) weighted by the circuit's lanes (`keyCircuitRowWeight`), by `MAX_BATCH_ROWS`. The mirror
checks the same sum with `batchRowsOk` over `circuitRowWeights`, bounding every prefix.

* `circuitRowWeights_eq`: the mirror's weights are CertiFRI's, when every lookup argument names a
  node (`ArgsIn`, which `Pinned.keyOk` gives, `argsIn_of_keyOk`).
* `batchRowsOk_bridge`: the mirror's acceptance gives `Pinned.batchRowsOk` of the related
  preamble.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open CertiFri CertiFri.P3 CertiFri.P3.Wire

/-- **The weights of the two keys agree.** -/
theorem circuitRowWeights_eq : ∀ (cs : SysCircuitList) (kcs : List KeyCircuit),
    LRel CircuitRel (sysCircuitListToList cs) kcs → (∀ kc ∈ kcs, ArgsIn kc) →
      natListToList (circuitRowWeights cs) =
        kcs.map Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight
  | .nil, [], _, _ => rfl
  | .nil, _ :: _, hr, _ => absurd hr id
  | .cons _ _, [], hr, _ => absurd hr id
  | .cons c rest, kc :: kcs, ⟨hc, hr⟩, hin => by
    have ih := circuitRowWeights_eq rest kcs hr (fun k hk => hin k (List.mem_cons_of_mem _ hk))
    simp only [circuitRowWeights, natListToList, List.map_cons, ih,
      circuitMemsegWidth_eq hc (hin kc List.mem_cons_self)]
    congr 1
    unfold Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight
    cases Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc with
    | none => rfl
    | some w =>
      show (if c.mainWidth == 1 + romLanesOf w * (w + 2) then romLanesOf w else 1) =
        (if (decide (Ix.Cert.MultiStark.romLanes w > 1) &&
            kc.mainWidth == 1 + Ix.Cert.MultiStark.romLanes w * (w + 2)) = true
          then Ix.Cert.MultiStark.romLanes w else 1)
      rw [hc.1, show romLanesOf w = Ix.Cert.MultiStark.romLanes w from rfl]
      by_cases h1 : Ix.Cert.MultiStark.romLanes w > 1
      · simp [h1]
      · have h1' : Ix.Cert.MultiStark.romLanes w = 1 := by
          unfold Ix.Cert.MultiStark.romLanes at h1 ⊢
          split_ifs at h1 ⊢ <;> omega
        simp [h1']

/-- The weighted rows of one header, as `TS`. -/
theorem shardRowsCheck_eq_TS (f : KeyCircuit → Nat) :
    ∀ (ws : NatList) (kcs : List KeyCircuit) (act : NatList) (bs : List Bool) (lds : NatList),
      natListToList ws = kcs.map f → LRel BitRel (natListToList act) bs →
      (shardRowsCheck ws act lds).fst = 1 →
      (shardRowsCheck ws act lds).snd =
        TS bs fun ci pos => 2 ^ (natListToList lds).getD pos 0 * f (kcs.getD ci default)
  | .nil, kcs, act, bs, lds, hw, hb, hs => by
    cases kcs with
    | cons _ _ => simp [natListToList] at hw
    | nil =>
      cases act with
      | cons _ _ => simp [shardRowsCheck] at hs
      | nil =>
        cases bs with
        | cons _ _ => exact absurd hb id
        | nil => cases lds <;> rfl
  | .cons wt wrest, kcs, act, bs, lds, hw, hb, hs => by
    cases kcs with
    | nil => simp [natListToList] at hw
    | cons kc kcs =>
    simp only [natListToList, List.map_cons, List.cons.injEq] at hw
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
      simp only [shardRowsCheck, h00, e0, Bool.false_eq_true, ↓reduceIte,
        shardRowsCheck_eq_TS f wrest kcs arest brest lds hwr hbr hs', List.getD_cons_succ]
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
        have ih := shardRowsCheck_eq_TS f wrest kcs arest brest lrest hwr hbr hs
        simp only [shardRowsCheck, h10, e1, Bool.false_eq_true, ↓reduceIte, hld, ih,
          pow2NatSmall_eq_pow2NatExact, pow2NatExact_eq, natListToList, List.getD_cons_zero,
          List.getD_cons_succ, hwt, Nat.mul_comm]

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

theorem rows_sum_eq (ws : NatList) (k : Key)
    (hw : natListToList ws = k.circuits.toList.map Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight) :
    ∀ (mh : List StarkWire.ShardHeader) (hs : List (Stark.ShardHeader Goldilocks Digest)),
      LRel HeaderRel mh hs → (∀ h ∈ mh, (shardRowsCheck ws h.active h.logDegrees).fst = 1) →
      (mh.map fun h => (shardRowsCheck ws h.active h.logDegrees).snd).sum =
        (hs.map (Ix.Cert.MultiStark.Pinned.shardRows k)).sum
  | [], [], _, _ => rfl
  | [], _ :: _, hr, _ => absurd hr id
  | _ :: _, [], hr, _ => absurd hr id
  | x :: xs, y :: ys, ⟨hxy, hr⟩, hshape => by
    simp only [List.map_cons, List.sum_cons]
    rw [rows_sum_eq ws k hw xs ys hr (fun h hh => hshape h (List.mem_cons_of_mem _ hh)),
      shardRows_eq_TS, shardRowsCheck_eq_TS _ ws k.circuits.toList x.active y.active.toList
        x.logDegrees hw hxy.1 (hshape x List.mem_cons_self), lrel_eq_iff hxy.2.2.1]

/-- **The weighted rows**: for a key whose lookup arguments name nodes, the mirror's `batchRowsOk`
of headers related to CertiFRI's preamble `pre` gives `Pinned.batchRowsOk` of `pre`. -/
theorem batchRowsOk_bridge {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hin : ∀ kc ∈ k.circuits.toList, ArgsIn kc)
    {mh : ShardHeaderList} {pre : Stark.BatchPreamble Goldilocks Digest}
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1) :
    Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true := by
  have hw := circuitRowWeights_eq m.circuits k.circuits.toList hrel.2.1 hin
  have hsum := batchRowsOk_sum _ mh 0 hrows (by decide)
  rw [rows_sum_eq _ k hw _ _ hH (batchRowsOk_shards _ mh 0 hrows), Nat.zero_add] at hsum
  unfold Ix.Cert.MultiStark.Pinned.batchRowsOk
  rw [decide_eq_true_eq, show Ix.Cert.MultiStark.MAX_BATCH_ROWS = maxBatchRows by decide]
  exact hsum

end WireBridge
