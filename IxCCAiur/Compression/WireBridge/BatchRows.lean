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

private theorem keyCircuitHasUnsegmentedRomPull_of_keyHasUnsegmentedRom {k : Key}
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false) :
    ∀ kc ∈ k.circuits.toList, Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = false := by
  intro kc hkc
  cases h : Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc with
  | false => rfl
  | true =>
    have hany : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = true := by
      unfold Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom
      rw [← Array.any_toList]
      exact List.any_eq_true.mpr ⟨kc, hkc, h⟩
    rw [hunseg] at hany
    cases hany

private theorem keyCircuitRomWidth?_none_of_unseg {kc : KeyCircuit}
    (hmw : Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc = none)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = false) :
    Ix.Cert.MultiStark.Pinned.keyCircuitRomWidth? kc = none := by
  unfold Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull at hunseg
  simp only [hmw, Option.isNone_none, Bool.true_and, Bool.or_eq_false_iff] at hunseg
  unfold Ix.Cert.MultiStark.Pinned.keyCircuitRomWidth?
  rw [hmw]
  dsimp only
  by_cases hcond : (kc.preprocessedHeight != 0 || kc.graph.lookups.isEmpty) = true
  · simp [hcond]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hcond
    have hne : kc.graph.lookups.toList ≠ [] := by
      intro hemp
      apply hcond.2
      simp [Array.isEmpty, ← Array.length_toList, hemp]
    cases hlks : kc.graph.lookups.toList with
    | nil => exact absurd hlks hne
    | cons lk0 rest =>
      have hnotpull : Ix.Cert.MultiStark.Pinned.isKeyRomPullLookup kc lk0 = false := by
        cases hp : Ix.Cert.MultiStark.Pinned.isKeyRomPullLookup kc lk0 with
        | false => rfl
        | true =>
          have hany : kc.graph.lookups.any (Ix.Cert.MultiStark.Pinned.isKeyRomPullLookup kc) = true := by
            rw [← Array.any_toList, hlks]
            exact List.any_eq_true.mpr ⟨lk0, List.mem_cons_self, hp⟩
          rw [hunseg.1] at hany
          cases hany
      rw [← Array.forIn_toList, hlks]
      simp only [List.forIn_cons, pure, Id.run_bind]
      unfold Ix.Cert.MultiStark.Pinned.isKeyRomPullLookup at hnotpull
      cases hmult : kc.graph.nodes[lk0.multiplicity]? with
      | none => rfl
      | some nm =>
        cases nm with
        | neg inner =>
          have hneg : Ix.Cert.MultiStark.Pinned.isKeyNegatedMultiplicity kc.graph.nodes lk0.multiplicity = true := by
            simp [Ix.Cert.MultiStark.Pinned.isKeyNegatedMultiplicity, hmult]
          simp only [hneg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnotpull
          by_cases hlt : lk0.args.size < 3
          · simp [hlt]; rfl
          · simp only [hlt, ↓reduceIte] at hnotpull ⊢
            cases ha0 : lk0.args[0]? with
            | none => rfl
            | some a0 =>
              cases ha1 : lk0.args[1]? with
              | none => rfl
              | some a1 =>
                simp only [ha0, ha1] at hnotpull ⊢
                cases hn0 : kc.graph.nodes[a0]? with
                | none => rfl
                | some n0 =>
                  cases hn1 : kc.graph.nodes[a1]? with
                  | none => cases n0 <;> rfl
                  | some n1 =>
                    simp only [hn0, hn1] at hnotpull ⊢
                    cases n0 with
                    | const ch =>
                      cases n1 with
                      | const wVal =>
                        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnotpull
                        by_cases hch : ch.toNat != Ix.Cert.MultiStark.Pinned.ROM_CHANNEL
                        · simp [hch]; rfl
                        · simp only [bne_iff_ne, ne_eq, not_not] at hch
                          have hwne : wVal.toNat + 3 ≠ lk0.args.size := hnotpull.resolve_left (not_not.mpr hch)
                          have hch' : (ch.toNat != Ix.Cert.MultiStark.Pinned.ROM_CHANNEL) = false := by simp [hch]
                          have hw' : (wVal.toNat + 3 != lk0.args.size) = true := by simp [hwne]
                          simp [hch', hw']; rfl
                      | _ => rfl
                    | _ => rfl
        | _ => rfl

private theorem lookupIsCallPull_ge {kc : KeyCircuit} {nodes : SysNodeList}
    (hn : LRel NodeRel (sysNodeListToList nodes) kc.graph.nodes.toList)
    {m : SysLookup} {l : Stark.Lookup} (hl : LookupRel m l) :
    (if Ix.Cert.MultiStark.Pinned.isKeyCallPullLookup kc l then 1 else 0) ≤
      lookupIsCallPull nodes m := by
  by_cases hcp : Ix.Cert.MultiStark.Pinned.isKeyCallPullLookup kc l = true
  · simp only [hcp, ↓reduceIte]
    unfold Ix.Cert.MultiStark.Pinned.isKeyCallPullLookup at hcp
    simp only [Bool.and_eq_true] at hcp
    obtain ⟨hmultOk, hchOk⟩ := hcp
    cases ha0 : l.args[0]? with
    | none => simp [ha0] at hchOk
    | some a0 =>
      simp only [ha0] at hchOk
      cases hn0 : kc.graph.nodes[a0]? with
      | none => simp [hn0] at hchOk
      | some n0 =>
        simp only [hn0] at hchOk
        cases n0 with
        | const tag =>
          simp only [beq_iff_eq] at hchOk
          cases hm : kc.graph.nodes[l.multiplicity]? with
          | none => simp [hm] at hmultOk
          | some nm =>
            simp only [hm] at hmultOk
            cases nm with
            | neg inner =>
              cases hi : kc.graph.nodes[inner]? with
              | none => simp [hi] at hmultOk
              | some ni =>
                simp only [hi] at hmultOk
                cases ni with
                | var col =>
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmultOk
                  obtain ⟨hsrc, hnext⟩ := hmultOk
                  have ha0_list : l.args.toList[0]? = some a0 := by
                    rw [Array.getElem?_toList]; exact ha0
                  cases hargs : m.args with
                  | nil =>
                    have := hl.2
                    rw [hargs] at this
                    simp [natListToList, ← this] at ha0_list
                  | cons a0' arest =>
                    have ha0_eq : a0' = a0 := by
                      have := hl.2
                      rw [hargs] at this
                      simp [natListToList, ← this] at ha0_list
                      exact ha0_list
                    subst ha0_eq
                    have hr0 := sysNodeLookup_rel nodes kc.graph.nodes.toList a0' (.const tag) hn
                      (by rw [Array.getElem?_toList]; exact hn0)
                    have hs0 : sysNodeLookup nodes a0' = .const tag.toNat := by
                      cases hs : sysNodeLookup nodes a0' <;> rw [hs] at hr0 <;> simp [NodeRel] at hr0
                      subst hr0; rfl
                    have hrm := sysNodeLookup_rel nodes kc.graph.nodes.toList l.multiplicity (.neg inner) hn
                      (by rw [Array.getElem?_toList]; exact hm)
                    have hsm : sysNodeLookup nodes m.multNode = .neg inner := by
                      rw [hl.1]
                      cases hs : sysNodeLookup nodes l.multiplicity <;> rw [hs] at hrm <;> simp [NodeRel] at hrm
                      subst hrm; rfl
                    have hri := sysNodeLookup_rel nodes kc.graph.nodes.toList inner (.var col) hn
                      (by rw [Array.getElem?_toList]; exact hi)
                    have hsi : sysNodeLookup nodes inner = .var 1 0 col.index := by
                      cases hs : sysNodeLookup nodes inner <;> rw [hs] at hri <;> simp [NodeRel] at hri
                      obtain ⟨rfl, rfl, rfl⟩ := hri
                      simp [hsrc, hnext, sourceCode]
                    simp [lookupIsCallPull, hargs, hs0, hchOk, Ix.Cert.MultiStark.Pinned.CALL_CHANNEL,
                      hsm, hsi]
                | _ => simp at hmultOk
            | _ => simp at hmultOk
        | _ => simp at hchOk
  · simp [hcp]

private theorem circuitCallPulls_ge_aux (kc : KeyCircuit) (nodes : SysNodeList)
    (hn : LRel NodeRel (sysNodeListToList nodes) kc.graph.nodes.toList) :
    ∀ (lks : SysLookupList) (ls : List Stark.Lookup) (acc : Nat),
      LRel LookupRel (sysLookupListToList lks) ls →
      ls.foldl (fun a lk =>
        if Ix.Cert.MultiStark.Pinned.isKeyCallPullLookup kc lk then a + 1 else a) acc ≤
        acc + circuitCallPulls nodes lks
  | .nil, [], acc, _ => by simp [circuitCallPulls]
  | .nil, _ :: _, _, hr => absurd hr id
  | .cons _ _, [], _, hr => absurd hr id
  | .cons m rest, l :: ls, acc, ⟨hl, hr⟩ => by
    simp only [List.foldl_cons, circuitCallPulls]
    have h1 := lookupIsCallPull_ge hn hl
    have ih := circuitCallPulls_ge_aux kc nodes hn rest ls
      (if Ix.Cert.MultiStark.Pinned.isKeyCallPullLookup kc l then acc + 1 else acc) hr
    split_ifs at h1 ih ⊢ <;> omega

private theorem circuitCallPulls_ge {c : StarkWire.SysCircuit} {kc : KeyCircuit}
    (hc : CircuitRel c kc) :
    kc.graph.lookups.foldl (init := 0) (fun acc lk =>
      if Ix.Cert.MultiStark.Pinned.isKeyCallPullLookup kc lk then acc + 1 else acc) ≤
      circuitCallPulls c.nodes c.lookups := by
  rw [← Array.foldl_toList]
  have h := circuitCallPulls_ge_aux kc c.nodes hc.2.2.2.2.2.2.1 c.lookups kc.graph.lookups.toList
    0 hc.2.2.2.2.2.2.2.2.1
  omega

private theorem one_le_romLanes (w : Nat) : 1 ≤ Ix.Cert.MultiStark.romLanes w := by
  unfold Ix.Cert.MultiStark.romLanes
  split_ifs <;> omega

/-- **Every mirror circuit weight dominates CertiFRI's `keyCircuitRowWeight`** (exact equality on
segmented `<ROM:w>` circuits, and `max callPulls 1 ≤ max(circuitCallPulls, 1)` on function/fixed
circuits, when no circuit has an unsegmented `<ROM:w>` pull). -/
theorem circuitRowWeights_ge : ∀ (cs : SysCircuitList) (kcs : List KeyCircuit),
    LRel CircuitRel (sysCircuitListToList cs) kcs → (∀ kc ∈ kcs, ArgsIn kc) →
    (∀ kc ∈ kcs, Ix.Cert.MultiStark.Pinned.keyCircuitHasUnsegmentedRomPull kc = false) →
      LRel (fun w kc => Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc ≤ w)
        (natListToList (circuitRowWeights cs)) kcs
  | .nil, [], _, _, _ => trivial
  | .nil, _ :: _, hr, _, _ => absurd hr id
  | .cons _ _, [], hr, _, _ => absurd hr id
  | .cons c rest, kc :: kcs, ⟨hc, hr⟩, hin, hunseg => by
    have ih := circuitRowWeights_ge rest kcs hr
      (fun k hk => hin k (List.mem_cons_of_mem _ hk))
      (fun k hk => hunseg k (List.mem_cons_of_mem _ hk))
    refine ⟨?_, ih⟩
    dsimp only
    rw [Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight_eq_full]
    simp only [circuitMemsegWidth_eq hc (hin kc List.mem_cons_self)]
    unfold Ix.Cert.MultiStark.Pinned.keyCircuitRowWeightFull
    cases hmw : Ix.Cert.MultiStark.Pinned.keyCircuitMemsegWidth? kc with
    | none =>
      have hrom : Ix.Cert.MultiStark.Pinned.keyCircuitRomWidth? kc = none :=
        keyCircuitRomWidth?_none_of_unseg hmw (hunseg kc List.mem_cons_self)
      dsimp only
      rw [hrom, ← hc.2.2.1]
      by_cases hph : c.prepHeight = 0
      · have hcp := circuitCallPulls_ge hc
        dsimp +zetaHave only
        by_cases hp : circuitCallPulls c.nodes c.lookups = 0
        · simp only [hph, hp, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcp ⊢
          by_cases h1 : ((circuitUnsegRomWidth c.nodes c.lookups).fst == 1) = true
          · simp only [h1, ↓reduceIte]
            by_cases h2 : (c.mainWidth == 1 + romLanesOf (circuitUnsegRomWidth c.nodes c.lookups).snd *
                ((circuitUnsegRomWidth c.nodes c.lookups).snd + 2)) = true
            · simp only [h2, ↓reduceIte]; omega
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [hph, beq_self_eq_true, bne_self_eq_false, ↓reduceIte,
            beq_eq_false_iff_ne.mpr hp, Bool.false_eq_true] at hcp ⊢
          by_cases h1 : ((circuitUnsegRomWidth c.nodes c.lookups).fst == 1) = true
          · simp only [h1, ↓reduceIte]
            by_cases h2 : (c.mainWidth == 1 + romLanesOf (circuitUnsegRomWidth c.nodes c.lookups).snd *
                ((circuitUnsegRomWidth c.nodes c.lookups).snd + 2)) = true
            · simp only [h2, ↓reduceIte]; omega
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [beq_eq_false_iff_ne.mpr hph, bne_iff_ne, hph, ne_eq, not_false_eq_true,
          Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_refl 1
    | some w =>
      have hrom : Ix.Cert.MultiStark.Pinned.keyCircuitRomWidth? kc = some w := by
        unfold Ix.Cert.MultiStark.Pinned.keyCircuitRomWidth?
        rw [hmw]
      have hge1 : 1 ≤ Ix.Cert.MultiStark.romLanes w := one_le_romLanes w
      dsimp only
      rw [hrom, show romLanesOf w = Ix.Cert.MultiStark.romLanes w from rfl, hc.1]
      have h10 : ((1 : Nat) == 0) = false := rfl
      simp only [h10, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
      by_cases hph : (kc.preprocessedHeight != 0) = true
      · simp only [hph, ↓reduceIte]
        by_cases hm : (kc.mainWidth == 1 + Ix.Cert.MultiStark.romLanes w * (w + 2)) = true
        · simp [hm, hge1]
        · simp [hm]
      · simp only [hph, Bool.false_eq_true, ↓reduceIte]
        by_cases hm : (kc.mainWidth == 1 + Ix.Cert.MultiStark.romLanes w * (w + 2)) = true
        · simp only [hm, ↓reduceIte]
          by_cases hcond : (decide (Ix.Cert.MultiStark.romLanes w > 1) &&
              (kc.graph.lookups.size == Ix.Cert.MultiStark.romLanes w + 2) && true) = true
          · simp [hcond]
          · simp [hcond, hge1]
        · simp [hm]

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

/-- **The weighted rows**: for a key whose lookup arguments name nodes and has no unsegmented
`<ROM:w>` circuit, the mirror's `batchRowsOk` of headers related to CertiFRI's preamble `pre`
gives `Pinned.batchRowsOk` of `pre`. -/
theorem batchRowsOk_bridge {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (hin : ∀ kc ∈ k.circuits.toList, ArgsIn kc)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    {mh : ShardHeaderList} {pre : Stark.BatchPreamble Goldilocks Digest}
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (hrows : batchRowsOk (circuitRowWeights m.circuits) mh 0 = 1) :
    Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true := by
  have hw := circuitRowWeights_ge m.circuits k.circuits.toList hrel.2.1 hin
    (keyCircuitHasUnsegmentedRomPull_of_keyHasUnsegmentedRom hunseg)
  have hsum := batchRowsOk_sum _ mh 0 hrows (by decide)
  have hle := rows_sum_le _ k hw _ _ hH (batchRowsOk_shards _ mh 0 hrows)
  rw [Nat.zero_add] at hsum
  unfold Ix.Cert.MultiStark.Pinned.batchRowsOk
  rw [decide_eq_true_eq, show Ix.Cert.MultiStark.MAX_BATCH_ROWS = maxBatchRows by decide]
  exact Nat.le_trans hle hsum

end WireBridge
