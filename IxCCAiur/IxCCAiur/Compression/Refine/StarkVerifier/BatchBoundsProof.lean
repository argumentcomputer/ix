import IxCCAiur.Compression.Refine.StarkVerifier.VerifyShard
import IxCCAiur.Compression.Refine.StarkVerifier.BatchOk
import IxCCAiur.Compression.Refine.StarkVerifier.BatchSysOk
import IxCCAiur.Compression.Refine.ProofDes.RoundTrip
import IxCCAiur.Compression.Refine.SysDes.Mirror

/-! # Pure-mirror bounds for batch assembly and canonical encoding round-trip (`Refine.StarkVerifier.BatchBoundsProof`)

Discharges every mirror-side structural and length bound needed to connect `StarkVerifier::verify_batch_at`
to `Refine.Lenient.verifyBatchBytesCoreF` (and `verifyBatchBytesCore` at fuel `64`):

* `readSystem_extra_ok`: every key accepted by `StarkWire.readSystem` satisfies `SysOk`,
  `OodKeyOk`, `stage2Width < 2 ^ 18`, `transcriptLimbs.toL.length < 2 ^ 20`, and
  `(optCommitCap prepCommit).toL.length ≤ 1`;
* `closurePairsBoundsLeaf_closed`: discharges `ClosurePairsBoundsLeaf`;
* `batchRowsOk_header_bounds`: every header accepted by `batchRowsOk` has `active.toL.length = circuits.toL.length`,
  `logDegrees.toL.length ≤ circuits.toL.length`, and every log degree `≤ 32`;
* `batchInputOk_of_bounds`, `pinsInputOk_of_pinsOk`, `pinsSmall_of_pinsOk`: automatic transcript
  buffer bounds (`< 2 ^ 64`) and pinning row bounds (`< 2 ^ 16`, `< 2 ^ 17`);
* `shardBoundsLeafF_closed` & `shardBoundsLeaf_64`: discharges `ShardBoundsLeaf` for ANY sampler
  fuel `fuel` (including `64`);
* `batchProofWf_of_acceptF`: upgrades `ProofDes.BatchProofOk` (`< 2 ^ 56`) to `BatchProofWf (2 ^ 32)`;
* `validBytes_encodeBatchProof` & `verifyBatchBytesCoreF_of_accept`: builds the canonical
  `ByteArray` proof `pb` via `encodeBatchProof` + `ProofDes.readBatchProof_encode` so
  `verifyBatchBytesCoreF fuel 1 (ofBytes kb) (ofBytes cb) (ofBytes pb) = 1`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open StarkWire CompressWrapPure CompressWrapSpec Refine.Lenient
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL digestsL capsL openingsL
  stepsL u64sssL countBound)

/-! ## Extra key properties from `readSystem` -/

private theorem lookupGroupsCount_le : ∀ (n rem k : Nat),
    lookupGroupsCount n rem k ≤ n
  | 0, _, _ => by simp [lookupGroupsCount]
  | n + 1, 0, k => by
    simp only [lookupGroupsCount]
    have := lookupGroupsCount_le n (k - 1) k
    omega
  | n + 1, rem + 1, k => by
    simp only [lookupGroupsCount]
    have := lookupGroupsCount_le n rem k
    omega

private theorem readOneSysNode_nodeOk {s : ByteList} {idx : Nat}
    (h : (readOneSysNode s idx).ok ≠ 0) : NodeOk idx (readOneSysNode s idx).val := by
  unfold readOneSysNode at h ⊢
  dsimp only at h ⊢
  set rt := readU8 s
  set tag := rt.val
  set s1 := rt.rest
  by_cases h0 : (rt.ok == 0) = true
  · simp [h0] at h
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases ht0 : (tag == 0) = true
  · simp [ht0, NodeOk]
  simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases ht1 : (tag == 1) = true
  · simp [ht1, NodeOk]
  simp only [ht1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases ht2 : (tag == 2) = true
  · simp [ht2, NodeOk]
  simp only [ht2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases ht3 : (tag == 3) = true
  · simp [ht3, NodeOk]
  simp only [ht3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases ht4 : (tag == 4) = true
  · simp [ht4, NodeOk]
  simp only [ht4, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases ht5 : (tag == 5) = true
  · simp [ht5, NodeOk]
  simp only [ht5, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases ht9 : tag < 9
  · simp only [ht9, ↓reduceIte] at h ⊢
    by_cases hc : ((readU16LE s1).ok * (readU16LE (readU16LE s1).rest).ok == 1 &&
        decide ((readU16LE s1).val < idx) &&
        decide ((readU16LE (readU16LE s1).rest).val < idx)) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      split_ifs <;> simp [NodeOk, hc.1.2, hc.2]
    · simp [hc] at h
  simp only [ht9, ↓reduceIte] at h ⊢
  by_cases hte9 : (tag == 9) = true
  · simp only [hte9, ↓reduceIte] at h ⊢
    by_cases hc : ((readU16LE s1).ok == 1 && decide ((readU16LE s1).val < idx)) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      simp [NodeOk, hc.2]
    · simp [hc] at h
  simp only [hte9, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases ht16 : tag < 16
  · simp only [ht16, ↓reduceIte]
    have hne9 : tag ≠ 9 := by simpa using hte9
    simp only [NodeOk]
    omega
  · simp [ht16] at h

private theorem readSysNodesN_wf : ∀ (n : Nat) (s : ByteList) (base : Nat),
    (readSysNodesN s n base).ok ≠ 0 →
    sysNodeListLen (readSysNodesN s n base).val = n ∧
      ∀ j, j < n → NodeOk (base + j) (sysNodeLookup (readSysNodesN s n base).val j)
  | 0, s, _, _ => ⟨by simp [readSysNodesN, sysNodeListLen], fun _ hj => by omega⟩
  | n + 1, s, base, h => by
    simp only [readSysNodesN] at h ⊢
    by_cases hr : (readOneSysNode s base).ok = 0
    · simp [hr] at h
    · simp only [hr, beq_iff_eq, ↓reduceIte] at h ⊢
      obtain ⟨hlen, hok⟩ := readSysNodesN_wf n (readOneSysNode s base).rest (base + 1) h
      refine ⟨by simp [sysNodeListLen, hlen]; omega, fun j hj => ?_⟩
      cases j with
      | zero =>
        simpa [sysNodeLookup] using readOneSysNode_nodeOk hr
      | succ j' =>
        have := hok j' (by omega)
        simpa [sysNodeLookup, Nat.add_assoc, Nat.add_comm 1 j'] using this

private theorem readSysCircuit_extra {s : ByteList} (h : (readSysCircuit s).ok ≠ 0) :
    CircuitWf (readSysCircuit s).val ∧
      (readSysCircuit s).val.stage2Width < 2 ^ 18 ∧
      (readSysCircuit s).limbs.toL.length = 7 := by
  unfold readSysCircuit at h ⊢
  dsimp only at h ⊢
  set rmw := readU16Limb s
  set rpw := readU16Limb rmw.rest
  set rph := readU32Limb rpw.rest
  set rmd := readU16Limb rph.rest
  set rk := readU8 rmd.rest
  set rnc := readU16LE rk.rest
  set rlp := readU16LE rnc.rest
  set hdrOk := rmw.ok * rpw.ok * rph.ok * rmd.ok * rk.ok * rnc.ok * rlp.ok
  set prepZeroMatch := (rpw.val == 0) == (rph.val == 0)
  set phPop := bytePopcount rph.limb.b0 + bytePopcount rph.limb.b1 +
    bytePopcount rph.limb.b2 + bytePopcount rph.limb.b3
  by_cases h1 : (hdrOk == 0 || rmw.val == 0 || rk.val == 0 || decide (rk.val ≥ 9) || decide (rlp.val > rnc.val) ||
      !prepZeroMatch || decide (phPop > 1)) = true
  · simp [h1] at h
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
  set rnodes := readSysNodesN rlp.rest rnc.val 0
  set rzc := readU16LE rnodes.rest
  set rzeros := readNodeIdsN rzc.rest rzc.val
  set rlc := readU16LE rzeros.rest
  set rlks := readSysLookupsN rlc.rest rlc.val
  set bodyOk := rnodes.ok * rzc.ok * rzeros.ok * rlc.ok * rlks.ok
  by_cases h2 : (bodyOk == 0 || validateSysCircuit rnodes.val rnc.val rzeros.val rlks.val rk.val rmd.val == 0) = true
  · simp [h2] at h
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    not_or] at h1
  simp only [Bool.or_eq_true, bodyOk, beq_iff_eq, Nat.mul_eq_zero, not_or] at h2
  obtain ⟨hnLen, hnOk⟩ := readSysNodesN_wf rnc.val rlp.rest 0 h2.1.1.1.1.1
  obtain ⟨hlLen, -⟩ := readSysLookupsN_ok rlc.val rlc.rest h2.1.2
  have hrlc : rlc.val < 2 ^ 16 := readU16LE_val_lt' rzeros.rest
  have hg : lookupGroupsCount rlc.val 0 rk.val ≤ rlc.val := lookupGroupsCount_le rlc.val 0 rk.val
  have hlkLen : sysLookupListLen rlks.val = (lookupsL rlks.val).length := by
    generalize rlks.val = lks
    induction lks with
    | nil => rfl
    | cons _ rest ih => simp [sysLookupListLen, lookupsL, ih]; omega
  refine ⟨⟨hnLen.symm, fun j hj => by rw [hnLen] at hj; simpa using hnOk j hj,
    by dsimp only; rw [hlkLen, hlLen]; exact hrlc, by dsimp only; omega, by dsimp only; omega, ?_⟩, ?_, by simp [U64List.toL]⟩
  · have hpm : ((rpw.val == 0) == (rph.val == 0)) = true := by
      have := h1.1.2
      simp only [prepZeroMatch, Bool.not_eq_false] at this
      exact this
    have hiff : (rpw.val == 0) = (rph.val == 0) := beq_iff_eq.mp hpm
    constructor <;> intro hz
    · dsimp only at hz
      have : (rpw.val == 0) = true := by simp [hz]
      rw [hiff] at this; exact beq_iff_eq.mp this
    · dsimp only at hz
      have : (rph.val == 0) = true := by simp [hz]
      rw [← hiff] at this; exact beq_iff_eq.mp this
  · split_ifs <;> omega

private theorem u64ListAppend_toL_len (a b : U64List) :
    (u64ListAppend a b).toL.length = a.toL.length + b.toL.length := by
  induction a with
  | nil => simp [u64ListAppend, U64List.toL]
  | cons _ rest ih => simp [u64ListAppend, U64List.toL, ih]; omega

private theorem readSysCircuitsN_extra : ∀ (n : Nat) (s : ByteList),
    (readSysCircuitsN s n).ok ≠ 0 →
    (∀ c ∈ (readSysCircuitsN s n).val.toL, CircuitWf c ∧ c.stage2Width < 2 ^ 18) ∧
      (readSysCircuitsN s n).limbs.toL.length = 7 * n
  | 0, s, _ => ⟨fun _ h => by simp [readSysCircuitsN, SysCircuitList.toL] at h,
      by simp [readSysCircuitsN, U64List.toL]⟩
  | n + 1, s, h => by
    simp only [readSysCircuitsN] at h ⊢
    by_cases hrc : (readSysCircuit s).ok = 0
    · simp [hrc] at h
    · simp only [hrc, beq_iff_eq, ↓reduceIte] at h ⊢
      obtain ⟨hwf, hs2, hlim⟩ := readSysCircuit_extra hrc
      obtain ⟨ih1, ih2⟩ := readSysCircuitsN_extra n (readSysCircuit s).rest h
      refine ⟨fun c hc => ?_, ?_⟩
      · simp only [SysCircuitList.toL, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨hwf, hs2⟩
        · exact ih1 c hc
      · rw [u64ListAppend_toL_len, hlim, ih2]; omega

private theorem readOptCommit_len {s : ByteList} (h : (readOptCommit s).ok ≠ 0) :
    (digestsL (optCommitCap (readOptCommit s).val)).length ≤ 1 := by
  unfold readOptCommit at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  all_goals try (simp at h; done)
  · simp [optCommitCap, digestsL]
  · simp only [readVkCapN] at h ⊢
    split_ifs at h ⊢
    · simp at h
    · simp [optCommitCap, digestsL]

private theorem readSysParams_limbs_le {s : ByteList} (h : (readSysParams s).ok ≠ 0) :
    (readSysParams s).limbs.toL.length ≤ 8 := by
  unfold readSysParams at h ⊢
  dsimp only at h ⊢
  set r0 := readU16Limb s
  set r1 := readU16Limb r0.rest
  set r2 := readU16Limb r1.rest
  set r3 := readU16Limb r2.rest
  set r4 := readU16Limb r3.rest
  set r5 := readU16Limb r4.rest
  set r6 := readU16Limb r5.rest
  set r7 := readU16LE r6.rest
  set pinOk := if r7.val < 2 then 1 else 0
  by_cases hok : (r0.ok * r1.ok * r2.ok * r3.ok * r4.ok * r5.ok * r6.ok * r7.ok * pinOk == 0) = true
  · simp [hok] at h
  · simp only [hok, Bool.false_eq_true, ↓reduceIte]
    unfold pinningSeedLimbs
    split_ifs <;> simp [U64List.toL]

private theorem trailerShapeOk_of_trailerOk {oc : OptCommit} {cs : SysCircuitList} {is : OptIdxList}
    (h : trailerOk oc cs is ≠ 0) : trailerShapeOk cs is = 1 := by
  have hbit : ∀ (cs : SysCircuitList) (is : OptIdxList),
      trailerShapeOk cs is = 0 ∨ trailerShapeOk cs is = 1 := by
    intro cs; induction cs with
    | nil => intro is; cases is <;> simp [trailerShapeOk]
    | cons c rest ih =>
      intro is; cases is with
      | nil => simp [trailerShapeOk]
      | cons i irest =>
        cases i <;> simp only [trailerShapeOk] <;> split_ifs
        · exact ih irest
        · exact .inl rfl
        · exact .inl rfl
        · exact ih irest
  cases oc with
  | noCommit =>
    simp only [trailerOk] at h
    exact (hbit cs is).resolve_left h
  | someCommit _ =>
    simp only [trailerOk] at h
    split_ifs at h
    · simp at h
    · exact (hbit cs is).resolve_left h

/-- **Extra invariants of a key accepted by `StarkWire.readSystem`**: `SysOk`, `OodKeyOk`,
stage-2 widths `< 2^18`, bounded transcript limbs (`< 2^20`), and `≤ 1` preprocessed cap digest. -/
theorem readSystem_extra_ok {kb : ByteList} (hok : (readSystem kb).ok = 1) :
    let S := (readSystem kb).val
    SysOk S ∧ OodKeyOk S.circuits S.prepIndices ∧
      (∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18) ∧
      S.transcriptLimbs.toL.length < 2 ^ 20 ∧
      (digestsL (optCommitCap S.prepCommit)).length ≤ 1 := by
  have hSok := sysOk_of_readSystem hok
  refine ⟨hSok, ?_⟩
  revert hok
  unfold readSystem
  dsimp only
  split_ifs with h1 h2 h3
  · simp
  · simp
  · split <;> simp
  · split
    · simp
    · intro _
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Nat.mul_eq_zero, not_or] at h1 h2 h3
      have hP : (readSysParams (readDigest (readU16LE (readU16LE (readU16LE kb).rest).rest).rest).rest).ok ≠ 0 :=
        h1.1.1.1.1.1.2
      have hC := h2.1.1
      have hO := h2.1.2
      obtain ⟨hCe, hClim⟩ := readSysCircuitsN_extra _ _ hC
      have hTr := trailerShapeOk_of_trailerOk h3.1.1.1.1.1
      have hPlim := readSysParams_limbs_le hP
      have hCap := readOptCommit_len hO
      have hNlt := readU16Limb_val_lt (readSysParams (readDigest (readU16LE (readU16LE (readU16LE kb).rest).rest).rest).rest).rest
      refine ⟨oodKeyOk_of_trailer _ _ (fun c hc => (hCe c hc).1) hTr,
        fun c hc => (hCe c hc).2, ?_, hCap⟩
      dsimp only
      rw [u64ListAppend_toL_len]
      simp only [U64List.toL, List.length_cons, hClim]
      omega

/-! ## `ClosurePairsBoundsLeaf` -/

private theorem assertClosurePairs_bounds_le : ∀ (M : BatchMessageList) (prevW prevB : U64Bytes)
    (count : Nat), count ≤ 65536 → assertClosurePairs M prevW prevB count ≠ 0 →
    (messagesL M).length + 2 * count ≤ 2 ^ 17 ∧ ∀ m ∈ messagesL M, m.args.toL.length = 3
  | .nil, _, _, count, hc, _ => ⟨by simp [messagesL]; omega, fun _ hm => by simp [messagesL] at hm⟩
  | .cons pull rest1, prevW, prevB, count, _, h => by
    unfold assertClosurePairs at h
    dsimp only at h
    split_ifs at h with hge
    · simp at h
    · cases rest1 with
      | nil => simp at h
      | cons push rest =>
        dsimp only at h
        split_ifs at h
        · simp at h
        · cases ha : pull.args with
          | nil => simp [ha] at h
          | cons pc p1 =>
            cases p1 with
            | nil => simp [ha] at h
            | cons pw p2 =>
              cases p2 with
              | nil => simp [ha] at h
              | cons pa p3 =>
                cases p3 with
                | cons _ _ => simp [ha] at h
                | nil =>
                  cases hb : push.args with
                  | nil => simp [ha, hb] at h
                  | cons qc q1 =>
                    cases q1 with
                    | nil => simp [ha, hb] at h
                    | cons qw q2 =>
                      cases q2 with
                      | nil => simp [ha, hb] at h
                      | cons qb q3 =>
                        cases q3 with
                        | cons _ _ => simp [ha, hb] at h
                        | nil =>
                          simp only [ha, hb] at h
                          split_ifs at h
                          all_goals first
                            | (simp at h; done)
                            | (obtain ⟨ih1, ih2⟩ := assertClosurePairs_bounds_le rest pw qb (count + 1) (by omega) h
                               refine ⟨by simp [messagesL]; omega, fun m hm => ?_⟩
                               simp only [messagesL, List.mem_cons] at hm
                               rcases hm with rfl | rfl | hm
                               · simp [ha, U64List.toL]
                               · simp [hb, U64List.toL]
                               · exact ih2 m hm)

/-- Discharges `BatchOk.ClosurePairsBoundsLeaf`. -/
theorem closurePairsBoundsLeaf_closed : ClosurePairsBoundsLeaf := by
  intro M h
  have ⟨h1, h2⟩ := assertClosurePairs_bounds_le M u64Zero u64Zero 0 (by omega) h
  exact ⟨by omega, h2⟩

/-! ## Header bounds from `batchRowsOk` -/

private theorem shardRowsCheck_bounds : ∀ (ws active lds : NatList),
    (shardRowsCheck ws active lds).fst = 1 →
    active.toL.length = ws.toL.length ∧ lds.toL.length ≤ ws.toL.length ∧
      ∀ b ∈ lds.toL, b ≤ 32
  | .nil, active, lds, h => by
    cases active <;> cases lds <;> simp [shardRowsCheck, NatList.toL] at h ⊢
  | .cons w wrest, active, lds, h => by
    cases active with
    | nil => simp [shardRowsCheck] at h
    | cons b arest =>
      simp only [shardRowsCheck] at h
      split_ifs at h
      · obtain ⟨h1, h2, h3⟩ := shardRowsCheck_bounds wrest arest lds h
        exact ⟨by simp [NatList.toL, h1], by simp [NatList.toL]; omega, h3⟩
      · cases lds with
        | nil => simp at h
        | cons ld lrest =>
          dsimp only at h
          split_ifs at h with hld
          obtain ⟨h1, h2, h3⟩ := shardRowsCheck_bounds wrest arest lrest h
          refine ⟨by simp [NatList.toL, h1], by simp [NatList.toL]; omega, fun x hx => ?_⟩
          simp only [NatList.toL, List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact h3 x hx

theorem batchRowsOk_header_bounds : ∀ (ws : NatList) (H : ShardHeaderList) (acc : Nat),
    batchRowsOk ws H acc = 1 →
    ∀ hd ∈ headersL H, hd.active.toL.length = ws.toL.length ∧
      hd.logDegrees.toL.length ≤ ws.toL.length ∧ ∀ b ∈ hd.logDegrees.toL, b ≤ 32
  | _, .nil, _, _, _, hm => by simp [headersL] at hm
  | ws, .cons hd rest, acc, h, hd', hm => by
    simp only [batchRowsOk] at h
    split_ifs at h with hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    simp only [headersL, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact shardRowsCheck_bounds ws hd'.active hd'.logDegrees hok.1
    · exact batchRowsOk_header_bounds ws rest _ h hd' hm

/-! ## Claims total bounds & `assertSameClaims` -/

/-- Total words bound for a claim list: fewer than `2^32` claims, each `< 2^32` words, and
sum of `1 + c.toL.length` at most `W`. -/
def ClaimsTotalOk (cl : U64ListList) (W : Nat) : Prop :=
  cl.toL.length < 2 ^ 32 ∧ (∀ c ∈ cl.toL, c.toL.length < 2 ^ 32) ∧
    (cl.toL.map (fun c => 1 + c.toL.length)).sum ≤ W

theorem ClaimsTotalOk.toShort {cl : U64ListList} {W : Nat} (h : ClaimsTotalOk cl W) :
    ClaimsShort cl := ⟨h.1, h.2.1⟩

private theorem assertSameLimbs_len : ∀ a b : U64List,
    assertSameLimbs a b = 1 → a.toL.length = b.toL.length
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => by simp [assertSameLimbs] at h
  | .cons _ _, .nil, h => by simp [assertSameLimbs] at h
  | .cons x ra, .cons y rb, h => by
    simp only [assertSameLimbs] at h
    split_ifs at h
    · simp [U64List.toL, assertSameLimbs_len ra rb h]

private theorem assertSameClaims_lengths : ∀ a b : U64ListList,
    assertSameClaims a b = 1 →
    List.Forall₂ (fun x y : U64List => x.toL.length = y.toL.length) a.toL b.toL
  | .nil, .nil, _ => .nil
  | .nil, .cons _ _, h => by simp [assertSameClaims] at h
  | .cons _ _, .nil, h => by simp [assertSameClaims] at h
  | .cons x ra, .cons y rb, h => by
    simp only [assertSameClaims] at h
    split_ifs at h with hx
    · exact .cons (assertSameLimbs_len x y (beq_iff_eq.mp hx)) (assertSameClaims_lengths ra rb h)

theorem claimsTotalOk_of_same {a b : U64ListList} {W : Nat}
    (hsame : assertSameClaims a b = 1) (hb : ClaimsTotalOk b W) : ClaimsTotalOk a W := by
  have hfa := assertSameClaims_lengths a b hsame
  have hlen : a.toL.length = b.toL.length := hfa.length_eq
  have hmem : ∀ c ∈ a.toL, c.toL.length < 2 ^ 32 := by
    intro c hc
    obtain ⟨c', hc', heq⟩ := forall₂_left hfa hc
    rw [heq]; exact hb.2.1 c' hc'
  have hsum : (a.toL.map (fun c => 1 + c.toL.length)).sum =
      (b.toL.map (fun c => 1 + c.toL.length)).sum := by
    generalize a.toL = la at hfa
    generalize b.toL = lb at hfa
    induction hfa with
    | nil => rfl
    | cons hab _ ih => simp [hab, ih]
  have hb1 := hb.1
  have hb2 := hb.2.2
  exact ⟨by omega, hmem, by omega⟩

private theorem sum_map_flatMap_nat {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem header_claimsOk_of_batch {H : ShardHeaderList} {W : Nat}
    (h : ClaimsTotalOk (batchClaims H) W) :
    (∀ hd ∈ headersL H, ClaimsOk hd.claims) ∧
      ((headersL H).map fun hd => (hd.claims.toL.map fun c => 1 + c.toL.length).sum).sum ≤ W := by
  have hsub : ∀ hd ∈ headersL H, ∀ c ∈ hd.claims.toL, c ∈ (batchClaims H).toL := by
    intro hd hhd c hc
    rw [batchClaims_toL]
    exact List.mem_flatMap.mpr ⟨hd, hhd, hc⟩
  refine ⟨fun hd hhd => ⟨?_, fun c hc => h.2.1 c (hsub hd hhd c hc)⟩, ?_⟩
  · have hle := length_le_flatMap (f := fun hd : ShardHeader => hd.claims.toL) hhd
    rw [← batchClaims_toL] at hle
    have h1 := h.1
    omega
  · have heq : ((headersL H).map fun hd => (hd.claims.toL.map fun c => 1 + c.toL.length).sum).sum =
        ((batchClaims H).toL.map fun c => 1 + c.toL.length).sum := by
      rw [batchClaims_toL, sum_map_flatMap_nat]
    rw [heq]; exact h.2.2

private theorem readU64LE_len {s : ByteList} (h : (readU64LE s).ok ≠ 0) :
    byteListLen s = 8 + byteListLen (readU64LE s).rest := by
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [readU64LE] at h
  · simp [readU64LE] at h
  · simp [readU64LE] at h
  · simp [readU64LE] at h
  · simp [readU64LE] at h
  · simp [readU64LE] at h
  · simp [readU64LE] at h
  · simp [readU64LE] at h
  · simp only [readU64LE] at h ⊢
    split_ifs at h ⊢
    · simp only [byteListLen]; omega
    · exact (h rfl).elim

private theorem readCanonicalU64VecN_val_len : ∀ (n : Nat) (s : ByteList),
    (readCanonicalU64VecN s n).ok = 1 →
    (readCanonicalU64VecN s n).val.toL.length = n ∧
      byteListLen s = 8 * n + byteListLen (readCanonicalU64VecN s n).rest
  | 0, s, _ => by simp [readCanonicalU64VecN, U64List.toL]
  | n + 1, s, h => by
    simp only [readCanonicalU64VecN] at h ⊢
    split_ifs at h ⊢ with h1
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
    obtain ⟨ih1, ih2⟩ := readCanonicalU64VecN_val_len n (readU64LE s).rest h
    have h8 := readU64LE_len h1.1
    refine ⟨by simp [U64List.toL, ih1], by dsimp only; omega⟩

private theorem byteListLen_ofBytes' : ∀ l : List UInt8,
    byteListLen (WireBridge.ofBytes l) = l.length
  | [] => rfl
  | _ :: r => by simp [WireBridge.ofBytes, byteListLen_ofBytes' r]; omega

private theorem readCanonicalU64VecN_ok01' : ∀ (n : Nat) (s : ByteList),
    (readCanonicalU64VecN s n).ok = 0 ∨ (readCanonicalU64VecN s n).ok = 1
  | 0, _ => .inr rfl
  | n + 1, s => by
    simp only [readCanonicalU64VecN]
    split_ifs
    · exact .inl rfl
    · exact readCanonicalU64VecN_ok01' n (readU64LE s).rest

private theorem readClaimsNLax_total : ∀ (n : Nat) (l : List UInt8),
    (Refine.SysDes.readClaimsNLax (WireBridge.ofBytes l) n).ok = 1 →
    (Refine.SysDes.readClaimsNLax (WireBridge.ofBytes l) n).val.toL.length = n ∧
      8 * ((Refine.SysDes.readClaimsNLax (WireBridge.ofBytes l) n).val.toL.map
        (fun c => 1 + c.toL.length)).sum +
        byteListLen (Refine.SysDes.readClaimsNLax (WireBridge.ofBytes l) n).rest = l.length
  | 0, l, _ => by
    simp [Refine.SysDes.readClaimsNLax, U64ListList.toL, byteListLen_ofBytes']
  | n + 1, l, h => by
    simp only [Refine.SysDes.readClaimsNLax] at h ⊢
    by_cases hm : ((Refine.SysDes.readCountLax (WireBridge.ofBytes l)).ok == 0) = true
    · simp [hm] at h
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hm1 : (Refine.SysDes.readCountLax (WireBridge.ofBytes l)).ok = 1 :=
        (Refine.SysDes.readCountLax_ok01 (WireBridge.ofBytes l)).resolve_left (by simpa using hm)
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, l1, rfl, -, hc⟩ := Refine.SysDes.readCountLax_ok_inv hm1
      simp only [hc] at h ⊢
      by_cases hv : ((readCanonicalU64VecN (WireBridge.ofBytes l1)
          (WireBridge.u64Val (Refine.SysDes.wordOf b0 b1 b2 b3 b4 b5 b6 b7))).ok == 0) = true
      · simp [hv] at h
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hv1 : (readCanonicalU64VecN (WireBridge.ofBytes l1)
            (WireBridge.u64Val (Refine.SysDes.wordOf b0 b1 b2 b3 b4 b5 b6 b7))).ok = 1 :=
          (readCanonicalU64VecN_ok01' _ _).resolve_left (by simpa using hv)
        obtain ⟨l2, hr2, hl2⟩ := Refine.SysDes.readCanonicalU64VecN_len _ l1 hv1
        obtain ⟨hvl, hlen1⟩ := readCanonicalU64VecN_val_len _ (WireBridge.ofBytes l1) hv1
        simp only [hr2] at h ⊢
        obtain ⟨ih1, ih2⟩ := readClaimsNLax_total n l2 h
        have hbl1 : byteListLen (WireBridge.ofBytes l1) = l1.length := byteListLen_ofBytes' l1
        have hbl2 : byteListLen (WireBridge.ofBytes l2) = l2.length := byteListLen_ofBytes' l2
        rw [hr2, hbl1, hbl2] at hlen1
        refine ⟨by simp [U64ListList.toL, ih1], ?_⟩
        simp only [U64ListList.toL, List.map_cons, List.sum_cons, List.length_cons, hvl]
        omega

/-- A claims byte stream of `< 2 ^ 35` bytes accepted by `readClaimsLax` with no trailing bytes
satisfies `ClaimsTotalOk` with total bound `2 ^ 32`. -/
theorem claimsTotalOk_of_readClaimsLax {l : List UInt8}
    (hok : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes l)).ok = 1)
    (hnil : (Refine.SysDes.readClaimsLax (WireBridge.ofBytes l)).rest = .nil)
    (hlen : l.length < 2 ^ 35) :
    ClaimsTotalOk (Refine.SysDes.readClaimsLax (WireBridge.ofBytes l)).val (2 ^ 32) := by
  simp only [Refine.SysDes.readClaimsLax] at hok hnil ⊢
  by_cases hm : ((Refine.SysDes.readCountLax (WireBridge.ofBytes l)).ok == 0) = true
  · simp [hm] at hok
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hok hnil ⊢
    have hm1 : (Refine.SysDes.readCountLax (WireBridge.ofBytes l)).ok = 1 :=
      (Refine.SysDes.readCountLax_ok01 (WireBridge.ofBytes l)).resolve_left (by simpa using hm)
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, l1, rfl, -, hc⟩ := Refine.SysDes.readCountLax_ok_inv hm1
    simp only [hc] at hok hnil ⊢
    obtain ⟨hn, hsum⟩ := readClaimsNLax_total _ l1 hok
    have hsumLt : ((Refine.SysDes.readClaimsNLax (WireBridge.ofBytes l1)
        (WireBridge.u64Val (Refine.SysDes.wordOf b0 b1 b2 b3 b4 b5 b6 b7))).val.toL.map
        (fun c => 1 + c.toL.length)).sum < 2 ^ 32 := by
      simp only [List.length_cons] at hlen; omega
    have hEach : ∀ (xs : List U64List),
        xs.length ≤ (xs.map (fun c => 1 + c.toL.length)).sum ∧
          ((xs.map (fun c => 1 + c.toL.length)).sum < 2 ^ 32 →
            ∀ c ∈ xs, c.toL.length < 2 ^ 32) := by
      intro xs
      induction xs with
      | nil => exact ⟨by simp, fun _ _ h => by simp at h⟩
      | cons c rest ih =>
        refine ⟨by simp only [List.length_cons, List.map_cons, List.sum_cons]; have := ih.1; omega,
          fun hs x hx => ?_⟩
        simp only [List.map_cons, List.sum_cons] at hs
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact ih.2 (by omega) x hx
    obtain ⟨hle, hmem⟩ := hEach _
    exact ⟨by omega, hmem hsumLt, by omega⟩

/-! ## Transcript buffer bounds: `BatchInputOk`, `PinsInputOk`, and `hPinsSmall` -/

private theorem byteListLen_u64ListOnto : ∀ (xs : U64List) (t : ByteList),
    byteListLen (u64ListOnto xs t) = 8 * xs.toL.length + byteListLen t
  | .nil, t => by simp [u64ListOnto, U64List.toL]
  | .cons w rest, t => by
    simp only [u64ListOnto, U64List.toL, List.length_cons, byteListLen_u64ListOnto rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

private theorem byteListLen_natBytesOnto : ∀ (xs : NatList) (t : ByteList),
    byteListLen (logDegreesOnto xs t) = 8 * xs.toL.length + byteListLen t
  | .nil, t => by simp [logDegreesOnto, NatList.toL]
  | .cons _ rest, t => by
    simp only [logDegreesOnto, NatList.toL, List.length_cons, byteListLen_natBytesOnto rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

private theorem byteListLen_activeOnto : ∀ (xs : NatList) (t : ByteList),
    byteListLen (activeOnto xs t) = 8 * xs.toL.length + byteListLen t
  | .nil, t => by simp [activeOnto, NatList.toL]
  | .cons _ rest, t => by
    simp only [activeOnto, NatList.toL, List.length_cons, byteListLen_activeOnto rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

private theorem byteListLen_claimsOntoEach : ∀ (cl : U64ListList) (t : ByteList),
    byteListLen (claimsOntoEach cl t) =
      8 * (cl.toL.map (fun c => 1 + c.toL.length)).sum + byteListLen t
  | .nil, t => by simp [claimsOntoEach, U64ListList.toL]
  | .cons c rest, t => by
    simp only [claimsOntoEach, U64ListList.toL, List.map_cons, List.sum_cons,
      countOnto, CompressWrapSpec.byteListLen_u64BytesOnto, byteListLen_u64ListOnto,
      byteListLen_claimsOntoEach rest]
    omega

private theorem byteListLen_claimsOnto (cl : U64ListList) (t : ByteList) :
    byteListLen (claimsOnto cl t) =
      8 + 8 * (cl.toL.map (fun c => 1 + c.toL.length)).sum + byteListLen t := by
  simp only [claimsOnto, countOnto, CompressWrapSpec.byteListLen_u64BytesOnto,
    byteListLen_claimsOntoEach]
  omega

private theorem byteListLen_capOnto_le : ∀ (cap : DigestBytesList) (t : ByteList),
    byteListLen (capOnto cap t) ≤ 32 * (digestsL cap).length + byteListLen t
  | .nil, t => by simp [capOnto, digestsL]
  | .cons d rest, t => by
    cases rest with
    | nil =>
      simp only [capOnto, digestBytesOnto, digestsL, List.length_singleton,
        CompressWrapSpec.byteListLen_u64BytesOnto]
      omega
    | cons _ _ =>
      simp only [capOnto, digestBytesOnto, digestsL, List.length_cons,
        CompressWrapSpec.byteListLen_u64BytesOnto]
      omega

private theorem byteListLen_headerOnto_le {hd : ShardHeader} {t : ByteList}
    (ha : hd.active.toL.length < 2 ^ 16) (hl : hd.logDegrees.toL.length < 2 ^ 16)
    (hc : (digestsL hd.stage1).length = 1) :
    byteListLen (headerOnto hd t) ≤
      2 ^ 21 + 8 * (hd.claims.toL.map (fun c => 1 + c.toL.length)).sum + byteListLen t := by
  unfold headerOnto
  have hcap : byteListLen (capOnto hd.stage1
      (countOnto (natListLen hd.logDegrees) (logDegreesOnto hd.logDegrees (claimsOnto hd.claims t)))) ≤
      32 + byteListLen (countOnto (natListLen hd.logDegrees) (logDegreesOnto hd.logDegrees (claimsOnto hd.claims t))) := by
    have := byteListLen_capOnto_le hd.stage1
      (countOnto (natListLen hd.logDegrees) (logDegreesOnto hd.logDegrees (claimsOnto hd.claims t)))
    omega
  rw [byteListLen_activeOnto]
  simp only [countOnto, CompressWrapSpec.byteListLen_u64BytesOnto, byteListLen_natBytesOnto,
    byteListLen_claimsOnto] at hcap ⊢
  omega

private theorem byteListLen_headersOnto_le : ∀ (H : ShardHeaderList) (t : ByteList),
    (∀ hd ∈ headersL H, hd.active.toL.length < 2 ^ 16 ∧ hd.logDegrees.toL.length < 2 ^ 16 ∧
      (digestsL hd.stage1).length = 1) →
    byteListLen (headersOnto H t) ≤
      2 ^ 21 * (headersL H).length +
      8 * ((headersL H).map fun hd => (hd.claims.toL.map fun c => 1 + c.toL.length).sum).sum +
      byteListLen t
  | .nil, t, _ => by simp [headersOnto, headersL]
  | .cons hd rest, t, hall => by
    have hhd := hall hd (by simp [headersL])
    have hrest := byteListLen_headersOnto_le rest t (fun x hx => hall x (by simp [headersL, hx]))
    have h1 := byteListLen_headerOnto_le (t := headersOnto rest t) hhd.1 hhd.2.1 hhd.2.2
    simp only [headersOnto, headersL, List.length_cons, List.map_cons, List.sum_cons]
    have hmul : 2 ^ 21 * ((headersL rest).length + 1) = 2 ^ 21 + 2 ^ 21 * (headersL rest).length := by ring
    omega

private theorem byteListLen_messagesOntoEach_le : ∀ (M : BatchMessageList) (t : ByteList),
    (∀ m ∈ messagesL M, m.args.toL.length = 3) →
    byteListLen (messagesOntoEach M t) = 40 * (messagesL M).length + byteListLen t
  | .nil, t, _ => by simp [messagesOntoEach, messagesL]
  | .cons m rest, t, hm => by
    have hm0 := hm m (by simp [messagesL])
    have hrest := byteListLen_messagesOntoEach_le rest t (fun x hx => hm x (by simp [messagesL, hx]))
    simp only [messagesOntoEach, messagesL, List.length_cons, countOnto,
      CompressWrapSpec.byteListLen_u64BytesOnto, byteListLen_u64ListOnto, hm0, hrest]
    omega

/-- Discharges `Refine.Transcript.BatchInputOk` from `readSystem` + batch bounds + claims bound. -/
theorem batchInputOk_of_bounds {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList}
    (hTl : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCap : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hHlen : (headersL H).length ≤ 65536)
    (hH : ∀ hd ∈ headersL H, hd.active.toL.length < 2 ^ 16 ∧ hd.logDegrees.toL.length < 2 ^ 16 ∧
      (digestsL hd.stage1).length = 1)
    (hCl : ClaimsTotalOk (batchClaims H) (2 ^ 32))
    (hM : (messagesL M).length ≤ 2 ^ 17 ∧ ∀ m ∈ messagesL M, m.args.toL.length = 3) :
    Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M := by
  unfold Refine.Transcript.BatchInputOk Refine.Transcript.batchPreamble
  have hv6 : ∀ t, byteListLen (v6SeedTagOnto t) = 14 + byteListLen t := by
    intro t; simp [v6SeedTagOnto, byteListLen]; omega
  rw [hv6, byteListLen_u64ListOnto]
  have h1 := byteListLen_capOnto_le (optCommitCap S.prepCommit)
    (countOnto (shardHeaderListLen H) (headersOnto H (messagesOnto M .nil)))
  have h2 := byteListLen_headersOnto_le H (messagesOnto M .nil) hH
  have h3 : byteListLen (messagesOnto M .nil) = 8 + 40 * (messagesL M).length := by
    simp only [messagesOnto, countOnto, CompressWrapSpec.byteListLen_u64BytesOnto,
      byteListLen_messagesOntoEach_le M .nil hM.2, byteListLen]
    omega
  have h4 := (header_claimsOk_of_batch hCl).2
  have hcnt : byteListLen (countOnto (shardHeaderListLen H) (headersOnto H (messagesOnto M .nil))) =
      8 + byteListLen (headersOnto H (messagesOnto M .nil)) := by
    simp [countOnto]
  have hmul : 2 ^ 21 * (headersL H).length ≤ 2 ^ 21 * 65536 := Nat.mul_le_mul_left _ hHlen
  omega

private theorem roundBounded_of_pinsOk {S : SysKey} {H : ShardHeaderList} {N : OpenedRound}
    (hSok : SysOk S) (hHlen : (headersL H).length ≤ 65536)
    (hpo : pinsOk S.circuits S.prepIndices H N = 1) :
    RoundBounded 65536 (2 ^ 16) (2 ^ 17) N ∧
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
  obtain ⟨hlen, hall⟩ := pinsOk_accept S.circuits S.prepIndices H N hpo
  have hC := hSok.2.2.2.2.2.2.2.2.1
  have hAll : ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
    intro pins hpins
    rw [← roundL_toL] at hpins
    obtain ⟨hd, -, hsp⟩ := hall pins hpins
    obtain ⟨hrows, hrow⟩ := shardPinsOk_accept S.circuits S.prepIndices hd.active pins hsp
    refine ⟨by rw [← extssL_toL]; omega, fun row hrowMem => ?_⟩
    rw [← extssL_toL] at hrowMem
    obtain ⟨c, hcm, o, heq⟩ := hrow row hrowMem
    have hw := hSok.widths c hcm
    rw [heq]; unfold pinnedWidth; split <;> omega
  refine ⟨⟨by rw [← roundL_toL]; omega, fun pins hpins => ?_⟩, hAll⟩
  obtain ⟨h1, h2⟩ := hAll pins hpins
  exact ⟨by omega, fun row hr => by have := h2 row hr; omega⟩

private theorem byteListLen_extRowOnto' : ∀ (row : ExtGlList) (tail : ByteList),
    byteListLen (extRowOnto row tail) = 24 * extGlListLen row + byteListLen tail
  | .nil, tail => by simp [extRowOnto, extGlListLen]
  | .cons e rest, tail => by
    simp only [extRowOnto, extGlListLen, byteListLen_extRowOnto' rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

private theorem byteListLen_pointsOnto_le' : ∀ (m : ExtGlListList) (tail : ByteList) {W : Nat},
    (∀ row ∈ m.toL, extGlListLen row ≤ W) →
    byteListLen (pointsOnto m tail) ≤ 24 * m.toL.length * W + byteListLen tail
  | .nil, tail, _, _ => by simp [pointsOnto, ExtGlListList.toL]
  | .cons r rest, tail, W, hw => by
    simp only [pointsOnto, ExtGlListList.toL, List.length_cons, byteListLen_extRowOnto']
    have h1 := hw r (by simp [ExtGlListList.toL])
    have h2 := byteListLen_pointsOnto_le' rest tail (fun x hx => hw x (by simp [ExtGlListList.toL, hx]))
    have h3 : 24 * extGlListLen r ≤ 24 * W := Nat.mul_le_mul_left 24 h1
    have h4 : 24 * (rest.toL.length + 1) * W = 24 * W + 24 * rest.toL.length * W := by ring
    omega

private theorem byteListLen_roundOnto_le' : ∀ (r : OpenedRound) (tail : ByteList) {M R W : Nat},
    RoundBounded M R W r →
    byteListLen (roundOnto r tail) ≤ 24 * M * R * W + byteListLen tail
  | .nil, tail, _, _, _, _ => by simp [roundOnto]
  | .cons m rest, tail, M, R, W, ⟨hM, hB⟩ => by
    cases M with
    | zero => simp [OpenedRound.toL] at hM
    | succ M' =>
      simp only [roundOnto]
      have hmB := hB m (by simp [OpenedRound.toL])
      have hrestB : RoundBounded M' R W rest :=
        ⟨by simp [OpenedRound.toL] at hM; omega, fun x hx => hB x (by simp [OpenedRound.toL, hx])⟩
      have h1 := byteListLen_pointsOnto_le' m (roundOnto rest tail) hmB.2
      have h2 := byteListLen_roundOnto_le' rest tail hrestB
      have h3 : 24 * m.toL.length * W ≤ 24 * R * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul_left 24 hmB.1)
      have h4 : 24 * (M' + 1) * R * W = 24 * R * W + 24 * M' * R * W := by ring
      omega

/-- Discharges `PinsInputOk` and the per-shard pinning bounds from `pinsOk = 1`. -/
theorem pinsInputOk_of_pinsOk {S : SysKey} {H : ShardHeaderList} {N : OpenedRound}
    (hSok : SysOk S) (hHlen : (headersL H).length ≤ 65536)
    (hpo : pinsOk S.circuits S.prepIndices H N = 1) :
    Refine.Transcript.PinsInputOk N ∧
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
  obtain ⟨hRB, hAll⟩ := roundBounded_of_pinsOk hSok hHlen hpo
  refine ⟨?_, hAll⟩
  unfold Refine.Transcript.PinsInputOk
  have hlen := byteListLen_roundOnto_le' N .nil hRB
  simp only [byteListLen, Nat.add_zero] at hlen
  omega

/-! ## `ShardBoundsLeafF`: every accepted shard has all lists `< 2 ^ 32` -/

private theorem frontierLeaves_len : ∀ (idxs : BitListList) (rows : U64List3) (lhs : NatList)
    (lm : Nat), (frontierLeaves idxs rows lhs lm).ok = 1 →
    frontierLen (frontierLeaves idxs rows lhs lm).nodes = bitListListLen idxs
  | .nil, rows, _, _, h => by cases rows <;> simp [frontierLeaves, frontierLen, bitListListLen] at h ⊢
  | .cons b irest, rows, lhs, lm, h => by
    cases rows with
    | nil => simp [frontierLeaves] at h
    | cons r rrest =>
      simp only [frontierLeaves] at h ⊢
      split_ifs at h with hd
      · simp only [Bool.and_eq_true, beq_iff_eq] at hd
        simp [frontierLen, bitListListLen, frontierLeaves_len irest rrest lhs lm hd.2]

private theorem frontierSplit_len : ∀ xs : FrontierList,
    frontierLen (frontierSplit xs).left + frontierLen (frontierSplit xs).right = frontierLen xs
  | .nil => rfl
  | .cons _ .nil => by simp [frontierSplit, frontierLen]
  | .cons _ (.cons _ tail) => by
    have := frontierSplit_len tail
    simp only [frontierSplit, frontierLen]
    omega

private theorem frontierMergeFuel_len : ∀ (fuel : Nat) (xs ys : FrontierList),
    frontierLen (frontierMergeFuel fuel xs ys).nodes ≤ frontierLen xs + frontierLen ys
  | 0, xs, ys => by simp [frontierMergeFuel]
  | fuel + 1, .nil, ys => by simp [frontierMergeFuel, frontierLen]
  | fuel + 1, .cons x xrest, .nil => by simp [frontierMergeFuel, frontierLen]
  | fuel + 1, .cons x xrest, .cons y yrest => by
    unfold frontierMergeFuel
    by_cases hlt : x.idx < y.idx
    · simp only [hlt, ↓reduceIte, frontierLen]
      have := frontierMergeFuel_len fuel xrest (.cons y yrest)
      simp only [frontierLen] at this; omega
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (x.idx == y.idx) = true
      · simp only [heq, ↓reduceIte, frontierLen]
        have := frontierMergeFuel_len fuel xrest yrest
        omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, frontierLen]
        have := frontierMergeFuel_len fuel (.cons x xrest) yrest
        simp only [frontierLen] at this; omega

private theorem frontierSortFuel_len : ∀ (fuel : Nat) (xs : FrontierList),
    frontierLen (frontierSortFuel fuel xs).nodes ≤ frontierLen xs
  | 0, xs => by simp [frontierSortFuel]
  | fuel + 1, .nil => by simp [frontierSortFuel]
  | fuel + 1, .cons x .nil => by simp [frontierSortFuel]
  | fuel + 1, .cons x (.cons y rest) => by
    simp only [frontierSortFuel]
    have hm := frontierMergeFuel_len
      (frontierLen (frontierSortFuel fuel (frontierSplit (.cons x (.cons y rest))).left).nodes +
        frontierLen (frontierSortFuel fuel (frontierSplit (.cons x (.cons y rest))).right).nodes + 1)
      (frontierSortFuel fuel (frontierSplit (.cons x (.cons y rest))).left).nodes
      (frontierSortFuel fuel (frontierSplit (.cons x (.cons y rest))).right).nodes
    have hl := frontierSortFuel_len fuel (frontierSplit (.cons x (.cons y rest))).left
    have hr := frontierSortFuel_len fuel (frontierSplit (.cons x (.cons y rest))).right
    have hs := frontierSplit_len (.cons x (.cons y rest))
    omega

private theorem flattenRowsChecked_ok01 (rows : U64ListList) :
    (flattenRowsChecked rows).ok = 0 ∨ (flattenRowsChecked rows).ok = 1 := by
  cases rows with
  | nil => exact .inr rfl
  | cons _ _ => simp only [flattenRowsChecked]; split_ifs <;> simp

private theorem injectMaybe_ok01 (rows : U64ListList) (lhs : NatList) (lh : Nat) (d : DigestBytes) :
    (injectMaybe rows lhs lh d).ok = 0 ∨ (injectMaybe rows lhs lh d).ok = 1 := by
  unfold injectMaybe
  split_ifs
  · exact .inr rfl
  · dsimp only; unfold leafHashAt v6MerkleLeafHashChecked
    exact flattenRowsChecked_ok01 _

private theorem frontierLevelFuel_ok01 : ∀ (fuel : Nat) (nd : FrontierList)
    (pr : DigestBytesList) (lh : NatList) (nl : Nat),
    (frontierLevelFuel fuel nd pr lh nl).ok = 0 ∨ (frontierLevelFuel fuel nd pr lh nl).ok = 1
  | 0, _, _, _, _ => .inl rfl
  | fuel + 1, .nil, _, _, _ => .inr rfl
  | fuel + 1, .cons a rs, pr, lh, nl => by
    cases ha : a.bits with
    | nil => simp [frontierLevelFuel, ha]
    | cons abit ap =>
      cases rs with
      | nil =>
        cases pr with
        | nil => simp [frontierLevelFuel, ha]
        | cons sib prest =>
          simp only [frontierLevelFuel, ha]
          exact injectMaybe_ok01 a.rows lh nl (compressOrdered abit a.digest sib)
      | cons b br =>
        cases hb : b.bits with
        | nil => simp [frontierLevelFuel, ha, hb]
        | cons bbit bp =>
          simp only [frontierLevelFuel, ha, hb]
          by_cases hpar : (bitsToNum ap == bitsToNum bp) = true
          · simp only [hpar, ↓reduceIte]; split_ifs <;> simp
          · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
            cases pr with
            | nil => exact .inl rfl
            | cons sib prest => dsimp only; split_ifs <;> simp

private theorem frontierLevelFuel_bounds : ∀ (fuel : Nat) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat),
    (frontierLevelFuel fuel nodes proof lhs nextLh).ok = 1 →
    frontierLen (frontierLevelFuel fuel nodes proof lhs nextLh).nodes ≤ frontierLen nodes ∧
      digestBytesListLen proof ≤
        frontierLen nodes + digestBytesListLen (frontierLevelFuel fuel nodes proof lhs nextLh).proof
  | 0, _, _, _, _, h => by simp [frontierLevelFuel] at h
  | fuel + 1, .nil, proof, _, _, _ => by simp [frontierLevelFuel, frontierLen]
  | fuel + 1, .cons a rest, proof, lhs, nextLh, h => by
    cases hb : a.bits with
    | nil => simp [frontierLevelFuel, hb] at h
    | cons abit ap =>
      cases rest with
      | nil =>
        cases proof with
        | nil => simp [frontierLevelFuel, hb] at h
        | cons sib prest =>
          simp only [frontierLevelFuel, hb, frontierLen, digestBytesListLen] at h ⊢
          omega
      | cons b brest =>
        cases hbb : b.bits with
        | nil => simp [frontierLevelFuel, hb, hbb] at h
        | cons bbit bp =>
          simp only [frontierLevelFuel, hb, hbb] at h ⊢
          by_cases hpar : (bitsToNum ap == bitsToNum bp) = true
          · simp only [hpar, ↓reduceIte] at h ⊢
            split_ifs at h with hok
            · simp only [Bool.and_eq_true, beq_iff_eq] at hok
              obtain ⟨ih1, ih2⟩ := frontierLevelFuel_bounds fuel brest proof lhs nextLh hok.2
              simp only [frontierLen] at ih1 ⊢
              omega
          · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases proof with
            | nil => simp at h
            | cons sib prest =>
              dsimp only at h ⊢
              split_ifs at h with hok
              · simp only [Bool.and_eq_true, beq_iff_eq] at hok
                obtain ⟨ih1, ih2⟩ := frontierLevelFuel_bounds fuel (.cons b brest) prest lhs nextLh hok.2
                simp only [frontierLen, digestBytesListLen] at ih1 ih2 ⊢
                omega

private theorem frontierFold_bounds : ∀ (levels : Nat) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList),
    (frontierFold nodes proof lhs levels).ok = 1 →
    digestBytesListLen proof ≤
      levels * frontierLen nodes + digestBytesListLen (frontierFold nodes proof lhs levels).proof
  | 0, nodes, proof, _, _ => by simp [frontierFold]
  | levels + 1, nodes, proof, lhs, h => by
    simp only [frontierFold] at h ⊢
    by_cases hs : (frontierLevelFuel (frontierLen nodes + 1) nodes proof lhs levels).ok = 0
    · simp [hs] at h
    · have hs1 : (frontierLevelFuel (frontierLen nodes + 1) nodes proof lhs levels).ok = 1 :=
        (frontierLevelFuel_ok01 _ _ _ _ _).resolve_left hs
      simp only [hs, beq_iff_eq, ↓reduceIte] at h ⊢
      obtain ⟨hnd, hpr⟩ := frontierLevelFuel_bounds _ nodes proof lhs levels hs1
      have ih := frontierFold_bounds levels _ _ lhs h
      have hmul : levels * frontierLen (frontierLevelFuel (frontierLen nodes + 1) nodes proof lhs levels).nodes ≤
          levels * frontierLen nodes := Nat.mul_le_mul_left levels hnd
      have hadd : (levels + 1) * frontierLen nodes = frontierLen nodes + levels * frontierLen nodes := by ring
      omega

private theorem mmcsVerifyMulti_ok01 (cap : DigestBytesList) (rs : U64List3) (lh : NatList)
    (is : BitListList) (pr : DigestBytesList) (lm : Nat) :
    mmcsVerifyMulti cap rs lh is pr lm = 0 ∨ mmcsVerifyMulti cap rs lh is pr lm = 1 := by
  unfold mmcsVerifyMulti; dsimp only
  split_ifs <;> try exact .inl rfl
  cases (frontierFold _ pr lh lm).proof <;> try exact .inl rfl
  cases (frontierFold _ pr lh lm).nodes with
  | nil => exact .inl rfl
  | cons rt nm =>
    cases nm <;> try exact .inl rfl
    dsimp only
    split_ifs
    · exact .inl rfl
    · cases cap with
      | nil => exact .inl rfl
      | cons e cr =>
        cases cr <;> try exact .inl rfl
        dsimp only; unfold digestBytesEq; split_ifs <;> simp

private theorem mmcsVerifyMulti_proof_len {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (h : mmcsVerifyMulti cap rows lhs indices proof logMax = 1) :
    u64List3Len rows = bitListListLen indices ∧
      digestBytesListLen proof ≤ logMax * bitListListLen indices := by
  unfold mmcsVerifyMulti at h
  dsimp only at h
  split_ifs at h with hlen hlv hso hfo
  simp only [bne_iff_ne, not_not] at hlen
  have hlv1 : (frontierLeaves indices rows lhs logMax).ok = 1 := by
    have h01 : ∀ (is : BitListList) (rs : U64List3) (lh : NatList) (lm : Nat),
        (frontierLeaves is rs lh lm).ok = 0 ∨ (frontierLeaves is rs lh lm).ok = 1 := by
      intro is; induction is with
      | nil => intro rs _ _; cases rs <;> simp [frontierLeaves]
      | cons _ ir _ =>
        intro rs lh lm; cases rs with
        | nil => exact .inl rfl
        | cons _ _ => simp only [frontierLeaves]; split_ifs <;> simp
    exact (h01 _ _ _ _).resolve_left (by simpa using hlv)
  have hfo1 : (frontierFold (frontierSortFuel (frontierLen (frontierLeaves indices rows lhs logMax).nodes + 2)
      (frontierLeaves indices rows lhs logMax).nodes).nodes proof lhs logMax).ok = 1 := by
    have h01 : ∀ (lv : Nat) (nd : FrontierList) (pr : DigestBytesList) (lh : NatList),
        (frontierFold nd pr lh lv).ok = 0 ∨ (frontierFold nd pr lh lv).ok = 1 := by
      intro lv; induction lv with
      | zero => intro _ _ _; exact .inr rfl
      | succ lv ih =>
        intro nd pr lh; simp only [frontierFold]
        split_ifs
        · exact .inl rfl
        · exact ih _ _ _
    exact (h01 _ _ _ _).resolve_left (by simpa using hfo)
  have hnil : (frontierFold (frontierSortFuel (frontierLen (frontierLeaves indices rows lhs logMax).nodes + 2)
      (frontierLeaves indices rows lhs logMax).nodes).nodes proof lhs logMax).proof = .nil := by
    cases heq : (frontierFold _ proof lhs logMax).proof with
    | nil => rfl
    | cons _ _ => simp [heq] at h
  have h1 := frontierFold_bounds logMax _ proof lhs hfo1
  rw [hnil, digestBytesListLen] at h1
  have h2 := frontierSortFuel_len (frontierLen (frontierLeaves indices rows lhs logMax).nodes + 2)
    (frontierLeaves indices rows lhs logMax).nodes
  have h3 := frontierLeaves_len indices rows lhs logMax hlv1
  have h4 := Nat.mul_le_mul_left logMax (h2.trans (le_of_eq h3))
  exact ⟨hlen, by omega⟩

private theorem sampleQueryIndices_len : ∀ (st : ChallengerState) (n lg : Nat),
    bitListListLen (sampleQueryIndices st n lg) = n
  | _, 0, _ => rfl
  | st, n + 1, lg => by
    simp [sampleQueryIndices, bitListListLen, sampleQueryIndices_len _ n lg]; omega

private theorem dropIndexBits_len : ∀ (idxs : BitListList) (n : Nat),
    bitListListLen (dropIndexBits idxs n) = bitListListLen idxs
  | .nil, _ => rfl
  | .cons _ rest, n => by simp [dropIndexBits, bitListListLen, dropIndexBits_len rest n]

private theorem verifyCommitMulti_bounds : ∀ (steps : CommitPhaseMultiStepList)
    (comms : MerkleCapList) (allRows : U64List3) (indices : BitListList)
    (logCur maxLogArity : Nat),
    verifyCommitMulti steps comms allRows indices logCur maxLogArity = 1 →
    commitStepListLen steps ≤ logCur ∧
      ∀ st ∈ stepsL steps,
        st.logArity ≤ maxLogArity ∧
        extGlListListLen st.siblingValues = bitListListLen indices ∧
        digestBytesListLen st.openingProof ≤ logCur * bitListListLen indices
  | .nil, comms, _, _, _, _, h => by
    cases comms with
    | nil => exact ⟨by simp [commitStepListLen], fun _ hm => by simp [stepsL] at hm⟩
    | cons _ _ => simp [verifyCommitMulti] at h
  | .cons st srest, comms, allRows, indices, logCur, maxLogArity, h => by
    cases comms with
    | nil => simp [verifyCommitMulti] at h
    | cons c crest =>
      simp only [verifyCommitMulti] at h
      split_ifs at h with h1 h2 h3 h4
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h1
      simp only [bne_iff_ne, not_not] at h2
      have h41 : mmcsVerifyMulti c (peelRoundRows allRows).roundRows (.cons (logCur - st.logArity) .nil)
          (dropIndexBits indices st.logArity) st.openingProof (logCur - st.logArity) = 1 :=
        (mmcsVerifyMulti_ok01 _ _ _ _ _ _).resolve_left (by simpa using h4)
      obtain ⟨-, hpr⟩ := mmcsVerifyMulti_proof_len h41
      rw [dropIndexBits_len] at hpr
      have hmul : (logCur - st.logArity) * bitListListLen indices ≤ logCur * bitListListLen indices :=
        Nat.mul_le_mul_right _ (by omega)
      obtain ⟨ih1, ih2⟩ := verifyCommitMulti_bounds srest crest (peelRoundRows allRows).remRows
        (dropIndexBits indices st.logArity) (logCur - st.logArity) maxLogArity h
      rw [dropIndexBits_len] at ih2
      refine ⟨by simp [commitStepListLen]; omega, fun st' hm => ?_⟩
      simp only [stepsL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨by omega, h2, le_trans hpr hmul⟩
      · obtain ⟨a, b, c⟩ := ih2 st' hm
        have hmul2 : (logCur - st.logArity) * bitListListLen indices ≤ logCur * bitListListLen indices :=
          Nat.mul_le_mul_right _ (by omega)
        exact ⟨a, b, le_trans c hmul2⟩

private theorem reconEvals2_sibs_len {b0 : Nat} {f : ExtGl} {sibs : ExtGlList}
    (h : (reconEvals2 b0 f sibs).ok ≠ 0) : extGlListLen sibs ≤ 1 := by
  cases sibs with
  | nil => simp [reconEvals2] at h
  | cons _ r =>
    cases r with
    | nil => simp [extGlListLen]
    | cons _ _ => simp [reconEvals2] at h

private theorem reconEvals4_sibs_len {b0 : Nat} {f : ExtGl} {sibs : ExtGlList}
    (h : (reconEvals4 b0 f sibs).ok ≠ 0) : extGlListLen sibs ≤ 3 := by
  cases sibs with | nil => simp [reconEvals4] at h | cons _ r1 =>
  cases r1 with | nil => simp [reconEvals4] at h | cons _ r2 =>
  cases r2 with | nil => simp [reconEvals4] at h | cons _ r3 =>
  cases r3 with
  | nil => simp [extGlListLen]
  | cons _ _ => simp [reconEvals4] at h

private theorem reconEvals8_sibs_len {b0 : Nat} {f : ExtGl} {sibs : ExtGlList}
    (h : (reconEvals8 b0 f sibs).ok ≠ 0) : extGlListLen sibs ≤ 7 := by
  cases sibs with | nil => simp [reconEvals8] at h | cons _ r1 =>
  cases r1 with | nil => simp [reconEvals8] at h | cons _ r2 =>
  cases r2 with | nil => simp [reconEvals8] at h | cons _ r3 =>
  cases r3 with | nil => simp [reconEvals8] at h | cons _ r4 =>
  cases r4 with | nil => simp [reconEvals8] at h | cons _ r5 =>
  cases r5 with | nil => simp [reconEvals8] at h | cons _ r6 =>
  cases r6 with | nil => simp [reconEvals8] at h | cons _ r7 =>
  cases r7 with
  | nil => simp [extGlListLen]
  | cons _ _ => simp [reconEvals8] at h

private theorem verifyQueryMulti_sibs_len : ∀ (openings : ExtGlListList) (folded : ExtGl)
    (betas : ExtGlList) (arities : NatList) (domIdx : BitList) (logCur : Nat)
    (roRest : RollBucketList) (logFinal maxLogArity : Nat),
    (verifyQueryMulti folded betas openings arities domIdx logCur roRest logFinal maxLogArity).ok ≠ 0 →
    ∀ sib ∈ openings.toL, extGlListLen sib ≤ 7
  | .nil, _, _, _, _, _, _, _, _, _, _, hm => by simp [ExtGlListList.toL] at hm
  | .cons sib opRest, folded, betas, arities, domIdx, logCur, roRest, logFinal, maxLogArity, h, s, hm => by
    cases betas with | nil => simp [verifyQueryMulti] at h | cons beta betaRest =>
    cases arities with | nil => simp [verifyQueryMulti] at h | cons la laRest =>
    unfold verifyQueryMulti at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    · simp at h
    · cases domIdx with | nil => simp at h | cons b0 idRest =>
      dsimp only at h
      split_ifs at h with hev
      · simp at h
      · have hs1 := reconEvals2_sibs_len (by simpa using hev)
        have ih := verifyQueryMulti_sibs_len opRest _ betaRest laRest idRest _ _ logFinal maxLogArity h
        simp only [ExtGlListList.toL, List.mem_cons] at hm
        rcases hm with rfl | hm; omega; exact ih s hm
    · cases domIdx with | nil => simp at h | cons b0 r1 =>
      cases r1 with | nil => simp at h | cons b1 idRest =>
      dsimp only at h
      split_ifs at h with hev
      · simp at h
      · have hs1 := reconEvals4_sibs_len (by simpa using hev)
        have ih := verifyQueryMulti_sibs_len opRest _ betaRest laRest idRest _ _ logFinal maxLogArity h
        simp only [ExtGlListList.toL, List.mem_cons] at hm
        rcases hm with rfl | hm; omega; exact ih s hm
    · cases domIdx with | nil => simp at h | cons b0 r1 =>
      cases r1 with | nil => simp at h | cons b1 r2 =>
      cases r2 with | nil => simp at h | cons b2 idRest =>
      dsimp only at h
      split_ifs at h with hev
      · simp at h
      · have hs1 := reconEvals8_sibs_len (by simpa using hev)
        have ih := verifyQueryMulti_sibs_len opRest _ betaRest laRest idRest _ _ logFinal maxLogArity h
        simp only [ExtGlListList.toL, List.mem_cons] at hm
        rcases hm with rfl | hm; omega; exact ih s hm
    · simp at h

private theorem bucketUpdate1pt_len_ne : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz ws : ExtGlList}, (bucketUpdate1pt bs lh px pz ws).ok ≠ 0 →
    u64ListLen px = extGlListLen pz
  | .nil, _, _, _, _, h => by simp [bucketUpdate1pt] at h
  | .cons b rest, lh, px, pz, ws, h => by
    unfold bucketUpdate1pt at h
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        simp only [how] at h
        by_cases hne : (u64ListLen px != extGlListLen pz) = true
        · simp [hne] at h
        · simpa using hne
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact bucketUpdate1pt_len_ne h

private theorem bucketUpdate2pt_len_ne : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz0 pz1 ws : ExtGlList}, (bucketUpdate2pt bs lh px pz0 pz1 ws).ok ≠ 0 →
    u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, h => by simp [bucketUpdate2pt] at h
  | .cons b rest, lh, px, pz0, pz1, ws, h => by
    unfold bucketUpdate2pt at h
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons w1 ow2 =>
          simp only [how] at h
          by_cases hne : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1) = true
          · simp [hne] at h
          · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne
            exact hne.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact bucketUpdate2pt_len_ne h

private theorem bucketUpdate3pt_len_ne : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz0 pz1 pz2 ws : ExtGlList}, (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok ≠ 0 →
    u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, _, h => by simp [bucketUpdate3pt] at h
  | .cons b rest, lh, px, pz0, pz1, pz2, ws, h => by
    unfold bucketUpdate3pt at h
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons w1 ow2 =>
          cases ow2 with
          | nil => simp [how] at h
          | cons w2 ow3 =>
            simp only [how] at h
            by_cases hne : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1 ||
                u64ListLen px != extGlListLen pz2) = true
            · simp [hne] at h
            · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne
              exact hne.1.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact bucketUpdate3pt_len_ne h

private theorem openBatch2pt_u64_bound : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList) (W : Nat),
    (∀ m ∈ opened.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W) →
    (openBatch2pt bs lb lds rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, _, rows, opened, _, _, _, h => by
    cases rows <;> cases opened <;> simp [openBatch2pt, U64ListList.toL] at h ⊢
  | .cons ld rest, bs, lb, rows, opened, ws, W, hW, h => by
    cases rows with | nil => simp [openBatch2pt] at h | cons r br =>
    cases opened with | nil => simp [openBatch2pt] at h | cons m op =>
    cases m with | nil => simp [openBatch2pt] at h | cons z0 m1 =>
    cases m1 with | nil => simp [openBatch2pt] at h | cons z1 m2 =>
    cases m2 with | cons _ _ => simp [openBatch2pt] at h | nil =>
    simp only [openBatch2pt] at h
    by_cases hu : ((bucketUpdate2pt bs (ld + lb) r z0 z1 ws).ok == 0) = true
    · simp [hu] at h
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      have hw0 : extGlListLen z0 ≤ W :=
        hW (.cons z0 (.cons z1 .nil)) (by simp [OpenedRound.toL]) z0 (by simp [ExtGlListList.toL])
      have hlen : u64ListLen r = extGlListLen z0 :=
        bucketUpdate2pt_len_ne (by simpa using hu)
      obtain ⟨ih1, ih2⟩ := openBatch2pt_u64_bound rest _ lb br op ws W
        (fun x hx => hW x (by simp [OpenedRound.toL, hx])) h
      refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun x hx => ?_⟩
      simp only [U64ListList.toL, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [← ProofDes.u64ListLen_eq]; omega
      · exact ih2 x hx

private theorem openBatch3pt_u64_bound : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList) (W : Nat),
    (∀ m ∈ opened.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W) →
    (openBatch3pt bs lb lds rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, _, rows, opened, _, _, _, h => by
    cases rows <;> cases opened <;> simp [openBatch3pt, U64ListList.toL] at h ⊢
  | .cons ld rest, bs, lb, rows, opened, ws, W, hW, h => by
    cases rows with | nil => simp [openBatch3pt] at h | cons r br =>
    cases opened with | nil => simp [openBatch3pt] at h | cons m op =>
    cases m with | nil => simp [openBatch3pt] at h | cons z0 m1 =>
    cases m1 with | nil => simp [openBatch3pt] at h | cons z1 m2 =>
    cases m2 with | nil => simp [openBatch3pt] at h | cons z2 m3 =>
    cases m3 with | cons _ _ => simp [openBatch3pt] at h | nil =>
    simp only [openBatch3pt] at h
    by_cases hu : ((bucketUpdate3pt bs (ld + lb) r z0 z1 z2 ws).ok == 0) = true
    · simp [hu] at h
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      have hw0 : extGlListLen z0 ≤ W :=
        hW (.cons z0 (.cons z1 (.cons z2 .nil))) (by simp [OpenedRound.toL]) z0 (by simp [ExtGlListList.toL])
      have hlen : u64ListLen r = extGlListLen z0 :=
        bucketUpdate3pt_len_ne (by simpa using hu)
      obtain ⟨ih1, ih2⟩ := openBatch3pt_u64_bound rest _ lb br op ws W
        (fun x hx => hW x (by simp [OpenedRound.toL, hx])) h
      refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun x hx => ?_⟩
      simp only [U64ListList.toL, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [← ProofDes.u64ListLen_eq]; omega
      · exact ih2 x hx

private theorem openQuotient_u64_bound : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList) (W : Nat),
    (∀ m ∈ opened.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W) →
    (openQuotient bs lb lds rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, _, rows, opened, _, _, _, h => by
    cases rows <;> cases opened <;> simp [openQuotient, U64ListList.toL] at h ⊢
  | .cons ld rest, bs, lb, rows, opened, ws, W, hW, h => by
    cases rows with | nil => simp [openQuotient] at h | cons r br =>
    cases opened with | nil => simp [openQuotient] at h | cons m op =>
    cases m with | nil => simp [openQuotient] at h | cons z0 m1 =>
    cases m1 with | cons _ _ => simp [openQuotient] at h | nil =>
    simp only [openQuotient] at h
    by_cases hu : ((bucketUpdate1pt bs (ld + lb) r z0 ws).ok == 0) = true
    · simp [hu] at h
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
      have hw0 : extGlListLen z0 ≤ W :=
        hW (.cons z0 .nil) (by simp [OpenedRound.toL]) z0 (by simp [ExtGlListList.toL])
      have hlen : u64ListLen r = extGlListLen z0 :=
        bucketUpdate1pt_len_ne (by simpa using hu)
      obtain ⟨ih1, ih2⟩ := openQuotient_u64_bound rest _ lb br op ws W
        (fun x hx => hW x (by simp [OpenedRound.toL, hx])) h
      refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun x hx => ?_⟩
      simp only [U64ListList.toL, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [← ProofDes.u64ListLen_eq]; omega
      · exact ih2 x hx

private theorem openPrep_u64_bound : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (pis : OptIdxList) (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList) (W : Nat),
    (∀ m ∈ opened.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W) →
    (openPrep bs lb lds pis rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, _, pis, rows, opened, _, _, _, h => by
    cases pis <;> cases rows <;> cases opened <;> simp [openPrep, U64ListList.toL] at h ⊢
  | .cons ld rest, bs, lb, pis, rows, opened, ws, W, hW, h => by
    cases pis with | nil => simp [openPrep] at h | cons pi pirest =>
    cases pi with
    | noIdx =>
      obtain ⟨ih1, ih2⟩ := openPrep_u64_bound rest bs lb pirest rows opened ws W hW h
      exact ⟨by simp [NatList.toL]; omega, ih2⟩
    | someIdx _ =>
      cases rows with | nil => simp [openPrep] at h | cons r br =>
      cases opened with | nil => simp [openPrep] at h | cons m op =>
      cases m with | nil => simp [openPrep] at h | cons z0 m1 =>
      cases m1 with | nil => simp [openPrep] at h | cons z1 m2 =>
      cases m2 with | cons _ _ => simp [openPrep] at h | nil =>
      simp only [openPrep] at h
      by_cases hu : ((bucketUpdate2pt bs (ld + lb) r z0 z1 ws).ok == 0) = true
      · simp [hu] at h
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        have hw0 : extGlListLen z0 ≤ W :=
          hW (.cons z0 (.cons z1 .nil)) (by simp [OpenedRound.toL]) z0 (by simp [ExtGlListList.toL])
        have hlen : u64ListLen r = extGlListLen z0 :=
          bucketUpdate2pt_len_ne (by simpa using hu)
        obtain ⟨ih1, ih2⟩ := openPrep_u64_bound rest _ lb pirest br op ws W
          (fun x hx => hW x (by simp [OpenedRound.toL, hx])) h
        refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun x hx => ?_⟩
        simp only [U64ListList.toL, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [← ProofDes.u64ListLen_eq]; omega
        · exact ih2 x hx

private theorem openPrep3pt_u64_bound : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (pis : OptIdxList) (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList) (W : Nat),
    (∀ m ∈ opened.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W) →
    (openPrep3pt bs lb lds pis rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, _, pis, rows, opened, _, _, _, h => by
    cases pis <;> cases rows <;> cases opened <;> simp [openPrep3pt, U64ListList.toL] at h ⊢
  | .cons ld rest, bs, lb, pis, rows, opened, ws, W, hW, h => by
    cases pis with | nil => simp [openPrep3pt] at h | cons pi pirest =>
    cases pi with
    | noIdx =>
      obtain ⟨ih1, ih2⟩ := openPrep3pt_u64_bound rest bs lb pirest rows opened ws W hW h
      exact ⟨by simp [NatList.toL]; omega, ih2⟩
    | someIdx _ =>
      cases rows with | nil => simp [openPrep3pt] at h | cons r br =>
      cases opened with | nil => simp [openPrep3pt] at h | cons m op =>
      cases m with | nil => simp [openPrep3pt] at h | cons z0 m1 =>
      cases m1 with | nil => simp [openPrep3pt] at h | cons z1 m2 =>
      cases m2 with | nil => simp [openPrep3pt] at h | cons z2 m3 =>
      cases m3 with | cons _ _ => simp [openPrep3pt] at h | nil =>
      simp only [openPrep3pt] at h
      by_cases hu : ((bucketUpdate3pt bs (ld + lb) r z0 z1 z2 ws).ok == 0) = true
      · simp [hu] at h
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        have hw0 : extGlListLen z0 ≤ W :=
          hW (.cons z0 (.cons z1 (.cons z2 .nil))) (by simp [OpenedRound.toL]) z0 (by simp [ExtGlListList.toL])
        have hlen : u64ListLen r = extGlListLen z0 :=
          bucketUpdate3pt_len_ne (by simpa using hu)
        obtain ⟨ih1, ih2⟩ := openPrep3pt_u64_bound rest _ lb pirest br op ws W
          (fun x hx => hW x (by simp [OpenedRound.toL, hx])) h
        refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun x hx => ?_⟩
        simp only [U64ListList.toL, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [← ProofDes.u64ListLen_eq]; omega
        · exact ih2 x hx

private theorem peelStepSibs_rem_len : ∀ (ss : OpenedRound) {n : Nat},
    (peelStepSibs ss).ok ≠ 0 →
    (∀ m ∈ ss.toL, m.toL.length = n + 1) →
    ∀ m ∈ (peelStepSibs ss).rem.toL, m.toL.length = n
  | .nil, _, _, _, _, hm => by simp [peelStepSibs, OpenedRound.toL] at hm
  | .cons sb srs, n, hpeel, hlen, m, hm => by
    cases sb with
    | nil => simp [peelStepSibs] at hpeel
    | cons qs sbRest =>
      simp only [peelStepSibs, OpenedRound.toL, List.mem_cons] at hpeel hm
      rcases hm with rfl | hm
      · have h0 := hlen (.cons qs m) (by simp [OpenedRound.toL])
        simp only [ExtGlListList.toL, List.length_cons] at h0; omega
      · exact peelStepSibs_rem_len srs hpeel (fun x hx => hlen x (by simp [OpenedRound.toL, hx])) m hm

private theorem verifyOneQuery_u64_and_sibs {idxB : BitList} {r1 r2 rq rp : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {s1 s2 qO : OpenedRound} {po : PreprocessedOpt} {pis : OptIdxList} {lds : NatList}
    {zeta z0 : ExtGl} {lb lg lf mla pin W : Nat} {betas fp : ExtGlList}
    (hW1 : ∀ m ∈ s1.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W)
    (hW2 : ∀ m ∈ s2.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W)
    (hWq : ∀ m ∈ qO.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W)
    (hWp : ∀ rd, po = .somePreprocessed rd → ∀ m ∈ rd.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W)
    (hq1 : (verifyOneQuery idxB r1 r2 rq rp qSibs arities initBuckets
      heightInfos colWs s1 s2 qO po pis lds zeta lb lg lf mla betas fp pin z0).ok ≠ 0) :
    (r1.toL.length ≤ lds.toL.length ∧ ∀ r ∈ r1.toL, r.toL.length ≤ W) ∧
    (r2.toL.length ≤ lds.toL.length ∧ ∀ r ∈ r2.toL, r.toL.length ≤ W) ∧
    (rq.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rq.toL, r.toL.length ≤ W) ∧
    (∀ rd, po = .somePreprocessed rd →
      rp.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rp.toL, r.toL.length ≤ W) ∧
    (∀ sib ∈ qSibs.toL, extGlListLen sib ≤ 7) := by
  unfold verifyOneQuery at hq1
  dsimp only at hq1
  set b1 := if pin == 1 then openBatch3pt initBuckets lb lds r1 s1 colWs
    else openBatch2pt initBuckets lb lds r1 s1 colWs
  by_cases hb1 : (b1.ok == 0) = true; · simp [hb1] at hq1
  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hq1
  set b2 := openBatch2pt b1.buckets lb lds r2 s2 colWs
  by_cases hb2 : (b2.ok == 0) = true; · simp [hb2] at hq1
  simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hq1
  set b3 := openQuotient b2.buckets lb lds rq qO colWs
  by_cases hb3 : (b3.ok == 0) = true; · simp [hb3] at hq1
  simp only [hb3, Bool.false_eq_true, ↓reduceIte] at hq1
  set b4 := openPrepBatch b3.buckets rp po pis lds lb colWs pin
  by_cases hb4 : (b4.ok == 0) = true; · simp [hb4] at hq1
  simp only [hb4, Bool.false_eq_true, ↓reduceIte] at hq1
  set fin := finalizeBuckets b4.buckets heightInfos idxB lg lb zeta pin z0
  by_cases hfin : (fin.ok == 0) = true; · simp [hfin] at hq1
  simp only [hfin, Bool.false_eq_true, ↓reduceIte] at hq1
  have hR1 : r1.toL.length ≤ lds.toL.length ∧ ∀ r ∈ r1.toL, r.toL.length ≤ W := by
    have hb1' : b1.ok ≠ 0 := by simpa using hb1
    by_cases hp1 : pin = 1
    · simp only [b1, hp1, beq_self_eq_true, ↓reduceIte] at hb1'
      exact openBatch3pt_u64_bound lds initBuckets lb r1 s1 colWs W hW1 hb1'
    · simp only [b1, show (pin == 1) = false from beq_false_of_ne hp1, Bool.false_eq_true, ↓reduceIte] at hb1'
      exact openBatch2pt_u64_bound lds initBuckets lb r1 s1 colWs W hW1 hb1'
  have hR2 := openBatch2pt_u64_bound lds b1.buckets lb r2 s2 colWs W hW2 (by simpa [b2] using hb2)
  have hRq := openQuotient_u64_bound lds b2.buckets lb rq qO colWs W hWq (by simpa [b3] using hb3)
  have hRp : ∀ rd, po = .somePreprocessed rd →
      rp.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rp.toL, r.toL.length ≤ W := by
    intro rd hrd
    have hb4' : b4.ok ≠ 0 := by simpa using hb4
    simp only [b4, hrd, openPrepBatch] at hb4'
    split_ifs at hb4'
    · exact openPrep3pt_u64_bound lds b3.buckets lb pis rp rd colWs W (hWp rd hrd) hb4'
    · exact openPrep_u64_bound lds b3.buckets lb pis rp rd colWs W (hWp rd hrd) hb4'
  have hQsib : ∀ sib ∈ qSibs.toL, extGlListLen sib ≤ 7 := by
    cases hrb : fin.rollBuckets with
    | nil => simp [hrb] at hq1
    | cons b0 roRest =>
      simp only [hrb] at hq1
      by_cases hbh : (b0.height != lg) = true; · simp [hbh] at hq1
      simp only [hbh, Bool.false_eq_true, ↓reduceIte] at hq1
      set vq := verifyQueryMulti b0.ro betas qSibs arities idxB lg roRest lf mla
      by_cases hvq : (vq.ok == 0) = true; · simp [hvq] at hq1
      exact verifyQueryMulti_sibs_len _ _ _ _ _ _ _ _ _ (by simpa [vq] using hvq)
  exact ⟨hR1, hR2, hRq, hRp, hQsib⟩

private theorem peelStepSibs_mem : ∀ (ss : OpenedRound), (peelStepSibs ss).ok ≠ 0 →
    ∀ m ∈ ss.toL, ∀ r ∈ m.toL,
      r ∈ (peelStepSibs ss).qSibs.toL ∨ ∃ m' ∈ (peelStepSibs ss).rem.toL, r ∈ m'.toL
  | .nil, _, _, hm => by simp [OpenedRound.toL] at hm
  | .cons sibs rest, h, m, hm => by
    cases sibs with
    | nil => simp [peelStepSibs] at h
    | cons qs sibsRest =>
      simp only [peelStepSibs] at h ⊢
      have ih := peelStepSibs_mem rest h
      simp only [OpenedRound.toL, List.mem_cons] at hm
      intro r hr
      rcases hm with rfl | hm
      · simp only [ExtGlListList.toL, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact .inl (by simp [ExtGlListList.toL])
        · exact .inr ⟨sibsRest, by simp [OpenedRound.toL], hr⟩
      · rcases ih m hm r hr with h1 | ⟨m', hm', hr'⟩
        · exact .inl (by simp [ExtGlListList.toL, h1])
        · exact .inr ⟨m', by simp [OpenedRound.toL, hm'], hr'⟩

private theorem queryLoop_u64_and_sibs : ∀ (indices : BitListList) (s1r s2r qr pr : U64List3)
    (stepSibs : OpenedRound) (arities : NatList) (initBuckets : BucketList)
    (heightInfos : HeightInfoList) (colWs : ExtGlList)
    (s1 s2 qO : OpenedRound) (po : PreprocessedOpt) (pis : OptIdxList) (lds : NatList)
    (zeta z0 : ExtGl) (lb lg lf mla pin W : Nat) (betas fp : ExtGlList),
    (∀ m ∈ s1.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W) →
    (∀ m ∈ s2.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W) →
    (∀ m ∈ qO.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W) →
    (∀ rd, po = .somePreprocessed rd → ∀ m ∈ rd.toL, ∀ r ∈ m.toL, extGlListLen r ≤ W) →
    (∀ m ∈ stepSibs.toL, m.toL.length = bitListListLen indices) →
    (queryLoop indices s1r s2r qr pr stepSibs arities initBuckets heightInfos colWs s1 s2 qO
      po pis lds zeta lb lg lf mla betas fp pin z0).ok ≠ 0 →
    (∀ q ∈ u64sssL s1r, q.toL.length ≤ lds.toL.length ∧ ∀ r ∈ q.toL, r.toL.length ≤ W) ∧
    (∀ q ∈ u64sssL s2r, q.toL.length ≤ lds.toL.length ∧ ∀ r ∈ q.toL, r.toL.length ≤ W) ∧
    (∀ q ∈ u64sssL qr, q.toL.length ≤ lds.toL.length ∧ ∀ r ∈ q.toL, r.toL.length ≤ W) ∧
    (∀ rd, po = .somePreprocessed rd →
      ∀ q ∈ u64sssL pr, q.toL.length ≤ lds.toL.length ∧ ∀ r ∈ q.toL, r.toL.length ≤ W) ∧
    (∀ m ∈ stepSibs.toL, ∀ sib ∈ m.toL, extGlListLen sib ≤ 7)
  | .nil, s1r, s2r, qr, pr, stepSibs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hSlen, h => by
    cases s1r <;> cases s2r <;> cases qr <;> cases pr <;>
      try (simp [queryLoop] at h; done)
    refine ⟨fun _ hm => by simp [u64sssL] at hm, fun _ hm => by simp [u64sssL] at hm,
      fun _ hm => by simp [u64sssL] at hm, fun _ _ _ hm => by simp [u64sssL] at hm, fun m hm sib hs => ?_⟩
    have h0 := hSlen m hm
    simp only [bitListListLen] at h0
    have hnil : m.toL = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil] at hs; simp at hs
  | .cons idxB irest, s1r, s2r, qr, pr, stepSibs, arities, initBuckets, heightInfos, colWs,
      s1, s2, qO, po, pis, lds, zeta, z0, lb, lg, lf, mla, pin, W, betas, fp,
      hW1, hW2, hWq, hWp, hSlen, h => by
    cases s1r with | nil => simp [queryLoop] at h | cons r1 s1rest =>
    cases s2r with | nil => simp [queryLoop] at h | cons r2 s2rest =>
    cases qr with | nil => simp [queryLoop] at h | cons rq qrest =>
    simp only [queryLoop] at h
    have hps_step : ∀ (rp : U64ListList) (prest : U64List3),
        (match po with
          | .noPreprocessed => rp = .nil ∧ prest = pr
          | .somePreprocessed _ => pr = .cons rp prest) →
        (peelStepSibs stepSibs).ok ≠ 0 →
        (verifyOneQuery idxB r1 r2 rq rp (peelStepSibs stepSibs).qSibs arities initBuckets
          heightInfos colWs s1 s2 qO po pis lds zeta lb lg lf mla betas fp pin z0).ok ≠ 0 →
        (queryLoop irest s1rest s2rest qrest prest (peelStepSibs stepSibs).rem arities initBuckets
          heightInfos colWs s1 s2 qO po pis lds zeta lb lg lf mla betas fp pin z0).ok ≠ 0 →
        (∀ q ∈ u64sssL (.cons r1 s1rest), q.toL.length ≤ lds.toL.length ∧ ∀ r ∈ q.toL, r.toL.length ≤ W) ∧
        (∀ q ∈ u64sssL (.cons r2 s2rest), q.toL.length ≤ lds.toL.length ∧ ∀ r ∈ q.toL, r.toL.length ≤ W) ∧
        (∀ q ∈ u64sssL (.cons rq qrest), q.toL.length ≤ lds.toL.length ∧ ∀ r ∈ q.toL, r.toL.length ≤ W) ∧
        (∀ rd, po = .somePreprocessed rd →
          ∀ q ∈ u64sssL pr, q.toL.length ≤ lds.toL.length ∧ ∀ r ∈ q.toL, r.toL.length ≤ W) ∧
        (∀ m ∈ stepSibs.toL, ∀ sib ∈ m.toL, extGlListLen sib ≤ 7) := by
      intro rp prest hpoE hpeel hq1 htail
      have hRemLen : ∀ m ∈ (peelStepSibs stepSibs).rem.toL, m.toL.length = bitListListLen irest :=
        peelStepSibs_rem_len stepSibs hpeel
          (fun m hm => by have := hSlen m hm; simp only [bitListListLen] at this; omega)
      obtain ⟨t1, t2, tq, tp, tsib⟩ := queryLoop_u64_and_sibs irest s1rest s2rest qrest prest
        (peelStepSibs stepSibs).rem arities initBuckets heightInfos colWs s1 s2 qO po pis lds
        zeta z0 lb lg lf mla pin W betas fp hW1 hW2 hWq hWp hRemLen htail
      obtain ⟨hR1, hR2, hRq, hRp, hQsib⟩ := verifyOneQuery_u64_and_sibs hW1 hW2 hWq hWp hq1
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun rd hrd q hq => ?_, fun m hm sib hs => ?_⟩
      · simp only [u64sssL, List.mem_cons] at hq; rcases hq with rfl | hq; exact hR1; exact t1 q hq
      · simp only [u64sssL, List.mem_cons] at hq; rcases hq with rfl | hq; exact hR2; exact t2 q hq
      · simp only [u64sssL, List.mem_cons] at hq; rcases hq with rfl | hq; exact hRq; exact tq q hq
      · subst hrd; rw [hpoE] at hq
        simp only [u64sssL, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hRp rd rfl
        · exact tp rd rfl q hq
      · rcases peelStepSibs_mem stepSibs hpeel m hm sib hs with h1 | ⟨m', hm', hr'⟩
        · exact hQsib sib h1
        · exact tsib m' hm' sib hr'
    cases po with
    | noPreprocessed =>
      dsimp only at h
      split_ifs at h with h1 h2 h3
      all_goals try (simp at h; done)
      exact hps_step .nil pr ⟨rfl, rfl⟩ (by simpa using h2) (by simpa using h3) h
    | somePreprocessed rd =>
      cases pr with
      | nil => simp at h
      | cons rp prest =>
        dsimp only at h
        split_ifs at h with h1 h2 h3
        all_goals try (simp at h; done)
        exact hps_step rp prest rfl (by simpa using h2) (by simpa using h3) h

private theorem roundWf_of_bounded {r : OpenedRound} {M R W : Nat}
    (hB : RoundBounded M R W r) (hM : M < 2 ^ 32) (hR : R < 2 ^ 32) (hW : W < 2 ^ 32)
    (hwf : ProofDes.OpenedRoundWf countBound r) : ProofDes.OpenedRoundWf (2 ^ 32) r := by
  refine ⟨by rw [roundL_toL]; have := hB.1; omega, fun m hm => ?_⟩
  have hmw := hwf.2 m hm
  rw [roundL_toL] at hm
  have hmb := hB.2 m hm
  refine ⟨by rw [extssL_toL]; omega, fun row hrow => ?_⟩
  have hrw := hmw.2 row hrow
  rw [extssL_toL] at hrow
  have hrb := hmb.2 row hrow
  exact ⟨by rw [← extGlListLen_toL']; omega, hrw.2⟩

private theorem assertSameNatList_len : ∀ a b : NatList,
    assertSameNatList a b = 1 → a.toL.length = b.toL.length
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => by simp [assertSameNatList] at h
  | .cons _ _, .nil, h => by simp [assertSameNatList] at h
  | .cons _ ra, .cons _ rb, h => by
    simp only [assertSameNatList] at h
    split_ifs at h
    · simp [NatList.toL, assertSameNatList_len ra rb h]

private theorem roundBounded_pinStage1_le {pin : Nat} {s1 : OpenedRound} {mp : ExtGlListList}
    {M : Nat} (hB : RoundBounded M 2 (2 ^ 16) s1)
    (hPin : pin = 1 → ∀ row ∈ mp.toL, extGlListLen row < 2 ^ 17) :
    ∀ m ∈ (if pin = 1 then (appendPinRows s1 mp).round else s1).toL,
      ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18 := by
  by_cases hp1 : pin = 1
  · simp only [hp1, ↓reduceIte]
    have hP17 := hPin hp1
    clear hPin hp1
    induction s1 generalizing mp M with
    | nil => cases mp <;> intro m hm <;> simp [appendPinRows, OpenedRound.toL] at hm
    | cons mat rest ih =>
      cases mp with
      | nil => intro m hm; simp [appendPinRows, OpenedRound.toL] at hm
      | cons rpin mprest =>
        cases mat with
        | nil => intro m hm; simp [appendPinRows, OpenedRound.toL] at hm
        | cons r0 m1 =>
          cases m1 with
          | nil => intro m hm; simp [appendPinRows, OpenedRound.toL] at hm
          | cons r1 m2 =>
            cases m2 with
            | cons _ _ => intro m hm; simp [appendPinRows, OpenedRound.toL] at hm
            | nil =>
              intro m hm r hr
              simp only [appendPinRows, OpenedRound.toL, List.mem_cons] at hm
              rcases hm with rfl | hm
              · have hmB := hB.2 (.cons r0 (.cons r1 .nil)) (by simp [OpenedRound.toL])
                simp only [ExtGlListList.toL, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · have := hmB.2 r (by simp [ExtGlListList.toL]); omega
                · have := hmB.2 r (by simp [ExtGlListList.toL]); omega
                · have := hP17 r (by simp [ExtGlListList.toL]); omega
              · exact ih (M := M) ⟨by have := hB.1; simp [OpenedRound.toL] at this; omega,
                  fun x hx => hB.2 x (by simp [OpenedRound.toL, hx])⟩
                  (fun x hx => hP17 x (by simp [ExtGlListList.toL, hx])) m hm r hr
  · simp only [hp1, ↓reduceIte]
    intro m hm r hr
    have := (hB.2 m hm).2 r hr
    omega

private theorem extGlListDrop_len_le : ∀ (n : Nat) (row : ExtGlList),
    extGlListLen (extGlListDrop n row) ≤ extGlListLen row
  | 0, _ => le_refl _
  | _ + 1, .nil => le_refl _
  | n + 1, .cons _ rest => by
    have := extGlListDrop_len_le n rest
    simp [extGlListDrop, extGlListLen]; omega

private theorem takeExtList_len_le : ∀ (n : Nat) (row : ExtGlList),
    extGlListLen (takeExtList row n) ≤ extGlListLen row
  | 0, _ => by simp [takeExtList, extGlListLen]
  | _ + 1, .nil => by simp [takeExtList, extGlListLen]
  | n + 1, .cons _ rest => by
    have := takeExtList_len_le n rest
    simp [takeExtList, extGlListLen]; omega

private theorem splitPins_rows_lt : ∀ (C : SysCircuitList) (I : OptIdxList) (P : ExtGlListList),
    (∀ row ∈ P.toL, extGlListLen row < 2 ^ 17) →
    (∀ row ∈ (splitPins C I P).mains.toL, extGlListLen row < 2 ^ 17) ∧
      (∀ row ∈ (splitPins C I P).fixeds.toL, extGlListLen row < 2 ^ 17)
  | .nil, _, _, _ => ⟨fun _ h => by simp [splitPins, ExtGlListList.toL] at h,
      fun _ h => by simp [splitPins, ExtGlListList.toL] at h⟩
  | .cons _ _, .nil, _, _ => ⟨fun _ h => by simp [splitPins, ExtGlListList.toL] at h,
      fun _ h => by simp [splitPins, ExtGlListList.toL] at h⟩
  | .cons _ _, .cons _ _, .nil, _ => ⟨fun _ h => by simp [splitPins, ExtGlListList.toL] at h,
      fun _ h => by simp [splitPins, ExtGlListList.toL] at h⟩
  | .cons c crest, .cons o orest, .cons row rows, hP => by
    have hr := hP row (by simp [ExtGlListList.toL])
    have ⟨ih1, ih2⟩ := splitPins_rows_lt crest orest rows (fun x hx => hP x (by simp [ExtGlListList.toL, hx]))
    cases o with
    | noIdx =>
      refine ⟨fun x hx => ?_, ih2⟩
      simp only [splitPins, ExtGlListList.toL, List.mem_cons] at hx
      rcases hx with rfl | hx; exact hr; exact ih1 x hx
    | someIdx _ =>
      have hd := extGlListDrop_len_le c.prepWidth row
      have ht := takeExtList_len_le c.prepWidth row
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simp only [splitPins, ExtGlListList.toL, List.mem_cons] at hx
        rcases hx with rfl | hx; omega; exact ih1 x hx
      · simp only [splitPins, ExtGlListList.toL, List.mem_cons] at hx
        rcases hx with rfl | hx; omega; exact ih2 x hx

private theorem heightsMax_heightsPrep_le : ∀ (lds : NatList) (lb lg : Nat) (pis : OptIdxList),
    heightsFit lds lb lg = 1 → heightsMax (heightsPrep lds lb pis) ≤ lg
  | .nil, _, _, _, _ => by simp [heightsPrep, heightsMax]
  | .cons ld rest, lb, lg, pis, h => by
    simp only [heightsFit] at h
    split_ifs at h with hle
    cases pis with
    | nil => simp [heightsPrep, heightsMax]
    | cons pi pirest =>
      cases pi with
      | noIdx => exact heightsMax_heightsPrep_le rest lb lg pirest h
      | someIdx _ =>
        have ih := heightsMax_heightsPrep_le rest lb lg pirest h
        simp only [heightsPrep, heightsMax, max2Nat]
        split_ifs <;> omega

private theorem extractStepSibs_mem : ∀ (sts : CommitPhaseMultiStepList) (st : CommitPhaseMultiStep),
    st ∈ stepsL sts → st.siblingValues ∈ (extractStepSibs sts).toL
  | .nil, _, h => by simp [stepsL] at h
  | .cons s rest, st, h => by
    simp only [stepsL, List.mem_cons] at h
    simp only [extractStepSibs, OpenedRound.toL, List.mem_cons]
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (extractStepSibs_mem rest st h)

private theorem mem_extractStepSibs : ∀ (sts : CommitPhaseMultiStepList) (m : ExtGlListList),
    m ∈ (extractStepSibs sts).toL → ∃ st ∈ stepsL sts, m = st.siblingValues
  | .nil, _, h => by simp [extractStepSibs, OpenedRound.toL] at h
  | .cons s rest, m, h => by
    simp only [extractStepSibs, OpenedRound.toL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨s, by simp [stepsL], rfl⟩
    · obtain ⟨st, hm, rfl⟩ := mem_extractStepSibs rest m h
      exact ⟨st, by simp [stepsL, hm], rfl⟩

private theorem oodLoop_ok01 : ∀ (C : SysCircuitList) (I : OptIdxList) (L : NatList)
    (A : ExtGlList) (s1 s2 : OpenedRound) (po : PreprocessedOpt) (qo : OpenedRound)
    (acc l f a z : ExtGl),
    oodLoop C I L A s1 s2 po qo acc l f a z = 0 ∨
    oodLoop C I L A s1 s2 po qo acc l f a z = 1
  | .nil, I, L, A, s1, s2, po, qo, _, _, _, _, _ => by
    cases I <;> cases L <;> cases A <;> cases s1 <;> cases s2 <;> cases qo <;> try exact .inl rfl
    cases po with
    | noPreprocessed => exact .inr rfl
    | somePreprocessed rd => cases rd <;> simp [oodLoop]
  | .cons _ cr, I, L, A, s1, s2, po, qo, acc, l, f, a, z => by
    cases I with | nil => exact .inl rfl | cons _ _ =>
    cases L with | nil => exact .inl rfl | cons _ _ =>
    cases A with | nil => exact .inl rfl | cons _ _ =>
    cases s1 with | nil => exact .inl rfl | cons m1 _ =>
    cases m1 with | nil => exact .inl rfl | cons _ m1a =>
    cases m1a with | nil => exact .inl rfl | cons _ m1b =>
    cases m1b with | cons _ _ => exact .inl rfl | nil =>
    cases s2 with | nil => exact .inl rfl | cons m2 _ =>
    cases m2 with | nil => exact .inl rfl | cons _ m2a =>
    cases m2a with | nil => exact .inl rfl | cons _ m2b =>
    cases m2b with | cons _ _ => exact .inl rfl | nil =>
    cases qo with | nil => exact .inl rfl | cons mq _ =>
    cases mq with | nil => exact .inl rfl | cons _ mqa =>
    cases mqa with | cons _ _ => exact .inl rfl | nil =>
    unfold oodLoop
    dsimp only
    split; · exact .inl rfl
    split; · exact .inl rfl
    split; · exact .inl rfl
    split; · exact .inl rfl
    split; · exact .inl rfl
    split; · exact .inl rfl
    split; · exact .inl rfl
    split; · exact .inl rfl
    split; · exact .inl rfl
    exact oodLoop_ok01 cr _ _ _ _ _ _ _ _ _ _ _ _

private theorem ne_zero_of_ite_zero {α : Type} {c : Prop} [Decidable c] {x y : α} {f : α → Nat}
    (h : f (if c then x else y) ≠ 0) (hx : f x = 0) : ¬ c ∧ f y ≠ 0 := by
  by_cases hc : c
  · simp [hc, hx] at h
  · exact ⟨hc, by simpa [hc] using h⟩

private theorem pinnedOpenings_bounds {pin lb M : Nat} {z0 : ExtGl} {lds : NatList}
    {C : SysCircuitList} {I : OptIdxList} {pins : ExtGlListList} {s1 : OpenedRound}
    {ppo : PreprocessedOpt}
    (hB1 : RoundBounded M 2 (2 ^ 16) s1)
    (hBp : ∀ rd, ppo = .somePreprocessed rd → RoundBounded M 2 (2 ^ 16) rd)
    (hPinsSmall : pin = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hpoNe : (pinnedOpenings pin z0 lds lb C I pins s1 ppo).ok ≠ 0) :
    (∀ m ∈ (pinnedOpenings pin z0 lds lb C I pins s1 ppo).stage1.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18) ∧
    (∀ rd, (pinnedOpenings pin z0 lds lb C I pins s1 ppo).prepOpt = .somePreprocessed rd →
      ∀ m ∈ rd.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18) := by
  unfold pinnedOpenings at hpoNe ⊢
  dsimp only at hpoNe ⊢
  by_cases hp1 : (pin != 1) = true
  · simp only [hp1, ↓reduceIte] at hpoNe ⊢
    exact ⟨fun m hm r hr => by have := (hB1.2 m hm).2 r hr; omega,
      fun rd hrd m hm r hr => by have := ((hBp rd hrd).2 m hm).2 r hr; omega⟩
  · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hpoNe ⊢
    by_cases hpt : (pinningPointOk z0 lds lb == 0) = true
    · simp only [hpt, ↓reduceIte] at hpoNe; exact (hpoNe rfl).elim
    simp only [hpt, Bool.false_eq_true, ↓reduceIte] at hpoNe ⊢
    by_cases hsp : ((splitPins C I pins).ok == 0) = true
    · simp only [hsp, ↓reduceIte] at hpoNe; exact (hpoNe rfl).elim
    simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hpoNe ⊢
    by_cases ha1 : ((appendPinRows s1 (splitPins C I pins).mains).ok == 0) = true
    · simp only [ha1, ↓reduceIte] at hpoNe; exact (hpoNe rfl).elim
    simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hpoNe ⊢
    have hp1' : pin = 1 := by simpa using hp1
    obtain ⟨hM17, hF17⟩ := splitPins_rows_lt C I pins (hPinsSmall hp1').2
    cases hPpo : ppo with
    | noPreprocessed =>
      simp only [hPpo] at hpoNe ⊢
      cases hf : (splitPins C I pins).fixeds with
      | cons _ _ => simp [hf] at hpoNe
      | nil =>
        refine ⟨?_, fun _ hrd => by simp at hrd⟩
        have h := roundBounded_pinStage1_le (pin := 1) (mp := (splitPins C I pins).mains) hB1 (fun _ => hM17)
        simpa using h
    | somePreprocessed rd0 =>
      simp only [hPpo] at hpoNe ⊢
      by_cases ha2 : ((appendPinRows rd0 (splitPins C I pins).fixeds).ok == 0) = true
      · simp only [ha2, ↓reduceIte] at hpoNe; exact (hpoNe rfl).elim
      simp only [ha2, Bool.false_eq_true, ↓reduceIte] at hpoNe ⊢
      refine ⟨?_, fun rd hrd => ?_⟩
      · have h := roundBounded_pinStage1_le (pin := 1) (mp := (splitPins C I pins).mains) hB1 (fun _ => hM17)
        simpa using h
      · injection hrd with hrd'
        subst hrd'
        have h := roundBounded_pinStage1_le (pin := 1) (mp := (splitPins C I pins).fixeds)
          (hBp rd0 hPpo) (fun _ => hF17)
        simpa using h

private theorem friProofWf_of_pcsFriTail {lb lf mla nq qpb pin maxW maxOpen : Nat}
    {s1 s2 qo : OpenedRound} {po : PreprocessedOpt} {fp : FriProof}
    {s1c s2c qc pc : DigestBytesList} {pis : OptIdxList} {lds distinctHs : NatList}
    {zeta z0 : ExtGl} {colRes openRes betaRes : SampleExtNOut}
    (hLbPos : 1 ≤ lb) (hNqLt : nq < 2 ^ 16) (hLdsLt : lds.toL.length < 2 ^ 16)
    (hc1 : u64ListLen fp.commitPowWitnesses = merkleCapListLen fp.commitPhaseCommits)
    (hc2 : batchOpeningListLen fp.inputOpenings =
      3 + (match po with | .noPreprocessed => 0 | .somePreprocessed _ => 1))
    (hc3 : commitStepListLen fp.commitPhaseOpenings = merkleCapListLen fp.commitPhaseCommits)
    (hc4 : extGlListLen fp.finalPoly = pow2NatExact lf)
    (hW1 : ∀ m ∈ s1.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hW2 : ∀ m ∈ s2.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hWq : ∀ m ∈ qo.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hWp : ∀ rd, po = .somePreprocessed rd → ∀ m ∈ rd.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (wfPfri : ProofDes.FriProofWf countBound fp)
    (h23 : pcsFriTail s1 s2 qo po fp s1c s2c qc pc pis lds zeta lb lf mla nq qpb pin z0
      distinctHs maxW maxOpen colRes openRes betaRes ≠ 0) :
    ProofDes.FriProofWf (2 ^ 32) fp := by
  obtain ⟨wfCc, wfCw, wfIo, wfCpo, wfFp, wfQpw⟩ := wfPfri
  unfold pcsFriTail at h23
  dsimp only at h23
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨ht2, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨ht3, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  set logGmax := sumNatList (extractStepArities fp.commitPhaseOpenings) + (lb + lf)
  have hLgLt : logGmax < 33 := by omega
  have hHfit1 : heightsFit lds lb logGmax = 1 := by
    have h01 : ∀ ls lb lg, heightsFit ls lb lg = 0 ∨ heightsFit ls lb lg = 1 := by
      intro ls; induction ls with
      | nil => intro _ _; exact .inr rfl
      | cons _ rest ih => intro lb lg; simp only [heightsFit]; split_ifs; exact ih lb lg; exact .inl rfl
    exact (h01 _ _ _).resolve_left (by simpa using ht3)
  cases hIoEq : fp.inputOpenings with
  | nil => simp [hIoEq] at h23
  | cons boS1 io1 =>
    cases io1 with
    | nil => simp [hIoEq] at h23
    | cons boS2 io2 =>
      cases io2 with
      | nil => simp [hIoEq] at h23
      | cons boQ io3 =>
        simp only [hIoEq] at h23
        obtain ⟨hm1, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        obtain ⟨hm2, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        obtain ⟨hm3, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        obtain ⟨hpc, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        obtain ⟨hql, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
        have hVcm01 : ∀ sts cms ar is lc ma, verifyCommitMulti sts cms ar is lc ma = 0 ∨
            verifyCommitMulti sts cms ar is lc ma = 1 := by
          intro sts; induction sts with
          | nil => intro cms _ _ _ _; cases cms <;> simp [verifyCommitMulti]
          | cons st sr ih =>
            intro cms ar is lc ma; cases cms with | nil => exact .inl rfl | cons c cr =>
            simp only [verifyCommitMulti]; split_ifs <;> try exact .inl rfl
            exact ih cr _ _ _ ma
        have hVcm1 := (hVcm01 _ _ _ _ _ _).resolve_left h23
        obtain ⟨hStepsLe, hStepsAll⟩ := verifyCommitMulti_bounds _ _ _ _ _ _ hVcm1
        have hM1 := mmcsVerifyMulti_proof_len ((mmcsVerifyMulti_ok01 _ _ _ _ _ _).resolve_left (by simpa using hm1))
        have hM2 := mmcsVerifyMulti_proof_len ((mmcsVerifyMulti_ok01 _ _ _ _ _ _).resolve_left (by simpa using hm2))
        have hM3 := mmcsVerifyMulti_proof_len ((mmcsVerifyMulti_ok01 _ _ _ _ _ _).resolve_left (by simpa using hm3))
        rw [sampleQueryIndices_len] at hM1 hM2 hM3
        have hPCheck_none : po = .noPreprocessed → io3 = .nil := by
          intro hPop
          cases io3 with
          | nil => rfl
          | cons _ _ => simp [hPop] at hpc
        have hPCheck_some : ∀ rd, po = .somePreprocessed rd →
            ∃ boP, io3 = .cons boP .nil ∧
              u64List3Len boP.openedValues = nq ∧
              digestBytesListLen boP.openingProof ≤ 33 * nq := by
          intro rd hPop
          cases io3 with
          | nil => simp [hPop] at hpc
          | cons boP io4 =>
            cases io4 with
            | cons _ _ => simp [hPop] at hpc
            | nil =>
              simp only [hPop] at hpc
              have hMp := mmcsVerifyMulti_proof_len
                ((mmcsVerifyMulti_ok01 _ _ _ _ _ _).resolve_left (by simpa using hpc))
              rw [dropIndexBits_len, sampleQueryIndices_len] at hMp
              have hLpLe := heightsMax_heightsPrep_le lds lb logGmax pis hHfit1
              have hmul : heightsMax (heightsPrep lds lb pis) * nq ≤ 33 * nq :=
                Nat.mul_le_mul_right _ (by omega)
              exact ⟨boP, rfl, hMp.1, le_trans hMp.2 hmul⟩
        have hSibsLens : ∀ m ∈ (extractStepSibs fp.commitPhaseOpenings).toL,
            m.toL.length = bitListListLen (sampleQueryIndices
              (pcsCheckWitness (obsLogArities (byteListAppend betaRes.state.input
                (extRowOnto fp.finalPoly .nil)) fp.commitPhaseOpenings) fp.queryPowWitness qpb).state
              nq logGmax) := by
          intro m hm
          obtain ⟨st, hst, rfl⟩ := mem_extractStepSibs _ m hm
          rw [← extssL_toL, ← ProofDes.extGlListListLen_eq]
          exact (hStepsAll st hst).2.1
        obtain ⟨hQ1, hQ2, hQ3, hQp, hQsibs⟩ := queryLoop_u64_and_sibs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ (2 ^ 18) _ _ hW1 hW2 hWq hWp hSibsLens (by simpa using hql)
        have mkBoWf : ∀ (bo : BatchMultiOpening), ProofDes.BatchOpeningWf countBound bo →
            u64List3Len bo.openedValues = nq →
            digestBytesListLen bo.openingProof ≤ 33 * nq →
            (∀ x ∈ u64sssL bo.openedValues, x.toL.length ≤ lds.toL.length ∧
              ∀ r ∈ x.toL, r.toL.length ≤ 2 ^ 18) →
            ProofDes.BatchOpeningWf (2 ^ 32) bo := by
          intro bo ⟨⟨_, hboV⟩, ⟨_, hboP⟩⟩ hlen3 hlenP hall
          refine ⟨⟨by rw [← ProofDes.u64List3Len_eq]; omega, fun x hx => ?_⟩,
            ⟨by rw [← ProofDes.digestBytesListLen_eq]; omega, hboP⟩⟩
          obtain ⟨hxL, hxR⟩ := hall x hx
          exact ⟨by omega, fun r hr => ⟨by have := hxR r hr; omega, ((hboV x hx).2 r hr).2⟩⟩
        have hNrLt : merkleCapListLen fp.commitPhaseCommits < 33 := by omega
        have hFpLen : (extsL fp.finalPoly).length < 2 ^ 32 := by
          rw [← ProofDes.extGlListLen_eq, hc4, pow2NatExact_eq]
          have hLfLe : lf ≤ 31 := by omega
          calc 2 ^ lf ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hLfLe
            _ < 2 ^ 32 := by decide
        have hPoCases : po = .noPreprocessed ∨ ∃ rd, po = .somePreprocessed rd :=
          match po with
          | .noPreprocessed => .inl rfl
          | .somePreprocessed rd => .inr ⟨rd, rfl⟩
        have hIoLenLt : (openingsL fp.inputOpenings).length < 2 ^ 32 := by
          rw [← ProofDes.batchOpeningListLen_eq, hc2]
          rcases hPoCases with hPop | ⟨rd, hPop⟩ <;> simp [hPop]
        refine ⟨⟨by rw [← ProofDes.merkleCapListLen_eq]; exact lt_trans hNrLt (by decide), wfCc.2⟩,
          ⟨by rw [← ProofDes.u64ListLen_eq]; omega, wfCw.2⟩,
          ⟨hIoLenLt, ?_⟩,
          ⟨by rw [← ProofDes.commitStepListLen_eq]; omega, ?_⟩,
          ⟨hFpLen, wfFp.2⟩, wfQpw⟩
        · intro bo hbo
          have hboWf := wfIo.2 bo hbo
          rw [hIoEq] at hbo
          simp only [openingsL, List.mem_cons] at hbo
          rcases hbo with rfl | rfl | rfl | hbo3
          · exact mkBoWf bo hboWf hM1.1
              (le_trans hM1.2 (Nat.mul_le_mul_right _ (Nat.le_of_lt hLgLt))) hQ1
          · exact mkBoWf bo hboWf hM2.1
              (le_trans hM2.2 (Nat.mul_le_mul_right _ (Nat.le_of_lt hLgLt))) hQ2
          · exact mkBoWf bo hboWf hM3.1
              (le_trans hM3.2 (Nat.mul_le_mul_right _ (Nat.le_of_lt hLgLt))) hQ3
          · rcases hPoCases with hPop | ⟨rd, hPop⟩
            · rw [hPCheck_none hPop] at hbo3; simp [openingsL] at hbo3
            · obtain ⟨boP, hio3, hlen3, hlenP⟩ := hPCheck_some rd hPop
              rw [hio3] at hbo3
              simp only [openingsL, List.mem_cons, List.not_mem_nil, or_false] at hbo3
              subst hbo3
              have hQp' := hQp rd hPop
              simp only [hPop, hio3] at hQp'
              exact mkBoWf bo hboWf hlen3 hlenP hQp'
        · intro st hst
          obtain ⟨hstAr, hstSib, hstPr⟩ := wfCpo.2 st hst
          obtain ⟨hArLe, hSibLen, hPrLe⟩ := hStepsAll st hst
          rw [sampleQueryIndices_len] at hSibLen hPrLe
          refine ⟨hstAr, ⟨by rw [← ProofDes.extGlListListLen_eq]; omega, fun sib hsib => ?_⟩,
            ⟨by rw [← ProofDes.digestBytesListLen_eq];
                have := Nat.mul_le_mul_right nq (show logGmax ≤ 33 by omega)
                omega, hstPr.2⟩⟩
          have hsw := hstSib.2 sib hsib
          have hmem := extractStepSibs_mem fp.commitPhaseOpenings st hst
          have hle7 := hQsibs st.siblingValues hmem sib (by rw [← extssL_toL]; exact hsib)
          exact ⟨by rw [← ProofDes.extGlListLen_eq]; omega, hsw.2⟩

private theorem friProofWf_of_pcsFriVerifyF {fuel lb lf mla nq cpb qpb pin : Nat}
    {inp : ByteList} {s1 s2 qo : OpenedRound} {po : PreprocessedOpt} {fp : FriProof}
    {s1c s2c qc pc : DigestBytesList} {pis : OptIdxList} {lds : NatList} {zeta z0 : ExtGl}
    (hLbPos : 1 ≤ lb) (hNqLt : nq < 2 ^ 16) (hLdsLt : lds.toL.length < 2 ^ 16)
    (hW1 : ∀ m ∈ s1.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hW2 : ∀ m ∈ s2.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hWq : ∀ m ∈ qo.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (hWp : ∀ rd, po = .somePreprocessed rd → ∀ m ∈ rd.toL, ∀ r ∈ m.toL, extGlListLen r ≤ 2 ^ 18)
    (wfPfri : ProofDes.FriProofWf countBound fp)
    (h23 : pcsFriVerifyF fuel inp s1 s2 qo po fp s1c s2c qc pc pis lds zeta lb lf mla nq cpb qpb pin z0 ≠ 0) :
    ProofDes.FriProofWf (2 ^ 32) fp := by
  unfold pcsFriVerifyF at h23
  dsimp only at h23
  obtain ⟨hc1, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨hc2, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨hc3, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨hc4, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  obtain ⟨-, h23⟩ := ne_zero_of_ite_zero (f := id) h23 rfl
  simp only [bne_iff_ne, not_not] at hc1 hc2 hc3 hc4
  exact friProofWf_of_pcsFriTail hLbPos hNqLt hLdsLt hc1 hc2 hc3 hc4 hW1 hW2 hWq hWp wfPfri h23

/-- **Lenient `ShardBoundsLeafF`**: every shard accepted by `verifyShardWithFloorF fuel 1`
on a key with `SysOk` and `stage2Width < 2 ^ 18` has all header & proof lists `< 2 ^ 32`. -/
theorem shardBoundsLeafF_closed (fuel : Nat) {S : SysKey} {hd : ShardHeader} {shard : Nat}
    {q : ShardProof} {inp : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hS : SysOk S) (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (wfH : ProofDes.ShardHeaderWf countBound hd) (wfQ : ProofDes.ShardProofWf countBound q)
    (hacc : (verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins).ok ≠ 0) :
    ProofDes.U8ListWf (2 ^ 32) hd.active ∧ ProofDes.U8ListWf (2 ^ 32) hd.logDegrees ∧
      ProofDes.ShardProofWf (2 ^ 32) q := by
  unfold verifyShardWithFloorF at hacc
  dsimp only at hacc
  by_cases h1 : (S.params.capHeight != 0) = true; · simp only [h1, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h2 : (S.params.maxLogArity == 0 || decide (S.params.maxLogArity > 3)) = true
  · simp only [h2, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h3 : (decide (S.params.logBlowup < 1) || decide (S.params.numQueries < 1) ||
      decide (S.params.commitPowBits > 32) || decide (S.params.queryPowBits > 32)) = true
  · simp only [h3, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h4 : ((1 : Nat) != 0 && checkSecurityFloor S.params == 0) = true
  · simp only [h4, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hacc
  set numCircuits := extGlListLen q.intermediateAccs
  by_cases h5 : (numCircuits == 0) = true; · simp only [h5, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h6 : (openedRoundLen q.stage1Opened != numCircuits) = true
  · simp only [h6, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h7 : (openedRoundLen q.stage2Opened != numCircuits) = true
  · simp only [h7, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h8 : (openedRoundLen q.quotientOpened != numCircuits) = true
  · simp only [h8, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h9 : (assertBits q.active == 0) = true; · simp only [h9, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h10 : (natListLen q.active != sysCircuitListLen S.circuits) = true
  · simp only [h10, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h11 : ((selectActiveCircuits S.circuits q.active).ok == 0 ||
      (selectActivePrep S.prepIndices q.active).ok == 0) = true
  · simp only [h11, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h12 : (sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits != numCircuits) = true
  · simp only [h12, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h13 : (assertSameNatList hd.active q.active == 0) = true
  · simp only [h13, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h13, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h14 : (assertSameCap hd.stage1 q.commitments.stage1 == 0) = true
  · simp only [h14, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h14, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h15 : (assertSameNatList hd.logDegrees q.logDegrees == 0) = true
  · simp only [h15, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h16 : (assertLogDegreesOk q.logDegrees == 0) = true
  · simp only [h16, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h17 : (countOnes q.active != natListLen q.logDegrees) = true
  · simp only [h17, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h17, Bool.false_eq_true, ↓reduceIte] at hacc
  obtain ⟨-, hacc⟩ := ne_zero_of_ite_zero (f := VerifyShardOut.ok) hacc rfl
  set fs := shardFiatShamirF fuel inp shard q.commitments.stage2 q.commitments.quotient q.intermediateAccs
  by_cases h19 : (fs.ok == 0 || extIsZero fs.zeta == 1) = true
  · simp only [h19, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h19, Bool.false_eq_true, ↓reduceIte] at hacc
  set acc0Res := claimsAcc extZero hd.claims lch fch
  by_cases h20 : (acc0Res.ok == 0) = true; · simp only [h20, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h20, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h21 : (oodLoop (selectActiveCircuits S.circuits q.active).circuits
      (selectActivePrep S.prepIndices q.active).prepIndices q.logDegrees q.intermediateAccs
      q.stage1Opened q.stage2Opened q.preprocessedOpened q.quotientOpened
      acc0Res.lastAcc lch fch fs.alpha fs.zeta == 0) = true
  · simp only [h21, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h21, Bool.false_eq_true, ↓reduceIte] at hacc
  set po := pinnedOpenings S.params.pinning z0 q.logDegrees S.params.logBlowup
    (selectActiveCircuits S.circuits q.active).circuits
    (selectActivePrep S.prepIndices q.active).prepIndices pins q.stage1Opened q.preprocessedOpened
  by_cases h22 : (po.ok == 0) = true; · simp only [h22, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [h22, Bool.false_eq_true, ↓reduceIte] at hacc
  by_cases h23 : (pcsFriVerifyF fuel fs.postZetaInput po.stage1 q.stage2Opened
      q.quotientOpened po.prepOpt q.openingProof
      q.commitments.stage1 q.commitments.stage2 q.commitments.quotient
      (optCommitCap S.prepCommit) (selectActivePrep S.prepIndices q.active).prepIndices q.logDegrees fs.zeta
      S.params.logBlowup S.params.logFinalPolyLen S.params.maxLogArity S.params.numQueries
      S.params.commitPowBits S.params.queryPowBits S.params.pinning z0 == 0) = true
  · simp only [h23, ↓reduceIte] at hacc; exact (hacc rfl).elim
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or, not_not] at h3 h9 h10 h11 h12 h13 h15 h17 h21 h22 h23
  -- Basic circuit count bounds
  have hCircLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hS.2.2.2.2.2.2.2.2.1
  have hCircLen : sysCircuitListLen S.circuits = S.circuits.toL.length := by
    generalize S.circuits = cs
    induction cs with
    | nil => rfl
    | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
  have hActLen : q.active.toL.length = S.circuits.toL.length := by
    rw [← ProofDes.natListLen_eq, h10, hCircLen]
  have hBits1 : assertBits q.active = 1 := by
    have h01 : ∀ xs : NatList, assertBits xs = 0 ∨ assertBits xs = 1 := by
      intro xs; induction xs with
      | nil => exact .inr rfl
      | cons b rest ih => simp only [assertBits]; split_ifs; exact ih; exact .inl rfl
    exact (h01 _).resolve_left h9
  have hCoLe : countOnes q.active ≤ natListLen q.active := countOnes_le q.active hBits1
  have hLdsLen : q.logDegrees.toL.length ≤ S.circuits.toL.length := by
    rw [← ProofDes.natListLen_eq, ← h17]; rw [ProofDes.natListLen_eq] at hCoLe; omega
  have hHdActLen : hd.active.toL.length = q.active.toL.length := by
    have h01 : ∀ a b, assertSameNatList a b = 0 ∨ assertSameNatList a b = 1 := by
      intro a; induction a with
      | nil => intro b; cases b <;> simp [assertSameNatList]
      | cons _ ra ih => intro b; cases b with | nil => exact .inl rfl | cons _ rb =>
        simp only [assertSameNatList]; split_ifs; exact ih rb; exact .inl rfl
    exact assertSameNatList_len hd.active q.active ((h01 _ _).resolve_left h13)
  have hHdLdsLen : hd.logDegrees.toL.length = q.logDegrees.toL.length := by
    have h01 : ∀ a b, assertSameNatList a b = 0 ∨ assertSameNatList a b = 1 := by
      intro a; induction a with
      | nil => intro b; cases b <;> simp [assertSameNatList]
      | cons _ ra ih => intro b; cases b with | nil => exact .inl rfl | cons _ rb =>
        simp only [assertSameNatList]; split_ifs; exact ih rb; exact .inl rfl
    exact assertSameNatList_len hd.logDegrees q.logDegrees ((h01 _ _).resolve_left h15)
  -- Active circuits & OOD round bounds
  have hAcOk : (selectActiveCircuits S.circuits q.active).ok = 1 := by
    have h01 : ∀ C A, (selectActiveCircuits C A).ok = 0 ∨ (selectActiveCircuits C A).ok = 1 := by
      intro C; induction C with
      | nil => intro A; cases A <;> simp [selectActiveCircuits]
      | cons _ cr ih => intro A; cases A with | nil => exact .inl rfl | cons _ ar =>
        simp only [selectActiveCircuits]; split_ifs; exact .inl rfl; exact ih ar; exact ih ar
    exact (h01 _ _).resolve_left h11.1
  obtain ⟨hAcLe, hAcMem⟩ := selectActiveCircuits_mem S.circuits q.active hAcOk
  have hAcWidths : ∀ c ∈ (selectActiveCircuits S.circuits q.active).circuits.toL,
      c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18 := by
    intro c hc
    have hcm := hAcMem c hc
    have hw := hS.widths c (by rw [circuitsL_toL]; exact hcm)
    exact ⟨hw.1, hw.2, hS2w c hcm⟩
  have hOod1 := (oodLoop_ok01 _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left h21
  obtain ⟨hB1, hB2, hBq, hBp⟩ := oodLoop_round_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ hAcWidths hOod1
  have hAccsLen : (extsL q.intermediateAccs).length ≤ S.circuits.toL.length := by
    dsimp only [numCircuits] at h12
    rw [← ProofDes.extGlListLen_eq, ← h12]
    have hL : sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits =
        (selectActiveCircuits S.circuits q.active).circuits.toL.length := by
      generalize (selectActiveCircuits S.circuits q.active).circuits = cs
      induction cs with
      | nil => rfl
      | cons _ r ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
    omega
  obtain ⟨wfPact, wfPcom, wfPacc, wfPlds, wfPfri, wfPq, wfPpo, wfPs1, wfPs2⟩ := wfQ
  have hPoBounds := pinnedOpenings_bounds hB1 hBp hPinsSmall h22
  have hFriWf := friProofWf_of_pcsFriVerifyF (by omega) hS.2.2.2.2.1 (by omega)
    hPoBounds.1
    (fun m hm r hr => by have := (hB2.2 m hm).2 r hr; omega)
    (fun m hm r hr => by have := (hBq.2 m hm).2 r hr; omega)
    hPoBounds.2 wfPfri h23
  -- Assemble all 3 conjuncts!
  refine ⟨⟨by omega, wfH.1.2⟩, ⟨by omega, wfH.2.2.1.2⟩,
    ⟨⟨by omega, wfPact.2⟩, wfPcom, ⟨by omega, wfPacc.2⟩,
      ⟨by omega, wfPlds.2⟩, hFriWf,
      roundWf_of_bounded hBq (by omega) (by omega) (by omega) wfPq,
      ?_,
      roundWf_of_bounded hB1 (by omega) (by omega) (by omega) wfPs1,
      roundWf_of_bounded hB2 (by omega) (by omega) (by omega) wfPs2⟩⟩
  cases hPpo : q.preprocessedOpened with
  | noPreprocessed => trivial
  | somePreprocessed rd =>
    rw [hPpo] at wfPpo
    exact roundWf_of_bounded (hBp rd hPpo) (by omega) (by omega) (by omega) wfPpo

/-! ## Lenient `batchProofWf_of_acceptF` (for ANY fuel) -/

private theorem ite_batch_ok_bb {c : Bool} {r : VerifyBatchOut}
    (h : (if c = true then { ok := 0, claims := .nil } else r).ok = 1) :
    c = false ∧ r.ok = 1 := by
  cases c <;> simp_all

private theorem verifyBatchF_accept {fuel : Nat} {S : SysKey} {B : BatchProof}
    (h : (verifyBatchWithFloorF fuel 1 S B).ok = 1) :
    shardHeaderListLen B.headers ≤ 65536 ∧
      shardProofListLen B.proofs = shardHeaderListLen B.headers ∧
      assertClosurePairs B.messages u64Zero u64Zero 0 ≠ 0 ∧
      (batchChallengesF fuel S B.headers B.messages B.pinned).ok ≠ 0 ∧
      (verifyShardsWithFloorF fuel 1 S B.headers B.proofs B.pinned 0
        (batchChallengesF fuel S B.headers B.messages B.pinned).input
        (batchChallengesF fuel S B.headers B.messages B.pinned).lch
        (batchChallengesF fuel S B.headers B.messages B.pinned).fch
        (batchChallengesF fuel S B.headers B.messages B.pinned).z0
        (messagesAcc extZero B.messages (batchChallengesF fuel S B.headers B.messages B.pinned).lch
          (batchChallengesF fuel S B.headers B.messages B.pinned).fch).lastAcc).ok ≠ 0 := by
  unfold verifyBatchWithFloorF at h
  dsimp +zetaHave only at h
  obtain ⟨h1, h⟩ := ite_batch_ok_bb h
  obtain ⟨h2, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨h7, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨h10, h⟩ := ite_batch_ok_bb h
  obtain ⟨_, h⟩ := ite_batch_ok_bb h
  obtain ⟨h12, _⟩ := ite_batch_ok_bb h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, bne_eq_false_iff_eq] at h1 h2 h7 h10 h12
  exact ⟨by omega, h2, h7, h10, h12.1⟩

private theorem verifyShardsF_accept {fuel : Nat} {S : SysKey} {inp : ByteList} {lch fch z0 : ExtGl} :
    ∀ (H : ShardHeaderList) (P : ShardProofList) (N : OpenedRound) (shard : Nat) (acc : ExtGl),
    (verifyShardsWithFloorF fuel 1 S H P N shard inp lch fch z0 acc).ok ≠ 0 →
    List.Forall₂ (fun hd q => ∃ sh pins,
      (pins = .nil ∨ pins ∈ N.toL) ∧
      (verifyShardWithFloorF fuel 1 S hd sh q inp lch fch z0 pins).ok ≠ 0) (headersL H) (proofsL P)
  | .nil, .nil, _, _, _, _ => by simp [headersL, proofsL]
  | .nil, .cons _ _, _, _, _, h => by simp [verifyShardsWithFloorF] at h
  | .cons _ _, .nil, _, _, _, h => by simp [verifyShardsWithFloorF] at h
  | .cons hd hr, .cons q pr, N, shard, acc, h => by
    simp only [verifyShardsWithFloorF] at h
    split at h
    · simp at h
    · rename_i hne
      have hnp : nextPins N = .nil ∨ nextPins N ∈ N.toL := by
        cases N with
        | nil => exact .inl rfl
        | cons x _ => exact .inr (by simp [nextPins, OpenedRound.toL])
      have hrest := verifyShardsF_accept hr pr (restPins N) (shard + 1) _ h
      have hmono : ∀ hd' q',
          (∃ sh pins, (pins = .nil ∨ pins ∈ (restPins N).toL) ∧
            (verifyShardWithFloorF fuel 1 S hd' sh q' inp lch fch z0 pins).ok ≠ 0) →
          (∃ sh pins, (pins = .nil ∨ pins ∈ N.toL) ∧
            (verifyShardWithFloorF fuel 1 S hd' sh q' inp lch fch z0 pins).ok ≠ 0) := by
        rintro hd' q' ⟨sh, pins, hpm, hok⟩
        refine ⟨sh, pins, ?_, hok⟩
        rcases hpm with rfl | hm
        · exact .inl rfl
        · cases N with
          | nil => simp [restPins, OpenedRound.toL] at hm
          | cons _ _ =>
            simp only [restPins] at hm
            exact .inr (by simp [OpenedRound.toL, hm])
      exact .cons ⟨shard, nextPins N, hnp, by simpa using hne⟩ (hrest.imp hmono)

/-- The count bound for canonical encoding follows from the shard and
transcript checks. These also apply to fixed keys whose row checks run
on a table instead of the generic system. -/
theorem batchProofWf_of_shardsF {fuel : Nat} {S : SysKey} {B : BatchProof}
    (hn : shardHeaderListLen B.headers ≤ 65536)
    (hpl : shardProofListLen B.proofs = shardHeaderListLen B.headers)
    (hpr : assertClosurePairs B.messages u64Zero u64Zero 0 ≠ 0)
    (hch : (batchChallengesF fuel S B.headers B.messages B.pinned).ok ≠ 0)
    (hsh : (verifyShardsWithFloorF fuel 1 S B.headers B.proofs B.pinned 0
        (batchChallengesF fuel S B.headers B.messages B.pinned).input
        (batchChallengesF fuel S B.headers B.messages B.pinned).lch
        (batchChallengesF fuel S B.headers B.messages B.pinned).fch
        (batchChallengesF fuel S B.headers B.messages B.pinned).z0
        (messagesAcc extZero B.messages (batchChallengesF fuel S B.headers B.messages B.pinned).lch
          (batchChallengesF fuel S B.headers B.messages B.pinned).fch).lastAcc).ok ≠ 0)
    (hS : SysOk S)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hcl : ClaimsShort (batchClaims B.headers))
    (wf : ProofDes.BatchProofOk S.params.pinning B) :
    ProofDes.BatchProofWf (2 ^ 32) S.params.pinning B := by
  obtain ⟨wfH, wfM, wfP, wfN⟩ := wf
  have fa := verifyShardsF_accept _ _ _ _ _ hsh
  rw [shardHeaderListLen_eq] at hn
  rw [shardProofListLen_eq, shardHeaderListLen_eq] at hpl
  obtain ⟨hml, hargs⟩ := closurePairsBoundsLeaf_closed hpr
  have hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ B.pinned.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
    intro hp1
    have hpo : pinsOk S.circuits S.prepIndices B.headers B.pinned = 1 := by
      rcases pinsOk_bit S.circuits S.prepIndices B.headers B.pinned with e | e
      · exfalso; apply hch; simp [batchChallengesF, hp1, e]
      · exact e
    exact (pinsInputOk_of_pinsOk hS hn hpo).2
  have hPinsOf : ∀ {pins}, (pins = .nil ∨ pins ∈ B.pinned.toL) →
      S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
    intro pins hpm hp1
    rcases hpm with rfl | hm
    · exact ⟨by simp [ExtGlListList.toL], fun _ h => by simp [ExtGlListList.toL] at h⟩
    · exact hPinsAll hp1 pins hm
  refine ⟨⟨by omega, fun hd hm => ?_⟩, ⟨by omega, fun m hm => ?_⟩, ⟨by omega, fun q hm => ?_⟩, ?_⟩
  · obtain ⟨q, hq, sh, pins, hpm, hok⟩ := forall₂_left fa hm
    obtain ⟨a1, a2, -⟩ := shardBoundsLeafF_closed fuel hS hS2w (hPinsOf hpm) (wfH.2 hd hm) (wfP.2 q hq) hok
    obtain ⟨-, hcap, -, hcw, hlt⟩ := wfH.2 hd hm
    have hsub : ∀ xs ∈ hd.claims.toL, xs ∈ (batchClaims B.headers).toL := by
      intro xs hx; rw [batchClaims_toL]; exact List.mem_flatMap.mpr ⟨hd, hm, hx⟩
    have hlen : hd.claims.toL.length < 2 ^ 32 := by
      have := length_le_flatMap (f := fun hd : ShardHeader => hd.claims.toL) hm
      rw [← batchClaims_toL] at this; have := hcl.1; omega
    exact ⟨a1, hcap, a2, ⟨hlen, fun xs hx => ⟨hcl.2 xs (hsub xs hx), (hcw.2 xs hx).2⟩⟩, hlt⟩
  · obtain ⟨⟨-, hu⟩, hlt, hok, hgl⟩ := wfM.2 m hm
    exact ⟨⟨by rw [hargs m hm]; omega, hu⟩, hlt, hok, hgl⟩
  · obtain ⟨hd, hd_mem, sh, pins, hpm, hok⟩ := forall₂_right fa hm
    exact (shardBoundsLeafF_closed fuel hS hS2w (hPinsOf hpm) (wfH.2 hd hd_mem) (wfP.2 q hm) hok).2.2
  · rcases wfN with ⟨h0, hN⟩ | ⟨h1, hNw⟩
    · exact .inl ⟨h0, hN⟩
    · refine .inr ⟨h1, ?_⟩
      have hpo : pinsOk S.circuits S.prepIndices B.headers B.pinned = 1 := by
        rcases pinsOk_bit S.circuits S.prepIndices B.headers B.pinned with e | e
        · exfalso; apply hch; simp [batchChallengesF, h1, e]
        · exact e
      obtain ⟨hl, hall⟩ := pinsOk_accept _ _ _ _ hpo
      refine ⟨by omega, fun ess hm => ?_⟩
      obtain ⟨hd, -, hsp⟩ := hall ess hm
      obtain ⟨hrows, hrow⟩ := shardPinsOk_accept _ _ _ _ hsp
      have hc := hS.2.2.2.2.2.2.2.2.1
      refine ⟨by omega, fun es he => ⟨?_, (hNw.2 ess hm).2 es he |>.2⟩⟩
      obtain ⟨c, hcm, o, e⟩ := hrow es he
      have hw := hS.widths c hcm
      rw [extGlListLen_eq_pins] at e
      rw [e]; unfold pinnedWidth; split <;> omega

/-- **Every batch accepted by `verifyBatchWithFloorF fuel 1`** (on a key with `SysOk` and
`stage2Width < 2 ^ 18`, and short claims) satisfies `ProofDes.BatchProofWf (2 ^ 32)`. -/
theorem batchProofWf_of_acceptF {fuel : Nat} {S : SysKey} {B : BatchProof}
    (hacc : (verifyBatchWithFloorF fuel 1 S B).ok = 1) (hS : SysOk S)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hcl : ClaimsShort (batchClaims B.headers))
    (wf : ProofDes.BatchProofOk S.params.pinning B) :
    ProofDes.BatchProofWf (2 ^ 32) S.params.pinning B := by
  obtain ⟨hn, hpl, hpr, hch, hsh⟩ := verifyBatchF_accept hacc
  exact batchProofWf_of_shardsF hn hpl hpr hch hsh hS hS2w hcl wf

/-! ## `ValidBytes` of `encodeBatchProof` and `verifyBatchBytesCoreF` -/

private theorem validBytes_u64BytesOnto {u : U64Bytes} {t : ByteList}
    (hu : U64Ok u) (ht : ValidBytes t) : ValidBytes (u64BytesOnto u t) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hu
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, ht⟩

private theorem validBytes_u64BytesOfNat (n : Nat) {t : ByteList} (ht : ValidBytes t) :
    ValidBytes (u64BytesOnto (u64BytesOfNat n) t) := by
  refine validBytes_u64BytesOnto ?_ ht
  simp only [U64Ok, u64BytesOfNat, StarkWire.byteOf_eq]; omega

private theorem validBytes_u64BytesOfU32 (n : Nat) {t : ByteList} (ht : ValidBytes t) :
    ValidBytes (u64BytesOnto (u64BytesOfU32 n) t) := by
  refine validBytes_u64BytesOnto ?_ ht
  simp only [U64Ok, u64BytesOfU32, StarkWire.byteOf_eq]; omega

private theorem validBytes_encodeCountOnto (n : Nat) {t : ByteList} (ht : ValidBytes t) :
    ValidBytes (encodeCountOnto n t) := by
  unfold encodeCountOnto
  exact validBytes_u64BytesOfU32 n ht

private theorem validBytes_encodeExtGlOnto (e : ExtGl) {t : ByteList} (ht : ValidBytes t) :
    ValidBytes (encodeExtGlOnto e t) := by
  unfold encodeExtGlOnto
  exact validBytes_u64BytesOfNat e.c0 (validBytes_u64BytesOfNat e.c1 (validBytes_u64BytesOfNat e.c2 ht))

private theorem validBytes_encodeU8VecBodyOnto : ∀ (xs : NatList) {t : ByteList},
    ValidBytes t → ValidBytes (encodeU8VecBodyOnto xs t)
  | .nil, _, ht => ht
  | .cons b rest, _, ht => ⟨Nat.mod_lt b (by omega), validBytes_encodeU8VecBodyOnto rest ht⟩

private theorem validBytes_encodeU8VecOnto (xs : NatList) {t : ByteList} (ht : ValidBytes t) :
    ValidBytes (encodeU8VecOnto xs t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeU8VecBodyOnto xs ht)

private theorem validBytes_digestBytesOnto {d : DigestBytes} {t : ByteList}
    (hd : Refine.DigestOk d) (ht : ValidBytes t) : ValidBytes (digestBytesOnto d t) :=
  validBytes_u64BytesOnto hd.1 (validBytes_u64BytesOnto hd.2.1
    (validBytes_u64BytesOnto hd.2.2.1 (validBytes_u64BytesOnto hd.2.2.2 ht)))

private theorem validBytes_encodeDigestVecBodyOnto : ∀ (ds : DigestBytesList) {t : ByteList},
    (∀ d ∈ digestsL ds, Refine.DigestOk d) → ValidBytes t →
    ValidBytes (encodeDigestVecBodyOnto ds t)
  | .nil, _, _, ht => ht
  | .cons d rest, _, hd, ht =>
    validBytes_digestBytesOnto (hd d (by simp [digestsL]))
      (validBytes_encodeDigestVecBodyOnto rest (fun x hx => hd x (by simp [digestsL, hx])) ht)

private theorem validBytes_encodeDigestVecOnto {ds : DigestBytesList} {t : ByteList}
    (hd : ∀ d ∈ digestsL ds, Refine.DigestOk d) (ht : ValidBytes t) :
    ValidBytes (encodeDigestVecOnto ds t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeDigestVecBodyOnto ds hd ht)

private theorem validBytes_encodeCapVecBodyOnto : ∀ (cs : MerkleCapList) {t : ByteList},
    (∀ c ∈ capsL cs, ∀ d ∈ digestsL c, Refine.DigestOk d) → ValidBytes t →
    ValidBytes (encodeCapVecBodyOnto cs t)
  | .nil, _, _, ht => ht
  | .cons c rest, _, hc, ht =>
    validBytes_encodeDigestVecOnto (hc c (by simp [capsL]))
      (validBytes_encodeCapVecBodyOnto rest (fun x hx => hc x (by simp [capsL, hx])) ht)

private theorem validBytes_encodeCapVecOnto {cs : MerkleCapList} {t : ByteList}
    (hc : ∀ c ∈ capsL cs, ∀ d ∈ digestsL c, Refine.DigestOk d) (ht : ValidBytes t) :
    ValidBytes (encodeCapVecOnto cs t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeCapVecBodyOnto cs hc ht)

private theorem validBytes_encodeExtVecBodyOnto : ∀ (es : ExtGlList) {t : ByteList},
    ValidBytes t → ValidBytes (encodeExtVecBodyOnto es t)
  | .nil, _, ht => ht
  | .cons e rest, _, ht => validBytes_encodeExtGlOnto e (validBytes_encodeExtVecBodyOnto rest ht)

private theorem validBytes_encodeExtVecOnto (es : ExtGlList) {t : ByteList} (ht : ValidBytes t) :
    ValidBytes (encodeExtVecOnto es t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeExtVecBodyOnto es ht)

private theorem validBytes_encodeExtVecVecBodyOnto : ∀ (ess : ExtGlListList) {t : ByteList},
    ValidBytes t → ValidBytes (encodeExtVecVecBodyOnto ess t)
  | .nil, _, ht => ht
  | .cons es rest, _, ht =>
    validBytes_encodeExtVecOnto es (validBytes_encodeExtVecVecBodyOnto rest ht)

private theorem validBytes_encodeExtVecVecOnto (ess : ExtGlListList) {t : ByteList}
    (ht : ValidBytes t) : ValidBytes (encodeExtVecVecOnto ess t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeExtVecVecBodyOnto ess ht)

private theorem validBytes_encodeOpenedRoundBodyOnto : ∀ (r : OpenedRound) {t : ByteList},
    ValidBytes t → ValidBytes (encodeOpenedRoundBodyOnto r t)
  | .nil, _, ht => ht
  | .cons m rest, _, ht =>
    validBytes_encodeExtVecVecOnto m (validBytes_encodeOpenedRoundBodyOnto rest ht)

private theorem validBytes_encodeOpenedRoundOnto (r : OpenedRound) {t : ByteList}
    (ht : ValidBytes t) : ValidBytes (encodeOpenedRoundOnto r t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeOpenedRoundBodyOnto r ht)

private theorem validBytes_u64ListOnto : ∀ (xs : U64List) {t : ByteList},
    (∀ u ∈ xs.toL, U64Ok u) → ValidBytes t → ValidBytes (u64ListOnto xs t)
  | .nil, _, _, ht => ht
  | .cons u rest, _, hu, ht =>
    validBytes_u64BytesOnto (hu u (by simp [U64List.toL]))
      (validBytes_u64ListOnto rest (fun x hx => hu x (by simp [U64List.toL, hx])) ht)

private theorem validBytes_encodeU64ListWithLenOnto {xs : U64List} {t : ByteList}
    (hu : ∀ u ∈ xs.toL, U64Ok u) (ht : ValidBytes t) :
    ValidBytes (encodeU64ListWithLenOnto xs t) :=
  validBytes_encodeCountOnto _ (validBytes_u64ListOnto xs hu ht)

private theorem validBytes_encodeClaimsBodyOnto : ∀ (xss : U64ListList) {t : ByteList},
    (∀ xs ∈ xss.toL, ∀ u ∈ xs.toL, U64Ok u) → ValidBytes t →
    ValidBytes (encodeClaimsBodyOnto xss t)
  | .nil, _, _, ht => ht
  | .cons xs rest, _, hu, ht =>
    validBytes_encodeU64ListWithLenOnto (hu xs (by simp [U64ListList.toL]))
      (validBytes_encodeClaimsBodyOnto rest (fun y hy => hu y (by simp [U64ListList.toL, hy])) ht)

private theorem validBytes_encodeU64ListListOnto {xss : U64ListList} {t : ByteList}
    (hu : ∀ xs ∈ xss.toL, ∀ u ∈ xs.toL, U64Ok u) (ht : ValidBytes t) :
    ValidBytes (encodeU64ListListOnto xss t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeClaimsBodyOnto xss hu ht)

private theorem validBytes_encodeU64List3BodyOnto : ∀ (xsss : U64List3) {t : ByteList},
    (∀ xss ∈ u64sssL xsss, ∀ xs ∈ xss.toL, ∀ u ∈ xs.toL, U64Ok u) → ValidBytes t →
    ValidBytes (encodeU64List3BodyOnto xsss t)
  | .nil, _, _, ht => ht
  | .cons xss rest, _, hu, ht =>
    validBytes_encodeU64ListListOnto (hu xss (by simp [u64sssL]))
      (validBytes_encodeU64List3BodyOnto rest (fun y hy => hu y (by simp [u64sssL, hy])) ht)

private theorem validBytes_encodeU64List3Onto {xsss : U64List3} {t : ByteList}
    (hu : ∀ xss ∈ u64sssL xsss, ∀ xs ∈ xss.toL, ∀ u ∈ xs.toL, U64Ok u) (ht : ValidBytes t) :
    ValidBytes (encodeU64List3Onto xsss t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeU64List3BodyOnto xsss hu ht)

private theorem validBytes_encodeBatchOpeningsBodyOnto : ∀ (bos : BatchMultiOpeningList) {t : ByteList},
    (∀ bo ∈ openingsL bos, ProofDes.BatchOpeningWf (2 ^ 32) bo) → ValidBytes t →
    ValidBytes (encodeBatchOpeningsBodyOnto bos t)
  | .nil, _, _, ht => ht
  | .cons bo rest, _, hbo, ht =>
    have hb0 := hbo bo (by simp [openingsL])
    validBytes_encodeU64List3Onto (fun xss hx xs hxs => ((hb0.1.2 xss hx).2 xs hxs).2)
      (validBytes_encodeDigestVecOnto hb0.2.2
        (validBytes_encodeBatchOpeningsBodyOnto rest
          (fun x hx => hbo x (by simp [openingsL, hx])) ht))

private theorem validBytes_encodeBatchOpeningsOnto {bos : BatchMultiOpeningList} {t : ByteList}
    (hbo : ∀ bo ∈ openingsL bos, ProofDes.BatchOpeningWf (2 ^ 32) bo) (ht : ValidBytes t) :
    ValidBytes (encodeBatchOpeningsOnto bos t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeBatchOpeningsBodyOnto bos hbo ht)

private theorem validBytes_encodeCommitStepsBodyOnto : ∀ (sts : CommitPhaseMultiStepList) {t : ByteList},
    (∀ st ∈ stepsL sts, ProofDes.CommitStepWf (2 ^ 32) st) → ValidBytes t →
    ValidBytes (encodeCommitStepsBodyOnto sts t)
  | .nil, _, _, ht => ht
  | .cons st rest, _, hst, ht =>
    have hs0 := hst st (by simp [stepsL])
    ⟨Nat.mod_lt _ (by omega), validBytes_encodeExtVecVecOnto st.siblingValues
      (validBytes_encodeDigestVecOnto hs0.2.2.2
        (validBytes_encodeCommitStepsBodyOnto rest
          (fun x hx => hst x (by simp [stepsL, hx])) ht))⟩

private theorem validBytes_encodeCommitStepsOnto {sts : CommitPhaseMultiStepList} {t : ByteList}
    (hst : ∀ st ∈ stepsL sts, ProofDes.CommitStepWf (2 ^ 32) st) (ht : ValidBytes t) :
    ValidBytes (encodeCommitStepsOnto sts t) :=
  validBytes_encodeCountOnto _ (validBytes_encodeCommitStepsBodyOnto sts hst ht)

private theorem validBytes_encodeFriProofOnto {fp : FriProof} {t : ByteList}
    (hf : ProofDes.FriProofWf (2 ^ 32) fp) (ht : ValidBytes t) :
    ValidBytes (encodeFriProofOnto fp t) := by
  have capOk : ∀ {c : DigestBytesList}, ProofDes.CapWf c → ∀ d ∈ digestsL c, Refine.DigestOk d := by
    intro c ⟨d, heq, hdok⟩ x hx; rw [heq] at hx; simp [digestsL] at hx; subst hx; exact hdok
  exact validBytes_encodeCapVecOnto (fun c hc => capOk (hf.1.2 c hc))
    (validBytes_encodeU64ListWithLenOnto hf.2.1.2
      (validBytes_encodeBatchOpeningsOnto hf.2.2.1.2
        (validBytes_encodeCommitStepsOnto hf.2.2.2.1.2
          (validBytes_encodeExtVecOnto fp.finalPoly
            (validBytes_u64BytesOnto hf.2.2.2.2.2 ht)))))

private theorem validBytes_encodePrepOptOnto (po : PreprocessedOpt) {t : ByteList}
    (ht : ValidBytes t) : ValidBytes (encodePrepOptOnto po t) := by
  cases po with
  | noPreprocessed => exact ⟨by omega, ht⟩
  | somePreprocessed r => exact ⟨by omega, validBytes_encodeOpenedRoundOnto r ht⟩

private theorem validBytes_encodeHeadersBodyOnto : ∀ (H : ShardHeaderList) {t : ByteList},
    (∀ hd ∈ headersL H, ProofDes.ShardHeaderWf (2 ^ 32) hd) → ValidBytes t →
    ValidBytes (encodeHeadersBodyOnto H t)
  | .nil, _, _, ht => ht
  | .cons hd rest, _, hH, ht =>
    have h0 := hH hd (by simp [headersL])
    validBytes_encodeU8VecOnto hd.active
      (validBytes_encodeDigestVecOnto (by rcases h0.2.1 with ⟨d, heq, hdok⟩; intro x hx; rw [heq] at hx; simp [digestsL] at hx; subst hx; exact hdok)
        (validBytes_encodeU8VecOnto hd.logDegrees
          (validBytes_encodeU64ListListOnto (fun xs hxs => (h0.2.2.2.1.2 xs hxs).2)
            (validBytes_encodeHeadersBodyOnto rest (fun x hx => hH x (by simp [headersL, hx])) ht))))

private theorem validBytes_encodeMessagesBodyOnto : ∀ (M : BatchMessageList) {t : ByteList},
    (∀ m ∈ messagesL M, ProofDes.BatchMessageWf (2 ^ 32) m) → ValidBytes t →
    ValidBytes (encodeMessagesBodyOnto M t)
  | .nil, _, _, ht => ht
  | .cons m rest, _, hM, ht =>
    have h0 := hM m (by simp [messagesL])
    validBytes_encodeU64ListWithLenOnto h0.1.2
      (validBytes_u64BytesOnto h0.2.2.1
        (validBytes_encodeMessagesBodyOnto rest (fun x hx => hM x (by simp [messagesL, hx])) ht))

private theorem validBytes_encodeShardProofsBodyOnto : ∀ (P : ShardProofList) {t : ByteList},
    (∀ q ∈ proofsL P, ProofDes.ShardProofWf (2 ^ 32) q) → ValidBytes t →
    ValidBytes (encodeShardProofsBodyOnto P t)
  | .nil, _, _, ht => ht
  | .cons q rest, _, hP, ht =>
    have h0 := hP q (by simp [proofsL])
    have capOk : ∀ {c : DigestBytesList}, ProofDes.CapWf c → ∀ d ∈ digestsL c, Refine.DigestOk d := by
      intro c ⟨d, heq, hdok⟩ x hx; rw [heq] at hx; simp [digestsL] at hx; subst hx; exact hdok
    validBytes_encodeU8VecOnto q.active
      (validBytes_encodeDigestVecOnto (capOk h0.2.1.1)
        (validBytes_encodeDigestVecOnto (capOk h0.2.1.2.1)
          (validBytes_encodeDigestVecOnto (capOk h0.2.1.2.2)
            (validBytes_encodeExtVecOnto q.intermediateAccs
              (validBytes_encodeU8VecOnto q.logDegrees
                (validBytes_encodeFriProofOnto h0.2.2.2.2.1
                  (validBytes_encodeOpenedRoundOnto q.quotientOpened
                    (validBytes_encodePrepOptOnto q.preprocessedOpened
                      (validBytes_encodeOpenedRoundOnto q.stage1Opened
                        (validBytes_encodeOpenedRoundOnto q.stage2Opened
                          (validBytes_encodeShardProofsBodyOnto rest
                            (fun x hx => hP x (by simp [proofsL, hx])) ht)))))))))))

/-- Every canonical encoding of a `2 ^ 32`-well-formed batch proof consists exclusively of valid bytes (`< 256`). -/
theorem validBytes_encodeBatchProof {pin : Nat} {B : BatchProof}
    (wf : ProofDes.BatchProofWf (2 ^ 32) pin B) : ValidBytes (encodeBatchProof pin B) := by
  unfold encodeBatchProof
  have hpins : ValidBytes (if pin == 1 then encodeOpenedRoundOnto B.pinned .nil else .nil) := by
    split_ifs
    · exact validBytes_encodeOpenedRoundOnto B.pinned trivial
    · trivial
  exact validBytes_encodeCountOnto _ (validBytes_encodeHeadersBodyOnto B.headers wf.1.2
    (validBytes_encodeCountOnto _ (validBytes_encodeMessagesBodyOnto B.messages wf.2.1.2
      (validBytes_encodeCountOnto _ (validBytes_encodeShardProofsBodyOnto B.proofs wf.2.2.1.2 hpins)))))

private theorem ofBytes_byteListToUInt8List : ∀ {bs : ByteList},
    ValidBytes bs → WireBridge.ofBytes (byteListToUInt8List bs) = bs
  | .nil, _ => rfl
  | .cons b rest, ⟨hb, hr⟩ => by
    simp only [byteListToUInt8List, WireBridge.ofBytes, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb,
      ofBytes_byteListToUInt8List hr]

private theorem verifyBatchWithFloorF_claims_eq {fuel : Nat} {S : SysKey} {B : BatchProof}
    (hAcc : (verifyBatchWithFloorF fuel 1 S B).ok = 1) :
    (verifyBatchWithFloorF fuel 1 S B).claims = batchClaims B.headers := by
  unfold verifyBatchWithFloorF at hAcc ⊢
  dsimp only at hAcc ⊢
  set numShards := shardHeaderListLen B.headers
  by_cases h1 : (numShards == 0 || decide (numShards > 65536)) = true; · simp [h1] at hAcc
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h2 : (shardProofListLen B.proofs != numShards) = true; · simp [h2] at hAcc
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h3 : (lookupsCountOk S.circuits == 0) = true; · simp [h3] at hAcc
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h3b : (circuitCallPullsOk S.circuits == 0) = true; · simp [h3b] at hAcc
  simp only [h3b, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h4 : (batchRowsOk (circuitRowWeights S.circuits) B.headers 0 == 0) = true; · simp [h4] at hAcc
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h5 : (rowBudgetOkWithFloor 1 S B.headers == 0) = true; · simp [h5] at hAcc
  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h6 : (assertClosurePairs B.messages u64Zero u64Zero 0 == 0) = true; · simp [h6] at hAcc
  simp only [h6, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h6b : (assertNoForbiddenMemseg S.circuits == 0) = true; · simp [h6b] at hAcc
  simp only [h6b, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  set romWidths := systemRomWidths S.circuits
  set cw := assertClosureWidthsLoop B.messages romWidths 0
  by_cases h7 : (cw.fst == 0 || decide (cw.snd > numShards * natListLen romWidths)) = true; · simp [h7] at hAcc
  simp only [h7, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  by_cases h7b : (assertUnsegmentedRomShardsOk S.circuits B.headers == 0) = true; · simp [h7b] at hAcc
  simp only [h7b, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  set bch := batchChallengesF fuel S B.headers B.messages B.pinned
  by_cases h8 : (bch.ok == 0) = true; · simp [h8] at hAcc
  simp only [h8, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  set mAcc := messagesAcc extZero B.messages bch.lch bch.fch
  by_cases h9 : (mAcc.ok == 0) = true; · simp [h9] at hAcc
  simp only [h9, Bool.false_eq_true, ↓reduceIte] at hAcc ⊢
  set total := verifyShardsWithFloorF fuel 1 S B.headers B.proofs B.pinned 0
    bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc
  by_cases h10 : (total.ok == 0 || extIsZero total.lastAcc == 0) = true; · simp [h10] at hAcc
  simp only [h10, Bool.false_eq_true, ↓reduceIte]

/-- **From an accepted batch to a canonical `ByteArray` accepted by `verifyBatchBytesCoreF fuel 1`**:
combines `batchProofWf_of_acceptF`, `ProofDes.readBatchProof_encode`, and `validBytes_encodeBatchProof`. -/
theorem verifyBatchBytesCoreF_of_accept {fuel : Nat} {kb cb : ByteList} {B : BatchProof}
    (hSys : (readSystem kb).ok = 1) (hCl : (readClaims cb).ok = 1)
    (hBok : ProofDes.BatchProofOk (readSystem kb).val.params.pinning B)
    (hAcc : (verifyBatchWithFloorF fuel 1 (readSystem kb).val B).ok = 1)
    (hSame : assertSameClaims (verifyBatchWithFloorF fuel 1 (readSystem kb).val B).claims
      (readClaims cb).val = 1)
    (hShort : ClaimsShort (readClaims cb).val) :
    ∃ pb : ByteArray,
      readBatchProof (readSystem kb).val.params.pinning (WireBridge.ofBytes pb.data.toList) =
        { ok := 1, val := B, rest := .nil } ∧
      verifyBatchBytesCoreF fuel 1 kb cb (WireBridge.ofBytes pb.data.toList) = 1 := by
  obtain ⟨hSok, -, hS2w, -, -⟩ := readSystem_extra_ok hSys
  have hBclaims := verifyBatchWithFloorF_claims_eq hAcc
  rw [hBclaims] at hSame
  have hBshort : ClaimsShort (batchClaims B.headers) := by
    have hfa := assertSameClaims_lengths _ _ hSame
    refine ⟨by rw [hfa.length_eq]; exact hShort.1, fun c hc => ?_⟩
    obtain ⟨c', hc', heq⟩ := forall₂_left hfa hc
    rw [heq]; exact hShort.2 c' hc'
  have wf32 := batchProofWf_of_acceptF hAcc hSok hS2w hBshort hBok
  have hrt := Refine.ProofDes.readBatchProof_encode (le_refl (2 ^ 32)) wf32
  have hvb := validBytes_encodeBatchProof wf32
  let pb : ByteArray := ⟨(byteListToUInt8List (encodeBatchProof (readSystem kb).val.params.pinning B)).toArray⟩
  have hpb : WireBridge.ofBytes pb.data.toList = encodeBatchProof (readSystem kb).val.params.pinning B := by
    simpa [pb] using ofBytes_byteListToUInt8List hvb
  refine ⟨pb, by rw [hpb]; exact hrt, ?_⟩
  unfold verifyBatchBytesCoreF
  simp only [hSys, hCl, hpb, hrt, hAcc, hBclaims, hSame, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]

/-- info: 'Refine.StarkVerifier.readSystem_extra_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readSystem_extra_ok

/-- info: 'Refine.StarkVerifier.closurePairsBoundsLeaf_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closurePairsBoundsLeaf_closed

/-- info: 'Refine.StarkVerifier.shardBoundsLeafF_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardBoundsLeafF_closed

/-- info: 'Refine.StarkVerifier.batchProofWf_of_acceptF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchProofWf_of_acceptF

/-- info: 'Refine.StarkVerifier.verifyBatchBytesCoreF_of_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesCoreF_of_accept

end Refine.StarkVerifier
