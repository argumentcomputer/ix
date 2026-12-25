import IxCCAiur.Compression.WireBridge.FixedChildCore
import IxCCAiur.Compression.WireBridge.FixedChildRows
import IxCCAiur.Compression.WireBridge.FixedMessages

/-! # Executable checks for a fixed IxVM child

Read the key, claims and pinned batch once. Use the fixed table for row
charges and closure widths. The checked headers and the proof bytes that
supply the challenges are those of the same decoded batch.

This entry checks the mathematical model. Key authentication, agreement
between the supplied table and key, and the refinement from an accepting
compiled fixed controller to this entry are separate obligations.
-/

set_option autoImplicit false

namespace WireBridge.FixedChild

open StarkWire CompressWrapPure CompressWrapSpec
open MultiStark.FixedIxvmKey (FlatIxvmTables)

private def checkRows (tbl : FlatIxvmTables) (headers : ShardHeaderList) : Bool :=
  match fixedRowWeightsWithRom tbl with
  | none => false
  | some ws => batchRowsOk ws headers 0 == 1

private def checkWidths (tbl : FlatIxvmTables) (b : BatchProof) : Bool :=
  let widths := fixedRomWidths tbl
  let checks := assertClosureWidthsLoop b.messages widths 0
  checks.fst != 0 && decide (checks.snd ≤ shardHeaderListLen b.headers * natListLen widths)

private def checkShards (m : SysKey) (b : BatchProof) : Bool :=
  let ch := challenge m b
  ch.ok == 1 &&
    let start := messagesAcc extZero b.messages ch.lch ch.fch
    start.ok == 1 &&
      let result := verifyShardsWithFloor 1 m b.headers b.proofs b.pinned 0
        ch.input ch.lch ch.fch ch.z0 start.lastAcc
      result.ok == 1 && extIsZero result.lastAcc == 1

private def checkBatch (tbl : FlatIxvmTables) (m : SysKey) (cs : U64ListList)
    (b : BatchProof) : Bool :=
  let count := shardHeaderListLen b.headers
  let single := AggregatePure.aggrOnlyClaim cs
  count != 0 && decide (count ≤ 65536) && shardProofListLen b.proofs == count &&
    single.ok == 1 && u64ListLen single.claim == 10 &&
    assertSameClaims (batchClaims b.headers) cs == 1 &&
    checkRows tbl b.headers && rowBudgetOk m b.headers == 1 &&
    assertClosurePairs b.messages u64Zero u64Zero 0 == 1 &&
    checkWidths tbl b && checkShards m b

/-- Check a fixed child using the table's weights including unsegmented ROM
charges. Reject failed reads before examining the fields they returned. -/
def checkEntry (tbl : FlatIxvmTables) (kb cb pb : ByteArray) : Bool :=
  let c := ofBytes cb.data.toList
  let cr := readClaims c
  cr.ok == 1 &&
    let p := ofBytes pb.data.toList
    let pr := readBatchProof 1 p
    pr.ok == 1 &&
      let k := ofBytes kb.data.toList
      let kr := readSystem k
      kr.ok == 1 && VerifierEntries.streamsFit k c p &&
        checkBatch tbl kr.val cr.val pr.val

variable {tbl : FlatIxvmTables} {kb cb pb : ByteArray}

private theorem checkRows_iff {headers : ShardHeaderList} :
    checkRows tbl headers = true ↔
      ∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ batchRowsOk ws headers 0 = 1 := by
  cases h : fixedRowWeightsWithRom tbl <;> simp [checkRows, h]

private theorem checkShards_iff {m : SysKey} {b : BatchProof} :
    checkShards m b = true ↔
      (challenge m b).ok = 1 ∧ (initial m b).ok = 1 ∧
      (total m b).ok = 1 ∧ extIsZero (total m b).lastAcc = 1 := by
  simp only [checkShards, Bool.and_eq_true, beq_iff_eq]

/-- Exact conjunction checked by the entry. Every fixed-table check uses
the same messages and headers as the common shard run. -/
theorem checkEntry_iff : checkEntry tbl kb cb pb = true ↔
    Run kb cb pb ∧
      (∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ batchRowsOk ws (proof pb).headers 0 = 1) ∧
      (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).fst ≠ 0 ∧
      (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).snd ≤
        shardHeaderListLen (proof pb).headers * natListLen (fixedRomWidths tbl) := by
  simp only [checkEntry, checkBatch, checkWidths, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, checkRows_iff, checkShards_iff, and_assoc]
  constructor
  · rintro ⟨cr, pr, kr, fit, pos, cap, count, only, width, same, rows, budget, pairs,
      cw, bound, ch, init, done, zero⟩
    exact ⟨⟨kr, cr, pr, fit, pos, cap, count, budget, pairs, ch, init, done, zero,
      same, only, width⟩, rows, cw, bound⟩
  · rintro ⟨r, rows, cw, bound⟩
    exact ⟨r.claimRead, r.batchRead, r.keyRead, r.fit, r.nonempty, r.cap, r.count, r.only,
      r.width, r.same, rows, r.budget, r.pairs, cw, bound, r.challenges, r.messages,
      r.accepted, r.balanced⟩

theorem checkEntry_spec (ok : checkEntry tbl kb cb pb = true) :
    Run kb cb pb ∧
      (∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ batchRowsOk ws (proof pb).headers 0 = 1) ∧
      (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).fst ≠ 0 ∧
      (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).snd ≤
        shardHeaderListLen (proof pb).headers * natListLen (fixedRomWidths tbl) :=
  checkEntry_iff.mp ok

/-- Once a proof has passed, no alternative key or table can make that
proof certify a different decoded claim array. The statement concerns
decoded claims, without assuming a unique byte encoding. -/
theorem reject_claim_change {tbl' : FlatIxvmTables} {kb' cb' : ByteArray}
    (ok : checkEntry tbl kb cb pb = true)
    (changed : Cryptix.CertiFRI.P3.Wire.decodeClaims cb ≠ Cryptix.CertiFRI.P3.Wire.decodeClaims cb') :
    checkEntry tbl' kb' cb' pb = false := by
  apply Bool.eq_false_iff.mpr
  intro other
  obtain ⟨a, ha, _, hc⟩ := (checkEntry_spec ok).1.decoded
  obtain ⟨b, hb, _, hd⟩ := (checkEntry_spec other).1.decoded
  cases ha.symm.trans hb
  exact changed (hc.trans hd.symm)

theorem reject_empty_claims (tbl : FlatIxvmTables) (kb pb : ByteArray) :
    checkEntry tbl kb ByteArray.empty pb = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := (checkEntry_spec ok).1.claimRead
  have bad : (readClaims (ofBytes ByteArray.empty.data.toList)).ok = 0 := rfl
  exact Nat.zero_ne_one (bad.symm.trans h)

theorem reject_empty_proof (tbl : FlatIxvmTables) (kb cb : ByteArray) :
    checkEntry tbl kb cb ByteArray.empty = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := (checkEntry_spec ok).1.batchRead
  have bad : (readBatchProof 1 (ofBytes ByteArray.empty.data.toList)).ok = 0 := rfl
  exact Nat.zero_ne_one (bad.symm.trans h)

/-- Even a correctly encoded empty claim vector cannot discharge the
single-claim requirement. -/
theorem reject_zero_claims (tbl : FlatIxvmTables) (kb pb : ByteArray) :
    checkEntry tbl kb ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩ pb = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := (checkEntry_spec ok).1.only
  have bad : (AggregatePure.aggrOnlyClaim (claims ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩)).ok = 0 := rfl
  exact Nat.zero_ne_one (bad.symm.trans h)

theorem reject_failed_weights (failed : fixedRowWeightsWithRom tbl = none) :
    checkEntry tbl kb cb pb = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, hw, _⟩ := (checkEntry_spec ok).2.1
  cases failed.symm.trans hw

/-- info: 'WireBridge.FixedChild.checkEntry_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkEntry_iff

/-- info: 'WireBridge.FixedChild.checkEntry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkEntry_spec

/-- info: 'WireBridge.FixedChild.reject_claim_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reject_claim_change

/-- info: 'WireBridge.FixedChild.reject_empty_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reject_empty_claims

/-- info: 'WireBridge.FixedChild.reject_empty_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reject_empty_proof

/-- info: 'WireBridge.FixedChild.reject_zero_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reject_zero_claims

/-- info: 'WireBridge.FixedChild.reject_failed_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reject_failed_weights

end WireBridge.FixedChild
