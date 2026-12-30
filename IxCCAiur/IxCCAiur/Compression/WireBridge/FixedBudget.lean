import IxCCAiur.Compression.WireBridge.RowBudget

/-! # Pinned row budgets with a fixed verifier's lane weights

The weighted row cap and CertiFRI's two row sums serve different purposes.
For the sums we only need the header shapes checked by the weighted cap.
Changing the weights preserves the shape test, even when it changes the cap.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The first component checks activation bits and heights independently
of the numeric weights used in the second component. -/
theorem shardRowsCheck_fst_of_length {xs ys : NatList}
    (hlen : (natListToList xs).length = (natListToList ys).length) (active lds : NatList) :
    (shardRowsCheck xs active lds).fst = (shardRowsCheck ys active lds).fst := by
  induction xs generalizing ys active lds with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp [natListToList] at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp [natListToList] at hlen
    | cons y ys =>
      simp only [natListToList, List.length_cons, Nat.succ.injEq] at hlen
      cases active with
      | nil => rfl
      | cons b bs =>
        simp only [shardRowsCheck]
        split
        · rfl
        split
        · exact ih hlen bs lds
        cases lds with
        | nil => rfl
        | cons ld rest =>
          simp only
          split
          · rfl
          exact ih hlen bs rest

private theorem weights_length (cs : SysCircuitList) :
    (natListToList (circuitRowWeights cs)).length = (sysCircuitListToList cs).length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [circuitRowWeights, natListToList, sysCircuitListToList, List.length_cons, ih]

/-- Transfer the pinned row budgets after a successful weighted row check
using any single weight per key circuit. This does not imply acceptance of
the weighted row cap for a different choice of weights. -/
theorem rowBudgetOk_of_weights {m : SysKey} {k : Key} {S : Stark.System Goldilocks Digest}
    {ws : NatList} {mh : ShardHeaderList} {pre : Stark.BatchPreamble Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hB : Ix.Cert.MultiStark.Pinned.pinnedBuild k = some S)
    (hadm : Ix.Cert.MultiStark.Pinned.keyAdmissionOk k = true) (hpin : m.params.pinning = 1)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (hlen : (natListToList ws).length = k.circuits.size)
    (hrows : batchRowsOk ws mh 0 = 1)
    (hbud : rowBudgetOk m mh = 1)
    (hlog : ∀ h ∈ shardHeaderListToList mh, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + m.params.logBlowup ≤ 32) :
    Stark.Admissible.rowBudgetOk S (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds pre = true := by
  have hw : (natListToList (circuitRowWeights m.circuits)).length =
      (natListToList ws).length := by
    rw [weights_length, LRel.length_eq hrel.2.1, Array.length_toList, hlen]
  have hsum := batchBudgetRows_eq_preambleRows hrel hS mh pre.headers.toList hH
    (fun h hm => (shardRowsCheck_fst_of_length hw _ _).trans
      (batchRowsOk_shards ws mh 0 hrows h hm))
  have hc := RowBudgetSpec.rowBudgetOk_implies_circuitBudgetOk m mh hpin k S
    (messageLenMax_eq_lenBound hrel hS) hbud
  rw [hsum] at hc
  have hb := (Ix.Cert.MultiStark.Pinned.circuitBudgetOk_iff_rowBudget hB hadm pre).mp hc
  simp only [Stark.Admissible.rowBudgetOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, hb.1⟩, hb.2⟩
  simp only [Stark.Admissible.logDegreesOk, Array.all_eq_true', decide_eq_true_eq]
  intro h hmem ld hld
  rw [pinnedSystem_maxLogDegree hS, ← hrel.1.1]
  obtain ⟨mh', hmem', hhr⟩ := lrel_mem hH (Array.mem_toList_iff.mpr hmem)
  have hlds : natListToList mh'.logDegrees = h.logDegrees.toList := lrel_eq_iff hhr.2.2.1
  have := hlog mh' hmem' ld (natInList_of_mem (by rw [hlds]; exact Array.mem_toList_iff.mpr hld))
  omega

/-- info: 'WireBridge.shardRowsCheck_fst_of_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardRowsCheck_fst_of_length

/-- info: 'WireBridge.rowBudgetOk_of_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowBudgetOk_of_weights

end WireBridge
