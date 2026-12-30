import IxCCAiur.Compression.Refine.Aggr.FixedInputs
import IxCCAiur.Compression.Refine.Aggr.FixedRomPull
import IxCCAiur.Compression.Refine.Aggr.FixedWeights
import IxCCAiur.Compression.Refine.Aggr.FixedWidths

/-! # Fixed table checks on the batch recovered from the controller -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedPolicy

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier

/-- Validate the four maps, their readers, and both width checks in the
same prepared program. The executable check needs no proof bytes. -/
def check (s : Source F) (tbl : FlatIxvmTables) : Bool :=
  FixedLookup.check s tbl && FixedScan.check s && FixedRom.check s &&
  FixedWidths.check s tbl.circuits.size

variable {s : Source F} {tbl : FlatIxvmTables} {cs : List (Call F)}

theorem rows (checked : check s tbl = true) : FixedRom.Rows s tbl cs := by
  simp only [check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨ok, scan⟩, _⟩, _⟩ := checked
  have maps := ok
  simp only [FixedLookup.check, Bool.and_eq_true] at maps
  constructor
  · intro i h t c calls hi _ ob
    exact FixedMaps.circuit maps.1.1.1.1.1 hi ob
  · intro i row h t f w calls hi _ ob
    obtain ⟨_, base, start, rem⟩ := FixedMaps.bounds maps.1.1.1.1.1 hi
    have bound : Canon (row.getD 5 0 + row.getD 6 0) := by
      have : p = 18446744069414584321 := rfl
      unfold Canon
      omega
    have got : (Value.tuple [f, w] : SourceValue F) = FixedScan.value (FixedRom.width tbl row) :=
      FixedScan.result (tbl := tbl) scan bound (fun hil => FixedLookup.lookup ok base hil) ob
    cases eq : FixedRom.width tbl row with
    | none =>
      rw [eq] at got
      simp only [FixedScan.value, Value.tuple.injEq, List.cons.injEq, and_true] at got
      simp [FixedRom.WidthMatches, got.1]
    | some n =>
      rw [eq] at got
      simp only [FixedScan.value, Value.tuple.injEq, List.cons.injEq, and_true] at got
      exact ⟨got.1, got.2, FixedScan.canon_of_nodes (fun hn => FixedLookup.constCanon ok hn) eq⟩

/-- The two closure-width conditions of the pinned verifier follow from
the observed fixed execution. The actual count and every accepted width
are read from the same key used in the table checks. -/
theorem widths {B : BatchProof} {h t : Heap F} (checked : check s tbl = true)
    (ok : ProofDes.BatchProofOk 1 B) (steps : FixedBatch.Steps s B h t cs) :
    (assertClosureWidthsLoop B.messages (fixedRomWidths tbl) 0).fst ≠ 0 ∧
    (assertClosureWidthsLoop B.messages (fixedRomWidths tbl) 0).snd ≤
      shardHeaderListLen B.headers * natListLen (fixedRomWidths tbl) := by
  have all := checked
  simp only [check, FixedLookup.check, Bool.and_eq_true] at all
  obtain ⟨_, _, _, _, _, ob, _, _, finish⟩ := FixedWidths.of_steps all.2 ok steps
  exact finish _ (FixedRom.widths all.1.2 (FixedMaps.count all.1.1.1.1.1.1.1.1) (rows checked) ob)

/-- info: 'Refine.Aggr.FixedPolicy.widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms widths

end Refine.Aggr.FixedPolicy

/-! # From static key checks to the fixed verifier's weighted row test -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedPolicy

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier

variable {s : Source F} {tbl : FlatIxvmTables} {cs : List (Call F)}

/-- The checks on the weight and width paths share a single pass over
the large graph-node and ID tables. -/
def sourceChecks (s : Source F) (tbl : FlatIxvmTables) : Bool :=
  FixedInputs.check s tbl && FixedScan.check s && FixedRom.check s &&
  FixedWidths.check s tbl.circuits.size && FixedRows.check s tbl.circuits.size &&
  FixedWeights.check s && FixedWeights.bounds tbl && FixedUnseg.check s &&
  FixedPulls.check s && FixedInputs.callCheck s && FixedRomPull.check s && FixedRomPull.bounds tbl

theorem romReads (checked : FixedLookup.check s tbl = true) : FixedRomPull.Reads s tbl := by
  have ck := checked
  simp only [FixedLookup.check, Bool.and_eq_true] at ck
  exact ⟨fun h => FixedMaps.lookup ck.1.1.1.1.1 h,
    fun h => FixedMaps.index ck.1.1.1.1.1 h, fun h ob => (FixedMaps.read ck.1.1.1.2 h ob).2,
    fun a i => FixedLookup.node checked a i, fun h => FixedLookup.constCanon checked h⟩

private theorem limits {i : Nat} {row : Array Nat} (maps : FixedMaps.check s tbl = true)
    (hi : tbl.circuits[i]? = some row) :
    row.getD 0 0 < 2 ^ 32 ∧ Canon (row.getD 5 0 + row.getD 6 0) := by
  obtain ⟨_, base, start, rem⟩ := FixedMaps.bounds maps hi
  exact ⟨base, by unfold Canon; rw [p_eq]; omega⟩

theorem weights (checked : sourceChecks s tbl = true) : FixedWeights.Rows s tbl cs := by
  simp only [sourceChecks, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨inputs, scan, _, _, _, _, _, unseg, pulls, call, rom, offsets⟩ := checked
  have ok := FixedInputs.checked inputs
  have ck := ok
  simp only [FixedLookup.check, Bool.and_eq_true] at ck
  have maps := ck.1.1.1.1.1
  constructor
  · intro i h t c calls hi _ ob
    exact FixedMaps.circuit maps hi ob
  · intro i row h t f w calls hi _ ob
    obtain ⟨base, bound⟩ := limits maps hi
    have got : (Value.tuple [f, w] : SourceValue F) = FixedScan.value (FixedWeights.memWidth tbl row) :=
      FixedScan.result (tbl := tbl) scan bound (fun hil => FixedLookup.lookup ok base hil) ob
    cases eq : FixedWeights.memWidth tbl row with
    | none =>
      rw [eq] at got
      simp only [FixedScan.value, Value.tuple.injEq, List.cons.injEq, and_true] at got
      exact got.1
    | some n =>
      rw [eq] at got
      simp only [FixedScan.value, Value.tuple.injEq, List.cons.injEq, and_true] at got
      exact ⟨got.1, got.2, FixedScan.canon_of_nodes (fun hn => FixedLookup.constCanon ok hn) eq⟩
  · intro i row h t v calls hi _ ob
    obtain ⟨base, bound⟩ := limits maps hi
    refine ⟨FixedPulls.result (tbl := tbl) pulls bound
      (fun hil => FixedInputs.pull inputs call base hil) ob, ?_⟩
    exact lt_of_le_of_lt (FixedPulls.bound _ _ _ _) (lt_of_le_of_lt (Nat.le_add_left _ _) bound)
  · intro i row h t f w calls hi _ ob
    obtain ⟨base, bound⟩ := limits maps hi
    have canon : FixedUnseg.WidthsCanon tbl (row.getD 0 0) :=
      FixedUnseg.widthsCanon_of_nodes (fun hn => FixedLookup.constCanon ok hn)
    have got : (Value.tuple [f, w] : SourceValue F) = FixedUnseg.value (FixedWeights.romWidth tbl row) :=
      FixedUnseg.result unseg bound (fun hi => FixedRomPull.result rom offsets (romReads ok) base hi) canon ob
    cases eq : FixedWeights.romWidth tbl row with
    | none =>
      rw [eq] at got
      simp only [FixedUnseg.value, Value.tuple.injEq, List.cons.injEq, and_true] at got
      exact got.1
    | some n =>
      rw [eq] at got
      simp only [FixedUnseg.value, Value.tuple.injEq, List.cons.injEq, and_true] at got
      exact ⟨got.1, got.2, FixedUnseg.canon_of_widths canon eq⟩

/-- Discharge both table-dependent premises of the pinned verifier on the
actual trace. No equality of the generic mirror's row weights is needed. -/
theorem tableFacts {B : BatchProof} {h t : Heap F} {kb : ByteArray}
    (checked : sourceChecks s tbl = true) (shared : FixedSource.check s = true)
    (key : FixedChild.checkKey kb = true) (table : FixedChild.tableFor kb = some tbl)
    (valid : ProofDes.BatchProofOk 1 B) (steps : FixedBatch.Steps s B h t cs) :
    FixedBatch.TableFacts tbl B := by
  have ck := checked
  simp only [sourceChecks, Bool.and_eq_true, and_assoc] at ck
  obtain ⟨inputs, scan, rom, widthsOk, rowsOk, weight, bounded, _⟩ := ck
  have ok := FixedInputs.checked inputs
  have wc : check s tbl = true := by simp [check, ok, scan, rom, widthsOk]
  obtain ⟨width, count⟩ := widths wc valid steps
  obtain ⟨_, k, found, _, checks⟩ := FixedChild.checkKey_spec.mp key
  rw [table] at found
  cases found
  have keyFacts := checks
  simp only [FixedChild.keyChecks, Bool.and_eq_true] at keyFacts
  obtain ⟨ws, hw⟩ := fixedRowWeightsWithRom_of_cover keyFacts.1.1.1.2
  refine ⟨⟨ws, hw, FixedRows.rows_of_steps rowsOk shared checks hw steps ?_⟩, width, count⟩
  intro a b wv calls _ ob
  simp only [FixedLookup.check, Bool.and_eq_true] at ok
  obtain ⟨ws', eq, rep⟩ := FixedWeights.weights weight bounded
    (FixedMaps.count ok.1.1.1.1.1) (weights checked) ob
  rw [hw] at eq
  cases eq
  exact rep

/-- info: 'Refine.Aggr.FixedPolicy.tableFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tableFacts

end Refine.Aggr.FixedPolicy

/-! # Fixed leaf extraction with the actual table checks -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedPolicy

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge
open Refine.Aggr.B2M16 (Addr64 RepAddr64 b2m16Addr)
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)

/-- Evaluate the static controller and table checks on a single program. -/
def programChecks (s : Source F) (tbl : FlatIxvmTables) : Bool :=
  FixedBatch.sourceChecks s (FixedBatch.tableDigest tbl) && sourceChecks s tbl

/-- One observed kind 0 dispatch yields a batch with a matching public claim.
Its charges and closure widths follow from the checked populated tables.
Weak pinned verification still needs the three fixed call refinements,
system reader and aggregate proof buffer limit. -/
theorem extract {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {d : Addr64} {idx : Nat} {key dv da ai ad out : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (checks : programChecks s tbl = true) (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h d dv) (index : Canon idx)
    (ob : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV idx, ai, ad] h out h' cs)
    (bound : FieldArgsBounded cs callBound) :
    d = b2m16Addr kb.data.toList ∧
    ∃ (cb : ByteArray) (B : BatchProof) (c : U64List) (m t : Heap F) (vc : List (Call F)),
      FixedBatch.ReadFacts cb B ∧ checkClaim idx cb = true ∧
      CompressWrapPure.batchClaims B.headers = .cons c .nil ∧
      out = wordsV (aggrClaimDigest c 2) ∧ WordsCanon (aggrClaimDigest c 2) ∧
      FixedBatch.Steps s B m t vc ∧ vc ⊆ cs ∧ FieldArgsBounded vc callBound ∧
      FixedBatch.TableFacts tbl B ∧
      ((readSystem (ofBytes kb.data.toList)).ok = 1 → FixedBatch.FixedCalls s kb B vc →
       ProofDes.szBatch 1 B < 2 ^ 40 →
       (FixedBatch.encoded B).size = ProofDes.szBatch 1 B ∧
       verifyBatchBytesPinnedWeak kb cb (FixedBatch.encoded B) = true) := by
  obtain ⟨src, tables⟩ := Bool.and_eq_true_iff.mp checks
  rw [FixedBatch.tableDigest_eq table] at src
  obtain ⟨pin, cb, B, c, m, t, vc, read, claim, same, eq, words, steps, sub, fields, finish⟩ :=
    FixedBatch.extract src hdv index ob bound
  simp only [FixedBatch.sourceChecks, Bool.and_eq_true] at src
  have facts := tableFacts tables src.1.1.1.2 valid table read.batch steps
  refine ⟨pin, cb, B, c, m, t, vc, read, claim, same, eq, words, steps, sub, fields, facts, ?_⟩
  intro sys calls size
  obtain ⟨n, _, accepted⟩ := finish valid sys (FixedBatch.calculations steps calls)
  exact ⟨n, accepted tbl table facts klen size⟩

/-- info: 'Refine.Aggr.FixedPolicy.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract

end Refine.Aggr.FixedPolicy
