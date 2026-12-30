import Ix.Cert.Aggr.FixedIxvmKey
import IxCCAiur.Compression.WireBridge.BatchRows

/-! # Fixed IxVM child row bounds

Enumerate the fixed table model in circuit order and check every weight
against the decoded pinned key. Failure to compute any weight rejects the
key. This comparison is independent of the generic verifier's lane counter.

The controller can charge extra lanes for an unsegmented ROM. The second
bridge therefore allows an actual list of larger charges. Relating an
execution of the controller to those charges and to the checked headers
is a separate obligation.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open MultiStark.FixedIxvmKey
open Ix.Cert.Aggr (circuitRowWeightFixedModel)

/-- Enumerate the fixed table from circuit `i` for exactly `rem` rows. -/
def fixedRowWeightsFrom (tbl : FlatIxvmTables) (i : Nat) : Nat → Option NatList
  | 0 => some .nil
  | rem + 1 => do
    let w ← circuitRowWeightFixedModel tbl i
    let ws ← fixedRowWeightsFrom tbl (i + 1) rem
    return .cons w ws

def fixedRowWeights (tbl : FlatIxvmTables) : Option NatList :=
  fixedRowWeightsFrom tbl 0 tbl.circuits.size

/-- Exact comparison includes circuit count and circuit order. -/
def fixedWeightsCover (tbl : FlatIxvmTables) (k : Key) : Bool :=
  match fixedRowWeights tbl with
  | none => false
  | some ws => natListToList ws == k.circuits.toList.map Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight

/-- Apply the checked row accumulator to the fixed model charges. -/
def batchRowsOkFixed (tbl : FlatIxvmTables) (mh : ShardHeaderList) : Bool :=
  match fixedRowWeights tbl with
  | none => false
  | some ws => batchRowsOk ws mh 0 == 1

variable {tbl : FlatIxvmTables} {k : Key} {ws : NatList}
  {mh : ShardHeaderList} {pre : Stark.BatchPreamble Goldilocks Digest}

theorem fixedWeightsCover_iff :
    fixedWeightsCover tbl k = true ↔
      ∃ ws, fixedRowWeights tbl = some ws ∧
        natListToList ws = k.circuits.toList.map Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight := by
  cases he : fixedRowWeights tbl <;> simp [fixedWeightsCover, he]

theorem fixedWeightsCover_with_commit (tbl : FlatIxvmTables) (k : Key)
    (pc : Option (Array Digest)) :
    fixedWeightsCover tbl { k with preprocessedCommit := pc } = fixedWeightsCover tbl k := rfl

private theorem weightsFrom_spec {i rem : Nat}
    (h : fixedRowWeightsFrom tbl i rem = some ws) :
    (natListToList ws).length = rem ∧
      ∀ j, j < rem → (natListToList ws)[j]? = circuitRowWeightFixedModel tbl (i + j) := by
  induction rem generalizing i ws with
  | zero =>
    simp only [fixedRowWeightsFrom, Option.some.injEq] at h
    subst ws
    simp [natListToList]
  | succ rem ih =>
    cases he : circuitRowWeightFixedModel tbl i with
    | none => simp [fixedRowWeightsFrom, he] at h
    | some w =>
      cases ht : fixedRowWeightsFrom tbl (i + 1) rem with
      | none => simp [fixedRowWeightsFrom, he, ht] at h
      | some rest =>
        simp [fixedRowWeightsFrom, he, ht] at h
        subst ws
        obtain ⟨hl, hget⟩ := ih ht
        refine ⟨by simp [natListToList, hl], ?_⟩
        rintro (_ | j) hj
        · exact he.symm
        · simpa [natListToList, Nat.add_assoc, Nat.add_comm 1] using
            hget j (Nat.lt_of_succ_lt_succ hj)

/-- The check pins every in-range fixed table charge to the corresponding
decoded circuit, including the last one. -/
theorem fixedWeightsCover_spec (h : fixedWeightsCover tbl k = true) :
    tbl.circuits.size = k.circuits.size ∧
    ∀ i (hi : i < k.circuits.size),
      circuitRowWeightFixedModel tbl i = some (Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight k.circuits[i]) := by
  obtain ⟨ws, hw, he⟩ := fixedWeightsCover_iff.mp h
  obtain ⟨hlen, hget⟩ := weightsFrom_spec hw
  rw [he, List.length_map, Array.length_toList] at hlen
  refine ⟨hlen.symm, fun i hi => ?_⟩
  have e := hget i (hlen ▸ hi)
  simpa [he, Array.getElem?_eq_getElem hi] using e.symm

theorem fixedRowWeights_length (cover : fixedWeightsCover tbl k = true)
    (hw : fixedRowWeights tbl = some ws) :
    (natListToList ws).length = k.circuits.size := by
  obtain ⟨_, hw', he⟩ := fixedWeightsCover_iff.mp cover
  cases hw'.symm.trans hw
  rw [he, List.length_map, Array.length_toList]

theorem fixedRowWeights_len (cover : fixedWeightsCover tbl k = true)
    (hw : fixedRowWeights tbl = some ws) :
    natListLen ws = k.circuits.size := by
  rw [← fixedRowWeights_length cover hw]
  clear cover hw
  induction ws <;> simp_all [natListLen, natListToList, Nat.add_comm]

private theorem lift_charges {actual : List Nat} {cs : List KeyCircuit}
    (h : LRel (· ≤ ·) (cs.map Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight) actual) :
    LRel (fun w kc => Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight kc ≤ w) actual cs := by
  induction cs generalizing actual with
  | nil => cases actual <;> exact h
  | cons c cs ih =>
    cases actual with
    | nil => contradiction
    | cons w rest => exact ⟨h.1, ih h.2⟩

/-- The controller may increase charges, but it must retain all circuits
in order. Only the fixed table comparison and the related headers are needed. -/
theorem batchRowsOk_of_fixed_dominating {actual : NatList}
    (cover : fixedWeightsCover tbl k = true) (hw : fixedRowWeights tbl = some ws)
    (hdom : LRel (· ≤ ·) (natListToList ws) (natListToList actual))
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (rows : batchRowsOk actual mh 0 = 1) :
    Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true := by
  obtain ⟨_, hw', he⟩ := fixedWeightsCover_iff.mp cover
  cases hw'.symm.trans hw
  rw [he] at hdom
  have hsum := batchRowsOk_sum _ mh 0 rows (by decide)
  have hle := rows_sum_le _ k (lift_charges hdom) _ _ hH (batchRowsOk_shards _ mh 0 rows)
  rw [Nat.zero_add] at hsum
  unfold Ix.Cert.MultiStark.Pinned.batchRowsOk
  rw [decide_eq_true_eq, show Ix.Cert.MultiStark.MAX_BATCH_ROWS = maxBatchRows by decide]
  exact Nat.le_trans hle hsum

theorem batchRowsOk_of_fixed_weights
    (cover : fixedWeightsCover tbl k = true) (hw : fixedRowWeights tbl = some ws)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (rows : batchRowsOk ws mh 0 = 1) :
    Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true := by
  refine batchRowsOk_of_fixed_dominating cover hw ?_ hH rows
  suffices ∀ xs : List Nat, LRel (· ≤ ·) xs xs from this _
  intro xs
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨Nat.le_refl x, ih⟩

theorem batchRowsOk_of_fixed
    (cover : fixedWeightsCover tbl k = true)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (rows : batchRowsOkFixed tbl mh = true) :
    Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true := by
  obtain ⟨ws, hw, _⟩ := fixedWeightsCover_iff.mp cover
  simp only [batchRowsOkFixed, hw, beq_iff_eq] at rows
  exact batchRowsOk_of_fixed_weights cover hw hH rows

/-- Use the same bytes to construct both the fixed table and the pinned key. -/
def fixedWeightsCoverBytes (raw : ByteArray) : Bool :=
  match parseIxvmKey raw, decodeKey raw with
  | .ok pk, some key =>
    fixedWeightsCover (FlatIxvmTables.ofParsed pk (Address.blake3Pure raw).hash) key
  | _, _ => false

theorem fixedWeightsCoverBytes_iff {raw : ByteArray} :
    fixedWeightsCoverBytes raw = true ↔
      ∃ pk key, parseIxvmKey raw = .ok pk ∧ decodeKey raw = some key ∧
        fixedWeightsCover (FlatIxvmTables.ofParsed pk (Address.blake3Pure raw).hash) key = true := by
  cases hp : parseIxvmKey raw <;> cases hk : decodeKey raw <;>
    simp [fixedWeightsCoverBytes, hp, hk]

/-! ## Additional charge in the unsegmented ROM branch -/

/-- Natural-number model of `lookup_rom_pull_width_fixed`. The first two
arguments must be the ROM channel tag and the width. The multiplicity must
be a negation or a subtraction from a constant zero. -/
def fixedRomPullWidth (tbl : FlatIxvmTables) (base li : Nat) : Option Nat := do
  let lk ← tbl.lookups[li]?
  let mult ← tbl.nodes[base + lk.multiplicity]?
  match mult with
  | .neg _ => pure ()
  | .sub z _ =>
    let .const 0 ← tbl.nodes[base + z]? | none
    pure ()
  | _ => none
  guard (3 ≤ lk.argCount)
  let a0 ← tbl.ids[lk.argBase]?
  let a1 ← tbl.ids[lk.argBase + 1]?
  let .const 2 ← tbl.nodes[base + a0]? | none
  let .const w ← tbl.nodes[base + a1]? | none
  guard (w + 3 = lk.argCount)
  return w

/-- All lookups of this circuit must be ROM pulls of the same width. -/
def fixedUnsegRomWidth (tbl : FlatIxvmTables) (base start count : Nat) : Option Nat := do
  let n + 1 := count | none
  let w ← fixedRomPullWidth tbl base start
  guard ((List.range n).all fun i => fixedRomPullWidth tbl base (start + 1 + i) == some w)
  return w

/-- The extra charge can only apply to a circuit with zero preprocessed
height and no segmented memory lookup. -/
def fixedRomCharge (tbl : FlatIxvmTables) (i : Nat) : Nat :=
  match tbl.circuits[i]? with
  | none => 0
  | some row =>
    let base := row.getD 0 0
    let start := row.getD 5 0
    let count := row.getD 6 0
    if row.getD 10 0 != 0 ||
        (Ix.Cert.Aggr.circuitMemsegWidthFixedModel tbl base start count).isSome then 0
    else
      match fixedUnsegRomWidth tbl base start count with
      | none => 0
      | some w =>
        let lanes := Ix.Cert.MultiStark.romLanes w
        if row.getD 8 0 == 1 + lanes * (w + 2) then lanes else 0

def fixedRowWeightWithRom (tbl : FlatIxvmTables) (i : Nat) : Option Nat :=
  (circuitRowWeightFixedModel tbl i).map fun w => max (fixedRomCharge tbl i) w

private def addRomCharges (tbl : FlatIxvmTables) (i : Nat) : NatList → NatList
  | .nil => .nil
  | .cons w rest => .cons (max (fixedRomCharge tbl i) w) (addRomCharges tbl (i + 1) rest)

/-- Add ROM charges only after the base model has accepted every circuit.
A failing call-pull bound remains a failure even in a ROM circuit. -/
def fixedRowWeightsWithRom (tbl : FlatIxvmTables) : Option NatList :=
  (fixedRowWeights tbl).map (addRomCharges tbl 0)

private theorem addRomCharges_ge (tbl : FlatIxvmTables) (i : Nat) (ws : NatList) :
    LRel (· ≤ ·) (natListToList ws) (natListToList (addRomCharges tbl i ws)) := by
  induction ws generalizing i with
  | nil => trivial
  | cons w rest ih => exact ⟨le_max_right _ w, ih _⟩

theorem fixedRowWeightsWithRom_dominates (hw : fixedRowWeightsWithRom tbl = some ws) :
    ∃ base, fixedRowWeights tbl = some base ∧
      LRel (· ≤ ·) (natListToList base) (natListToList ws) := by
  unfold fixedRowWeightsWithRom at hw
  obtain ⟨base, hbase, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨base, hbase, addRomCharges_ge _ _ _⟩

theorem batchRowsOk_of_fixed_with_rom
    (cover : fixedWeightsCover tbl k = true) (hw : fixedRowWeightsWithRom tbl = some ws)
    (hH : LRel HeaderRel (shardHeaderListToList mh) pre.headers.toList)
    (rows : batchRowsOk ws mh 0 = 1) :
    Ix.Cert.MultiStark.Pinned.batchRowsOk k pre = true := by
  obtain ⟨base, hbase, hdom⟩ := fixedRowWeightsWithRom_dominates hw
  exact batchRowsOk_of_fixed_dominating cover hbase hdom hH rows

private theorem addRomCharges_get (tbl : FlatIxvmTables) (i : Nat) (ws : NatList) (j : Nat) :
    (natListToList (addRomCharges tbl i ws))[j]? =
      (natListToList ws)[j]?.map (max (fixedRomCharge tbl (i + j))) := by
  induction ws generalizing i j with
  | nil => simp [addRomCharges, natListToList]
  | cons w rest ih =>
    cases j with
    | zero => rfl
    | succ j => simpa [addRomCharges, natListToList, Nat.add_assoc, Nat.add_comm 1] using ih (i + 1) j

theorem fixedRowWeightsWithRom_spec (hw : fixedRowWeightsWithRom tbl = some ws) :
    (natListToList ws).length = tbl.circuits.size ∧
    ∀ i, i < tbl.circuits.size → (natListToList ws)[i]? = fixedRowWeightWithRom tbl i := by
  unfold fixedRowWeightsWithRom at hw
  obtain ⟨base, hbase, rfl⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨hl, hg⟩ := weightsFrom_spec hbase
  refine ⟨(addRomCharges_ge tbl 0 base).length_eq.symm.trans hl, fun i hi => ?_⟩
  rw [addRomCharges_get, hg i hi, Nat.zero_add]
  rfl

theorem fixedRowWeightsWithRom_length (cover : fixedWeightsCover tbl k = true)
    (hw : fixedRowWeightsWithRom tbl = some ws) :
    (natListToList ws).length = k.circuits.size :=
  (fixedRowWeightsWithRom_spec hw).1.trans (fixedWeightsCover_spec cover).1

/-! ## Model controls -/

/-- Eight zero-minus-variable ROM pulls of width one. The syntactic
negative-variable counter charges one, the ROM branch charges eight. -/
private def romControl : FlatIxvmTables :=
  { (default : FlatIxvmTables) with
    nodes := #[.const 2, .const 1, .const 0, .var 1 0 0, .sub 2 3]
    ids := (List.replicate 8 [0, 1, 3, 3]).flatten.toArray
    lookups := (List.range 8 |>.map fun i => ⟨4, 4 * i, 4⟩).toArray
    circuits := #[#[0, 5, 0, 0, 0, 0, 8, 0, 25, 0, 0, 0, 0]] }

/-- The extra branch must honor the preprocessed height. -/
private def preprocessedControl : FlatIxvmTables :=
  { romControl with circuits := #[#[0, 5, 0, 0, 0, 0, 8, 0, 25, 0, 1, 0, 0]] }

/-- Seventeen negative-variable pulls violate the lane cap even if a
recognizable ROM width and layout are present. -/
private def overflowControl : FlatIxvmTables :=
  { romControl with
    nodes := #[.const 2, .const 1, .const 0, .var 1 0 0, .neg 3]
    ids := (List.replicate 17 [0, 1, 3, 3]).flatten.toArray
    lookups := (List.range 17 |>.map fun i => ⟨4, 4 * i, 4⟩).toArray
    circuits := #[#[0, 5, 0, 0, 0, 0, 17, 0, 25, 0, 0, 0, 0]] }

#guard (fixedRowWeights romControl).map natListToList == some [1]
#guard (fixedRowWeightsWithRom romControl).map natListToList == some [8]
#guard (fixedRowWeightsWithRom preprocessedControl).map natListToList == some [1]
#guard (fixedRowWeightsWithRom overflowControl).isNone
#guard !batchRowsOkFixed overflowControl .nil

/-- info: 'WireBridge.fixedWeightsCover_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedWeightsCover_spec

/-- info: 'WireBridge.fixedWeightsCoverBytes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedWeightsCoverBytes_iff

/-- info: 'WireBridge.fixedRowWeights_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowWeights_length

/-- info: 'WireBridge.fixedRowWeights_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowWeights_len

/-- info: 'WireBridge.batchRowsOk_of_fixed_dominating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchRowsOk_of_fixed_dominating

/-- info: 'WireBridge.batchRowsOk_of_fixed_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchRowsOk_of_fixed_weights

/-- info: 'WireBridge.batchRowsOk_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchRowsOk_of_fixed

/-- info: 'WireBridge.fixedRowWeightsWithRom_dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowWeightsWithRom_dominates

/-- info: 'WireBridge.fixedRowWeightsWithRom_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowWeightsWithRom_spec

/-- info: 'WireBridge.fixedRowWeightsWithRom_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRowWeightsWithRom_length

/-- info: 'WireBridge.batchRowsOk_of_fixed_with_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchRowsOk_of_fixed_with_rom

end WireBridge
