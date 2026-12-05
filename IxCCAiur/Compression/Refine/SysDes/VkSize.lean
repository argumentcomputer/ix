import IxCCAiur.Compression.WireBridge.Key
import Mathlib.Tactic.SplitIfs

/-! The dense key uses `u16` counts for nodes, constraint roots, lookups and
lookup arguments. These bounds keep the canonical graph hash input within
the native BLAKE3 length bound even when every count is maximal. -/

set_option autoImplicit false

namespace Refine.SysDes

open StarkWire
open WireBridge (sysLookupListToList)

private theorem u16Value_lt (s : ByteList) : (readU16LE s).val < 65536 := by
  cases s with
  | nil => decide
  | cons a s =>
    cases s with
    | nil => simp [readU16LE, readLeNatAux]
    | cons b rest =>
      simp only [readU16LE, readLeNatAux]
      split_ifs <;> dsimp only <;> omega

private theorem readNodes_count (s : ByteList) (n idx : Nat) :
    sysNodeListLen (readSysNodesN s n idx).val ≤ n := by
  induction n generalizing s idx with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [readSysNodesN]
    split
    · simp [sysNodeListLen]
    · have h := ih (readOneSysNode s idx).rest (idx + 1)
      simp only [sysNodeListLen]
      omega

private theorem readIds_count (s : ByteList) (n : Nat) :
    natListLen (readNodeIdsN s n).val ≤ n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [readNodeIdsN]
    split
    · simp [natListLen]
    · have h := ih (readU16LE s).rest
      simp only [natListLen]
      omega

private theorem readLookup_argCount (s : ByteList) :
    natListLen (readSysLookup s).val.args < 65536 := by
  unfold readSysLookup
  dsimp only
  split
  · decide
  · split
    · decide
    · exact Nat.lt_of_le_of_lt (readIds_count _ _) (u16Value_lt _)

private theorem readLookups_counts (s : ByteList) (n : Nat) :
    sysLookupListLen (readSysLookupsN s n).val ≤ n ∧
      ∀ lk ∈ sysLookupListToList (readSysLookupsN s n).val, natListLen lk.args < 65536 := by
  induction n generalizing s with
  | zero => simp [readSysLookupsN, sysLookupListLen, sysLookupListToList]
  | succ n ih =>
    simp only [readSysLookupsN]
    split
    · simp [sysLookupListLen, sysLookupListToList]
    · obtain ⟨hc, ha⟩ := ih (readSysLookup s).rest
      refine ⟨?_, ?_⟩
      · simp only [sysLookupListLen]
        omega
      · simpa [sysLookupListToList] using And.intro (readLookup_argCount s) ha

/-- Each decoded sequence is bounded by its own two-byte count, including
the argument sequence inside each lookup. -/
theorem readSysCircuit_count_bounds {s : ByteList} {c : SysCircuit} {lp : Nat}
    {lim : U64List} {rest : ByteList}
    (hr : readSysCircuit s = { ok := 1, val := c, limbs := lim, rest, prefixLen := lp }) :
    sysNodeListLen c.nodes < 65536 ∧ natListLen c.zeros < 65536 ∧
      sysLookupListLen c.lookups < 65536 ∧
      ∀ lk ∈ sysLookupListToList c.lookups, natListLen lk.args < 65536 := by
  unfold readSysCircuit at hr
  dsimp only at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · have hv := congrArg ParseCircuit.val hr
      dsimp only at hv
      rw [← hv]
      exact ⟨Nat.lt_of_le_of_lt (readNodes_count _ _ _) (u16Value_lt _),
        Nat.lt_of_le_of_lt (readIds_count _ _) (u16Value_lt _),
        Nat.lt_of_le_of_lt (readLookups_counts _ _).1 (u16Value_lt _),
        (readLookups_counts _ _).2⟩

private theorem u32Length (n : Nat) (t : ByteList) :
    byteListLen (vkU32Onto n t) = 4 + byteListLen t := by
  simp only [vkU32Onto, u32Onto, byteListLen]
  omega

private theorem u64Length (n : Nat) (t : ByteList) :
    byteListLen (vkU64Onto n t) = 8 + byteListLen t := by
  simp only [vkU64Onto, u64BytesOnto, byteListLen]
  omega

private theorem nodeLength (nd : SysNode) (t : ByteList) :
    byteListLen (vkNodeOnto nd t) ≤ byteListLen t + 9 := by
  cases nd <;> simp only [vkNodeOnto, u32Length, u64Length, byteListLen] <;> omega

private theorem nodesLength (ns : SysNodeList) (ds : NatList) (idx lp : Nat) (t : ByteList) :
    byteListLen (vkNodesOnto ns ds idx lp t).bytes ≤ byteListLen t + 9 * sysNodeListLen ns := by
  induction ns generalizing ds idx with
  | nil => simp [vkNodesOnto, sysNodeListLen]
  | cons nd ns ih =>
    simp only [vkNodesOnto]
    split
    · simp [byteListLen]
    · have h := ih (.cons (vkNodeDegree nd ds idx) ds) (idx + 1)
      have h' := nodeLength nd (vkNodesOnto ns (.cons (vkNodeDegree nd ds idx) ds) (idx + 1) lp t).bytes
      simp only [sysNodeListLen, Nat.mul_add]
      omega

private theorem idsLength (ids : NatList) (t : ByteList) :
    byteListLen (vkIdsOnto ids t) = 4 * natListLen ids + byteListLen t := by
  induction ids with
  | nil => simp [vkIdsOnto, natListLen]
  | cons i ids ih =>
    simp only [vkIdsOnto, u32Length, ih, natListLen, Nat.mul_add]
    omega

private theorem lookupsLength (ls : SysLookupList) (t : ByteList)
    (ha : ∀ lk ∈ sysLookupListToList ls, natListLen lk.args < 65536) :
    byteListLen (vkLookupsOnto ls t) ≤ byteListLen t + 262156 * sysLookupListLen ls := by
  induction ls with
  | nil => simp [vkLookupsOnto, sysLookupListLen]
  | cons l ls ih =>
    simp only [sysLookupListToList, List.forall_mem_cons] at ha
    have h := ih ha.2
    simp only [vkLookupsOnto, u32Length, u64Length, idsLength, sysLookupListLen, Nat.mul_add]
    omega

/-- The metadata contributes 108 bytes, each node at most nine, and each
constraint or lookup argument index four. A lookup also carries 12 bytes for
its multiplicity and argument count. -/
theorem vkCircuitOnto_size {s : ByteList} {c : SysCircuit} {lp : Nat} {lim : U64List}
    {rest tail : ByteList}
    (hr : readSysCircuit s = { ok := 1, val := c, limbs := lim, rest, prefixLen := lp }) :
    byteListLen (vkCircuitOnto c lp (sysLookupListLen c.lookups) tail).bytes ≤
      byteListLen tail + 2^36 := by
  obtain ⟨hn, hz, hl, ha⟩ := readSysCircuit_count_bounds hr
  have hlookup := lookupsLength c.lookups tail ha
  have hnodes := nodesLength c.nodes .nil 0 lp
    (vkU64Onto (natListLen c.zeros) (vkIdsOnto c.zeros
      (vkU64Onto (sysLookupListLen c.lookups) (vkLookupsOnto c.lookups tail))))
  simp only [u64Length, idsLength] at hnodes
  simp only [vkCircuitOnto, u64Length, u32Length]
  omega


private theorem readCircuit_ok_one {s : ByteList} (h : (readSysCircuit s).ok ≠ 0) :
    (readSysCircuit s).ok = 1 := by
  unfold readSysCircuit at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- Accumulating the material of `n` dense circuit records adds at most
`n * 2^36` bytes. A failed parse can only shorten the result. -/
theorem readSysCircuitsN_material_size (s : ByteList) (n : Nat) :
    byteListLen (readSysCircuitsN s n).material.bytes ≤ n * 2^36 := by
  induction n generalizing s with
  | zero => simp [readSysCircuitsN, byteListLen]
  | succ n ih =>
    simp only [readSysCircuitsN]
    split
    · simp [byteListLen]
    · rename_i hn
      simp only [beq_iff_eq] at hn
      have h1 := readCircuit_ok_one hn
      have he : readSysCircuit s = { ok := 1, val := (readSysCircuit s).val,
          limbs := (readSysCircuit s).limbs, rest := (readSysCircuit s).rest,
          prefixLen := (readSysCircuit s).prefixLen } := by
        rw [← h1]
      have ht := ih (readSysCircuit s).rest
      have hc := vkCircuitOnto_size
        (tail := (readSysCircuitsN (readSysCircuit s).rest n).material.bytes) he
      simp only [Nat.succ_mul]
      omega

/-- The canonical prefix (extension degree, modulus tag and circuit count)
adds 17 bytes. The wire's `u16` circuit count keeps the whole BLAKE3 input
strictly below the native byte-length limit. -/
theorem readSysCircuitsN_hash_input_size (s : ByteList) {n : Nat} (hn : n < 65536) :
    byteListLen (vkU64Onto 3 (.cons 2 (vkU64Onto n (readSysCircuitsN s n).material.bytes))) <
      2^64 := by
  have h := readSysCircuitsN_material_size s n
  simp only [u64Length, byteListLen]
  omega

end Refine.SysDes
