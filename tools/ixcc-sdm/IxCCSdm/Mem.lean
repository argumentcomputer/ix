import Std.Data.ExtHashMap

/-!
# Flat Byte-Addressed Memory (`IxCCSdm.Mem`)

Adapted from AeneasVerif/kraken `Kraken/Mem.lean` (MIT License, commit
`0ed346cb96b11324208bfecc55392edd8e5a25c7`) for the quarantined `tools/ixcc-sdm`
Intel SDM XML execution environment.
-/

set_option autoImplicit false

namespace IxCCSdm

open Std
open Std.ExtHashMap

/-- Partial byte map keyed by `w`-bit addresses; missing key = unmapped (`#PF`). -/
abbrev Mem (w : Nat) := ExtHashMap (BitVec w) UInt8

def Mem.loadBytes {w : Nat} (m : Mem w) (a : BitVec w) (n : Nat) : Option (List UInt8) :=
  ((List.range n).map (fun i => m.get? (a + BitVec.ofNat w i))).mapM id

def Mem.atBytes {w : Nat} (bs : List UInt8) (a : BitVec w) : ExtHashMap (BitVec w) UInt8 :=
  ExtHashMap.ofList (bs.mapIdx (fun i b => (a + BitVec.ofNat w i, b)))

def Mem.storeBytes {w : Nat} (m : Mem w) (a : BitVec w) (bs : List UInt8) : Mem w :=
  m.union (Mem.atBytes bs a)

def Mem.ofByteList (a : BitVec 64) (bs : List UInt8) : Mem 64 :=
  Mem.atBytes bs a

theorem mem_atBytes_iff {w : Nat} (bs : List UInt8) (a : BitVec w) (k : BitVec w) :
    k ∈ Mem.atBytes bs a ↔ ∃ i < bs.length, k = a + BitVec.ofNat w i := by
  simp only [Mem.atBytes, mem_ofList, List.elem_iff, List.mem_map, List.mem_mapIdx,
    Prod.mk.injEq, exists_and_right, exists_eq_right, Prod.exists]
  grind

theorem get?_atBytes {w : Nat} (bs : List UInt8) (a : BitVec w) (p : BitVec w)
    (hw : bs.length ≤ 2 ^ w) :
    (Mem.atBytes bs a)[p]? = bs[(p - a).toNat]? := by
  if h : (p - a).toNat < bs.length then
    rw [List.getElem?_eq_getElem h, Mem.atBytes]
    have h_self : BitVec.ofNat w (p - a).toNat = p - a :=
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
    have hp : p = a + BitVec.ofNat w (p - a).toNat := by
      rw [h_self, BitVec.add_comm, BitVec.sub_add_cancel]
    conv => lhs; rw [hp]
    have h_mem : ⟨a + BitVec.ofNat w (p - a).toNat, bs[(p - a).toNat]⟩ ∈
        bs.mapIdx (fun i b => (a + BitVec.ofNat w i, b)) := by
      rw [List.mem_mapIdx]; exact ⟨_, h, rfl⟩
    apply getElem?_ofList_of_mem (k_beq := by simp) _ h_mem
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_mapIdx] at hi hj
    have hi_w : i < 2 ^ w := Nat.lt_of_lt_of_le hi hw
    have hj_w : j < 2 ^ w := Nat.lt_of_lt_of_le hj hw
    simp only [List.getElem_mapIdx, beq_eq_false_iff_ne, Ne] at *
    intro h_eq
    have h_cancel := congrArg (fun x => (x - a).toNat) h_eq
    simp [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi_w, Nat.mod_eq_of_lt hj_w] at h_cancel
    omega
  else
    rw [ExtHashMap.getElem?_eq_none, List.getElem?_eq_none (by omega)]
    rw [mem_atBytes_iff]; rintro ⟨j, hj, rfl⟩; apply h
    simp (discharger := omega) [BitVec.add_comm a, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    omega

theorem get?_atBytes_idx {w : Nat} (bs : List UInt8) (a : BitVec w) (i : Nat)
    (hi : i < 2 ^ w) (hw : bs.length ≤ 2 ^ w) :
    (Mem.atBytes bs a).get? (a + BitVec.ofNat w i) = bs[i]? := by
  simpa [get?_eq_getElem?, BitVec.add_comm a, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] using get?_atBytes bs a (a + BitVec.ofNat w i) hw

end IxCCSdm
