import IxCCAiur.Compression.Refine.Aggr.Final
import Ix.Aggr.Protocol

/-! The two addresses in an actual host identity, including all bytes.
The public eight-word projection of the historical entry alone does
not identify the blob. These facts concern the blob's actual bytes. -/

set_option autoImplicit false

namespace Refine.Aggr

open B2M16 (Addr64 addr64OfList addr64OfList_toList_eq_take addr64_toList_inj
  allowedV64 allowedA64 b2m16Addr b2m16Addr_eq_b2m16Pure)

private theorem read_key (key : ByteArray) :
    addr64OfList (Address.b2m16 key).hash.data.toList = b2m16Addr key.data.toList := by
  have h : (Address.b2m16 key).hash.data.toList.length = 64 := by
    rw [Array.length_toList]
    exact Address.b2m16Pure_size key
  exact addr64_toList_inj (by
    rw [addr64OfList_toList_eq_take h.ge, List.take_of_length_le h.le, b2m16Addr_eq_b2m16Pure]
    rfl)

private theorem key_list (vm aggr : List UInt8) (vi ai : List UInt8)
    (v : vm.length = 64) (a : aggr.length = 64) (i : vi.length = 8) :
    let bytes := vm ++ vi ++ aggr ++ ai
    bytes.take 64 = vm ∧ (bytes.drop 72).take 64 = aggr := by
  dsimp only
  constructor
  · rw [List.append_assoc, List.append_assoc, ← v, List.take_left]
  · have offset : (vm ++ vi).length = 72 := by simp [v, i]
    rw [List.append_assoc, ← offset, List.drop_left, ← a, List.take_left]

/-- The addresses at offsets 0 and 72 of the host's 144-byte identity
are exactly the full key addresses checked in the child loader. -/
theorem allowedBlob_keys (vm aggr : ByteArray) (vi ai : Nat) :
    let blob := (_root_.Aggr.allowedBlob vm vi aggr ai).data.toList
    blob.length = 144 ∧ allowedV64 blob = b2m16Addr vm.data.toList ∧
      allowedA64 blob = b2m16Addr aggr.data.toList := by
  have size (key : ByteArray) : (Address.b2m16 key).hash.data.toList.length = 64 := by
    rw [Array.length_toList]
    exact Address.b2m16Pure_size key
  have index (n : Nat) : (_root_.MultiStark.u64le n).toList.length = 8 := by
    simp [_root_.MultiStark.u64le]
  have sides := key_list _ _ _ (_root_.MultiStark.u64le ai).toList
    (size vm) (size aggr) (index vi)
  simp only [_root_.Aggr.allowedBlob, _root_.Aggr.allowedOfDigests, Array.toList_append,
    allowedV64, allowedA64]
  exact ⟨by simp only [List.length_append, size, index],
    (congrArg addr64OfList sides.1).trans (read_key vm),
    (congrArg addr64OfList sides.2).trans (read_key aggr)⟩

private theorem host_address {x y : ByteArray}
    (eq : b2m16Addr x.data.toList = b2m16Addr y.data.toList) :
    Address.b2m16 x = Address.b2m16 y := by
  have e := congrArg Vector.toList eq
  rw [b2m16Addr_eq_b2m16Pure, b2m16Addr_eq_b2m16Pure] at e
  have h : (Address.b2m16Pure x).hash.data = (Address.b2m16Pure y).hash.data := by
    simpa using congrArg List.toArray e
  exact congrArg Address.mk (congrArg ByteArray.mk h)

/-- Exact host interpretation of the pinned branch of child acceptance.
An external dynamic-link child belongs to the other branch. -/
theorem PinnedChild64.hostKeys {vm aggr : ByteArray} {vi ai : Nat}
    {n : ByteArray × ByteArray × ByteArray}
    (ok : PinnedChild64
      (allowedV64 (_root_.Aggr.allowedBlob vm vi aggr ai).data.toList)
      (allowedA64 (_root_.Aggr.allowedBlob vm vi aggr ai).data.toList) n) :
    (Address.b2m16 n.1 = Address.b2m16 vm ∨ Address.b2m16 n.1 = Address.b2m16 aggr) ∧
    CoreAccepted n := by
  obtain ⟨_, v, a⟩ := allowedBlob_keys vm aggr vi ai
  rw [v, a] at ok
  exact ⟨ok.1.imp host_address host_address, ok.2⟩

/-- info: 'Refine.Aggr.PinnedChild64.hostKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PinnedChild64.hostKeys

end Refine.Aggr
