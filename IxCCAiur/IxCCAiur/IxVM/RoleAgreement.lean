import Ix.IxVM.Consistency.Keys
import IxCK.Kernel.Audit.Axioms
import Batteries.Tactic.OpenPrivate
import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.PartitionGlue

/-! # The two role-table decoders assign identical keys

Read the canonical encoding of the host table through the circuit parser.
Its reverse index remembers the first binding at each address, since the
circuit rejects duplicate addresses before accepting the table.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.RoleAgreement

open Ix.Kernel Wire WireLift IxonWire
open private PartitionGlue.AddrTrieDepthLe PartitionGlue.addrNatInsertAux_depthLe
  PartitionGlue.addrNatDescendRem_insertAux_self PartitionGlue.addrNatDescendRem_insertAux_ne
  PartitionGlue.addrNatLookup_eq_descendRem from IxCCAiur.IxVM.PartitionGlue

private theorem insert {t : AddrNatTrie} (h : PartitionGlue.AddrTrieDepthLe 6 t) (k : DigestWords) (v : Nat) :
    PartitionGlue.AddrTrieDepthLe 6 (addrNatInsert t k v) ∧
    addrNatLookup (addrNatInsert t k v) k = v := by
  unfold addrNatInsert
  cases t with
  | empty =>
    refine ⟨trivial, ?_⟩
    simp only [addrNatLookup, addrNatLookupLeaf, (digestWordsEq_iff k k).mpr rfl]
  | leaf _ _ | branch _ _ _ _ | bucket _ =>
    refine ⟨PartitionGlue.addrNatInsertAux_depthLe k v 6 _ h, ?_⟩
    rw [PartitionGlue.addrNatLookup_eq_descendRem]
    exact PartitionGlue.addrNatDescendRem_insertAux_self k v 6 _ h

private theorem other {k k' : DigestWords} (hne : k ≠ k') (t : AddrNatTrie) (v : Nat) :
    addrNatLookup (addrNatInsert t k' v) k = addrNatLookup t k := by
  unfold addrNatInsert
  cases t with
  | empty =>
    have h : digestWordsEq k' k = false := by
      cases he : digestWordsEq k' k with
      | false => rfl
      | true => exact (hne (digestWordsEq_eq_true he).symm).elim
    simp only [addrNatLookup, addrNatLookupLeaf, h]
  | leaf _ _ | branch _ _ _ _ | bucket _ =>
    rw [PartitionGlue.addrNatLookup_eq_descendRem, PartitionGlue.addrNatLookup_eq_descendRem]
    exact PartitionGlue.addrNatDescendRem_insertAux_ne hne v 6 _

private theorem parseAddress {a : Address} (hw : a.hash.size = 32) (rest : List UInt8) :
    parseAddrWords (byteListOfUInt8List (RoleTable.encAddr a ++ rest)) =
      ⟨true, digestWordsOfAddress a, byteListOfUInt8List rest⟩ := by
  have hl : byteListLen (byteListOfByteArray a.hash) = 32 := by rw [byteListLen_ofByteArray, hw]
  have hp := (parseAddrWords_of_prefix (rest := .nil) (byteListOk_ofByteArray a.hash) hl).2.2
  rw [byteListAppend_nil_right] at hp
  have heq : digestWordsToByteList (digestWordsOfAddress a) = byteListOfUInt8List (RoleTable.encAddr a) := hp
  rw [byteListOfUInt8List_append, ← heq]
  exact parseAddrWords_prependDigestWords (digestWordsOk_ofAddress hw) _

private def lookupCode (xs : List (Role × Address)) (a : Address) : Nat :=
  match xs.find? (·.2 == a) with
  | some (r, _) => r.idx + 1
  | none => 0

private theorem bindings (a : Address) (ha : a.hash.size = 32) (suffixBytes : List UInt8)
    (xs : List (Role × Address)) (hw : ∀ b ∈ xs, b.2.hash.size = 32)
    (rev : List WRoleBinding) (tr : AddrNatTrie) (roles : IdxDigestTree) (dup : Bool)
    (hd : PartitionGlue.AddrTrieDepthLe 6 tr)
    (p : ParseRoleBindings)
    (h : parseRoleBindingsAux rev tr roles dup xs.length
      (byteListOfUInt8List (xs.flatMap RoleTable.encBound ++ suffixBytes)) = p)
    (hu : p.hasDupAddr = false) :
    dup = false ∧ addrNatLookup p.byAddr (digestWordsOfAddress a) =
      if addrNatLookup tr (digestWordsOfAddress a) = 0 then lookupCode xs a
      else addrNatLookup tr (digestWordsOfAddress a) := by
  induction xs generalizing rev tr roles dup with
  | nil =>
    cases h
    refine ⟨hu, ?_⟩
    dsimp only [List.length_nil, parseRoleBindingsAux]
    split
    · exact ‹_›
    · rfl
  | cons b xs ih =>
    obtain ⟨r, b⟩ := b
    have hb := hw (r, b) List.mem_cons_self
    have hidx : Nat.blt r.idx 111 = true := by
      exact Nat.ble_eq_true_of_le (Role.idx_lt r)
    simp only [List.flatMap_cons, RoleTable.encBound, List.cons_append, List.append_assoc,
      byteListOfUInt8List, List.length_cons, parseRoleBindingsAux, parseU8, RoleTable.idx_toUInt8,
      hidx, Bool.true_and, parseAddress hb] at h
    obtain ⟨hdepth, hself⟩ := insert hd (digestWordsOfAddress b) (r.idx + 1)
    obtain ⟨hdup, hl⟩ := ih (fun c hc => hw c (.tail _ hc)) _ _ _ _ hdepth h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at hdup
    refine ⟨hdup.1, ?_⟩
    rw [hl]
    by_cases he : b = a
    · subst b
      rw [hself, hdup.2]
      simp [lookupCode]
    · have hne : digestWordsOfAddress a ≠ digestWordsOfAddress b := by
        intro heq
        exact he ((addressOfDigestWords_ofAddress hb).symm.trans
          ((congrArg addressOfDigestWords heq.symm).trans (addressOfDigestWords_ofAddress ha)))
      rw [other hne]
      simp [lookupCode, he]

private theorem header {v n : Nat} {tail : ByteList} {rt : WRoleTable}
    (h : parseWRoleTableExact (.cons 0xE8 (.cons 0x03 (.cons v (.cons n tail)))) = some rt) :
    rt.byAddr = (parseRoleBindings n tail).byAddr ∧
    rt.hasDupAddr = (parseRoleBindings n tail).hasDupAddr := by
  unfold parseWRoleTableExact at h
  dsimp only at h
  repeat' first | contradiction | split at h
  cases h; exact ⟨rfl, rfl⟩

private theorem lookupCode_of_bytes {data : ByteArray} {rt : WRoleTable} {t : RoleTable}
    (hparse : parseWRoleTableExact (byteListOfByteArray data) = some rt)
    (hhost : RoleTable.ofBytes data = some t) (hcheck : checkWRoleTable rt = true)
    {a : Address} (hsize : a.hash.size = 32) :
    addrNatLookup rt.byAddr (digestWordsOfAddress a) = lookupCode t.bound.toList a := by
  obtain ⟨hw, rfl⟩ := (RoleTable.ofBytes_eq_some_iff _ _).mp hhost
  obtain ⟨_, hlen, _, hb, _⟩ := (RoleTable.wireWF_iff t).mp hw
  simp only [RoleTable.toBytes, byteListOfByteArray, List.toList_toArray, RoleTable.encode,
    byteListOfUInt8List, RoleTable.toUInt8_toNat_of_lt hlen] at hparse
  obtain ⟨htr, hdup⟩ := header hparse
  have hu : rt.hasDupAddr = false := by
    simp only [checkWRoleTable, Bool.and_eq_true] at hcheck
    simpa using hcheck.1.1.1.2
  rw [hdup] at hu
  rw [htr]
  rw [← Array.length_toList (xs := t.bound)] at hu ⊢
  exact (bindings a hsize _ t.bound.toList hb [] .empty .empty false trivial _ rfl hu).2

private theorem roleOfIdx_idx (r : Role) : roleOfIdx? r.idx = some r := by
  cases r <;> rfl

/-- The accepted circuit table and host table decoded from the same bytes
agree on every address, without a separate comparison or coverage assumption. -/
theorem lookup_of_bytes {data : ByteArray} {rt : WRoleTable} {t : RoleTable}
    (hparse : parseWRoleTableExact (byteListOfByteArray data) = some rt)
    (hhost : RoleTable.ofBytes data = some t) (hcheck : checkWRoleTable rt = true)
    {a : Address} (hsize : a.hash.size = 32) :
    lookupRoleByAddr rt (digestWordsOfAddress a) = (t.bound.find? (·.2 == a)).map Prod.fst := by
  unfold lookupRoleByAddr
  rw [lookupCode_of_bytes hparse hhost hcheck hsize]
  unfold lookupCode
  rw [Array.find?_toList]
  cases t.bound.find? (·.2 == a) with
  | none => rfl
  | some b => exact roleOfIdx_idx b.1

theorem keyEq_of_bytes {data : ByteArray} {rt : WRoleTable} {t : RoleTable}
    (hparse : parseWRoleTableExact (byteListOfByteArray data) = some rt)
    (hhost : RoleTable.ofBytes data = some t) (hcheck : checkWRoleTable rt = true)
    {a : Address} (hsize : a.hash.size = 32) :
    keyOfAddr rt (digestWordsOfAddress a) = _root_.IxVM.Consistency.keyOf t a := by
  unfold keyOfAddr _root_.IxVM.Consistency.keyOf
  rw [lookup_of_bytes hparse hhost hcheck hsize, addressOfDigestWordsDirect_eq,
      addressOfDigestWords_ofAddress hsize]
  cases t.bound.find? (·.2 == a) <;> rfl

end IxCCAiur.IxVM.RoleAgreement

#guard_kernel_axioms IxCCAiur.IxVM.RoleAgreement.lookup_of_bytes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.RoleAgreement.keyEq_of_bytes [propext, Classical.choice, Quot.sound]
