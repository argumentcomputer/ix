import Ix.Cert.Whir.SingleDigest
import Ix.Address
import Cryptix.B2M16.Proofs

/-! # B2M16 content addresses on the bound verifier's digest table

A leaf uses the chunk as its message. A node uses both complete child
digests in order. The salt and personalization belong to the initialized
state. The only equalities below concern query inputs and evaluation of
the concrete function.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest

open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Cryptix.CertiBlake2b (Digest64 DomainTag initState512)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.B2M16 (chunkSize chunkCount chunkLen leftSplit leafSalt nodeSalt)

def leafInput (chunk : ByteArray) (idx : UInt64) (isRoot : Bool) : Input :=
  (toP3Digest (initState512 (leafSalt idx chunk.size.toUInt32 isRoot)
    DomainTag.ixB2mLeaf.personal), chunk)

def nodeInput (left right : Digest64) (isRoot : Bool) : Input :=
  (toP3Digest (initState512 (nodeSalt isRoot) DomainTag.ixB2mNode.personal),
    left.toBytes ++ right.toBytes)

theorem leafInput_eq_iff {a b : ByteArray} {i j : UInt64} {r s : Bool} :
    leafInput a i r = leafInput b j s ↔ a = b ∧ i = j ∧ r = s := by
  constructor
  · intro h
    have e := toP3Digest_injective (congrArg Prod.fst h)
    obtain ⟨indices, _, flags⟩ := Cryptix.B2M16.leaf_initState_injective e
    exact ⟨congrArg Prod.snd h, indices, flags⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem nodeInput_eq_iff {a b c d : Digest64} {r s : Bool} :
    nodeInput a b r = nodeInput c d s ↔ a = c ∧ b = d ∧ r = s := by
  constructor
  · intro h
    have e := toP3Digest_injective (congrArg Prod.fst h)
    have payload := congrArg (fun x : Input => x.2.data.toList) h
    simp only [nodeInput, ByteArray.data_append, Array.toList_append] at payload
    obtain ⟨left, right⟩ := List.append_inj payload (by
      rw [Array.length_toList, Array.length_toList]
      exact a.toBytes_size.trans c.toBytes_size.symm)
    exact ⟨Digest64.toBytes_injective (ByteArray.ext (Array.toList_inj.mp left)),
      Digest64.toBytes_injective (ByteArray.ext (Array.toList_inj.mp right)),
      Cryptix.B2M16.node_initState_injective e⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem leafInput_ne_nodeInput (chunk : ByteArray) (idx : UInt64)
    (left right : Digest64) (r s : Bool) :
    leafInput chunk idx r ≠ nodeInput left right s := by
  intro h
  exact Cryptix.B2M16.leaf_node_initState_ne idx chunk.size.toUInt32 r s
    (toP3Digest_injective (congrArg Prod.fst h))

-- Word 6 depends on the first eight bytes of the personalization alone.
private theorem tag_words (d : Blake2bDomain) :
    (initState512 ByteArray.empty DomainTag.ixB2mLeaf.personal).w6 ≠ d.initState.w6 ∧
    (initState512 ByteArray.empty DomainTag.ixB2mNode.personal).w6 ≠ d.initState.w6 := by
  cases d <;> decide +kernel

theorem leafInput_ne_query (chunk : ByteArray) (idx : UInt64) (isRoot : Bool)
    (d : Blake2bDomain) (msg : ByteArray) :
    leafInput chunk idx isRoot ≠ query d msg :=
  fun h => (tag_words d).1 (congrArg (fun q : Input => q.1.w6) h)

theorem nodeInput_ne_query (left right : Digest64) (isRoot : Bool)
    (d : Blake2bDomain) (msg : ByteArray) :
    nodeInput left right isRoot ≠ query d msg :=
  fun h => (tag_words d).2 (congrArg (fun q : Input => q.1.w6) h)

def leaf (H : Oracle) (chunk : ByteArray) (idx : UInt64) (isRoot : Bool) : Digest64 :=
  ofP3Digest (H (leafInput chunk idx isRoot))

def node (H : Oracle) (left right : Digest64) (isRoot : Bool) : Digest64 :=
  ofP3Digest (H (nodeInput left right isRoot))

private theorem concrete_salted (salt personal msg : ByteArray) :
    ofP3Digest (concrete (toP3Digest (initState512 salt personal), msg)) =
      Cryptix.CertiBlake2b.hashWithSaltPersonal salt personal msg := by
  apply toP3Digest_injective
  rw [toP3Digest_ofP3Digest, Cryptix.CertiBlake2b.hashWithSaltPersonal, hashWithInit_eq]
  rfl

theorem leaf_concrete (chunk : ByteArray) (idx : UInt64) (isRoot : Bool) :
    leaf concrete chunk idx isRoot = Cryptix.B2M16.hashLeaf chunk idx isRoot :=
  concrete_salted _ _ _

theorem node_concrete (left right : Digest64) (isRoot : Bool) :
    node concrete left right isRoot = Cryptix.B2M16.hashNode left right isRoot := by
  rw [Cryptix.B2M16.hashNode,
    Cryptix.CertiBlake2b.hashPair64WithSaltPersonal_eq_hashWithSaltPersonal]
  exact concrete_salted _ _ _

/-- Digest projection of the existing tree traversal, with the same split,
root flags, chunk extraction and fuel as the outboard producer. -/
def subtree (H : Oracle) (bytes : ByteArray) (start count : Nat) (isRoot : Bool) :
    Nat → Digest64
  | 0 => Digest64.zero
  | fuel + 1 =>
    if count ≤ 1 then
      let off := start * chunkSize
      leaf H (bytes.extract off (off + chunkLen bytes.size start)) start.toUInt64 isRoot
    else
      let n := leftSplit count
      node H (subtree H bytes start n false fuel)
        (subtree H bytes (start + n) (count - n) false fuel) isRoot

theorem subtree_concrete (bytes : ByteArray) (start count : Nat) (isRoot : Bool) (fuel : Nat) :
    subtree concrete bytes start count isRoot fuel =
      (Cryptix.B2M16.subtreeSpec bytes start count isRoot fuel).1 := by
  induction fuel generalizing start count isRoot with
  | zero => rfl
  | succ fuel ih =>
    rw [subtree, Cryptix.B2M16.subtreeSpec]
    split
    · exact leaf_concrete _ _ _
    · simp only [ih, node_concrete]

def b2m16 (H : Oracle) (bytes : ByteArray) : Digest64 :=
  let n := chunkCount bytes.size
  subtree H bytes 0 n true (n + 1)

theorem b2m16_concrete : b2m16 concrete = Cryptix.B2M16.root := by
  funext bytes
  rw [Cryptix.B2M16.root_eq_treeDigest]
  exact subtree_concrete bytes 0 _ true _

/-- In particular, the empty input and the 144-byte aggregate identity each
use one root leaf, with the actual length in its salt. -/
theorem b2m16_small (H : Oracle) (bytes : ByteArray) (small : bytes.size ≤ chunkSize) :
    b2m16 H bytes = leaf H bytes 0 true := by
  have len : chunkLen bytes.size 0 = bytes.size := by
    unfold chunkLen
    simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
    split_ifs <;> omega
  unfold b2m16
  rw [(Cryptix.B2M16.chunkCount_eq_one_iff _).2 small, subtree]
  simp only [Nat.le_refl, ↓reduceIte, Nat.zero_mul, Nat.zero_add, len,
    ByteArray.extract_zero_size]
  rfl

def address (H : Oracle) (bytes : ByteArray) : Address :=
  ⟨(b2m16 H bytes).toBytes⟩

theorem address_size (H : Oracle) (bytes : ByteArray) : (address H bytes).hash.size = 64 :=
  Digest64.toBytes_size _

theorem address_small (H : Oracle) (bytes : ByteArray) (small : bytes.size ≤ chunkSize) :
    (address H bytes).hash = (H (leafInput bytes 0 true)).toBytes := by
  rw [address, b2m16_small H bytes small]
  exact toBytes_ofP3Digest _

theorem address_concrete : address concrete = Address.b2m16 := by
  funext bytes
  rw [address, b2m16_concrete]
  rfl

/-- info: 'Ix.Cert.Whir.SingleDigest.leafInput_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leafInput_eq_iff

/-- info: 'Ix.Cert.Whir.SingleDigest.nodeInput_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nodeInput_eq_iff

/-- info: 'Ix.Cert.Whir.SingleDigest.leafInput_ne_nodeInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leafInput_ne_nodeInput

/-- info: 'Ix.Cert.Whir.SingleDigest.leafInput_ne_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leafInput_ne_query

/-- info: 'Ix.Cert.Whir.SingleDigest.nodeInput_ne_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nodeInput_ne_query

/-- info: 'Ix.Cert.Whir.SingleDigest.leaf_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leaf_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.node_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms node_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.subtree_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms subtree_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.b2m16_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms b2m16_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.b2m16_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms b2m16_small

/-- info: 'Ix.Cert.Whir.SingleDigest.address_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms address_small

/-- info: 'Ix.Cert.Whir.SingleDigest.address_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms address_size

/-- info: 'Ix.Cert.Whir.SingleDigest.address_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms address_concrete


end Ix.Cert.Whir.SingleDigest
