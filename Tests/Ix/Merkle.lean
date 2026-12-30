/-
  Canonical-builder, free-form composition, and membership-proof tests
  for `Ix.Merkle`.
-/

module
public import Ix.Merkle
public import Ix.Address.Pure
public import LSpec

open LSpec
open Ix.Merkle

set_option compiler.extract_closed false

private def addr (seed : String) : Address :=
  Address.blake3 seed.toUTF8

/-! ## Canonical builder -/

private def canonicalUnits : LSpec.Spec := do
  itBool "canonical_empty → none" (merkleRootCanonical #[] == none)
  itBool "canonical_single = leafHash"
    (let a := addr "a"; merkleRootCanonical #[a] == some (leafHash a))
  itBool "canonical_sort_invariant [a,b] = [b,a]"
    (let a := addr "a"; let b := addr "b"
     merkleRootCanonical #[a, b] == merkleRootCanonical #[b, a])
  itBool "canonical_dedup [a,a,b] = [a,b]"
    (let a := addr "a"; let b := addr "b"
     merkleRootCanonical #[a, a, b] == merkleRootCanonical #[a, b])
  itBool "canonical_distinguishes [a] ≠ [a,b]"
    (let a := addr "a"; let b := addr "b"
     !(merkleRootCanonical #[a] == merkleRootCanonical #[a, b]))
  itBool "canonical_three_leaves nonempty"
    (let a := addr "a"; let b := addr "b"; let c := addr "c"
     (merkleRootCanonical #[a, b, c]).isSome)
  itBool "canonical_no_malleability"
    -- [a, a] post-dedup is [a], yielding leafHash a.
    -- A two-leaf tree node_hash(leaf_hash(a), leaf_hash(a)) is different.
    (let a := addr "a"
     merkleRootCanonical #[a, a] == some (leafHash a)
       && !(merkleRootCanonical #[a, a] == some (nodeHash (leafHash a) (leafHash a))))

/-! ## Domain separation -/

private def domainSepUnits : LSpec.Spec := do
  itBool "leaf_vs_node_disjoint"
    (let a := addr "a"; !(leafHash a == nodeHash a zeroAddress))

/-! ## Free-form (merkleJoin) -/

private def joinUnits : LSpec.Spec := do
  itBool "join_is_node_hash"
    (let a := addr "a"; let b := addr "b"; merkleJoin a b == nodeHash a b)
  itBool "join_non_commutative"
    (let a := addr "a"; let b := addr "b"; !(merkleJoin a b == merkleJoin b a))
  itBool "join_canonical_inequal"
    -- Free-form tree of {a,b}{c} ≠ canonical tree of {a,b,c}.
    (let a := addr "a"; let b := addr "b"; let c := addr "c"
     let left  := (merkleRootCanonical #[a, b]).get!
     let right := (merkleRootCanonical #[c]).get!
     let joined := merkleJoin left right
     let canon := (merkleRootCanonical #[a, b, c]).get!
     !(joined == canon))

/-! ## Membership proofs -/

private def membershipUnits : LSpec.Spec := do
  itBool "proof_single_leaf empty path"
    (let a := addr "a"
     (merkleProofCanonical #[a] a).get!.isEmpty
      && verifyMerkleProof (leafHash a) a #[])
  itBool "proof_two_leaves roundtrip"
    (let a := addr "a"; let b := addr "b"
     let leaves := #[a, b]
     let root := (merkleRootCanonical leaves).get!
     let path_a := (merkleProofCanonical leaves a).get!
     let path_b := (merkleProofCanonical leaves b).get!
     verifyMerkleProof root a path_a && verifyMerkleProof root b path_b)
  itBool "proof_three_leaves all members"
    (let a := addr "a"; let b := addr "b"; let c := addr "c"
     let leaves := #[a, b, c]
     let root := (merkleRootCanonical leaves).get!
     let path_a := (merkleProofCanonical leaves a).get!
     let path_b := (merkleProofCanonical leaves b).get!
     let path_c := (merkleProofCanonical leaves c).get!
     verifyMerkleProof root a path_a
     && verifyMerkleProof root b path_b
     && verifyMerkleProof root c path_c)
  itBool "proof_rejects_nonmember_direct"
    (let a := addr "a"; let b := addr "b"
     (merkleProofCanonical #[a, b] (addr "x")) == none)

/-! ## Join composes membership -/

private def joinMembershipUnits : LSpec.Spec := do
  itBool "join_composes_left"
    (let a := addr "a"; let b := addr "b"; let c := addr "c"
     let leftLeaves := #[a, b]
     let rightLeaves := #[c]
     let leftRoot := (merkleRootCanonical leftLeaves).get!
     let rightRoot := (merkleRootCanonical rightLeaves).get!
     let joined := merkleJoin leftRoot rightRoot
     let path := (merkleProofCanonical leftLeaves a).get!
     verifyMerkleProof joined a (path.push (rightRoot, false)))
  itBool "join_composes_right"
    (let a := addr "a"; let b := addr "b"; let c := addr "c"
     let leftLeaves := #[a, b]
     let rightLeaves := #[c]
     let leftRoot := (merkleRootCanonical leftLeaves).get!
     let rightRoot := (merkleRootCanonical rightLeaves).get!
     let joined := merkleJoin leftRoot rightRoot
     let path := (merkleProofCanonical rightLeaves c).get!
     verifyMerkleProof joined c (path.push (leftRoot, true)))

/-! ## `Ix 1.0` Single-Compression `128 B` `BLAKE2b-512` Merkle Tests -/

private def addrV1 (seed : String) : AddressV1 :=
  AddressV1.b2m16Pure seed.toUTF8

private def v1Units : LSpec.Spec := do
  itBool "v1 canonical empty → none" (merkleRootCanonicalV1 #[] == none)
  itBool "v1 canonical single = leafHashV1"
    (let a := addrV1 "a"; merkleRootCanonicalV1 #[a] == some (leafHashV1 a))
  itBool "v1 sort & dedup invariant (CVE-2012-2459 defense)"
    (let a := addrV1 "a"; let b := addrV1 "b"
     merkleRootCanonicalV1 #[b, a, a] == merkleRootCanonicalV1 #[a, b]
       && merkleRootCanonicalV1 #[a, a] == some (leafHashV1 a)
       && !(merkleRootCanonicalV1 #[a, a] == some (nodeHashV1 (leafHashV1 a) (leafHashV1 a))))
  itBool "v1 single-block 128 B domain sep matches Blake2b512 directly"
    (let a := addrV1 "a"; let b := addrV1 "b"
     let directNode : AddressV1 :=
       ⟨(Ix.Crypto.Blake2b512.hashWithSaltPersonal ByteArray.empty
          Ix.Crypto.Blake2b512.DomainTag.ixMrkNode.personal (a.hash ++ b.hash)).toBytes⟩
     let directLeaf : AddressV1 :=
       ⟨(Ix.Crypto.Blake2b512.hashWithSaltPersonal ByteArray.empty
          Ix.Crypto.Blake2b512.DomainTag.ixMrkLeaf.personal a.hash).toBytes⟩
     nodeHashV1 a b == directNode
       && leafHashV1 a == directLeaf
       && !(leafHashV1 a == nodeHashV1 a zeroAddressV1)
       && !(merkleJoinV1 a b == merkleJoinV1 b a))
  itBool "v1 odd-leaf canonical proof round-trip and non-member rejection"
    (let a := addrV1 "a"; let b := addrV1 "b"; let c := addrV1 "c"; let x := addrV1 "x"
     let leaves := #[a, b, c]
     let root := (merkleRootCanonicalV1 leaves).get!
     let pa := (merkleProofCanonicalV1 leaves a).get!
     let pb := (merkleProofCanonicalV1 leaves b).get!
     let pc := (merkleProofCanonicalV1 leaves c).get!
     verifyMerkleProofV1 root a pa
       && verifyMerkleProofV1 root b pb
       && verifyMerkleProofV1 root c pc
       && (merkleProofCanonicalV1 leaves x == none)
       && !verifyMerkleProofV1 root x pa)
  itBool "v1 join composes membership"
    (let a := addrV1 "a"; let b := addrV1 "b"; let c := addrV1 "c"
     let lr := (merkleRootCanonicalV1 #[a, b]).get!
     let rr := (merkleRootCanonicalV1 #[c]).get!
     let joined := merkleJoinV1 lr rr
     let pa := (merkleProofCanonicalV1 #[a, b] a).get!
     let pc := (merkleProofCanonicalV1 #[c] c).get!
     verifyMerkleProofV1 joined a (pa.push (rr, false))
       && verifyMerkleProofV1 joined c (pc.push (lr, true)))

/-! ## Suite -/

public def Tests.Merkle.suite : LSpec.Spec := do
  canonicalUnits
  domainSepUnits
  joinUnits
  membershipUnits
  joinMembershipUnits
  v1Units
