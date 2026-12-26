import Ix.IxVM.Refinement.Claim
import Ix.IxVM.Consistency.ReaderFootprint
import Blake3.Pure

/-! # Legacy v0.5 32-byte BLAKE3 hash, Merkle, view preimage, and projection addresses

Explicit legacy v0.5 (`IxVM_A`) cryptographic and addressing primitives over 32-byte
pure BLAKE3 (`Blake3.Pure.hash`), kept completely separate from the active Ix 0.6/1.0
64-byte `B2M16` host/kernel primitives (`Address.b2m16Pure`, `Ix.HostAdmission.Merkle`,
`IxVM.Consistency.{memberAddr, ctorAddr}`).

Because `_root_.Address` carries no width constraint in its structure definition, all
v0.5 operations return ordinary `Address` values with `hash.size = 32`, allowing
`IxVM_A_Refinement` to target the existing kernel (`Ix.Kernel.*`) and `Ixon.Constant`
types without duplicating kernel semantics.
-/

namespace IxVM.V05

open Ix (Claim AssumptionTree)
open IxVM.Refinement (View treeLeaves)
open IxVM.Consistency (memberProjection constructorProjection)

/-- Pure 32-byte BLAKE3 content hash (`IxVM_A` / legacy v0.5). -/
def blake3 (x : ByteArray) : Address :=
  ⟨(Blake3.Pure.hash x).val⟩

/-- Every v0.5 BLAKE3 address has exact width 32 bytes. -/
theorem blake3_size (x : ByteArray) : (blake3 x).hash.size = 32 :=
  (Blake3.Pure.hash x).property

/-- Agreement with the archive-migration `AddressV05.blake3Pure` hash bytes. -/
theorem blake3_eq_v05 (x : ByteArray) :
    blake3 x = ⟨(AddressV05.blake3Pure x).hash⟩ := rfl

namespace Merkle

/-- Legacy v0.5 32-byte zero padding sentinel (`IxVM_A`). -/
def padding : Address := ⟨ByteArray.mk (Array.replicate 32 0)⟩

theorem padding_size : padding.hash.size = 32 := by decide

/-- Legacy v0.5 Merkle leaf hash: `BLAKE3(0x00 || a)`. -/
def leaf (a : Address) : Address := blake3 (ByteArray.mk #[0] ++ a.hash)

/-- Legacy v0.5 Merkle interior node hash: `BLAKE3(0x01 || a || b)`. -/
def node (a b : Address) : Address := blake3 (ByteArray.mk #[1] ++ a.hash ++ b.hash)

theorem leaf_size (a : Address) : (leaf a).hash.size = 32 := blake3_size _
theorem node_size (a b : Address) : (node a b).hash.size = 32 := blake3_size _

end Merkle

/-- Legacy v0.5 assumption tree root under 32-byte BLAKE3 and 32-byte zero padding
(`KernelClaim::parse_atree_body`). -/
def treeRoot : AssumptionTree → Address
  | .leaf a => Merkle.leaf a
  | .padding => Merkle.padding
  | .node l r => Merkle.node (treeRoot l) (treeRoot r)

theorem treeRoot_size : ∀ t : AssumptionTree, (treeRoot t).hash.size = 32
  | .leaf _ => Merkle.leaf_size _
  | .padding => Merkle.padding_size
  | .node _ _ => Merkle.node_size _ _

/-- The byte strings a legacy v0.5 assumption tree's hashes are computed over, one per
leaf and node. -/
def treeImages : AssumptionTree → List ByteArray
  | .leaf a => [ByteArray.mk #[0] ++ a.hash]
  | .padding => []
  | .node l r =>
    (ByteArray.mk #[1] ++ (treeRoot l).hash ++ (treeRoot r).hash) :: (treeImages l ++ treeImages r)

/-- Legacy v0.5 preimage held by `V` under 32-byte BLAKE3 address `x`: a stored record,
blob, role binding, or v0.5 assumption-tree leaf/node preimage. -/
def View.Preimage (V : View) (x : Address) (bytes : ByteArray) : Prop :=
  (∃ lc, V.env.consts.get? x = some lc ∧ lc.rawBytes = bytes) ∨
  V.env.blobs.get? x = some bytes ∨
  (∃ rb, V.env.roleBinding = some rb ∧ rb.address = x ∧ rb.bytes = bytes) ∨
  (∃ t ∈ V.trees, bytes ∈ treeImages t ∧ blake3 bytes = x)

/-- Legacy v0.5 constant address of member `i` of the mutual block at `B`:
32-byte BLAKE3 of `serConstant (memberProjection B i m)`. -/
def memberAddr (B : Address) (i : Nat) (m : Ixon.MutConst) : Address :=
  blake3 (Ixon.serConstant (memberProjection B i m))

/-- Legacy v0.5 constant address of constructor `j` of inductive member `i` of the block at `B`:
32-byte BLAKE3 of `serConstant (constructorProjection B i j)`. -/
def ctorAddr (B : Address) (i j : Nat) : Address :=
  blake3 (Ixon.serConstant (constructorProjection B i j))

theorem memberAddr_size (B : Address) (i : Nat) (m : Ixon.MutConst) :
    (memberAddr B i m).hash.size = 32 :=
  blake3_size _

theorem ctorAddr_size (B : Address) (i j : Nat) :
    (ctorAddr B i j).hash.size = 32 :=
  blake3_size _

/-- Legacy v0.5 shard claim seeds in a shared multi-tree view `V` (under `V05.treeRoot`). -/
def ShardClaimSeeds : Claim → View → List Address → Prop
  | .check _ a _, _, seeds => seeds = [a]
  | .checkEnv _ root _, V, seeds =>
    ∃ t ∈ V.trees, treeRoot t = root ∧ seeds = treeLeaves t
  | _, _, _ => False

/-- Legacy v0.5 shard claim assumptions in a shared multi-tree view `V` (under `V05.treeRoot`). -/
def ShardClaimAssumptions : Claim → View → List Address → Prop
  | .check _ _ none, _, asms => asms = []
  | .check _ _ (some root), V, asms =>
    ∃ t ∈ V.trees, treeRoot t = root ∧ asms = treeLeaves t
  | .checkEnv _ _ none, _, asms => asms = []
  | .checkEnv _ _ (some root), V, asms =>
    ∃ t ∈ V.trees, treeRoot t = root ∧ asms = treeLeaves t
  | _, _, _ => False

end IxVM.V05
