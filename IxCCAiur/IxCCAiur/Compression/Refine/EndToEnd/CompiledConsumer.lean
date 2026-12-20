import IxCCAiur.IxVM.CompiledChain
import IxCCAiur.IxVM.ReceiptConsumers
import Ix.Cert.IxVMBridge.Digest
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import Batteries.Tactic.OpenPrivate

/-! # Public digests and the verifier inputs extracted by compiled proof bounds

The single-run bound uses an eight-field public digest. The two-run bound
places the typing digest first and the binding digest second. Each conclusion
supplies an actual verified input at its corresponding digest.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.IxVMCertChain

open Ix.Kernel IxCCAiur.IxVM Wire WireLift CompiledChain
open Ix.Cert.IxVMBridge (Digest8)
open Refine.EndToEnd.CompiledIxVMAggrE2E (IxVMVSetFullLeafConclusion IxVMVSetFullTwoRunConclusion)
open private WireLift.splitWord4_bounds from IxCCAiur.IxVM.WireLift

universe u

theorem compiledReceipt {V : Type u} [SetTheory V] {d : Digest8}
    (h : IxVMCompiledConclusion V d) :
    ∃ p, CompiledReceipt p (digestWordsOfDigest8 d) := by
  obtain ⟨p, valid, verified, digest, header, _⟩ := h
  exact ⟨p, valid, verified, digest, header⟩

private theorem packedWord {w : Nat} (hw : w < 4294967296) :
    let sp := splitWord4 w
    (((sp.b0.toUInt8.toNat + 256 * sp.b1.toUInt8.toNat +
      65536 * sp.b2.toUInt8.toNat + 16777216 * sp.b3.toUInt8.toNat : Nat) :
        Aiur.Library.U32.Goldilocks.F).val) = w := by
  obtain ⟨h0, h1, h2, h3, heq⟩ := WireLift.splitWord4_bounds w
  dsimp only
  rw [RoleTable.toUInt8_toNat_of_lt h0, RoleTable.toUInt8_toNat_of_lt h1,
    RoleTable.toUInt8_toNat_of_lt h2, RoleTable.toUInt8_toNat_of_lt h3]
  have hd : (splitWord4 w).b0 + 256 * (splitWord4 w).b1 + 65536 * (splitWord4 w).b2 +
      16777216 * (splitWord4 w).b3 = w := by omega
  rw [hd]
  exact ZMod.val_natCast_of_lt (Nat.lt_trans hw (by decide))

private theorem packedWords {d : DigestWords} (ok : DigestWordsOk d) :
    digestWordsOfDigest8 (IxVM.Refinement.packDigest (addressOfDigestWords d)) = d := by
  cases d
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ok
  unfold digestWordsOfDigest8
  congr 1
  · exact packedWord h0
  · exact packedWord h1
  · exact packedWord h2
  · exact packedWord h3
  · exact packedWord h4
  · exact packedWord h5
  · exact packedWord h6
  · exact packedWord h7

theorem digestWordsOfDigest8_packDigest {a : _root_.Address} (width : a.hash.size = 32) :
    digestWordsOfDigest8 (IxVM.Refinement.packDigest a) = digestWordsOfAddress a := by
  have eq := packedWords (digestWordsOk_ofAddress width)
  rw [addressOfDigestWords_ofAddress width] at eq
  exact eq

theorem fullLeafReceipt {hΩ : VSet.OmegaUniverses.{u}} {d : Digest8}
    (h : IxVMVSetFullLeafConclusion hΩ d) :
    ∃ p, CompiledReceipt p (digestWordsOfDigest8 d) := by
  let : SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact compiledReceipt (V := VSet.{u}) h.1.1

theorem fullTwoRunReceipts {hΩ : VSet.OmegaUniverses.{u}} {dA dB : Digest8}
    (h : IxVMVSetFullTwoRunConclusion hΩ dA dB) :
    ∃ pA pB, CompiledReceipt pA (digestWordsOfDigest8 dA) ∧
      CompiledReceipt pB (digestWordsOfDigest8 dB) := by
  let : SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨pA, ha⟩ := compiledReceipt (V := VSet.{u}) h.1.2.1
  obtain ⟨pB, hb⟩ := compiledReceipt (V := VSet.{u}) h.1.1
  exact ⟨pA, pB, ha, hb⟩

theorem fullClaimReceipt {hΩ : VSet.OmegaUniverses.{u}} {claim : ByteArray}
    (h : IxVMVSetFullLeafConclusion hΩ (IxVM.Refinement.packDigest (_root_.Address.blake3Pure claim))) :
    ∃ p, CompiledReceipt p (digestWordsOfAddress (_root_.Address.blake3Pure claim)) := by
  have run := fullLeafReceipt h
  rw [digestWordsOfDigest8_packDigest (a := _root_.Address.blake3Pure claim) (Blake3.Pure.hash claim).property] at run
  exact run

theorem fullClaimReceipts {hΩ : VSet.OmegaUniverses.{u}} {claim binding : ByteArray}
    (h : IxVMVSetFullTwoRunConclusion hΩ
      (IxVM.Refinement.packDigest (_root_.Address.blake3Pure claim))
      (IxVM.Refinement.packDigest (_root_.Address.blake3Pure binding))) :
    ∃ pA pB, CompiledReceipt pA (digestWordsOfAddress (_root_.Address.blake3Pure claim)) ∧
      CompiledReceipt pB (digestWordsOfAddress (_root_.Address.blake3Pure binding)) := by
  have run := fullTwoRunReceipts h
  rw [digestWordsOfDigest8_packDigest (a := _root_.Address.blake3Pure claim) (Blake3.Pure.hash claim).property,
    digestWordsOfDigest8_packDigest (a := _root_.Address.blake3Pure binding) (Blake3.Pure.hash binding).property] at run
  exact run

end IxCC.AiurBackend.IxVMCertChain

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.digestWordsOfDigest8_packDigest
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.fullLeafReceipt
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.fullTwoRunReceipts
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.fullClaimReceipt
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.fullClaimReceipts
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.compiledReceipt
  [propext, Classical.choice, Quot.sound]
