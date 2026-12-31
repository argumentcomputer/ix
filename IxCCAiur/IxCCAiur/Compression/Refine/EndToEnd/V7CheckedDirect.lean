import Ix.Cert.Aggr.V7DirectKey
import IxCCAiur.Compression.Refine.EndToEnd.V7DirectCompiled

/-! # Direct VM-C bound for a key-selected batch model

The installed consumer hook and a separate comparison of lookup widths
supply the message capacity. The key determines the batch preamble and shard decoders and the query
capacity before the algorithm chooses the claim and envelope. The challenge
decoder and the link to the observed transcript remain caller obligations.
The link from a missing opening to a supported transcript or collision
still has to be established for the same run.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 600

namespace Refine.EndToEnd.V7CheckedDirect

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open Cryptix.Merkle.Blake2b8Way
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier
open Ix.Cert.MultiStark.V7PureVerifierSound
open Ix.Cert.IxVMBridge (claimFp)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.FormalAiur (ixvmClaimsBytes)
open IxVM.Refinement (packDigest)
open Aiur
open Ix.Cert.Aggr.V7Child (WrapKeys)
open Ix.Cert.Aggr.V7DirectReceipt (Forged)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.ProgramBridge (CompiledVectorizedCertOf)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM
open Refine.EndToEnd.CompiledIxVMAggrE2E

universe u

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    {cap : Nat} {vcert : CompiledVectorizedCertOf source entry id} {callableId : String → Nat}
    {keys : WrapKeys}

open Ix.Cert.Aggr
open Refine.EndToEnd.V7DirectCompiled (Fidelity compiled_direct)

/-- Additional per-key certificate. The comparison of the two decoders
is a separate qualification step outside the installed hook. -/
def ready (vk : ByteArray) : Bool :=
  match Ix.Cli.BatchVerifierLean.hooks.fixedKeyOnlyChecker? with
  | none => false
  | some check => check Ix.Cli.BatchVerifier.ixvmClaimLength vk && V7DirectKey.checkAgreement vk

def slotsFor (vk : ByteArray) : Nat :=
  match decodeV7Key vk with
  | none => 0
  | some k => k.sys.fri.numQueries + 1

theorem key_bounds {vk : ByteArray} (pass : ready vk = true)
    (k : DecodedV7Key) (key : decodeV7Key vk = some k) :
    18 ≤ (v7CanonicalBounds k.sys).len ∧ k.sys.fri.numQueries + 1 = slotsFor vk := by
  rw [ready, V7DirectKey.installed.1] at pass
  obtain ⟨hook, agree⟩ := Bool.and_eq_true_iff.mp pass
  exact ⟨V7DirectKey.capacity hook agree k key, by simp [slotsFor, key]⟩

open scoped Classical in
/-- Use a single transparent key to fix the batch argument and its
dimensions. For a successful verification the first message decodes to
the observed preamble and every shard decodes to its own index. -/
theorem checked_direct
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId keys.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (out : X × W → Ix.Claim × ByteArray)
    (pass : ready keys.vmKey = true) (r : ℕ)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model 32 (slotsFor keys.vmKey) 32) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model 32 (slotsFor keys.vmKey) 32)
    (hExtract : ∀ i (p : UTensorAns Fp5Model 32 (slotsFor keys.vmKey) 32 → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {U : X → Y → QState W → QState W} (hU : ∀ x u, IsUnitary (U x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ j, alg.oracleU j = compressedOracle U)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (bridge : ∀ (s : COState (X × W) X Y) (k : DecodedV7Key) (pb : Ix.Cert.Aggr.V7DirectReceipt.Batch)
        (row : Array Goldilocks),
      runAlg alg (Q + Nv) s ≠ 0 →
      v7Backend.verifyV7Envelope false keys.vmKey (ixvmClaimsBytes keys.vmIdx.val (out s.1).1) (out s.1).2 = .ok () →
      ¬ V7LeafMemo.Replayed vcert callableId cap (out s.1).2 →
      decodeV7Key keys.vmKey = some k →
      decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb →
      decodeClaims (ixvmClaimsBytes keys.vmIdx.val (out s.1).1) = some #[row] →
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = #[row] →
      row.toList.map baseToFp =
        claimFp keys.vmIdx.val (packDigest (Address.b2m16 (out s.1).1.ser)) →
      PreOk k.sys (v7CanonicalBounds k.sys) pb.batch.preamble →
      RowBudgetOk k.sys (v7CanonicalBounds k.sys) pb.batch.preamble →
      (V7DirectKey.variant keys.vmKey).dec0 (batchFirstMessage k.sys pb.batch.preamble) =
        some pb.batch.preamble →
      1 ≤ pb.batch.proofs.size →
      pb.batch.proofs.size = pb.batch.preamble.headers.size →
      (∀ (γ : GoldilocksExt5) (i : Nat) (hi : i < pb.batch.proofs.size),
        (V7DirectKey.variant keys.vmKey).shard
          (.ext γ :: observeNat i :: secondMessage pb.batch.proofs[i]) = i) →
      DbHasCollision obs s.2 ∨
        ∃ i t, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
          ¬ v7SdoomedForSys (fslots := 32) (slots := slotsFor keys.vmKey) (width := 32)
              k.sys (V7DirectKey.variant keys.vmKey) (v7CanonicalBounds k.sys) i t) :
    let bad := Forged (Y := Y) keys.vmKey keys.vmIdx.val out (fun c _ => Fidelity hΩ c)
    measProb bad (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb bad (runAlg alg (Q + Nv)) < 1 := by
  refine compiled_direct hΩ program root limit out (V7DirectKey.variant keys.vmKey)
    (fun k h => (key_bounds pass k h).1) (by decide)
    (fun k h => (key_bounds pass k h).2.le) (by decide) r
    decodeChal extractChal hExtract obs hObs hU alg hO hN ?_
  intro state k pb row live ok missing key decoded wire one words pre bounds
  have pass' := pass
  rw [ready, V7DirectKey.installed.1] at pass'
  obtain ⟨hook, agree⟩ := Bool.and_eq_true_iff.mp pass'
  obtain ⟨k', pb', _, hk, hp, _, _, _, _, first, pos, count, aligned⟩ :=
    V7DirectKey.covered hook agree ok
  obtain rfl := Option.some.inj (hk.symm.trans key)
  obtain rfl := Option.some.inj (hp.symm.trans decoded)
  exact bridge state _ _ row live ok missing key decoded wire one words pre bounds
    first pos count aligned

/-- info: 'Refine.EndToEnd.V7CheckedDirect.key_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_bounds

/-- info: 'Refine.EndToEnd.V7CheckedDirect.checked_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked_direct

end Refine.EndToEnd.V7CheckedDirect
