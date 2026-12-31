import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMV7Tree
import Ix.Cert.Aggr.V7DirectReceipt

/-! # Transparent v7 acceptance and compiled VM-C leaf fidelity

The public output includes both the claim and the envelope. For a fixed
approved program the event below concerns the host's full digest and the
corresponding verified VM conclusion. An opened memo is sufficient to
derive it. Connecting a missing memo to a supported transcript or collision
remains an explicit hypothesis for the chosen key and algorithm.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 600

namespace Refine.EndToEnd.V7DirectCompiled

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
open Ix.Cert.Aggr.V7DirectReceipt (Forged qrom_bound)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.ProgramBridge (CompiledVectorizedCertOf)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM
open Refine.EndToEnd.CompiledIxVMAggrE2E

universe u

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    {cap : Nat} {vcert : CompiledVectorizedCertOf source entry id} {callableId : String → Nat}
    {keys : WrapKeys}

/-- Full-width address authentication and the existing VSet consequences,
including their conditions on the kind of claim and the binding run. -/
def Fidelity (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) (claim : Ix.Claim) : Prop :=
  V7VerifiedLeaf.Authenticated claim ∧
  IxVMVSetFullLeafConclusion hΩ (V7VerifiedLeaf.digest claim) ∧
  IxVMCompiledSelfContainedFidelityVSet hΩ (V7VerifiedLeaf.digest claim)

theorem of_opening (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId keys.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    {claim : Ix.Claim} {env : ByteArray}
    (accepted : V7VerifiedLeaf.Accepted keys claim env)
    (opened : V7LeafMemo.Replayed vcert callableId cap env) :
    Fidelity hΩ claim := by
  let _inst := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨conclusion, auth⟩ :=
    V7VerifiedLeaf.compiled Ix.Kernel.VSet.{u} program accepted (opened.applied root limit)
  exact ⟨auth, ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ conclusion,
    ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion hΩ conclusion⟩

open scoped Classical in
/-- The conditional direct bound measures acceptance without the VM
conclusion. The transcript premise concerns absence of a replayable
opening. It is scoped to the very same verifier call and oracle run.
An accepted digest identifies an address. The collision alternatives in
the semantic conclusions and the model assumptions remain explicit. -/
theorem compiled_direct
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry vcert.base)
    (root : rootChecksFields16B vcert.base callableId keys.vmIdx.val = true)
    (limit : cap ≤ 2 ^ 39)
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (out : X × W → Ix.Claim × ByteArray)
    {fslots slots width : ℕ}
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (capacity : ∀ k, decodeV7Key keys.vmKey = some k → 18 ≤ (v7CanonicalBounds k.sys).len)
    (hfslots : 32 ≤ fslots)
    (hslots : ∀ k, decodeV7Key keys.vmKey = some k → k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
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
      DbHasCollision obs s.2 ∨
        ∃ i t, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
          ¬ v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
              k.sys V (v7CanonicalBounds k.sys) i t) :
    let bad := Forged (Y := Y) keys.vmKey keys.vmIdx.val out (fun c _ => Fidelity hΩ c)
    measProb bad (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb bad (runAlg alg (Q + Nv)) < 1 := by
  intro bad
  let withoutMemo : Ix.Claim → ByteArray → Prop :=
    fun _ env => V7LeafMemo.Replayed vcert callableId cap env
  have bound := qrom_bound keys.vmKey keys.vmIdx.val out withoutMemo V capacity hfslots hslots
    hwidth r decodeChal extractChal hExtract obs hObs hU alg hO hN bridge
  have transfer : measProb bad (runAlg alg (Q + Nv)) ≤
      measProb (Forged keys.vmKey keys.vmIdx.val out withoutMemo) (runAlg alg (Q + Nv)) := by
    refine measProb_mono (fun i failure => ⟨failure.1, fun opening => failure.2 ?_⟩) _
    exact of_opening hΩ program root limit failure.1 opening
  exact ⟨transfer.trans bound.1, lt_of_le_of_lt transfer bound.2⟩

/-- info: 'Refine.EndToEnd.V7DirectCompiled.of_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_opening

/-- info: 'Refine.EndToEnd.V7DirectCompiled.compiled_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_direct

end Refine.EndToEnd.V7DirectCompiled
