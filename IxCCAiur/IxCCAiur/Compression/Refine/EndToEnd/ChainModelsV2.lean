import IxCCAiur.Compression.ChainModels
import IxCCAiur.Compression.Refine.EndToEnd.RunChainChildrenV2

/-! # Controls on the root assumption with children by kind (`ChainModels`)

The controls of `ChainModels` on `RootChildrenKnowledgeSound`, for
`RunChain.RootChildrenByKindKnowledgeSound` (BN254 and BLS12-381): satisfiable at error `1` with
the trivial extractor class and at error `0` against adversaries that have an honest extractor,
and refuted by an adversary that makes the root verifier accept claims for which no list of
children satisfies the relation of `ksRootByKind`. -/

set_option autoImplicit false

namespace IxCCAiur.Compression.ChainModels

noncomputable section

open Ix.Cert.AiurCompression
open Ix.Cert.Crypto
open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard)
open Ix.Cert.Aggr.Recursion (ByteNode)
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.ShplonkStageKs
open IxCCAiur.Compression.TerminalChain (PlonkBsb22KnowledgeSoundWith)
open IxCCAiur.Compression.RunChain
open Polynomial

section StagesBN254

variable {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)

variable (dV dA : StarkWire.Digest32Words)
  (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) →
    List WireBridge.AggrChildren.AggrChild)

theorem rootChildrenByKindKnowledgeSound_one (𝒜 : StageClass (ksRootByKind S P dV dA chDec)) :
    RootChildrenByKindKnowledgeSound S P dV dA chDec 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ [] 𝒜

theorem rootChildrenByKindKnowledgeSound_honest :
    RootChildrenByKindKnowledgeSound S P dV dA chDec
      (fun A => ∃ E, (ksRootByKind S P dV dA chDec).HonestExtractor A E)
      (ksRootByKind S P dV dA chDec).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

/-- Refutability: if the root verifier accepts, on every sample point, claims for which no list
of children satisfies the relation of `ksRootByKind` (in particular, claims with no accepted bound
tree), the assumption fails for the class of
all adversaries, every extractor class and every error below `1`. -/
theorem not_rootChildrenByKindKnowledgeSound_of_false_accept [Nonempty Ω]
    (ℰ : (ksRootByKind S P dV dA chDec).ExtClass) (A : (ksRootByKind S P dV dA chDec).Adv)
    (hacc : ∀ ω, AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω cs, ¬ (ksRootByKind S P dV dA chDec).rel ω (A.output ω).1 cs)
    {ε : ℝ} (hε : ε < 1) :
    ¬ RootChildrenByKindKnowledgeSound S P dV dA chDec (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A (fun _ => trivial) hacc hnw hε


end StagesBN254

section StagesBLS

open RunChain.Bls

variable {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBLS12381)

variable (dV dA : StarkWire.Digest32Words)
  (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) →
    List WireBridge.AggrChildren.AggrChild)

theorem rootChildrenByKindKnowledgeSoundBls_one (𝒜 : Bls.StageClass (Bls.ksRootByKind S P dV dA chDec)) :
    Bls.RootChildrenByKindKnowledgeSound S P dV dA chDec 𝒜 (fun _ _ => True) 1 :=
  knowledgeSoundWith_one _ [] 𝒜

theorem rootChildrenByKindKnowledgeSoundBls_honest :
    Bls.RootChildrenByKindKnowledgeSound S P dV dA chDec
      (fun A => ∃ E, (Bls.ksRootByKind S P dV dA chDec).HonestExtractor A E)
      (Bls.ksRootByKind S P dV dA chDec).HonestExtractor 0 :=
  knowledgeSoundWith_honest _

/-- Refutability (BLS12-381 chain): as `not_rootChildrenByKindKnowledgeSound_of_false_accept`. -/
theorem not_rootChildrenByKindKnowledgeSoundBls_of_false_accept [Nonempty Ω]
    (ℰ : (Bls.ksRootByKind S P dV dA chDec).ExtClass) (A : (Bls.ksRootByKind S P dV dA chDec).Adv)
    (hacc : ∀ ω, Bls.AcceptRoot P (A.output ω).1 (A.output ω).2.1)
    (hnw : ∀ ω cs, ¬ (Bls.ksRootByKind S P dV dA chDec).rel ω (A.output ω).1 cs)
    {ε : ℝ} (hε : ε < 1) :
    ¬ Bls.RootChildrenByKindKnowledgeSound S P dV dA chDec (fun _ => True) ℰ ε :=
  not_knowledgeSoundWith_of_false_accept _ ℰ A (fun _ => trivial) hacc hnw hε


end StagesBLS

end

end IxCCAiur.Compression.ChainModels
