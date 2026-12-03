import IxCCAiur.Compression.EndToEndChain
import Ix.Cert.AiurCompression.TerminalRelation
import Ix.Cert.Crypto.ExtractionWith

/-! # First step of the compiled L3 chain for the shipped terminal

For `verify_v1` the pairing of the folded accumulator is checked inside the stage-4 program, so
the bridge from the terminal SCS to the stage-4 execution needs only SCS satisfaction (no
external pairing premise). `TerminalToStage4BN254` is that bridge: compiler correctness of the
PLONK export of the stage-4 circuit, a deterministic statement with no cryptographic content.
The cryptographic step is the named `PlonkBsb22KnowledgeSound`.

The composed chain (`RunChain.l3_run_chain_sound_bn254`) uses the extractor-class form
`PlonkBsb22KnowledgeSoundWith` and the bridge with a decoder, `TerminalToStage4DecBN254`: the
stage-4 data the next crossing works with is read from the extracted wire assignment by `dec4`
(the readout of the stage-4 input wires), and a satisfying assignment yields a stage-4 witness
under the decoded key that accepts the decoded bytes.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.TerminalChain

open Ix.Cert.AiurCompression
open Ix.Cert.Compression.OuterRelation (BilinearPairing)
open IxCCAiur.Compression.EndToEndChain

open Ix.Cert.Crypto in
/-- **Open compiler-correctness bridge** for the shipped terminal: a wire assignment
satisfying the pinned SCS on the limbs of `S` yields a compiled stage-4 witness on those limbs.
A deterministic statement about the PLONK export of the stage-4 circuit; not a cryptographic
assumption, and not proved. -/
def TerminalToStage4BN254 {sha256 : List UInt8 → List UInt8}
    (key : AiurScsTerminalKey sha256) (bp : BilinearPairing) (M : KzgPairingSpec.BN254G1Model bp)
    (anchors : bp.G2 × bp.G2) (finalCfg : KzgPackedPure.FinalConfig) (H : List Ix.Cert.Compression.Foreign.BN254Fr → Ix.Cert.Compression.Foreign.BN254Fr) : Prop :=
  ∀ (S : Vector UInt8 32) (w : Nat → Ix.Cert.Compression.Foreign.BN254Fr),
    key.spec.scs.Satisfied w (terminalPublics S) H →
    Nonempty (IxccKzgFinalStageBN254 bp M anchors finalCfg
      (terminalPublicLimbs S).1 (terminalPublicLimbs S).2)

open Ix.Cert.Crypto in
/-- **Terminal-to-stage-4 step for `verify_v1`.** Under `PlonkBsb22KnowledgeSound` and the
compiler bridge, the probability that the terminal verifier accepts a statement `S` while no
compiled stage-4 witness exists on the limbs of `S` is at most `ε`, for an algebraic adversary
in the class `𝒜` of the assumption. -/
theorem verifyV1_terminal_to_stage4_bn254 {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    {𝒜 : (terminalKsSpec key arg).Adv → Prop} {ε : ℝ}
    (hKS : PlonkBsb22KnowledgeSound key arg 𝒜 ε)
    {bp : BilinearPairing} {M : KzgPairingSpec.BN254G1Model bp} {anchors : bp.G2 × bp.G2}
    {finalCfg : KzgPackedPure.FinalConfig}
    (bridge : ∀ ω, TerminalToStage4BN254 key bp M anchors finalCfg (arg.bsb22 ω))
    (A : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlg : ∀ ω, arg.repValid ω (A.output ω)) :
    prob (fun ω =>
      arg.plonkVerify ω key.vkBytes (terminalPublics (A.output ω).1) (A.output ω).2.1 ∧
      ¬ Nonempty (IxccKzgFinalStageBN254 bp M anchors finalCfg
        (terminalPublicLimbs (A.output ω).1).1 (terminalPublicLimbs (A.output ω).1).2)) ≤ ε :=
  KnowledgeSoundAgainst.consequence (K := terminalKsSpec key arg) hKS A hA hAlg _
    fun ω w hw => bridge ω _ w hw

open Ix.Cert.Crypto in
/-- **Named assumption (heuristic assumption about the concrete-hash verifier): knowledge
soundness of the terminal PLONK + BSB22 argument with an extractor class.** As
`PlonkBsb22KnowledgeSound`, with the extractor of every algebraic adversary of `𝒜` in the class
`ℰ` (intended reading: an efficient algorithm given the adversary). With `ℰ` the class of all
extractors it is `PlonkBsb22KnowledgeSound` (`knowledgeSoundWith_top_iff`). -/
def PlonkBsb22KnowledgeSoundWith {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
    (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω)
    (𝒜 : (terminalKsSpec key arg).Adv → Prop) (ℰ : (terminalKsSpec key arg).ExtClass)
    (ε : ℝ) : Prop :=
  KnowledgeSoundWith (terminalKsSpec key arg) 𝒜 ℰ ε

open Ix.Cert.Crypto in
/-- **Open compiler-correctness bridge with a decoder** for the shipped terminal. `dec4 w` is
the readout of the stage-4 input wires of the PLONK export from the wire assignment `w`: the
stage-4 key and the policy, claims and proof bytes stage 4 verifies. A wire assignment
satisfying the pinned SCS on the limbs of `S` yields a compiled stage-4 witness on those limbs
whose key is the decoded key, such that `verifyAccumulatorV1` accepts the decoded bytes under
that key and the folded accumulator it outputs passes the pairing check. A deterministic
statement about the PLONK export of the stage-4 circuit (including the decoder); not a
cryptographic assumption, and not proved. -/
def TerminalToStage4DecBN254 {sha256 : List UInt8 → List UInt8}
    (key : AiurScsTerminalKey sha256) (bp : BilinearPairing) (M : KzgPairingSpec.BN254G1Model bp)
    (anchors : bp.G2 × bp.G2) (finalCfg : KzgPackedPure.FinalConfig)
    (H : List Ix.Cert.Compression.Foreign.BN254Fr → Ix.Cert.Compression.Foreign.BN254Fr)
    (dec4 : (Nat → Ix.Cert.Compression.Foreign.BN254Fr) →
      KzgWire.PackedKey × List UInt8 × List UInt8 × List UInt8) : Prop :=
  ∀ (S : Vector UInt8 32) (w : Nat → Ix.Cert.Compression.Foreign.BN254Fr),
    key.spec.scs.Satisfied w (terminalPublics S) H →
    ∃ s₄ : IxccKzgFinalStageBN254 bp M anchors finalCfg
        (terminalPublicLimbs S).1 (terminalPublicLimbs S).2,
      s₄.key = (dec4 w).1 ∧
      (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg s₄.key
        (terminalPublicLimbs S).1 (terminalPublicLimbs S).2
        (KzgPairingSpec.uint8ListToByteList (dec4 w).2.1)
        (KzgPairingSpec.uint8ListToByteList (dec4 w).2.2.1)
        (KzgPairingSpec.uint8ListToByteList (dec4 w).2.2.2)).ok = 1 ∧
      bn254DeferredVal bp anchors
        (M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg s₄.key
          (terminalPublicLimbs S).1 (terminalPublicLimbs S).2
          (KzgPairingSpec.uint8ListToByteList (dec4 w).2.1)
          (KzgPairingSpec.uint8ListToByteList (dec4 w).2.2.1)
          (KzgPairingSpec.uint8ListToByteList (dec4 w).2.2.2)).a,
         M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg s₄.key
          (terminalPublicLimbs S).1 (terminalPublicLimbs S).2
          (KzgPairingSpec.uint8ListToByteList (dec4 w).2.1)
          (KzgPairingSpec.uint8ListToByteList (dec4 w).2.2.1)
          (KzgPairingSpec.uint8ListToByteList (dec4 w).2.2.2)).b) = 1

/-- The bridge with a decoder implies the bridge without one. -/
theorem TerminalToStage4DecBN254.toNonempty {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {bp : BilinearPairing} {M : KzgPairingSpec.BN254G1Model bp}
    {anchors : bp.G2 × bp.G2} {finalCfg : KzgPackedPure.FinalConfig}
    {H : List Ix.Cert.Compression.Foreign.BN254Fr → Ix.Cert.Compression.Foreign.BN254Fr}
    {dec4 : (Nat → Ix.Cert.Compression.Foreign.BN254Fr) →
      KzgWire.PackedKey × List UInt8 × List UInt8 × List UInt8}
    (h : TerminalToStage4DecBN254 key bp M anchors finalCfg H dec4) :
    TerminalToStage4BN254 key bp M anchors finalCfg H :=
  fun S w hw => (h S w hw).elim fun s₄ _ => ⟨s₄⟩

end IxCCAiur.Compression.TerminalChain
