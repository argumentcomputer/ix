import IxCCAiur.Compression.EndToEndChain
import Ix.Cert.AiurCompression.TerminalRelation

/-! # First step of the compiled L3 chain for the shipped terminal

For `verify_v1` the pairing of the folded accumulator is checked inside the stage-4 program, so
the bridge from the terminal SCS to the stage-4 execution needs only SCS satisfaction (no
external pairing premise). `TerminalToStage4BN254` is that bridge: compiler correctness of the
PLONK export of the stage-4 circuit, a deterministic statement with no cryptographic content.
The cryptographic step is the named `PlonkBsb22KnowledgeSound`. The full chain over one run is
`RunChain.l3_run_chain_sound_bn254`.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.TerminalChain

open Ix.Cert.AiurCompression
open Ix.Cert.Compression.OuterRelation (BilinearPairing)
open IxCCAiur.Compression.EndToEndChain

open Ix.Cert.Crypto in
/-- Compiler bridge for the shipped terminal: a wire assignment satisfying the pinned SCS on the
limbs of `S` yields a compiled stage-4 witness on those limbs. -/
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
compiled stage-4 witness exists on the limbs of `S` is at most `ε t q`. -/
theorem verifyV1_terminal_to_stage4_bn254 {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    {Budget : ℕ → ((terminalKsSpec key arg).setting.SRS →
      OracleComp (terminalKsSpec key arg).setting.Q (terminalKsSpec key arg).setting.R
        (Vector UInt8 32 × List UInt8 × arg.Rep)) → Prop}
    {ε : ℕ → ℕ → ℝ} (hKS : PlonkBsb22KnowledgeSound key arg Budget ε)
    {bp : BilinearPairing} {M : KzgPairingSpec.BN254G1Model bp} {anchors : bp.G2 × bp.G2}
    {finalCfg : KzgPackedPure.FinalConfig}
    (bridge : ∀ ω, TerminalToStage4BN254 key bp M anchors finalCfg (arg.bsb22 ω))
    {t q : ℕ} (A : Adversary arg.setting (Vector UInt8 32 × List UInt8 × arg.Rep))
    (hB : Budget t A.run) (hQ : ∀ s, (A.run s).QueryBounded q)
    (hAlg : ∀ ω, arg.repValid ω (A.output ω)) :
    prob (fun ω =>
      arg.plonkVerify ω key.vkBytes (terminalPublics (A.output ω).1) (A.output ω).2.1 ∧
      ¬ Nonempty (IxccKzgFinalStageBN254 bp M anchors finalCfg
        (terminalPublicLimbs (A.output ω).1).1 (terminalPublicLimbs (A.output ω).1).2)) ≤ ε t q :=
  KnowledgeSound.consequence (K := terminalKsSpec key arg) hKS A hB hQ hAlg _
    fun ω w hw => bridge ω _ w hw

end IxCCAiur.Compression.TerminalChain
