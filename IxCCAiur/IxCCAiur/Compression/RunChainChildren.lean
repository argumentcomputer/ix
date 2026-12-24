import IxCCAiur.Compression.RunChainBls
import IxCCAiur.Compression.RecursionEntryPure
import Ix.Cert.Aggr.RecursionKeys

/-! # The root crossing with its children exposed

The run-chain theorems (`RunChain.l3_run_chain_sound_bn254`,
`RunChain.Bls.l3_run_chain_sound_bls12381`) cross the root FRI step with `RootKnowledgeSound`,
whose relation only says that an accepted `ix_aggr` tree bound to the root claims exists. A
consumer of the aggregation children (for instance the leaf crossing of the IxVM children) needs
the extractor to also return those children, as the byte nodes the aggregation circuit verifies.
This module states that stronger root assumption and composes it with the chain below the root.

* `childKeyClaims t`: the verifying-key and claims bytes of the verified children of an accepted
  tree `t`, in the order of `AcceptedAggrTree.childProofs`.
* `ChildAcceptedInCircuit dV dA n`: the aggregation circuit's own child check
  (`RecursionEntryPure.aggrVerifyChildBytes`, IxVM key digest `dV`, aggregator key digest `dA`)
  accepts the byte node `n = (key, claims, proof)` for some child kind.
* `ksRootC S P dV dA`: the root argument of `ksRoot` (same statement, proof, representations and
  verifier `AcceptRoot`) whose witness is a list of byte nodes, with relation "an accepted tree
  bound to the claims has exactly these children's key and claims bytes, and the circuit's
  child check accepts every node".
* `RootChildrenKnowledgeSound`: knowledge soundness of `ksRootC` against an adversary class with
  an extractor class and an error; `rootChildren_weaken` derives `RootKnowledgeSound` from it.
* `ClaimsBindingPinned bind`: the claims-binding relation is functional in both directions;
  `not_claimsBindingPinned_true` shows that the trivial relation is not.
* `l3_run_chain_children_sound_{bn254,bls12381}`: the chain below the root
  (`l3_run_chain_to_root_sound_*`), whose conclusion includes acceptance of the root adversary's
  output by the root verifier, composed with `RootChildrenKnowledgeSound` on the root adversary
  built from the extracted data. The bound adds the root error once.

For both curves the `q`-DLOG terms of the bound come from the SHPLONK stages: the reduction
`ShplonkStageKs.rootReduction` is a definition, its correctness is proved
(`ShplonkStageKs.rootReduction_correct`, no hypothesis about running time), `q`-DLOG hardness is
assumed (`QDlogHard`), and the budget statements `hRed43`, `hRed32` are the only assumptions
about running time, which Lean cannot express.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.RunChain

noncomputable section

open Ix.Cert.Compression.Foreign (BN254Fr)
open Ix.Cert.AiurCompression
open Ix.Cert.MultiStark (K)
open Ix.Cert.Aggr
open Ix.Cert.Aggr.Recursion (ByteNode)
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.TerminalChain (PlonkBsb22KnowledgeSoundWith)
open IxCCAiur.Compression.ShplonkAgm (AgmRep HonestAnchors)
open IxCCAiur.Compression.ShplonkStageKs
open Ix.Cert.Crypto
open Polynomial

/-- A terminal bound `Pr[T ∧ ¬ C] ≤ ε` whose conclusion `C` implies an event `V`, and a bound
`Pr[V ∧ ¬ R] ≤ ε'`, give `Pr[T ∧ (¬ C ∨ ¬ R)] ≤ ε + ε'`. -/
theorem prob_terminal_or_le {Ω : Type} [Fintype Ω] {T C V R : Ω → Prop} {ε ε' : ℝ}
    (hT : prob (fun ω => T ω ∧ ¬ C ω) ≤ ε) (hCV : ∀ ω, C ω → V ω)
    (hR : prob (fun ω => V ω ∧ ¬ R ω) ≤ ε') :
    prob (fun ω => T ω ∧ (¬ C ω ∨ ¬ R ω)) ≤ ε + ε' := by
  refine (prob_mono fun ω h => ?_).trans ((prob_or_le _ _).trans (add_le_add hT hR))
  obtain ⟨hTω, hbad⟩ := h
  by_cases hC : C ω
  · exact Or.inr ⟨hCV ω hC, hbad.resolve_left (not_not.mpr hC)⟩
  · exact Or.inl ⟨hTω, hC⟩

/-! ## Children of an accepted tree and the circuit's child check -/

/-- The verifying-key and claims bytes of the verified children of an accepted tree, in the
order of `AcceptedAggrTree.childProofs`. -/
def childKeyClaims
    {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) →
      (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim rootStmt) : List (ByteArray × ByteArray) :=
  t.childProofs.map fun vp => (vp.vkBytes, vp.claimsBytes)

/-- **The aggregation circuit's child check** on the byte node `n = (key, claims, proof)`: for
some child kind, `aggr_load_sys` then `aggr_verify_child` (`aggrVerifyChildBytes`) accepts, i.e.
the key bytes hash to the IxVM key digest `dV` (kind `0`) or to the aggregator's own key digest
`dA` (other kinds) and the decode/verify core accepts the claims and proof bytes. `dV` and `dA`
are public parameters of the aggregation circuit. -/
def ChildAcceptedInCircuit (dV dA : StarkWire.Digest32Words) (n : ByteNode) : Prop :=
  ∃ kind : Nat, RecursionEntryPure.aggrVerifyChildBytes kind dV dA
    (CompressWrapSpec.ofUInt8List n.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1

/-- **Pinned claims binding.** The relation `bind c s` ("root claims bytes `c` bind the root
statement `s`") determines the statement from the claims and the claims from the statement. -/
def ClaimsBindingPinned
    (bind : List UInt8 → _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption
      Address K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop) :
    Prop :=
  (∀ c s s', bind c s → bind c s' → s = s') ∧ (∀ c c' s, bind c s → bind c' s → c = c')

/-- The trivial binding relation is not pinned: two distinct binding statements are both bound
by the same claims. -/
theorem not_claimsBindingPinned_true : ¬ ClaimsBindingPinned fun _ _ => True := by
  intro h
  have hs := h.1 [] (.bindingStmt ⟨ByteArray.empty⟩) (.bindingStmt ⟨⟨#[0]⟩⟩) trivial trivial
  have hd := congrArg (fun s : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry => match s with
        | .bindingStmt b => b.hash.data.size
        | _ => 0) hs
  simp at hd

/-- The byte nodes `cs` are the children of the root statement bound by the claims `c`: some
statement is bound by `c`, and for every statement `c` binds there is an accepted tree whose
children have exactly the key and claims bytes of `cs`, each node accepted by the aggregation
circuit's child check. -/
def RootChildrenOf
    (sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) →
      (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (bind : List UInt8 → _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption
      Address K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (dV dA : StarkWire.Digest32Words) (c : List UInt8) (cs : List ByteNode) : Prop :=
  (∃ rootStmt, bind c rootStmt) ∧
  ∀ rootStmt, bind c rootStmt → ∃ t : AcceptedAggrTree sem batchClaim rootStmt,
    cs.map (fun n => (n.1, n.2.1)) = childKeyClaims t ∧ ∀ n ∈ cs, ChildAcceptedInCircuit dV dA n

/-! ## BN254 -/

/-- **The root step with its children (BN254).** Statement, proof, representations and verifier
as `ksRoot` (`AcceptRoot`); the witness is a list of byte nodes `(key, claims, proof)`, and the
relation is that some accepted `ix_aggr` tree whose root statement the claims bind has exactly
the key and claims bytes of the nodes as its children (`childKeyClaims`), and the aggregation
circuit's child check accepts every node (`ChildAcceptedInCircuit dV dA`). -/
def ksRootC {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254)
    (dV dA : StarkWire.Digest32Words) : KsSpec Ω where
  setting := S
  Stmt := List UInt8 × List UInt8
  Proof := List UInt8
  Rep := Unit
  Wit := List ByteNode
  verify _ x p := AcceptRoot P x p
  repValid _ _ := True
  rel _ x cs := ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) (t : AcceptedAggrTree P.sem P.batchClaim rootStmt),
    P.claimsBindStmt x.1 rootStmt ∧ cs.map (fun n => (n.1, n.2.1)) = childKeyClaims t ∧
      ∀ c ∈ cs, ChildAcceptedInCircuit dV dA c

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the root FRI
step with its children (BN254).**
What is extracted, by an extractor of the class `ℰ`: for the root `CompressWrap` proof accepted
under the pinned root key on the root statement of the claims, the byte nodes of the children of
an accepted `ix_aggr` tree whose root statement the claims bind, each accepted by the aggregation
circuit's child check. The verifier is the pure port of the outermost stage's STARK verifier
with the concrete BLAKE3 transcript, run inside a circuit; CertiFRI's random-oracle theorem
covers a natively verified proof only and does not apply. It implies `RootKnowledgeSound`
(`rootChildren_weaken`). -/
def RootChildrenKnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (dV dA : StarkWire.Digest32Words) (𝒜 : StageClass (ksRootC S P dV dA))
    (ℰ : (ksRootC S P dV dA).ExtClass) (ε : ℝ) : Prop :=
  KnowledgeSoundWith (ksRootC S P dV dA) 𝒜 ℰ ε

/-- The root assumption with children implies the root assumption, for the same adversary class
and error and the class of all (trivial) root extractors: the extracted children witness the
existence of the bound tree. -/
theorem rootChildren_weaken {Ω : Type} [Fintype Ω] {S : Setting Ω} {P : ChainParamsBN254}
    {dV dA : StarkWire.Digest32Words}
    {𝒜 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ℰ : (ksRootC S P dV dA).ExtClass} {ε : ℝ}
    (h : RootChildrenKnowledgeSound S P dV dA 𝒜 ℰ ε) :
    RootKnowledgeSound S P 𝒜 (fun _ _ => True) ε := by
  intro A hA _
  obtain ⟨E, -, hE⟩ := h A hA fun _ => trivial
  refine ⟨fun _ => (), trivial, (prob_mono fun ω hf => ?_).trans hE⟩
  obtain ⟨hv, hn⟩ := hf
  refine And.intro hv fun hr => hn ?_
  obtain ⟨rs, t, hb, -, -⟩ := hr
  exact ⟨rs, ⟨t⟩, hb⟩

/-- Under a pinned claims binding, the relation of `ksRootC` gives the children of the root
statement the claims bind. -/
theorem rootChildrenOf_of_rel {Ω : Type} {S : Setting Ω} {P : ChainParamsBN254}
    {dV dA : StarkWire.Digest32Words} (hbind : ClaimsBindingPinned P.claimsBindStmt) {ω : Ω}
    {x : List UInt8 × List UInt8} {cs : List ByteNode} (h : (ksRootC S P dV dA).rel ω x cs) :
    RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA x.1 cs := by
  obtain ⟨rs, t, hb, hm, hok⟩ := h
  exact ⟨⟨rs, hb⟩, fun rs' hb' => by
    obtain rfl := hbind.1 _ _ _ hb hb'
    exact ⟨t, hm, hok⟩⟩

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Soundness of the compiled L3 chain with the root children (BN254), over one run.**

With the hypotheses of `l3_run_chain_to_root_sound_bn254`, the root assumption with children
`hRC` for the class `𝒜R` with extractor class `ℰR` and error `εR`, closure of `𝒜R` under the
root adversary built from extractors in the classes of the crossings below the root
(`closureR`), and a pinned claims binding (`hbind`), there are extractors
`ET, E43, E32, E21, ER` in their classes such that the probability that the native terminal
verifier accepts while either the conclusion below the root fails (a non-root conjunct of the
chain conclusion, or acceptance of the root adversary's output by the root verifier) or the
byte nodes `ER` extracts from the root adversary's output are not the children of the root
statement the claims bind (`RootChildrenOf`) is at most the bound of
`l3_run_chain_to_root_sound_bn254` plus `εR`. -/
theorem l3_run_chain_children_sound_bn254 {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω}
    (P : ChainParamsBN254) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BN254Fr)
    (hPinned : ManifestPinned sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (hbind : ClaimsBindingPinned P.claimsBindStmt)
    (dec4 : (Nat → BN254Fr) → Data4)
    (bridges : CompilerBridgesBN254 key arg P anch dec4)
    (hHonest : ∀ ω, HonestAnchors P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting BN254Fr} {D : ℕ} (Kz : KzgSetting arg.setting PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (arg.setting.SRS → OracleComp arg.setting.Q arg.setting.R BN254Fr) → Prop}
    {εQ : ℕ → ℝ} (hQ : QDlogHard Kz BudQ εQ)
    {𝒜T : (terminalKsSpec key arg).Adv → Prop} {ℰT : (terminalKsSpec key arg).ExtClass}
    {εT : ℝ} (hT : PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT)
    {𝒜43 : StageClass (ks43BN254 arg.setting P anch g τOf)}
    {ℰ43 : (ks43BN254 arg.setting P anch g τOf).ExtClass} {εI43 : ℝ}
    (hI43 : ShplonkIopKnowledgeSound (ks43BN254 arg.setting P anch g τOf)
      (view43BN254 arg.setting P anch g τOf hHonest) 𝒜43 ℰ43 εI43)
    {𝒜32 : StageClass (ks32BN254 arg.setting P anch g τOf)}
    {ℰ32 : (ks32BN254 arg.setting P anch g τOf).ExtClass} {εI32 : ℝ}
    (hI32 : ShplonkIopKnowledgeSound (ks32BN254 arg.setting P anch g τOf)
      (view32BN254 arg.setting P anch g τOf hHonest) 𝒜32 ℰ32 εI32)
    {𝒜21 : StageClass (ks21 arg.setting P)} {ℰ21 : (ks21 arg.setting P).ExtClass} {ε21 : ℝ}
    (h21 : Stage21KnowledgeSound arg.setting P 𝒜21 ℰ21 ε21)
    (dV dA : StarkWire.Digest32Words)
    {𝒜R : StageClass (ksRootC arg.setting P dV dA)} {ℰR : (ksRootC arg.setting P dV dA).ExtClass}
    {εR : ℝ} (hRC : RootChildrenKnowledgeSound arg.setting P dV dA 𝒜R ℰR εR)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : FoldChallengeBoundBN254 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data4 →
      KzgWire.G1Point → BN254Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data3 →
      KzgWire.G1Point → BN254Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21
      𝒜K 𝒜B 𝒜F)
    (closureR : ∀ A' ET E43 E32 E21, 𝒜 A' → ℰT (advTerminal P A') ET →
      ℰ43 (adv43 P dec4 rep43 A' ET) E43 → ℰ32 (adv32 P dec4 rep43 rep32 A' ET E43) E32 →
      ℰ21 (adv21 P dec4 rep43 rep32 A' ET E43 E32) E21 →
      𝒜R (advRoot P dec4 rep43 rep32 A' ET E43 E32 E21))
    (tA tET tE43 : ℕ) (rc43 rc32 : ReductionCost)
    (hRed43 : ∀ A' ET, 𝒜 A' → ℰT (advTerminal P A') ET →
      BudQ (budget43 tA tET rc43 D)
        (rootReduction Kz (view43BN254 arg.setting P anch g τOf hHonest)
          (adv43 P dec4 rep43 A' ET)).run)
    (hRed32 : ∀ A' ET E43, 𝒜 A' → ℰT (advTerminal P A') ET →
      ℰ43 (adv43 P dec4 rep43 A' ET) E43 →
      BudQ (budget32 tA tET tE43 rc32 D)
        (rootReduction Kz (view32BN254 arg.setting P anch g τOf hHonest)
          (adv32 P dec4 rep43 rep32 A' ET E43)).run)
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ET, ℰT (advTerminal P A) ET → ∀ ω Q,
      AgmRep P.M g (τOf ω) Q
        (rep43 (arg.setting.srs ω) (A.output ω) (d4Of P dec4 ET (A.output ω)) Q))
    (hAlg32 : ∀ ET E43, ℰT (advTerminal P A) ET → ℰ43 (adv43 P dec4 rep43 A ET) E43 →
      ∀ ω Q, AgmRep P.M g (τOf ω) Q
        (rep32 (arg.setting.srs ω) (A.output ω)
          (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)) Q)) :
    ∃ ET E43 E32 E21 ER, ℰT (advTerminal P A) ET ∧ ℰ43 (adv43 P dec4 rep43 A ET) E43 ∧
      ℰ32 (adv32 P dec4 rep43 rep32 A ET E43) E32 ∧
      ℰ21 (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 ∧
      ℰR (advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER ∧
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublics (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (L3RunNonRootConclusionBN254 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            (ksRoot arg.setting P).verify ω
              ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
              ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1) ∨
          ¬ RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA (A.output ω).1
            (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω)))) ≤
      εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D) + εT + εI43 + εI32 + ε21 + εK + εB + εF +
        εR := by
  obtain ⟨ET, E43, E32, E21, h1, h2, h3, h4, hmain⟩ :=
    l3_run_chain_to_root_sound_bn254 P anch g τOf hPinned hCfgPol dec4 bridges hHonest Kz hτ hQ
      hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure tA tET tE43 rc43 rc32 hRed43 hRed32 A
      hA hAlgT hAlg43 hAlg32
  obtain ⟨ER, hERc, hER⟩ := hRC (advRoot P dec4 rep43 rep32 A ET E43 E32 E21)
    (closureR A ET E43 E32 E21 hA h1 h2 h3 h4) fun _ => trivial
  refine ⟨ET, E43, E32, E21, ER, h1, h2, h3, h4, hERc,
    (prob_mono fun ω h => ?_).trans (prob_terminal_or_le hmain (fun _ h => h.2) hER)⟩
  obtain ⟨hTω, hbad⟩ := h
  refine ⟨hTω, hbad.imp id fun hn hrel => hn ?_⟩
  have hc : ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1.1 = (A.output ω).1 := by
    erw [advRoot_output]
    rfl
  exact (congrArg (fun c => RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA c
    (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω))) hc).mp
    (rootChildrenOf_of_rel hbind hrel)

end

/-! ## BLS12-381 -/

namespace Bls

noncomputable section

open Ix.Cert.Compression.Bls12381.Field (BLS12381Fr)
open Ix.Cert.AiurCompression
open Ix.Cert.MultiStark (K)
open Ix.Cert.Aggr
open Ix.Cert.Aggr.Recursion (ByteNode)
open IxCCAiur.Compression.KzgPairingSpec
open IxCCAiur.Compression.ShplonkAgm (HonestAnchorsBls)
open IxCCAiur.Compression.ShplonkStageKs
open Ix.Cert.Crypto
open Polynomial

/-- **The root step with its children (BLS12-381).** As `RunChain.ksRootC`. -/
def ksRootC {Ω : Type} (S : Setting Ω) (P : ChainParamsBLS12381)
    (dV dA : StarkWire.Digest32Words) : KsSpec Ω where
  setting := S
  Stmt := List UInt8 × List UInt8
  Proof := List UInt8
  Rep := Unit
  Wit := List ByteNode
  verify _ x p := AcceptRoot P x p
  repValid _ _ := True
  rel _ x cs := ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) (t : AcceptedAggrTree P.sem P.batchClaim rootStmt),
    P.claimsBindStmt x.1 rootStmt ∧ cs.map (fun n => (n.1, n.2.1)) = childKeyClaims t ∧
      ∀ c ∈ cs, ChildAcceptedInCircuit dV dA c

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the root FRI
step with its children (BLS12-381).** As `RunChain.RootChildrenKnowledgeSound`. -/
def RootChildrenKnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBLS12381)
    (dV dA : StarkWire.Digest32Words) (𝒜 : StageClass (ksRootC S P dV dA))
    (ℰ : (ksRootC S P dV dA).ExtClass) (ε : ℝ) : Prop :=
  KnowledgeSoundWith (ksRootC S P dV dA) 𝒜 ℰ ε

/-- The root assumption with children implies the root assumption (BLS12-381). -/
theorem rootChildren_weaken {Ω : Type} [Fintype Ω] {S : Setting Ω} {P : ChainParamsBLS12381}
    {dV dA : StarkWire.Digest32Words}
    {𝒜 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ℰ : (ksRootC S P dV dA).ExtClass} {ε : ℝ}
    (h : RootChildrenKnowledgeSound S P dV dA 𝒜 ℰ ε) :
    RootKnowledgeSound S P 𝒜 (fun _ _ => True) ε := by
  intro A hA _
  obtain ⟨E, -, hE⟩ := h A hA fun _ => trivial
  refine ⟨fun _ => (), trivial, (prob_mono fun ω hf => ?_).trans hE⟩
  obtain ⟨hv, hn⟩ := hf
  refine And.intro hv fun hr => hn ?_
  obtain ⟨rs, t, hb, -, -⟩ := hr
  exact ⟨rs, ⟨t⟩, hb⟩

/-- Under a pinned claims binding, the relation of `ksRootC` gives the children of the root
statement the claims bind (BLS12-381). -/
theorem rootChildrenOf_of_rel {Ω : Type} {S : Setting Ω} {P : ChainParamsBLS12381}
    {dV dA : StarkWire.Digest32Words} (hbind : ClaimsBindingPinned P.claimsBindStmt) {ω : Ω}
    {x : List UInt8 × List UInt8} {cs : List ByteNode} (h : (ksRootC S P dV dA).rel ω x cs) :
    RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA x.1 cs := by
  obtain ⟨rs, t, hb, hm, hok⟩ := h
  exact ⟨⟨rs, hb⟩, fun rs' hb' => by
    obtain rfl := hbind.1 _ _ _ hb hb'
    exact ⟨t, hm, hok⟩⟩

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Soundness of the compiled L3 chain with the root children (BLS12-381), over one run.**
As `RunChain.l3_run_chain_children_sound_bn254`, from `l3_run_chain_to_root_sound_bls12381`. -/
theorem l3_run_chain_children_sound_bls12381 {Ω : Type} [Fintype Ω]
    {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKeyBls sha256} {arg : TerminalArgumentBls Ω}
    (P : ChainParamsBLS12381) (anch : arg.setting.SRS → P.bp.G2 × P.bp.G2)
    (g : P.bp.G1) (τOf : Ω → BLS12381Fr)
    (hPinned : ManifestPinnedFor .bls12381 sha256 P.manifest)
    (hCfgPol : P.cfg.policyDigest =
      KzgWire.blake3HashWords (uint8ListToByteList P.manifest.policy.encode))
    (hbind : ClaimsBindingPinned P.claimsBindStmt)
    (dec4 : (Nat → BLS12381Fr) → Data4)
    (bridges : CompilerBridgesBLS12381 key arg P anch dec4)
    (hHonest : ∀ ω, HonestAnchorsBls P.bp g (anch (arg.setting.srs ω)) (τOf ω))
    {PS : PairingSetting BLS12381Fr} {D : ℕ} (Kz : KzgSetting arg.setting PS D)
    (hτ : ∀ ω, Kz.τOf ω = τOf ω)
    {BudQ : ℕ → (arg.setting.SRS → OracleComp arg.setting.Q arg.setting.R BLS12381Fr) → Prop}
    {εQ : ℕ → ℝ} (hQ : QDlogHard Kz BudQ εQ)
    {𝒜T : (terminalKsSpecBls key arg).Adv → Prop} {ℰT : (terminalKsSpecBls key arg).ExtClass}
    {εT : ℝ} (hT : PlonkBsb22KnowledgeSoundBls key arg 𝒜T ℰT εT)
    {𝒜43 : StageClass (ks43BLS12381 arg.setting P anch g τOf)}
    {ℰ43 : (ks43BLS12381 arg.setting P anch g τOf).ExtClass} {εI43 : ℝ}
    (hI43 : ShplonkIopKnowledgeSound (ks43BLS12381 arg.setting P anch g τOf)
      (view43BLS12381 arg.setting P anch g τOf hHonest) 𝒜43 ℰ43 εI43)
    {𝒜32 : StageClass (ks32BLS12381 arg.setting P anch g τOf)}
    {ℰ32 : (ks32BLS12381 arg.setting P anch g τOf).ExtClass} {εI32 : ℝ}
    (hI32 : ShplonkIopKnowledgeSound (ks32BLS12381 arg.setting P anch g τOf)
      (view32BLS12381 arg.setting P anch g τOf hHonest) 𝒜32 ℰ32 εI32)
    {𝒜21 : StageClass (ks21 arg.setting P)} {ℰ21 : (ks21 arg.setting P).ExtClass} {ε21 : ℝ}
    (h21 : Stage21KnowledgeSound arg.setting P 𝒜21 ℰ21 ε21)
    (dV dA : StarkWire.Digest32Words)
    {𝒜R : StageClass (ksRootC arg.setting P dV dA)} {ℰR : (ksRootC arg.setting P dV dA).ExtClass}
    {εR : ℝ} (hRC : RootChildrenKnowledgeSound arg.setting P dV dA 𝒜R ℰR εR)
    {𝒜K : Adversary arg.setting (KzgWire.ByteList × KzgWire.ByteList) → Prop} {εK : ℝ}
    (hK : KzgBlake3CollisionResistant arg.setting 𝒜K εK)
    {𝒜B : Adversary arg.setting (List UInt8 × List UInt8) → Prop} {εB : ℝ}
    (hB3 : Blake3CollisionResistant arg.setting 𝒜B εB)
    {𝒜F : Adversary arg.setting (Option FoldQuery) → Prop} {εF : ℝ}
    (hF : FoldChallengeBoundBLS12381 arg.setting P.bp P.M anch 𝒜F εF)
    (rep43 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data4 →
      KzgWire.G1Point → BLS12381Fr[X])
    (rep32 : arg.setting.SRS → List UInt8 × List UInt8 × arg.Rep → Data3 →
      KzgWire.G1Point → BLS12381Fr[X])
    {𝒜 : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep) → Prop}
    (closure : ChainClosureToRootBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21
      𝒜K 𝒜B 𝒜F)
    (closureR : ∀ A' ET E43 E32 E21, 𝒜 A' → ℰT (advTerminal P A') ET →
      ℰ43 (adv43 P dec4 rep43 A' ET) E43 → ℰ32 (adv32 P dec4 rep43 rep32 A' ET E43) E32 →
      ℰ21 (adv21 P dec4 rep43 rep32 A' ET E43 E32) E21 →
      𝒜R (advRoot P dec4 rep43 rep32 A' ET E43 E32 E21))
    (tA tET tE43 : ℕ) (rc43 rc32 : ReductionCost)
    (hRed43 : ∀ A' ET, 𝒜 A' → ℰT (advTerminal P A') ET →
      BudQ (budget43 tA tET rc43 D)
        (rootReduction Kz (view43BLS12381 arg.setting P anch g τOf hHonest)
          (adv43 P dec4 rep43 A' ET)).run)
    (hRed32 : ∀ A' ET E43, 𝒜 A' → ℰT (advTerminal P A') ET →
      ℰ43 (adv43 P dec4 rep43 A' ET) E43 →
      BudQ (budget32 tA tET tE43 rc32 D)
        (rootReduction Kz (view32BLS12381 arg.setting P anch g τOf hHonest)
          (adv32 P dec4 rep43 rep32 A' ET E43)).run)
    (A : Adversary arg.setting (List UInt8 × List UInt8 × arg.Rep)) (hA : 𝒜 A)
    (hAlgT : ∀ ω, arg.repValid ω ((advTerminal P A).output ω))
    (hAlg43 : ∀ ET, ℰT (advTerminal P A) ET → ∀ ω Q,
      AgmRepBls P.M g (τOf ω) Q
        (rep43 (arg.setting.srs ω) (A.output ω) (d4Of P dec4 ET (A.output ω)) Q))
    (hAlg32 : ∀ ET E43, ℰT (advTerminal P A) ET → ℰ43 (adv43 P dec4 rep43 A ET) E43 →
      ∀ ω Q, AgmRepBls P.M g (τOf ω) Q
        (rep32 (arg.setting.srs ω) (A.output ω)
          (d3Of P dec4 rep43 ET E43 (arg.setting.srs ω) (A.output ω)) Q)) :
    ∃ ET E43 E32 E21 ER, ℰT (advTerminal P A) ET ∧ ℰ43 (adv43 P dec4 rep43 A ET) E43 ∧
      ℰ32 (adv32 P dec4 rep43 rep32 A ET E43) E32 ∧
      ℰ21 (adv21 P dec4 rep43 rep32 A ET E43 E32) E21 ∧
      ℰR (advRoot P dec4 rep43 rep32 A ET E43 E32 E21) ER ∧
      prob (fun ω =>
        arg.plonkVerify ω key.vkBytes
          (terminalPublicsBls (P.pol.terminalDigest P.manifest.rootKeyPin (A.output ω).1))
          (A.output ω).2.1 ∧
        (¬ (L3RunNonRootConclusionBLS12381 P (anch (arg.setting.srs ω)) (A.output ω).1 ∧
            (ksRoot arg.setting P).verify ω
              ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1
              ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).2.1) ∨
          ¬ RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA (A.output ω).1
            (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω)))) ≤
      εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D) + εT + εI43 + εI32 + ε21 +
        εK + εB + εF + εR := by
  obtain ⟨ET, E43, E32, E21, h1, h2, h3, h4, hmain⟩ :=
    l3_run_chain_to_root_sound_bls12381 P anch g τOf hPinned hCfgPol dec4 bridges hHonest Kz hτ
      hQ hT hI43 hI32 h21 hK hB3 hF rep43 rep32 closure tA tET tE43 rc43 rc32 hRed43 hRed32 A
      hA hAlgT hAlg43 hAlg32
  obtain ⟨ER, hERc, hER⟩ := hRC (advRoot P dec4 rep43 rep32 A ET E43 E32 E21)
    (closureR A ET E43 E32 E21 hA h1 h2 h3 h4) fun _ => trivial
  refine ⟨ET, E43, E32, E21, ER, h1, h2, h3, h4, hERc,
    (prob_mono fun ω h => ?_).trans (prob_terminal_or_le hmain (fun _ h => h.2) hER)⟩
  obtain ⟨hTω, hbad⟩ := h
  refine ⟨hTω, hbad.imp id fun hn hrel => hn ?_⟩
  have hc : ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω).1.1 = (A.output ω).1 := by
    erw [advRoot_output]
    rfl
  exact (congrArg (fun c => RootChildrenOf P.sem P.batchClaim P.claimsBindStmt dV dA c
    (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω))) hc).mp
    (rootChildrenOf_of_rel hbind hrel)

end

end Bls

end IxCCAiur.Compression.RunChain
