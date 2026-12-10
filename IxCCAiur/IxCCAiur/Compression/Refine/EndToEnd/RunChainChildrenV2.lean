import IxCCAiur.Compression.RunChainChildren
import IxCCAiur.Compression.Refine.EndToEnd.AggrChildren
import Ix.Cert.MultiStarkSource.Source

/-! # The root crossing with its children by kind (`RunChain.ksRootByKind`)

`RunChain.ksRootC` asks of the root witness a list of byte nodes, each accepted by the uniform
child check `ChildAcceptedInCircuit dV dA` and matching the children of an accepted tree. The
deployed aggregator (`MultiStark::ix_aggr`, 19 shapes) relates to the proofs below it in four
ways (`WireBridge.AggrChildren.AggrChild`): whole IxVM batches, IxVM batches verified piecewise by
a range tree (shapes `10`–`12`), recursive aggregation proofs, and the external proof of shape
`17`, whose key is bound by address to the output statement and by the security envelope, not by
a pinned digest. The uniform statement misses range batches and is false on shape `17`
(`not_forall_childAcceptedInCircuit_external`). This module restates the root crossing over the
children by kind.

* `AggrExecChildren dV dA chDec c cs`: the children `cs` are those of an accepting
  `MultiStark::ix_aggr` execution on the public inputs of the root claims `c` (`aggrArgsOf`):
  with the range leaves forgotten they are the decoder `chDec` of its recorded calls, and the
  circuit accepts each as its kind requires (`AggrChildAccepted`).
* `ksRootByKind S P dV dA chDec`: the root argument of `ksRoot` (same statement, proof,
  representations and verifier `AcceptRoot`) whose witness is a list of children by kind, with
  relation "some accepted tree is bound to the claims, and the children are those of an
  accepting execution on the claims' public inputs, each accepted as its kind requires".
* `RootChildrenByKindKnowledgeSound`: knowledge soundness of `ksRootByKind`;
  `rootChildrenByKind_weaken` derives `RootKnowledgeSound` from it.
* `l3_run_chain_children_by_kind_sound_{bn254,bls12381}`: the chain below the root composed with
  `RootChildrenByKindKnowledgeSound` on the root adversary built from the extracted data. The
  bound adds the root error once.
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

/-- **Shape `17`: the external child is not a child the uniform check accepts.** A node whose key
bytes hash to neither `dV` nor `dA` is accepted by `aggrVerifyChildBytes` at no kind. The external
child of `aggr_dynamic_link` is such a node whenever its key is not one of the two pinned keys,
so a statement asking `ChildAcceptedInCircuit dV dA` of every child of an accepted execution is
false for an execution with an external child; `AggrExecChildren` asks `ExternalAccepted` of it
instead. -/
theorem not_childAcceptedInCircuit_external {dV dA : StarkWire.Digest32Words}
    {n : ByteNode}
    (hV : StarkWire.packDigest (StarkWire.blake3HashBytes
      (CompressWrapSpec.ofUInt8List n.1.data.toList)) ≠ dV)
    (hA : StarkWire.packDigest (StarkWire.blake3HashBytes
      (CompressWrapSpec.ofUInt8List n.1.data.toList)) ≠ dA) :
    ¬ ChildAcceptedInCircuit dV dA n := by
  rintro ⟨kind, h⟩
  have hne : ∀ e, StarkWire.packDigest (StarkWire.blake3HashBytes
      (CompressWrapSpec.ofUInt8List n.1.data.toList)) ≠ e →
      RecursionEntryPure.digestWordsEqNat (StarkWire.packDigest (StarkWire.blake3HashBytes
        (CompressWrapSpec.ofUInt8List n.1.data.toList))) e = 0 := by
    intro e he
    unfold RecursionEntryPure.digestWordsEqNat
    split
    · rfl
    · rename_i hc
      exfalso
      apply he
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
      cases e
      simp only at h0 h1 h2 h3 h4 h5 h6 h7
      rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
  unfold RecursionEntryPure.aggrVerifyChildBytes at h
  by_cases hk : kind = 0
  · subst hk
    simp only [beq_self_eq_true, ↓reduceIte, hne dV hV] at h
    simp at h
  · have hk' : (kind == 0) = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ↓reduceIte, hne dA hA] at h
    simp at h

/-- **The earlier uniform child statement fails on shape `17`.** If the byte nodes of the children
`cs` include an external node whose key hashes to neither pinned digest, not every byte node is
accepted by the uniform child check. -/
theorem not_forall_childAcceptedInCircuit_external {dV dA : StarkWire.Digest32Words}
    {cs : List WireBridge.AggrChildren.AggrChild} {n : ByteNode} {out : List UInt8}
    (hmem : WireBridge.AggrChildren.AggrChild.external n out ∈ cs)
    (hV : StarkWire.packDigest (StarkWire.blake3HashBytes
      (CompressWrapSpec.ofUInt8List n.1.data.toList)) ≠ dV)
    (hA : StarkWire.packDigest (StarkWire.blake3HashBytes
      (CompressWrapSpec.ofUInt8List n.1.data.toList)) ≠ dA) :
    ¬ ∀ c ∈ WireBridge.AggrChildren.byteChildren cs, ChildAcceptedInCircuit dV dA c := fun h =>
  not_childAcceptedInCircuit_external hV hA
    (h n (List.mem_filterMap.2 ⟨_, hmem, rfl⟩))

/-- The deployed `[Field; 8]` of packed digest words. -/
def aggrDigestValue (d : StarkWire.Digest32Words) : Aiur.SourceValue MultiStark.F :=
  .tuple [.field (d.w0 : MultiStark.F), .field (d.w1 : MultiStark.F), .field (d.w2 : MultiStark.F),
    .field (d.w3 : MultiStark.F), .field (d.w4 : MultiStark.F), .field (d.w5 : MultiStark.F),
    .field (d.w6 : MultiStark.F), .field (d.w7 : MultiStark.F)]

/-- **The public inputs of `MultiStark::ix_aggr` for root claims bytes `c`**: the allowed digest
(words `2 … 9`) and the output claim digest (words `10 … 17`) of the one claim `c` holds. -/
def aggrArgsOf (c : List UInt8) : List (Aiur.SourceValue MultiStark.F) :=
  let cl := (AggregatePure.aggrOnlyClaim
    (StarkWire.readClaims (CompressWrapSpec.ofUInt8List c)).val).claim
  [aggrDigestValue (AggregatePure.aggrClaimDigest cl 2), aggrDigestValue (AggregatePure.aggrClaimDigest cl 10)]

/-- **The children of an accepting execution on the root claims.** For root claims bytes `c`,
there is an accepting execution of `MultiStark::ix_aggr` in the aggregator's source semantics on
the public inputs `aggrArgsOf c`, with recorded calls `calls`, such that the children `cs` with
their range leaves forgotten are `chDec calls`, and the circuit accepts every child as its kind
requires (`AggrChildAccepted dV dA`: whole IxVM batch, range-assembled IxVM batch with its leaves,
recursive aggregation proof, or external proof of shape `17`). -/
def AggrExecChildren (dV dA : StarkWire.Digest32Words)
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) →
      List WireBridge.AggrChildren.AggrChild)
    (c : List UInt8) (cs : List WireBridge.AggrChildren.AggrChild) : Prop :=
  ∃ (r : Aiur.SourceValue MultiStark.F) (h : Aiur.Heap MultiStark.F)
    (calls : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)),
    Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "MultiStark::ix_aggr"
      (aggrArgsOf c) [] r h calls ∧
    cs.map WireBridge.AggrChildren.AggrChild.skeleton = chDec calls ∧
    ∀ ch ∈ cs, WireBridge.AggrChildren.AggrChildAccepted dV dA ch

/-- The children `cs` are the children of the root statement bound by the claims `c`: some
statement is bound by `c`, every statement `c` binds has an accepted tree, and `cs` are the
children of an accepting `ix_aggr` execution on the public inputs of `c`, read off its recorded
calls by `chDec` and each accepted by the circuit as its kind requires (`AggrExecChildren`). -/
def RootChildrenByKindOf
    (sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) →
      (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (bind : List UInt8 → _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption
      Address K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (dV dA : StarkWire.Digest32Words)
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) →
      List WireBridge.AggrChildren.AggrChild)
    (c : List UInt8) (cs : List WireBridge.AggrChildren.AggrChild) : Prop :=
  (∃ rootStmt, bind c rootStmt) ∧
  (∀ rootStmt, bind c rootStmt → Nonempty (AcceptedAggrTree sem batchClaim rootStmt)) ∧
  AggrExecChildren dV dA chDec c cs

/-- **The root step with its children (BN254).** Statement, proof, representations and verifier
as `ksRoot` (`AcceptRoot`); the witness is a list of children by kind, and the relation is that
some accepted `ix_aggr` tree has the root statement the claims bind, and the children are those
of an accepting `ix_aggr` execution on the claims' public inputs, read off its calls by `chDec`,
each accepted by the circuit as its kind requires (`AggrExecChildren dV dA chDec`). -/
def ksRootByKind {Ω : Type} (S : Setting Ω) (P : ChainParamsBN254)
    (dV dA : StarkWire.Digest32Words)
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild) : KsSpec Ω where
  setting := S
  Stmt := List UInt8 × List UInt8
  Proof := List UInt8
  Rep := Unit
  Wit := List WireBridge.AggrChildren.AggrChild
  verify _ x p := AcceptRoot P x p
  repValid _ _ := True
  rel _ x cs := ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) (_ : AcceptedAggrTree P.sem P.batchClaim rootStmt),
    P.claimsBindStmt x.1 rootStmt ∧ AggrExecChildren dV dA chDec x.1 cs

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the root FRI
step with its children (BN254).**
What is extracted, by an extractor of the class `ℰ`: for the root `CompressWrap` proof accepted
under the pinned root key on the root statement of the claims, the children by kind of an
accepting `ix_aggr` execution on the claims' public inputs, each accepted by the aggregation
circuit as its kind requires. The verifier is the pure port of the outermost stage's STARK verifier
with the concrete BLAKE3 transcript, run inside a circuit; CertiFRI's random-oracle theorem
covers a natively verified proof only and does not apply. It implies `RootKnowledgeSound`
(`rootChildrenByKind_weaken`). -/
def RootChildrenByKindKnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBN254)
    (dV dA : StarkWire.Digest32Words)
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild) (𝒜 : StageClass (ksRootByKind S P dV dA chDec))
    (ℰ : (ksRootByKind S P dV dA chDec).ExtClass) (ε : ℝ) : Prop :=
  KnowledgeSoundWith (ksRootByKind S P dV dA chDec) 𝒜 ℰ ε

/-- The root assumption with children implies the root assumption, for the same adversary class
and error and the class of all (trivial) root extractors: the extracted children witness the
existence of the bound tree. -/
theorem rootChildrenByKind_weaken {Ω : Type} [Fintype Ω] {S : Setting Ω} {P : ChainParamsBN254}
    {dV dA : StarkWire.Digest32Words}
    {chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild}
    {𝒜 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ℰ : (ksRootByKind S P dV dA chDec).ExtClass} {ε : ℝ}
    (h : RootChildrenByKindKnowledgeSound S P dV dA chDec 𝒜 ℰ ε) :
    RootKnowledgeSound S P 𝒜 (fun _ _ => True) ε := by
  intro A hA _
  obtain ⟨E, -, hE⟩ := h A hA fun _ => trivial
  refine ⟨fun _ => (), trivial, (prob_mono fun ω hf => ?_).trans hE⟩
  obtain ⟨hv, hn⟩ := hf
  refine And.intro hv fun hr => hn ?_
  obtain ⟨rs, t, hb, -⟩ := hr
  exact ⟨rs, ⟨t⟩, hb⟩

/-- Under a pinned claims binding, the relation of `ksRootByKind` gives the children of the root
statement the claims bind. -/
theorem rootChildrenByKindOf_of_rel {Ω : Type} {S : Setting Ω} {P : ChainParamsBN254}
    {dV dA : StarkWire.Digest32Words}
    {chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild} (hbind : ClaimsBindingPinned P.claimsBindStmt) {ω : Ω}
    {x : List UInt8 × List UInt8} {cs : List WireBridge.AggrChildren.AggrChild} (h : (ksRootByKind S P dV dA chDec).rel ω x cs) :
    RootChildrenByKindOf P.sem P.batchClaim P.claimsBindStmt dV dA chDec x.1 cs := by
  obtain ⟨rs, t, hb, hex⟩ := h
  exact ⟨⟨rs, hb⟩, fun rs' hb' => by
    obtain rfl := hbind.1 _ _ _ hb hb'
    exact ⟨t⟩, hex⟩

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Soundness of the compiled L3 chain with the root children (BN254), over one run.**

With the hypotheses of `l3_run_chain_to_root_sound_bn254`, the root assumption with children
`hRC` for the class `𝒜R` with extractor class `ℰR` and error `εR`, closure of `𝒜R` under the
root adversary built from extractors in the classes of the crossings below the root
(`closureR`), and a pinned claims binding (`hbind`), there are extractors
`ET, E43, E32, E21, ER` in their classes such that the probability that the native terminal
verifier accepts while either the conclusion below the root fails (a non-root conjunct of the
chain conclusion, or acceptance of the root adversary's output by the root verifier) or the
children `ER` extracts from the root adversary's output are not the children of the root
statement the claims bind (`RootChildrenByKindOf`) is at most the bound of
`l3_run_chain_to_root_sound_bn254` plus `εR`. -/
theorem l3_run_chain_children_by_kind_sound_bn254 {Ω : Type} [Fintype Ω]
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
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild)
    {𝒜R : StageClass (ksRootByKind arg.setting P dV dA chDec)} {ℰR : (ksRootByKind arg.setting P dV dA chDec).ExtClass}
    {εR : ℝ} (hRC : RootChildrenByKindKnowledgeSound arg.setting P dV dA chDec 𝒜R ℰR εR)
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
          ¬ RootChildrenByKindOf P.sem P.batchClaim P.claimsBindStmt dV dA chDec (A.output ω).1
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
  exact (congrArg (fun c => RootChildrenByKindOf P.sem P.batchClaim P.claimsBindStmt dV dA chDec c
    (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω))) hc).mp
    (rootChildrenByKindOf_of_rel hbind hrel)

end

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

/-- **The root step with its children (BLS12-381).** As `RunChain.ksRootByKind`. -/
def ksRootByKind {Ω : Type} (S : Setting Ω) (P : ChainParamsBLS12381)
    (dV dA : StarkWire.Digest32Words)
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild) : KsSpec Ω where
  setting := S
  Stmt := List UInt8 × List UInt8
  Proof := List UInt8
  Rep := Unit
  Wit := List WireBridge.AggrChildren.AggrChild
  verify _ x p := AcceptRoot P x p
  repValid _ _ := True
  rel _ x cs := ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address
      Ix.DynamicLink.EvalAssumption Address K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) (_ : AcceptedAggrTree P.sem P.batchClaim rootStmt),
    P.claimsBindStmt x.1 rootStmt ∧ AggrExecChildren dV dA chDec x.1 cs

/-- **Named assumption (heuristic assumption about the concrete-hash verifier): the root FRI
step with its children (BLS12-381).** As `RunChain.RootChildrenByKindKnowledgeSound`. -/
def RootChildrenByKindKnowledgeSound {Ω : Type} [Fintype Ω] (S : Setting Ω) (P : ChainParamsBLS12381)
    (dV dA : StarkWire.Digest32Words)
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild) (𝒜 : StageClass (ksRootByKind S P dV dA chDec))
    (ℰ : (ksRootByKind S P dV dA chDec).ExtClass) (ε : ℝ) : Prop :=
  KnowledgeSoundWith (ksRootByKind S P dV dA chDec) 𝒜 ℰ ε

/-- The root assumption with children implies the root assumption (BLS12-381). -/
theorem rootChildrenByKind_weaken {Ω : Type} [Fintype Ω] {S : Setting Ω} {P : ChainParamsBLS12381}
    {dV dA : StarkWire.Digest32Words}
    {chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild}
    {𝒜 : Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ℰ : (ksRootByKind S P dV dA chDec).ExtClass} {ε : ℝ}
    (h : RootChildrenByKindKnowledgeSound S P dV dA chDec 𝒜 ℰ ε) :
    RootKnowledgeSound S P 𝒜 (fun _ _ => True) ε := by
  intro A hA _
  obtain ⟨E, -, hE⟩ := h A hA fun _ => trivial
  refine ⟨fun _ => (), trivial, (prob_mono fun ω hf => ?_).trans hE⟩
  obtain ⟨hv, hn⟩ := hf
  refine And.intro hv fun hr => hn ?_
  obtain ⟨rs, t, hb, -⟩ := hr
  exact ⟨rs, ⟨t⟩, hb⟩

/-- Under a pinned claims binding, the relation of `ksRootByKind` gives the children of the root
statement the claims bind (BLS12-381). -/
theorem rootChildrenByKindOf_of_rel {Ω : Type} {S : Setting Ω} {P : ChainParamsBLS12381}
    {dV dA : StarkWire.Digest32Words}
    {chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild} (hbind : ClaimsBindingPinned P.claimsBindStmt) {ω : Ω}
    {x : List UInt8 × List UInt8} {cs : List WireBridge.AggrChildren.AggrChild} (h : (ksRootByKind S P dV dA chDec).rel ω x cs) :
    RootChildrenByKindOf P.sem P.batchClaim P.claimsBindStmt dV dA chDec x.1 cs := by
  obtain ⟨rs, t, hb, hex⟩ := h
  exact ⟨⟨rs, hb⟩, fun rs' hb' => by
    obtain rfl := hbind.1 _ _ _ hb hb'
    exact ⟨t⟩, hex⟩

open Ix.Cert.Crypto.KzgAgm (PairingSetting KzgSetting QDlogHard) in
/-- **Soundness of the compiled L3 chain with the root children (BLS12-381), over one run.**
As `RunChain.l3_run_chain_children_by_kind_sound_bn254`, from `l3_run_chain_to_root_sound_bls12381`. -/
theorem l3_run_chain_children_by_kind_sound_bls12381 {Ω : Type} [Fintype Ω]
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
    (chDec : List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild)
    {𝒜R : StageClass (ksRootByKind arg.setting P dV dA chDec)} {ℰR : (ksRootByKind arg.setting P dV dA chDec).ExtClass}
    {εR : ℝ} (hRC : RootChildrenByKindKnowledgeSound arg.setting P dV dA chDec 𝒜R ℰR εR)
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
          ¬ RootChildrenByKindOf P.sem P.batchClaim P.claimsBindStmt dV dA chDec (A.output ω).1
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
  exact (congrArg (fun c => RootChildrenByKindOf P.sem P.batchClaim P.claimsBindStmt dV dA chDec c
    (ER ((advRoot P dec4 rep43 rep32 A ET E43 E32 E21).output ω))) hc).mp
    (rootChildrenByKindOf_of_rel hbind hrel)

end

end Bls

end IxCCAiur.Compression.RunChain
